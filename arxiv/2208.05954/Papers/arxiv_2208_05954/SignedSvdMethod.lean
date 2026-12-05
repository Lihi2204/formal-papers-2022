module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Wilkening, Xinyu Zhao, "Spatially
   quasi-periodic bifurcations from periodic traveling water waves and a method for detecting
   bifurcations using signed singular values", arXiv:2208.05954 (v2),
   https://arxiv.org/abs/2208.05954v2, DOI: https://doi.org/10.1016/j.jcp.2023.111954. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Signed Singular Value Method for Bifurcation Detection

This module formalizes the signed smallest singular value bifurcation test function `\chi`,
its smoothness across simple zero crossings, the unit-determinant nearly singular bidiagonal
counterexample, the Householder bidiagonalization and Givens bulge-chasing determinant-sign
pipeline, and the singular value perturbation bound from Sections 3.2–3.3 and Appendix A of
Wilkening and Zhao (`arXiv:2208.05954v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2208_05954.signedMinSingularValue`: the signed smallest singular value
  `\chi(A) = \mathrm{sgn}(\det A)\,\sigma_{\min}(A)`, together with its full-SVD determinant
  sign equivalence, singularity/kernel characterization, and unit null-vector extraction.
* `Papers.arxiv_2208_05954.exists_const_sign_signedMinSingularValue_of_continuousSVD`,
  `Papers.arxiv_2208_05954.contDiffOn_signedMinSingularValue_of_continuousSVD`,
  `Papers.arxiv_2208_05954.analyticOnNhd_signedMinSingularValue_of_continuousSVD`: constant-sign
  transfer showing that `\chi(A(s))` inherits `C^k` and real-analytic regularity from a continuous
  signed SVD across simple zero crossings, illustrated by `diagCrossingFamily`.
* `Papers.arxiv_2208_05954.badDetBidiag`: the upper bidiagonal matrix with `1`'s on the
  diagonal and `2`'s on the superdiagonal, having unit determinant and exponentially decaying
  smallest singular value `≤ 2^{-(n-1)}`.
* `Papers.arxiv_2208_05954.sign_det_of_bidiag_reduction`,
  `Papers.arxiv_2208_05954.det_prod_householder`,
  `Papers.arxiv_2208_05954.prod_givensMatrix_mem_orthogonalGroup_and_det_eq_one`,
  `Papers.arxiv_2208_05954.sign_det_eq_of_rel_perturbation`,
  `Papers.arxiv_2208_05954.deflateSuperdiag`,
  `Papers.arxiv_2208_05954.dbdsqr_pipeline_identities`: algebraic and perturbation invariance
  of the bidiagonal-reduction and Givens bulge-chasing determinant-sign algorithm.
* `Papers.arxiv_2208_05954.abs_singularValues_add_sub_le`,
  `Papers.arxiv_2208_05954.abs_singularValues_add_sub_le_of_backward_error`: Weyl singular
  value perturbation bounds underlying the floating-point backward-stability error estimate.

## Source correspondence

* `bifurcation.tex` `eq:J:svd`, `eq:sigma:ord`, `eq:chi`, `rmk:bad:det`:
  `signedMinSingularValue`, `signedMinSingularValue_eq_det_mul_minSingularValue_of_isFullSVD`,
  `nullVector_of_isFullSVD_of_signedMinSingularValue_eq_zero`,
  `contDiffOn_signedMinSingularValue_of_continuousSVD`,
  `analyticOnNhd_signedMinSingularValue_of_continuousSVD`, `badDetBidiag`,
  `minSingularValue_badDetBidiag_le`.
* `bifurcation.tex` `eq:sgn:det:A`, `eq:householder`, `eq:sgn:det`, `eq:Bk`, `eq:A:td:UV`,
  `eq:A:USVT`: `sign_det_of_bidiag_reduction`, `det_prod_householder`,
  `prod_givensMatrix_mem_orthogonalGroup_and_det_eq_one`, `sign_det_eq_of_rel_perturbation`,
  `deflateSuperdiag`, `dbdsqr_pipeline_identities`.
* `bifurcation.tex` `sec:fp:err` (lines 3624–3664): `abs_singularValues_add_sub_le`,
  `abs_singularValues_add_sub_le_of_backward_error`,
  `abs_signedMinSingularValue_add_sub_le_of_sign_det_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_05954

open Matrix

/-! ### Private auxiliary lemmas on `Real.sign`, orthogonal matrices, and connectedness -/

private theorem sign_neg_one : Real.sign (-1 : ℝ) = -1 :=
  Real.sign_of_neg (by norm_num)

private theorem sign_mul (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb), Real.sign_of_neg ha,
      Real.sign_of_neg hb]
    norm_num
  · simp
  · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb), Real.sign_of_neg ha,
      Real.sign_of_pos hb]
    norm_num
  · simp
  · simp
  · simp
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb), Real.sign_of_pos ha,
      Real.sign_of_neg hb]
    norm_num
  · simp
  · rw [Real.sign_of_pos (mul_pos ha hb), Real.sign_of_pos ha, Real.sign_of_pos hb]
    norm_num

private theorem sign_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Real.sign (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, sign_mul, ih]

private theorem sign_mul_abs (a : ℝ) : Real.sign a * |a| = a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [Real.sign_of_neg ha, abs_of_neg ha]
    ring
  · simp
  · rw [Real.sign_of_pos ha, abs_of_pos ha, one_mul]

private theorem mul_sign_eq_abs (a : ℝ) : a * Real.sign a = |a| := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [Real.sign_of_neg ha, abs_of_neg ha]
    ring
  · simp
  · rw [Real.sign_of_pos ha, abs_of_pos ha, mul_one]

private theorem abs_sign_of_ne_zero {a : ℝ} (ha : a ≠ 0) : |Real.sign a| = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero a ha with h | h <;> simp [h]

private theorem mem_orthogonalGroup_iff_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} :
    Q ∈ Matrix.orthogonalGroup ι ℝ ↔ Q ∈ Matrix.unitaryGroup ι ℝ :=
  Iff.rfl

private theorem transpose_mem_orthogonalGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) :
    Qᵀ ∈ Matrix.orthogonalGroup ι ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp hQ

private theorem norm_toEuclideanLin_of_mem_orthogonalGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (x : EuclideanSpace ℝ ι) :
    ‖Q.toEuclideanLin x‖ = ‖x‖ := by
  have hcols : Q.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    exact (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp hQ
  exact hcols.norm_toEuclideanLin x

private theorem toEuclideanLin_coord {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (A.toEuclideanLin x).ofLp i = ∑ j : Fin n, A i j * x.ofLp j := by
  simpa [Matrix.toEuclideanCLM_apply] using Matrix.toEuclideanCLM_apply_apply A x i

private theorem mul_toEuclideanLin_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp only [toEuclideanLin_coord, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private theorem continuous_det_fin (n : ℕ) :
    Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) :=
  continuous_id.matrix_det

private theorem eq_of_continuousOn_of_mem_pm_one {I : Set ℝ} {g : ℝ → ℝ}
    (hI : IsPreconnected I) (hg : ContinuousOn g I)
    (hval : ∀ s ∈ I, g s = 1 ∨ g s = -1) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    g s = g t := by
  by_contra hne
  have hzero : (0 : ℝ) ∈ g '' I := by
    rcases hval s hs with hs1 | hs1 <;> rcases hval t ht with ht1 | ht1
    · exact absurd (hs1.trans ht1.symm) hne
    · have hmem : (0 : ℝ) ∈ Set.Icc (g t) (g s) := by
        rw [ht1, hs1]
        norm_num
      exact hI.intermediate_value ht hs hg hmem
    · have hmem : (0 : ℝ) ∈ Set.Icc (g s) (g t) := by
        rw [hs1, ht1]
        norm_num
      exact hI.intermediate_value hs ht hg hmem
    · exact absurd (hs1.trans ht1.symm) hne
  rcases hzero with ⟨u, huI, hu0⟩
  rcases hval u huI with hu1 | hu1 <;> linarith

private theorem sign_eq_of_continuousOn_of_ne_zero {I : Set ℝ} {g : ℝ → ℝ}
    (hI : IsPreconnected I) (hg : ContinuousOn g I)
    (hne : ∀ s ∈ I, g s ≠ 0) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    Real.sign (g s) = Real.sign (g t) := by
  rcases lt_or_gt_of_ne (hne s hs) with hsg | hsg <;>
    rcases lt_or_gt_of_ne (hne t ht) with htg | htg
  · rw [Real.sign_of_neg hsg, Real.sign_of_neg htg]
  · exfalso
    have hmem : (0 : ℝ) ∈ Set.Icc (g s) (g t) := ⟨hsg.le, htg.le⟩
    rcases hI.intermediate_value hs ht hg hmem with ⟨u, huI, hu0⟩
    exact hne u huI hu0
  · exfalso
    have hmem : (0 : ℝ) ∈ Set.Icc (g t) (g s) := ⟨htg.le, hsg.le⟩
    rcases hI.intermediate_value ht hs hg hmem with ⟨u, huI, hu0⟩
    exact hne u huI hu0
  · rw [Real.sign_of_pos hsg, Real.sign_of_pos htg]

/-! ### 1. Signed Smallest Singular Value and Full SVD Characterization -/

/-- The signed smallest singular value `\chi(A) = \mathrm{sgn}(\det A)\,\sigma_{\min}(A)` of a
real square matrix `A`. -/
noncomputable def signedMinSingularValue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sign A.det * A.minSingularValue

/-- Definitional expansion of `signedMinSingularValue`. -/
theorem signedMinSingularValue_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    signedMinSingularValue A = Real.sign A.det * A.minSingularValue := by
  rfl

/-- The signed smallest singular value of the zero matrix is zero. -/
@[simp] theorem signedMinSingularValue_zero {n : ℕ} :
    signedMinSingularValue (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [signedMinSingularValue_def]

/-- On `0 × 0` matrices, the signed smallest singular value vanishes. -/
@[simp] theorem signedMinSingularValue_fin_zero (A : Matrix (Fin 0) (Fin 0) ℝ) :
    signedMinSingularValue A = 0 := by
  simp [signedMinSingularValue_def]

/-- Every real orthogonal matrix has determinant `1` or `-1`. -/
theorem det_eq_one_or_neg_one_of_mem_orthogonalGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) :
    Q.det = 1 ∨ Q.det = -1 := by
  have hgram : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp hQ
  have hdet : Q.det * Q.det = 1 := by
    calc Q.det * Q.det = Qᵀ.det * Q.det := by rw [Matrix.det_transpose]
      _ = (Qᵀ * Q).det := (Matrix.det_mul Qᵀ Q).symm
      _ = 1 := by rw [hgram, Matrix.det_one]
  exact mul_self_eq_one_iff.mp hdet

/-- For a real orthogonal matrix `Q`, `Real.sign Q.det = Q.det`. -/
theorem sign_det_of_mem_orthogonalGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) :
    Real.sign Q.det = Q.det := by
  rcases det_eq_one_or_neg_one_of_mem_orthogonalGroup hQ with h | h
  · rw [h, Real.sign_one]
  · rw [h, sign_neg_one]

/-- A real unitary matrix lies in `Matrix.orthogonalGroup`. -/
theorem coe_mem_orthogonalGroup_of_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : unitaryGroup ι ℝ) : (Q : Matrix ι ι ℝ) ∈ Matrix.orthogonalGroup ι ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have hQ : (Q : Matrix ι ι ℝ)ᴴ * (Q : Matrix ι ι ℝ) = 1 := Matrix.mem_unitaryGroup_iff'.mp Q.2
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hQ

/-- For a square diagonal singular-value vector, `Matrix.rectDiagMatrix` equals
`Matrix.diagonal`. -/
theorem rectDiagMatrix_eq_diagonal {n : ℕ} (σ : Fin (min n n) → ℝ) :
    Matrix.rectDiagMatrix σ = Matrix.diagonal (σ ∘ Fin.cast (min_self n).symm) := by
  ext i j
  rw [Matrix.rectDiagMatrix_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceDIte, ↓reduceIte, Function.comp_apply]
    congr 1
  · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    simp [hij, hval]

/-- Full SVD determinant formula: `det A = (det U)(det V) ∏ i, σ i`. -/
theorem det_eq_of_isFullSVD {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {U V : unitaryGroup (Fin n) ℝ} {σ : Fin (min n n) → ℝ}
    (hD : Matrix.IsUnitaryFullSVD A U σ V) :
    A.det = (U : Matrix (Fin n) (Fin n) ℝ).det * (V : Matrix (Fin n) (Fin n) ℝ).det *
      ∏ i : Fin (min n n), σ i := by
  have hA := (Matrix.isUnitaryFullSVD_iff.mp hD).2.2
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hA
  rw [hA, rectDiagMatrix_eq_diagonal, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_transpose]
  have hprod : (∏ i : Fin n, (σ ∘ Fin.cast (min_self n).symm) i) =
      ∏ i : Fin (min n n), σ i :=
    Fintype.prod_equiv (finCongr (min_self n).symm) _ _ fun _ ↦ rfl
  rw [hprod]
  ring

/-- For a square `(m + 1) × (m + 1)` matrix, the smallest singular value equals the last entry
of any full SVD. -/
theorem minSingularValue_eq_last_of_isFullSVD {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {U V : unitaryGroup (Fin (m + 1)) ℝ} {σ : Fin (min (m + 1) (m + 1)) → ℝ}
    (hD : Matrix.IsUnitaryFullSVD A U σ V) :
    A.minSingularValue = σ ⟨m, by omega⟩ := by
  have hs := Matrix.singularValues_eq_of_isUnitaryFullSVD hD ⟨m, by omega⟩
  rw [Matrix.minSingularValue_def]
  simpa using hs.symm

/-- The smallest singular value of the `(m + 1) × (m + 1)` identity matrix is `1`. -/
theorem minSingularValue_one {m : ℕ} :
    (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).minSingularValue = 1 := by
  have hD : Matrix.IsUnitaryFullSVD (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
      (1 : unitaryGroup (Fin (m + 1)) ℝ) (fun _ ↦ 1) (1 : unitaryGroup (Fin (m + 1)) ℝ) := by
    rw [Matrix.isUnitaryFullSVD_iff]
    refine ⟨fun _ ↦ zero_le_one, fun _ _ _ ↦ le_rfl, ?_⟩
    rw [rectDiagMatrix_eq_diagonal]
    ext i j
    simp [Matrix.one_apply]
  exact minSingularValue_eq_last_of_isFullSVD hD

/-- The signed smallest singular value of the `(m + 1) × (m + 1)` identity matrix is `1`. -/
@[simp] theorem signedMinSingularValue_one {m : ℕ} :
    signedMinSingularValue (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = 1 := by
  simp [signedMinSingularValue_def, minSingularValue_one]

/-- For a nonempty square matrix (`1 ≤ n`), `A.minSingularValue = 0` iff `A.det = 0`. -/
theorem minSingularValue_eq_zero_iff_det_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    A.minSingularValue = 0 ↔ A.det = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hle : A.minSingularValue = 0 ↔ ¬ 0 < A.minSingularValue := by
    constructor
    · intro h
      linarith
    · intro h
      exact le_antisymm (not_lt.mp h) A.minSingularValue_nonneg
  rw [hle, Matrix.minSingularValue_pos_iff]
  have hinj : Function.Injective A.toEuclideanLin ↔ A.det ≠ 0 := by
    constructor
    · intro hinj
      have hbij : Function.Bijective A.toEuclideanLin :=
        ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      let e := LinearEquiv.ofBijective A.toEuclideanLin hbij
      have hcomp : A.toEuclideanLin ∘ₗ e.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x ↦ e.apply_symm_apply x
      have h1 : LinearMap.det (A.toEuclideanLin ∘ₗ e.symm.toLinearMap) = 1 := by
        rw [hcomp, LinearMap.det_id]
      rw [LinearMap.det_comp] at h1
      have hdetA : LinearMap.det A.toEuclideanLin = A.det := by
        have hclm : (Matrix.toEuclideanCLM (𝕜 := ℝ) A :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = A.toEuclideanLin :=
          LinearMap.ext fun x ↦ Matrix.toEuclideanCLM_apply A x
        rw [← hclm]
        exact Matrix.det_toEuclideanCLM A
      intro h0
      rw [hdetA, h0, zero_mul] at h1
      exact zero_ne_one h1
    · intro hdet x y hxy
      exact (A.toEuclideanCLE hdet).injective
        (by simpa [Matrix.toEuclideanCLE_apply] using hxy)
  simp [hinj]

/-- Unconditionally, `signedMinSingularValue A = 0` iff `A.minSingularValue = 0`. -/
theorem signedMinSingularValue_eq_zero_iff_minSingularValue_eq_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    signedMinSingularValue A = 0 ↔ A.minSingularValue = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [signedMinSingularValue_def, mul_eq_zero, Real.sign_eq_zero_iff]
    constructor
    · rintro (hdet | hmin)
      · exact (minSingularValue_eq_zero_iff_det_eq_zero (Nat.succ_pos m) A).mpr hdet
      · exact hmin
    · intro hmin
      exact Or.inr hmin

/-- Bifurcation zero characterization: for `1 ≤ n`, `signedMinSingularValue A = 0` iff
`A.det = 0`. -/
theorem signedMinSingularValue_eq_zero_iff_det_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    signedMinSingularValue A = 0 ↔ A.det = 0 :=
  (signedMinSingularValue_eq_zero_iff_minSingularValue_eq_zero A).trans
    (minSingularValue_eq_zero_iff_det_eq_zero hn A)

/-- Kernel characterization: for `1 ≤ n`, `signedMinSingularValue A = 0` iff `A.toEuclideanLin`
has a nontrivial kernel. -/
theorem signedMinSingularValue_eq_zero_iff_ker_ne_bot {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    signedMinSingularValue A = 0 ↔ LinearMap.ker A.toEuclideanLin ≠ ⊥ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [signedMinSingularValue_eq_zero_iff_minSingularValue_eq_zero]
  have hle : A.minSingularValue = 0 ↔ ¬ 0 < A.minSingularValue := by
    constructor
    · intro h
      linarith
    · intro h
      exact le_antisymm (not_lt.mp h) A.minSingularValue_nonneg
  rw [hle, Matrix.minSingularValue_pos_iff, ne_eq, LinearMap.ker_eq_bot]
  simp

/-- The absolute value of `signedMinSingularValue A` always equals `A.minSingularValue`. -/
theorem abs_signedMinSingularValue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |signedMinSingularValue A| = A.minSingularValue := by
  cases n with
  | zero => simp
  | succ m =>
    by_cases hdet : A.det = 0
    · have hmin : A.minSingularValue = 0 :=
        (minSingularValue_eq_zero_iff_det_eq_zero (Nat.succ_pos m) A).mpr hdet
      simp [signedMinSingularValue_def, hdet, hmin]
    · rw [signedMinSingularValue_def, abs_mul, abs_sign_of_ne_zero hdet, one_mul,
        abs_of_nonneg A.minSingularValue_nonneg]

/-- Nonsingular determinant-sign identity: if `A.det ≠ 0` and `Matrix.IsUnitaryFullSVD A U σ V`,
then `Real.sign A.det = (det U) * (det V)`. -/
theorem sign_det_eq_of_isFullSVD {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {U V : unitaryGroup (Fin n) ℝ} {σ : Fin (min n n) → ℝ}
    (hD : Matrix.IsUnitaryFullSVD A U σ V) (hdet : A.det ≠ 0) :
    Real.sign A.det = (U : Matrix (Fin n) (Fin n) ℝ).det * (V : Matrix (Fin n) (Fin n) ℝ).det := by
  have hdetEq := det_eq_of_isFullSVD hD
  have hprod_ne : (∏ i : Fin (min n n), σ i) ≠ 0 := by
    intro h0
    apply hdet
    rw [hdetEq, h0, mul_zero]
  have hprod_nonneg : 0 ≤ ∏ i : Fin (min n n), σ i :=
    Finset.prod_nonneg fun i _ ↦ (Matrix.isUnitaryFullSVD_iff.mp hD).1 i
  have hprod_pos : 0 < ∏ i : Fin (min n n), σ i :=
    lt_of_le_of_ne hprod_nonneg hprod_ne.symm
  rw [hdetEq, sign_mul, sign_mul, Real.sign_of_pos hprod_pos, mul_one,
    sign_det_of_mem_orthogonalGroup (coe_mem_orthogonalGroup_of_unitaryGroup U),
    sign_det_of_mem_orthogonalGroup (coe_mem_orthogonalGroup_of_unitaryGroup V)]

/-- Unconditional full-SVD identity for the signed smallest singular value:
`signedMinSingularValue A = (det U) * (det V) * A.minSingularValue`, valid for both singular
and nonsingular matrices `A`. -/
theorem signedMinSingularValue_eq_det_mul_minSingularValue_of_isFullSVD {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    {U V : unitaryGroup (Fin n) ℝ} {σ : Fin (min n n) → ℝ}
    (hD : Matrix.IsUnitaryFullSVD A U σ V) :
    signedMinSingularValue A =
      (U : Matrix (Fin n) (Fin n) ℝ).det * (V : Matrix (Fin n) (Fin n) ℝ).det *
        A.minSingularValue := by
  cases n with
  | zero => simp
  | succ m =>
    by_cases hdet : A.det = 0
    · have hmin : A.minSingularValue = 0 :=
        (minSingularValue_eq_zero_iff_det_eq_zero (Nat.succ_pos m) A).mpr hdet
      simp [signedMinSingularValue_def, hmin]
    · rw [signedMinSingularValue_def, sign_det_eq_of_isFullSVD hD hdet]

/-- Equivalent sign-rounded full-SVD identity:
`signedMinSingularValue A = Real.sign (det U) * Real.sign (det V) * A.minSingularValue`. -/
theorem signedMinSingularValue_eq_sign_det_mul_of_isFullSVD {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    {U V : unitaryGroup (Fin n) ℝ} {σ : Fin (min n n) → ℝ}
    (hD : Matrix.IsUnitaryFullSVD A U σ V) :
    signedMinSingularValue A =
      Real.sign (U : Matrix (Fin n) (Fin n) ℝ).det *
        Real.sign (V : Matrix (Fin n) (Fin n) ℝ).det * A.minSingularValue := by
  rw [sign_det_of_mem_orthogonalGroup (coe_mem_orthogonalGroup_of_unitaryGroup U),
    sign_det_of_mem_orthogonalGroup (coe_mem_orthogonalGroup_of_unitaryGroup V)]
  exact signedMinSingularValue_eq_det_mul_minSingularValue_of_isFullSVD hD

/-- Null vector extraction at a zero of `signedMinSingularValue`: the last column of `V` has
unit Euclidean norm and lies in the kernel of `A`. -/
theorem nullVector_of_isFullSVD_of_signedMinSingularValue_eq_zero {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {U V : unitaryGroup (Fin (m + 1)) ℝ} {σ : Fin (min (m + 1) (m + 1)) → ℝ}
    (hD : Matrix.IsUnitaryFullSVD A U σ V)
    (hχ : signedMinSingularValue A = 0) :
    let v : Fin (m + 1) → ℝ := fun i ↦ (V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i (Fin.last m)
    dotProduct v v = 1 ∧ A.mulVec v = 0 := by
  intro v
  have hmin0 : A.minSingularValue = 0 :=
    (signedMinSingularValue_eq_zero_iff_minSingularValue_eq_zero A).mp hχ
  have hlast0 : σ ⟨m, by omega⟩ = 0 := by
    rw [← minSingularValue_eq_last_of_isFullSVD hD, hmin0]
  have hVtV : (V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ *
      (V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin (m + 1)) ℝ).mp
      (coe_mem_orthogonalGroup_of_unitaryGroup V)
  have hA := (Matrix.isUnitaryFullSVD_iff.mp hD).2.2
  refine ⟨?_, ?_⟩
  · have hEntry := congrFun (congrFun hVtV (Fin.last m)) (Fin.last m)
    simpa [Matrix.mul_apply, dotProduct, v] using hEntry
  · have hVtv : ((V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ).mulVec v =
        Pi.single (Fin.last m) (1 : ℝ) := by
      ext i
      have hEntry := congrFun (congrFun hVtV i) (Fin.last m)
      simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, v, Matrix.one_apply,
        Pi.single_apply, eq_comm] using hEntry
    have hdiag0 : (Matrix.rectDiagMatrix σ).mulVec (Pi.single (Fin.last m) (1 : ℝ)) = 0 := by
      rw [rectDiagMatrix_eq_diagonal]
      ext i
      simp only [Matrix.mulVec_diagonal, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Pi.zero_apply]
      split_ifs with hi
      · subst hi
        simpa [Function.comp_apply, Fin.last] using hlast0
      · rfl
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hA
    rw [hA, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hVtv, hdiag0, Matrix.mulVec_zero]

/-! ### 2. Smooth and Analytic Sign Transfer Across Simple Zero Crossings -/

/-- Pointwise singular value formula for a signed SVD `A = U * diag(σ) * Vᵀ` whose last diagonal
entry has minimum magnitude among all entries of `σ`. -/
theorem minSingularValue_eq_abs_last_of_signedSVD {m : ℕ}
    {A U V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {σ : Fin (m + 1) → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (hA : A = U * Matrix.diagonal σ * Vᵀ)
    (hmin : ∀ i : Fin (m + 1), |σ (Fin.last m)| ≤ |σ i|) :
    A.minSingularValue = |σ (Fin.last m)| := by
  have hVt : Vᵀ ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ := transpose_mem_orthogonalGroup hV
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (m + 1)) ℝ).mp hV
  refine le_antisymm ?_ ?_
  · let e : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (Fin.last m) 1
    let x : EuclideanSpace ℝ (Fin (m + 1)) := V.toEuclideanLin e
    have hx_norm : ‖x‖ = 1 := by
      rw [norm_toEuclideanLin_of_mem_orthogonalGroup hV]
      simp [e]
    have hVtx : Vᵀ.toEuclideanLin x = e := by
      rw [← mul_toEuclideanLin_apply, hVtV]
      simp
    have hdiag : (Matrix.diagonal σ).toEuclideanLin e = σ (Fin.last m) • e := by
      ext i
      rw [toEuclideanLin_coord]
      simp only [e, PiLp.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        by_cases hi : i = Fin.last m
        · subst hi
          simp
        · simp [hi]
      · intro j _ hji
        simp [Ne.symm hji]
      · intro h
        exact absurd (Finset.mem_univ i) h
    have hAx_norm : ‖A.toEuclideanLin x‖ = |σ (Fin.last m)| := by
      rw [hA, mul_toEuclideanLin_apply, mul_toEuclideanLin_apply,
        norm_toEuclideanLin_of_mem_orthogonalGroup hU, hVtx, hdiag, norm_smul,
        Real.norm_eq_abs]
      simp [e]
    have hle := A.minSingularValue_mul_norm_le x
    rwa [hx_norm, mul_one, hAx_norm] at hle
  · have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := by
      simp [finrank_euclideanSpace]
    let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))) := ⟨m, by omega⟩
    let x : EuclideanSpace ℝ (Fin (m + 1)) := A.toEuclideanLin.rightSingularBasis idx
    have hx_norm : ‖x‖ = 1 := A.toEuclideanLin.rightSingularBasis.orthonormal.1 idx
    have hAx : ‖A.toEuclideanLin x‖ = A.minSingularValue := by
      rw [LinearMap.norm_apply_rightSingularBasis, Matrix.minSingularValue_def]
      simp [idx]
    let y : EuclideanSpace ℝ (Fin (m + 1)) := Vᵀ.toEuclideanLin x
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_toEuclideanLin_of_mem_orthogonalGroup hVt, hx_norm]
    have hAx_eq : ‖A.toEuclideanLin x‖ = ‖(Matrix.diagonal σ).toEuclideanLin y‖ := by
      rw [hA, mul_toEuclideanLin_apply, mul_toEuclideanLin_apply,
        norm_toEuclideanLin_of_mem_orthogonalGroup hU]
    have hsq : |σ (Fin.last m)| ^ 2 ≤ ‖(Matrix.diagonal σ).toEuclideanLin y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hy_sq : ∑ i : Fin (m + 1), ‖y.ofLp i‖ ^ 2 = 1 := by
        simpa [hy_norm] using (EuclideanSpace.norm_sq_eq y).symm
      calc |σ (Fin.last m)| ^ 2
          = |σ (Fin.last m)| ^ 2 * ∑ i : Fin (m + 1), ‖y.ofLp i‖ ^ 2 := by
            rw [hy_sq, mul_one]
        _ = ∑ i : Fin (m + 1), |σ (Fin.last m)| ^ 2 * ‖y.ofLp i‖ ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ ∑ i : Fin (m + 1), ‖((Matrix.diagonal σ).toEuclideanLin y).ofLp i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hcoord : ((Matrix.diagonal σ).toEuclideanLin y).ofLp i = σ i * y.ofLp i := by
              rw [toEuclideanLin_coord, Finset.sum_eq_single i]
              · simp
              · intro j _ hji
                simp [Ne.symm hji]
              · intro h
                exact absurd (Finset.mem_univ i) h
            rw [hcoord, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) (hmin i) 2) (sq_nonneg _)
    rw [← hAx, hAx_eq]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq

/-- Explicit basepoint constant-sign transfer for a continuous signed SVD on a connected set `I`:
for any basepoint `s₀ ∈ I` and every `s ∈ I`, `signedMinSingularValue (A s)` equals the fixed sign
`(U s₀).det * (V s₀).det * ∏ i ∈ univ.erase (Fin.last m), Real.sign (σ s₀ i)` times
`σ s (Fin.last m)`. -/
theorem signedMinSingularValue_eq_basepoint_sign_mul_of_continuousSVD {m : ℕ}
    {I : Set ℝ} (hI : IsPreconnected I)
    {A U V : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {σ : ℝ → Fin (m + 1) → ℝ}
    (hU : ∀ s ∈ I, U s ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (hV : ∀ s ∈ I, V s ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (hA : ∀ s ∈ I, A s = U s * Matrix.diagonal (σ s) * (V s)ᵀ)
    (hU_cont : ContinuousOn U I)
    (hV_cont : ContinuousOn V I)
    (hσ_cont : ContinuousOn σ I)
    (hmin : ∀ s ∈ I, ∀ i : Fin (m + 1), i ≠ Fin.last m →
      |σ s (Fin.last m)| < |σ s i|)
    {s₀ s : ℝ} (hs₀ : s₀ ∈ I) (hs : s ∈ I) :
    signedMinSingularValue (A s) =
      ((U s₀).det * (V s₀).det *
        ∏ i ∈ Finset.univ.erase (Fin.last m), Real.sign (σ s₀ i)) *
        σ s (Fin.last m) := by
  let S : Finset (Fin (m + 1)) := Finset.univ.erase (Fin.last m)
  have hσ_ne : ∀ t ∈ I, ∀ i ∈ S, σ t i ≠ 0 := by
    intro t ht i hi
    have hne : i ≠ Fin.last m := (Finset.mem_erase.mp hi).1
    exact abs_pos.mp (lt_of_le_of_lt (abs_nonneg _) (hmin t ht i hne))
  have hmin_le : ∀ i : Fin (m + 1), |σ s (Fin.last m)| ≤ |σ s i| := by
    intro i
    by_cases hi : i = Fin.last m
    · rw [hi]
    · exact (hmin s hs i hi).le
  have hmsv : (A s).minSingularValue = |σ s (Fin.last m)| :=
    minSingularValue_eq_abs_last_of_signedSVD (hU s hs) (hV s hs) (hA s hs) hmin_le
  have hdetU : (U s).det = (U s₀).det :=
    eq_of_continuousOn_of_mem_pm_one hI
      ((continuous_det_fin (m + 1)).comp_continuousOn hU_cont)
      (fun t ht ↦ det_eq_one_or_neg_one_of_mem_orthogonalGroup (hU t ht)) hs hs₀
  have hdetV : (V s).det = (V s₀).det :=
    eq_of_continuousOn_of_mem_pm_one hI
      ((continuous_det_fin (m + 1)).comp_continuousOn hV_cont)
      (fun t ht ↦ det_eq_one_or_neg_one_of_mem_orthogonalGroup (hV t ht)) hs hs₀
  have hprod_sign :
      (∏ i ∈ S, Real.sign (σ s i)) = ∏ i ∈ S, Real.sign (σ s₀ i) :=
    Finset.prod_congr rfl fun i hi ↦
      sign_eq_of_continuousOn_of_ne_zero hI
        ((continuous_apply i).comp_continuousOn hσ_cont)
        (fun t ht ↦ hσ_ne t ht i hi) hs hs₀
  have hdetA : (A s).det =
      (U s).det * (V s).det * (∏ i ∈ S, σ s i) * σ s (Fin.last m) := by
    rw [hA s hs, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    have hsplit : (∏ i : Fin (m + 1), σ s i) =
        (∏ i ∈ S, σ s i) * σ s (Fin.last m) := by
      rw [mul_comm]
      exact (Finset.mul_prod_erase Finset.univ (σ s) (Finset.mem_univ (Fin.last m))).symm
    rw [hsplit]
    ring
  rw [signedMinSingularValue_def, hmsv, hdetA, sign_mul, sign_mul, sign_mul,
    sign_det_of_mem_orthogonalGroup (hU s hs),
    sign_det_of_mem_orthogonalGroup (hV s hs), sign_prod, hdetU, hdetV, hprod_sign]
  calc (U s₀).det * (V s₀).det * (∏ i ∈ S, Real.sign (σ s₀ i)) *
        Real.sign (σ s (Fin.last m)) * |σ s (Fin.last m)|
      = ((U s₀).det * (V s₀).det * (∏ i ∈ S, Real.sign (σ s₀ i))) *
        (Real.sign (σ s (Fin.last m)) * |σ s (Fin.last m)|) := by ring
    _ = ((U s₀).det * (V s₀).det * (∏ i ∈ S, Real.sign (σ s₀ i))) * σ s (Fin.last m) := by
        rw [sign_mul_abs]

/-- Constant-sign transfer for a continuous signed SVD on a connected parameter set `I`:
if `|σ(s)_{last}| < |σ(s)_i|` for all `i ≠ last` on `I`, then there is a single constant
sign `ε ∈ {1, -1}` such that `signedMinSingularValue (A s) = ε * σ s (Fin.last m)` for
all `s ∈ I`. -/
theorem exists_const_sign_signedMinSingularValue_of_continuousSVD {m : ℕ}
    {I : Set ℝ} (hI : IsConnected I)
    {A U V : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {σ : ℝ → Fin (m + 1) → ℝ}
    (hU : ∀ s ∈ I, U s ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (hV : ∀ s ∈ I, V s ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (hA : ∀ s ∈ I, A s = U s * Matrix.diagonal (σ s) * (V s)ᵀ)
    (hU_cont : ContinuousOn U I)
    (hV_cont : ContinuousOn V I)
    (hσ_cont : ContinuousOn σ I)
    (hmin : ∀ s ∈ I, ∀ i : Fin (m + 1), i ≠ Fin.last m →
      |σ s (Fin.last m)| < |σ s i|) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ s ∈ I, signedMinSingularValue (A s) = ε * σ s (Fin.last m) := by
  rcases hI.nonempty with ⟨s₀, hs₀⟩
  let S : Finset (Fin (m + 1)) := Finset.univ.erase (Fin.last m)
  let ε : ℝ := (U s₀).det * (V s₀).det * ∏ i ∈ S, Real.sign (σ s₀ i)
  have hε_pm : ε = 1 ∨ ε = -1 := by
    have hprod_pm : ∀ (T : Finset (Fin (m + 1))), T ⊆ S →
        (∏ i ∈ T, Real.sign (σ s₀ i)) = 1 ∨ (∏ i ∈ T, Real.sign (σ s₀ i)) = -1 := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; exact Or.inl (by simp)
      | insert a T ha ih =>
        intro hsub
        have haS : a ∈ S := hsub (Finset.mem_insert_self a T)
        have hne : σ s₀ a ≠ 0 :=
          abs_pos.mp (lt_of_le_of_lt (abs_nonneg _)
            (hmin s₀ hs₀ a (Finset.mem_erase.mp haS).1))
        rw [Finset.prod_insert ha]
        rcases Real.sign_apply_eq_of_ne_zero (σ s₀ a) hne with h1 | h1 <;>
          rcases ih ((Finset.subset_insert a T).trans hsub) with h2 | h2 <;>
          simp [h1, h2]
    rcases det_eq_one_or_neg_one_of_mem_orthogonalGroup (hU s₀ hs₀) with h1 | h1 <;>
      rcases det_eq_one_or_neg_one_of_mem_orthogonalGroup (hV s₀ hs₀) with h2 | h2 <;>
      rcases hprod_pm S (Finset.Subset.refl S) with h3 | h3 <;>
      simp [ε, h1, h2, h3]
  exact ⟨ε, hε_pm, fun s hs ↦
    signedMinSingularValue_eq_basepoint_sign_mul_of_continuousSVD
      hI.isPreconnected hU hV hA hU_cont hV_cont hσ_cont hmin hs₀ hs⟩

/-- Smoothness transfer: under a continuous signed SVD on a connected set `I` whose smallest
singular value branch is isolated from all other singular values, `s ↦ signedMinSingularValue (A s)`
inherits `ContDiffOn ℝ k` regularity from `s ↦ σ s (Fin.last m)`. -/
theorem contDiffOn_signedMinSingularValue_of_continuousSVD {m : ℕ}
    {k : WithTop ℕ∞} {I : Set ℝ} (hI : IsConnected I)
    {A U V : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {σ : ℝ → Fin (m + 1) → ℝ}
    (hU : ∀ s ∈ I, U s ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (hV : ∀ s ∈ I, V s ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (hA : ∀ s ∈ I, A s = U s * Matrix.diagonal (σ s) * (V s)ᵀ)
    (hU_cont : ContinuousOn U I)
    (hV_cont : ContinuousOn V I)
    (hσ_cont : ContinuousOn σ I)
    (hmin : ∀ s ∈ I, ∀ i : Fin (m + 1), i ≠ Fin.last m →
      |σ s (Fin.last m)| < |σ s i|)
    (hdiff : ContDiffOn ℝ k (fun s ↦ σ s (Fin.last m)) I) :
    ContDiffOn ℝ k (fun s ↦ signedMinSingularValue (A s)) I := by
  rcases exists_const_sign_signedMinSingularValue_of_continuousSVD
    hI hU hV hA hU_cont hV_cont hσ_cont hmin with ⟨ε, _, hε⟩
  exact (contDiffOn_const.mul hdiff).congr hε

/-- Real-analyticity transfer: under a continuous signed SVD on an open connected set `I` whose
smallest singular value branch is isolated from all other singular values,
`s ↦ signedMinSingularValue (A s)` inherits `AnalyticOnNhd ℝ` regularity from
`s ↦ σ s (Fin.last m)`. -/
theorem analyticOnNhd_signedMinSingularValue_of_continuousSVD {m : ℕ}
    {I : Set ℝ} (hI : IsConnected I) (hI_open : IsOpen I)
    {A U V : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {σ : ℝ → Fin (m + 1) → ℝ}
    (hU : ∀ s ∈ I, U s ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (hV : ∀ s ∈ I, V s ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (hA : ∀ s ∈ I, A s = U s * Matrix.diagonal (σ s) * (V s)ᵀ)
    (hU_cont : ContinuousOn U I)
    (hV_cont : ContinuousOn V I)
    (hσ_cont : ContinuousOn σ I)
    (hmin : ∀ s ∈ I, ∀ i : Fin (m + 1), i ≠ Fin.last m →
      |σ s (Fin.last m)| < |σ s i|)
    (hana : AnalyticOnNhd ℝ (fun s ↦ σ s (Fin.last m)) I) :
    AnalyticOnNhd ℝ (fun s ↦ signedMinSingularValue (A s)) I := by
  rcases exists_const_sign_signedMinSingularValue_of_continuousSVD
    hI hU hV hA hU_cont hV_cont hσ_cont hmin with ⟨ε, _, hε⟩
  intro s hs
  have hmul : AnalyticAt ℝ (fun t ↦ ε * σ t (Fin.last m)) s :=
    analyticAt_const.mul (hana s hs)
  refine hmul.congr ?_
  filter_upwards [hI_open.mem_nhds hs] with t ht
  exact (hε t ht).symm

/-- Concrete `2 × 2` diagonal crossing family `A(s) = diag(2, s)` witnessing smooth sign transfer
across a simple zero crossing at `s = 0`. -/
def diagCrossingFamily (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![2, s]

/-- Definitional expansion of `diagCrossingFamily`. -/
theorem diagCrossingFamily_def (s : ℝ) :
    diagCrossingFamily s = Matrix.diagonal ![2, s] := by
  rfl

/-- On `(-1, 1)`, the smallest singular value of `diagCrossingFamily s` is `|s|`. -/
theorem minSingularValue_diagCrossingFamily {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    (diagCrossingFamily s).minSingularValue = |s| := by
  have hle : ∀ i : Fin 2, |(![2, s] : Fin 2 → ℝ) (Fin.last 1)| ≤ |(![2, s] : Fin 2 → ℝ) i| := by
    intro i
    fin_cases i
    · have h0 : (![2, s] : Fin 2 → ℝ) 0 = 2 := rfl
      have h1 : (![2, s] : Fin 2 → ℝ) (Fin.last 1) = s := rfl
      have hs1 : |s| < 1 := abs_lt.mpr hs
      rw [h1]
      change |s| ≤ |(![2, s] : Fin 2 → ℝ) 0|
      rw [h0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · simp [Fin.last]
  have hA : diagCrossingFamily s =
      1 * Matrix.diagonal ![2, s] * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    simp [diagCrossingFamily_def]
  simpa [Fin.last] using
    minSingularValue_eq_abs_last_of_signedSVD (one_mem _) (one_mem _) hA hle

/-- On `(-1, 1)`, the signed smallest singular value of `diagCrossingFamily s` is `s`. -/
theorem signedMinSingularValue_diagCrossingFamily {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    signedMinSingularValue (diagCrossingFamily s) = s := by
  rw [signedMinSingularValue_def, minSingularValue_diagCrossingFamily hs, diagCrossingFamily_def,
    Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [sign_mul, Real.sign_of_pos (by norm_num : (0 : ℝ) < 2), one_mul, sign_mul_abs]

/-- `signedMinSingularValue (diagCrossingFamily s)` is smooth (`C^ω`) on `(-1, 1)`. -/
theorem contDiffOn_signedMinSingularValue_diagCrossingFamily :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞)
      (fun s ↦ signedMinSingularValue (diagCrossingFamily s)) (Set.Ioo (-1 : ℝ) 1) :=
  contDiffOn_id.congr fun _ hs ↦ signedMinSingularValue_diagCrossingFamily hs

/-- `signedMinSingularValue (diagCrossingFamily s)` is real-analytic on `(-1, 1)`. -/
theorem analyticOnNhd_signedMinSingularValue_diagCrossingFamily :
    AnalyticOnNhd ℝ
      (fun s ↦ signedMinSingularValue (diagCrossingFamily s)) (Set.Ioo (-1 : ℝ) 1) := by
  intro s hs
  refine analyticAt_id.congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  exact (signedMinSingularValue_diagCrossingFamily ht).symm

/-- By contrast, the unsigned smallest singular value of `diagCrossingFamily s` is not
differentiable at `s = 0`. -/
theorem not_differentiableAt_minSingularValue_diagCrossingFamily_zero :
    ¬ DifferentiableAt ℝ (fun s ↦ (diagCrossingFamily s).minSingularValue) 0 := by
  have heq : (fun s ↦ (diagCrossingFamily s).minSingularValue) =ᶠ[nhds (0 : ℝ)] abs := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num)] with t ht
    exact minSingularValue_diagCrossingFamily ht
  rw [heq.differentiableAt_iff]
  exact not_differentiableAt_abs_zero

/-! ### 3. Unit-Determinant Nearly Singular Bidiagonal Counterexample -/

/-- The `n × n` upper bidiagonal matrix with `1`'s on the diagonal and `2`'s on the
superdiagonal, demonstrating that unit determinant does not prevent exponential near-singularity. -/
def badDetBidiag (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.upperBidiag (fun _ ↦ (1 : ℝ)) (fun _ ↦ (2 : ℝ))

/-- Definitional expansion of `badDetBidiag`. -/
theorem badDetBidiag_def (n : ℕ) :
    badDetBidiag n = Matrix.upperBidiag (fun _ ↦ (1 : ℝ)) (fun _ ↦ (2 : ℝ)) := by
  rfl

/-- `badDetBidiag n` has determinant `1` for every dimension `n`. -/
@[simp] theorem det_badDetBidiag (n : ℕ) : (badDetBidiag n).det = 1 := by
  rw [badDetBidiag_def, Matrix.det_upperBidiag]
  simp

/-- For every `n ≥ 1`, the smallest singular value of `badDetBidiag n` is at most
`1 / 2 ^ (n - 1)`. -/
theorem minSingularValue_badDetBidiag_le {n : ℕ} (hn : 1 ≤ n) :
    (badDetBidiag n).minSingularValue ≤ 1 / (2 : ℝ) ^ (n - 1) := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ (-1 / 2 : ℝ) ^ (i : ℕ))
  have hv_ge : 1 ≤ ‖v‖ := by
    have h1 : (1 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : (1 : ℝ) ^ 2 = ‖v.ofLp ⟨0, hn⟩‖ ^ 2 := by
        simp [v]
      rw [hterm]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖v.ofLp i‖) (Finset.mem_univ _)
    exact (sq_le_sq₀ zero_le_one (norm_nonneg v)).mp h1
  have hmv : ∀ i : Fin n, ((badDetBidiag n).toEuclideanLin v).ofLp i =
      if (i : ℕ) = n - 1 then (-1 / 2 : ℝ) ^ (n - 1) else 0 := by
    intro i
    have hsum : ((badDetBidiag n).toEuclideanLin v).ofLp i =
        ∑ j : Fin n, badDetBidiag n i j * (-1 / 2 : ℝ) ^ (j : ℕ) :=
      toEuclideanLin_coord (badDetBidiag n) v i
    rw [hsum]
    by_cases hlast : (i : ℕ) = n - 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlast h)]
      rw [Finset.sum_eq_single i]
      · rw [badDetBidiag_def, Matrix.upperBidiag_apply_self, one_mul, hlast]
      · intro j _ hji
        have hne1 : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hji (Fin.ext h)
        have hne2 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
        rw [badDetBidiag_def, Matrix.upperBidiag_apply_of_ne _ _ ⟨hne1, hne2⟩, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ i) h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlast)]
      let i' : Fin n := ⟨(i : ℕ) + 1, by omega⟩
      have hi_ne : i ≠ i' := by
        intro h
        have := congrArg Fin.val h
        simp [i'] at this
      have hsub : Finset.sum Finset.univ
          (fun j : Fin n ↦ badDetBidiag n i j * (-1 / 2 : ℝ) ^ (j : ℕ)) =
          ∑ j ∈ ({i, i'} : Finset (Fin n)),
            badDetBidiag n i j * (-1 / 2 : ℝ) ^ (j : ℕ) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hne1 : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hj.1 (Fin.ext h)
        have hne2 : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hj.2 (Fin.ext h)
        rw [badDetBidiag_def, Matrix.upperBidiag_apply_of_ne _ _ ⟨hne1, hne2⟩, zero_mul]
      rw [hsub, Finset.sum_pair hi_ne, badDetBidiag_def, Matrix.upperBidiag_apply_self,
        Matrix.upperBidiag_apply_of_eq_add_one _ _ (show (i' : ℕ) = (i : ℕ) + 1 from rfl)]
      simp only [i', pow_succ]
      ring
  have hnorm_mv : ‖(badDetBidiag n).toEuclideanLin v‖ = 1 / (2 : ℝ) ^ (n - 1) := by
    have hsq : ‖(badDetBidiag n).toEuclideanLin v‖ ^ 2 = (1 / (2 : ℝ) ^ (n - 1)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      let lastIdx : Fin n := ⟨n - 1, by omega⟩
      rw [Finset.sum_eq_single lastIdx]
      · rw [hmv lastIdx, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Real.norm_eq_abs, abs_pow]
        have hhalf : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
        rw [hhalf, one_div, inv_pow, one_div]
      · intro j _ hj
        have hne : (j : ℕ) ≠ n - 1 := fun h ↦ hj (Fin.ext h)
        rw [hmv j, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        simp
      · intro h
        exact absurd (Finset.mem_univ lastIdx) h
    have hrhs : 0 ≤ 1 / (2 : ℝ) ^ (n - 1) := by positivity
    exact (sq_eq_sq₀ (norm_nonneg _) hrhs).mp hsq
  calc (badDetBidiag n).minSingularValue
      = (badDetBidiag n).minSingularValue * 1 := (mul_one _).symm
    _ ≤ (badDetBidiag n).minSingularValue * ‖v‖ :=
        mul_le_mul_of_nonneg_left hv_ge (badDetBidiag n).minSingularValue_nonneg
    _ ≤ ‖(badDetBidiag n).toEuclideanLin v‖ :=
        (badDetBidiag n).minSingularValue_mul_norm_le v
    _ = 1 / (2 : ℝ) ^ (n - 1) := hnorm_mv

/-- Since `badDetBidiag n` has determinant `1`, its signed smallest singular value also obeys
the exponential upper bound `≤ 1 / 2 ^ (n - 1)`. -/
theorem signedMinSingularValue_badDetBidiag_le {n : ℕ} (hn : 1 ≤ n) :
    signedMinSingularValue (badDetBidiag n) ≤ 1 / (2 : ℝ) ^ (n - 1) := by
  rw [signedMinSingularValue_def, det_badDetBidiag, Real.sign_one, one_mul]
  exact minSingularValue_badDetBidiag_le hn

/-! ### 4. Householder Bidiagonalization and Givens Bulge-Chasing Pipeline -/

/-- Every square upper bidiagonal matrix is upper triangular. -/
theorem isUpperTriangular_of_isUpperBidiagonal {R : Type*} [Zero R] {n : ℕ}
    {B : Matrix (Fin n) (Fin n) R} (hB : B.IsUpperBidiagonal) :
    B.IsUpperTriangular := by
  intro i j hij
  simp only [id_eq] at hij
  exact (Matrix.isUpperBidiagonal_iff.mp hB) i j ⟨by omega, by omega⟩

/-- The determinant of a square upper bidiagonal matrix is the product of its diagonal entries. -/
theorem det_of_isUpperBidiagonal {R : Type*} [CommRing R] {n : ℕ}
    {B : Matrix (Fin n) (Fin n) R} (hB : B.IsUpperBidiagonal) :
    B.det = ∏ j : Fin n, B j j :=
  Matrix.det_of_isUpperTriangular (isUpperTriangular_of_isUpperBidiagonal hB)

/-- The sign of the determinant of a real square upper bidiagonal matrix is the product of the
signs of its diagonal entries. -/
theorem sign_det_of_isUpperBidiagonal {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsUpperBidiagonal) :
    Real.sign B.det = ∏ j : Fin n, Real.sign (B j j) := by
  rw [det_of_isUpperBidiagonal hB, sign_prod]

/-- Determinant-sign formula from an orthogonal bidiagonal reduction `U₀ᵀ * A * V₀ = B₀`:
`Real.sign A.det = U₀.det * V₀.det * ∏ j, Real.sign (B₀ j j)`. -/
theorem sign_det_of_bidiag_reduction {n : ℕ}
    {A B₀ U₀ V₀ : Matrix (Fin n) (Fin n) ℝ}
    (hU₀ : U₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hV₀ : V₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hB₀ : B₀.IsUpperBidiagonal)
    (hred : U₀ᵀ * A * V₀ = B₀) :
    Real.sign A.det = U₀.det * V₀.det * ∏ j : Fin n, Real.sign (B₀ j j) := by
  have hA : A = U₀ * B₀ * V₀ᵀ := by
    have hU1 : U₀ * U₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU₀
    have hV1 : V₀ * V₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV₀
    calc A = (U₀ * U₀ᵀ) * A * (V₀ * V₀ᵀ) := by rw [hU1, hV1, Matrix.one_mul, Matrix.mul_one]
      _ = U₀ * (U₀ᵀ * A * V₀) * V₀ᵀ := by simp only [Matrix.mul_assoc]
      _ = U₀ * B₀ * V₀ᵀ := by rw [hred]
  rw [hA, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, sign_mul, sign_mul,
    sign_det_of_mem_orthogonalGroup hU₀, sign_det_of_mem_orthogonalGroup hV₀,
    sign_det_of_isUpperBidiagonal hB₀]
  ring

/-- Signed smallest singular value formula directly from an orthogonal bidiagonal reduction
`U₀ᵀ * A * V₀ = B₀`, without forming the full singular vector matrices. -/
theorem signedMinSingularValue_of_bidiag_reduction {n : ℕ}
    {A B₀ U₀ V₀ : Matrix (Fin n) (Fin n) ℝ}
    (hU₀ : U₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hV₀ : V₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hB₀ : B₀.IsUpperBidiagonal)
    (hred : U₀ᵀ * A * V₀ = B₀) :
    signedMinSingularValue A =
      U₀.det * V₀.det * (∏ j : Fin n, Real.sign (B₀ j j)) * A.minSingularValue := by
  rw [signedMinSingularValue_def, sign_det_of_bidiag_reduction hU₀ hV₀ hB₀ hred]

/-- Every real Householder reflection lies in the orthogonal group. -/
theorem householder_mem_orthogonalGroup {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.householder v ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  mem_orthogonalGroup_iff_mem_unitaryGroup.mpr (Matrix.householder_mem_unitaryGroup v)

/-- Any finite product of real Householder reflections lies in the orthogonal group. -/
theorem prod_householder_mem_orthogonalGroup {n : ℕ}
    (vs : List (EuclideanSpace ℝ (Fin n))) :
    (vs.map Matrix.householder).prod ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  induction vs with
  | nil => exact one_mem _
  | cons v vs ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_mem (householder_mem_orthogonalGroup v) ih

/-- Determinant parity of a product of nontrivial real Householder reflections:
each reflection contributes a factor `-1`. -/
theorem det_prod_householder {n : ℕ}
    (vs : List (EuclideanSpace ℝ (Fin n))) (hvs : ∀ v ∈ vs, v ≠ 0) :
    ((vs.map Matrix.householder).prod).det = (-1 : ℝ) ^ vs.length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons, List.prod_cons, Matrix.det_mul, List.length_cons, pow_succ',
      Matrix.det_householder_of_ne_zero (hvs v (by simp)),
      ih (fun w hw ↦ hvs w (List.mem_cons_of_mem v hw))]

/-- Every real planar Givens rotation with `c ^ 2 + s ^ 2 = 1` lies in the orthogonal group. -/
theorem givensMatrix_mem_orthogonalGroup {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    Matrix.givensMatrix p q c s ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  have hnorm : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1 := by
    simpa [Real.norm_eq_abs, sq_abs] using hcs
  exact mem_orthogonalGroup_iff_mem_unitaryGroup.mpr
    (Matrix.givensMatrix_mem_unitaryGroup hpq hnorm)

/-- Every real planar Givens rotation with `c ^ 2 + s ^ 2 = 1` has determinant `1`. -/
theorem det_givensMatrix_real {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (Matrix.givensMatrix p q c s).det = 1 := by
  have hnorm : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1 := by
    simpa [Real.norm_eq_abs, sq_abs] using hcs
  exact Matrix.det_givensMatrix hpq hnorm

/-- A finite product of determinant-`1` orthogonal matrices is orthogonal with determinant `1`. -/
theorem prod_mem_orthogonalGroup_and_det_eq_one {n : ℕ}
    (Gs : List (Matrix (Fin n) (Fin n) ℝ))
    (hGs : ∀ G ∈ Gs, G ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ G.det = 1) :
    Gs.prod ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ Gs.prod.det = 1 := by
  induction Gs with
  | nil => exact ⟨one_mem _, Matrix.det_one⟩
  | cons G Gs ih =>
    have hG := hGs G (by simp)
    have hrest := ih (fun H hH ↦ hGs H (List.mem_cons_of_mem G hH))
    rw [List.prod_cons]
    exact ⟨mul_mem hG.1 hrest.1, by rw [Matrix.det_mul, hG.2, hrest.2, mul_one]⟩

/-- Any finite product of real Givens rotations is orthogonal with determinant `1`. -/
theorem prod_givensMatrix_mem_orthogonalGroup_and_det_eq_one {n : ℕ}
    (gs : List (Fin n × Fin n × ℝ × ℝ))
    (hgs : ∀ g ∈ gs, g.1 ≠ g.2.1 ∧ g.2.2.1 ^ 2 + g.2.2.2 ^ 2 = 1) :
    let G := (gs.map fun g ↦ Matrix.givensMatrix g.1 g.2.1 g.2.2.1 g.2.2.2).prod
    G ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ G.det = 1 := by
  refine prod_mem_orthogonalGroup_and_det_eq_one _ fun M hM ↦ ?_
  rcases List.mem_map.mp hM with ⟨g, hg, rfl⟩
  rcases hgs g hg with ⟨hpq, hcs⟩
  exact ⟨givensMatrix_mem_orthogonalGroup hpq hcs, det_givensMatrix_real hpq hcs⟩

/-- One bulge-chasing step `B_k = U_kᵀ * B_{k-1} * V_k` with determinant-`1` orthogonal factors
preserves the determinant, its sign, and all singular values. -/
theorem det_and_sign_det_bulge_step {n : ℕ}
    {B_prev B_next U_k V_k : Matrix (Fin n) (Fin n) ℝ}
    (hUk : U_k ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hVk : V_k ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hdetUk : U_k.det = 1) (hdetVk : V_k.det = 1)
    (hstep : B_next = U_kᵀ * B_prev * V_k) :
    B_next.det = B_prev.det ∧
      Real.sign B_next.det = Real.sign B_prev.det ∧
      ∀ i : ℕ, B_next.toEuclideanLin.singularValues i = B_prev.toEuclideanLin.singularValues i := by
  have hdet : B_next.det = B_prev.det := by
    rw [hstep, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetUk, hdetVk,
      one_mul, mul_one]
  have hU_cols : U_kᵀ.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (transpose_mem_orthogonalGroup hUk)
  have hV_cols : V_kᵀ.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (transpose_mem_orthogonalGroup hVk)
  refine ⟨hdet, congrArg Real.sign hdet, fun i ↦ ?_⟩
  rw [← Matrix.singularValue_def, ← Matrix.singularValue_def, hstep, Matrix.mul_assoc,
    hU_cols.singularValue_mul_left, ← Matrix.transpose_transpose V_k,
    hV_cols.singularValue_mul_transpose_right]

/-- Iterated bulge-chasing invariance: a sequence `B_k = U_kᵀ * B_{k-1} * V_k` driven by
determinant-`1` orthogonal matrices preserves `det B_k = det B_0`,
`Real.sign (det B_k) = Real.sign (det B_0)`, and all singular values for every `k`. -/
theorem det_and_sign_det_bulge_seq {n : ℕ}
    (B U V : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hU : ∀ k, U k ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hV : ∀ k, V k ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hdetU : ∀ k, (U k).det = 1) (hdetV : ∀ k, (V k).det = 1)
    (hstep : ∀ k, B (k + 1) = (U k)ᵀ * B k * V k) (k : ℕ) :
    (B k).det = (B 0).det ∧
      Real.sign (B k).det = Real.sign (B 0).det ∧
      ∀ i : ℕ, (B k).toEuclideanLin.singularValues i = (B 0).toEuclideanLin.singularValues i := by
  induction k with
  | zero => exact ⟨rfl, rfl, fun _ ↦ rfl⟩
  | succ k ih =>
    have h1 := det_and_sign_det_bulge_step (hU k) (hV k) (hdetU k) (hdetV k) (hstep k)
    exact ⟨h1.1.trans ih.1, h1.2.1.trans ih.2.1, fun i ↦ (h1.2.2 i).trans (ih.2.2 i)⟩

/-- Relative diagonal perturbation invariance: perturbing each diagonal entry of an upper
bidiagonal matrix by a relative factor `1 + δ` with `|δ| < 1` leaves `Real.sign B.det`
unchanged. -/
theorem sign_det_eq_of_rel_perturbation {n : ℕ}
    {B B' : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsUpperBidiagonal) (hB' : B'.IsUpperBidiagonal)
    (hrel : ∀ j : Fin n, ∃ δ : ℝ, |δ| < 1 ∧ B' j j = (1 + δ) * B j j) :
    Real.sign B'.det = Real.sign B.det := by
  rw [sign_det_of_isUpperBidiagonal hB', sign_det_of_isUpperBidiagonal hB]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rcases hrel j with ⟨δ, hδ, hBj⟩
  have hpos : 0 < 1 + δ := by
    have hlt := (abs_lt.mp hδ).1
    linarith
  rw [hBj, sign_mul, Real.sign_of_pos hpos, one_mul]

/-- Any two upper bidiagonal matrices with the same diagonal have the same determinant and the
same determinant sign. -/
theorem det_and_sign_det_eq_of_isUpperBidiagonal_diag_eq {n : ℕ}
    {B B' : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsUpperBidiagonal) (hB' : B'.IsUpperBidiagonal)
    (hdiag : ∀ j : Fin n, B' j j = B j j) :
    B'.det = B.det ∧ Real.sign B'.det = Real.sign B.det := by
  have hdet : B'.det = B.det := by
    rw [det_of_isUpperBidiagonal hB', det_of_isUpperBidiagonal hB]
    exact Finset.prod_congr rfl fun j _ ↦ hdiag j
  exact ⟨hdet, congrArg Real.sign hdet⟩

/-- Superdiagonal deflation operator zeroing out the `(i, i + 1)` entry whenever `mask i = true`. -/
def deflateSuperdiag {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (mask : Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦ if (j : ℕ) = (i : ℕ) + 1 ∧ mask i = true then 0 else B i j

/-- Definitional expansion of `deflateSuperdiag`. -/
theorem deflateSuperdiag_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (mask : Fin n → Bool) :
    deflateSuperdiag B mask =
      Matrix.of fun (i j : Fin n) ↦
        if (j : ℕ) = (i : ℕ) + 1 ∧ mask i = true then 0 else B i j := by
  rfl

/-- Entrywise evaluation of `deflateSuperdiag`. -/
@[simp] theorem deflateSuperdiag_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (mask : Fin n → Bool) (i j : Fin n) :
    deflateSuperdiag B mask i j =
      if (j : ℕ) = (i : ℕ) + 1 ∧ mask i = true then 0 else B i j := by
  rfl

/-- Deflating any subset of superdiagonal entries preserves the upper bidiagonal structure. -/
theorem isUpperBidiagonal_deflateSuperdiag {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsUpperBidiagonal) (mask : Fin n → Bool) :
    (deflateSuperdiag B mask).IsUpperBidiagonal := by
  rw [Matrix.isUpperBidiagonal_iff]
  intro i j hij
  rw [deflateSuperdiag_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hij.2)]
  exact (Matrix.isUpperBidiagonal_iff.mp hB) i j hij

/-- Zeroing any subset of superdiagonal entries of an upper bidiagonal matrix preserves its
determinant and determinant sign. -/
theorem det_and_sign_det_deflateSuperdiag {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsUpperBidiagonal) (mask : Fin n → Bool) :
    (deflateSuperdiag B mask).det = B.det ∧
      Real.sign (deflateSuperdiag B mask).det = Real.sign B.det := by
  refine det_and_sign_det_eq_of_isUpperBidiagonal_diag_eq
    hB (isUpperBidiagonal_deflateSuperdiag hB mask) fun j ↦ ?_
  rw [deflateSuperdiag_apply, ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- Complete bidiagonal-reduction and Givens-accumulation SVD pipeline identity:
absorbing the signs of `σt` into `D = diag(sgn(σt))` and reordering by a permutation matrix `P`
produces nonnegative diagonal singular values `S = diag(|σt ∘ π|)` and shows that the final
product `(det U)(det V)` equals `(det U₀)(det V₀) sgn(det B₀)` already known after the initial
bidiagonalization. -/
theorem dbdsqr_pipeline_identities {n : ℕ}
    {A B₀ U₀ V₀ U_G V_G : Matrix (Fin n) (Fin n) ℝ}
    {σt : Fin n → ℝ} (π : Equiv.Perm (Fin n))
    (hU₀ : U₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hV₀ : V₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hB₀ : B₀.IsUpperBidiagonal)
    (hred : U₀ᵀ * A * V₀ = B₀)
    (hUG : U_G ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hVG : V_G ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hdetUG : U_G.det = 1) (hdetVG : V_G.det = 1)
    (hdiag : U_Gᵀ * B₀ * V_G = Matrix.diagonal σt) :
    let Ut := U₀ * U_G
    let Vt := V₀ * V_G
    let D := Matrix.diagonal (fun i ↦ Real.sign (σt i))
    let P := Equiv.Perm.permMatrix ℝ π
    let U := Ut * Pᵀ
    let V := Vt * D * Pᵀ
    let S := P * Matrix.diagonal σt * D * Pᵀ
    S = Matrix.diagonal (fun i ↦ |σt (π i)|) ∧
      U ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      A = U * S * Vᵀ ∧
      ((∀ i, σt i ≠ 0) → V ∈ Matrix.orthogonalGroup (Fin n) ℝ) ∧
      (U₀.det * V₀.det * Real.sign B₀.det =
          U₀.det * V₀.det * Real.sign (Matrix.diagonal σt).det ∧
        U₀.det * V₀.det * Real.sign (Matrix.diagonal σt).det = Ut.det * Vt.det * D.det ∧
        Ut.det * Vt.det * D.det = U.det * V.det) ∧
      signedMinSingularValue A = U₀.det * V₀.det * Real.sign B₀.det * A.minSingularValue := by
  intro Ut Vt D P U V S
  have hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ := Matrix.permMatrix_mem_orthogonalGroup ℝ π
  have hPt : Pᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := transpose_mem_orthogonalGroup hP
  have hPtP : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hP
  have hUt : Ut ∈ Matrix.orthogonalGroup (Fin n) ℝ := mul_mem hU₀ hUG
  have hVt : Vt ∈ Matrix.orthogonalGroup (Fin n) ℝ := mul_mem hV₀ hVG
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin n) ℝ := mul_mem hUt hPt
  have hdiag_abs : Matrix.diagonal σt * D = Matrix.diagonal (fun i ↦ |σt i|) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_sign_eq_abs (σt i)
  have hS : S = Matrix.diagonal (fun i ↦ |σt (π i)|) := by
    change P * Matrix.diagonal σt * D * Pᵀ = Matrix.diagonal (fun i ↦ |σt (π i)|)
    rw [Matrix.mul_assoc P (Matrix.diagonal σt) D, hdiag_abs]
    have hcol : ∀ w : Fin n → ℝ,
        (P * Matrix.diagonal (fun k ↦ |σt k|) * Pᵀ) *ᵥ w =
          (Matrix.diagonal (fun k ↦ |σt (π k)|)) *ᵥ w := by
      intro w
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.transpose_permMatrix, Matrix.permMatrix_mulVec]
      ext k
      simp [Function.comp, Matrix.mulVec_diagonal, Matrix.permMatrix_mulVec]
    exact Matrix.ext_of_mulVec_single fun j ↦ hcol (Pi.single j 1)
  have hdiag_DD : Matrix.diagonal σt * D * D = Matrix.diagonal σt := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [mul_sign_eq_abs, mul_comm, sign_mul_abs]
  have hB₀_eq : B₀ = U_G * Matrix.diagonal σt * V_Gᵀ := by
    have hUG1 : U_G * U_Gᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hUG
    have hVG1 : V_G * V_Gᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hVG
    calc B₀ = (U_G * U_Gᵀ) * B₀ * (V_G * V_Gᵀ) := by
          rw [hUG1, hVG1, Matrix.one_mul, Matrix.mul_one]
      _ = U_G * (U_Gᵀ * B₀ * V_G) * V_Gᵀ := by simp only [Matrix.mul_assoc]
      _ = U_G * Matrix.diagonal σt * V_Gᵀ := by rw [hdiag]
  have hA_eq : A = Ut * Matrix.diagonal σt * Vtᵀ := by
    have hU01 : U₀ * U₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU₀
    have hV01 : V₀ * V₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV₀
    calc A = (U₀ * U₀ᵀ) * A * (V₀ * V₀ᵀ) := by
          rw [hU01, hV01, Matrix.one_mul, Matrix.mul_one]
      _ = U₀ * (U₀ᵀ * A * V₀) * V₀ᵀ := by simp only [Matrix.mul_assoc]
      _ = U₀ * B₀ * V₀ᵀ := by rw [hred]
      _ = U₀ * (U_G * Matrix.diagonal σt * V_Gᵀ) * V₀ᵀ := by rw [hB₀_eq]
      _ = (U₀ * U_G) * Matrix.diagonal σt * (V₀ * V_G)ᵀ := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
  have hrecon : A = U * S * Vᵀ := by
    have hVtrans : Vᵀ = P * D * Vtᵀ := by
      simp only [V, D, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    calc A = Ut * Matrix.diagonal σt * Vtᵀ := hA_eq
      _ = Ut * (Matrix.diagonal σt * D * D) * Vtᵀ := by rw [hdiag_DD]
      _ = Ut * ((Pᵀ * P) * Matrix.diagonal σt * D * (Pᵀ * P) * D) * Vtᵀ := by
          rw [hPtP, Matrix.one_mul, Matrix.mul_one]
      _ = (Ut * Pᵀ) * (P * Matrix.diagonal σt * D * Pᵀ) * (P * D * Vtᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = U * S * Vᵀ := by rw [hVtrans]
  have hV_orth : (∀ i, σt i ≠ 0) → V ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    intro hne
    have hD_orth : D ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      simp only [D, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      ext i j
      rw [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · subst hij
        rcases Real.sign_apply_eq_of_ne_zero (σt i) (hne i) with h | h <;> simp [h]
      · rfl
    exact mul_mem (mul_mem hVt hD_orth) hPt
  have hdetB₀ : B₀.det = (Matrix.diagonal σt).det := by
    rw [hB₀_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetUG, hdetVG,
      one_mul, mul_one]
  have hdetUt : Ut.det = U₀.det := by
    simp [Ut, Matrix.det_mul, hdetUG]
  have hdetVt : Vt.det = V₀.det := by
    simp [Vt, Matrix.det_mul, hdetVG]
  have hdetD : D.det = Real.sign (Matrix.diagonal σt).det := by
    simp [D, Matrix.det_diagonal, sign_prod]
  have hP_sq : P.det * P.det = 1 := by
    rcases det_eq_one_or_neg_one_of_mem_orthogonalGroup hP with h | h <;> simp [h]
  have hchain1 :
      U₀.det * V₀.det * Real.sign B₀.det =
        U₀.det * V₀.det * Real.sign (Matrix.diagonal σt).det := by
    rw [hdetB₀]
  have hchain2 :
      U₀.det * V₀.det * Real.sign (Matrix.diagonal σt).det = Ut.det * Vt.det * D.det := by
    rw [hdetUt, hdetVt, hdetD]
  have hchain3 : Ut.det * Vt.det * D.det = U.det * V.det := by
    simp only [U, V, Matrix.det_mul, Matrix.det_transpose]
    calc Ut.det * Vt.det * D.det
        = Ut.det * Vt.det * D.det * (P.det * P.det) := by rw [hP_sq, mul_one]
      _ = Ut.det * P.det * (Vt.det * D.det * P.det) := by ring
  have hχ : signedMinSingularValue A =
      U₀.det * V₀.det * Real.sign B₀.det * A.minSingularValue := by
    rw [signedMinSingularValue_of_bidiag_reduction hU₀ hV₀ hB₀ hred,
      sign_det_of_isUpperBidiagonal hB₀]
  exact ⟨hS, hU_orth, hrecon, hV_orth, ⟨hchain1, hchain2, hchain3⟩, hχ⟩

/-! ### 5. Singular Value Perturbation Bound (Weyl Inequality) -/

/-- Weyl singular value perturbation bound: adding a perturbation matrix `E` changes every
singular value of `A` by at most the Euclidean operator norm of `E`. -/
theorem abs_singularValues_add_sub_le {n : ℕ} (A E : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    |(A + E).toEuclideanLin.singularValues i - A.toEuclideanLin.singularValues i| ≤
      ‖LinearMap.toContinuousLinearMap E.toEuclideanLin‖ := by
  have h := LinearMap.abs_singularValues_sub_singularValues_le
    (A + E).toEuclideanLin A.toEuclideanLin i
  have hsub : (A + E).toEuclideanLin - A.toEuclideanLin = E.toEuclideanLin := by
    rw [map_add, add_sub_cancel_left]
  rwa [hsub] at h

/-- Specialization of the Weyl perturbation bound to the smallest singular value. -/
theorem abs_minSingularValue_add_sub_le {n : ℕ} (A E : Matrix (Fin n) (Fin n) ℝ) :
    |(A + E).minSingularValue - A.minSingularValue| ≤
      ‖LinearMap.toContinuousLinearMap E.toEuclideanLin‖ := by
  simpa only [Matrix.minSingularValue_def] using
    abs_singularValues_add_sub_le A E (Fintype.card (Fin n) - 1)

/-- Backward-stability singular value error bound: if a computed SVD corresponds to the exact
singular values of `A + E` with `‖E‖ ≤ c * ‖A‖ * ε`, then each singular value differs by at
most `c * ‖A‖ * ε`. -/
theorem abs_singularValues_add_sub_le_of_backward_error {n : ℕ}
    (A E : Matrix (Fin n) (Fin n) ℝ) {c ε : ℝ}
    (hE : ‖LinearMap.toContinuousLinearMap E.toEuclideanLin‖ ≤
      c * ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖ * ε)
    (i : ℕ) :
    |(A + E).toEuclideanLin.singularValues i - A.toEuclideanLin.singularValues i| ≤
      c * ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖ * ε :=
  (abs_singularValues_add_sub_le A E i).trans hE

/-- When a perturbation preserves the determinant sign, `signedMinSingularValue` is `1`-Lipschitz
with respect to the Euclidean operator norm. -/
theorem abs_signedMinSingularValue_add_sub_le_of_sign_det_eq {n : ℕ}
    {A E : Matrix (Fin n) (Fin n) ℝ} (hsgn : Real.sign (A + E).det = Real.sign A.det) :
    |signedMinSingularValue (A + E) - signedMinSingularValue A| ≤
      ‖LinearMap.toContinuousLinearMap E.toEuclideanLin‖ := by
  rw [signedMinSingularValue_def, signedMinSingularValue_def, hsgn, ← mul_sub, abs_mul]
  have habs_le : |Real.sign A.det| ≤ 1 := by
    rcases Real.sign_apply_eq A.det with h | h | h <;> simp [h]
  calc |Real.sign A.det| * |(A + E).minSingularValue - A.minSingularValue|
      ≤ 1 * |(A + E).minSingularValue - A.minSingularValue| :=
        mul_le_mul_of_nonneg_right habs_le (abs_nonneg _)
    _ = |(A + E).minSingularValue - A.minSingularValue| := one_mul _
    _ ≤ ‖LinearMap.toContinuousLinearMap E.toEuclideanLin‖ :=
        abs_minSingularValue_add_sub_le A E

end Papers.arxiv_2208_05954
