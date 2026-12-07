module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Song, Yong Xia, Jinyang Zheng, "On
   globally solving nonconvex trust region subproblem via projected gradient method",
   arXiv:2207.05597, https://arxiv.org/abs/2207.05597. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05597.LiftedGlobalConvergence

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Case Dichotomy and Well-Case Local Descent of (PG)

Case dichotomy between the well case and the ill case for `(TRS)`, spectral eigenspace projections
for real symmetric matrices, and one-step linear objective descent of projected gradient sequences
`(PG)` in the well case (`-λ₁ < λ*` and Hard Case II).

## Main declarations

- **Case dichotomy**: `isTrsGlobalMin_unique_lam`, `isWellCase_iff_not_isIllCase`.
- **Spectral projections & gap**: `minEigProj`, `orthMinEigProj`, `spectralGap`.
- **Well-case local linear descent**: `linear_step_of_gt_neg_minEig`,
  `linear_step_of_isHardCaseII`.

## Source correspondence

- `TRS_Solving_0711.tex` (`arXiv:2207.05597v1`):
  - Section 2.1 & Lemma 2.2 (lines 225–232).

## Formalization Notes

None.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2207_05597

section CaseDichotomy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma two_mul_trsObj_sub_of_kkt_kkt {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {c : ι → ℝ} {x₁ x₂ : EuclideanSpace ℝ ι} {lam₁ lam₂ : ℝ}
    (hKKT₁ : IsTrsKKT H c x₁ lam₁) (hKKT₂ : IsTrsKKT H c x₂ lam₂) :
    2 * (trsObj H c x₂ - trsObj H c x₁) = (lam₁ - lam₂) * (1 - inner ℝ x₁ x₂) := by
  have h1 := trsObj_sub_eq_of_kkt hH hKKT₁ x₂
  have h2 := trsObj_sub_eq_of_kkt hH hKKT₂ x₁
  have hneg : x₁.ofLp - x₂.ofLp = -(x₂.ofLp - x₁.ofLp) := by abel
  have hq1 : dotProduct (x₂.ofLp - x₁.ofLp) ((H + lam₁ • 1).mulVec (x₂.ofLp - x₁.ofLp)) =
      dotProduct (x₂.ofLp - x₁.ofLp) (H.mulVec (x₂.ofLp - x₁.ofLp)) + lam₁ * ‖x₂ - x₁‖ ^ 2 := by
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      norm_euclidean_sq]
    rfl
  have hq2 : dotProduct (x₁.ofLp - x₂.ofLp) ((H + lam₂ • 1).mulVec (x₁.ofLp - x₂.ofLp)) =
      dotProduct (x₂.ofLp - x₁.ofLp) (H.mulVec (x₂.ofLp - x₁.ofLp)) + lam₂ * ‖x₂ - x₁‖ ^ 2 := by
    rw [hneg, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, add_mulVec, smul_mulVec,
      one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, norm_euclidean_sq]
    rfl
  rw [hq1] at h1
  rw [hq2] at h2
  rw [isTrsKKT_iff] at hKKT₁ hKKT₂
  have hc1 : lam₁ * ‖x₁‖ ^ 2 = lam₁ := by
    have : lam₁ * (‖x₁‖ - 1) * (‖x₁‖ + 1) = 0 := by rw [hKKT₁.2.2.2, zero_mul]
    linarith
  have hc2 : lam₂ * ‖x₂‖ ^ 2 = lam₂ := by
    have : lam₂ * (‖x₂‖ - 1) * (‖x₂‖ + 1) = 0 := by rw [hKKT₂.2.2.2, zero_mul]
    linarith
  have hdist : ‖x₂ - x₁‖ ^ 2 = ‖x₂‖ ^ 2 - 2 * inner ℝ x₁ x₂ + ‖x₁‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  rw [hdist] at h1 h2
  linarith

/-- All global minimizers of `(TRS)` share the same unique KKT multiplier. -/
lemma isTrsGlobalMin_unique_lam {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {c : ι → ℝ} {x₁ x₂ : EuclideanSpace ℝ ι} {lam₁ lam₂ : ℝ}
    (hg₁ : IsTrsGlobalMin H c x₁) (hKKT₁ : IsTrsKKT H c x₁ lam₁)
    (hg₂ : IsTrsGlobalMin H c x₂) (hKKT₂ : IsTrsKKT H c x₂ lam₂) :
    lam₁ = lam₂ := by
  have hKKT₁' := hKKT₁
  have hval : trsObj H c x₁ = trsObj H c x₂ :=
    le_antisymm (hg₁.2 x₂ hg₂.1) (hg₂.2 x₁ hg₁.1)
  have hprod := two_mul_trsObj_sub_of_kkt_kkt hH hKKT₁ hKKT₂
  rw [hval, sub_self, mul_zero] at hprod
  rcases mul_eq_zero.mp hprod.symm with hlam | hinner
  · exact sub_eq_zero.mp hlam
  · have hinner_eq : inner ℝ x₁ x₂ = 1 := by linarith
    rw [isTrsKKT_iff] at hKKT₁ hKKT₂
    have hnorm_sq : ‖x₁ - x₂‖ ^ 2 = 0 := by
      have hnn : 0 ≤ ‖x₁‖ ^ 2 - 2 * inner ℝ x₁ x₂ + ‖x₂‖ ^ 2 := by
        rw [← norm_sub_sq_real]; exact sq_nonneg _
      have hx1_sq : ‖x₁‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x₁, hKKT₁.2.2.1]
      have hx2_sq : ‖x₂‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x₂, hKKT₂.2.2.1]
      rw [norm_sub_sq_real]
      linarith only [hnn, hinner_eq, hx1_sq, hx2_sq]
    have hx_eq : x₁ = x₂ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))
    subst hx_eq
    exact hKKT₁'.unique_lam hKKT₂

omit [DecidableEq ι] in
private lemma norm_pinv_mul_self_mulVec_le (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ‖WithLp.toLp 2 ((M.pinv * M).mulVec x.ofLp)‖ ≤ ‖x‖ := by
  classical
  let P := M.pinv * M
  have hmp := Matrix.isMoorePenroseInverse_pinv M
  have hidem : P * P = P := by
    calc
      P * P = M.pinv * (M * M.pinv * M) := by simp [P, Matrix.mul_assoc]
      _ = P := by rw [hmp.1]
  have hsym : Pᵀ = P := by
    have hh := hmp.2.2.2
    simpa [P, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hh
  have horth : dotProduct (P.mulVec x.ofLp) (x.ofLp - P.mulVec x.ofLp) = 0 := by
    calc
      dotProduct (P.mulVec x.ofLp) (x.ofLp - P.mulVec x.ofLp)
          = dotProduct (x.ofLp ᵥ* Pᵀ) (x.ofLp - P.mulVec x.ofLp) := by
            rw [← mulVec_transpose, transpose_transpose]
      _ = dotProduct x.ofLp (P.mulVec (x.ofLp - P.mulVec x.ofLp)) := by
            rw [hsym, ← dotProduct_mulVec]
      _ = dotProduct x.ofLp ((P - P * P).mulVec x.ofLp) := by
            rw [sub_mulVec, mulVec_sub, mulVec_mulVec]
      _ = 0 := by rw [hidem, sub_self, zero_mulVec, dotProduct_zero]
  have hpyth : dotProduct x.ofLp x.ofLp =
      dotProduct (P.mulVec x.ofLp) (P.mulVec x.ofLp) +
        dotProduct (x.ofLp - P.mulVec x.ofLp) (x.ofLp - P.mulVec x.ofLp) := by
    have hdecomp : x.ofLp = P.mulVec x.ofLp + (x.ofLp - P.mulVec x.ofLp) := by abel
    conv_lhs => rw [hdecomp]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, horth,
      dotProduct_comm (x.ofLp - P.mulVec x.ofLp) (P.mulVec x.ofLp), horth]
    ring
  have hrem_nn : 0 ≤ dotProduct (x.ofLp - P.mulVec x.ofLp) (x.ofLp - P.mulVec x.ofLp) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hsq : ‖WithLp.toLp 2 (P.mulVec x.ofLp)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_euclidean_sq, norm_euclidean_sq]
    linarith
  nlinarith [norm_nonneg (WithLp.toLp 2 (P.mulVec x.ofLp)), norm_nonneg x]

/-- Exhaustive dichotomy between the well case and the ill case for `(TRS)`. -/
theorem isWellCase_iff_not_isIllCase [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (c : ι → ℝ) :
    IsWellCase H c ↔ ¬ IsIllCase H c := by
  constructor
  · rintro (heasy | hhardI | hhardII) hill
    · exact heasy hill.1
    · rcases hill.2.1 with ⟨x, lam, hgmin, hKKT, hlam⟩
      have hlt := hhardI.2 x lam hgmin hKKT
      linarith
    · have hlt := hhardII.2.2
      have heq := hill.2.2
      linarith
  · intro hnotIll
    rw [isWellCase_def]
    by_cases hhard : IsHardCase H c
    · right
      by_cases hI : ∀ x lam, IsTrsGlobalMin H c x → IsTrsKKT H c x lam → -minEig H < lam
      · exact Or.inl ⟨hhard, hI⟩
      · right
        push Not at hI
        obtain ⟨x, lam, hgmin, hKKT, hlam_le⟩ := hI
        obtain ⟨lam', hKKT', hlam_ge⟩ := exists_kkt_ge_neg_minEig_of_isTrsGlobalMin hH hgmin
        have hlam_eq : lam = -minEig H := by
          have := hKKT.unique_lam hKKT'
          linarith
        have hKKT_c := hKKT
        rw [isTrsKKT_iff] at hKKT_c
        have hc_eq : c = (H - minEig H • 1).mulVec (-x.ofLp) := by
          ext i
          have hi := congrFun hKKT_c.2.1 i
          rw [hlam_eq] at hi
          simp only [add_mulVec, neg_smul, neg_mulVec, Pi.add_apply, Pi.neg_apply] at hi
          simp only [sub_mulVec, mulVec_neg, Pi.neg_apply, Pi.sub_apply]
          linarith only [hi]
        have hpinv_le : ‖WithLp.toLp 2 ((H - minEig H • 1).pinv.mulVec c)‖ ≤ 1 := by
          have heq : WithLp.toLp 2 ((H - minEig H • 1).pinv.mulVec c) =
              -WithLp.toLp 2 (((H - minEig H • 1).pinv * (H - minEig H • 1)).mulVec x.ofLp) := by
            ext i
            simp [hc_eq, mulVec_neg, mulVec_mulVec]
          rw [heq, norm_neg]
          exact (norm_pinv_mul_self_mulVec_le (H - minEig H • 1) x).trans hKKT_c.2.2.1
        have hpinv_ne : ‖WithLp.toLp 2 ((H - minEig H • 1).pinv.mulVec c)‖ ≠ 1 :=
          fun heq1 ↦ hnotIll ⟨hhard, ⟨x, lam, hgmin, hKKT, hlam_eq⟩, heq1⟩
        exact ⟨hhard, ⟨x, lam, hgmin, hKKT, hlam_eq⟩, lt_of_le_of_ne hpinv_le hpinv_ne⟩
    · exact Or.inl hhard

end CaseDichotomy

/-! ### Spectral Orthogonal Decomposition and Local Descent Bounds (Lemma 2.2) -/

section LocalDescentTools

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma shifted_minEig_decomp {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
    H - minEig H • 1 = U * Matrix.diagonal (fun i ↦ hH.eigenvalues i - minEig H) * Uᵀ := by
  intro U
  obtain ⟨_, hUUt, hdecomp⟩ := isHermitian_spectral_real hH
  have h1 : minEig H • (1 : Matrix ι ι ℝ) = U * Matrix.diagonal (fun _ ↦ minEig H) * Uᵀ := by
    calc
      minEig H • (1 : Matrix ι ι ℝ) = minEig H • (U * Uᵀ) := by rw [hUUt]
      _ = U * (minEig H • (1 : Matrix ι ι ℝ)) * Uᵀ := by
          simp
      _ = U * Matrix.diagonal (fun _ ↦ minEig H) * Uᵀ := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  calc
    H - minEig H • 1
        = U * Matrix.diagonal hH.eigenvalues * Uᵀ -
            U * Matrix.diagonal (fun _ ↦ minEig H) * Uᵀ := by
          rw [← hdecomp, ← h1]
    _ = U * (Matrix.diagonal hH.eigenvalues - Matrix.diagonal (fun _ ↦ minEig H)) * Uᵀ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    _ = U * Matrix.diagonal (fun i ↦ hH.eigenvalues i - minEig H) * Uᵀ := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]

/-- Orthogonal projection onto the minimum eigenspace of a real symmetric matrix `H`. -/
@[expose] noncomputable def minEigProj {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (w : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  WithLp.toLp 2 (U.mulVec (fun i ↦ if hH.eigenvalues i = minEig H then Uᵀ.mulVec w.ofLp i else 0))

lemma minEigProj_def {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (w : EuclideanSpace ℝ ι) :
    minEigProj hH w =
      let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
      WithLp.toLp 2
        (U.mulVec (fun i ↦ if hH.eigenvalues i = minEig H then Uᵀ.mulVec w.ofLp i else 0)) := rfl

/-- Orthogonal projection onto the orthogonal complement of the minimum eigenspace of `H`. -/
@[expose] noncomputable def orthMinEigProj {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (w : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  WithLp.toLp 2 (U.mulVec (fun i ↦ if hH.eigenvalues i = minEig H then 0 else Uᵀ.mulVec w.ofLp i))

lemma orthMinEigProj_def {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (w : EuclideanSpace ℝ ι) :
    orthMinEigProj hH w =
      let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
      WithLp.toLp 2
        (U.mulVec (fun i ↦ if hH.eigenvalues i = minEig H then 0 else Uᵀ.mulVec w.ofLp i)) := rfl

lemma minEigProj_add_orthMinEigProj {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (w : EuclideanSpace ℝ ι) :
    minEigProj hH w + orthMinEigProj hH w = w := by
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  obtain ⟨_, hUUt, _⟩ := isHermitian_spectral_real hH
  ext k
  have hsum_vec :
      (fun i ↦ if hH.eigenvalues i = minEig H then Uᵀ.mulVec w.ofLp i else 0) +
      (fun i ↦ if hH.eigenvalues i = minEig H then 0 else Uᵀ.mulVec w.ofLp i) =
      Uᵀ.mulVec w.ofLp := by
    ext i
    by_cases hi : hH.eigenvalues i = minEig H <;> simp [hi]
  have hmul : U.mulVec ((fun i ↦ if hH.eigenvalues i = minEig H then Uᵀ.mulVec w.ofLp i else 0) +
      (fun i ↦ if hH.eigenvalues i = minEig H then 0 else Uᵀ.mulVec w.ofLp i)) = w.ofLp := by
    rw [hsum_vec, mulVec_mulVec, hUUt, one_mulVec]
  simpa [minEigProj, orthMinEigProj, mulVec_add] using congrFun hmul k

lemma minEigProj_sub {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (u v : EuclideanSpace ℝ ι) :
    minEigProj hH (u - v) = minEigProj hH u - minEigProj hH v := by
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  ext k
  dsimp only [minEigProj]
  have hvec :
      (fun i ↦ if hH.eigenvalues i = minEig H then Uᵀ.mulVec (u - v).ofLp i else 0) =
      (fun i ↦ if hH.eigenvalues i = minEig H then Uᵀ.mulVec u.ofLp i else 0) -
      (fun i ↦ if hH.eigenvalues i = minEig H then Uᵀ.mulVec v.ofLp i else 0) := by
    ext i
    rw [WithLp.ofLp_sub, mulVec_sub, Pi.sub_apply, Pi.sub_apply]
    by_cases hi : hH.eigenvalues i = minEig H <;> simp [hi]
  rw [hvec, mulVec_sub]
  rfl

lemma minEigProj_zero {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    minEigProj hH 0 = 0 := by
  have h := minEigProj_sub hH 0 0
  rwa [sub_self, sub_self] at h

lemma minEigProj_neg {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (v : EuclideanSpace ℝ ι) :
    minEigProj hH (-v) = -minEigProj hH v := by
  have h := minEigProj_sub hH 0 v
  rwa [zero_sub, minEigProj_zero, zero_sub] at h

lemma inner_minEigProj_orthMinEigProj {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (u v : EuclideanSpace ℝ ι) :
    inner ℝ (minEigProj hH u) (orthMinEigProj hH v) = 0 := by
  obtain ⟨hUtU, _, _⟩ := isHermitian_spectral_real hH
  rw [inner_euclidean_eq_dotProduct]
  dsimp only [minEigProj, orthMinEigProj]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, mulVec_mulVec, hUtU, one_mulVec]
  simp only [dotProduct]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : hH.eigenvalues i = minEig H <;> simp [hi]

lemma norm_sq_eq_minEigProj_add_orthMinEigProj {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (w : EuclideanSpace ℝ ι) :
    ‖w‖ ^ 2 = ‖minEigProj hH w‖ ^ 2 + ‖orthMinEigProj hH w‖ ^ 2 := by
  conv_lhs => rw [← minEigProj_add_orthMinEigProj hH w]
  rw [norm_add_sq_real, inner_minEigProj_orthMinEigProj]
  ring

lemma shifted_mulVec_minEigProj {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (w : EuclideanSpace ℝ ι) :
    (H - minEig H • 1).mulVec (minEigProj hH w).ofLp = 0 := by
  obtain ⟨hUtU, _, _⟩ := isHermitian_spectral_real hH
  have hU_id : ∀ x : ι → ℝ,
      (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ.mulVec
        ((hH.eigenvectorUnitary : Matrix ι ι ℝ).mulVec x) = x := by
    intro x; rw [mulVec_mulVec, hUtU, one_mulVec]
  have hB_decomp := shifted_minEig_decomp hH
  dsimp only at hB_decomp
  dsimp only [minEigProj]
  rw [hB_decomp, ← mulVec_mulVec, ← mulVec_mulVec, hU_id]
  have hdiag0 : Matrix.diagonal (fun i ↦ hH.eigenvalues i - minEig H) *ᵥ
      (fun i ↦ if hH.eigenvalues i = minEig H then
        (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ.mulVec w.ofLp i else 0) = 0 := by
    ext i
    by_cases hi : hH.eigenvalues i = minEig H <;> simp [Matrix.mulVec_diagonal, hi]
  rw [hdiag0, mulVec_zero]

lemma shifted_mulVec_orthMinEigProj {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (w : EuclideanSpace ℝ ι) :
    (H - minEig H • 1).mulVec (orthMinEigProj hH w).ofLp =
      (H - minEig H • 1).mulVec w.ofLp := by
  have h1 := congrArg (H - minEig H • 1).mulVec
    (congrArg WithLp.ofLp (minEigProj_add_orthMinEigProj hH w))
  rw [WithLp.ofLp_add, mulVec_add, shifted_mulVec_minEigProj, zero_add] at h1
  exact h1

lemma minEigProj_shifted_mulVec {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (v : ι → ℝ) :
    minEigProj hH (WithLp.toLp 2 ((H - minEig H • 1).mulVec v)) = 0 := by
  obtain ⟨hUtU, _, _⟩ := isHermitian_spectral_real hH
  have hU_id : ∀ x : ι → ℝ,
      (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ.mulVec
        ((hH.eigenvectorUnitary : Matrix ι ι ℝ).mulVec x) = x := by
    intro x; rw [mulVec_mulVec, hUtU, one_mulVec]
  have hB_decomp := shifted_minEig_decomp hH
  dsimp only at hB_decomp
  ext k
  dsimp only [minEigProj]
  have hinner : (fun i ↦ if hH.eigenvalues i = minEig H then
      (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ.mulVec
        ((H - minEig H • 1).mulVec v) i else 0) = 0 := by
    ext i
    rw [hB_decomp, ← mulVec_mulVec, ← mulVec_mulVec, hU_id, Matrix.mulVec_diagonal]
    by_cases hi : hH.eigenvalues i = minEig H <;> simp [hi]
  rw [hinner, mulVec_zero]
  rfl

lemma minEigProj_pinv_mulVec {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (v : ι → ℝ) :
    minEigProj hH (WithLp.toLp 2 ((H - minEig H • 1).pinv.mulVec v)) = 0 := by
  let M := H - minEig H • 1
  have hM : M.IsHermitian := by
    simpa [M, sub_eq_add_neg, neg_smul] using shifted_isHermitian hH (-minEig H)
  have hMt : Mᵀ = M := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  have hpinv_range : M.pinv = M * (M.pinvᵀ * M.pinv) := by
    have h1 : (M.pinv * M)ᵀ = M.pinv * M := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        M.isHermitian_pinv_mul.eq
    calc
      M.pinv = (M.pinv * M) * M.pinv := M.pinv_mul_self_mul_pinv.symm
      _ = (M.pinv * M)ᵀ * M.pinv := by rw [h1]
      _ = (Mᵀ * M.pinvᵀ) * M.pinv := by rw [Matrix.transpose_mul]
      _ = M * (M.pinvᵀ * M.pinv) := by rw [hMt, Matrix.mul_assoc]
  have hv : M.pinv.mulVec v = M.mulVec ((M.pinvᵀ * M.pinv).mulVec v) := by
    conv_lhs => rw [hpinv_range]
    rw [mulVec_mulVec]
  dsimp only [M] at hv
  rw [hv]
  exact minEigProj_shifted_mulVec hH _

/-- Positive spectral gap between `minEig H` and all strictly larger eigenvalues of `H`
(defaulting to `1` when all eigenvalues equal `minEig H`). -/
@[expose] noncomputable def spectralGap {H : Matrix ι ι ℝ} (hH : H.IsHermitian) : ℝ :=
  if h : (Finset.univ.filter fun i ↦ minEig H < hH.eigenvalues i).Nonempty then
    (Finset.univ.filter fun i ↦ minEig H < hH.eigenvalues i).inf' h
      (fun i ↦ hH.eigenvalues i - minEig H)
  else 1

lemma spectralGap_pos {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    0 < spectralGap hH := by
  dsimp only [spectralGap]
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    intro i hi
    rw [Finset.mem_filter] at hi
    linarith [hi.2]
  · exact zero_lt_one

private lemma spectralGap_le_sub {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {i : ι} (hi : hH.eigenvalues i ≠ minEig H) :
    spectralGap hH ≤ hH.eigenvalues i - minEig H := by
  have hlt : minEig H < hH.eigenvalues i :=
    lt_of_le_of_ne (minEig_le_eigenvalues hH i) (Ne.symm hi)
  have hmem : i ∈ Finset.univ.filter fun j ↦ minEig H < hH.eigenvalues j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
  have hne : (Finset.univ.filter fun j ↦ minEig H < hH.eigenvalues j).Nonempty := ⟨i, hmem⟩
  dsimp only [spectralGap]
  rw [dite_eq_left hne]
  exact Finset.inf'_le _ hmem

lemma spectralGap_mul_norm_orth_sq_le {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (w : EuclideanSpace ℝ ι) :
    spectralGap hH * ‖orthMinEigProj hH w‖ ^ 2 ≤
      dotProduct w.ofLp ((H - minEig H • 1).mulVec w.ofLp) := by
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  obtain ⟨hUtU, hUUt, _⟩ := isHermitian_spectral_real hH
  have horth_norm : ‖orthMinEigProj hH w‖ ^ 2 =
      ∑ i, (if hH.eigenvalues i = minEig H then 0 else Uᵀ.mulVec w.ofLp i) ^ 2 := by
    rw [norm_euclidean_sq]
    dsimp only [orthMinEigProj]
    rw [dotProduct_orthogonal_mulVec hUtU]
    simp only [dotProduct, pow_two, U]
  have hquad : dotProduct w.ofLp ((H - minEig H • 1).mulVec w.ofLp) =
      ∑ i, (hH.eigenvalues i - minEig H) * (Uᵀ.mulVec w.ofLp i) ^ 2 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      quadForm_spectral hH]
    have hnorm : dotProduct w.ofLp w.ofLp = ∑ i, (Uᵀ.mulVec w.ofLp i) ^ 2 := by
      have ho := dotProduct_orthogonal_mulVec hUtU (Uᵀ.mulVec w.ofLp)
      rw [mulVec_mulVec, hUUt, one_mulVec] at ho
      rw [ho]
      simp [dotProduct, pow_two]
    rw [hnorm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [horth_norm, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : hH.eigenvalues i = minEig H
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right (spectralGap_le_sub hH hi) (sq_nonneg _)

lemma spectralGap_mul_norm_orth_le {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (w : EuclideanSpace ℝ ι) :
    spectralGap hH * ‖orthMinEigProj hH w‖ ≤
      ‖WithLp.toLp 2 ((H - minEig H • 1).mulVec w.ofLp)‖ := by
  have hgap_pos := spectralGap_pos hH
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  obtain ⟨hUtU, _, _⟩ := isHermitian_spectral_real hH
  have hB_decomp := shifted_minEig_decomp hH
  dsimp only at hB_decomp
  have horth_norm : ‖orthMinEigProj hH w‖ ^ 2 =
      ∑ i, (if hH.eigenvalues i = minEig H then 0 else Uᵀ.mulVec w.ofLp i) ^ 2 := by
    rw [norm_euclidean_sq]
    dsimp only [orthMinEigProj]
    rw [dotProduct_orthogonal_mulVec hUtU]
    simp only [dotProduct, pow_two, U]
  have hBw_norm : ‖WithLp.toLp 2 ((H - minEig H • 1).mulVec w.ofLp)‖ ^ 2 =
      ∑ i, ((hH.eigenvalues i - minEig H) * Uᵀ.mulVec w.ofLp i) ^ 2 := by
    rw [norm_euclidean_sq]
    dsimp only
    rw [hB_decomp, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_orthogonal_mulVec hUtU]
    simp only [dotProduct, Matrix.mulVec_diagonal, pow_two]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsq : (spectralGap hH * ‖orthMinEigProj hH w‖) ^ 2 ≤
      ‖WithLp.toLp 2 ((H - minEig H • 1).mulVec w.ofLp)‖ ^ 2 := by
    rw [mul_pow, horth_norm, hBw_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : hH.eigenvalues i = minEig H
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      have hle := spectralGap_le_sub hH hi
      have hsq_gap : spectralGap hH ^ 2 ≤ (hH.eigenvalues i - minEig H) ^ 2 :=
        pow_le_pow_left₀ hgap_pos.le hle 2
      exact (mul_le_mul_of_nonneg_right hsq_gap (sq_nonneg _)).trans_eq (by ring)
  nlinarith [norm_nonneg (orthMinEigProj hH w),
    norm_nonneg (WithLp.toLp 2 ((H - minEig H • 1).mulVec w.ofLp))]

lemma opNormMat_mulVec_le (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ‖WithLp.toLp 2 (M.mulVec v.ofLp)‖ ≤ opNormMat M * ‖v‖ := by
  rw [opNormMat_def]
  exact M.l2_opNorm_mulVec v

omit [Fintype ι] [DecidableEq ι] in
private lemma c_norm_sq_add_norm_sub_sq_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (u v : E) :
    (c / 2) * ‖v‖ ^ 2 ≤ c * ‖u‖ ^ 2 + ‖u - v‖ ^ 2 := by
  have hcs : inner ℝ u v ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
  rw [norm_sub_sq_real]
  have h1c_pos : 0 < 1 + c := by linarith only [hc0]
  have hsq1 : 0 ≤ ((1 + c) * ‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (c * (1 - c) / 2) * ‖v‖ ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg hc0 (sub_nonneg.mpr hc1)) two_pos.le) (sq_nonneg _)
  have hcs_term : 0 ≤ 2 * (1 + c) * (‖u‖ * ‖v‖ - inner ℝ u v) :=
    mul_nonneg (mul_nonneg two_pos.le h1c_pos.le) (sub_nonneg.mpr hcs)
  have hid :
      (1 + c) * (c * ‖u‖ ^ 2 + (‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2) - (c / 2) * ‖v‖ ^ 2) =
        ((1 + c) * ‖u‖ - ‖v‖) ^ 2 + (c * (1 - c) / 2) * ‖v‖ ^ 2 +
          2 * (1 + c) * (‖u‖ * ‖v‖ - inner ℝ u v) := by ring
  have hprod_nn :
      0 ≤ (1 + c) * (c * ‖u‖ ^ 2 + (‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2) - (c / 2) * ‖v‖ ^ 2) := by
    linarith only [hid, hsq1, hsq2, hcs_term]
  have hdiff_nn : 0 ≤ c * ‖u‖ ^ 2 + (‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2) - (c / 2) * ‖v‖ ^ 2 :=
    nonneg_of_mul_nonneg_right hprod_nn h1c_pos
  linarith only [hdiff_nn]

omit [DecidableEq ι] in
private lemma pgStep_eq_scaled_step {H : Matrix ι ι ℝ} (c : ι → ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ ι) :
    let s := x - η • trsGrad H c x
    let α := (max 1 ‖s‖)⁻¹
    0 < α ∧ α ≤ 1 ∧ pgStep H c η x = α • s := by
  intro s α
  have hmax_ge1 : 1 ≤ max 1 ‖s‖ := le_max_left 1 ‖s‖
  have hmax_pos : 0 < max 1 ‖s‖ := zero_lt_one.trans_le hmax_ge1
  refine ⟨inv_pos.mpr hmax_pos, inv_le_one_of_one_le₀ hmax_ge1, ?_⟩
  rw [pgStep_eq_ite]
  dsimp only [α, s]
  by_cases hs : ‖x - η • trsGrad H c x‖ ≤ 1
  · rw [ite_eq_left hs, max_eq_left hs, inv_one, one_smul]
  · rw [ite_eq_right hs, max_eq_right (le_of_not_ge hs)]

omit [DecidableEq ι] in
private lemma norm_scaled_step_sub_ge_of_orth_nonzero
    {vStar u x : EuclideanSpace ℝ ι} (hv_ne : vStar ≠ 0) (hvu : inner ℝ vStar u = 0)
    (hx_ball : ‖x‖ ≤ 1) (hvx : (3 / 4) * ‖vStar‖ ^ 2 ≤ inner ℝ vStar x)
    {a b S : ℝ} (hb : 0 < b) (hS_pos : 0 < S)
    (hS_ge : max 1 ‖a • x - b • u‖ ≤ S) :
    let s := a • x - b • u
    let x' := (max 1 ‖s‖)⁻¹ • s
    ((min 1 ((9 / 16) * ‖vStar‖ ^ 2) / 2) * (b / S) ^ 2) * ‖u‖ ^ 2 ≤ ‖x' - x‖ ^ 2 := by
  intro s x'
  have hv_pos : 0 < ‖vStar‖ := norm_pos_iff.mpr hv_ne
  have hmax_ge1 : 1 ≤ max 1 ‖s‖ := le_max_left 1 ‖s‖
  have hmax_pos : 0 < max 1 ‖s‖ := zero_lt_one.trans_le hmax_ge1
  set α := (max 1 ‖s‖)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr hmax_pos
  have hα_ge : b / S ≤ α * b := by
    have h1 : S⁻¹ ≤ α := inv_anti₀ hmax_pos hS_ge
    rw [div_eq_mul_inv, mul_comm b S⁻¹]
    exact mul_le_mul_of_nonneg_right h1 hb.le
  set tv := inner ℝ vStar x / ‖vStar‖ ^ 2
  have htv_ge : 3 / 4 ≤ tv := by
    rw [le_div_iff₀ (sq_pos_of_pos hv_pos)]
    linarith
  let xv := tv • vStar
  let xperp := x - xv
  have hperp_v : inner ℝ vStar xperp = 0 := by
    dsimp [xperp, xv, tv]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hv_pos.ne']
    ring
  have horth_xx : inner ℝ xv xperp = 0 := by
    dsimp [xv]; rw [real_inner_smul_left, hperp_v, mul_zero]
  have hsum_x : xv + xperp = x := by dsimp [xperp]; abel
  have hpyth_x : ‖xv‖ ^ 2 + ‖xperp‖ ^ 2 ≤ 1 := by
    have h1 : ‖x‖ ^ 2 = ‖xv‖ ^ 2 + ‖xperp‖ ^ 2 := by
      conv_lhs => rw [← hsum_x]
      rw [norm_add_sq_real, horth_xx]; ring
    nlinarith [norm_nonneg x]
  have hxv_sq : (9 / 16) * ‖vStar‖ ^ 2 ≤ ‖xv‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have htv_sq : (3 / 4 : ℝ) ^ 2 ≤ tv ^ 2 := pow_le_pow_left₀ (by norm_num) htv_ge 2
    nlinarith [sq_pos_of_pos hv_pos]
  set c := min 1 ((9 / 16) * ‖vStar‖ ^ 2)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc_xv : c * ‖xperp‖ ^ 2 ≤ ‖xv‖ ^ 2 := by
    have h1 : c * ‖xperp‖ ^ 2 ≤ c * 1 := mul_le_mul_of_nonneg_left (by nlinarith) hc0
    exact (h1.trans_eq (mul_one c)).trans ((min_le_right _ _).trans hxv_sq)
  have hdiff_eq : x' - x = (α * a - 1) • xv + ((α * a - 1) • xperp - (α * b) • u) := by
    have hx'_eq : x' = (α * a) • x - (α * b) • u := by
      dsimp [x', α, s]; rw [smul_sub, smul_smul, smul_smul]
    calc
      x' - x = ((α * a) • x - (α * b) • u) - x := by rw [hx'_eq]
      _ = (α * a - 1) • (xv + xperp) - (α * b) • u := by
            rw [hsum_x, sub_smul, one_smul]; abel
      _ = (α * a - 1) • xv + ((α * a - 1) • xperp - (α * b) • u) := by
            rw [smul_add]; abel
  have horth_diff : inner ℝ ((α * a - 1) • xv) ((α * a - 1) • xperp - (α * b) • u) = 0 := by
    dsimp [xv]
    rw [smul_smul, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, hperp_v, hvu]
    ring
  have hpyth_diff : ‖x' - x‖ ^ 2 =
      (α * a - 1) ^ 2 * ‖xv‖ ^ 2 + ‖(α * a - 1) • xperp - (α * b) • u‖ ^ 2 := by
    rw [hdiff_eq, norm_add_sq_real, horth_diff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hstep1 : c * ‖(α * a - 1) • xperp‖ ^ 2 ≤ (α * a - 1) ^ 2 * ‖xv‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have : c * ((α * a - 1) ^ 2 * ‖xperp‖ ^ 2) = (α * a - 1) ^ 2 * (c * ‖xperp‖ ^ 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hc_xv (sq_nonneg _)
  have hstep2 := c_norm_sq_add_norm_sub_sq_ge hc0 hc1 ((α * a - 1) • xperp) ((α * b) • u)
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hstep2
  have hstep3 : ((c / 2) * (b / S) ^ 2) * ‖u‖ ^ 2 ≤ (c / 2) * ((α * b) ^ 2 * ‖u‖ ^ 2) := by
    have hsq : (b / S) ^ 2 ≤ (α * b) ^ 2 := pow_le_pow_left₀ (by positivity) hα_ge 2
    have h1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ c / 2))
        (sq_nonneg ‖u‖)
    linarith only [h1]
  linarith only [hpyth_diff, hstep1, hstep2, hstep3]

lemma trsGrad_eq_shifted_sub_smul {H : Matrix ι ι ℝ} {c : ι → ℝ}
    {xStar : EuclideanSpace ℝ ι} {lamStar : ℝ} (hKKT : IsTrsKKT H c xStar lamStar)
    (y : EuclideanSpace ℝ ι) :
    trsGrad H c y =
      WithLp.toLp 2 ((H + lamStar • 1).mulVec (y.ofLp - xStar.ofLp)) - lamStar • y := by
  rw [isTrsKKT_iff] at hKKT
  ext i
  have hi := congrFun hKKT.2.1 i
  simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.neg_apply] at hi
  rw [trsGrad_apply, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  simp only [add_mulVec, smul_mulVec, one_mulVec, mulVec_sub, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  linarith only [hi]

lemma shifted_eq_sub_minEig {H : Matrix ι ι ℝ} {lamStar : ℝ} (hlam : lamStar = -minEig H) :
    H + lamStar • 1 = H - minEig H • 1 := by
  rw [hlam, sub_eq_add_neg, neg_smul]

private lemma shifted_quadForm_ge_of_gt_neg_minEig {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) {lamStar : ℝ} (_hlam_gt : -minEig H < lamStar)
    (v : EuclideanSpace ℝ ι) :
    (minEig H + lamStar) * ‖v‖ ^ 2 ≤
      dotProduct v.ofLp ((H + lamStar • 1).mulVec v.ofLp) := by
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  obtain ⟨hUtU, hUUt, _⟩ := isHermitian_spectral_real hH
  have hspec : dotProduct v.ofLp ((H + lamStar • 1).mulVec v.ofLp) =
      ∑ i, (hH.eigenvalues i + lamStar) * (Uᵀ.mulVec v.ofLp i) ^ 2 := by
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      quadForm_spectral hH]
    have hnorm : dotProduct v.ofLp v.ofLp = ∑ i, (Uᵀ.mulVec v.ofLp i) ^ 2 := by
      have ho := dotProduct_orthogonal_mulVec hUtU (Uᵀ.mulVec v.ofLp)
      rw [mulVec_mulVec, hUUt, one_mulVec] at ho
      rw [ho]
      simp [dotProduct, pow_two]
    rw [hnorm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm_sq : ‖v‖ ^ 2 = ∑ i, (Uᵀ.mulVec v.ofLp i) ^ 2 := by
    have hnorm : dotProduct v.ofLp v.ofLp = ∑ i, (Uᵀ.mulVec v.ofLp i) ^ 2 := by
      have ho := dotProduct_orthogonal_mulVec hUtU (Uᵀ.mulVec v.ofLp)
      rw [mulVec_mulVec, hUUt, one_mulVec] at ho
      rw [ho]
      simp [dotProduct, pow_two]
    rw [norm_euclidean_sq, hnorm]
  rw [hspec, hnorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : minEig H + lamStar ≤ hH.eigenvalues i + lamStar := by
    linarith [minEig_le_eigenvalues hH i]
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

private lemma norm_one_sub_smul_mulVec_le {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {L η ρb : ℝ} (hHL : opNormMat H ≤ L) (hη0 : 0 < η) (hηL : η < 2 / L)
    (hρb_ge1 : 1 ≤ ρb) (hρb_min : 1 - η * minEig H ≤ ρb) (v : EuclideanSpace ℝ ι) :
    ‖WithLp.toLp 2 (((1 : Matrix ι ι ℝ) - η • H).mulVec v.ofLp)‖ ≤ ρb * ‖v‖ := by
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  obtain ⟨hUtU, hUUt, hdecomp⟩ := isHermitian_spectral_real hH
  have h1_decomp : (1 : Matrix ι ι ℝ) - η • H =
      U * Matrix.diagonal (fun i ↦ 1 - η * hH.eigenvalues i) * Uᵀ := by
    have h1 : (1 : Matrix ι ι ℝ) = U * Matrix.diagonal (fun _ : ι ↦ (1 : ℝ)) * Uᵀ := by
      calc
        (1 : Matrix ι ι ℝ) = U * Uᵀ := hUUt.symm
        _ = U * Matrix.diagonal (fun _ : ι ↦ (1 : ℝ)) * Uᵀ := by
            congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
    have h2 : η • H = U * Matrix.diagonal (fun i ↦ η * hH.eigenvalues i) * Uᵀ := by
      calc
        η • H = η • (U * Matrix.diagonal hH.eigenvalues * Uᵀ) := by rw [← hdecomp]
        _ = U * (η • Matrix.diagonal hH.eigenvalues) * Uᵀ := by
            simp
        _ = U * Matrix.diagonal (fun i ↦ η * hH.eigenvalues i) * Uᵀ := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    conv_lhs => rw [h1, h2]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hnorm_lhs : ‖WithLp.toLp 2 (((1 : Matrix ι ι ℝ) - η • H).mulVec v.ofLp)‖ ^ 2 =
      ∑ i, ((1 - η * hH.eigenvalues i) * Uᵀ.mulVec v.ofLp i) ^ 2 := by
    rw [norm_euclidean_sq]
    dsimp only
    rw [h1_decomp, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_orthogonal_mulVec hUtU]
    simp only [dotProduct, Matrix.mulVec_diagonal, pow_two]
  have hnorm_rhs : ‖v‖ ^ 2 = ∑ i, (Uᵀ.mulVec v.ofLp i) ^ 2 := by
    have ho := dotProduct_orthogonal_mulVec hUtU (Uᵀ.mulVec v.ofLp)
    rw [mulVec_mulVec, hUUt, one_mulVec] at ho
    rw [norm_euclidean_sq, ho]
    simp [dotProduct, pow_two]
  have hsq : ‖WithLp.toLp 2 (((1 : Matrix ι ι ℝ) - η • H).mulVec v.ofLp)‖ ^ 2 ≤
      (ρb * ‖v‖) ^ 2 := by
    rw [mul_pow, hnorm_lhs, hnorm_rhs, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have habs_eig : |1 - η * hH.eigenvalues i| ≤ ρb := by
      rw [abs_le]
      have heig_ub : hH.eigenvalues i ≤ L :=
        (abs_le.mp (eigenvalues_abs_le_opNormMat hH i)).2.trans hHL
      have hL_pos : 0 < L := by
        by_contra hle
        push Not at hle
        have : 2 / L ≤ 0 := div_nonpos_of_nonneg_of_nonpos two_pos.le hle
        linarith
      have hηL_mul : η * L < 2 := (lt_div_iff₀ hL_pos).mp hηL
      have hηeig_ub : η * hH.eigenvalues i ≤ η * L :=
        mul_le_mul_of_nonneg_left heig_ub hη0.le
      have hmin_le : minEig H ≤ hH.eigenvalues i := minEig_le_eigenvalues hH i
      have hηmin_le : η * minEig H ≤ η * hH.eigenvalues i :=
        mul_le_mul_of_nonneg_left hmin_le hη0.le
      constructor <;> linarith
    have hsq_eig : (1 - η * hH.eigenvalues i) ^ 2 ≤ ρb ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) habs_eig 2
      rwa [sq_abs] at h1
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hsq_eig (sq_nonneg _)
  have hρb_nn : 0 ≤ ρb := zero_le_one.trans hρb_ge1
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hρb_nn (norm_nonneg _))).mp hsq

private lemma local_error_bound_of_gt_neg_minEig {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) {c : ι → ℝ} {L η : ℝ} (_hL : 0 < L) (hHL : opNormMat H ≤ L)
    (hη0 : 0 < η) (hηL : η < 2 / L) {lamStar : ℝ} (hlam_nn : 0 ≤ lamStar)
    (hlam_gt : -minEig H < lamStar) :
    ∃ (C_eb ε₀ : ℝ), 0 < C_eb ∧ 0 < ε₀ ∧
      ∀ {xStar : EuclideanSpace ℝ ι}, IsTrsKKT H c xStar lamStar →
        ∀ x ∈ unitBall ι, ‖x - xStar‖ ≤ ε₀ → ‖x - xStar‖ ≤ C_eb * ‖pgStep H c η x - x‖ := by
  have hH_nn : 0 ≤ opNormMat H := opNormMat_nonneg H
  set μ := minEig H + lamStar
  have hμ_pos : 0 < μ := by dsimp [μ]; linarith
  rcases eq_or_lt_of_le hlam_nn with hlam0 | hlam_pos
  · refine ⟨(1 + 2 * η * opNormMat H) / (η * μ), 1, by positivity, zero_lt_one,
      fun {xStar} hKKT x hx _ ↦ ?_⟩
    have hKKT_c := hKKT
    rw [isTrsKKT_iff] at hKKT_c
    set x' := pgStep H c η x
    have hquad := shifted_quadForm_ge_of_gt_neg_minEig hH hlam_gt (x - xStar)
    rw [WithLp.ofLp_sub] at hquad
    have hg_eq : trsGrad H c x =
        WithLp.toLp 2 ((H + lamStar • 1).mulVec (x.ofLp - xStar.ofLp)) := by
      rw [trsGrad_eq_shifted_sub_smul hKKT x, ← hlam0]; simp
    have hquad_inner :
        dotProduct (x.ofLp - xStar.ofLp) ((H + lamStar • 1).mulVec (x.ofLp - xStar.ofLp)) =
          inner ℝ (trsGrad H c x) (x - xStar) := by
      rw [hg_eq, inner_euclidean_eq_dotProduct, WithLp.ofLp_sub]
      exact dotProduct_comm _ _
    have hg_norm : ‖trsGrad H c x‖ ≤ opNormMat H * ‖x - xStar‖ := by
      have hgStar0 : trsGrad H c xStar = 0 := by
        rw [trsGrad_eq_shifted_sub_smul hKKT xStar, ← hlam0]; simp
      simpa [hgStar0] using norm_trsGrad_sub_le H c x xStar
    have hstep_le : ‖x' - x‖ ≤ η * opNormMat H * ‖x - xStar‖ := by
      have h1 : ‖x' - x‖ ≤ ‖(x - η • trsGrad H c x) - x‖ := by
        have hproj0 := Optimization.inner_sub_metricProj_le_zero (nonempty_unitBall ι)
          (isClosed_unitBall ι) (convex_unitBall ι) (x - η • trsGrad H c x) hx
        change inner ℝ ((x - η • trsGrad H c x) - x') (x - x') ≤ 0 at hproj0
        have hsq_id : ‖(x - η • trsGrad H c x) - x‖ ^ 2 =
            ‖(x - η • trsGrad H c x) - x'‖ ^ 2 +
              2 * inner ℝ ((x - η • trsGrad H c x) - x') (x' - x) + ‖x' - x‖ ^ 2 := by
          have hsum : ((x - η • trsGrad H c x) - x') + (x' - x) = (x - η • trsGrad H c x) - x := by
            abel
          have h := norm_add_sq_real ((x - η • trsGrad H c x) - x') (x' - x)
          rwa [hsum] at h
        have hneg_in : 0 ≤ inner ℝ ((x - η • trsGrad H c x) - x') (x' - x) := by
          have hneg : x' - x = -(x - x') := by abel
          rw [hneg, inner_neg_right]; linarith only [hproj0]
        nlinarith [sq_nonneg ‖(x - η • trsGrad H c x) - x'‖, norm_nonneg (x' - x),
          norm_nonneg ((x - η • trsGrad H c x) - x)]
      have h2 : (x - η • trsGrad H c x) - x = -(η • trsGrad H c x) := by abel
      rw [h2, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη0] at h1
      nlinarith [hg_norm, hη0]
    have hproj : inner ℝ ((x - η • trsGrad H c x) - x') (xStar - x') ≤ 0 :=
      Optimization.inner_sub_metricProj_le_zero (nonempty_unitBall ι) (isClosed_unitBall ι)
        (convex_unitBall ι) (x - η • trsGrad H c x) (by simp [hKKT_c.2.2.1])
    have hproj_rearr : η * inner ℝ (trsGrad H c x) (x' - xStar) ≤ ‖x' - x‖ * ‖x' - xStar‖ := by
      have h1 : (x - η • trsGrad H c x) - x' = -(x' - x) - η • trsGrad H c x := by abel
      have h2 : xStar - x' = -(x' - xStar) := by abel
      rw [h1, h2, inner_sub_left, inner_neg_left, inner_neg_right, neg_neg,
        real_inner_smul_left, inner_neg_right, real_inner_comm] at hproj
      rw [real_inner_comm] at hproj
      ring_nf at hproj
      have h3 : η * inner ℝ (trsGrad H c x) (x' - xStar) ≤ -inner ℝ (x' - x) (x' - xStar) := by
        linarith only [hproj]
      have h4 : -inner ℝ (x' - x) (x' - xStar) ≤ ‖x' - x‖ * ‖x' - xStar‖ := by
        rw [← inner_neg_left]
        exact (real_inner_le_norm (-(x' - x)) (x' - xStar)).trans_eq (by rw [norm_neg])
      exact h3.trans h4
    have htri : ‖x' - xStar‖ ≤ ‖x' - x‖ + ‖x - xStar‖ := by
      calc ‖x' - xStar‖ = ‖(x' - x) + (x - xStar)‖ := by congr 1; abel
        _ ≤ ‖x' - x‖ + ‖x - xStar‖ := norm_add_le _ _
    have hsplit_in : inner ℝ (trsGrad H c x) (x - xStar) =
        inner ℝ (trsGrad H c x) (x' - xStar) + inner ℝ (trsGrad H c x) (x - x') := by
      have h1 : x - xStar = (x' - xStar) + (x - x') := by abel
      rw [h1, inner_add_right]
    have hterm2 : η * inner ℝ (trsGrad H c x) (x - x') ≤
        (η * opNormMat H) * ‖x - xStar‖ * ‖x' - x‖ := by
      have h1 : inner ℝ (trsGrad H c x) (x - x') ≤ ‖trsGrad H c x‖ * ‖x' - x‖ := by
        simpa only [norm_sub_rev] using real_inner_le_norm (trsGrad H c x) (x - x')
      have h2 : ‖trsGrad H c x‖ * ‖x' - x‖ ≤ (opNormMat H * ‖x - xStar‖) * ‖x' - x‖ :=
        mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hη0.le
      linarith only [h3, show η * (opNormMat H * ‖x - xStar‖ * ‖x' - x‖) =
        (η * opNormMat H) * ‖x - xStar‖ * ‖x' - x‖ by ring]
    have hcomb : (η * μ) * ‖x - xStar‖ ^ 2 ≤
        (1 + 2 * η * opNormMat H) * ‖x - xStar‖ * ‖x' - x‖ := by
      have hq1 : (η * μ) * ‖x - xStar‖ ^ 2 ≤ η * inner ℝ (trsGrad H c x) (x - xStar) := by
        have hm := mul_le_mul_of_nonneg_left hquad hη0.le
        rw [hquad_inner] at hm
        linarith only [hm, show η * (μ * ‖x - xStar‖ ^ 2) = (η * μ) * ‖x - xStar‖ ^ 2 by ring]
      have htri_mul : ‖x' - x‖ * ‖x' - xStar‖ ≤
          ‖x' - x‖ * ‖x' - x‖ + ‖x' - x‖ * ‖x - xStar‖ := by
        have hm := mul_le_mul_of_nonneg_left htri (norm_nonneg (x' - x))
        linarith only [hm, show ‖x' - x‖ * (‖x' - x‖ + ‖x - xStar‖) =
          ‖x' - x‖ * ‖x' - x‖ + ‖x' - x‖ * ‖x - xStar‖ by ring]
      have hstep_mul : ‖x' - x‖ * ‖x' - x‖ ≤
          (η * opNormMat H) * ‖x - xStar‖ * ‖x' - x‖ := by
        have hm := mul_le_mul_of_nonneg_right hstep_le (norm_nonneg (x' - x))
        linarith only [hm, show (η * opNormMat H * ‖x - xStar‖) * ‖x' - x‖ =
          (η * opNormMat H) * ‖x - xStar‖ * ‖x' - x‖ by ring]
      have hlin_split : η * inner ℝ (trsGrad H c x) (x - xStar) =
          η * inner ℝ (trsGrad H c x) (x' - xStar) + η * inner ℝ (trsGrad H c x) (x - x') := by
        rw [hsplit_in]; ring
      have hlin_rhs : (1 + 2 * η * opNormMat H) * ‖x - xStar‖ * ‖x' - x‖ =
          ‖x' - x‖ * ‖x - xStar‖ + 2 * ((η * opNormMat H) * ‖x - xStar‖ * ‖x' - x‖) := by ring
      linarith only [hq1, hlin_split, hproj_rearr, hterm2, htri_mul, hstep_mul, hlin_rhs]
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hη0 hμ_pos)]
    rcases eq_or_lt_of_le (norm_nonneg (x - xStar)) with hx0 | hxpos
    · rw [← hx0, zero_mul]
      have h1 : 0 ≤ 2 * η * opNormMat H := mul_nonneg (mul_nonneg two_pos.le hη0.le) hH_nn
      exact mul_nonneg (by linarith only [h1]) (norm_nonneg _)
    · have hcomb' : ‖x - xStar‖ * (‖x - xStar‖ * (η * μ)) ≤
          ‖x - xStar‖ * ((1 + 2 * η * opNormMat H) * ‖x' - x‖) := by
        linarith only [hcomb,
          show ‖x - xStar‖ * (‖x - xStar‖ * (η * μ)) = (η * μ) * ‖x - xStar‖ ^ 2 by ring,
          show ‖x - xStar‖ * ((1 + 2 * η * opNormMat H) * ‖x' - x‖) =
            (1 + 2 * η * opNormMat H) * ‖x - xStar‖ * ‖x' - x‖ by ring]
      exact le_of_mul_le_mul_left hcomb' hxpos
  · let θ := min (lamStar / 2) (μ / 2)
    have hθ_pos : 0 < θ := lt_min (by positivity) (by positivity)
    let b := 1 + η * (lamStar - θ)
    have hb_gt1 : 1 < b := by
      have hθ_lt : θ < lamStar := (min_le_left _ _).trans_lt (by linarith)
      dsimp [b]; nlinarith [hη0]
    let ρ := max 1 (1 - η * minEig H) / b
    have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
    have hρ_lt1 : ρ < 1 := by
      dsimp [ρ]; rw [div_lt_one (zero_lt_one.trans hb_gt1)]
      refine max_lt hb_gt1 ?_
      have hθ_le : 2 * θ ≤ μ := by
        have := min_le_right (lamStar / 2) (μ / 2); linarith
      dsimp [b, μ] at hθ_le ⊢
      nlinarith [hη0]
    let ε₀ := (η * θ) / (1 + η * opNormMat H + 1)
    have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
    refine ⟨1 / (1 - ρ), ε₀, div_pos zero_lt_one (by linarith), hε₀_pos,
      fun {xStar} hKKT x _ hx_close ↦ ?_⟩
    have hKKT_c := hKKT
    rw [isTrsKKT_iff] at hKKT_c
    have hxStar_norm1 : ‖xStar‖ = 1 := by
      have h0 : ‖xStar‖ - 1 = 0 := (mul_eq_zero.mp hKKT_c.2.2.2).resolve_left hlam_pos.ne'
      linarith
    set x' := pgStep H c η x
    let y := x - η • trsGrad H c x
    let yStar := xStar - η • trsGrad H c xStar
    have hyStar_eq : yStar = (1 + η * lamStar) • xStar := by
      dsimp [yStar]
      rw [trsGrad_eq_shifted_sub_smul hKKT xStar]
      simp [add_smul, one_smul, smul_smul]
    have hy_diff_eq : y - yStar =
        WithLp.toLp 2
          (((1 : Matrix ι ι ℝ) - η • H).mulVec (x.ofLp - xStar.ofLp)) := by
      ext i
      dsimp [y, yStar]
      simp only [trsGrad_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, sub_mulVec, one_mulVec, smul_mulVec, mulVec_sub]
      ring
    have hy_diff_ub : ‖y - yStar‖ ≤ η * θ := by
      have h1 : ‖y - yStar‖ ≤ (1 + η * opNormMat H) * ‖x - xStar‖ := by
        have htri : ‖y - yStar‖ ≤ ‖x - xStar‖ + η * ‖trsGrad H c x - trsGrad H c xStar‖ := by
          have hvec : y - yStar = (x - xStar) - η • (trsGrad H c x - trsGrad H c xStar) := by
            dsimp [y, yStar]; rw [smul_sub]; abel
          calc
            ‖y - yStar‖ ≤ ‖x - xStar‖ + ‖η • (trsGrad H c x - trsGrad H c xStar)‖ := by
              rw [hvec]; exact norm_sub_le _ _
            _ = ‖x - xStar‖ + η * ‖trsGrad H c x - trsGrad H c xStar‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
        nlinarith [htri, norm_trsGrad_sub_le H c x xStar, hη0]
      have h2 : (1 + η * opNormMat H + 1) * ‖x - xStar‖ ≤ η * θ := by
        have hden : 0 < 1 + η * opNormMat H + 1 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hx_close hden.le
        have hcancel : (1 + η * opNormMat H + 1) * ε₀ = η * θ := by
          dsimp [ε₀]; field_simp [hden.ne']
        linarith only [hmul, hcancel]
      nlinarith [h1, h2, norm_nonneg (x - xStar)]
    have hsn_ge_b : b ≤ ‖y‖ := by
      have htri := norm_sub_norm_le yStar y
      rw [norm_sub_rev yStar y, hyStar_eq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 1 + η * lamStar), hxStar_norm1, mul_one,
        ← hyStar_eq] at htri
      dsimp [b]; linarith only [htri, hy_diff_ub]
    have hsn_gt1 : 1 < ‖y‖ := hb_gt1.trans_le hsn_ge_b
    have hx'_eq : x' = ‖y‖⁻¹ • y := by
      dsimp [x', y]; rw [pgStep_eq_ite]; dsimp only; rw [ite_eq_right (not_le.mpr hsn_gt1)]
    have hx'_norm1 : ‖x'‖ = 1 := by
      rw [hx'_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (zero_lt_one.trans hsn_gt1)),
        inv_mul_cancel₀ (zero_lt_one.trans hsn_gt1).ne']
    have hy_eq : ‖y‖ • x' = y := by
      rw [hx'_eq, smul_smul, mul_inv_cancel₀ (zero_lt_one.trans hsn_gt1).ne', one_smul]
    have hlhs_ge : b * ‖x' - xStar‖ ^ 2 ≤ inner ℝ (y - yStar) (x' - xStar) := by
      have hvec : y - yStar =
          b • (x' - xStar) + (‖y‖ - b) • x' + (η * θ) • (-xStar) := by
        conv_lhs => rw [← hy_eq, hyStar_eq]
        dsimp [b]; module
      have hin1 : 0 ≤ inner ℝ x' (x' - xStar) := by
        have h1 : 2 * inner ℝ x' (x' - xStar) = ‖x' - xStar‖ ^ 2 := by
          rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, hx'_norm1,
            hxStar_norm1]
          ring
        linarith only [h1, sq_nonneg ‖x' - xStar‖]
      have hin2 : 0 ≤ inner ℝ (-xStar) (x' - xStar) := by
        have h1 : 2 * inner ℝ (-xStar) (x' - xStar) = ‖x' - xStar‖ ^ 2 := by
          rw [inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm,
            norm_sub_sq_real, hx'_norm1, hxStar_norm1]
          ring
        linarith only [h1, sq_nonneg ‖x' - xStar‖]
      have hvec_in : inner ℝ (y - yStar) (x' - xStar) =
          b * ‖x' - xStar‖ ^ 2 + (‖y‖ - b) * inner ℝ x' (x' - xStar) +
            (η * θ) * inner ℝ (-xStar) (x' - xStar) := by
        rw [hvec, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hp1 : 0 ≤ (‖y‖ - b) * inner ℝ x' (x' - xStar) :=
        mul_nonneg (sub_nonneg.mpr hsn_ge_b) hin1
      have hp2 : 0 ≤ (η * θ) * inner ℝ (-xStar) (x' - xStar) :=
        mul_nonneg (mul_nonneg hη0.le hθ_pos.le) hin2
      linarith only [hvec_in, hp1, hp2]
    have hrhs_le : inner ℝ (y - yStar) (x' - xStar) ≤ (ρ * b) * ‖x - xStar‖ * ‖x' - xStar‖ := by
      have h1 := real_inner_le_norm (y - yStar) (x' - xStar)
      have h2 := norm_one_sub_smul_mulVec_le hH hHL hη0 hηL
        (le_max_left 1 _) (le_max_right 1 _) (x - xStar)
      rw [WithLp.ofLp_sub, ← hy_diff_eq] at h2
      have hρb : max 1 (1 - η * minEig H) = ρ * b := by
        dsimp [ρ]; rw [div_mul_cancel₀ _ (zero_lt_one.trans hb_gt1).ne']
      rw [hρb] at h2
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hcontr : ‖x' - xStar‖ ≤ ρ * ‖x - xStar‖ := by
      have hb_pos : 0 < b := zero_lt_one.trans hb_gt1
      rcases eq_or_lt_of_le (norm_nonneg (x' - xStar)) with hx'0 | hx'pos
      · rw [← hx'0]; positivity
      · have h1 :
            ‖x' - xStar‖ * (b * ‖x' - xStar‖) ≤
              ‖x' - xStar‖ * (b * (ρ * ‖x - xStar‖)) := by
          linarith only [hlhs_ge, hrhs_le,
            show ‖x' - xStar‖ * (b * ‖x' - xStar‖) = b * ‖x' - xStar‖ ^ 2 by ring,
            show ‖x' - xStar‖ * (b * (ρ * ‖x - xStar‖)) =
              (ρ * b) * ‖x - xStar‖ * ‖x' - xStar‖ by ring]
        exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h1 hx'pos) hb_pos
    have htri : ‖x - xStar‖ ≤ ‖x' - x‖ + ‖x' - xStar‖ := by
      calc ‖x - xStar‖ = ‖-(x' - x) + (x' - xStar)‖ := by congr 1; abel
        _ ≤ ‖-(x' - x)‖ + ‖x' - xStar‖ := norm_add_le _ _
        _ = ‖x' - x‖ + ‖x' - xStar‖ := by rw [norm_neg]
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    linarith only [htri, hcontr]

/-- Local one-step linear descent of `(PG)` when the optimal KKT multiplier satisfies `-λ₁ < λ*`
(Easy Case and Hard Case I). -/
lemma linear_step_of_gt_neg_minEig [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {c : ι → ℝ} {L η : ℝ} (hL : 0 < L) (hHL : opNormMat H ≤ L) (hη0 : 0 < η) (hηL : η < 2 / L)
    {lamStar : ℝ} (hlam_nn : 0 ≤ lamStar) (hlam_gt : -minEig H < lamStar) :
    ∃ γ ε₀ : ℝ, 0 < γ ∧ 0 < ε₀ ∧
      ∀ {xStar : EuclideanSpace ℝ ι}, IsTrsKKT H c xStar lamStar →
        ∀ x ∈ unitBall ι, ‖x - xStar‖ ≤ ε₀ →
          γ * (trsObj H c x - trsObj H c xStar) ≤
            (trsObj H c x - trsObj H c xStar) -
              (trsObj H c (pgStep H c η x) - trsObj H c xStar) := by
  have hc₀ : 0 < 1 / η - opNormMat H / 2 := by
    have h1 : η * L < 2 := (lt_div_iff₀ hL).mp hηL
    have h2 : η * opNormMat H ≤ η * L := mul_le_mul_of_nonneg_left hHL hη0.le
    have h3 : opNormMat H / 2 < 1 / η := by
      rw [div_lt_div_iff₀ two_pos hη0]
      linarith
    linarith
  set c₀ := 1 / η - opNormMat H / 2
  obtain ⟨C_eb, ε₀, hC_eb_pos, hε₀_pos, heb⟩ :=
    local_error_bound_of_gt_neg_minEig hH hL hHL hη0 hηL hlam_nn hlam_gt
  have hH_nn : 0 ≤ opNormMat H := opNormMat_nonneg H
  set C₁ := 1 / η + 1 / (2 * η ^ 2) + opNormMat H / 2
  set C₂ := (1 / 2 + lamStar / 2)
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; linarith
  set A := (C₁ + C₂ * C_eb ^ 2) / c₀
  have hA_pos : 0 < A := by positivity
  refine ⟨1 / (1 + A), ε₀, by positivity, hε₀_pos, ?_⟩
  intro xStar hKKT x hx hx_close
  have hKKT_c := hKKT
  rw [isTrsKKT_iff] at hKKT_c
  have hcompl_sq : lamStar * (1 - ‖xStar‖ ^ 2) = 0 := by
    have : lamStar * (‖xStar‖ - 1) * (‖xStar‖ + 1) = 0 := by rw [hKKT_c.2.2.2, zero_mul]
    linarith
  set x' := pgStep H c η x
  have hdesc := pgStep_descent hH c hη0 hx
  have hsmooth := trsObj_descent_of_smooth hH c x x'
  have hx_kkt := trsObj_sub_eq_of_kkt hH hKKT x
  have hproj : inner ℝ ((x - η • trsGrad H c x) - x') (xStar - x') ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero (nonempty_unitBall ι) (isClosed_unitBall ι)
      (convex_unitBall ι) (x - η • trsGrad H c x) (by simp [hKKT_c.2.2.1])
  have hproj_rearr : inner ℝ (trsGrad H c x) (x' - xStar) ≤
      (1 / η) * ‖x' - x‖ * ‖x' - xStar‖ := by
    have h1 : (x - η • trsGrad H c x) - x' = -(x' - x) - η • trsGrad H c x := by abel
    have h2 : xStar - x' = -(x' - xStar) := by abel
    rw [h1, h2, inner_sub_left, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_smul_left, inner_neg_right, real_inner_comm] at hproj
    rw [real_inner_comm] at hproj
    ring_nf at hproj
    have h3 : η * inner ℝ (trsGrad H c x) (x' - xStar) ≤ -inner ℝ (x' - x) (x' - xStar) := by
      linarith only [hproj]
    have h4 : -inner ℝ (x' - x) (x' - xStar) ≤ ‖x' - x‖ * ‖x' - xStar‖ := by
      rw [← inner_neg_left]
      exact (real_inner_le_norm (-(x' - x)) (x' - xStar)).trans_eq (by rw [norm_neg])
    have h5 : inner ℝ (trsGrad H c x) (x' - xStar) ≤ (‖x' - x‖ * ‖x' - xStar‖) / η := by
      rw [le_div_iff₀ hη0]
      linarith only [h3, h4]
    simpa [div_eq_inv_mul, mul_assoc] using h5
  have hgrad_w : inner ℝ (trsGrad H c x) (x - xStar) =
      dotProduct (x.ofLp - xStar.ofLp) ((H + lamStar • 1).mulVec (x.ofLp - xStar.ofLp)) -
        lamStar * inner ℝ x (x - xStar) := by
    rw [trsGrad_eq_shifted_sub_smul hKKT x, inner_sub_left, real_inner_smul_left,
      inner_euclidean_eq_dotProduct, WithLp.ofLp_sub]
    congr 1
    exact dotProduct_comm _ _
  have hnorm_id : 2 * inner ℝ x (x - xStar) + (1 - ‖x‖ ^ 2) =
      (1 - ‖xStar‖ ^ 2) + ‖x - xStar‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real]
    ring
  have hpsd : (H + lamStar • 1).PosSemidef :=
    (shifted_posSemidef_iff_ge_neg_minEig hH lamStar).mpr hlam_gt.le
  have hquad_nn :
      0 ≤ dotProduct (x.ofLp - xStar.ofLp) ((H + lamStar • 1).mulVec (x.ofLp - xStar.ofLp)) := by
    simpa using hpsd.dotProduct_mulVec_nonneg (x.ofLp - xStar.ofLp)
  have hΔx'_le : trsObj H c x' - trsObj H c xStar ≤
      C₁ * ‖x' - x‖ ^ 2 + C₂ * ‖x - xStar‖ ^ 2 := by
    have hsplit : x' - x = (x' - xStar) - (x - xStar) := by abel
    have hlin : inner ℝ (trsGrad H c x) (x' - x) =
        inner ℝ (trsGrad H c x) (x' - xStar) - inner ℝ (trsGrad H c x) (x - xStar) := by
      rw [hsplit, inner_sub_right]
    have htri : ‖x' - xStar‖ ≤ ‖x' - x‖ + ‖x - xStar‖ := by
      calc ‖x' - xStar‖ = ‖(x' - x) + (x - xStar)‖ := by congr 1; abel
        _ ≤ ‖x' - x‖ + ‖x - xStar‖ := norm_add_le _ _
    have hamgm : (1 / η) * ‖x' - x‖ * ‖x - xStar‖ ≤
        (1 / (2 * η ^ 2)) * ‖x' - x‖ ^ 2 + (1 / 2) * ‖x - xStar‖ ^ 2 := by
      have hsq : 0 ≤ ((1 / η) * ‖x' - x‖ - ‖x - xStar‖) ^ 2 := sq_nonneg _
      have hexp : ((1 / η) * ‖x' - x‖ - ‖x - xStar‖) ^ 2 =
          (1 / η ^ 2) * ‖x' - x‖ ^ 2 - 2 * ((1 / η) * ‖x' - x‖ * ‖x - xStar‖) +
            ‖x - xStar‖ ^ 2 := by ring
      have hhalf : 2 * ((1 / (2 * η ^ 2)) * ‖x' - x‖ ^ 2) = (1 / η ^ 2) * ‖x' - x‖ ^ 2 := by ring
      linarith only [hsq, hexp, hhalf]
    have hprod_le : (1 / η) * ‖x' - x‖ * ‖x' - xStar‖ ≤
        (1 / η + 1 / (2 * η ^ 2)) * ‖x' - x‖ ^ 2 + (1 / 2) * ‖x - xStar‖ ^ 2 := by
      have h1 : (1 / η) * ‖x' - x‖ * ‖x' - xStar‖ ≤
          (1 / η) * ‖x' - x‖ * (‖x' - x‖ + ‖x - xStar‖) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
      have hexp : (1 / η) * ‖x' - x‖ * (‖x' - x‖ + ‖x - xStar‖) =
          (1 / η) * ‖x' - x‖ ^ 2 + (1 / η) * ‖x' - x‖ * ‖x - xStar‖ := by ring
      linarith only [h1, hexp, hamgm]
    have hlam_id : lamStar * inner ℝ x (x - xStar) + (lamStar / 2) * (1 - ‖x‖ ^ 2) =
        (lamStar / 2) * ‖x - xStar‖ ^ 2 := by
      have hmul := congrArg (lamStar * ·) hnorm_id
      linarith only [hmul, hcompl_sq]
    have hsum_eq : trsObj H c x' - trsObj H c xStar =
        (trsObj H c x' - trsObj H c x) + (trsObj H c x - trsObj H c xStar) := by ring
    dsimp [C₁, C₂]
    linarith only [hsum_eq, hsmooth, hlin, hproj_rearr, hprod_le, hgrad_w, hx_kkt, hquad_nn,
      hlam_id]
  have heb_sq : C₂ * ‖x - xStar‖ ^ 2 ≤ (C₂ * C_eb ^ 2) * ‖x' - x‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (heb hKKT x hx hx_close) 2
    rw [mul_pow] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hC₂_pos.le
    linarith only [h2, show C₂ * (C_eb ^ 2 * ‖x' - x‖ ^ 2) = (C₂ * C_eb ^ 2) * ‖x' - x‖ ^ 2 by ring]
  have hstep_le_diff : (C₁ + C₂ * C_eb ^ 2) * ‖x' - x‖ ^ 2 ≤
      A * ((trsObj H c x - trsObj H c xStar) - (trsObj H c x' - trsObj H c xStar)) := by
    have h1 : ‖x' - x‖ ^ 2 ≤
        ((trsObj H c x - trsObj H c xStar) - (trsObj H c x' - trsObj H c xStar)) / c₀ := by
      rw [le_div_iff₀ hc₀]; dsimp [c₀, x']; linarith only [hdesc]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C₁ + C₂ * C_eb ^ 2)
    calc
      (C₁ + C₂ * C_eb ^ 2) * ‖x' - x‖ ^ 2 ≤
          (C₁ + C₂ * C_eb ^ 2) *
            (((trsObj H c x - trsObj H c xStar) - (trsObj H c x' - trsObj H c xStar)) / c₀) := h2
      _ = A * ((trsObj H c x - trsObj H c xStar) - (trsObj H c x' - trsObj H c xStar)) := by
          dsimp [A]; ring
  have hrec : trsObj H c x' - trsObj H c xStar ≤
      A * ((trsObj H c x - trsObj H c xStar) - (trsObj H c x' - trsObj H c xStar)) := by
    linarith only [hΔx'_le, heb_sq, hstep_le_diff]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hA_pos])]
  linarith only [hrec]

/-- One-step linear descent of `(PG)` in Hard Case II. -/
lemma linear_step_of_isHardCaseII [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {c : ι → ℝ} {L η : ℝ} (hL : 0 < L) (hHL : opNormMat H ≤ L) (hη0 : 0 < η) (hηL : η < 2 / L)
    (hhardII : IsHardCaseII H c) :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ {xStar : EuclideanSpace ℝ ι}, IsTrsGlobalMin H c xStar →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧
          ∀ (seq : ℕ → EuclideanSpace ℝ ι) (K : ℕ),
            (∀ k ≥ K, seq (k + 1) = pgStep H c η (seq k)) →
            (∀ k ≥ K, seq k ∈ unitBall ι ∧ ‖seq k - xStar‖ ≤ ε₀) →
            ∀ k ≥ K + 1,
              γ * (trsObj H c (seq k) - trsObj H c xStar) ≤
                (trsObj H c (seq k) - trsObj H c xStar) -
                  (trsObj H c (seq (k + 1)) - trsObj H c xStar) := by
  have hc₀ : 0 < 1 / η - opNormMat H / 2 := by
    have h1 : η * L < 2 := (lt_div_iff₀ hL).mp hηL
    have h2 : η * opNormMat H ≤ η * L := mul_le_mul_of_nonneg_left hHL hη0.le
    have h3 : opNormMat H / 2 < 1 / η := by rw [div_lt_div_iff₀ two_pos hη0]; linarith
    linarith
  set c₀ := 1 / η - opNormMat H / 2
  rcases hhardII with ⟨hhard, ⟨x₀, lam₀, hgmin₀, hKKT₀, hlam₀⟩, hpinv_lt1⟩
  have hneg_min_nn : 0 ≤ -minEig H := hlam₀ ▸ hKKT₀.lam_nonneg
  set B := H - minEig H • 1
  set δ := spectralGap hH
  have hδ_pos : 0 < δ := spectralGap_pos hH
  set LB := opNormMat B
  have hLB_nn : 0 ≤ LB := opNormMat_nonneg B
  let xmin : EuclideanSpace ℝ ι := -WithLp.toLp 2 (B.pinv.mulVec c)
  have hxmin_norm_lt1 : ‖xmin‖ < 1 := by simpa [xmin, B] using hpinv_lt1
  have hxmin_proj0 : minEigProj hH xmin = 0 := by
    dsimp [xmin, B]
    rw [minEigProj_neg, minEigProj_pinv_mulVec, neg_zero]
  have hxmin_stat : B.mulVec xmin.ofLp = -c := by
    rcases hhard with ⟨u, hu⟩
    have h1 : B.mulVec (B.pinv.mulVec c) = c := by
      calc
        B.mulVec (B.pinv.mulVec c) = B.mulVec (B.pinv.mulVec (B.mulVec u)) := by rw [hu]
        _ = (B * B.pinv * B).mulVec u := by simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = c := by rw [B.mul_pinv_mul_self, hu]
    have hof : xmin.ofLp = -(B.pinv.mulVec c) := rfl
    rw [hof, mulVec_neg, h1]
  let S := 2 + η * (-minEig H + LB)
  have hS_ge2 : 2 ≤ S := by
    dsimp [S]
    linarith [mul_nonneg hη0.le (add_nonneg hneg_min_nn hLB_nn)]
  have hS_pos : 0 < S := by linarith
  have h1_sub_xmin_pos : 0 < 1 - ‖xmin‖ ^ 2 := by nlinarith [norm_nonneg xmin]
  let c_proj := (min 1 ((9 / 16) * (1 - ‖xmin‖ ^ 2)) / 2) * (η / S) ^ 2
  have hc_proj_pos : 0 < c_proj := by positivity
  set γ := min (1 / 2) ((2 * c₀ * c_proj * δ ^ 2) / (LB + 1))
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by positivity)
  refine ⟨γ, hγ_pos, fun {xStar} hxStar ↦ ?_⟩
  obtain ⟨lamStar, ⟨hKKT, _⟩, _⟩ := (isTrsGlobalMin_iff_existsUnique_kkt hH c xStar).mp hxStar
  have hlamStar : lamStar = -minEig H :=
    (isTrsGlobalMin_unique_lam hH hxStar hKKT hgmin₀ hKKT₀).trans hlam₀
  have hB_eq : H + lamStar • 1 = H - minEig H • 1 := shifted_eq_sub_minEig hlamStar
  have hKKT_c := hKKT
  rw [isTrsKKT_iff] at hKKT_c
  have hlam_nn : 0 ≤ lamStar := hKKT_c.1
  have hstat_B : B.mulVec xStar.ofLp = -c := by
    dsimp only [B]
    rw [← hB_eq]
    exact hKKT_c.2.1
  let vStar : EuclideanSpace ℝ ι := minEigProj hH xStar
  have hxStar_decomp : xStar = vStar + xmin := by
    have horth_eq : orthMinEigProj hH xStar = xmin := by
      have hdiff_B : B.mulVec (orthMinEigProj hH xStar - xmin).ofLp = 0 := by
        rw [WithLp.ofLp_sub, mulVec_sub, shifted_mulVec_orthMinEigProj, hstat_B, hxmin_stat,
          sub_self]
      have hgap_le := spectralGap_mul_norm_orth_le hH (orthMinEigProj hH xStar - xmin)
      rw [hdiff_B, WithLp.toLp_zero, norm_zero] at hgap_le
      have hmin0 : minEigProj hH (orthMinEigProj hH xStar - xmin) = 0 := by
        have h1 : orthMinEigProj hH xStar = xStar - vStar :=
          eq_sub_of_add_eq' (minEigProj_add_orthMinEigProj hH xStar)
        rw [h1, minEigProj_sub, minEigProj_sub, hxmin_proj0]
        have hv_idem : minEigProj hH vStar = vStar := by
          have h2 := minEigProj_add_orthMinEigProj hH vStar
          have horth0 : orthMinEigProj hH vStar = 0 := by
            ext k; dsimp only [orthMinEigProj, vStar, minEigProj]
            obtain ⟨hUtU, _, _⟩ := isHermitian_spectral_real hH
            have hinner : (fun i ↦ if hH.eigenvalues i = minEig H then 0 else
                (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ.mulVec
                  ((hH.eigenvectorUnitary : Matrix ι ι ℝ).mulVec
                    (fun m ↦ if hH.eigenvalues m = minEig H then
                      (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ.mulVec
                        xStar.ofLp m else 0)) i) = 0 := by
              ext i
              rw [mulVec_mulVec, hUtU, one_mulVec]
              by_cases hi : hH.eigenvalues i = minEig H <;> simp [hi]
            rw [hinner, mulVec_zero]; rfl
          rw [horth0, add_zero] at h2
          exact h2
        rw [hv_idem, sub_self, sub_zero]
      have horth_idem : orthMinEigProj hH (orthMinEigProj hH xStar - xmin) =
          orthMinEigProj hH xStar - xmin := by
        have h2 := minEigProj_add_orthMinEigProj hH (orthMinEigProj hH xStar - xmin)
        rwa [hmin0, zero_add] at h2
      rw [horth_idem] at hgap_le
      have hle0 : ‖orthMinEigProj hH xStar - xmin‖ ≤ 0 := nonpos_of_mul_nonpos_right hgap_le hδ_pos
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))
    calc
      xStar = minEigProj hH xStar + orthMinEigProj hH xStar :=
        (minEigProj_add_orthMinEigProj hH xStar).symm
      _ = vStar + xmin := by rw [horth_eq]
  have hv_orth_xmin : inner ℝ vStar xmin = 0 := by
    have h1 : xmin = orthMinEigProj hH xStar := by
      have hsum := minEigProj_add_orthMinEigProj hH xStar
      have h2 : vStar + xmin = vStar + orthMinEigProj hH xStar := hxStar_decomp.symm.trans hsum.symm
      exact add_left_cancel h2
    rw [h1]; exact inner_minEigProj_orthMinEigProj hH xStar xStar
  have hxStar_sq : ‖xStar‖ ^ 2 = ‖vStar‖ ^ 2 + ‖xmin‖ ^ 2 := by
    conv_lhs => rw [hxStar_decomp]
    rw [norm_add_sq_real, hv_orth_xmin]; ring
  have hBv : B.mulVec vStar.ofLp = 0 := shifted_mulVec_minEigProj hH xStar
  have hsym_B : B.IsHermitian := by
    simpa [B, sub_eq_add_neg, neg_smul] using shifted_isHermitian hH (-minEig H)
  have hquad_ub_aux : ∀ w' : EuclideanSpace ℝ ι,
      dotProduct w'.ofLp (B.mulVec w'.ofLp) ≤ LB * ‖orthMinEigProj hH w'‖ ^ 2 := by
    intro w'
    set w'₂ := orthMinEigProj hH w'
    have hw'_split : w'.ofLp = (minEigProj hH w').ofLp + w'₂.ofLp := by
      rw [← WithLp.ofLp_add, minEigProj_add_orthMinEigProj]
    have hquad_w₂ :
        dotProduct w'.ofLp (B.mulVec w'.ofLp) = dotProduct w'₂.ofLp (B.mulVec w'₂.ofLp) := by
      rw [hw'_split, mulVec_add, shifted_mulVec_minEigProj, zero_add, add_dotProduct,
        dotProduct_mulVec_comm hsym_B, shifted_mulVec_minEigProj, dotProduct_zero, zero_add]
    rw [hquad_w₂]
    calc dotProduct w'₂.ofLp (B.mulVec w'₂.ofLp)
        ≤ ‖w'₂‖ * ‖WithLp.toLp 2 (B.mulVec w'₂.ofLp)‖ := by
          rw [← inner_euclidean_eq_dotProduct]; exact real_inner_le_norm _ _
      _ ≤ ‖w'₂‖ * (LB * ‖w'₂‖) :=
          mul_le_mul_of_nonneg_left (opNormMat_mulVec_le B w'₂) (norm_nonneg w'₂)
      _ = LB * ‖w'₂‖ ^ 2 := by ring
  have hB_def : B = H - minEig H • 1 := rfl
  have hc₀_eq : c₀ = 1 / η - opNormMat H / 2 := rfl
  have hobj_ub_aux : ∀ {a : ℝ} {w' : EuclideanSpace ℝ ι},
      a = (1 / 2) * dotProduct w'.ofLp (B.mulVec w'.ofLp) →
      γ * a ≤ (1 / 2) * γ * (LB + 1) * ‖orthMinEigProj hH w'‖ ^ 2 := by
    intro a w' ha
    calc γ * a = (1 / 2) * γ * dotProduct w'.ofLp (B.mulVec w'.ofLp) := by rw [ha]; ring
      _ ≤ (1 / 2) * γ * (LB * ‖orthMinEigProj hH w'‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hquad_ub_aux w') (by positivity)
      _ ≤ (1 / 2) * γ * ((LB + 1) * ‖orthMinEigProj hH w'‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith only) (sq_nonneg _)) (by positivity)
      _ = (1 / 2) * γ * (LB + 1) * ‖orthMinEigProj hH w'‖ ^ 2 := by ring
  by_cases hxStar_lt1 : ‖xStar‖ < 1
  · have hlam0 : lamStar = 0 := by
      by_contra hne
      have hpos : 0 < lamStar := lt_of_le_of_ne hlam_nn (Ne.symm hne)
      have h1 : ‖xStar‖ - 1 = 0 := (mul_eq_zero.mp hKKT_c.2.2.2).resolve_left hpos.ne'
      linarith
    let ε₀ := (1 - ‖xStar‖) / (2 * (1 + η * LB))
    have hε₀_pos : 0 < ε₀ := div_pos (by linarith) (by positivity)
    refine ⟨ε₀, hε₀_pos, fun seq K hstep_seq hmem_seq k hk ↦ ?_⟩
    set x := seq k
    obtain ⟨hx_ball, hx_close⟩ := hmem_seq k (by omega)
    set w := x - xStar
    set w₂ := orthMinEigProj hH w
    have hw₂_le : ‖w₂‖ ≤ ‖w‖ := by
      have h1 := norm_sq_eq_minEigProj_add_orthMinEigProj hH w
      nlinarith only [h1, norm_nonneg w₂, norm_nonneg w, sq_nonneg ‖minEigProj hH w‖]
    have hBw_norm : ‖WithLp.toLp 2 (B.mulVec w₂.ofLp)‖ ≤ LB * ‖w₂‖ :=
      opNormMat_mulVec_le B w₂
    have hs_eq : x - η • trsGrad H c x = x - η • WithLp.toLp 2 (B.mulVec w₂.ofLp) := by
      rw [trsGrad_eq_shifted_sub_smul hKKT x, hB_eq, hlam0, zero_smul, sub_zero]
      dsimp only [B, w₂, w]
      rw [← WithLp.ofLp_sub 2 x xStar, ← shifted_mulVec_orthMinEigProj hH (x - xStar)]
    have hs_le1 : ‖x - η • trsGrad H c x‖ ≤ 1 := by
      rw [hs_eq]
      have hx_tri : ‖x‖ ≤ ‖xStar‖ + ‖w‖ := by
        calc ‖x‖ = ‖xStar + w‖ := by congr 1; dsimp [w]; abel
          _ ≤ ‖xStar‖ + ‖w‖ := norm_add_le _ _
      have hw₂_close : ‖w₂‖ ≤ ε₀ := hw₂_le.trans hx_close
      have hmul_LB : LB * ‖w₂‖ ≤ LB * ε₀ := mul_le_mul_of_nonneg_left hw₂_close hLB_nn
      have hmul_η : η * ‖WithLp.toLp 2 (B.mulVec w₂.ofLp)‖ ≤ η * (LB * ε₀) :=
        mul_le_mul_of_nonneg_left (hBw_norm.trans hmul_LB) hη0.le
      have hmul_ε : (1 + η * LB) * ε₀ = (1 - ‖xStar‖) / 2 := by
        dsimp [ε₀]; field_simp [show (1 + η * LB) ≠ 0 by positivity]
      calc
        ‖x - η • WithLp.toLp 2 (B.mulVec w₂.ofLp)‖
            ≤ ‖x‖ + ‖η • WithLp.toLp 2 (B.mulVec w₂.ofLp)‖ := norm_sub_le _ _
        _ = ‖x‖ + η * ‖WithLp.toLp 2 (B.mulVec w₂.ofLp)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
        _ ≤ (‖xStar‖ + ε₀) + η * (LB * ε₀) := by linarith only [hx_tri, hx_close, hmul_η]
        _ = ‖xStar‖ + (1 + η * LB) * ε₀ := by ring
        _ ≤ 1 := by linarith only [hmul_ε, hxStar_lt1]
    have hpg_eq : seq (k + 1) - x = -(η • WithLp.toLp 2 (B.mulVec w₂.ofLp)) := by
      rw [hstep_seq k (by omega), pgStep_eq_ite]
      dsimp only
      rw [ite_eq_left hs_le1, hs_eq]
      abel
    have hdesc := pgStep_descent hH c hη0 hx_ball
    rw [← hstep_seq k (by omega), hpg_eq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη0,
      mul_pow] at hdesc
    have hgap := spectralGap_mul_norm_orth_le hH w
    have hgap_sq : δ ^ 2 * ‖w₂‖ ^ 2 ≤ ‖WithLp.toLp 2 (B.mulVec w₂.ofLp)‖ ^ 2 := by
      dsimp only [B]
      rw [← shifted_mulVec_orthMinEigProj hH w] at hgap
      have h1 := pow_le_pow_left₀ (by positivity) hgap 2
      rwa [mul_pow] at h1
    have hx_sub := trsObj_sub_eq_of_kkt hH hKKT x
    have hw_ofLp : w.ofLp = x.ofLp - xStar.ofLp := rfl
    rw [hB_eq, hlam0, zero_div, zero_mul, add_zero, ← hw_ofLp, ← hB_def] at hx_sub
    have hc_proj_le : c_proj ≤ η ^ 2 := by
      have h1 : min 1 ((9 / 16) * (1 - ‖xmin‖ ^ 2)) / 2 ≤ 1 := by
        linarith only [min_le_left 1 ((9 / 16) * (1 - ‖xmin‖ ^ 2))]
      have h2 : (η / S) ^ 2 ≤ η ^ 2 :=
        pow_le_pow_left₀ (by positivity) (div_le_self hη0.le (by linarith only [hS_ge2])) 2
      calc c_proj ≤ 1 * (η / S) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ ≤ η ^ 2 := by linarith only [h2]
    have hγ_mul : γ * (LB + 1) ≤ 2 * c₀ * η ^ 2 * δ ^ 2 := by
      refine (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans ?_)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc_proj_le (mul_nonneg two_pos.le hc₀.le)) (sq_nonneg δ)
    rw [← hc₀_eq] at hdesc
    have hstep_ge : γ * (LB + 1) * ‖w₂‖ ^ 2 ≤ 2 * (trsObj H c x - trsObj H c (seq (k + 1))) := by
      have h1 : γ * (LB + 1) * ‖w₂‖ ^ 2 ≤ 2 * c₀ * (η ^ 2 * (δ ^ 2 * ‖w₂‖ ^ 2)) := by
        calc γ * (LB + 1) * ‖w₂‖ ^ 2 ≤ (2 * c₀ * η ^ 2 * δ ^ 2) * ‖w₂‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hγ_mul (sq_nonneg _)
          _ = 2 * c₀ * (η ^ 2 * (δ ^ 2 * ‖w₂‖ ^ 2)) := by ring
      have h2 : 2 * c₀ * (η ^ 2 * (δ ^ 2 * ‖w₂‖ ^ 2)) ≤
          2 * c₀ * (η ^ 2 * ‖WithLp.toLp 2 (B.mulVec w₂.ofLp)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgap_sq (sq_nonneg η))
          (by linarith only [hc₀])
      linarith only [h1, h2, hdesc]
    linarith only [hstep_ge, hobj_ub_aux hx_sub]
  · have hxStar_norm1 : ‖xStar‖ = 1 := le_antisymm hKKT_c.2.2.1 (not_lt.mp hxStar_lt1)
    have hv_sq_eq : ‖vStar‖ ^ 2 = 1 - ‖xmin‖ ^ 2 := by
      have : ‖xStar‖ ^ 2 = 1 := by rw [hxStar_norm1, one_pow]
      linarith only [hxStar_sq, this]
    have hv0 : vStar ≠ 0 := by
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero] at hv_sq_eq
      linarith only [hv_sq_eq, h1_sub_xmin_pos]
    have hv_pos : 0 < ‖vStar‖ := norm_pos_iff.mpr hv0
    let δ_lam := if lamStar = 0 then 1 else (η * lamStar) / (4 * (1 + η * lamStar) * (1 + η * LB))
    have hδ_lam_pos : 0 < δ_lam := by
      by_cases h0 : lamStar = 0
      · simp [δ_lam, h0]
      · simp only [δ_lam, h0, ↓reduceIte]
        have hpos : 0 < lamStar := lt_of_le_of_ne hlam_nn (Ne.symm h0)
        positivity
    let ε₀ := min (‖vStar‖ / 4) (min ((1 - ‖xmin‖) / 4) δ_lam)
    have hε₀_pos : 0 < ε₀ :=
      lt_min (by positivity) (lt_min (div_pos (by linarith) (by norm_num)) hδ_lam_pos)
    have hS_eq : S = 2 + η * (lamStar + LB) := by dsimp [S]; rw [hlamStar]
    have hc_proj_eq : c_proj = (min 1 ((9 / 16) * ‖vStar‖ ^ 2) / 2) * (η / S) ^ 2 := by
      dsimp [c_proj]; rw [hv_sq_eq]
    refine ⟨ε₀, hε₀_pos, fun seq K hstep_seq hmem_seq k hk ↦ ?_⟩
    set x := seq k
    obtain ⟨hx_ball, hx_close⟩ := hmem_seq k (by omega)
    have hx_ball_norm : ‖x‖ ≤ 1 := (mem_unitBall_iff ι x).mp hx_ball
    set w := x - xStar
    set w₂ := orthMinEigProj hH w
    have hw_le_v : ‖w‖ ≤ ‖vStar‖ / 4 := hx_close.trans (min_le_left _ _)
    have hw₂_le : ‖w₂‖ ≤ ‖w‖ := by
      have h1 := norm_sq_eq_minEigProj_add_orthMinEigProj hH w
      nlinarith only [h1, norm_nonneg w₂, norm_nonneg w, sq_nonneg ‖minEigProj hH w‖]
    have hvx : (3 / 4) * ‖vStar‖ ^ 2 ≤ inner ℝ vStar x := by
      have h1 : x = vStar + xmin + w := by dsimp [w]; rw [← hxStar_decomp]; abel
      rw [h1, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, hv_orth_xmin, add_zero]
      have hcs : -‖vStar‖ * ‖w‖ ≤ inner ℝ vStar w := by
        have := abs_le.mp (abs_real_inner_le_norm vStar w)
        linarith only [this.1]
      nlinarith only [hcs, hw_le_v, hv_pos]
    have hlam_ball_zero : (lamStar / 2) * (1 - ‖x‖ ^ 2) = 0 := by
      rcases eq_or_lt_of_le hlam_nn with hlam0 | hlam_pos
      · rw [← hlam0]; ring
      · obtain ⟨_, hx_prev_close⟩ := hmem_seq (k - 1) (by omega)
        have hxStar_norm1 : ‖xStar‖ = 1 := by
          have h0 : ‖xStar‖ - 1 = 0 := (mul_eq_zero.mp hKKT_c.2.2.2).resolve_left hlam_pos.ne'
          linarith
        let wp := seq (k - 1) - xStar
        have hwp_le_δ : ‖wp‖ ≤ (η * lamStar) / (4 * (1 + η * lamStar) * (1 + η * LB)) := by
          have h1 : ‖wp‖ ≤ δ_lam :=
            hx_prev_close.trans ((min_le_right _ _).trans (min_le_right _ _))
          dsimp [δ_lam] at h1; rwa [ite_eq_right hlam_pos.ne'] at h1
        have hx_prev_ge : 1 - ‖wp‖ ≤ ‖seq (k - 1)‖ := by
          have htri := norm_sub_norm_le xStar (seq (k - 1))
          rw [norm_sub_rev] at htri; linarith
        have hs_prev_gt1 : 1 < ‖seq (k - 1) - η • trsGrad H c (seq (k - 1))‖ := by
          have hsp_eq : seq (k - 1) - η • trsGrad H c (seq (k - 1)) =
              (1 + η * lamStar) • seq (k - 1) - η • WithLp.toLp 2 (B.mulVec wp.ofLp) := by
            rw [trsGrad_eq_shifted_sub_smul hKKT (seq (k - 1)), hB_eq]
            ext i
            simp only [wp, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
              smul_eq_mul]
            ring
          rw [hsp_eq]
          have hBw_p : ‖WithLp.toLp 2 (B.mulVec wp.ofLp)‖ ≤ LB * ‖wp‖ :=
            opNormMat_mulVec_le B wp
          have htri_s : ‖(1 + η * lamStar) • seq (k - 1)‖ -
              ‖η • WithLp.toLp 2 (B.mulVec wp.ofLp)‖ ≤
              ‖(1 + η * lamStar) • seq (k - 1) - η • WithLp.toLp 2 (B.mulVec wp.ofLp)‖ :=
            norm_sub_norm_le _ _
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
            norm_smul, Real.norm_eq_abs, abs_of_pos hη0] at htri_s
          have h1 : (1 + η * lamStar) * (1 - ‖wp‖) - η * (LB * ‖wp‖) =
              1 + η * lamStar - (1 + η * lamStar + η * LB) * ‖wp‖ := by ring
          have h2 : (1 + η * lamStar + η * LB) * ‖wp‖ ≤
              ((1 + η * lamStar) * (1 + η * LB)) * ‖wp‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg wp)
            have hprod : 0 ≤ (η * lamStar) * (η * LB) :=
              mul_nonneg (mul_nonneg hη0.le hlam_pos.le) (mul_nonneg hη0.le hLB_nn)
            linarith only [hprod]
          have h3 : ((1 + η * lamStar) * (1 + η * LB)) * ‖wp‖ ≤ (η * lamStar) / 4 := by
            have hden : 0 < 4 * (1 + η * lamStar) * (1 + η * LB) := by positivity
            have hmul := mul_le_mul_of_nonneg_left hwp_le_δ hden.le
            have hcancel :
                (4 * (1 + η * lamStar) * (1 + η * LB)) *
                  ((η * lamStar) / (4 * (1 + η * lamStar) * (1 + η * LB))) = η * lamStar := by
              field_simp [hden.ne']
            linarith only [hmul, hcancel]
          have h4 : (1 + η * lamStar) * (1 - ‖wp‖) ≤
              (1 + η * lamStar) * ‖seq (k - 1)‖ :=
            mul_le_mul_of_nonneg_left hx_prev_ge (by positivity)
          have h5 : η * ‖WithLp.toLp 2 (B.mulVec wp.ofLp)‖ ≤ η * (LB * ‖wp‖) :=
            mul_le_mul_of_nonneg_left hBw_p hη0.le
          have hpos_ηlam : 0 < η * lamStar := mul_pos hη0 hlam_pos
          linarith only [htri_s, h1, h2, h3, h4, h5, hpos_ηlam]
        have hx_eq_pg : x = pgStep H c η (seq (k - 1)) := by
          have hk1 : k - 1 + 1 = k := by omega
          have h := hstep_seq (k - 1) (by omega)
          rwa [hk1] at h
        have hx_norm1 : ‖x‖ = 1 := by
          rw [hx_eq_pg, pgStep_eq_ite]
          dsimp only
          rw [ite_eq_right (not_le.mpr hs_prev_gt1), norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (zero_lt_one.trans hs_prev_gt1)),
            inv_mul_cancel₀ (zero_lt_one.trans hs_prev_gt1).ne']
        rw [hx_norm1]; ring
    let u := WithLp.toLp 2 (B.mulVec w₂.ofLp)
    have hvu : inner ℝ vStar u = 0 := by
      rw [inner_euclidean_eq_dotProduct, dotProduct_mulVec_comm
        (by simpa [B, sub_eq_add_neg, neg_smul] using shifted_isHermitian hH (-minEig H)),
        hBv, dotProduct_zero]
    have hs_eq : x - η • trsGrad H c x = (1 + η * lamStar) • x - η • u := by
      rw [trsGrad_eq_shifted_sub_smul hKKT x, hB_eq]
      dsimp only [B, w₂, w]
      rw [← WithLp.ofLp_sub 2 x xStar, ← shifted_mulVec_orthMinEigProj hH (x - xStar)]
      ext i
      simp only [u, w₂, w, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    have hu_le : ‖u‖ ≤ LB * ‖w₂‖ :=
      opNormMat_mulVec_le B w₂
    have hS_ge : max 1 ‖(1 + η * lamStar) • x - η • u‖ ≤ S := by
      refine max_le (by rw [hS_eq]; linarith [mul_nonneg hη0.le (add_nonneg hlam_nn hLB_nn)]) ?_
      have hw₂_le1 : ‖w₂‖ ≤ 1 := by
        have hv_le1 : ‖vStar‖ ≤ 1 := by
          nlinarith only [hxStar_sq, hKKT_c.2.2.1, sq_nonneg ‖xmin‖, norm_nonneg vStar,
            norm_nonneg xStar]
        linarith only [hw₂_le, hw_le_v, hv_le1]
      have hu_le1 : ‖u‖ ≤ LB * 1 := hu_le.trans (mul_le_mul_of_nonneg_left hw₂_le1 hLB_nn)
      calc
        ‖(1 + η * lamStar) • x - η • u‖ ≤ ‖(1 + η * lamStar) • x‖ + ‖η • u‖ := norm_sub_le _ _
        _ = (1 + η * lamStar) * ‖x‖ + η * ‖u‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
              norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
        _ ≤ (1 + η * lamStar) * 1 + η * (LB * 1) := by
            have h1 := mul_le_mul_of_nonneg_left hx_ball_norm (by positivity : 0 ≤ 1 + η * lamStar)
            have h2 := mul_le_mul_of_nonneg_left hu_le1 hη0.le
            linarith only [h1, h2]
        _ ≤ S := by rw [hS_eq]; linarith only [mul_nonneg hη0.le hLB_nn]
    have hstep_lb :=
      norm_scaled_step_sub_ge_of_orth_nonzero hv0 hvu hx_ball_norm hvx hη0 hS_pos hS_ge
    dsimp only at hstep_lb
    rw [← hc_proj_eq] at hstep_lb
    have hpg_eq : seq (k + 1) - x =
        (max 1 ‖(1 + η * lamStar) • x - η • u‖)⁻¹ • ((1 + η * lamStar) • x - η • u) - x := by
      rw [hstep_seq k (by omega), (pgStep_eq_scaled_step c η x).2.2, hs_eq]
    rw [← hpg_eq] at hstep_lb
    have hdesc := pgStep_descent hH c hη0 hx_ball
    rw [← hstep_seq k (by omega)] at hdesc
    have hgap := spectralGap_mul_norm_orth_le hH w
    have hgap_sq : δ ^ 2 * ‖w₂‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← shifted_mulVec_orthMinEigProj hH w] at hgap
      have h1 := pow_le_pow_left₀ (by positivity) hgap 2
      rwa [mul_pow] at h1
    have hx_sub := trsObj_sub_eq_of_kkt hH hKKT x
    have hw_ofLp : w.ofLp = x.ofLp - xStar.ofLp := rfl
    rw [hlam_ball_zero, add_zero, hB_eq, ← hw_ofLp, ← hB_def] at hx_sub
    have hγ_mul : γ * (LB + 1) ≤ 2 * c₀ * c_proj * δ ^ 2 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    rw [← hc₀_eq] at hdesc
    have hstep_ge : γ * (LB + 1) * ‖w₂‖ ^ 2 ≤ 2 * (trsObj H c x - trsObj H c (seq (k + 1))) := by
      have h1 : γ * (LB + 1) * ‖w₂‖ ^ 2 ≤ 2 * c₀ * (c_proj * (δ ^ 2 * ‖w₂‖ ^ 2)) := by
        calc γ * (LB + 1) * ‖w₂‖ ^ 2 ≤ (2 * c₀ * c_proj * δ ^ 2) * ‖w₂‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hγ_mul (sq_nonneg _)
          _ = 2 * c₀ * (c_proj * (δ ^ 2 * ‖w₂‖ ^ 2)) := by ring
      have h2 : 2 * c₀ * (c_proj * (δ ^ 2 * ‖w₂‖ ^ 2)) ≤ 2 * c₀ * (c_proj * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgap_sq hc_proj_pos.le)
          (by linarith only [hc₀])
      have h3 : 2 * c₀ * (c_proj * ‖u‖ ^ 2) ≤ 2 * c₀ * ‖seq (k + 1) - x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hstep_lb (by linarith only [hc₀])
      linarith only [h1, h2, h3, hdesc]
    linarith only [hstep_ge, hobj_ub_aux hx_sub]

end LocalDescentTools

end Papers.arxiv_2207_05597
