module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Morozov, Matvey Smirnov, Nikolai
   Zamarashkin, "On the optimal rank-1 approximation of matrices in the Chebyshev norm",
   arXiv:2212.01438, https://arxiv.org/abs/2212.01438, DOI:
   https://doi.org/10.1016/j.laa.2023.09.007. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Probability.Concentration.JohnsonLindenstrauss

/-!
# Low-Rank Matrix Approximation in the Chebyshev Norm

Formalization under standard Lean axioms of the Udell–Townsend randomized low-rank Chebyshev matrix
approximation bound and the identity-matrix separation between Frobenius and Chebyshev low-rank
approximations presented in Morozov, Smirnov, and Zamarashkin, *On the optimal rank-1 approximation
of matrices in the Chebyshev norm*.

Using scaled Gaussian random projections (`ProbabilityTheory.gaussianProjectionLinearMap`), row
thresholding, polarization, and the parallelogram law, every real `m × n` matrix `X` admits
a matrix `Y` of rank at most `⌈72 log(2n + 1) / ε²⌉` within Chebyshev (elementwise maximum) error
`ε * X.maxSingularValue` for any `0 < ε < 1` (without requiring `n ≤ m`). By contrast, any matrix
of rank strictly less than `n` has Frobenius distance at least `1` from the `n × n` identity matrix.

## Main declarations

* `Matrix.townsendRank`, `Matrix.townsendRank_def`, `Matrix.two_mul_natCast_add_one_pos`,
  `Matrix.townsendRank_pos`, `Matrix.le_townsendRank`: target rank `⌈72 log(2n + 1) / ε²⌉` and
  positivity / lower-bound API.
* `Matrix.exists_chebyshev_low_rank_approx`: existential Chebyshev low-rank approximation theorem
  for arbitrary dimensions `m, n : ℕ` and `0 < ε < 1`.
* `Matrix.rank_le_set_nonempty`, `Matrix.chebyshev_dist_image_bddBelow`,
  `Matrix.sInf_chebyshev_dist_rank_le_le`: nonemptiness, boundedness below, and infimum formulation
  of the Chebyshev low-rank approximation theorem.
* `Matrix.maxSingularValue_one`, `Matrix.one_le_maxSingularValue_one_sub_of_rank_lt`,
  `Matrix.one_le_frobNorm_one_sub_of_rank_lt`, `Matrix.frobNorm_dist_one_set_bddBelow`,
  `Matrix.one_le_sInf_frobNorm_one_sub_rank_le_pred`: Frobenius lower bound `1` for rank-deficient
  approximations to the `n × n` identity matrix.
* `Matrix.townsendRank_witness_lt`, `Matrix.exists_strict_rank_reduction_identity_witness`:
  concrete intended-domain witness (`n = 10000`, `ε = 1 / 2`) achieving strict rank compression on
  the identity matrix with Chebyshev error at most `1 / 2` while every such approximation has
  Frobenius error at least `1`.

## Source correspondence

* `related.tex`:
  -  (lines 5–15) -> `Matrix.townsendRank`,
    `Matrix.exists_chebyshev_low_rank_approx`, `Matrix.sInf_chebyshev_dist_rank_le_le`
  - Identity-matrix Frobenius vs Chebyshev contrast (line 17) ->
    `Matrix.maxSingularValue_one`, `Matrix.one_le_frobNorm_one_sub_of_rank_lt`,
    `Matrix.one_le_sInf_frobNorm_one_sub_rank_le_pred`,
    `Matrix.exists_strict_rank_reduction_identity_witness`

## Formalization Notes

None.
-/

public section

namespace Matrix
export PaperLib.Matrix (maxSingularValue frobNorm)
end Matrix

namespace Papers.arxiv_2212_01438

open MeasureTheory Set
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace

namespace Matrix

/-! ### 1. Target rank `townsendRank` and elementary bounds -/

/-- Target rank `⌈72 log(2n + 1) / ε²⌉` for Chebyshev `ε`-approximation of an `m × n` real matrix
relative to its spectral norm. -/
noncomputable def townsendRank (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (72 * Real.log (2 * (n : ℝ) + 1) / ε ^ 2)

/-- Definitional formula for `Matrix.townsendRank`. -/
theorem townsendRank_def (n : ℕ) (ε : ℝ) :
    townsendRank n ε = Nat.ceil (72 * Real.log (2 * (n : ℝ) + 1) / ε ^ 2) := by rfl

/-- The logarithm argument `2 * (n : ℝ) + 1` in `Matrix.townsendRank` is strictly positive for
every `n : ℕ`. -/
theorem two_mul_natCast_add_one_pos (n : ℕ) : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity

/-- Real lower bound `72 * log(2n + 1) / ε² ≤ townsendRank n ε`. -/
theorem le_townsendRank (n : ℕ) (ε : ℝ) :
    72 * Real.log (2 * (n : ℝ) + 1) / ε ^ 2 ≤ (townsendRank n ε : ℝ) :=
  Nat.le_ceil _

/-- For `1 ≤ n` and `0 < ε`, `Matrix.townsendRank n ε` is strictly positive. -/
theorem townsendRank_pos {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    0 < townsendRank n ε := by
  rw [townsendRank_def, Nat.ceil_pos]
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hlog : 0 < Real.log (2 * (n : ℝ) + 1) := Real.log_pos (by linarith)
  positivity

/-! ### 2. Gaussian-projection proof of low-rank Chebyshev approximation -/

private lemma abs_inner_sub_le_of_norm_sq_approx {E F : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
    (φ : E →ₗ[ℝ] F) {u w : E} {ε : ℝ}
    (hadd : |‖φ (u + w)‖ ^ 2 - ‖u + w‖ ^ 2| ≤ ε * ‖u + w‖ ^ 2)
    (hsub : |‖φ (u - w)‖ ^ 2 - ‖u - w‖ ^ 2| ≤ ε * ‖u - w‖ ^ 2) :
    |⟪φ u, φ w⟫_ℝ - ⟪u, w⟫_ℝ| ≤ ε * ((‖u‖ ^ 2 + ‖w‖ ^ 2) / 2) := by
  have hadd' : |‖φ u + φ w‖ ^ 2 - ‖u + w‖ ^ 2| ≤ ε * ‖u + w‖ ^ 2 := by
    simpa only [map_add] using hadd
  have hsub' : |‖φ u - φ w‖ ^ 2 - ‖u - w‖ ^ 2| ≤ ε * ‖u - w‖ ^ 2 := by
    simpa only [map_sub] using hsub
  have hpol_uw : 4 * ⟪u, w⟫_ℝ = ‖u + w‖ ^ 2 - ‖u - w‖ ^ 2 := by
    linarith [norm_add_sq_real u w, norm_sub_sq_real u w]
  have hpol_φ : 4 * ⟪φ u, φ w⟫_ℝ = ‖φ u + φ w‖ ^ 2 - ‖φ u - φ w‖ ^ 2 := by
    linarith [norm_add_sq_real (φ u) (φ w), norm_sub_sq_real (φ u) (φ w)]
  have hpara : ‖u + w‖ ^ 2 + ‖u - w‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    linarith [norm_add_sq_real u w, norm_sub_sq_real u w]
  have h4 : 4 * |⟪φ u, φ w⟫_ℝ - ⟪u, w⟫_ℝ| ≤ 4 * (ε * ((‖u‖ ^ 2 + ‖w‖ ^ 2) / 2)) := by
    calc 4 * |⟪φ u, φ w⟫_ℝ - ⟪u, w⟫_ℝ|
        = |4 * ⟪φ u, φ w⟫_ℝ - 4 * ⟪u, w⟫_ℝ| := by
          rw [← abs_of_pos (by norm_num : (0 : ℝ) < 4), ← abs_mul]
          congr 1
          ring
      _ = |(‖φ u + φ w‖ ^ 2 - ‖u + w‖ ^ 2) - (‖φ u - φ w‖ ^ 2 - ‖u - w‖ ^ 2)| := by
          rw [hpol_φ, hpol_uw]
          congr 1
          ring
      _ ≤ |‖φ u + φ w‖ ^ 2 - ‖u + w‖ ^ 2| + |‖φ u - φ w‖ ^ 2 - ‖u - w‖ ^ 2| := abs_sub _ _
      _ ≤ ε * ‖u + w‖ ^ 2 + ε * ‖u - w‖ ^ 2 := add_le_add hadd' hsub'
      _ = ε * (2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2) := by rw [← mul_add, hpara]
      _ = 4 * (ε * ((‖u‖ ^ 2 + ‖w‖ ^ 2) / 2)) := by ring
  linarith

private lemma norm_rowVec_le_maxSingularValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) : ‖PaperLib.Matrix.rowVec A i‖ ≤ PaperLib.Matrix.maxSingularValue A := by
  have hrow : PaperLib.Matrix.rowVec A i = Aᵀ.toEuclideanLin (EuclideanSpace.single i 1) := by
    ext j
    simp [Matrix.toLpLin_apply, PaperLib.Matrix.rowVec_apply]
  rw [hrow]
  simpa using PaperLib.Matrix.norm_toEuclideanLin_transpose_le A (EuclideanSpace.single i (1 : ℝ))

private lemma card_large_rows_mul_sq_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.maxSingularValue = 1) {ε : ℝ} (hε0 : 0 ≤ ε) :
    ((Finset.univ.filter fun i : Fin m ↦ ε < ‖A i‖).card : ℝ) * ε ^ 2 ≤ (n : ℝ) := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ ε < ‖A i‖
  have hrow_sq : ∀ i ∈ S, ε ^ 2 ≤ ‖PaperLib.Matrix.rowVec A i‖ ^ 2 := fun i hi ↦ by
    have hlt : ε < ‖A i‖ := (Finset.mem_filter.mp hi).2
    have hex : ∃ j : Fin n, ε < ‖A i j‖ := by
      by_contra hno
      push Not at hno
      exact not_le_of_gt hlt ((pi_norm_le_iff_of_nonneg hε0).mpr hno)
    obtain ⟨j, hj⟩ := hex
    calc ε ^ 2 ≤ ‖A i j‖ ^ 2 := pow_le_pow_left₀ hε0 hj.le 2
      _ = (A i j) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ k : Fin n, (A i k) ^ 2 :=
          Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      _ = ‖PaperLib.Matrix.rowVec A i‖ ^ 2 := (PaperLib.Matrix.norm_rowVec_sq A i).symm
  calc (S.card : ℝ) * ε ^ 2
      = ∑ _i ∈ S, ε ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, ‖PaperLib.Matrix.rowVec A i‖ ^ 2 := Finset.sum_le_sum hrow_sq
    _ ≤ ∑ i : Fin m, ‖PaperLib.Matrix.rowVec A i‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    _ = PaperLib.Matrix.frobNorm A ^ 2 := (PaperLib.Matrix.frobNorm_sq_eq_sum_row_norm_sq A).symm
    _ ≤ (Real.sqrt (Fintype.card (Fin n) : ℝ) * PaperLib.Matrix.maxSingularValue A) ^ 2 :=
        pow_le_pow_left₀ (PaperLib.Matrix.frobNorm_nonneg A)
          (PaperLib.Matrix.frobNorm_le_sqrt_card_mul_maxSingularValue A) 2
    _ = (n : ℝ) := by simp [hA, Real.sq_sqrt (Nat.cast_nonneg n)]

private lemma four_mul_card_mul_lt_pow_six {S_card n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε)
    (hS : (S_card : ℝ) * ε ^ 2 ≤ (n : ℝ)) (hrn : townsendRank n ε < n) :
    4 * (S_card : ℝ) * (n : ℝ) < (2 * (n : ℝ) + 1) ^ 6 := by
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hlog3 : (2 : ℝ) / 3 ≤ Real.log 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hlog_ge : (2 : ℝ) / 3 ≤ Real.log (2 * (n : ℝ) + 1) :=
    hlog3.trans (Real.log_le_log (by norm_num) (by linarith))
  have hr_lt : (townsendRank n ε : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hrn
  have hdiv_le : 72 * Real.log (2 * (n : ℝ) + 1) / ε ^ 2 < (n : ℝ) :=
    (le_townsendRank n ε).trans_lt hr_lt
  have h48 : (48 : ℝ) < (n : ℝ) * ε ^ 2 := by
    have hmul : 72 * Real.log (2 * (n : ℝ) + 1) < (n : ℝ) * ε ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_pos hε0)).mp hdiv_le
    linarith
  have h48S : 48 * (S_card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hSc_nonneg : (0 : ℝ) ≤ (S_card : ℝ) := Nat.cast_nonneg S_card
    calc 48 * (S_card : ℝ)
        ≤ ((n : ℝ) * ε ^ 2) * (S_card : ℝ) :=
          mul_le_mul_of_nonneg_right h48.le hSc_nonneg
      _ = ((S_card : ℝ) * ε ^ 2) * (n : ℝ) := by ring
      _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hS (by positivity)
      _ = (n : ℝ) ^ 2 := (sq (n : ℝ)).symm
  have h4Sn : 4 * (S_card : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    have hSc_nonneg : (0 : ℝ) ≤ (S_card : ℝ) := Nat.cast_nonneg S_card
    calc 4 * (S_card : ℝ) * (n : ℝ)
        ≤ 48 * (S_card : ℝ) * (n : ℝ) := by nlinarith
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_right h48S (by positivity)
      _ = (n : ℝ) ^ 3 := by ring
  have hn3_lt : (n : ℝ) ^ 3 < (2 * (n : ℝ) + 1) ^ 6 := by
    have hlt3 : (n : ℝ) ^ 3 < (2 * (n : ℝ) + 1) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    have hle6 : (2 * (n : ℝ) + 1) ^ 3 ≤ (2 * (n : ℝ) + 1) ^ 6 :=
      pow_le_pow_right₀ (by linarith) (by omega)
    exact hlt3.trans_le hle6
  exact h4Sn.trans_lt hn3_lt

private lemma exists_chebyshev_low_rank_approx_of_maxSingularValue_eq_one {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.maxSingularValue = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hrn : townsendRank n ε < n) :
    ∃ Z : Matrix (Fin m) (Fin n) ℝ, Z.rank ≤ townsendRank n ε ∧ ‖A - Z‖ ≤ ε := by
  classical
  set r := townsendRank n ε
  have hn : 1 ≤ n := by omega
  have hr_pos : 0 < r := townsendRank_pos hn hε0
  have hr_ge_one : 1 ≤ r := Nat.succ_le_of_lt hr_pos
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ ε < ‖A i‖
  let P : Finset (Fin m × Fin n) := S ×ˢ Finset.univ
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ EuclideanSpace.single j 1
  let badVec : EuclideanSpace ℝ (Fin n) → Set (Fin r → Fin n → ℝ) := fun v ↦
    {G | ‖ProbabilityTheory.gaussianProjectionLinearMap G v‖ ^ 2 < (1 - ε) * ‖v‖ ^ 2 ∨
      (1 + ε) * ‖v‖ ^ 2 < ‖ProbabilityTheory.gaussianProjectionLinearMap G v‖ ^ 2}
  let badPair : Fin m × Fin n → Set (Fin r → Fin n → ℝ) := fun p ↦
    badVec (PaperLib.Matrix.rowVec A p.1 + e p.2) ∪
      badVec (PaperLib.Matrix.rowVec A p.1 - e p.2)
  let badAll : Set (Fin r → Fin n → ℝ) := ⋃ p ∈ P, badPair p
  let μ := ProbabilityTheory.jlGaussianMatrixMeasure r n
  let E : ℝ := Real.exp (-(r : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2)
  have hpair_le : ∀ p : Fin m × Fin n, μ.real (badPair p) ≤ 4 * E := fun p ↦ by
    calc μ.real (badPair p)
        ≤ μ.real (badVec (PaperLib.Matrix.rowVec A p.1 + e p.2)) +
            μ.real (badVec (PaperLib.Matrix.rowVec A p.1 - e p.2)) :=
          measureReal_union_le _ _
      _ ≤ 2 * E + 2 * E := add_le_add
          (ProbabilityTheory.measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le
            hr_ge_one hε0.le hε1 _)
          (ProbabilityTheory.measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le
            hr_ge_one hε0.le hε1 _)
      _ = 4 * E := by ring
  have hE_le : E ≤ ((2 * (n : ℝ) + 1) ^ 6)⁻¹ := by
    have hε_gap : ε ^ 2 / 6 ≤ ε ^ 2 / 2 - ε ^ 3 / 3 := by
      have hsq : 0 < ε ^ 2 := sq_pos_of_pos hε0
      nlinarith
    have hr_mul : 72 * Real.log (2 * (n : ℝ) + 1) ≤ (r : ℝ) * ε ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hε0)).mp (le_townsendRank n ε)
    have hexp_arg : -(r : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2 ≤
        -(6 * Real.log (2 * (n : ℝ) + 1)) := by
      have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have h1 : (r : ℝ) * (ε ^ 2 / 6) ≤ (r : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) :=
        mul_le_mul_of_nonneg_left hε_gap hr_nonneg
      linarith
    refine (Real.exp_le_exp.mpr hexp_arg).trans_eq ?_
    rw [Real.exp_neg,
      show (6 : ℝ) * Real.log (2 * (n : ℝ) + 1) =
        ((6 : ℕ) : ℝ) * Real.log (2 * (n : ℝ) + 1) by norm_num,
      Real.exp_nat_mul, Real.exp_log (two_mul_natCast_add_one_pos n)]
  have hP_card : (P.card : ℝ) * (4 * E) = 4 * (S.card : ℝ) * (n : ℝ) * E := by
    simp only [P, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
    ring
  have hlt_one : μ.real badAll < 1 := by
    have hS_bound := card_large_rows_mul_sq_le A hA hε0.le
    have h4Sn_lt := four_mul_card_mul_lt_pow_six hn hε0 hS_bound hrn
    have h4Sn_nonneg : 0 ≤ 4 * (S.card : ℝ) * (n : ℝ) := by positivity
    have hpow_pos : (0 : ℝ) < (2 * (n : ℝ) + 1) ^ 6 :=
      pow_pos (two_mul_natCast_add_one_pos n) 6
    calc μ.real badAll
        ≤ ∑ p ∈ P, μ.real (badPair p) := measureReal_biUnion_finset_le P badPair
      _ ≤ ∑ _p ∈ P, (4 * E) := Finset.sum_le_sum fun p _ ↦ hpair_le p
      _ = (P.card : ℝ) * (4 * E) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = 4 * (S.card : ℝ) * (n : ℝ) * E := hP_card
      _ ≤ 4 * (S.card : ℝ) * (n : ℝ) * ((2 * (n : ℝ) + 1) ^ 6)⁻¹ :=
          mul_le_mul_of_nonneg_left hE_le h4Sn_nonneg
      _ < (2 * (n : ℝ) + 1) ^ 6 * ((2 * (n : ℝ) + 1) ^ 6)⁻¹ :=
          mul_lt_mul_of_pos_right h4Sn_lt (inv_pos.mpr hpow_pos)
      _ = 1 := mul_inv_cancel₀ hpow_pos.ne'
  have hne_univ : badAll ≠ Set.univ := by
    intro hEq
    rw [hEq, probReal_univ] at hlt_one
    exact lt_irrefl 1 hlt_one
  obtain ⟨G, hG⟩ : ∃ G : Fin r → Fin n → ℝ, G ∉ badAll := by
    by_contra hall
    push Not at hall
    exact hne_univ (Set.eq_univ_of_forall hall)
  let φ := ProbabilityTheory.gaussianProjectionLinearMap G
  let U : Matrix (Fin m) (Fin r) ℝ :=
    Matrix.of fun i l ↦ if i ∈ S then φ (PaperLib.Matrix.rowVec A i) l else 0
  let V : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun l j ↦ φ (e j) l
  refine ⟨U * V, (Matrix.rank_mul_le_left U V).trans U.rank_le_width, ?_⟩
  rw [Matrix.norm_le_iff hε0.le]
  intro i j
  by_cases hi : i ∈ S
  · have hp_mem : (i, j) ∈ P := Finset.mem_product.mpr ⟨hi, Finset.mem_univ j⟩
    have hnot_pair : G ∉ badPair (i, j) := fun hmem ↦ hG (Set.mem_biUnion hp_mem hmem)
    have hnot_add : G ∉ badVec (PaperLib.Matrix.rowVec A i + e j) :=
      fun h ↦ hnot_pair (Or.inl h)
    have hnot_sub : G ∉ badVec (PaperLib.Matrix.rowVec A i - e j) :=
      fun h ↦ hnot_pair (Or.inr h)
    simp only [badVec, Set.mem_ofPred_eq, not_or, not_lt] at hnot_add hnot_sub
    have hadd_abs :
        |‖φ (PaperLib.Matrix.rowVec A i + e j)‖ ^ 2 -
          ‖PaperLib.Matrix.rowVec A i + e j‖ ^ 2| ≤
          ε * ‖PaperLib.Matrix.rowVec A i + e j‖ ^ 2 :=
      abs_sub_le_iff.mpr ⟨by linarith [hnot_add.2], by linarith [hnot_add.1]⟩
    have hsub_abs :
        |‖φ (PaperLib.Matrix.rowVec A i - e j)‖ ^ 2 -
          ‖PaperLib.Matrix.rowVec A i - e j‖ ^ 2| ≤
          ε * ‖PaperLib.Matrix.rowVec A i - e j‖ ^ 2 :=
      abs_sub_le_iff.mpr ⟨by linarith [hnot_sub.2], by linarith [hnot_sub.1]⟩
    have hinner := abs_inner_sub_le_of_norm_sq_approx φ hadd_abs hsub_abs
    have hrow_norm_sq : ‖PaperLib.Matrix.rowVec A i‖ ^ 2 ≤ 1 := by
      have hle : ‖PaperLib.Matrix.rowVec A i‖ ≤ 1 := by
        simpa only [hA] using norm_rowVec_le_maxSingularValue A i
      nlinarith [norm_nonneg (PaperLib.Matrix.rowVec A i)]
    have he_norm_sq : ‖e j‖ ^ 2 = 1 := by simp [e]
    have hinner_A : ⟪PaperLib.Matrix.rowVec A i, e j⟫_ℝ = A i j := by
      simp [e, PiLp.inner_apply, PaperLib.Matrix.rowVec_apply]
    have hUV_ij : (U * V) i j = ⟪φ (PaperLib.Matrix.rowVec A i), φ (e j)⟫_ℝ := by
      simp only [U, V, Matrix.mul_apply, Matrix.of_apply, hi, ↓reduceIte, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    rw [Matrix.sub_apply, Real.norm_eq_abs, hUV_ij, abs_sub_comm, ← hinner_A]
    refine hinner.trans ?_
    calc ε * ((‖PaperLib.Matrix.rowVec A i‖ ^ 2 + ‖e j‖ ^ 2) / 2)
        ≤ ε * ((1 + 1) / 2) := by
          gcongr
          linarith [he_norm_sq]
      _ = ε := by ring
  · have hle : ‖A i‖ ≤ ε :=
      le_of_not_gt fun hgt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
    have hUV_zero : (U * V) i j = 0 := by
      simp [U, V, Matrix.mul_apply, hi]
    rw [Matrix.sub_apply, hUV_zero, sub_zero]
    exact (norm_le_pi_norm (A i) j).trans hle

/-- Existential low-rank Chebyshev matrix approximation: for every real `m × n` matrix `X` and
every `0 < ε < 1`, there exists an `m × n` matrix `Y` of rank at most `townsendRank n ε` such
that `‖X - Y‖ ≤ ε * X.maxSingularValue`. -/
theorem exists_chebyshev_low_rank_approx {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Y : Matrix (Fin m) (Fin n) ℝ,
      Y.rank ≤ townsendRank n ε ∧ ‖X - Y‖ ≤ ε * X.maxSingularValue := by
  by_cases hnr : n ≤ townsendRank n ε
  · refine ⟨X, X.rank_le_width.trans hnr, ?_⟩
    rw [sub_self, norm_zero]
    exact mul_nonneg hε0.le (PaperLib.Matrix.maxSingularValue_nonneg X)
  · push Not at hnr
    by_cases hX : X = 0
    · subst hX
      exact ⟨0, by simp, by simp⟩
    · set σ := X.maxSingularValue
      have hσ : 0 < σ := (PaperLib.Matrix.maxSingularValue_pos_iff X).mpr hX
      let A : Matrix (Fin m) (Fin n) ℝ := σ⁻¹ • X
      have hA : A.maxSingularValue = 1 := by
        rw [PaperLib.Matrix.maxSingularValue_eq_opNorm]
        have hlin : LinearMap.toContinuousLinearMap A.toEuclideanLin =
            σ⁻¹ • LinearMap.toContinuousLinearMap X.toEuclideanLin := by
          ext v i
          simp [A, Matrix.toLpLin_apply]
        rw [hlin, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le),
          ← PaperLib.Matrix.maxSingularValue_eq_opNorm]
        exact inv_mul_cancel₀ hσ.ne'
      obtain ⟨Z, hZ_rank, hZ_err⟩ :=
        exists_chebyshev_low_rank_approx_of_maxSingularValue_eq_one A hA hε0 hε1 hnr
      refine ⟨σ • Z, ?_, ?_⟩
      · rwa [Matrix.rank_smul_of_mem_nonZeroDivisors Z (mem_nonZeroDivisors_of_ne_zero hσ.ne')]
      · have hX_eq : X = σ • A := by
          simp only [A, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
        calc ‖X - σ • Z‖
            = ‖σ • A - σ • Z‖ := by rw [← hX_eq]
          _ = ‖σ • (A - Z)‖ := by rw [smul_sub]
          _ = σ * ‖A - Z‖ := by rw [norm_smul, Real.norm_of_nonneg hσ.le]
          _ ≤ σ * ε := mul_le_mul_of_nonneg_left hZ_err hσ.le
          _ = ε * σ := mul_comm σ ε

/-! ### 3. Infimum formulation over bounded-rank matrices -/

/-- The set of `m × n` real matrices of rank at most `r` is nonempty (containing `0`). -/
theorem rank_le_set_nonempty (m n r : ℕ) :
    ({Y : Matrix (Fin m) (Fin n) ℝ | Y.rank ≤ r}).Nonempty :=
  ⟨0, by simp⟩

/-- Chebyshev approximation distances from `X` over any set of matrices are bounded below by `0`. -/
theorem chebyshev_dist_image_bddBelow {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (s : Set (Matrix (Fin m) (Fin n) ℝ)) :
    BddBelow ((fun Y : Matrix (Fin m) (Fin n) ℝ ↦ ‖X - Y‖) '' s) :=
  ⟨0, by rintro _ ⟨Y, -, rfl⟩; exact norm_nonneg _⟩

/-- Chebyshev low-rank matrix approximation theorem (infimum form): for every `m × n` real matrix
`X` and every `0 < ε < 1`, the infimum of the Chebyshev distance `‖X - Y‖` over all `m × n` real
matrices `Y` of rank at most `townsendRank n ε` is at most `ε * X.maxSingularValue`. -/
theorem sInf_chebyshev_dist_rank_le_le {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    sInf ((fun Y : Matrix (Fin m) (Fin n) ℝ ↦ ‖X - Y‖) '' {Y | Y.rank ≤ townsendRank n ε}) ≤
      ε * X.maxSingularValue := by
  obtain ⟨Y, hY_rank, hY_err⟩ := exists_chebyshev_low_rank_approx X hε0 hε1
  exact (csInf_le (chebyshev_dist_image_bddBelow X _) ⟨Y, hY_rank, rfl⟩).trans hY_err

/-! ### 4. Frobenius vs Chebyshev contrast on the identity matrix and strict rank compression -/

/-- For `1 ≤ n`, the `n × n` real identity matrix has spectral norm `1`. -/
theorem maxSingularValue_one {n : ℕ} (hn : 1 ≤ n) :
    (1 : Matrix (Fin n) (Fin n) ℝ).maxSingularValue = 1 := by
  have hid : ∀ v : EuclideanSpace ℝ (Fin n),
      (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := fun v ↦ by
    simp
  refine le_antisymm ?_ ?_
  · rw [PaperLib.Matrix.maxSingularValue_eq_opNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simp
  · let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hle := PaperLib.Matrix.norm_toEuclideanLin_le_maxSingularValue
      (1 : Matrix (Fin n) (Fin n) ℝ) e₀
    rwa [hid e₀, he₀, mul_one] at hle

/-- Any `n × n` real matrix `Y` of rank strictly less than `n` has spectral distance at least `1`
from the identity matrix. -/
theorem one_le_maxSingularValue_one_sub_of_rank_lt {n : ℕ}
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.rank < n) :
    1 ≤ (1 - Y).maxSingularValue := by
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Y.mulVecLin) := by
    have hrn := Y.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at hrn
    change Y.rank + Module.finrank ℝ (LinearMap.ker Y.mulVecLin) = n at hrn
    omega
  have hker_ne : LinearMap.ker Y.mulVecLin ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨v, hv_ker, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hker_ne
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hw_ne : w ≠ 0 := fun hw ↦ hv_ne (congrArg WithLp.ofLp hw)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let u : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)]
    exact inv_mul_cancel₀ hw_pos.ne'
  have hYw : Y.toEuclideanLin w = 0 := by
    ext i
    have hv0 : Y *ᵥ v = 0 := LinearMap.mem_ker.mp hv_ker
    simpa [w, Matrix.toLpLin_apply] using congrFun hv0 i
  have h1Yu : (1 - Y).toEuclideanLin u = u := by
    have hsub : (1 - Y).toEuclideanLin u =
        (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin u - Y.toEuclideanLin u := by simp
    have h1u : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin u = u := by simp
    have hYu : Y.toEuclideanLin u = 0 := by simp [u, hYw]
    rw [hsub, h1u, hYu, sub_zero]
  have hle := PaperLib.Matrix.norm_toEuclideanLin_le_maxSingularValue (1 - Y) u
  rwa [h1Yu, hu_norm, mul_one] at hle

/-- Any `n × n` real matrix `Y` of rank strictly less than `n` has Frobenius distance at least `1`
from the identity matrix. -/
theorem one_le_frobNorm_one_sub_of_rank_lt {n : ℕ}
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.rank < n) :
    1 ≤ (1 - Y).frobNorm :=
  (one_le_maxSingularValue_one_sub_of_rank_lt hY).trans
    (PaperLib.Matrix.maxSingularValue_le_frobNorm (1 - Y))

/-- Frobenius distances from the `n × n` identity matrix over any set of matrices are bounded
below by `0`. -/
theorem frobNorm_dist_one_set_bddBelow {n : ℕ} (s : Set (Matrix (Fin n) (Fin n) ℝ)) :
    BddBelow ((fun Y : Matrix (Fin n) (Fin n) ℝ ↦ (1 - Y).frobNorm) '' s) :=
  ⟨0, by rintro _ ⟨Y, -, rfl⟩; exact PaperLib.Matrix.frobNorm_nonneg _⟩

/-- For `1 ≤ n`, the infimum of the Frobenius distance `(1 - Y).frobNorm` over all `n × n` real
matrices `Y` of rank at most `n - 1` is at least `1`. -/
theorem one_le_sInf_frobNorm_one_sub_rank_le_pred {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ sInf ((fun Y : Matrix (Fin n) (Fin n) ℝ ↦ (1 - Y).frobNorm) ''
      {Y | Y.rank ≤ n - 1}) := by
  refine le_csInf ((rank_le_set_nonempty n n (n - 1)).image _) ?_
  rintro _ ⟨Y, hY_mem, rfl⟩
  have hY_le : Y.rank ≤ n - 1 := hY_mem
  exact one_le_frobNorm_one_sub_of_rank_lt (by omega : Y.rank < n)

/-- Concrete logarithmic rank bound `townsendRank 10000 (1 / 2) < 10000`. -/
theorem townsendRank_witness_lt : townsendRank 10000 (1 / 2) < 10000 := by
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog_bound : Real.log (2 * (10000 : ℝ) + 1) < 15 * Real.log 2 := by
    have hlt : Real.log (2 * (10000 : ℝ) + 1) < Real.log ((2 : ℝ) ^ (15 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    simpa [Real.log_pow] using hlt
  have hval : 72 * Real.log (2 * ((10000 : ℕ) : ℝ) + 1) / ((1 : ℝ) / 2) ^ 2 ≤
      ((4320 : ℕ) : ℝ) := by
    norm_num at hlog_bound ⊢
    linarith
  have hle : townsendRank 10000 (1 / 2) ≤ 4320 := by
    rw [townsendRank_def]
    exact Nat.ceil_le.mpr hval
  omega

/-- Concrete intended-domain non-vacuity and separation witness (`n = 10000`, `ε = 1 / 2`): there
exists an `n × n` real matrix `Y` achieving strict rank compression `Y.rank ≤ townsendRank n (1/2)`
and `townsendRank n (1/2) < n = rank 1` with Chebyshev error `‖1 - Y‖ ≤ 1 / 2`, whereas its
Frobenius error satisfies `1 ≤ (1 - Y).frobNorm`. -/
theorem exists_strict_rank_reduction_identity_witness :
    ∃ (n : ℕ) (Y : Matrix (Fin n) (Fin n) ℝ),
      1 < n ∧
      Y.rank ≤ townsendRank n (1 / 2) ∧
      townsendRank n (1 / 2) < n ∧
      Y.rank < (1 : Matrix (Fin n) (Fin n) ℝ).rank ∧
      ‖(1 : Matrix (Fin n) (Fin n) ℝ) - Y‖ ≤ 1 / 2 ∧
      1 ≤ ((1 : Matrix (Fin n) (Fin n) ℝ) - Y).frobNorm := by
  obtain ⟨Y, hY_rank, hY_err⟩ :=
    exists_chebyshev_low_rank_approx (1 : Matrix (Fin 10000) (Fin 10000) ℝ)
      (ε := 1 / 2) (by norm_num) (by norm_num)
  have hr_lt : townsendRank 10000 (1 / 2) < 10000 := townsendRank_witness_lt
  have hY_lt : Y.rank < 10000 := hY_rank.trans_lt hr_lt
  have h1_max : (1 : Matrix (Fin 10000) (Fin 10000) ℝ).maxSingularValue = 1 :=
    maxSingularValue_one (by omega)
  have h1_rank : (1 : Matrix (Fin 10000) (Fin 10000) ℝ).rank = 10000 := by
    simp
  refine ⟨10000, Y, by omega, hY_rank, hr_lt, ?_, ?_, one_le_frobNorm_one_sub_of_rank_lt hY_lt⟩
  · exact hY_lt.trans_eq h1_rank.symm
  · simpa only [h1_max, mul_one] using hY_err

end Matrix
end Papers.arxiv_2212_01438
