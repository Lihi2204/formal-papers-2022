module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dariusz Chruściński, Gen Kimura, Hiromichi
   Ohno, Tanmay Singal, "Bounding the Frobenius norm of a q-deformed commutator",
   arXiv:2202.11520, https://arxiv.org/abs/2202.11520, DOI:
   https://doi.org/10.1016/j.laa.2022.03.021. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2202_11520.Defs

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Normal

/-!
# General Bounds for the Frobenius Norm of a $q$-Deformed Commutator

Formalization of the general and normal matrix bounds in Section 1 and Section 2 of Chruściński,
Kimura, Ohno, and Singal, *Bounding the Frobenius norm of a
$q$-deformed commutator* (`arXiv:2202.11520`, `arxiv.tex`):

1. **Nonpositive parameter $q \le 0$**: stepwise triangle and submultiplicativity bounds, the sharp
   squared Frobenius bound $\|[A, B]_q\|_F^2 \le (1 - q)^2 \|A\|_F^2 \|B\|_F^2$, the anti-commutator
   bound $\|A B + B A\|_F^2 \le 4 \|A\|_F^2 \|B\|_F^2$, attainment by rank-one Hermitian idempotents
   (orthogonal projectors), exact evaluation $c(|\iota|) = (1 - q)^2$ for nonempty index types, and
   the empty-index boundary characterization.
2. **Normal matrix bounds for $q \ge 0$ and $q > 0$**: exact diagonal expansion of
   $\|[\mathrm{diag}(d), B]_q\|_F^2$, pointwise cross-term inequalities, the Ky Fan $(2),2$
   inequality $\|[A, B]_q\|_F^2 \le (1 + q^2) \|A\|_{(2),2}^2 \|B\|_F^2$ for normal $A$ (and its
   right-normal counterpart), the Frobenius bound
   $\|[A, B]_q\|_F^2 \le (1 + q^2) \|A\|_F^2 \|B\|_F^2$ when $A$ or $B$ is normal, the normal
   Böttcher–Wenzel $q = 1$ specialization, explicit sharpness witnesses when $|\iota| \ge 2$, and
   the $|\iota| \le 1$ strict-inequality characterization for $q > 0$.

## Main declarations

- `frobenius_norm_qCommutator_le_sub_mul`, `frobenius_norm_qCommutator_le_one_sub_mul`,
  `frobenius_norm_sq_qCommutator_le_one_sub_sq`, `frobenius_norm_sq_anticommutator_le_four`.
- `frobenius_norm_sq_eq_rank_of_isHermitian_of_isIdempotentElem`,
  `ne_zero_of_isHermitian_of_isIdempotentElem_of_rank_eq_one`,
  `frobenius_norm_eq_one_of_isHermitian_of_isIdempotentElem_of_rank_eq_one`,
  `frobenius_norm_sq_qCommutator_self_of_isHermitian_of_isIdempotentElem_of_rank`,
  `qCommutatorOptimalBound_eq_one_sub_sq`, `qCommutatorOptimalBound_neg_one`,
  `qCommutatorOptimalBound_eq_zero_of_isEmpty`,
  `not_exists_ne_zero_frobenius_norm_sq_qCommutator_eq_of_isEmpty`.
- `frobenius_norm_sq_qCommutator_diagonal_left`, `neg_two_mul_re_le_ite_mul_norm_sq_add_sq`,
  `norm_sq_sub_two_mul_re_le_one_add_sq_mul_ite`,
  `frobenius_norm_sq_qCommutator_le_kyFanTwoTwoNorm_left_of_isStarNormal`,
  `frobenius_norm_sq_qCommutator_le_kyFanTwoTwoNorm_right_of_isStarNormal`,
  `frobenius_norm_sq_qCommutator_le_of_nonneg_of_isStarNormal_or`,
  `frobenius_norm_sq_qCommutator_le_of_isStarNormal_or`,
  `frobenius_norm_sq_commutator_le_two_of_isStarNormal_or`.
- `normalSharpWitnessA`, `normalSharpWitnessB`,
  `exists_isStarNormal_ne_zero_frobenius_norm_sq_qCommutator_eq_kyFanTwoTwoNorm`,
  `exists_isStarNormal_ne_zero_frobenius_norm_sq_qCommutator_eq`,
  `frobenius_norm_sq_qCommutator_lt_kyFanTwoTwoNorm_of_card_le_one`,
  `frobenius_norm_sq_qCommutator_lt_of_card_le_one`.

## Source correspondence

-  (ll. 174–183),  (ll. 226–232), :
  `frobenius_norm_qCommutator_le_sub_mul`, `frobenius_norm_qCommutator_le_one_sub_mul`,
  `frobenius_norm_sq_qCommutator_le_one_sub_sq`, `frobenius_norm_sq_anticommutator_le_four`,
  `frobenius_norm_sq_qCommutator_self_of_isHermitian_of_isIdempotentElem_of_rank`,
  `qCommutatorOptimalBound_eq_one_sub_sq`, `qCommutatorOptimalBound_neg_one`.
- ,  (ll. 189–193, 235–269, incl. l. 251):
  `frobenius_norm_sq_qCommutator_diagonal_left`, `neg_two_mul_re_le_ite_mul_norm_sq_add_sq`,
  `norm_sq_sub_two_mul_re_le_one_add_sq_mul_ite`,
  `frobenius_norm_sq_qCommutator_le_kyFanTwoTwoNorm_left_of_isStarNormal`,
  `exists_isStarNormal_ne_zero_frobenius_norm_sq_qCommutator_eq_kyFanTwoTwoNorm`.
- Right-normal bound & Proposition 2,  (ll. 184–188, 275–293):
  `frobenius_norm_sq_qCommutator_le_kyFanTwoTwoNorm_right_of_isStarNormal`,
  `frobenius_norm_sq_qCommutator_le_of_nonneg_of_isStarNormal_or`,
  `frobenius_norm_sq_qCommutator_le_of_isStarNormal_or`,
  `frobenius_norm_sq_commutator_le_two_of_isStarNormal_or`,
  `exists_isStarNormal_ne_zero_frobenius_norm_sq_qCommutator_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_11520

open Matrix
open scoped ComplexConjugate Matrix

/-! ### 1. Nonpositive Parameter $q \le 0$ Bounds, Anti-Commutator, and Sharpness -/

section NonpositiveBounds
open scoped Matrix.Norms.Frobenius
variable {ι : Type*} [Fintype ι]

/-- For $q \le 0$, the triangle inequality gives $\|[A, B]_q\|_F \le \|A B\|_F - q \|B A\|_F$. -/
theorem frobenius_norm_qCommutator_le_sub_mul {q : ℝ} (hq : q ≤ 0) (A B : Matrix ι ι ℂ) :
    ‖qCommutator q A B‖ ≤ ‖A * B‖ - q * ‖B * A‖ := by
  calc
    ‖qCommutator q A B‖ = ‖A * B - (q : ℂ) • (B * A)‖ := by rw [qCommutator_def]
    _ ≤ ‖A * B‖ + ‖(q : ℂ) • (B * A)‖ := norm_sub_le _ _
    _ = ‖A * B‖ + |q| * ‖B * A‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖A * B‖ - q * ‖B * A‖ := by rw [abs_of_nonpos hq]; ring

/-- For $q \le 0$, submultiplicativity of the Frobenius norm yields
$\|[A, B]_q\|_F \le (1 - q) \|A\|_F \|B\|_F$. -/
theorem frobenius_norm_qCommutator_le_one_sub_mul {q : ℝ} (hq : q ≤ 0) (A B : Matrix ι ι ℂ) :
    ‖qCommutator q A B‖ ≤ (1 - q) * ‖A‖ * ‖B‖ := by
  calc
    ‖qCommutator q A B‖ ≤ ‖A * B‖ - q * ‖B * A‖ := frobenius_norm_qCommutator_le_sub_mul hq A B
    _ = ‖A * B‖ + (-q) * ‖B * A‖ := by ring
    _ ≤ ‖A‖ * ‖B‖ + (-q) * (‖B‖ * ‖A‖) :=
      add_le_add (frobenius_norm_mul A B)
        (mul_le_mul_of_nonneg_left (frobenius_norm_mul B A) (neg_nonneg.mpr hq))
    _ = (1 - q) * ‖A‖ * ‖B‖ := by ring

/-- Squared Frobenius norm bound for $q \le 0$:
$\|[A, B]_q\|_F^2 \le (1 - q)^2 \|A\|_F^2 \|B\|_F^2$. -/
theorem frobenius_norm_sq_qCommutator_le_one_sub_sq {q : ℝ} (hq : q ≤ 0)
    (A B : Matrix ι ι ℂ) :
    ‖qCommutator q A B‖ ^ 2 ≤ (1 - q) ^ 2 * ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_qCommutator_le_one_sub_mul hq A B) 2).trans_eq
    (by ring)

/-- Squared Frobenius norm bound for the matrix anti-commutator ($q = -1$):
$\|A B + B A\|_F^2 \le 4 \|A\|_F^2 \|B\|_F^2$. -/
theorem frobenius_norm_sq_anticommutator_le_four (A B : Matrix ι ι ℂ) :
    ‖A * B + B * A‖ ^ 2 ≤ 4 * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  have h := frobenius_norm_sq_qCommutator_le_one_sub_sq (q := -1) (by norm_num) A B
  rw [qCommutator_neg_one_param] at h
  linarith

/-- For any Hermitian idempotent matrix $P \in M_\iota(\mathbb{C})$, its squared Frobenius norm
equals its rank: $\|P\|_F^2 = \mathrm{rank}(P)$. -/
theorem frobenius_norm_sq_eq_rank_of_isHermitian_of_isIdempotentElem {P : Matrix ι ι ℂ}
    (hP : P.IsHermitian) (hidem : IsIdempotentElem P) :
    ‖P‖ ^ 2 = (P.rank : ℝ) := by
  classical
  let d : ι → ℂ := RCLike.ofReal ∘ hP.eigenvalues
  have hdiag : Unitary.conjStarAlgAut ℂ _ (star hP.eigenvectorUnitary) P = diagonal d :=
    hP.conjStarAlgAut_star_eigenvectorUnitary
  have hd_idem : diagonal d * diagonal d = diagonal d := by
    rw [← hdiag, ← map_mul, hidem.eq]
  have heig_sq (i : ι) : hP.eigenvalues i ^ 2 = if hP.eigenvalues i ≠ 0 then 1 else 0 := by
    have hii := congr_fun₂ hd_idem i i
    simp only [diagonal_mul_diagonal, diagonal_apply_eq, d, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal] at hii
    have hre : hP.eigenvalues i * hP.eigenvalues i = hP.eigenvalues i :=
      Complex.ofReal_injective (by simpa using hii)
    by_cases hi : hP.eigenvalues i = 0
    · simp [hi]
    · have h1 : hP.eigenvalues i = 1 := mul_left_cancel₀ hi (hre.trans (mul_one _).symm)
      simp [h1]
  have hnorm_P : ‖P‖ = ‖diagonal d‖ := by
    conv_lhs => rw [hP.spectral_theorem]
    simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, d] using
      frobenius_norm_unitary_conj hP.eigenvectorUnitary (diagonal d)
  rw [hnorm_P, frobenius_norm_diagonal, EuclideanSpace.norm_sq_eq]
  have hsum : ∑ i : ι, ‖d i‖ ^ 2 = ∑ i : ι, (if hP.eigenvalues i ≠ 0 then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [d, Function.comp_apply, RCLike.norm_ofReal, sq_abs, heig_sq]
  rw [hsum, hP.rank_eq_card_non_zero_eigs, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- Every rank-one Hermitian idempotent matrix is nonzero. -/
theorem ne_zero_of_isHermitian_of_isIdempotentElem_of_rank_eq_one {P : Matrix ι ι ℂ}
    (hP : P.IsHermitian) (hidem : IsIdempotentElem P) (hrk : P.rank = 1) : P ≠ 0 := by
  intro h0
  have hsq := frobenius_norm_sq_eq_rank_of_isHermitian_of_isIdempotentElem hP hidem
  rw [hrk] at hsq
  simp [h0] at hsq

/-- Every rank-one Hermitian idempotent matrix has unit Frobenius norm: $\|P\|_F = 1$. -/
theorem frobenius_norm_eq_one_of_isHermitian_of_isIdempotentElem_of_rank_eq_one {P : Matrix ι ι ℂ}
    (hP : P.IsHermitian) (hidem : IsIdempotentElem P) (hrk : P.rank = 1) : ‖P‖ = 1 := by
  have hsq : ‖P‖ ^ 2 = 1 ^ 2 := by
    simpa [hrk] using frobenius_norm_sq_eq_rank_of_isHermitian_of_isIdempotentElem hP hidem
  exact (sq_eq_sq₀ (norm_nonneg P) zero_le_one).mp hsq

/-- Any rank-one Hermitian idempotent matrix $P$ attains the $(1 - q)^2$ Frobenius $q$-commutator
bound at $A = B = P$ for all $q \in \mathbb{R}$:
$\|[P, P]_q\|_F^2 = (1 - q)^2 \|P\|_F^2 \|P\|_F^2$. -/
theorem frobenius_norm_sq_qCommutator_self_of_isHermitian_of_isIdempotentElem_of_rank
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hidem : IsIdempotentElem P) (hrk : P.rank = 1)
    (q : ℝ) : ‖qCommutator q P P‖ ^ 2 = (1 - q) ^ 2 * ‖P‖ ^ 2 * ‖P‖ ^ 2 := by
  have hnorm : ‖P‖ = 1 :=
    frobenius_norm_eq_one_of_isHermitian_of_isIdempotentElem_of_rank_eq_one hP hidem hrk
  have hc : ‖(1 - (q : ℂ))‖ = |1 - q| := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [qCommutator_self, hidem.eq, norm_smul, hc, mul_pow, sq_abs, hnorm]
  ring

end NonpositiveBounds

section RankOneProjectorBasic
variable {ι : Type*} [DecidableEq ι]

private lemma single_same_one_eq_diagonal (i₀ : ι) :
    Matrix.single i₀ i₀ (1 : ℂ) = diagonal (Pi.single i₀ (1 : ℂ)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i₀ = i <;> simp [hi, eq_comm]
  · simp only [Matrix.single_apply, diagonal_apply_ne _ hij, ite_eq_right_iff, one_ne_zero,
      imp_false, not_and]
    rintro rfl rfl
    exact hij rfl

private lemma isHermitian_single_same_one (i₀ : ι) : (Matrix.single i₀ i₀ (1 : ℂ)).IsHermitian := by
  rw [single_same_one_eq_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = i₀ <;> simp [hi]
  · simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]

private lemma single_same_one_ne_zero (i₀ : ι) : Matrix.single i₀ i₀ (1 : ℂ) ≠ 0 := by
  intro h
  have hii := congr_fun₂ h i₀ i₀
  simp at hii

end RankOneProjectorBasic

section RankOneProjectorWitness
open scoped Matrix.Norms.Frobenius
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isIdempotentElem_single_same_one (i₀ : ι) :
    IsIdempotentElem (Matrix.single i₀ i₀ (1 : ℂ)) := by
  change Matrix.single i₀ i₀ (1 : ℂ) * Matrix.single i₀ i₀ (1 : ℂ) = Matrix.single i₀ i₀ (1 : ℂ)
  simp [single_mul_single_same]

private lemma rank_single_same_one (i₀ : ι) : (Matrix.single i₀ i₀ (1 : ℂ)).rank = 1 := by
  classical
  rw [single_same_one_eq_diagonal, rank_diagonal]
  refine Fintype.card_eq_one_iff.mpr ⟨⟨i₀, by simp⟩, fun ⟨j, hj⟩ ↦ Subtype.ext ?_⟩
  by_contra hne
  exact hj (Pi.single_eq_of_ne hne 1)

/-- Explicit attainment of the $(1 - q)^2$ Frobenius $q$-commutator bound by the diagonal matrix
unit $P = E_{i_0, i_0}$. -/
theorem frobenius_norm_sq_qCommutator_single_same_one (i₀ : ι) (q : ℝ) :
    ‖qCommutator q (Matrix.single i₀ i₀ (1 : ℂ)) (Matrix.single i₀ i₀ (1 : ℂ))‖ ^ 2 =
      (1 - q) ^ 2 * ‖Matrix.single i₀ i₀ (1 : ℂ)‖ ^ 2 * ‖Matrix.single i₀ i₀ (1 : ℂ)‖ ^ 2 :=
  frobenius_norm_sq_qCommutator_self_of_isHermitian_of_isIdempotentElem_of_rank
    (isHermitian_single_same_one i₀) (isIdempotentElem_single_same_one i₀)
    (rank_single_same_one i₀) q

end RankOneProjectorWitness

section OptimalBoundNonpositive
open scoped Matrix.Norms.Frobenius

/-- Over any nonempty finite index type, there exists a rank-one Hermitian idempotent matrix $P$
attaining $\|[P, P]_q\|_F^2 = (1 - q)^2 \|P\|_F^2 \|P\|_F^2$. -/
theorem exists_ne_zero_frobenius_norm_sq_qCommutator_eq_one_sub_sq
    {ι : Type*} [Fintype ι] [Nonempty ι] (q : ℝ) :
    ∃ P : Matrix ι ι ℂ, P.IsHermitian ∧ IsIdempotentElem P ∧ P.rank = 1 ∧ P ≠ 0 ∧
      ‖qCommutator q P P‖ ^ 2 = (1 - q) ^ 2 * ‖P‖ ^ 2 * ‖P‖ ^ 2 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨Matrix.single i₀ i₀ (1 : ℂ), isHermitian_single_same_one i₀,
    isIdempotentElem_single_same_one i₀, rank_single_same_one i₀, single_same_one_ne_zero i₀,
    frobenius_norm_sq_qCommutator_single_same_one i₀ q⟩

/-- Over a nonempty finite index type, the optimal Frobenius $q$-commutator bound equals
$(1 - q)^2$ for every $q \le 0$. -/
theorem qCommutatorOptimalBound_eq_one_sub_sq {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : q ≤ 0) : qCommutatorOptimalBound ι q = (1 - q) ^ 2 := by
  refine le_antisymm
    ((qCommutatorOptimalBound_le_iff_of_nonempty q).mpr
      (frobenius_norm_sq_qCommutator_le_one_sub_sq hq)) ?_
  obtain ⟨P, hP_herm, hP_idem, hP_rk, hP_ne, hP_eq⟩ :=
    exists_ne_zero_frobenius_norm_sq_qCommutator_eq_one_sub_sq (ι := ι) q
  have hnorm : ‖P‖ = 1 :=
    frobenius_norm_eq_one_of_isHermitian_of_isIdempotentElem_of_rank_eq_one hP_herm hP_idem hP_rk
  have hle := le_qCommutatorOptimalBound_of_ne_zero q hP_ne hP_ne
  simpa [hP_eq, hnorm] using hle

/-- Over a nonempty finite index type, the optimal anti-commutator Frobenius constant ($q = -1$)
equals $4$. -/
theorem qCommutatorOptimalBound_neg_one (ι : Type*) [Fintype ι] [Nonempty ι] :
    qCommutatorOptimalBound ι (-1) = 4 := by
  rw [qCommutatorOptimalBound_eq_one_sub_sq (by norm_num)]
  norm_num

/-- Over an empty index type, the ratio set is empty and `qCommutatorOptimalBound` equals $0$. -/
@[simp]
theorem qCommutatorOptimalBound_eq_zero_of_isEmpty (ι : Type*) [Fintype ι] [IsEmpty ι] (q : ℝ) :
    qCommutatorOptimalBound ι q = 0 := by
  have hempty : qCommutatorRatioSet ι q = ∅ := by
    ext r
    simp only [mem_qCommutatorRatioSet_iff, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro A _ hA
    exact False.elim (hA (Subsingleton.elim A 0))
  rw [qCommutatorOptimalBound_def, hempty, Real.sSup_empty]

/-- Over an empty index type, no pair of nonzero matrices exists to attain any Frobenius
$q$-commutator bound. -/
theorem not_exists_ne_zero_frobenius_norm_sq_qCommutator_eq_of_isEmpty
    (ι : Type*) [Fintype ι] [IsEmpty ι] (q c : ℝ) :
    ¬ ∃ A B : Matrix ι ι ℂ, A ≠ 0 ∧ B ≠ 0 ∧
      ‖qCommutator q A B‖ ^ 2 = c * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  rintro ⟨A, _, hA, -⟩
  exact hA (Subsingleton.elim A 0)

/-- Over an empty index type, `qCommutatorOptimalBound ι q` differs from $(1 - q)^2$ whenever
$q \ne 1$. -/
theorem qCommutatorOptimalBound_ne_one_sub_sq_of_isEmpty (ι : Type*) [Fintype ι] [IsEmpty ι]
    {q : ℝ} (hq : q ≠ 1) : qCommutatorOptimalBound ι q ≠ (1 - q) ^ 2 := by
  rw [qCommutatorOptimalBound_eq_zero_of_isEmpty]
  exact (pow_ne_zero 2 (sub_ne_zero.mpr hq.symm)).symm

end OptimalBoundNonpositive

/-! ### 2. Normal Matrix Bounds, Sharpness, and $|\iota| \le 1$ Strict Inequality -/

section NormalMatrixBounds
open scoped Matrix.Norms.Frobenius

/-- Explicit entrywise expansion of $\|[\mathrm{diag}(d), B]_q\|_F^2$ for a diagonal matrix
$\mathrm{diag}(d)$ and an arbitrary matrix $B$. -/
theorem frobenius_norm_sq_qCommutator_diagonal_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ) (d : ι → ℂ) (B : Matrix ι ι ℂ) :
    ‖qCommutator q (diagonal d) B‖ ^ 2 =
      ∑ i : ι, ∑ j : ι,
        ‖B i j‖ ^ 2 * (‖d i‖ ^ 2 + q ^ 2 * ‖d j‖ ^ 2 - 2 * q * (conj (d j) * d i).re) := by
  rw [frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hentry : qCommutator q (diagonal d) B i j = B i j * (d i - (q : ℂ) * d j) := by
    rw [qCommutator_apply, diagonal_mul, mul_diagonal]
    ring
  rw [hentry, map_mul, Complex.normSq_eq_norm_sq (B i j),
    ← Complex.normSq_eq_norm_sq (d i), ← Complex.normSq_eq_norm_sq (d j)]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Pointwise cross-term bound for $q \ge 0$: using $|d_j + q d_i|^2 \ge 0$ off the diagonal and
$q |d_i|^2 \ge 0$ on the diagonal,
$-2 q\, \mathrm{Re}(\overline{d_j} d_i) \le (1 - \delta_{ij})(|d_j|^2 + q^2 |d_i|^2)$. -/
theorem neg_two_mul_re_le_ite_mul_norm_sq_add_sq {ι : Type*} [DecidableEq ι]
    {q : ℝ} (hq : 0 ≤ q) (d : ι → ℂ) (i j : ι) :
    -2 * q * (conj (d j) * d i).re ≤
      (if i = j then 0 else 1) * (‖d j‖ ^ 2 + q ^ 2 * ‖d i‖ ^ 2) := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, zero_mul]
    have hre : (conj (d i) * d i).re = Complex.normSq (d i) := by
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hre]
    nlinarith [Complex.normSq_nonneg (d i)]
  · simp only [hij, ↓reduceIte, one_mul]
    have hpos : 0 ≤ Complex.normSq (d j + (q : ℂ) * d i) := Complex.normSq_nonneg _
    have hexpand : Complex.normSq (d j + (q : ℂ) * d i) =
        ‖d j‖ ^ 2 + q ^ 2 * ‖d i‖ ^ 2 + 2 * q * (conj (d j) * d i).re := by
      rw [← Complex.normSq_eq_norm_sq (d i), ← Complex.normSq_eq_norm_sq (d j)]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    linarith

/-- Pointwise diagonal-commutator factor bound for $q \ge 0$:
$|d_i|^2 + q^2 |d_j|^2 - 2 q\, \mathrm{Re}(\overline{d_j} d_i) \le
(1 + q^2)(|d_i|^2 + (1 - \delta_{ij}) |d_j|^2)$. -/
theorem norm_sq_sub_two_mul_re_le_one_add_sq_mul_ite {ι : Type*} [DecidableEq ι]
    {q : ℝ} (hq : 0 ≤ q) (d : ι → ℂ) (i j : ι) :
    ‖d i‖ ^ 2 + q ^ 2 * ‖d j‖ ^ 2 - 2 * q * (conj (d j) * d i).re ≤
      (1 + q ^ 2) * (‖d i‖ ^ 2 + if i = j then 0 else ‖d j‖ ^ 2) := by
  have h := neg_two_mul_re_le_ite_mul_norm_sq_add_sq hq d i j
  by_cases hij : i = j <;> simp only [hij, ↓reduceIte] at h ⊢ <;> linarith

/-- For any normal matrix $A \in M_\iota(\mathbb{C})$, arbitrary $B \in M_\iota(\mathbb{C})$, and
$q \ge 0$, $\|[A, B]_q\|_F^2 \le (1 + q^2) \|A\|_{(2),2}^2 \|B\|_F^2$. -/
theorem frobenius_norm_sq_qCommutator_le_kyFanTwoTwoNorm_left_of_isStarNormal
    {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℝ} (hq : 0 ≤ q)
    (A B : Matrix ι ι ℂ) [IsStarNormal A] :
    ‖qCommutator q A B‖ ^ 2 ≤ (1 + q ^ 2) * kyFanTwoTwoNorm A ^ 2 * ‖B‖ ^ 2 := by
  obtain ⟨U, hU, d, hd⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A
  let B' : Matrix ι ι ℂ := star U * B * U
  have hcomm : ‖qCommutator q A B‖ ^ 2 = ‖qCommutator q (diagonal d) B'‖ ^ 2 := by
    rw [← hd, frobenius_norm_sq_qCommutator_star_unitary_conj q hU A B]
  have hky : kyFanTwoTwoNorm A = kyFanTwoTwoNorm (diagonal d) := by
    rw [← hd, kyFanTwoTwoNorm_star_unitary_conj hU A]
  have hB' : ‖B'‖ ^ 2 = ‖B‖ ^ 2 := by
    simpa only [B', star_eq_conjTranspose] using frobenius_norm_sq_conj_unitary U B hU
  rw [hcomm, hky, ← hB', frobenius_norm_sq_qCommutator_diagonal_left]
  have hterm (i j : ι) :
      ‖B' i j‖ ^ 2 * (‖d i‖ ^ 2 + q ^ 2 * ‖d j‖ ^ 2 - 2 * q * (conj (d j) * d i).re) ≤
        ‖B' i j‖ ^ 2 * ((1 + q ^ 2) * kyFanTwoTwoNorm (diagonal d) ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact (norm_sq_sub_two_mul_re_le_one_add_sq_mul_ite hq d i j).trans
      (mul_le_mul_of_nonneg_left (norm_sq_add_ite_le_sq_kyFanTwoTwoNorm_diagonal d i j)
        (by positivity))
  have hB'_sum : ‖B'‖ ^ 2 = ∑ i : ι, ∑ j : ι, ‖B' i j‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_normSq]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Complex.normSq_eq_norm_sq (B' i j)
  calc
    ∑ i : ι, ∑ j : ι,
        ‖B' i j‖ ^ 2 * (‖d i‖ ^ 2 + q ^ 2 * ‖d j‖ ^ 2 - 2 * q * (conj (d j) * d i).re)
      ≤ ∑ i : ι, ∑ j : ι, ‖B' i j‖ ^ 2 * ((1 + q ^ 2) * kyFanTwoTwoNorm (diagonal d) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = (1 + q ^ 2) * kyFanTwoTwoNorm (diagonal d) ^ 2 * ∑ i : ι, ∑ j : ι, ‖B' i j‖ ^ 2 := by
        simp_rw [mul_comm (‖B' _ _‖ ^ 2), ← Finset.mul_sum]
    _ = (1 + q ^ 2) * kyFanTwoTwoNorm (diagonal d) ^ 2 * ‖B'‖ ^ 2 := by rw [hB'_sum]

/-- Right-normal Ky Fan $(2),2$ bound: if $B \in M_\iota(\mathbb{C})$ is normal and $q \ge 0$, then
$\|[A, B]_q\|_F^2 \le (1 + q^2) \|A\|_F^2 \|B\|_{(2),2}^2$. -/
theorem frobenius_norm_sq_qCommutator_le_kyFanTwoTwoNorm_right_of_isStarNormal
    {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℝ} (hq : 0 ≤ q)
    (A B : Matrix ι ι ℂ) [IsStarNormal B] :
    ‖qCommutator q A B‖ ^ 2 ≤ (1 + q ^ 2) * ‖A‖ ^ 2 * kyFanTwoTwoNorm B ^ 2 := by
  have hBH : IsStarNormal Bᴴ := by
    rw [← star_eq_conjTranspose]
    infer_instance
  calc
    ‖qCommutator q A B‖ ^ 2 = ‖qCommutator q Bᴴ Aᴴ‖ ^ 2 := by
      rw [frobenius_norm_qCommutator_conjTranspose]
    _ ≤ (1 + q ^ 2) * kyFanTwoTwoNorm Bᴴ ^ 2 * ‖Aᴴ‖ ^ 2 :=
      frobenius_norm_sq_qCommutator_le_kyFanTwoTwoNorm_left_of_isStarNormal hq Bᴴ Aᴴ
    _ = (1 + q ^ 2) * ‖A‖ ^ 2 * kyFanTwoTwoNorm B ^ 2 := by
      rw [kyFanTwoTwoNorm_conjTranspose, frobenius_norm_conjTranspose]
      ring

/-- For $q \ge 0$, if either $A$ or $B$ is normal, then
$\|[A, B]_q\|_F^2 \le (1 + q^2) \|A\|_F^2 \|B\|_F^2$. -/
theorem frobenius_norm_sq_qCommutator_le_of_nonneg_of_isStarNormal_or
    {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 ≤ q) {A B : Matrix ι ι ℂ}
    (hAB : IsStarNormal A ∨ IsStarNormal B) :
    ‖qCommutator q A B‖ ^ 2 ≤ (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  classical
  rcases hAB with hA | hB
  · refine (frobenius_norm_sq_qCommutator_le_kyFanTwoTwoNorm_left_of_isStarNormal hq A B).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sq_kyFanTwoTwoNorm_le_frobenius_norm_sq A) (by positivity))
      (sq_nonneg _)
  · refine (frobenius_norm_sq_qCommutator_le_kyFanTwoTwoNorm_right_of_isStarNormal hq A B).trans ?_
    exact mul_le_mul_of_nonneg_left (sq_kyFanTwoTwoNorm_le_frobenius_norm_sq B) (by positivity)

/-- For $q > 0$, if either $A$ or $B$ is normal, then
$\|[A, B]_q\|_F^2 \le (1 + q^2) \|A\|_F^2 \|B\|_F^2$. -/
theorem frobenius_norm_sq_qCommutator_le_of_isStarNormal_or
    {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q) {A B : Matrix ι ι ℂ}
    (hAB : IsStarNormal A ∨ IsStarNormal B) :
    ‖qCommutator q A B‖ ^ 2 ≤ (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
  frobenius_norm_sq_qCommutator_le_of_nonneg_of_isStarNormal_or hq.le hAB

/-- Böttcher–Wenzel commutator bound ($q = 1$) when either $A$ or $B$ is normal:
$\|A B - B A\|_F^2 \le 2 \|A\|_F^2 \|B\|_F^2$. -/
theorem frobenius_norm_sq_commutator_le_two_of_isStarNormal_or
    {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ} (hAB : IsStarNormal A ∨ IsStarNormal B) :
    ‖A * B - B * A‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  have h := frobenius_norm_sq_qCommutator_le_of_isStarNormal_or (q := 1) one_pos hAB
  rw [qCommutator_one_param] at h
  linarith

end NormalMatrixBounds

section NormalSharpnessWitness
open scoped Matrix.Norms.Frobenius

/-- Diagonal sharpness witness $A = \mathrm{diag}(d)$ with $d_i = 1$, $d_j = -q$ (for $j \ne i$),
and $d_k = 0$ otherwise. -/
def normalSharpWitnessA {ι : Type*} [DecidableEq ι] (i j : ι) (q : ℝ) : Matrix ι ι ℂ :=
  diagonal fun k ↦ if k = i then 1 else if k = j then -(q : ℂ) else 0

theorem normalSharpWitnessA_def {ι : Type*} [DecidableEq ι] (i j : ι) (q : ℝ) :
    normalSharpWitnessA i j q =
      diagonal fun k ↦ if k = i then 1 else if k = j then -(q : ℂ) else 0 := by rfl

@[simp]
theorem normalSharpWitnessA_apply {ι : Type*} [DecidableEq ι] (i j : ι) (q : ℝ) (k l : ι) :
    normalSharpWitnessA i j q k l =
      if k = l then (if k = i then 1 else if k = j then -(q : ℂ) else 0) else 0 := by
  simp [normalSharpWitnessA_def, diagonal_apply]

/-- Off-diagonal matrix-unit sharpness witness $B = E_{i, j}$. -/
def normalSharpWitnessB {ι : Type*} [DecidableEq ι] (i j : ι) : Matrix ι ι ℂ :=
  Matrix.single i j 1

theorem normalSharpWitnessB_def {ι : Type*} [DecidableEq ι] (i j : ι) :
    normalSharpWitnessB i j = Matrix.single i j 1 := by rfl

@[simp]
theorem normalSharpWitnessB_apply {ι : Type*} [DecidableEq ι] (i j k l : ι) :
    normalSharpWitnessB i j k l = if i = k ∧ j = l then 1 else 0 := by
  simp [normalSharpWitnessB_def, Matrix.single_apply]

/-- `normalSharpWitnessA i j q` is a normal matrix. -/
instance instIsStarNormalNormalSharpWitnessA {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (q : ℝ) : IsStarNormal (normalSharpWitnessA i j q) := by
  refine ⟨?_⟩
  rw [commute_iff_eq, normalSharpWitnessA_def, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  ext k l
  by_cases hkl : k = l <;> simp [hkl, mul_comm]

/-- Explicit theorem form of normality for `normalSharpWitnessA`. -/
theorem isStarNormal_normalSharpWitnessA {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (q : ℝ) : IsStarNormal (normalSharpWitnessA i j q) := inferInstance

/-- `normalSharpWitnessA i j q` is nonzero. -/
theorem normalSharpWitnessA_ne_zero {ι : Type*} [DecidableEq ι] (i j : ι) (q : ℝ) :
    normalSharpWitnessA i j q ≠ 0 := by
  intro h
  have hii := congr_fun₂ h i i
  simp at hii

/-- `normalSharpWitnessB i j` is nonzero. -/
theorem normalSharpWitnessB_ne_zero {ι : Type*} [DecidableEq ι] (i j : ι) :
    normalSharpWitnessB i j ≠ 0 := by
  intro h
  have hij := congr_fun₂ h i j
  simp at hij

/-- For distinct indices $i \ne j$, `normalSharpWitnessB i j` is traceless. -/
@[simp]
theorem trace_normalSharpWitnessB {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}
    (hij : i ≠ j) : (normalSharpWitnessB i j).trace = 0 := by
  rw [trace]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [diag_apply, normalSharpWitnessB_apply, ite_eq_right_iff, one_ne_zero, imp_false,
    not_and]
  rintro rfl rfl
  exact hij rfl

/-- For distinct indices $i \ne j$, the squared Ky Fan $(2),2$ norm of `normalSharpWitnessA i j q`
equals $1 + q^2$. -/
theorem sq_kyFanTwoTwoNorm_normalSharpWitnessA {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (q : ℝ) :
    kyFanTwoTwoNorm (normalSharpWitnessA i j q) ^ 2 = 1 + q ^ 2 := by
  rw [normalSharpWitnessA_def, sq_kyFanTwoTwoNorm_diagonal_of_support_pair _ hij]
  · simp [hij.symm]
  · intro k hki hkj
    simp [hki, hkj]

/-- For distinct indices $i \ne j$, the squared Frobenius norm of `normalSharpWitnessA i j q`
equals $1 + q^2$. -/
theorem frobenius_norm_sq_normalSharpWitnessA {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (q : ℝ) :
    ‖normalSharpWitnessA i j q‖ ^ 2 = 1 + q ^ 2 := by
  rw [normalSharpWitnessA_def, frobenius_norm_diagonal, EuclideanSpace.norm_sq_eq]
  have hsub :
      (∑ k : ι, ‖(if k = i then (1 : ℂ) else if k = j then -(q : ℂ) else 0)‖ ^ 2) =
        ∑ k ∈ ({i, j} : Finset ι),
          ‖(if k = i then (1 : ℂ) else if k = j then -(q : ℂ) else 0)‖ ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hk.1, hk.2]
  rw [hsub, Finset.sum_pair hij]
  simp [hij.symm]

/-- The squared Frobenius norm of `normalSharpWitnessB i j` equals $1$. -/
@[simp]
theorem frobenius_norm_sq_normalSharpWitnessB {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) : ‖normalSharpWitnessB i j‖ ^ 2 = 1 := by
  rw [frobenius_norm_sq_eq_sum_normSq]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      simp [hlj.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro k _ hki
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [hki.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Exact $q$-commutator identity
`qCommutator q (normalSharpWitnessA i j q) (normalSharpWitnessB i j) = (1 + q ^ 2) • E_{i, j}`
for distinct indices $i \ne j$. -/
theorem qCommutator_normalSharpWitness {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (q : ℝ) :
    qCommutator q (normalSharpWitnessA i j q) (normalSharpWitnessB i j) =
      (1 + (q : ℂ) ^ 2) • normalSharpWitnessB i j := by
  ext k l
  rw [qCommutator_apply, normalSharpWitnessA_def, diagonal_mul, mul_diagonal,
    Matrix.smul_apply, smul_eq_mul, normalSharpWitnessB_apply]
  by_cases hik : i = k <;> by_cases hjl : j = l
  · subst hik hjl
    simp only [and_self, ↓reduceIte, hij.symm, mul_one]
    ring
  · simp [hik, hjl]
  · simp [hik, hjl]
  · simp [hik, hjl]

/-- Exact attainment of the Ky Fan $(2),2$ normal $q$-commutator inequality by
`(normalSharpWitnessA i j q, normalSharpWitnessB i j)` for $i \ne j$ and all $q \in \mathbb{R}$. -/
theorem frobenius_norm_sq_qCommutator_normalSharpWitness_eq_kyFanTwoTwoNorm
    {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) (q : ℝ) :
    ‖qCommutator q (normalSharpWitnessA i j q) (normalSharpWitnessB i j)‖ ^ 2 =
      (1 + q ^ 2) * kyFanTwoTwoNorm (normalSharpWitnessA i j q) ^ 2 *
        ‖normalSharpWitnessB i j‖ ^ 2 := by
  have hc : ‖(1 + (q : ℂ) ^ 2)‖ = 1 + q ^ 2 := by
    have hcast : (1 + (q : ℂ) ^ 2) = ((1 + q ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [qCommutator_normalSharpWitness hij q, norm_smul, hc, mul_pow,
    sq_kyFanTwoTwoNorm_normalSharpWitnessA hij q, frobenius_norm_sq_normalSharpWitnessB]
  ring

/-- Exact attainment of the Frobenius normal $q$-commutator inequality by
`(normalSharpWitnessA i j q, normalSharpWitnessB i j)` for $i \ne j$ and all $q \in \mathbb{R}$. -/
theorem frobenius_norm_sq_qCommutator_normalSharpWitness_eq_frobenius
    {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) (q : ℝ) :
    ‖qCommutator q (normalSharpWitnessA i j q) (normalSharpWitnessB i j)‖ ^ 2 =
      (1 + q ^ 2) * ‖normalSharpWitnessA i j q‖ ^ 2 * ‖normalSharpWitnessB i j‖ ^ 2 := by
  rw [frobenius_norm_sq_qCommutator_normalSharpWitness_eq_kyFanTwoTwoNorm hij q,
    sq_kyFanTwoTwoNorm_normalSharpWitnessA hij q, frobenius_norm_sq_normalSharpWitnessA hij q]

/-- Whenever $|\iota| \ge 2$, the Ky Fan $(2),2$ normal $q$-commutator bound is attained by a
nonzero normal matrix $A$ and a nonzero traceless matrix $B$. -/
theorem exists_isStarNormal_ne_zero_frobenius_norm_sq_qCommutator_eq_kyFanTwoTwoNorm
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι) (q : ℝ) :
    ∃ A B : Matrix ι ι ℂ, IsStarNormal A ∧ A ≠ 0 ∧ B ≠ 0 ∧ B.trace = 0 ∧
      ‖qCommutator q A B‖ ^ 2 = (1 + q ^ 2) * kyFanTwoTwoNorm A ^ 2 * ‖B‖ ^ 2 := by
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  exact ⟨normalSharpWitnessA i j q, normalSharpWitnessB i j,
    isStarNormal_normalSharpWitnessA i j q, normalSharpWitnessA_ne_zero i j q,
    normalSharpWitnessB_ne_zero i j, trace_normalSharpWitnessB hij,
    frobenius_norm_sq_qCommutator_normalSharpWitness_eq_kyFanTwoTwoNorm hij q⟩

/-- Whenever $|\iota| \ge 2$, the Frobenius normal $q$-commutator bound is attained by a nonzero
normal matrix $A$ and a nonzero traceless matrix $B$. -/
theorem exists_isStarNormal_ne_zero_frobenius_norm_sq_qCommutator_eq
    {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι) (q : ℝ) :
    ∃ A B : Matrix ι ι ℂ, IsStarNormal A ∧ A ≠ 0 ∧ B ≠ 0 ∧ B.trace = 0 ∧
      ‖qCommutator q A B‖ ^ 2 = (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  classical
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  exact ⟨normalSharpWitnessA i j q, normalSharpWitnessB i j,
    isStarNormal_normalSharpWitnessA i j q, normalSharpWitnessA_ne_zero i j q,
    normalSharpWitnessB_ne_zero i j, trace_normalSharpWitnessB hij,
    frobenius_norm_sq_qCommutator_normalSharpWitness_eq_frobenius hij q⟩

/-- When $|\iota| \le 1$, all matrices commute and $\|[A, B]_q\|_F^2 =
(1 - q)^2 \|A\|_F^2 \|B\|_F^2$ for every $q \in \mathbb{R}$ and $A, B \in M_\iota(\mathbb{C})$. -/
theorem frobenius_norm_sq_qCommutator_eq_of_card_le_one {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι ≤ 1) (q : ℝ) (A B : Matrix ι ι ℂ) :
    ‖qCommutator q A B‖ ^ 2 = (1 - q) ^ 2 * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    have hcomm : Commute A B := by
      ext i j
      rw [Subsingleton.elim i i₀, Subsingleton.elim j i₀, Matrix.mul_apply, Matrix.mul_apply,
        Fintype.sum_subsingleton _ i₀, Fintype.sum_subsingleton _ i₀, mul_comm]
    have hnorm_eq (X : Matrix ι ι ℂ) : ‖X‖ ^ 2 = ‖X i₀ i₀‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_normSq, Fintype.sum_subsingleton _ i₀,
        Fintype.sum_subsingleton _ i₀, Complex.normSq_eq_norm_sq]
    have hab : (A * B) i₀ i₀ = A i₀ i₀ * B i₀ i₀ := by
      rw [Matrix.mul_apply, Fintype.sum_subsingleton _ i₀]
    have hc : ‖(1 - (q : ℂ))‖ = |1 - q| := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [qCommutator_of_commute q hcomm, norm_smul, hc, mul_pow, sq_abs, hnorm_eq (A * B),
      hnorm_eq A, hnorm_eq B, hab, norm_mul, mul_pow]
    ring
  · have hemp : IsEmpty ι := not_nonempty_iff.mp hne
    rw [Subsingleton.elim A 0]
    simp

/-- When $|\iota| \le 1$ and $q > 0$, every pair of nonzero matrices $A, B \in M_\iota(\mathbb{C})$
satisfies the strict inequality $\|[A, B]_q\|_F^2 < (1 + q^2) \|A\|_F^2 \|B\|_F^2$. -/
theorem frobenius_norm_sq_qCommutator_lt_of_card_le_one {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι ≤ 1) {q : ℝ} (hq : 0 < q) {A B : Matrix ι ι ℂ}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    ‖qCommutator q A B‖ ^ 2 < (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  rw [frobenius_norm_sq_qCommutator_eq_of_card_le_one hcard q A B]
  have hpos : 0 < ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
    mul_pos (pow_pos (norm_pos_iff.mpr hA) 2) (pow_pos (norm_pos_iff.mpr hB) 2)
  have hlt : (1 - q) ^ 2 < 1 + q ^ 2 := by linarith
  nlinarith

/-- When $|\iota| \le 1$ and $q > 0$, every pair of nonzero matrices $A, B \in M_\iota(\mathbb{C})$
satisfies the strict inequality $\|[A, B]_q\|_F^2 < (1 + q^2) \|A\|_{(2),2}^2 \|B\|_F^2$. -/
theorem frobenius_norm_sq_qCommutator_lt_kyFanTwoTwoNorm_of_card_le_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : Fintype.card ι ≤ 1) {q : ℝ} (hq : 0 < q)
    {A B : Matrix ι ι ℂ} (hA : A ≠ 0) (hB : B ≠ 0) :
    ‖qCommutator q A B‖ ^ 2 < (1 + q ^ 2) * kyFanTwoTwoNorm A ^ 2 * ‖B‖ ^ 2 := by
  rw [kyFanTwoTwoNorm_eq_frobenius_norm_of_card_le_two (hcard.trans (by norm_num)) A]
  exact frobenius_norm_sq_qCommutator_lt_of_card_le_one hcard hq hA hB

end NormalSharpnessWitness

end Papers.arxiv_2202_11520
