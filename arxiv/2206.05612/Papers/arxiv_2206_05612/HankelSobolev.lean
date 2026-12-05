module

/- Source paper attribution (adapted work):
   Adapted from: Héctor Pijeira-Cabrera, Laura Decalo-Salgado, and Ignacio Pérez-Yzquierdo,
   "Hessenberg-Sobolev matrices and Favard type theorems", arXiv:2206.05612 (v1, 2022-06-11),
   https://arxiv.org/abs/2206.05612. Copyright (c) 2022 Héctor Pijeira-Cabrera,
   Laura Decalo-Salgado, and Ignacio Pérez-Yzquierdo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.Probability.Moments.ShohatTamarkin
public import Papers.arxiv_2206_05612.Defs

import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Intrinsic Characterization of Hankel-Sobolev Matrices and the Sobolev Moment Problem

Formalization of Section 2 (`\label{SecMatrixOper}`), Theorem 1 (`\label{ThCharact-HankelS}`), and
Subsection 2.1 (`\label{Sec-S-MomentP}`) of Pijeira-Cabrera, Decalo-Salgado, and Pérez-Yzquierdo,
*Hessenberg-Sobolev matrices and Favard type theorems* (arXiv:2206.05612v1):
1. **Uniqueness of Hankel-Sobolev decompositions** (`namespace Matrix`): uniqueness of the infinite
   Hankel component sequence in `hankelSobolevSum` and uniqueness of the finite index `d`.
2. **Shift-difference calculus for $\Phi$** (`namespace Matrix`): the first-order shift commutator
   recurrence, upward propagation of vanishing, Hankel structure of $\Phi(A, \eta - 1)$ at a
   vanishing threshold, parity transpose law for symmetric matrices, repaired characterizations of
   symmetry/antisymmetry of $\Phi(A, \eta)$, and continuous Gaussian moment counterexamples when
   $\Phi(A, \eta) = 0$.
3. **Euler's finite difference lemma** (`namespace Polynomial`): alternating binomial evaluation
   sums for polynomials of bounded degree over arbitrary commutative rings and over $\mathbb{C}$.
4. **Shifted symmetry identities and sharpness** (`namespace Matrix`, `namespace MeasureTheory`):
   exact transpose law $(U^\eta A U^{-\nu})^{\mathrm{T}} = U^\nu A U^{-\eta}$, repaired symmetry
   criteria for $\eta = \nu$ and for infinite Hankel matrices, and a positive-definite non-lacunary
   index-$1$ Gaussian Sobolev moment matrix witness with asymmetric $U^1 M U^0$.
5. **Action of $\Phi$ on Hankel-Sobolev terms and intrinsic characterization** (`namespace Matrix`):
   binomial Pochhammer evaluation of $\Phi(U^{-k} D_k H D_k U^k, 2k)$, partial-sum vanishing and
   top-component recovery, downward residual peeling, and the intrinsic $\Phi$-characterization of
   `IsHankelSobolevOfIndex`.
6. **Classical and Sobolev moment problems** (`namespace MeasureTheory`): Shohat–Tamarkin Hamburger
   determinant characterizations in infinite-Hankel form and reduction of definiteness and
   determinacy of the Sobolev moment problem to the component classical moment problems.

## Main declarations

* `hankelSobolevSum_unique`, `hankelSobolevSum_eq_zero_iff`,
  `IsHankelSobolevOfIndex.eq_of_isHankelSobolevOfIndex`.
* `phiOp_succ`, `phiOp_eq_zero_of_le`, `isInfHankel_phiOp_pred`,
  `isInfHankel_smul_phiOp_pred`, `transpose_phiOp_of_isSymm`,
  `isSymm_phiOp_of_even`, `transpose_phiOp_eq_neg_of_odd`,
  `isSymm_phiOp_iff_even_of_ne_zero`, `transpose_phiOp_eq_neg_iff_odd_of_ne_zero`,
  `isSymm_phiOp_iff`, `transpose_phiOp_eq_neg_iff`,
  `exists_isSymm_posDef_phiOp_symm_not_even_antisymm_not_odd`.
* `sum_neg_one_pow_choose_eval_eq_of_natDegree_le`,
  `sum_neg_one_pow_choose_eval_eq_zero_of_natDegree_lt`,
  `sum_neg_one_pow_choose_eval_eq_of_natDegree_eq`,
  `sum_neg_one_pow_choose_eval_complex_eq_of_natDegree_le`,
  `sum_neg_one_pow_choose_eval_complex_eq_zero_of_natDegree_lt`,
  `sum_neg_one_pow_choose_eval_complex_eq_of_natDegree_eq`.
* `transpose_infPow_upperShift_infMul_upperShiftNegPow`,
  `isSymm_infPow_upperShift_infMul_upperShiftNegPow_self`,
  `isSymm_infPow_upperShift_infMul_upperShiftNegPow_of_isInfHankel`,
  `InSobolevClassM.isPosDefInfiniteOrder_sobolevMomentMatrix`,
  `exists_isSymm_posDef_nonLacunary_not_isSymm_shift_infMul`.
* `sum_neg_one_pow_choose_mul_choose_mul_choose`,
  `phiOp_hankelSobolevTerm_two_mul`, `phiOp_hankelSobolevTerm_two_mul_add_one`,
  `phiOp_hankelSobolevTerm_eq_zero_of_gt`,
  `phiOp_sum_hankelSobolevTerm_two_mul_add_one`,
  `hankel_eq_phiOp_sum_hankelSobolevTerm`, `hankelSobolevTopTerm`,
  `phiOp_sub_hankelSobolevTopTerm_two_mul_sub_one`, `hankelSobolevResidual`,
  `hankelSobolevRecovered`, `hankelSobolevComponent`,
  `isHankelSobolevOfIndex_iff_phiOp`, `hankelSobolevRecovered_eq_of_hankelSobolevSum`.
* `exists_hamburger_infinite_support_iff_isPosDefInfiniteOrder`,
  `exists_hamburger_ncard_support_eq_iff_isPosDefOfOrder`,
  `existsUnique_hamburger_of_isPosDefOfOrder`,
  `IsClassicalMomentSolution`, `IsClassicalMomentDefinite`,
  `IsClassicalMomentDeterminate`, `IsSobolevMomentSolution`,
  `IsSobolevMomentDefinite`, `IsSobolevMomentDeterminate`,
  `isSobolevMomentDefinite_iff`, `isSobolevMomentDeterminate_iff`.

## Source correspondence

* `main.tex`: `\label{ThCharact-HankelS}`, `\label{ThCharact-01}`,
  `\label{ThCharact-02}`, `\label{Uniqueness-HankelS}`, `\label{RecF-1}`, `\label{RecuRelat}`,
  `\label{PropHankel}`, `\label{lemma-symmetric}`, `\label{Th-Suff}`, `\label{Euler_Lem}`,
  `\label{SymmMatrix}`, `\label{Th-Suff-1}`, `\label{Th-Suff-2}`, `\label{Th-Suff3}`,
  `\label{SchoTam-lemma}`, `\label{Th-hp1}`.
-/

@[expose] public section

namespace Papers.arxiv_2206_05612

open Papers.arxiv_2206_05612
open Finset Function Polynomial Matrix MeasureTheory
open scoped BigOperators Matrix Topology fwdDiff NNReal ENNReal

/-! ### 1. Uniqueness of Hankel-Sobolev Decompositions and Finite Index -/


/-- **Uniqueness of the Hankel-Sobolev decomposition**: if two sequences of infinite Hankel
matrices `H₁` and `H₂` have the same Hankel-Sobolev sum, then `H₁ = H₂`. -/
theorem hankelSobolevSum_unique {H₁ H₂ : ℕ → Matrix ℕ ℕ ℝ}
    (hH₁ : ∀ k : ℕ, (IsInfHankel (H₁ k))) (hH₂ : ∀ k : ℕ, (IsInfHankel (H₂ k)))
    (heq : hankelSobolevSum H₁ = hankelSobolevSum H₂) : H₁ = H₂ := by
  suffices hall : ∀ k : ℕ, H₁ k = H₂ k from funext hall
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hrow : ∀ j : ℕ, H₁ k 0 j = H₂ k 0 j := fun j ↦ by
      have hkj := congrFun (congrFun heq k) (k + j)
      rw [hankelSobolevSum_apply_eq_sum_range, hankelSobolevSum_apply_eq_sum_range,
        Nat.min_eq_left (Nat.le_add_right k j), Finset.sum_range_succ, Finset.sum_range_succ] at hkj
      have hprev : (∑ r ∈ Finset.range k, hankelSobolevTerm r (H₁ r) k (k + j)) =
          ∑ r ∈ Finset.range k, hankelSobolevTerm r (H₂ r) k (k + j) :=
        Finset.sum_congr rfl fun r hr ↦ by rw [ih r (Finset.mem_range.mp hr)]
      have hterm : hankelSobolevTerm k (H₁ k) k (k + j) =
          hankelSobolevTerm k (H₂ k) k (k + j) := by linarith
      have hk_le : k ≤ k ∧ k ≤ k + j := ⟨le_rfl, Nat.le_add_right k j⟩
      rw [hankelSobolevTerm_apply, hankelSobolevTerm_apply, ite_eq_left hk_le, ite_eq_left hk_le,
        Nat.sub_self, Nat.add_sub_cancel_left] at hterm
      exact mul_left_cancel₀ (sobolevDiag_diag_pos k 0).ne'
        (mul_right_cancel₀ (sobolevDiag_diag_pos k j).ne' hterm)
    ext i j
    rw [(hH₁ k).apply_eq_zero_add i j, (hH₂ k).apply_eq_zero_add i j, hrow (i + j)]

/-- The Hankel-Sobolev sum of a sequence of infinite Hankel matrices vanishes if and only if every
component matrix is zero. -/
theorem hankelSobolevSum_eq_zero_iff {H : ℕ → Matrix ℕ ℕ ℝ}
    (hH : ∀ k : ℕ, (IsInfHankel (H k))) : hankelSobolevSum H = 0 ↔ H = 0 := by
  refine ⟨fun h0 ↦ hankelSobolevSum_unique hH (fun _ ↦ isInfHankel_zero) ?_, fun h0 ↦ ?_⟩
  · rw [h0]; ext i j; simp [hankelSobolevSum_apply]
  · subst h0; ext i j; simp [hankelSobolevSum_apply]

/-- Every Hankel-Sobolev matrix of finite index `d` is nonzero. -/
theorem IsHankelSobolevOfIndex.ne_zero {M : Matrix ℕ ℕ ℝ} {d : ℕ}
    (h : (IsHankelSobolevOfIndex M) d) : M ≠ 0 := by
  rcases h with ⟨H, hH, rfl, hd_ne, _⟩
  exact fun h0 ↦ hd_ne (congrFun ((hankelSobolevSum_eq_zero_iff hH).mp h0) d)

/-- **Uniqueness of the Hankel-Sobolev index**: an infinite matrix `M` has at most one finite
Hankel-Sobolev index `d`. -/
theorem IsHankelSobolevOfIndex.eq_of_isHankelSobolevOfIndex {M : Matrix ℕ ℕ ℝ} {d₁ d₂ : ℕ}
    (h₁ : (IsHankelSobolevOfIndex M) d₁) (h₂ : (IsHankelSobolevOfIndex M) d₂) : d₁ = d₂ := by
  rcases h₁ with ⟨H₁, hH₁, rfl, hd₁_ne, hd₁_gt⟩
  rcases h₂ with ⟨H₂, hH₂, heq, hd₂_ne, hd₂_gt⟩
  have h12 : H₁ = H₂ := hankelSobolevSum_unique hH₁ hH₂ heq
  subst h12
  rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
  · exact absurd (hd₁_gt d₂ hlt) hd₂_ne
  · rfl
  · exact absurd (hd₂_gt d₁ hgt) hd₁_ne

/-- Finite-index and infinite-index Hankel-Sobolev matrices are mutually exclusive. -/
theorem IsHankelSobolevOfIndex.not_isHankelSobolevInfiniteIndex {M : Matrix ℕ ℕ ℝ} {d : ℕ}
    (h₁ : (IsHankelSobolevOfIndex M) d) : ¬ (IsHankelSobolevInfiniteIndex M) := by
  rintro ⟨H₂, hH₂, heq, hinf⟩
  rcases h₁ with ⟨H₁, hH₁, rfl, _, hd_gt⟩
  have h12 : H₁ = H₂ := hankelSobolevSum_unique hH₁ hH₂ heq
  subst h12
  obtain ⟨k, hdk, hk_ne⟩ := hinf d
  exact hk_ne (hd_gt k hdk)

/-! ### 2. Shift-Difference Calculus, Parity Symmetry, and Gaussian Counterexamples for $\Phi$ -/

/-- Linearity of `phiOp` over finite sums of infinite matrices. -/
theorem phiOp_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix ℕ ℕ ℝ) (η : ℕ) :
    phiOp (∑ k ∈ s, f k) η = ∑ k ∈ s, phiOp (f k) η := by
  simpa only [phiLinearMap_apply] using map_sum (phiLinearMap η) f s

/-- **Shift-commutator recurrence for $\Phi$**:
`Φ(A, η + 1) = U · Φ(A, η) - Φ(A, η) · U⁻¹` for every infinite real matrix `A` and `η : ℕ`. -/
theorem phiOp_succ (A : Matrix ℕ ℕ ℝ) (η : ℕ) :
    phiOp A (η + 1) = infMul upperShift (phiOp A η) - infMul (phiOp A η) lowerShift := by
  ext i j
  rw [phiOp_apply, Matrix.sub_apply, infMul_upperShift_left, infMul_lowerShift_right,
    phiOp_apply, phiOp_apply, ← Finset.sum_sub_distrib,
    TauCeti.sum_neg_one_pow_mul_choose_succ (R := ℝ) η (fun ℓ ↦ A (i + (η + 1 - ℓ)) (j + ℓ))]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hle : ℓ ≤ η := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
  rw [show i + (η + 1 - ℓ) = i + 1 + (η - ℓ) by omega,
    show i + (η + 1 - (ℓ + 1)) = i + (η - ℓ) by omega,
    show j + (ℓ + 1) = j + 1 + ℓ by omega, mul_sub]

/-- Upward propagation of vanishing for `phiOp`: if `Φ(A, η) = 0` and `η ≤ η₁`, then
`Φ(A, η₁) = 0`. -/
theorem phiOp_eq_zero_of_le {A : Matrix ℕ ℕ ℝ} {η η₁ : ℕ}
    (h : phiOp A η = 0) (hle : η ≤ η₁) : phiOp A η₁ = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
  induction k with
  | zero => simpa using h
  | succ k ih => rw [Nat.add_succ, phiOp_succ, ih, infMul_zero, zero_infMul, sub_self]

/-- Every infinite Hankel matrix is annihilated by `Φ(·, η)` for all `η ≥ 1`. -/
theorem IsInfHankel.phiOp_eq_zero_of_pos {H : Matrix ℕ ℕ ℝ} (hH : (IsInfHankel H))
    {η : ℕ} (hη : 1 ≤ η) : phiOp H η = 0 :=
  phiOp_eq_zero_of_le (by rw [phiOp_one]; exact isInfHankel_iff_upperShift_comm.mp hH) hη

/-- If `Φ(A, η + 1) = 0`, then `Φ(A, η)` is an infinite Hankel matrix. -/
theorem isInfHankel_phiOp_of_succ_eq_zero {A : Matrix ℕ ℕ ℝ} {η : ℕ}
    (h : phiOp A (η + 1) = 0) : (IsInfHankel (phiOp A η)) :=
  isInfHankel_iff_upperShift_comm.mpr (by rwa [← phiOp_succ])

/-- If `Φ(A, η) = 0` with `1 ≤ η`, then `Φ(A, η - 1)` is an infinite Hankel matrix. -/
theorem isInfHankel_phiOp_pred {A : Matrix ℕ ℕ ℝ} {η : ℕ}
    (h : phiOp A η = 0) (hη : 1 ≤ η) : IsInfHankel (phiOp A (η - 1)) :=
  isInfHankel_phiOp_of_succ_eq_zero (by rwa [Nat.sub_add_cancel hη])

/-- If `Φ(A, η) = 0` with `1 ≤ η`, then `c • Φ(A, η - 1)` is an infinite Hankel matrix for every
scalar `c : ℝ`. -/
theorem isInfHankel_smul_phiOp_pred {A : Matrix ℕ ℕ ℝ} {η : ℕ}
    (h : phiOp A η = 0) (hη : 1 ≤ η) (c : ℝ) : IsInfHankel (c • phiOp A (η - 1)) :=
  (isInfHankel_phiOp_pred h hη).smul c

/-- **Transpose parity identity for $\Phi$**: if `A` is a symmetric infinite matrix, then
`(Φ(A, η))ᵀ = (-1)^η • Φ(A, η)`. -/
theorem transpose_phiOp_of_isSymm {A : Matrix ℕ ℕ ℝ} (hA : A.IsSymm) (η : ℕ) :
    (phiOp A η)ᵀ = ((-1 : ℝ) ^ η) • phiOp A η := by
  ext i j
  rw [transpose_apply, phiOp_apply, Matrix.smul_apply, phiOp_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hle : ℓ ≤ η := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
  have hsymm : A (j + ℓ) (i + (η - ℓ)) = A (i + (η - ℓ)) (j + ℓ) :=
    congrFun (congrFun hA (i + (η - ℓ))) (j + ℓ)
  have hsign : (-1 : ℝ) ^ (η - ℓ) = (-1 : ℝ) ^ η * (-1 : ℝ) ^ ℓ := by
    rw [← pow_add, show η + ℓ = (η - ℓ) + 2 * ℓ by omega, pow_add, pow_mul]; norm_num
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self hle, Nat.choose_symm hle, hsymm, hsign]; ring

private lemma eq_zero_of_eq_neg {X : Matrix ℕ ℕ ℝ} (h : X = -X) : X = 0 := by
  ext i j; have hij := congrFun (congrFun h i) j
  simp only [Matrix.neg_apply, Matrix.zero_apply] at hij ⊢; linarith

/-- For symmetric `A` and even `η`, `Φ(A, η)` is symmetric. -/
theorem isSymm_phiOp_of_even {A : Matrix ℕ ℕ ℝ} (hA : A.IsSymm) {η : ℕ} (hη : Even η) :
    (phiOp A η).IsSymm := by
  rw [IsSymm, transpose_phiOp_of_isSymm hA η, hη.neg_one_pow, one_smul]

/-- For symmetric `A` and odd `η`, `Φ(A, η)` is antisymmetric (`(Φ(A, η))ᵀ = -Φ(A, η)`). -/
theorem transpose_phiOp_eq_neg_of_odd {A : Matrix ℕ ℕ ℝ} (hA : A.IsSymm) {η : ℕ} (hη : Odd η) :
    (phiOp A η)ᵀ = -phiOp A η := by
  rw [transpose_phiOp_of_isSymm hA η, hη.neg_one_pow, neg_one_smul]

/-- Unconditional characterization of when `Φ(A, η)` is symmetric for a symmetric matrix `A`:
`Φ(A, η)` is symmetric if and only if `η` is even or `Φ(A, η) = 0`. -/
theorem isSymm_phiOp_iff {A : Matrix ℕ ℕ ℝ} (hA : A.IsSymm) {η : ℕ} :
    (phiOp A η).IsSymm ↔ Even η ∨ phiOp A η = 0 := by
  refine ⟨fun hsymm ↦ ?_, fun h ↦ ?_⟩
  · by_cases hη : Even η
    · exact Or.inl hη
    · exact Or.inr (eq_zero_of_eq_neg
        (hsymm.symm.trans (transpose_phiOp_eq_neg_of_odd hA (Nat.not_even_iff_odd.mp hη))))
  · rcases h with hη | h0
    · exact isSymm_phiOp_of_even hA hη
    · rw [h0]; exact isSymm_zero

/-- Unconditional characterization of when `Φ(A, η)` is antisymmetric for a symmetric matrix `A`:
`(Φ(A, η))ᵀ = -Φ(A, η)` if and only if `η` is odd or `Φ(A, η) = 0`. -/
theorem transpose_phiOp_eq_neg_iff {A : Matrix ℕ ℕ ℝ} (hA : A.IsSymm) {η : ℕ} :
    (phiOp A η)ᵀ = -phiOp A η ↔ Odd η ∨ phiOp A η = 0 := by
  refine ⟨fun hanti ↦ ?_, fun h ↦ ?_⟩
  · by_cases hη : Odd η
    · exact Or.inl hη
    · exact Or.inr (eq_zero_of_eq_neg
        ((isSymm_phiOp_of_even hA (Nat.not_odd_iff_even.mp hη)).symm.trans hanti))
  · rcases h with hη | h0
    · exact transpose_phiOp_eq_neg_of_odd hA hη
    · rw [h0, transpose_zero, neg_zero]

/-- **Repaired parity equivalence for symmetric `Φ(A, η)`**: if `A` is symmetric and
`Φ(A, η) ≠ 0`, then `Φ(A, η)` is symmetric if and only if `η` is even. -/
theorem isSymm_phiOp_iff_even_of_ne_zero {A : Matrix ℕ ℕ ℝ} (hA : A.IsSymm) {η : ℕ}
    (hne : phiOp A η ≠ 0) : (phiOp A η).IsSymm ↔ Even η :=
  (isSymm_phiOp_iff hA).trans ⟨fun h ↦ h.resolve_right hne, Or.inl⟩

/-- **Repaired parity equivalence for antisymmetric `Φ(A, η)`**: if `A` is symmetric and
`Φ(A, η) ≠ 0`, then `(Φ(A, η))ᵀ = -Φ(A, η)` if and only if `η` is odd. -/
theorem transpose_phiOp_eq_neg_iff_odd_of_ne_zero {A : Matrix ℕ ℕ ℝ} (hA : A.IsSymm) {η : ℕ}
    (hne : phiOp A η ≠ 0) : (phiOp A η)ᵀ = -phiOp A η ↔ Odd η :=
  (transpose_phiOp_eq_neg_iff hA).trans ⟨fun h ↦ h.resolve_right hne, Or.inl⟩

/-- Concrete continuous moment witness refuting the unguarded converse of parity symmetry for
`phiOp`: the infinite Hankel moment matrix of `ProbabilityTheory.gaussianReal 0 1` is symmetric and
positive definite of infinite order, yet `Φ(M, 1)` is symmetric with `1` not even and `Φ(M, 2)` is
antisymmetric with `2` not odd. -/
theorem isSymm_posDef_and_phiOp_counterexample_gaussianReal :
    let M := infHankelOfSeq fun n ↦ ∫ x : ℝ, x ^ n ∂(ProbabilityTheory.gaussianReal 0 1)
    M.IsSymm ∧ (IsPosDefInfiniteOrder M) ∧
      ((phiOp M 1).IsSymm ∧ ¬ Even 1) ∧ ((phiOp M 2)ᵀ = -phiOp M 2 ∧ ¬ Odd 2) := by
  intro M
  have hH : (IsInfHankel M) := isInfHankel_infHankelOfSeq _
  have hphi1 : phiOp M 1 = 0 := hH.phiOp_eq_zero_of_pos le_rfl
  have hphi2 : phiOp M 2 = 0 := hH.phiOp_eq_zero_of_pos (by omega)
  refine ⟨hH.isSymm, fun n hn ↦ ?_, ⟨by rw [hphi1]; exact isSymm_zero, by decide⟩,
    ⟨by rw [hphi2, transpose_zero, neg_zero], by decide⟩⟩
  dsimp only [M]; rw [prefixSubmatrix_infHankelOfSeq]
  exact MeasureTheory.isHankelPosDefInfiniteOrder_gaussianReal_zero_one n hn

/-- Existence of a symmetric infinite-order positive-definite Hankel matrix `M` for which
`Φ(M, 1)` is symmetric despite `¬ Even 1` and `Φ(M, 2)` is antisymmetric despite `¬ Odd 2`. -/
theorem exists_isSymm_posDef_phiOp_symm_not_even_antisymm_not_odd :
    ∃ M : Matrix ℕ ℕ ℝ, M.IsSymm ∧ (IsPosDefInfiniteOrder M) ∧
      ((phiOp M 1).IsSymm ∧ ¬ Even 1) ∧ ((phiOp M 2)ᵀ = -phiOp M 2 ∧ ¬ Odd 2) :=
  ⟨_, isSymm_posDef_and_phiOp_counterexample_gaussianReal⟩


/-! ### 3. Euler's Finite Difference Lemma for Polynomials -/


/-- **Euler's finite difference identity**: for any polynomial `f` over a commutative ring `R` of
degree at most `ν`, the alternating binomial sum `∑_{ℓ=0}^ν (-1)^ℓ C(ν, ℓ) f(ℓ)` equals
`(-1)^ν · ν! · coeff f ν`. -/
theorem sum_neg_one_pow_choose_eval_eq_of_natDegree_le {R : Type*} [CommRing R]
    (f : R[X]) {ν : ℕ} (hdeg : f.natDegree ≤ ν) :
    (∑ ℓ ∈ Finset.range (ν + 1), (-1 : R) ^ ℓ * (ν.choose ℓ : R) * f.eval (ℓ : R)) =
      (-1 : R) ^ ν * (ν.factorial : R) * f.coeff ν := by
  have halt := TauCeti.neg_one_pow_mul_fwdDiff_iter_eq_alternating_sum
    ν (fun t : R ↦ f.eval t) (1 : R) (0 : R)
  simp only [zero_add, nsmul_one] at halt
  have hf_fun : (fun t : R ↦ f.eval t) =
      ∑ m ∈ Finset.range (ν + 1), f.coeff m • fun t : R ↦ t ^ m := by
    funext t
    simpa [Finset.sum_apply, smul_eq_mul] using f.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) t
  rw [← halt, hf_fun, fwdDiff_iter_finsetSum, Finset.sum_apply]
  simp only [fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul,
    TauCeti.fwdDiff_iter_pow_apply_zero]
  rw [Finset.sum_eq_single ν (fun m hm hmν ↦ ?_) (fun hν ↦ ?_)]
  · rw [Nat.stirlingSecond_self, Nat.cast_one, mul_one]; ring
  · have hle : m ≤ ν := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp [Nat.stirlingSecond_eq_zero_of_lt (show m < ν by omega)]
  · exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self ν)) hν

/-- **Euler's finite difference vanishing**: if `f.natDegree < ν`, then
`∑_{ℓ=0}^ν (-1)^ℓ C(ν, ℓ) f(ℓ) = 0`. -/
theorem sum_neg_one_pow_choose_eval_eq_zero_of_natDegree_lt {R : Type*} [CommRing R]
    (f : R[X]) {ν : ℕ} (hdeg : f.natDegree < ν) :
    (∑ ℓ ∈ Finset.range (ν + 1), (-1 : R) ^ ℓ * (ν.choose ℓ : R) * f.eval (ℓ : R)) = 0 := by
  rw [sum_neg_one_pow_choose_eval_eq_of_natDegree_le f hdeg.le,
    coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]

/-- **Euler's finite difference leading-coefficient formula**: if `f.natDegree = ν`, then
`∑_{ℓ=0}^ν (-1)^ℓ C(ν, ℓ) f(ℓ) = (-1)^ν · ν! · f.leadingCoeff`. -/
theorem sum_neg_one_pow_choose_eval_eq_of_natDegree_eq {R : Type*} [CommRing R]
    (f : R[X]) {ν : ℕ} (hdeg : f.natDegree = ν) :
    (∑ ℓ ∈ Finset.range (ν + 1), (-1 : R) ^ ℓ * (ν.choose ℓ : R) * f.eval (ℓ : R)) =
      (-1 : R) ^ ν * (ν.factorial : R) * f.leadingCoeff := by
  rw [sum_neg_one_pow_choose_eval_eq_of_natDegree_le f hdeg.le, ← hdeg, leadingCoeff]

/-- Complex polynomial specialization of Euler's finite difference identity for `f : ℂ[X]` with
`f.natDegree ≤ ν`. -/
theorem sum_neg_one_pow_choose_eval_complex_eq_of_natDegree_le
    (f : ℂ[X]) {ν : ℕ} (hdeg : f.natDegree ≤ ν) :
    (∑ ℓ ∈ Finset.range (ν + 1), (-1 : ℂ) ^ ℓ * (ν.choose ℓ : ℂ) * f.eval (ℓ : ℂ)) =
      (-1 : ℂ) ^ ν * (ν.factorial : ℂ) * f.coeff ν :=
  sum_neg_one_pow_choose_eval_eq_of_natDegree_le f hdeg

/-- Complex polynomial specialization of Euler's finite difference vanishing for `f : ℂ[X]` with
`f.natDegree < ν`. -/
theorem sum_neg_one_pow_choose_eval_complex_eq_zero_of_natDegree_lt
    (f : ℂ[X]) {ν : ℕ} (hdeg : f.natDegree < ν) :
    (∑ ℓ ∈ Finset.range (ν + 1), (-1 : ℂ) ^ ℓ * (ν.choose ℓ : ℂ) * f.eval (ℓ : ℂ)) = 0 :=
  sum_neg_one_pow_choose_eval_eq_zero_of_natDegree_lt f hdeg

/-- Complex polynomial specialization of Euler's finite difference leading-coefficient formula for
`f : ℂ[X]` with `f.natDegree = ν`. -/
theorem sum_neg_one_pow_choose_eval_complex_eq_of_natDegree_eq
    (f : ℂ[X]) {ν : ℕ} (hdeg : f.natDegree = ν) :
    (∑ ℓ ∈ Finset.range (ν + 1), (-1 : ℂ) ^ ℓ * (ν.choose ℓ : ℂ) * f.eval (ℓ : ℂ)) =
      (-1 : ℂ) ^ ν * (ν.factorial : ℂ) * f.leadingCoeff :=
  sum_neg_one_pow_choose_eval_eq_of_natDegree_eq f hdeg


/-! ### 4. Shifted Symmetry Identities and Non-Lacunary Sobolev Counterexample -/


/-- **Exact transpose law for two-sided shifts of a symmetric matrix**: if `A` is symmetric, then
`(U^η · A · U^{-ν})ᵀ = U^ν · A · U^{-η}` for all `η, ν : ℕ`. -/
theorem transpose_infPow_upperShift_infMul_upperShiftNegPow {A : Matrix ℕ ℕ ℝ}
    (hA : A.IsSymm) (η ν : ℕ) :
    (infMul (infPow upperShift η) (infMul A (upperShiftNegPow ν)))ᵀ =
      infMul (infPow upperShift ν) (infMul A (upperShiftNegPow η)) := by
  ext i j
  simp only [transpose_apply, infMul_infPow_upperShift_left, infMul_upperShiftNegPow_right]
  exact congrFun (congrFun hA (i + ν)) (j + η)

/-- For any symmetric matrix `A` and `η : ℕ`, the balanced shift `U^η · A · U^{-η}` is symmetric. -/
theorem isSymm_infPow_upperShift_infMul_upperShiftNegPow_self {A : Matrix ℕ ℕ ℝ}
    (hA : A.IsSymm) (η : ℕ) :
    (infMul (infPow upperShift η) (infMul A (upperShiftNegPow η))).IsSymm :=
  transpose_infPow_upperShift_infMul_upperShiftNegPow hA η η

/-- For any infinite Hankel matrix `A` and arbitrary `η, ν : ℕ`, the shifted matrix
`U^η · A · U^{-ν}` is symmetric. -/
theorem isSymm_infPow_upperShift_infMul_upperShiftNegPow_of_isInfHankel {A : Matrix ℕ ℕ ℝ}
    (hA : (IsInfHankel A)) (η ν : ℕ) :
    (infMul (infPow upperShift η) (infMul A (upperShiftNegPow ν))).IsSymm := by
  ext i j
  simp only [transpose_apply, infMul_infPow_upperShift_left, infMul_upperShiftNegPow_right]
  rw [hA.apply_eq_zero_add (j + η) (i + ν), hA.apply_eq_zero_add (i + η) (j + ν),
    show j + η + (i + ν) = i + η + (j + ν) by omega]



private lemma coeff_sum_fin_C_mul_X_pow_aux {n : ℕ} (c : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, C (c j) * X ^ (j : ℕ)).coeff (i : ℕ) = c i := by
  have hmap := map_sum (Polynomial.lcoeff ℝ (i : ℕ))
    (fun j : Fin n ↦ C (c j) * X ^ (j : ℕ)) Finset.univ
  simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow] at hmap
  rw [hmap, Finset.sum_eq_single i]
  · simp
  · exact fun j _ hji ↦ by simp [show (i : ℕ) ≠ (j : ℕ) from fun h ↦ hji (Fin.ext h.symm)]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

/-- Every Sobolev moment matrix associated with a measure tuple `μ ∈ 𝔐_d(ℝ)` is positive definite
of infinite order. -/
theorem InSobolevClassM.isPosDefInfiniteOrder_sobolevMomentMatrix {d : ℕ}
    {μ : Fin (d + 1) → Measure ℝ} (hμ : InSobolevClassM d μ) :
    (IsPosDefInfiniteOrder (sobolevMomentMatrix d μ)) := by
  rw [isPosDefInfiniteOrder_iff]; intro n _
  suffices hpd : ((prefixSubmatrix (sobolevMomentMatrix d μ)) n).PosDef from hpd.det_pos
  have hsymm : ((prefixSubmatrix (sobolevMomentMatrix d μ)) n).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, ← prefixSubmatrix_transpose,
      isSymm_sobolevMomentMatrix d μ]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun c hc ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, c i ≠ 0 := Function.ne_iff.mp hc
  let P : ℝ[X] := ∑ j : Fin n, C (c j) * X ^ (j : ℕ)
  have hP_ne : P ≠ 0 := fun h0 ↦ hi₀ <| by
    have hc0 := congrArg (fun Q : ℝ[X] ↦ Q.coeff (i₀ : ℕ)) h0
    rwa [coeff_zero, coeff_sum_fin_C_mul_X_pow_aux] at hc0
  have hquad : star c ⬝ᵥ ((prefixSubmatrix (sobolevMomentMatrix d μ)) n *ᵥ c) =
      sobolevPolyInner d μ P P := by
    dsimp only [P]; rw [sobolevPolyInner_sum_left hμ.1, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sobolevPolyInner_sum_right hμ.1, Matrix.mulVec, dotProduct, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sobolevPolyInner_C_mul_left, sobolevPolyInner_C_mul_right, prefixSubmatrix_apply,
      sobolevMomentMatrix_apply]; ring
  rw [hquad]
  exact lt_of_le_of_ne (sobolevPolyInner_self_nonneg d μ P)
    (fun h0 ↦ hP_ne (hμ.sobolevPolyInner_self_eq_zero_iff.mp h0.symm))

/-- The constant standard Gaussian tuple `fun _ ↦ gaussianReal 0 1` belongs to `𝔐_d(ℝ)` for every
`d : ℕ`. -/
theorem inSobolevClassM_gaussianReal_zero_one (d : ℕ) :
    InSobolevClassM d (fun _ ↦ ProbabilityTheory.gaussianReal 0 1) := by
  have hrep := representsHamburgerMoment_gaussianReal 0 1
  exact inSobolevClassM_iff_of_support_infinite.mpr
    ⟨fun _ ↦ hasFiniteMoments_iff.mpr hrep.integrable_pow,
      hrep.infinite_support_of_isHankelPosDefInfiniteOrder
        isHankelPosDefInfiniteOrder_gaussianReal_zero_one⟩

/-- Counterexample on an intended-domain index-$1$ Sobolev moment matrix: for
`M := sobolevMomentMatrix 1 (fun _ ↦ gaussianReal 0 1)`, `M` is symmetric, positive definite of
infinite order, and a non-lacunary Hankel-Sobolev matrix of index `1`, yet `U^1 · M · U^0` has
unequal `(0, 1)` and `(1, 0)` entries and is therefore not symmetric. -/
theorem isSymm_posDef_nonLacunary_and_not_isSymm_shift_gaussianReal :
    let M := sobolevMomentMatrix 1 (fun _ ↦ ProbabilityTheory.gaussianReal 0 1)
    M.IsSymm ∧ (IsPosDefInfiniteOrder M) ∧ (IsNonLacunaryHankelSobolevOfIndex M) 1 ∧
      infMul (infPow upperShift 1)
          (infMul M (upperShiftNegPow 0)) 0 1 ≠
        infMul (infPow upperShift 1)
          (infMul M (upperShiftNegPow 0)) 1 0 ∧
      ¬ (infMul (infPow upperShift 1)
          (infMul M (upperShiftNegPow 0))).IsSymm := by
  intro M
  have hclass := inSobolevClassM_gaussianReal_zero_one 1
  let Hγ : Matrix ℕ ℕ ℝ :=
    infHankelOfSeq fun m ↦ ∫ x : ℝ, x ^ m ∂(ProbabilityTheory.gaussianReal 0 1)
  have hHγ : IsInfHankel Hγ := isInfHankel_infHankelOfSeq _
  have hHγ00 : Hγ 0 0 = 1 := by
    change ∫ x : ℝ, x ^ 0 ∂(ProbabilityTheory.gaussianReal 0 1) = 1; simp [probReal_univ]
  have hHγ_ne : Hγ ≠ 0 := fun h0 ↦ one_ne_zero (hHγ00.symm.trans (congrFun (congrFun h0 0) 0))
  have hM_decomp : M = hankelSobolevTerm 0 Hγ + hankelSobolevTerm 1 Hγ := by
    dsimp only [M]
    rw [sobolevMomentMatrix_eq_sum_hankelSobolevTerm hclass.1, Fin.sum_univ_two]; rfl
  have hnonlac : (IsNonLacunaryHankelSobolevOfIndex M) 1 := by
    refine ⟨fun k ↦ if k ≤ 1 then Hγ else 0, fun k ↦ ?_, ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · dsimp only; split_ifs; exacts [hHγ, isInfHankel_zero]
    · rw [hankelSobolevSum_eq_sum_of_gt_zero (d := 1)
          (fun k hk ↦ ite_eq_right (by omega)), Finset.sum_range_succ, Finset.sum_range_one]
      simpa using hM_decomp
    · simp [hk, hHγ_ne]
    · simp [show ¬ k ≤ 1 by omega]
  have hentry_ne : infMul (infPow upperShift 1)
        (infMul M (upperShiftNegPow 0)) 0 1 ≠
      infMul (infPow upperShift 1)
        (infMul M (upperShiftNegPow 0)) 1 0 := by
    simp only [infMul_infPow_upperShift_left, infMul_upperShiftNegPow_right,
      Nat.zero_add, Nat.add_zero]
    have h11 : M 1 1 = Hγ 0 2 + 1 := by
      rw [hM_decomp, Matrix.add_apply, hankelSobolevTerm_zero, hHγ.apply_eq_zero_add 1 1,
        hankelSobolevTerm_apply, ite_eq_left ⟨le_rfl, le_rfl⟩]; simp [hHγ00]
    have h20 : M 2 0 = Hγ 0 2 := by
      rw [hM_decomp, Matrix.add_apply, hankelSobolevTerm_zero, hHγ.apply_eq_zero_add 2 0,
        hankelSobolevTerm_apply, ite_eq_right (by omega)]; ring
    rw [h11, h20]; linarith
  exact ⟨isSymm_sobolevMomentMatrix 1 _, hclass.isPosDefInfiniteOrder_sobolevMomentMatrix,
    hnonlac, hentry_ne, fun hsymm ↦ hentry_ne (congrFun (congrFun hsymm 0) 1).symm⟩



/-- Existence of a symmetric, infinite-order positive-definite, non-lacunary Hankel-Sobolev matrix
`M` of index `1` for which `U^1 · M · U^0` is not symmetric. -/
theorem exists_isSymm_posDef_nonLacunary_not_isSymm_shift_infMul :
    ∃ M : Matrix ℕ ℕ ℝ, M.IsSymm ∧ (IsPosDefInfiniteOrder M) ∧
      (IsNonLacunaryHankelSobolevOfIndex M) 1 ∧
      ¬ (infMul (infPow upperShift 1) (infMul M (upperShiftNegPow 0))).IsSymm := by
  obtain ⟨h1, h2, h3, _, h5⟩ :=
    isSymm_posDef_nonLacunary_and_not_isSymm_shift_gaussianReal
  exact ⟨_, h1, h2, h3, h5⟩

/-! ### 5. Action of $\Phi$ on Hankel-Sobolev Terms and Partial Sums -/

private lemma descPochhammer_shifted_prod_eval_and_deg (k i j : ℕ) :
    ∃ P : ℝ[X], P.natDegree = 2 * k ∧ P.leadingCoeff = (-1 : ℝ) ^ k ∧
      ∀ ℓ : ℕ, ℓ ≤ 2 * k →
        P.eval (ℓ : ℝ) =
          ((i + 2 * k - ℓ).descFactorial k : ℝ) * ((j + ℓ).descFactorial k : ℝ) := by
  let L₁ : ℝ[X] := -(X - C ((i + 2 * k : ℕ) : ℝ))
  let L₂ : ℝ[X] := X + C (j : ℝ)
  let Q₁ : ℝ[X] := (descPochhammer ℝ k).comp L₁
  let Q₂ : ℝ[X] := (descPochhammer ℝ k).comp L₂
  have hL₁_deg : L₁.natDegree = 1 := by dsimp only [L₁]; rw [natDegree_neg, natDegree_X_sub_C]
  have hL₁_lc : L₁.leadingCoeff = -1 := by
    dsimp only [L₁]; rw [leadingCoeff_neg, (monic_X_sub_C _).leadingCoeff]
  have hL₂_deg : L₂.natDegree = 1 := natDegree_X_add_C (j : ℝ)
  have hL₂_lc : L₂.leadingCoeff = 1 := (monic_X_add_C (j : ℝ)).leadingCoeff
  have hdp_deg : (descPochhammer ℝ k).natDegree = k := TauCeti.descPochhammer_natDegree k
  have hdp_lc : (descPochhammer ℝ k).leadingCoeff = 1 :=
    (TauCeti.monic_descPochhammer k).leadingCoeff
  have hQ₁_deg : Q₁.natDegree = k := by
    dsimp only [Q₁]; rw [natDegree_comp, hdp_deg, hL₁_deg, mul_one]
  have hQ₁_lc : Q₁.leadingCoeff = (-1 : ℝ) ^ k := by
    dsimp only [Q₁]; rw [leadingCoeff_comp (by omega), hdp_lc, hdp_deg, hL₁_lc, one_mul]
  have hQ₂_deg : Q₂.natDegree = k := by
    dsimp only [Q₂]; rw [natDegree_comp, hdp_deg, hL₂_deg, mul_one]
  have hQ₂_lc : Q₂.leadingCoeff = 1 := by
    dsimp only [Q₂]; rw [leadingCoeff_comp (by omega), hdp_lc, hdp_deg, hL₂_lc]; simp
  have hQ₁_ne : Q₁ ≠ 0 :=
    leadingCoeff_ne_zero.mp (by rw [hQ₁_lc]; exact pow_ne_zero k (by norm_num))
  have hQ₂_ne : Q₂ ≠ 0 := leadingCoeff_ne_zero.mp (by rw [hQ₂_lc]; exact one_ne_zero)
  refine ⟨Q₁ * Q₂, by rw [natDegree_mul hQ₁_ne hQ₂_ne, hQ₁_deg, hQ₂_deg, two_mul],
    by rw [leadingCoeff_mul, hQ₁_lc, hQ₂_lc, mul_one], fun ℓ hℓ ↦ ?_⟩
  rw [eval_mul]; dsimp only [Q₁, Q₂, L₁, L₂]
  rw [eval_comp, eval_comp, eval_neg, eval_sub, eval_X, eval_C, eval_add, eval_X, eval_C,
    show -((ℓ : ℝ) - ((i + 2 * k : ℕ) : ℝ)) = ((i + 2 * k - ℓ : ℕ) : ℝ) by
      rw [neg_sub, ← Nat.cast_sub (by omega)],
    show (ℓ : ℝ) + (j : ℝ) = ((j + ℓ : ℕ) : ℝ) by push_cast; ring,
    descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial]

/-- Alternating binomial convolution identity for shifted binomial coefficients:
`∑_{ℓ=0}^{2η} (-1)^ℓ C(2η, ℓ) C(i + 2η - ℓ, η) C(j + ℓ, η) = (-1)^η C(2η, η)`. -/
theorem sum_neg_one_pow_choose_mul_choose_mul_choose (η i j : ℕ) :
    (∑ ℓ ∈ Finset.range (2 * η + 1),
      (-1 : ℝ) ^ ℓ * ((2 * η).choose ℓ : ℝ) *
        ((i + 2 * η - ℓ).choose η : ℝ) * ((j + ℓ).choose η : ℝ)) =
      (-1 : ℝ) ^ η * ((2 * η).choose η : ℝ) := by
  obtain ⟨P, hP_deg, hP_lc, hP_eval⟩ := descPochhammer_shifted_prod_eval_and_deg η i j
  have hsq_ne : (η.factorial : ℝ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero η))
  apply mul_left_cancel₀ hsq_ne
  rw [Finset.mul_sum]
  have hsum_eq : (∑ ℓ ∈ Finset.range (2 * η + 1),
      (η.factorial : ℝ) ^ 2 * ((-1 : ℝ) ^ ℓ * ((2 * η).choose ℓ : ℝ) *
        ((i + 2 * η - ℓ).choose η : ℝ) * ((j + ℓ).choose η : ℝ))) =
      ∑ ℓ ∈ Finset.range (2 * η + 1),
        (-1 : ℝ) ^ ℓ * ((2 * η).choose ℓ : ℝ) * P.eval (ℓ : ℝ) :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ by
      rw [hP_eval ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)),
        Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      push_cast; ring
  rw [hsum_eq, sum_neg_one_pow_choose_eval_eq_of_natDegree_eq P hP_deg, hP_lc]
  have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left η two_pos)
  rw [show 2 * η - η = η by omega] at hchoose
  have hchoose_cast : (((2 * η).choose η : ℝ) * (η.factorial : ℝ) * (η.factorial : ℝ)) =
      ((2 * η).factorial : ℝ) := by exact_mod_cast hchoose
  rw [show (-1 : ℝ) ^ (2 * η) = 1 by rw [pow_mul]; norm_num, one_mul, ← hchoose_cast]; ring

/-- **Action of `Φ(·, 2k)` on a single Hankel-Sobolev term**: for any infinite Hankel matrix `H`
and `k : ℕ`, `Φ(U^{-k} D_k H D_k U^k, 2k) = ((-1)^k · (2k)!) • H`. -/
theorem phiOp_hankelSobolevTerm_two_mul {H : Matrix ℕ ℕ ℝ} (hH : (IsInfHankel H)) (k : ℕ) :
    phiOp (hankelSobolevTerm k H) (2 * k) = ((-1 : ℝ) ^ k * ((2 * k).factorial : ℝ)) • H := by
  ext i j
  rw [phiOp_apply, Matrix.smul_apply, smul_eq_mul, hH.apply_eq_zero_add i j]
  obtain ⟨P, hP_deg, hP_lc, hP_eval⟩ := descPochhammer_shifted_prod_eval_and_deg k i j
  have hrew : (∑ ℓ ∈ Finset.range (2 * k + 1),
      (-1 : ℝ) ^ ℓ * ((2 * k).choose ℓ : ℝ) *
        hankelSobolevTerm k H (i + (2 * k - ℓ)) (j + ℓ)) =
      (∑ ℓ ∈ Finset.range (2 * k + 1),
        (-1 : ℝ) ^ ℓ * ((2 * k).choose ℓ : ℝ) * P.eval (ℓ : ℝ)) * H 0 (i + j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hle : ℓ ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    rw [hankelSobolevTerm_apply_of_isInfHankel hH k (i + (2 * k - ℓ)) (j + ℓ) (by omega),
      show i + (2 * k - ℓ) = i + 2 * k - ℓ by omega,
      show i + 2 * k - ℓ + (j + ℓ) - 2 * k = i + j by omega,
      hP_eval ℓ hle, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose]
    push_cast; ring
  rw [hrew, sum_neg_one_pow_choose_eval_eq_of_natDegree_eq P hP_deg, hP_lc,
    show (-1 : ℝ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num, one_mul, mul_comm ((-1 : ℝ) ^ k)]

/-- **Annihilation of a single Hankel-Sobolev term at order `2k + 1`**: for any infinite Hankel
matrix `H`, `Φ(U^{-k} D_k H D_k U^k, 2k + 1) = 0`. -/
theorem phiOp_hankelSobolevTerm_two_mul_add_one {H : Matrix ℕ ℕ ℝ} (hH : (IsInfHankel H)) (k : ℕ) :
    phiOp (hankelSobolevTerm k H) (2 * k + 1) = 0 := by
  rw [phiOp_succ, phiOp_hankelSobolevTerm_two_mul hH k, infMul_smul, smul_infMul,
    ← smul_sub, isInfHankel_iff_upperShift_comm.mp hH, smul_zero]

/-- For any infinite Hankel matrix `H` and `m > 2k`, `Φ(U^{-k} D_k H D_k U^k, m) = 0`. -/
theorem phiOp_hankelSobolevTerm_eq_zero_of_gt {H : Matrix ℕ ℕ ℝ} (hH : (IsInfHankel H))
    {k m : ℕ} (hm : 2 * k < m) : phiOp (hankelSobolevTerm k H) m = 0 :=
  phiOp_eq_zero_of_le (phiOp_hankelSobolevTerm_two_mul_add_one hH k) hm

/-- **Partial-sum annihilation at order `2η + 1`**: for any sequence `H` of infinite Hankel
matrices and `η : ℕ`, `Φ(∑_{k=0}^η U^{-k} D_k H_k D_k U^k, 2η + 1) = 0`. -/
theorem phiOp_sum_hankelSobolevTerm_two_mul_add_one {H : ℕ → Matrix ℕ ℕ ℝ}
    (hH : ∀ k : ℕ, (IsInfHankel (H k))) (η : ℕ) :
    phiOp (∑ k ∈ Finset.range (η + 1), hankelSobolevTerm k (H k)) (2 * η + 1) = 0 := by
  rw [phiOp_sum]
  exact Finset.sum_eq_zero fun k hk ↦ phiOp_hankelSobolevTerm_eq_zero_of_gt (hH k)
    (by have := Finset.mem_range.mp hk; omega)

/-- Action of `Φ(·, 2η)` on the `η`-th Hankel-Sobolev partial sum: lower-order terms `k < η`
vanish, leaving `((-1)^η · (2η)!) • H η`. -/
theorem phiOp_sum_hankelSobolevTerm_two_mul {H : ℕ → Matrix ℕ ℕ ℝ}
    (hH : ∀ k : ℕ, (IsInfHankel (H k))) (η : ℕ) :
    phiOp (∑ k ∈ Finset.range (η + 1), hankelSobolevTerm k (H k)) (2 * η) =
      ((-1 : ℝ) ^ η * ((2 * η).factorial : ℝ)) • H η := by
  rw [phiOp_sum, Finset.sum_range_succ, phiOp_hankelSobolevTerm_two_mul (hH η) η,
    Finset.sum_eq_zero fun k hk ↦ phiOp_hankelSobolevTerm_eq_zero_of_gt (hH k)
      (by have := Finset.mem_range.mp hk; omega), zero_add]

private lemma neg_one_pow_div_factorial_mul_self (η : ℕ) :
    ((-1 : ℝ) ^ η / ((2 * η).factorial : ℝ)) * ((-1 : ℝ) ^ η * ((2 * η).factorial : ℝ)) = 1 := by
  have hfac_ne : (((2 * η).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * η))
  have hsign : (-1 : ℝ) ^ η * (-1 : ℝ) ^ η = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc ((-1 : ℝ) ^ η / ((2 * η).factorial : ℝ)) * ((-1 : ℝ) ^ η * ((2 * η).factorial : ℝ))
    _ = ((-1 : ℝ) ^ η * (-1 : ℝ) ^ η) * (((2 * η).factorial : ℝ) / ((2 * η).factorial : ℝ)) := by
          ring
    _ = 1 := by rw [hsign, div_self hfac_ne, one_mul]

/-- **Top-component recovery from Hankel-Sobolev partial sums**: for any sequence `H` of infinite
Hankel matrices and `η : ℕ`,
`H η = ((-1)^η / (2η)!) • Φ(∑_{k=0}^η U^{-k} D_k H_k D_k U^k, 2η)`. -/
theorem hankel_eq_phiOp_sum_hankelSobolevTerm {H : ℕ → Matrix ℕ ℕ ℝ}
    (hH : ∀ k : ℕ, (IsInfHankel (H k))) (η : ℕ) :
    H η = ((-1 : ℝ) ^ η / ((2 * η).factorial : ℝ)) •
      phiOp (∑ k ∈ Finset.range (η + 1), hankelSobolevTerm k (H k)) (2 * η) := by
  rw [phiOp_sum_hankelSobolevTerm_two_mul hH η, smul_smul,
    neg_one_pow_div_factorial_mul_self η, one_smul]

/-- If `H k = 0` for all `k > d`, then `Φ(hankelSobolevSum H, 2d + 1) = 0`. -/
theorem phiOp_hankelSobolevSum_two_mul_add_one_of_gt_zero {H : ℕ → Matrix ℕ ℕ ℝ} {d : ℕ}
    (hH : ∀ k : ℕ, (IsInfHankel (H k))) (hd : ∀ k : ℕ, d < k → H k = 0) :
    phiOp (hankelSobolevSum H) (2 * d + 1) = 0 := by
  rw [hankelSobolevSum_eq_sum_of_gt_zero hd]
  exact phiOp_sum_hankelSobolevTerm_two_mul_add_one hH d

/-- If `H k = 0` for all `k > d`, then
`H d = ((-1)^d / (2d)!) • Φ(hankelSobolevSum H, 2d)`. -/
theorem hankel_eq_phiOp_hankelSobolevSum_of_gt_zero {H : ℕ → Matrix ℕ ℕ ℝ} {d : ℕ}
    (hH : ∀ k : ℕ, (IsInfHankel (H k))) (hd : ∀ k : ℕ, d < k → H k = 0) :
    H d = ((-1 : ℝ) ^ d / ((2 * d).factorial : ℝ)) • phiOp (hankelSobolevSum H) (2 * d) := by
  rw [hankelSobolevSum_eq_sum_of_gt_zero hd]
  exact hankel_eq_phiOp_sum_hankelSobolevTerm hH d

/-! ### 6. Top-Term Peeling and Intrinsic Characterization of Hankel-Sobolev Matrices -/

/-- Candidate top-order `η` Hankel-Sobolev term extracted from `A` via `Φ(A, 2η)`:
`R_η(A) = ((-1)^η / (2η)!) • U^{-η} D_η Φ(A, 2η) D_η U^η`. -/
noncomputable def hankelSobolevTopTerm (A : Matrix ℕ ℕ ℝ) (η : ℕ) : Matrix ℕ ℕ ℝ :=
  ((-1 : ℝ) ^ η / ((2 * η).factorial : ℝ)) • hankelSobolevTerm η (phiOp A (2 * η))
lemma hankelSobolevTopTerm_def (A : Matrix ℕ ℕ ℝ) (η : ℕ) :
    hankelSobolevTopTerm A η =
      ((-1 : ℝ) ^ η / ((2 * η).factorial : ℝ)) • hankelSobolevTerm η (phiOp A (2 * η)) := rfl
@[simp, grind =] theorem hankelSobolevTopTerm_zero (A : Matrix ℕ ℕ ℝ) :
    hankelSobolevTopTerm A 0 = A := by simp [hankelSobolevTopTerm_def]
theorem hankelSobolevTopTerm_eq_hankelSobolevTerm_smul (A : Matrix ℕ ℕ ℝ) (η : ℕ) :
    hankelSobolevTopTerm A η =
      hankelSobolevTerm η (((-1 : ℝ) ^ η / ((2 * η).factorial : ℝ)) • phiOp A (2 * η)) :=
  (hankelSobolevTerm_smul η _ _).symm

/-- At `η = 0`, subtracting `hankelSobolevTopTerm A 0` yields the zero matrix. -/
theorem sub_hankelSobolevTopTerm_zero (A : Matrix ℕ ℕ ℝ) :
    A - hankelSobolevTopTerm A 0 = 0 := by simp

/-- If `A` is symmetric, then `hankelSobolevTopTerm A η` is symmetric for every `η : ℕ`. -/
theorem isSymm_hankelSobolevTopTerm {A : Matrix ℕ ℕ ℝ} (hA : A.IsSymm) (η : ℕ) :
    (hankelSobolevTopTerm A η).IsSymm := by
  rw [hankelSobolevTopTerm_def]
  exact (isSymm_hankelSobolevTerm η (isSymm_phiOp_of_even hA (even_two_mul η))).smul _

/-- If `Φ(A, 2η + 1) = 0`, then `Φ(hankelSobolevTopTerm A η, 2η) = Φ(A, 2η)`. -/
theorem phiOp_hankelSobolevTopTerm_two_mul {A : Matrix ℕ ℕ ℝ} {η : ℕ}
    (hPhi : phiOp A (2 * η + 1) = 0) :
    phiOp (hankelSobolevTopTerm A η) (2 * η) = phiOp A (2 * η) := by
  rw [hankelSobolevTopTerm_def, phiOp_smul,
    phiOp_hankelSobolevTerm_two_mul (isInfHankel_phiOp_of_succ_eq_zero hPhi) η, smul_smul,
    neg_one_pow_div_factorial_mul_self η, one_smul]

/-- If `Φ(A, 2η + 1) = 0`, peeling off `hankelSobolevTopTerm A η` annihilates `Φ(·, 2η)`. -/
theorem phiOp_sub_hankelSobolevTopTerm_two_mul {A : Matrix ℕ ℕ ℝ} {η : ℕ}
    (hPhi : phiOp A (2 * η + 1) = 0) :
    phiOp (A - hankelSobolevTopTerm A η) (2 * η) = 0 := by
  rw [phiOp_sub, phiOp_hankelSobolevTopTerm_two_mul hPhi, sub_self]

/-- **Order-drop theorem for symmetric residual matrices**: if `A` is symmetric, `1 ≤ η`, and
`Φ(A, 2η + 1) = 0`, then `Φ(A - hankelSobolevTopTerm A η, 2η - 1) = 0`. -/
theorem phiOp_sub_hankelSobolevTopTerm_two_mul_sub_one {A : Matrix ℕ ℕ ℝ} (hA : A.IsSymm)
    {η : ℕ} (hη : 1 ≤ η) (hPhi : phiOp A (2 * η + 1) = 0) :
    phiOp (A - hankelSobolevTopTerm A η) (2 * η - 1) = 0 := by
  let B : Matrix ℕ ℕ ℝ := A - hankelSobolevTopTerm A η
  have hB_symm : B.IsSymm := hA.sub (isSymm_hankelSobolevTopTerm hA η)
  have hB_hankel : IsInfHankel (phiOp B (2 * η - 1)) :=
    isInfHankel_phiOp_pred (phiOp_sub_hankelSobolevTopTerm_two_mul hPhi) (by omega)
  exact eq_zero_of_eq_neg
    (hB_hankel.isSymm.symm.trans (transpose_phiOp_eq_neg_of_odd hB_symm ⟨η - 1, by omega⟩))

/-- Downward recursive residual matrices `M_{d - k}` (`k = 0, 1, ..., d`) obtained by successively
peeling top-order Hankel-Sobolev terms starting from `M_d = M`. -/
noncomputable def hankelSobolevResidual (M : Matrix ℕ ℕ ℝ) (d : ℕ) : ℕ → Matrix ℕ ℕ ℝ
  | 0 => M
  | k + 1 =>
    hankelSobolevResidual M d k -
      hankelSobolevTerm (d - k)
        (((-1 : ℝ) ^ (d - k) / ((2 * (d - k)).factorial : ℝ)) •
          phiOp (hankelSobolevResidual M d k) (2 * (d - k)))
@[simp, grind =] theorem hankelSobolevResidual_zero (M : Matrix ℕ ℕ ℝ) (d : ℕ) :
    hankelSobolevResidual M d 0 = M := rfl
@[simp, grind =] theorem hankelSobolevResidual_succ (M : Matrix ℕ ℕ ℝ) (d k : ℕ) :
    hankelSobolevResidual M d (k + 1) =
      hankelSobolevResidual M d k -
        hankelSobolevTerm (d - k)
          (((-1 : ℝ) ^ (d - k) / ((2 * (d - k)).factorial : ℝ)) •
            phiOp (hankelSobolevResidual M d k) (2 * (d - k))) := rfl
theorem hankelSobolevResidual_succ_eq_sub_topTerm (M : Matrix ℕ ℕ ℝ) (d k : ℕ) :
    hankelSobolevResidual M d (k + 1) =
      hankelSobolevResidual M d k - hankelSobolevTopTerm (hankelSobolevResidual M d k) (d - k) := by
  rw [hankelSobolevResidual_succ, hankelSobolevTopTerm_eq_hankelSobolevTerm_smul]

/-- After `d + 1` downward steps, the recursive residual `hankelSobolevResidual M d (d + 1)`
vanishes identically. -/
theorem hankelSobolevResidual_succ_self (M : Matrix ℕ ℕ ℝ) (d : ℕ) :
    hankelSobolevResidual M d (d + 1) = 0 := by
  rw [hankelSobolevResidual_succ_eq_sub_topTerm, Nat.sub_self, sub_hankelSobolevTopTerm_zero]

/-- The `(d - k)`-th recovered component matrix
`H_{d - k} = ((-1)^{d - k} / (2d - 2k)!) • Φ(M_{d - k}, 2d - 2k)`. -/
noncomputable def hankelSobolevRecovered (M : Matrix ℕ ℕ ℝ) (d k : ℕ) : Matrix ℕ ℕ ℝ :=
  ((-1 : ℝ) ^ (d - k) / ((2 * d - 2 * k).factorial : ℝ)) •
    phiOp (hankelSobolevResidual M d k) (2 * d - 2 * k)
lemma hankelSobolevRecovered_def (M : Matrix ℕ ℕ ℝ) (d k : ℕ) :
    hankelSobolevRecovered M d k =
      ((-1 : ℝ) ^ (d - k) / ((2 * d - 2 * k).factorial : ℝ)) •
        phiOp (hankelSobolevResidual M d k) (2 * d - 2 * k) := rfl
@[simp, grind =] theorem hankelSobolevRecovered_zero (M : Matrix ℕ ℕ ℝ) (d : ℕ) :
    hankelSobolevRecovered M d 0 =
      ((-1 : ℝ) ^ d / ((2 * d).factorial : ℝ)) • phiOp M (2 * d) := by
  simp [hankelSobolevRecovered_def]
theorem hankelSobolevResidual_succ_eq_sub_recovered (M : Matrix ℕ ℕ ℝ) (d k : ℕ) :
    hankelSobolevResidual M d (k + 1) =
      hankelSobolevResidual M d k -
        hankelSobolevTerm (d - k) (hankelSobolevRecovered M d k) := by
  rw [hankelSobolevResidual_succ, hankelSobolevRecovered_def, Nat.mul_sub_left_distrib]

/-- Index-aligned Hankel-Sobolev component sequence `H_j` (`0 ≤ j ≤ d`, extended by `0` for
`j > d`) recovered from `M` at index bound `d`. -/
noncomputable def hankelSobolevComponent (M : Matrix ℕ ℕ ℝ) (d j : ℕ) : Matrix ℕ ℕ ℝ :=
  if j ≤ d then hankelSobolevRecovered M d (d - j) else 0
lemma hankelSobolevComponent_def (M : Matrix ℕ ℕ ℝ) (d j : ℕ) :
    hankelSobolevComponent M d j =
      if j ≤ d then hankelSobolevRecovered M d (d - j) else 0 := rfl
theorem hankelSobolevComponent_of_le (M : Matrix ℕ ℕ ℝ) {d j : ℕ} (hj : j ≤ d) :
    hankelSobolevComponent M d j = hankelSobolevRecovered M d (d - j) := ite_eq_left hj
theorem hankelSobolevComponent_of_gt (M : Matrix ℕ ℕ ℝ) {d j : ℕ} (hj : d < j) :
    hankelSobolevComponent M d j = 0 := ite_eq_right (Nat.not_le.mpr hj)
@[simp] theorem hankelSobolevComponent_sub_of_le (M : Matrix ℕ ℕ ℝ) {d k : ℕ} (hk : k ≤ d) :
    hankelSobolevComponent M d (d - k) = hankelSobolevRecovered M d k := by
  rw [hankelSobolevComponent_of_le M (Nat.sub_le d k), Nat.sub_sub_self hk]
@[simp] theorem hankelSobolevComponent_self (M : Matrix ℕ ℕ ℝ) (d : ℕ) :
    hankelSobolevComponent M d d =
      ((-1 : ℝ) ^ d / ((2 * d).factorial : ℝ)) • phiOp M (2 * d) := by
  rw [hankelSobolevComponent_of_le M le_rfl, Nat.sub_self, hankelSobolevRecovered_zero]

/-- Telescoping reconstruction identity expressing `M` as the finite sum of the `d + 1` terms
`hankelSobolevTerm (d - k) (hankelSobolevRecovered M d k)`. -/
theorem eq_sum_hankelSobolevTerm_hankelSobolevRecovered (M : Matrix ℕ ℕ ℝ) (d : ℕ) :
    M = ∑ k ∈ Finset.range (d + 1),
      hankelSobolevTerm (d - k) (hankelSobolevRecovered M d k) := by
  have htel := Finset.sum_range_sub' (hankelSobolevResidual M d) (d + 1)
  rw [hankelSobolevResidual_zero, hankelSobolevResidual_succ_self, sub_zero] at htel
  conv_lhs => rw [← htel]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [hankelSobolevResidual_succ_eq_sub_recovered, sub_sub_cancel]

/-- Telescoping reconstruction identity `M = hankelSobolevSum (hankelSobolevComponent M d)`. -/
theorem eq_hankelSobolevSum_hankelSobolevComponent (M : Matrix ℕ ℕ ℝ) (d : ℕ) :
    M = hankelSobolevSum (hankelSobolevComponent M d) := by
  rw [hankelSobolevSum_eq_sum_of_gt_zero (d := d)
      (fun j hj ↦ hankelSobolevComponent_of_gt M hj), ← Finset.sum_range_reflect]
  conv_lhs => rw [eq_sum_hankelSobolevTerm_hankelSobolevRecovered M d]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [Nat.add_sub_cancel]
  rw [hankelSobolevComponent_sub_of_le M (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Downward propagation of symmetry and odd-order `Φ`-vanishing across `hankelSobolevResidual`. -/
theorem isSymm_and_phiOp_hankelSobolevResidual_eq_zero {M : Matrix ℕ ℕ ℝ} (hM : M.IsSymm)
    {d : ℕ} (hPhi : phiOp M (2 * d + 1) = 0) {k : ℕ} (hk : k ≤ d) :
    (hankelSobolevResidual M d k).IsSymm ∧
      phiOp (hankelSobolevResidual M d k) (2 * (d - k) + 1) = 0 := by
  induction k with
  | zero => simpa using ⟨hM, hPhi⟩
  | succ k ih =>
    obtain ⟨hsymm_k, hphi_k⟩ := ih (Nat.le_of_succ_le hk)
    rw [hankelSobolevResidual_succ_eq_sub_topTerm]
    refine ⟨hsymm_k.sub (isSymm_hankelSobolevTopTerm hsymm_k (d - k)), ?_⟩
    have hdrop := phiOp_sub_hankelSobolevTopTerm_two_mul_sub_one hsymm_k
      (show 1 ≤ d - k by omega) hphi_k
    rwa [show 2 * (d - k) - 1 = 2 * (d - (k + 1)) + 1 by omega] at hdrop

/-- When `M` is symmetric and `Φ(M, 2d + 1) = 0`, every recovered matrix
`hankelSobolevRecovered M d k` (`0 ≤ k ≤ d`) is an infinite Hankel matrix. -/
theorem isInfHankel_hankelSobolevRecovered {M : Matrix ℕ ℕ ℝ} (hM : M.IsSymm)
    {d : ℕ} (hPhi : phiOp M (2 * d + 1) = 0) {k : ℕ} (hk : k ≤ d) :
    (IsInfHankel (hankelSobolevRecovered M d k)) := by
  have h := (isSymm_and_phiOp_hankelSobolevResidual_eq_zero hM hPhi hk).2
  rw [hankelSobolevRecovered_def, ← Nat.mul_sub_left_distrib]
  exact (isInfHankel_phiOp_of_succ_eq_zero h).smul _

/-- When `M` is symmetric and `Φ(M, 2d + 1) = 0`, every index-aligned matrix
`hankelSobolevComponent M d j` (`j : ℕ`) is an infinite Hankel matrix. -/
theorem isInfHankel_hankelSobolevComponent {M : Matrix ℕ ℕ ℝ} (hM : M.IsSymm)
    {d : ℕ} (hPhi : phiOp M (2 * d + 1) = 0) (j : ℕ) :
    (IsInfHankel (hankelSobolevComponent M d j)) := by
  by_cases hj : j ≤ d
  · rw [hankelSobolevComponent_of_le M hj]
    exact isInfHankel_hankelSobolevRecovered hM hPhi (Nat.sub_le d j)
  · rw [hankelSobolevComponent_of_gt M (Nat.lt_of_not_ge hj)]; exact isInfHankel_zero

/-- Nonvanishing of the top component `hankelSobolevComponent M d d` is equivalent to
`Φ(M, 2d) ≠ 0`. -/
theorem hankelSobolevComponent_self_ne_zero_iff (M : Matrix ℕ ℕ ℝ) (d : ℕ) :
    hankelSobolevComponent M d d ≠ 0 ↔ phiOp M (2 * d) ≠ 0 := by
  rw [hankelSobolevComponent_self]
  exact smul_ne_zero_iff.trans (and_iff_right (div_ne_zero (pow_ne_zero d (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * d)))))

/-- **Intrinsic characterization of finite-index Hankel-Sobolev matrices**: an infinite real matrix
`M` is a Hankel-Sobolev matrix of finite index `d` if and only if `M` is symmetric,
`Φ(M, 2d + 1) = 0`, and `Φ(M, 2d) ≠ 0`. -/
theorem isHankelSobolevOfIndex_iff_phiOp {M : Matrix ℕ ℕ ℝ} {d : ℕ} :
    (IsHankelSobolevOfIndex M) d ↔ M.IsSymm ∧ phiOp M (2 * d + 1) = 0 ∧ phiOp M (2 * d) ≠ 0 := by
  refine ⟨fun hM ↦ ?_, fun ⟨hSymm, hPhi1, hPhi0⟩ ↦ ?_⟩
  · have hSymm : M.IsSymm := hM.isHankelSobolev.isSymm
    rcases hM with ⟨H, hH, rfl, hd_ne, hd_gt⟩
    refine ⟨hSymm, phiOp_hankelSobolevSum_two_mul_add_one_of_gt_zero hH hd_gt, fun h0 ↦ hd_ne ?_⟩
    rw [hankel_eq_phiOp_hankelSobolevSum_of_gt_zero hH hd_gt, h0, smul_zero]
  · exact ⟨hankelSobolevComponent M d, isInfHankel_hankelSobolevComponent hSymm hPhi1,
      eq_hankelSobolevSum_hankelSobolevComponent M d,
      (hankelSobolevComponent_self_ne_zero_iff M d).mpr hPhi0,
      fun j hj ↦ hankelSobolevComponent_of_gt M hj⟩

/-- **Exact recursive recovery of Hankel components and partial sums**: if `H` is a sequence of
infinite Hankel matrices with `M = hankelSobolevSum H` and `H j = 0` for all `j > d`, then
`hankelSobolevRecovered M d k = H (d - k)` for `k ≤ d`, `hankelSobolevComponent M d j = H j` for
all `j : ℕ`, and `hankelSobolevResidual M d k = ∑_{j=0}^{d - k} U^{-j} D_j H_j D_j U^j` for all
`k ≤ d`. -/
theorem hankelSobolevRecovered_eq_of_hankelSobolevSum {M : Matrix ℕ ℕ ℝ}
    {H : ℕ → Matrix ℕ ℕ ℝ} {d : ℕ} (hH : ∀ j : ℕ, (IsInfHankel (H j)))
    (hM : M = hankelSobolevSum H) (hd : ∀ j : ℕ, d < j → H j = 0) :
    (∀ k : ℕ, k ≤ d → H (d - k) = hankelSobolevRecovered M d k) ∧
      (∀ j : ℕ, H j = hankelSobolevComponent M d j) ∧
      ∀ k : ℕ, k ≤ d →
        hankelSobolevResidual M d k =
          ∑ j ∈ Finset.range (d - k + 1), hankelSobolevTerm j (H j) := by
  have hSymm : M.IsSymm := hM ▸ isSymm_hankelSobolevSum fun j ↦ (hH j).isSymm
  have hPhi1 : phiOp M (2 * d + 1) = 0 :=
    hM ▸ phiOp_hankelSobolevSum_two_mul_add_one_of_gt_zero hH hd
  have hcomp_eq : H = hankelSobolevComponent M d :=
    hankelSobolevSum_unique hH (isInfHankel_hankelSobolevComponent hSymm hPhi1)
      (hM.symm.trans (eq_hankelSobolevSum_hankelSobolevComponent M d))
  have hrec : ∀ k : ℕ, k ≤ d → H (d - k) = hankelSobolevRecovered M d k := fun k hk ↦ by
    rw [congrFun hcomp_eq (d - k), hankelSobolevComponent_sub_of_le M hk]
  refine ⟨hrec, congrFun hcomp_eq, fun k hk ↦ ?_⟩
  induction k with
  | zero =>
    rw [hankelSobolevResidual_zero, Nat.sub_zero, hM, hankelSobolevSum_eq_sum_of_gt_zero hd]
  | succ k ih =>
    rw [hankelSobolevResidual_succ_eq_sub_recovered, ih (Nat.le_of_succ_le hk),
      ← hrec k (Nat.le_of_succ_le hk),
      show d - k + 1 = (d - (k + 1) + 1) + 1 by omega, Finset.sum_range_succ,
      show d - (k + 1) + 1 = d - k by omega, add_sub_cancel_right]

/-- Direct component projection of `hankelSobolevRecovered_eq_of_hankelSobolevSum`. -/
theorem hankelSobolevComponent_eq_of_hankelSobolevSum {M : Matrix ℕ ℕ ℝ}
    {H : ℕ → Matrix ℕ ℕ ℝ} {d : ℕ} (hH : ∀ j : ℕ, (IsInfHankel (H j)))
    (hM : M = hankelSobolevSum H) (hd : ∀ j : ℕ, d < j → H j = 0) (j : ℕ) :
    hankelSobolevComponent M d j = H j :=
  ((hankelSobolevRecovered_eq_of_hankelSobolevSum hH hM hd).2.1 j).symm


/-! ### 7. Shohat–Tamarkin Hamburger Characterization and the Sobolev Moment Problem -/


/-- Bridge equivalence between `IsPosDefInfiniteOrder` on `infHankelOfSeq m` and
`MeasureTheory.IsHankelPosDefInfiniteOrder m`. -/
theorem isPosDefInfiniteOrder_infHankelOfSeq_iff {m : ℕ → ℝ} :
    (IsPosDefInfiniteOrder (infHankelOfSeq m)) ↔ IsHankelPosDefInfiniteOrder m := by simp

/-- Bridge equivalence between `IsPosDefOfOrder` on `infHankelOfSeq m` and
`MeasureTheory.IsHankelPosDefOfOrder m k`. -/
theorem isPosDefOfOrder_infHankelOfSeq_iff {m : ℕ → ℝ} {k : ℕ} :
    (IsPosDefOfOrder (infHankelOfSeq m)) k ↔ IsHankelPosDefOfOrder m k := by simp

/-- **Shohat–Tamarkin infinite-support Hamburger characterization (infinite-Hankel form)**: a
sequence `m : ℕ → ℝ` has a Hamburger representing measure with infinite support if and only if
`infHankelOfSeq m` is positive definite of infinite order. -/
theorem exists_hamburger_infinite_support_iff_isPosDefInfiniteOrder {m : ℕ → ℝ} :
    (∃ μ : Measure ℝ, RepresentsHamburgerMoment μ m ∧ (Measure.support μ).Infinite) ↔
      (IsPosDefInfiniteOrder (infHankelOfSeq m)) :=
  exists_representsHamburgerMoment_infinite_support_iff.trans
    isPosDefInfiniteOrder_infHankelOfSeq_iff.symm

/-- **Shohat–Tamarkin finite $k$-point Hamburger characterization (infinite-Hankel form)**: a
sequence `m : ℕ → ℝ` has a Hamburger representing measure with finite support of cardinality `k` if
and only if `infHankelOfSeq m` is positive definite of order `k`. -/
theorem exists_hamburger_ncard_support_eq_iff_isPosDefOfOrder {m : ℕ → ℝ} {k : ℕ} :
    (∃ μ : Measure ℝ, RepresentsHamburgerMoment μ m ∧
      (Measure.support μ).Finite ∧ (Measure.support μ).ncard = k) ↔
      (IsPosDefOfOrder (infHankelOfSeq m)) k :=
  exists_representsHamburgerMoment_ncard_support_eq_iff.trans
    isPosDefOfOrder_infHankelOfSeq_iff.symm

/-- **Shohat–Tamarkin finite-order Hamburger determinacy (infinite-Hankel form)**: if
`infHankelOfSeq m` is positive definite of finite order `k`, then the Hamburger moment
problem for `m` has a unique solution. -/
theorem existsUnique_hamburger_of_isPosDefOfOrder {m : ℕ → ℝ} {k : ℕ}
    (h : (IsPosDefOfOrder (infHankelOfSeq m)) k) :
    ∃! μ : Measure ℝ, RepresentsHamburgerMoment μ m :=
  existsUnique_representsHamburgerMoment_of_isHankelPosDefOfOrder
    (isPosDefOfOrder_infHankelOfSeq_iff.mp h)

/-- A Borel measure `μ` on `ℝ` solves the classical moment problem `(H; Δ)` if `μ` has finite
polynomial moments, `supp(μ) ⊆ Δ`, and `H` is the infinite Hankel moment matrix of `μ`. -/
def IsClassicalMomentSolution (H : Matrix ℕ ℕ ℝ) (Δ : Set ℝ) (μ : Measure ℝ) : Prop :=
  HasFiniteMoments μ ∧ Measure.support μ ⊆ Δ ∧
    H = infHankelOfSeq fun n ↦ ∫ x : ℝ, x ^ n ∂μ
lemma isClassicalMomentSolution_def (H : Matrix ℕ ℕ ℝ) (Δ : Set ℝ) (μ : Measure ℝ) :
    IsClassicalMomentSolution H Δ μ =
      (HasFiniteMoments μ ∧ Measure.support μ ⊆ Δ ∧
        H = infHankelOfSeq fun n ↦ ∫ x : ℝ, x ^ n ∂μ) := rfl
@[simp, grind =] theorem isClassicalMomentSolution_iff {H : Matrix ℕ ℕ ℝ} {Δ : Set ℝ}
    {μ : Measure ℝ} :
    IsClassicalMomentSolution H Δ μ ↔
      HasFiniteMoments μ ∧ Measure.support μ ⊆ Δ ∧
        H = infHankelOfSeq fun n ↦ ∫ x : ℝ, x ^ n ∂μ := Iff.rfl

/-- The classical moment problem `(H; Δ)` is *definite* if it admits at least one solution `μ`. -/
def IsClassicalMomentDefinite (H : Matrix ℕ ℕ ℝ) (Δ : Set ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsClassicalMomentSolution H Δ μ
lemma isClassicalMomentDefinite_def (H : Matrix ℕ ℕ ℝ) (Δ : Set ℝ) :
    IsClassicalMomentDefinite H Δ = ∃ μ : Measure ℝ, IsClassicalMomentSolution H Δ μ := rfl
@[simp, grind =] theorem isClassicalMomentDefinite_iff {H : Matrix ℕ ℕ ℝ} {Δ : Set ℝ} :
    IsClassicalMomentDefinite H Δ ↔ ∃ μ : Measure ℝ, IsClassicalMomentSolution H Δ μ := Iff.rfl

/-- The classical moment problem `(H; Δ)` is *determinate* if it admits a unique solution `μ`. -/
def IsClassicalMomentDeterminate (H : Matrix ℕ ℕ ℝ) (Δ : Set ℝ) : Prop :=
  ∃! μ : Measure ℝ, IsClassicalMomentSolution H Δ μ
lemma isClassicalMomentDeterminate_def (H : Matrix ℕ ℕ ℝ) (Δ : Set ℝ) :
    IsClassicalMomentDeterminate H Δ = ∃! μ : Measure ℝ, IsClassicalMomentSolution H Δ μ := rfl
@[simp, grind =] theorem isClassicalMomentDeterminate_iff {H : Matrix ℕ ℕ ℝ} {Δ : Set ℝ} :
    IsClassicalMomentDeterminate H Δ ↔ ∃! μ : Measure ℝ, IsClassicalMomentSolution H Δ μ :=
  Iff.rfl

/-- On `Δ = ℝ` (`Set.univ`), `IsClassicalMomentSolution (infHankelOfSeq m) Set.univ μ` coincides
with `RepresentsHamburgerMoment μ m`. -/
theorem isClassicalMomentSolution_univ_iff_representsHamburgerMoment {m : ℕ → ℝ}
    {μ : Measure ℝ} :
    IsClassicalMomentSolution (infHankelOfSeq m) Set.univ μ ↔
      RepresentsHamburgerMoment μ m := by
  rw [isClassicalMomentSolution_iff, representsHamburgerMoment_iff, hasFiniteMoments_iff]
  refine ⟨fun ⟨hint, _, hH⟩ ↦ ⟨isFiniteMeasure_of_hasFiniteMoments (hasFiniteMoments_iff.mpr hint),
    fun n ↦ ⟨hint n, by simpa using (congrFun (congrFun hH 0) n).symm⟩⟩,
    fun ⟨_, hrep⟩ ↦ ⟨fun n ↦ (hrep n).1, Set.subset_univ _, ?_⟩⟩
  ext i j; simp [(hrep (i + j)).2]

/-- For a measure `μ` with finite polynomial moments, its infinite Hankel moment matrix vanishes if
and only if `μ = 0`. -/
theorem infHankelOfSeq_moment_eq_zero_iff {μ : Measure ℝ} (hμ : HasFiniteMoments μ) :
    (infHankelOfSeq fun n ↦ ∫ x : ℝ, x ^ n ∂μ) = 0 ↔ μ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by subst h0; ext i j; simp⟩
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_of_hasFiniteMoments hμ
  have h00 := congrFun (congrFun h0 0) 0
  simp only [infHankelOfSeq_apply, Nat.add_zero, pow_zero, integral_const, smul_eq_mul,
    mul_one, Matrix.zero_apply] at h00
  exact Measure.measure_univ_eq_zero.mp
    ((ENNReal.toReal_eq_zero_iff (μ Set.univ)).mp h00 |>.resolve_right (measure_ne_top μ Set.univ))

/-- A measure tuple `μ : Fin (d + 1) → Measure ℝ` solves the Sobolev moment problem `(M; d; Δ)` if
every `μ k` has finite moments with `supp(μ k) ⊆ Δ k`, `μ_d ≠ 0`, and `M = sobolevMomentMatrix d μ`.
-/
def IsSobolevMomentSolution (M : Matrix ℕ ℕ ℝ) (d : ℕ)
    (Δ : Fin (d + 1) → Set ℝ) (μ : Fin (d + 1) → Measure ℝ) : Prop :=
  (∀ k : Fin (d + 1), HasFiniteMoments (μ k) ∧ Measure.support (μ k) ⊆ Δ k) ∧
    μ (Fin.last d) ≠ 0 ∧ M = sobolevMomentMatrix d μ
lemma isSobolevMomentSolution_def (M : Matrix ℕ ℕ ℝ) (d : ℕ)
    (Δ : Fin (d + 1) → Set ℝ) (μ : Fin (d + 1) → Measure ℝ) :
    IsSobolevMomentSolution M d Δ μ =
      ((∀ k : Fin (d + 1), HasFiniteMoments (μ k) ∧ Measure.support (μ k) ⊆ Δ k) ∧
        μ (Fin.last d) ≠ 0 ∧ M = sobolevMomentMatrix d μ) := rfl
@[simp, grind =] theorem isSobolevMomentSolution_iff {M : Matrix ℕ ℕ ℝ} {d : ℕ}
    {Δ : Fin (d + 1) → Set ℝ} {μ : Fin (d + 1) → Measure ℝ} :
    IsSobolevMomentSolution M d Δ μ ↔
      (∀ k : Fin (d + 1), HasFiniteMoments (μ k) ∧ Measure.support (μ k) ⊆ Δ k) ∧
        μ (Fin.last d) ≠ 0 ∧ M = sobolevMomentMatrix d μ := Iff.rfl

/-- The Sobolev moment problem `(M; d; Δ)` is *definite* if it admits at least one solution tuple
`μ`. -/
def IsSobolevMomentDefinite (M : Matrix ℕ ℕ ℝ) (d : ℕ) (Δ : Fin (d + 1) → Set ℝ) : Prop :=
  ∃ μ : Fin (d + 1) → Measure ℝ, IsSobolevMomentSolution M d Δ μ
lemma isSobolevMomentDefinite_def (M : Matrix ℕ ℕ ℝ) (d : ℕ) (Δ : Fin (d + 1) → Set ℝ) :
    IsSobolevMomentDefinite M d Δ =
      ∃ μ : Fin (d + 1) → Measure ℝ, IsSobolevMomentSolution M d Δ μ := rfl
@[simp, grind =] theorem isSobolevMomentDefinite_iff_exists {M : Matrix ℕ ℕ ℝ} {d : ℕ}
    {Δ : Fin (d + 1) → Set ℝ} :
    IsSobolevMomentDefinite M d Δ ↔
      ∃ μ : Fin (d + 1) → Measure ℝ, IsSobolevMomentSolution M d Δ μ := Iff.rfl

/-- The Sobolev moment problem `(M; d; Δ)` is *determinate* if it admits a unique solution tuple
`μ`. -/
def IsSobolevMomentDeterminate (M : Matrix ℕ ℕ ℝ) (d : ℕ) (Δ : Fin (d + 1) → Set ℝ) : Prop :=
  ∃! μ : Fin (d + 1) → Measure ℝ, IsSobolevMomentSolution M d Δ μ
lemma isSobolevMomentDeterminate_def (M : Matrix ℕ ℕ ℝ) (d : ℕ) (Δ : Fin (d + 1) → Set ℝ) :
    IsSobolevMomentDeterminate M d Δ =
      ∃! μ : Fin (d + 1) → Measure ℝ, IsSobolevMomentSolution M d Δ μ := rfl
@[simp, grind =] theorem isSobolevMomentDeterminate_iff_existsUnique {M : Matrix ℕ ℕ ℝ} {d : ℕ}
    {Δ : Fin (d + 1) → Set ℝ} :
    IsSobolevMomentDeterminate M d Δ ↔
      ∃! μ : Fin (d + 1) → Measure ℝ, IsSobolevMomentSolution M d Δ μ := Iff.rfl

/-- Componentwise equivalence between a Sobolev moment solution `μ` for a symmetric matrix `M` and
classical moment solutions for each recovered Hankel component `hankelSobolevComponent M d k`
under `Φ(M, 2d + 1) = 0` and `Φ(M, 2d) ≠ 0`. -/
theorem isSobolevMomentSolution_iff_phiOp_and_classical {M : Matrix ℕ ℕ ℝ} (hM : M.IsSymm)
    {d : ℕ} {Δ : Fin (d + 1) → Set ℝ} {μ : Fin (d + 1) → Measure ℝ} :
    IsSobolevMomentSolution M d Δ μ ↔
      phiOp M (2 * d + 1) = 0 ∧ phiOp M (2 * d) ≠ 0 ∧
        ∀ k : Fin (d + 1),
          IsClassicalMomentSolution (hankelSobolevComponent M d k) (Δ k) (μ k) := by
  refine ⟨fun ⟨hμ, hlast, hMeq⟩ ↦ ?_, fun ⟨hPhi1, hPhi0, hclass⟩ ↦ ?_⟩
  · let H : ℕ → Matrix ℕ ℕ ℝ := fun j ↦
      if hj : j < d + 1 then
        infHankelOfSeq (fun n ↦ ∫ x : ℝ, x ^ n ∂(μ ⟨j, hj⟩))
      else 0
    have hH_hankel : ∀ j : ℕ, (IsInfHankel (H j)) := fun j ↦ by
      dsimp only [H]; split_ifs
      · exact isInfHankel_infHankelOfSeq _
      · exact isInfHankel_zero
    have hH_gt : ∀ j : ℕ, d < j → H j = 0 := fun j hj ↦ dite_eq_right (by omega)
    have hM_sum : M = hankelSobolevSum H := by
      rw [hMeq, sobolevMomentMatrix_eq_sum_hankelSobolevTerm (fun k ↦ (hμ k).1),
        hankelSobolevSum_eq_sum_of_gt_zero hH_gt, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [H]; rw [dite_eq_left k.isLt]
    have hHd_ne : H d ≠ 0 := by
      have hHd : H d = infHankelOfSeq (fun n ↦ ∫ x : ℝ, x ^ n ∂(μ (Fin.last d))) :=
        dite_eq_left (Nat.lt_succ_self d)
      rw [hHd]; exact mt (infHankelOfSeq_moment_eq_zero_iff (hμ (Fin.last d)).1).mp hlast
    obtain ⟨_, hPhi1, hPhi0⟩ :=
      isHankelSobolevOfIndex_iff_phiOp.mp ⟨H, hH_hankel, hM_sum, hHd_ne, hH_gt⟩
    refine ⟨hPhi1, hPhi0, fun k ↦ ⟨(hμ k).1, (hμ k).2, ?_⟩⟩
    rw [hankelSobolevComponent_eq_of_hankelSobolevSum hH_hankel hM_sum hH_gt k]
    dsimp only [H]; rw [dite_eq_left k.isLt]
  · obtain ⟨H, hH_hankel, hM_sum, hHd_ne, hH_gt⟩ :=
      isHankelSobolevOfIndex_iff_phiOp.mpr ⟨hM, hPhi1, hPhi0⟩
    have hH_eq : ∀ k : Fin (d + 1),
        H k = infHankelOfSeq (fun n ↦ ∫ x : ℝ, x ^ n ∂(μ k)) := fun k ↦
      (hankelSobolevComponent_eq_of_hankelSobolevSum hH_hankel hM_sum hH_gt k).symm.trans
        (hclass k).2.2
    refine ⟨fun k ↦ ⟨(hclass k).1, (hclass k).2.1⟩, ?_, ?_⟩
    · have hd_eq : H d = infHankelOfSeq (fun n ↦ ∫ x : ℝ, x ^ n ∂(μ (Fin.last d))) :=
        hH_eq (Fin.last d)
      rw [hd_eq] at hHd_ne
      exact mt (infHankelOfSeq_moment_eq_zero_iff (hclass (Fin.last d)).1).mpr hHd_ne
    · rw [hM_sum, hankelSobolevSum_eq_sum_of_gt_zero hH_gt,
        sobolevMomentMatrix_eq_sum_hankelSobolevTerm (fun k ↦ (hclass k).1),
        ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hH_eq k]

/-- **Characterization of definiteness of the Sobolev moment problem**: for a symmetric infinite
matrix `M`, the Sobolev moment problem `(M; d; Δ)` is definite if and only if
`Φ(M, 2d + 1) = 0`, `Φ(M, 2d) ≠ 0`, and for each `k ∈ {0, ..., d}` the classical moment problem
`(H_k; Δ_k)` is definite. -/
theorem isSobolevMomentDefinite_iff {M : Matrix ℕ ℕ ℝ} (hM : M.IsSymm) {d : ℕ}
    {Δ : Fin (d + 1) → Set ℝ} :
    IsSobolevMomentDefinite M d Δ ↔
      phiOp M (2 * d + 1) = 0 ∧ phiOp M (2 * d) ≠ 0 ∧
        ∀ k : Fin (d + 1),
          IsClassicalMomentDefinite (hankelSobolevComponent M d k) (Δ k) := by
  simp_rw [isSobolevMomentDefinite_iff_exists,
    isSobolevMomentSolution_iff_phiOp_and_classical hM, isClassicalMomentDefinite_iff]
  exact ⟨fun ⟨μ, h1, h2, h3⟩ ↦ ⟨h1, h2, fun k ↦ ⟨μ k, h3 k⟩⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun k ↦ (h3 k).choose, h1, h2, fun k ↦ (h3 k).choose_spec⟩⟩

/-- **Characterization of determinacy of the Sobolev moment problem**: for a symmetric infinite
matrix `M`, the Sobolev moment problem `(M; d; Δ)` is determinate if and only if
`Φ(M, 2d + 1) = 0`, `Φ(M, 2d) ≠ 0`, and for each `k ∈ {0, ..., d}` the classical moment problem
`(H_k; Δ_k)` is determinate. -/
theorem isSobolevMomentDeterminate_iff {M : Matrix ℕ ℕ ℝ} (hM : M.IsSymm) {d : ℕ}
    {Δ : Fin (d + 1) → Set ℝ} :
    IsSobolevMomentDeterminate M d Δ ↔
      phiOp M (2 * d + 1) = 0 ∧ phiOp M (2 * d) ≠ 0 ∧
        ∀ k : Fin (d + 1),
          IsClassicalMomentDeterminate (hankelSobolevComponent M d k) (Δ k) := by
  classical
  simp_rw [isSobolevMomentDeterminate_iff_existsUnique,
    isSobolevMomentSolution_iff_phiOp_and_classical hM, isClassicalMomentDeterminate_iff]
  refine ⟨fun ⟨μ₀, ⟨h1, h2, h3⟩, huniq⟩ ↦ ⟨h1, h2, fun k₀ ↦ ⟨μ₀ k₀, h3 k₀, fun ν hν ↦ ?_⟩⟩,
    fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  · have hupd : Function.update μ₀ k₀ ν = μ₀ := huniq (Function.update μ₀ k₀ ν) ⟨h1, h2, fun k ↦ by
      rcases eq_or_ne k k₀ with rfl | hne
      · simpa using hν
      · simpa [hne] using h3 k⟩
    simpa using congrFun hupd k₀
  · refine ⟨fun k ↦ (h3 k).exists.choose, ⟨h1, h2, fun k ↦ (h3 k).exists.choose_spec⟩,
      fun μ' ⟨_, _, hμ'⟩ ↦ funext fun k ↦ (h3 k).unique (hμ' k) (h3 k).exists.choose_spec⟩

/-- Intended-domain non-vacuity check: for every `d : ℕ`, the Hamburger Sobolev moment problem
associated with `fun _ ↦ Measure.dirac 0` is determinate on `Δ_k = ℝ`. -/
theorem isSobolevMomentDeterminate_sobolevMomentMatrix_dirac (d : ℕ) :
    IsSobolevMomentDeterminate (sobolevMomentMatrix d (fun _ ↦ Measure.dirac 0)) d
      (fun _ ↦ Set.univ) := by
  let μ : Fin (d + 1) → Measure ℝ := fun _ ↦ Measure.dirac 0
  have hsol : IsSobolevMomentSolution (sobolevMomentMatrix d μ) d (fun _ ↦ Set.univ) μ :=
    ⟨fun _ ↦ ⟨hasFiniteMoments_dirac 0, Set.subset_univ _⟩, Measure.dirac_ne_zero, rfl⟩
  obtain ⟨hPhi1, hPhi0, hclass⟩ :=
    (isSobolevMomentSolution_iff_phiOp_and_classical (isSymm_sobolevMomentMatrix d μ)).mp hsol
  rw [isSobolevMomentDeterminate_iff (isSymm_sobolevMomentMatrix d μ)]
  refine ⟨hPhi1, hPhi0, fun k ↦ ?_⟩
  rw [isClassicalMomentDeterminate_iff]
  have hHk : hankelSobolevComponent (sobolevMomentMatrix d μ) d k =
      infHankelOfSeq (fun n : ℕ ↦ ∑ j ∈ Finset.range 1, (j : ℝ) ^ n) := by
    rw [(hclass k).2.2]; ext i j; dsimp only [μ]; simp
  rw [hHk]
  simp_rw [isClassicalMomentSolution_univ_iff_representsHamburgerMoment]
  exact existsUnique_hamburger_of_isPosDefOfOrder
    (isPosDefOfOrder_infHankelOfSeq_iff.mpr (isHankelPosDefOfOrder_sum_range_pow 1))


end Papers.arxiv_2206_05612
