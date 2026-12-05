module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph E. Avron, Ari M. Turner, "Homotopy
   of periodic two by two matrices", arXiv:2212.07529 (v1), https://arxiv.org/abs/2212.07529.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07529.SymmetryReduction
public import Papers.arxiv_2212_07529.HomotopyReduction
public import PaperLib.LinearAlgebra.Matrix.HermitianPerturbation.Weyl

import Mathlib.Tactic.LinearCombination

/-!
# Multiband Reflection-Symmetric Phases and Parity Index

This module formalizes Section 6.2 (`\label{sec:new}` — New phases) of Avron and Turner's
*Homotopy of periodic two by two matrices* (`arXiv:2212.07529v1`):

- **`n`-band gapped `m`-occupied Hermitian matrices**: `IsGappedNBandHermitian n m A`, unitary
  conjugation invariance, and the `n = 2, m = 1` traceless specialization (`unitBlochLoop` and
  `tracelessLoop`).
- **Negative-parity projection and parity count `N_-(R, A)` (`\ref{e:Nminus}`)**:
  `negParityProj R`, `parityRestrictedHam R A`, invertibility under `Commute R A`, the counting
  invariant `negParityCount R A`, its exact agreement `negParityCount_eq_sum_eigenbasis` with the
  eigenstate sum `∑_{ε_n < 0} (1 - ⟨ψ_n | R | ψ_n⟩) / 2`, and the bound `negParityCount R A ≤ m`.
- **Homotopy invariance (`main.tex:945`)**: `negParityCount_homotopy_invariant` via Weyl's
  ordered-eigenvalue continuity (`Matrix.IsHermitian.continuous_eigenvalues₀`).
- **Realizability of `(m + 1)^2` phases (`main.tex:949`)**: explicit `2m`-band reflection-symmetric
  loops `realizeParityPairLoop a b` realizing every pair `(a, b) : Fin (m + 1) × Fin (m + 1)` as
  `(N_-(0), N_-(π))`, with homotopy non-equivalence `realizeParityPair_not_homotopic`.
- **Specialization to `n = 2, m = 1` for `B` and `S` (`main.tex:953–955`)**:
  realization of all four parity pairs `{(0, 0), (0, 1), (1, 0), (1, 1)}` across `{±σ_x, ±R_1}`
  for bond reflection `B`, and `N_-(0) = 0` with `N_-(π) ∈ {0, 1}` across `{±σ_z}` for site
  reflection `S`.

## Main declarations

- `IsGappedNBandHermitian`, `isGappedNBandHermitian_unitary_conj_iff`,
  `isGappedNBandHermitian_of_isGappedHermitian_traceHalf_zero`.
- `negParityProj`, `parityRestrictedHam`, `negParityCount`, `negParityCount_eq_sum_eigenbasis`,
  `negParityCount_le_card_neg`, `negParityCount_homotopy_invariant`.
- `blockReflInvolution`, `realizeParityPairLoop`, `realizeParityPair_not_homotopic`.
- `bondReflParityInvariant`, `bondReflParityInvariant_realizes_four_pairs`,
  `siteRefl_negParityCount_at_one`, `siteRefl_negParityCount_realizes_two_values`.

## Source correspondence

- `main.tex`:
  - Section 6.2 (`main.tex:932–957`, `\ref{e:Nminus}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_07529

open Matrix Complex
open scoped ComplexConjugate InnerProductSpace

/-! ### `n`-band gapped `m`-occupied Hermitian matrices -/

/-- An `n × n` complex matrix is an `n`-band gapped `m`-occupied Hermitian Hamiltonian if it is
Hermitian, invertible (no zero eigenvalues), and has exactly `m` negative eigenvalues
(`main.tex:844–845, 941`). -/
def IsGappedNBandHermitian (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ hA : A.IsHermitian,
    (∀ i, hA.eigenvalues i ≠ 0) ∧ (Finset.univ.filter fun i ↦ hA.eigenvalues i < 0).card = m

theorem isGappedNBandHermitian_def (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    IsGappedNBandHermitian n m A ↔
      ∃ hA : A.IsHermitian,
        (∀ i, hA.eigenvalues i ≠ 0) ∧ (Finset.univ.filter fun i ↦ hA.eigenvalues i < 0).card = m :=
  Iff.rfl

theorem IsGappedNBandHermitian.isHermitian {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : IsGappedNBandHermitian n m A) : A.IsHermitian :=
  h.1

theorem IsGappedNBandHermitian.eigenvalues_ne_zero {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : IsGappedNBandHermitian n m A) (i : Fin n) : h.isHermitian.eigenvalues i ≠ 0 :=
  h.2.1 i

theorem IsGappedNBandHermitian.card_neg_eigenvalues {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : IsGappedNBandHermitian n m A) :
    (Finset.univ.filter fun i ↦ h.isHermitian.eigenvalues i < 0).card = m :=
  h.2.2

private lemma card_filter_eigenvalues_eq_eigenvalues₀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    (Finset.univ.filter fun i ↦ hA.eigenvalues i < 0).card =
      (Finset.univ.filter fun j ↦ hA.eigenvalues₀ j < 0).card := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (by simp)
  refine Finset.card_bij (fun i _ ↦ e.symm i) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ e.symm.injective h) (fun j hj ↦ ⟨e j, ?_, e.symm_apply_apply j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    simpa [Matrix.IsHermitian.eigenvalues, e] using hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa [Matrix.IsHermitian.eigenvalues, e] using hj

private lemma isHermitian_conj_unitary_general {n : ℕ} {U A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : (U * A * star U).IsHermitian := by
  change (U * A * star U)ᴴ = U * A * star U
  calc
    (U * A * star U)ᴴ = (star U)ᴴ * Aᴴ * Uᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = U * A * star U := by
      rw [show (star U)ᴴ = U from conjTranspose_conjTranspose U, hA.eq]; rfl

private lemma charpoly_conj_unitary {n : ℕ} {U A : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (U * A * star U).charpoly = A.charpoly := by
  have hinv : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hinv, one_mul]

/-- `IsGappedNBandHermitian` is invariant under unitary conjugation `A ↦ U A U†`. -/
theorem isGappedNBandHermitian_unitary_conj_iff {n m : ℕ} {U A : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    IsGappedNBandHermitian n m (U * A * star U) ↔ IsGappedNBandHermitian n m A := by
  have heqv (hA : A.IsHermitian) :
      (isHermitian_conj_unitary_general (U := U) hA).eigenvalues = hA.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff
      (isHermitian_conj_unitary_general (U := U) hA) hA).mpr (charpoly_conj_unitary hU)
  constructor
  · rintro ⟨hUA, hne, hcard⟩
    have hL : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hA : A.IsHermitian := by
      have hconj := isHermitian_conj_unitary_general (U := star U) hUA
      rwa [star_star, Matrix.mul_assoc, Matrix.mul_assoc, hL, mul_one, ← Matrix.mul_assoc, hL,
        one_mul] at hconj
    exact ⟨hA, by simpa [heqv hA] using hne, by simpa [heqv hA] using hcard⟩
  · rintro ⟨hA, hne, hcard⟩
    exact ⟨isHermitian_conj_unitary_general hA, by simpa [heqv hA] using hne,
      by simpa [heqv hA] using hcard⟩

/-- Any `2 × 2` traceless gapped Hermitian matrix has one negative and one positive eigenvalue,
hence belongs to `IsGappedNBandHermitian 2 1`. -/
theorem isGappedNBandHermitian_of_isGappedHermitian_traceHalf_zero
    {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsGappedHermitian A) (htr : traceHalf A = 0) :
    IsGappedNBandHermitian 2 1 A := by
  have hH := hA.isHermitian
  have htr0 : A.trace = 0 := by
    have htc := traceHalf_cast_of_isHermitian hH
    rw [htr, Complex.ofReal_zero] at htc
    simpa using congrArg (· * (2 : ℂ)) htc.symm
  have hsum : hH.eigenvalues 0 + hH.eigenvalues 1 = 0 := by
    have ht := hH.trace_eq_sum_eigenvalues
    rw [htr0, Fin.sum_univ_two] at ht
    exact Complex.ofReal_injective (by simpa using ht.symm)
  have hdet : (tracelessPart A).det = A.det := by
    rw [tracelessPart_def, htr, Complex.ofReal_zero, zero_smul, sub_zero]
  have hprod : hH.eigenvalues 0 * hH.eigenvalues 1 = -(blochVec A ⬝ᵥ blochVec A) := by
    have hp := hH.det_eq_prod_eigenvalues
    rw [← hdet, det_tracelessPart hH, Fin.prod_univ_two] at hp
    exact Complex.ofReal_injective (by simpa using hp.symm)
  have hpos : 0 < blochVec A ⬝ᵥ blochVec A := by
    have hn := sq_pos_of_pos hA.norm_blochVecL2_pos
    rw [EuclideanSpace.norm_sq_eq] at hn
    simp only [dotProduct, Fin.sum_univ_three, blochVecL2_apply, Real.norm_eq_abs,
      sq_abs] at hn ⊢
    linarith
  have hprod_neg : hH.eigenvalues 0 * hH.eigenvalues 1 < 0 := by linarith
  have hne : ∀ i : Fin 2, hH.eigenvalues i ≠ 0 := fun i hi ↦ by
    fin_cases i
    · change hH.eigenvalues 0 = 0 at hi; rw [hi, zero_mul] at hprod_neg; exact lt_irrefl 0 hprod_neg
    · change hH.eigenvalues 1 = 0 at hi; rw [hi, mul_zero] at hprod_neg; exact lt_irrefl 0 hprod_neg
  refine ⟨hH, hne, ?_⟩
  rcases lt_or_gt_of_ne (hne 0) with h0 | h0
  · have h1 : 0 < hH.eigenvalues 1 := by linarith
    rw [show (Finset.univ.filter fun i : Fin 2 ↦ hH.eigenvalues i < 0) = {0} by
      ext i; fin_cases i <;> simp [h0, h1.not_gt], Finset.card_singleton]
  · have h1 : hH.eigenvalues 1 < 0 := by linarith
    rw [show (Finset.univ.filter fun i : Fin 2 ↦ hH.eigenvalues i < 0) = {1} by
      ext i; fin_cases i <;> simp [h0.not_gt, h1], Finset.card_singleton]

theorem isGappedNBandHermitian_tracelessLoop {S : SymmetryClass} (H : GappedSymmLoop S)
    (z : Circle) : IsGappedNBandHermitian 2 1 ((tracelessLoop H).toContinuousMap z) :=
  isGappedNBandHermitian_of_isGappedHermitian_traceHalf_zero ((tracelessLoop H).gapped z)
    (traceHalf_tracelessLoop H z)

theorem isGappedNBandHermitian_unitBlochLoop {S : SymmetryClass} (H : GappedSymmLoop S)
    (z : Circle) : IsGappedNBandHermitian 2 1 ((unitBlochLoop H).toContinuousMap z) :=
  isGappedNBandHermitian_of_isGappedHermitian_traceHalf_zero ((unitBlochLoop H).gapped z)
    (traceHalf_unitBlochLoop H z)

/-! ### Negative-parity projection and parity count `N_-(R, A)` (`\ref{e:Nminus}`) -/

/-- The projection `P_- = (1 - R) / 2` onto the negative-parity (`-1`) eigenspace of a reflection
involution `R`. -/
noncomputable def negParityProj {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (1 - R)

theorem negParityProj_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) :
    negParityProj R = (1 / 2 : ℂ) • (1 - R) := by
  unfold negParityProj; rfl

/-- The parity-restricted Hamiltonian `P_- A P_- + (1 - P_-)` whose negative eigenvalues count the
occupied states of `A` in the `-1` eigenspace of `R`. -/
noncomputable def parityRestrictedHam {n : ℕ} (R A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  negParityProj R * A * negParityProj R + (1 - negParityProj R)

theorem parityRestrictedHam_def {n : ℕ} (R A : Matrix (Fin n) (Fin n) ℂ) :
    parityRestrictedHam R A =
      negParityProj R * A * negParityProj R + (1 - negParityProj R) := by
  unfold parityRestrictedHam; rfl

theorem isHermitian_of_mem_unitaryGroup_sq_one {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hU : R ∈ Matrix.unitaryGroup (Fin n) ℂ) (hsq : R * R = 1) : R.IsHermitian := by
  change star R = R
  have hL : star R * R = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  calc
    star R = (star R * R) * R := by rw [Matrix.mul_assoc, hsq, mul_one]
    _ = R := by rw [hL, one_mul]

@[simp]
theorem isHermitian_negParityProj {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hU : R ∈ Matrix.unitaryGroup (Fin n) ℂ) (hsq : R * R = 1) :
    (negParityProj R).IsHermitian := by
  have hR : star R = R := (isHermitian_of_mem_unitaryGroup_sq_one hU hsq).eq
  rw [negParityProj_def]
  change star ((1 / 2 : ℂ) • (1 - R)) = (1 / 2 : ℂ) • (1 - R)
  rw [star_smul, star_sub, star_one, hR]
  congr 1; norm_num

@[simp]
theorem negParityProj_mul_self {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ} (hsq : R * R = 1) :
    negParityProj R * negParityProj R = negParityProj R := by
  rw [negParityProj_def, smul_mul_smul_comm, mul_sub, sub_mul, sub_mul, hsq]
  ext i j; simp; ring

theorem isHermitian_parityRestrictedHam {n : ℕ} {R A : Matrix (Fin n) (Fin n) ℂ}
    (hU : R ∈ Matrix.unitaryGroup (Fin n) ℂ) (hsq : R * R = 1) (hA : A.IsHermitian) :
    (parityRestrictedHam R A).IsHermitian := by
  have hP := isHermitian_negParityProj hU hsq
  have h1P : (1 - negParityProj R).IsHermitian := isHermitian_one.sub hP
  rw [parityRestrictedHam_def]
  change (negParityProj R * A * negParityProj R + (1 - negParityProj R))ᴴ =
    negParityProj R * A * negParityProj R + (1 - negParityProj R)
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hP.eq, hA.eq, h1P.eq,
    Matrix.mul_assoc]

private lemma commute_negParityProj {n : ℕ} {R A : Matrix (Fin n) (Fin n) ℂ}
    (hcomm : Commute R A) : Commute (negParityProj R) A := by
  rw [negParityProj_def]
  exact ((Commute.one_left A).sub_left hcomm).smul_left (1 / 2 : ℂ)

private lemma mul_negParityProj_one_sub {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ} (hsq : R * R = 1) :
    (1 - negParityProj R) * negParityProj R = 0 := by
  rw [sub_mul, one_mul, negParityProj_mul_self hsq, sub_self]

private lemma one_sub_negParityProj_mul_self {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hsq : R * R = 1) :
    (1 - negParityProj R) * (1 - negParityProj R) = 1 - negParityProj R := by
  rw [mul_sub, sub_mul, sub_mul, negParityProj_mul_self hsq]
  ext i j; simp

private lemma inner_eigenvector_eq_zero_of_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {w : EuclideanSpace ℂ (Fin n)} {μ : ℝ}
    (hw : A *ᵥ WithLp.ofLp w = (μ : ℂ) • WithLp.ofLp w)
    {k : Fin n} (hk : hA.eigenvalues k ≠ μ) :
    ⟪(hA.eigenvectorBasis k : EuclideanSpace ℂ (Fin n)), w⟫_ℂ = 0 := by
  have hsymm : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hk_eig : A.toEuclideanLin (hA.eigenvectorBasis k) =
      (hA.eigenvalues k : ℂ) • (hA.eigenvectorBasis k : EuclideanSpace ℂ (Fin n)) := by
    apply WithLp.ofLp_injective 2
    simpa [Matrix.toLpLin_apply] using hA.mulVec_eigenvectorBasis k
  have hw_eig : A.toEuclideanLin w = (μ : ℂ) • w := by
    apply WithLp.ofLp_injective 2
    simpa [Matrix.toLpLin_apply] using hw
  have hpair : (hA.eigenvalues k : ℂ) *
      ⟪(hA.eigenvectorBasis k : EuclideanSpace ℂ (Fin n)), w⟫_ℂ =
      (μ : ℂ) * ⟪(hA.eigenvectorBasis k : EuclideanSpace ℂ (Fin n)), w⟫_ℂ := by
    calc
      (hA.eigenvalues k : ℂ) * ⟪(hA.eigenvectorBasis k : EuclideanSpace ℂ (Fin n)), w⟫_ℂ
          = ⟪A.toEuclideanLin (hA.eigenvectorBasis k), w⟫_ℂ := by
            rw [hk_eig, inner_smul_left, Complex.conj_ofReal]
      _ = ⟪hA.eigenvectorBasis k, A.toEuclideanLin w⟫_ℂ := hsymm _ _
      _ = (μ : ℂ) * ⟪(hA.eigenvectorBasis k : EuclideanSpace ℂ (Fin n)), w⟫_ℂ := by
            rw [hw_eig, inner_smul_right]
  have hdiff : ((hA.eigenvalues k - μ : ℝ) : ℂ) *
      ⟪(hA.eigenvectorBasis k : EuclideanSpace ℂ (Fin n)), w⟫_ℂ = 0 := by
    push_cast; linear_combination hpair
  exact (mul_eq_zero.mp hdiff).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hk))

private lemma one_sub_negParityProj_mul_ham {n : ℕ} {R A : Matrix (Fin n) (Fin n) ℂ}
    (hsq : R * R = 1) :
    (1 - negParityProj R) * parityRestrictedHam R A = 1 - negParityProj R := by
  rw [parityRestrictedHam_def, mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_negParityProj_one_sub hsq, zero_mul, zero_mul, zero_add,
    one_sub_negParityProj_mul_self hsq]

private lemma parityRestrictedHam_eigenvalues_ne_zero {n : ℕ} {R A : Matrix (Fin n) (Fin n) ℂ}
    (hU : R ∈ Matrix.unitaryGroup (Fin n) ℂ) (hsq : R * R = 1)
    (hA : A.IsHermitian) (hcomm : Commute R A) (hinv : ∀ i, hA.eigenvalues i ≠ 0)
    (j : Fin n) : (isHermitian_parityRestrictedHam hU hsq hA).eigenvalues j ≠ 0 := by
  intro h0
  set hHam := isHermitian_parityRestrictedHam hU hsq hA
  set v : EuclideanSpace ℂ (Fin n) := hHam.eigenvectorBasis j
  have hv_mul : parityRestrictedHam R A *ᵥ WithLp.ofLp v = 0 := by
    simpa [v, h0] using hHam.mulVec_eigenvectorBasis j
  have h1P : (1 - negParityProj R) *ᵥ WithLp.ofLp v = 0 := by
    have hv' := congrArg ((1 - negParityProj R) *ᵥ ·) hv_mul
    rwa [Matrix.mulVec_mulVec, one_sub_negParityProj_mul_ham hsq, Matrix.mulVec_zero] at hv'
  have hPv : negParityProj R *ᵥ WithLp.ofLp v = WithLp.ofLp v := by
    have hsub : WithLp.ofLp v - negParityProj R *ᵥ WithLp.ofLp v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using h1P
    exact (sub_eq_zero.mp hsub).symm
  have hAv : A *ᵥ WithLp.ofLp v = 0 := by
    have h1 : (negParityProj R * A * negParityProj R) *ᵥ WithLp.ofLp v =
        A *ᵥ WithLp.ofLp v := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPv,
        Matrix.mulVec_mulVec, (commute_negParityProj hcomm).eq, ← Matrix.mulVec_mulVec, hPv]
    have h2 : parityRestrictedHam R A *ᵥ WithLp.ofLp v = A *ᵥ WithLp.ofLp v := by
      rw [parityRestrictedHam_def, Matrix.add_mulVec, h1, h1P, add_zero]
    exact h2.symm.trans hv_mul
  have hv0 : v = 0 := by
    rw [← hA.eigenvectorBasis.sum_repr' v]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hc := inner_eigenvector_eq_zero_of_mulVec hA (μ := 0) (by simpa using hAv) (hinv i)
    simp [hc]
  have hnorm : ‖v‖ = 1 := hHam.eigenvectorBasis.orthonormal.norm_eq_one j
  rw [hv0, norm_zero] at hnorm
  linarith

/-- The parity count `N_-(R, A)`: the number of negative eigenvalues of the parity-restricted
Hamiltonian `parityRestrictedHam R A = P_- A P_- + (1 - P_-)` (`\ref{e:Nminus}`). -/
noncomputable def negParityCount {n : ℕ} (R A : Matrix (Fin n) (Fin n) ℂ) : ℕ := by
  classical
  exact if h : (parityRestrictedHam R A).IsHermitian then
    (Finset.univ.filter fun j ↦ h.eigenvalues₀ j < 0).card
  else 0

theorem negParityCount_eq_card_eigenvalues₀ {n : ℕ} {R A : Matrix (Fin n) (Fin n) ℂ}
    (h : (parityRestrictedHam R A).IsHermitian) :
    negParityCount R A = (Finset.univ.filter fun j ↦ h.eigenvalues₀ j < 0).card := by
  classical
  simp [negParityCount, h]

theorem negParityCount_eq_card_eigenvalues {n : ℕ} {R A : Matrix (Fin n) (Fin n) ℂ}
    (h : (parityRestrictedHam R A).IsHermitian) :
    negParityCount R A = (Finset.univ.filter fun i ↦ h.eigenvalues i < 0).card :=
  (negParityCount_eq_card_eigenvalues₀ h).trans (card_filter_eigenvalues_eq_eigenvalues₀ h).symm

private lemma vecMulVec_mulVec_eq {n : ℕ} (u w v : Fin n → ℂ) :
    Matrix.vecMulVec u w *ᵥ v = (w ⬝ᵥ v) • u := by
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma star_dotProduct_eq_inner {n : ℕ} (x y : EuclideanSpace ℂ (Fin n)) :
    star (WithLp.ofLp x) ⬝ᵥ WithLp.ofLp y = ⟪x, y⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

private noncomputable def occProj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i < 0),
    Matrix.vecMulVec (WithLp.ofLp (hA.eigenvectorBasis i : EuclideanSpace ℂ (Fin n)))
      (star (WithLp.ofLp (hA.eigenvectorBasis i : EuclideanSpace ℂ (Fin n))))

private lemma occProj_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℂ (Fin n)) :
    WithLp.toLp 2 (occProj hA *ᵥ WithLp.ofLp v) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i < 0),
        ⟪(hA.eigenvectorBasis i : EuclideanSpace ℂ (Fin n)), v⟫_ℂ •
          (hA.eigenvectorBasis i : EuclideanSpace ℂ (Fin n)) := by
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_toLp, occProj, Matrix.sum_mulVec]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecMulVec_mulVec_eq, star_dotProduct_eq_inner]

private lemma occProj_mulVec_eigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (j : Fin n) :
    WithLp.toLp 2 (occProj hA *ᵥ WithLp.ofLp (hA.eigenvectorBasis j)) =
      if hA.eigenvalues j < 0 then (hA.eigenvectorBasis j : EuclideanSpace ℂ (Fin n)) else 0 := by
  rw [occProj_mulVec]
  by_cases hj : hA.eigenvalues j < 0
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp [hA.eigenvectorBasis.orthonormal.1 j]
    · intro i _ hij; simp [hA.eigenvectorBasis.orthonormal.2 hij]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) h
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i ≠ j := fun heq ↦ hj (heq ▸ (Finset.mem_filter.mp hi).2)
    simp [hA.eigenvectorBasis.orthonormal.2 hij]

private lemma isHermitian_occProj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    (occProj hA).IsHermitian := by
  change (occProj hA)ᴴ = occProj hA
  rw [occProj, conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext a b
  simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma commute_of_mulVec_invariant {n : ℕ} {R A : Matrix (Fin n) (Fin n) ℂ}
    (hR : R.IsHermitian) (hA : A.IsHermitian) (hcomm : Commute R A)
    (hinv : ∀ i, hA.eigenvalues i ≠ 0) : Commute R (occProj hA) := by
  let S := Finset.univ.filter fun i ↦ hA.eigenvalues i < 0
  have hP_R_P : occProj hA * (R * occProj hA) = R * occProj hA := by
    apply Matrix.toEuclideanLin.injective
    apply hA.eigenvectorBasis.toBasis.ext fun j ↦ ?_
    change WithLp.toLp 2 ((occProj hA * (R * occProj hA)) *ᵥ WithLp.ofLp (hA.eigenvectorBasis j)) =
      WithLp.toLp 2 ((R * occProj hA) *ᵥ WithLp.ofLp (hA.eigenvectorBasis j))
    by_cases hj : j ∈ S
    · have hj_lt : hA.eigenvalues j < 0 := (Finset.mem_filter.mp hj).2
      have hocc_j : occProj hA *ᵥ WithLp.ofLp (hA.eigenvectorBasis j) =
          WithLp.ofLp (hA.eigenvectorBasis j) := by
        simpa [hj_lt] using congrArg WithLp.ofLp (occProj_mulVec_eigenvector hA j)
      have hw : A *ᵥ WithLp.ofLp (R.toEuclideanLin (hA.eigenvectorBasis j)) =
          (hA.eigenvalues j : ℂ) • WithLp.ofLp (R.toEuclideanLin (hA.eigenvectorBasis j)) := by
        calc
          A *ᵥ WithLp.ofLp (R.toEuclideanLin (hA.eigenvectorBasis j))
              = (R * A) *ᵥ WithLp.ofLp (hA.eigenvectorBasis j) := by
                simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hcomm.eq]
          _ = R *ᵥ (A *ᵥ WithLp.ofLp (hA.eigenvectorBasis j)) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = (hA.eigenvalues j : ℂ) • (R *ᵥ WithLp.ofLp (hA.eigenvectorBasis j)) := by
                simpa [Matrix.mulVec_smul] using congrArg (R *ᵥ ·) (hA.mulVec_eigenvectorBasis j)
      have hRj : WithLp.toLp 2 (R *ᵥ WithLp.ofLp (hA.eigenvectorBasis j)) =
          R.toEuclideanLin (hA.eigenvectorBasis j) := by
        apply WithLp.ofLp_injective 2; simp [Matrix.toLpLin_apply]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hocc_j, occProj_mulVec, hRj]
      calc
        ∑ i ∈ S, ⟪(hA.eigenvectorBasis i : EuclideanSpace ℂ (Fin n)),
            R.toEuclideanLin (hA.eigenvectorBasis j)⟫_ℂ •
            (hA.eigenvectorBasis i : EuclideanSpace ℂ (Fin n))
            = ∑ i ∈ Finset.univ, ⟪(hA.eigenvectorBasis i : EuclideanSpace ℂ (Fin n)),
                R.toEuclideanLin (hA.eigenvectorBasis j)⟫_ℂ •
                (hA.eigenvectorBasis i : EuclideanSpace ℂ (Fin n)) := by
              refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ ?_
              have hk_pos : 0 < hA.eigenvalues k := lt_of_le_of_ne
                (not_lt.mp fun hlt ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩))
                (hinv k).symm
              rw [inner_eigenvector_eq_zero_of_mulVec hA hw (ne_of_gt (hj_lt.trans hk_pos)),
                zero_smul]
        _ = WithLp.toLp 2 (R *ᵥ WithLp.ofLp (hA.eigenvectorBasis j)) :=
          (hA.eigenvectorBasis.sum_repr' _).trans hRj.symm
    · have hj_nlt : ¬ hA.eigenvalues j < 0 :=
        fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
      have hocc_j : occProj hA *ᵥ WithLp.ofLp (hA.eigenvectorBasis j) = 0 := by
        simpa [hj_nlt] using congrArg WithLp.ofLp (occProj_mulVec_eigenvector hA j)
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hocc_j,
        Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hstar : (occProj hA * R * occProj hA)ᴴ = occProj hA * R * occProj hA := by
    rw [conjTranspose_mul, conjTranspose_mul, (isHermitian_occProj hA).eq, hR.eq, Matrix.mul_assoc]
  have hP_R_P' : occProj hA * R * occProj hA = R * occProj hA := by
    simpa [Matrix.mul_assoc] using hP_R_P
  calc
    R * occProj hA = (occProj hA * R * occProj hA)ᴴ := by rw [hstar, hP_R_P']
    _ = (R * occProj hA)ᴴ := by rw [hP_R_P']
    _ = occProj hA * R := by rw [conjTranspose_mul, (isHermitian_occProj hA).eq, hR.eq]

/-- Agreement of `negParityCount R A` with the paper's eigenstate sum formula (`\ref{e:Nminus}`,
`main.tex:943`):
`N_-(R, A) = ∑_{ε_n < 0} (1 - Re ⟨ψ_n | R | ψ_n⟩) / 2`. -/
theorem negParityCount_eq_sum_eigenbasis {n : ℕ} {R A : Matrix (Fin n) (Fin n) ℂ}
    (hU : R ∈ Matrix.unitaryGroup (Fin n) ℂ) (hsq : R * R = 1)
    (hA : A.IsHermitian) (hcomm : Commute R A) (hinv : ∀ i, hA.eigenvalues i ≠ 0) :
    (negParityCount R A : ℝ) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i < 0),
        (1 - (star (WithLp.ofLp (hA.eigenvectorBasis i : EuclideanSpace ℂ (Fin n))) ⬝ᵥ
          (R *ᵥ WithLp.ofLp (hA.eigenvectorBasis i : EuclideanSpace ℂ (Fin n)))).re) / 2 := by
  have hR : R.IsHermitian := isHermitian_of_mem_unitaryGroup_sq_one hU hsq
  have hHam : (parityRestrictedHam R A).IsHermitian := isHermitian_parityRestrictedHam hU hsq hA
  have hHam_inv : ∀ j, hHam.eigenvalues j ≠ 0 :=
    parityRestrictedHam_eigenvalues_ne_zero hU hsq hA hcomm hinv
  let Q : Matrix (Fin n) (Fin n) ℂ := negParityProj R * occProj hA
  have hQ_eq : Q = occProj hHam := by
    apply Matrix.toEuclideanLin.injective
    apply hHam.eigenvectorBasis.toBasis.ext fun j ↦ ?_
    change WithLp.toLp 2 (Q *ᵥ WithLp.ofLp (hHam.eigenvectorBasis j)) =
      WithLp.toLp 2 (occProj hHam *ᵥ WithLp.ofLp (hHam.eigenvectorBasis j))
    set w : EuclideanSpace ℂ (Fin n) := hHam.eigenvectorBasis j
    set μ : ℝ := hHam.eigenvalues j
    have hw_ham : parityRestrictedHam R A *ᵥ WithLp.ofLp w = (μ : ℂ) • WithLp.ofLp w := by
      simpa [w, μ] using hHam.mulVec_eigenvectorBasis j
    rw [occProj_mulVec_eigenvector hHam j]
    by_cases hneg : μ < 0
    · simp only [μ, hneg, ↓reduceIte]
      have h1P_w : (1 - negParityProj R) *ᵥ WithLp.ofLp w = 0 := by
        have h1 : (1 - negParityProj R) *ᵥ WithLp.ofLp w =
            (μ : ℂ) • ((1 - negParityProj R) *ᵥ WithLp.ofLp w) := by
          have h := congrArg ((1 - negParityProj R) *ᵥ ·) hw_ham
          rwa [Matrix.mulVec_mulVec, one_sub_negParityProj_mul_ham hsq, Matrix.mulVec_smul] at h
        have hv1 : ((1 : ℂ) - (μ : ℂ)) • ((1 - negParityProj R) *ᵥ WithLp.ofLp w) = 0 := by
          rw [sub_smul, one_smul, ← h1, sub_self]
        refine (smul_eq_zero.mp hv1).resolve_left fun h ↦ by
          have : (1 : ℝ) = μ := Complex.ofReal_injective (by simpa using sub_eq_zero.mp h)
          linarith
      have hPw : negParityProj R *ᵥ WithLp.ofLp w = WithLp.ofLp w :=
        (sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using h1P_w)).symm
      have hAw : A *ᵥ WithLp.ofLp w = (μ : ℂ) • WithLp.ofLp w := by
        have h1 : (negParityProj R * A * negParityProj R) *ᵥ WithLp.ofLp w =
            A *ᵥ WithLp.ofLp w := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPw,
            Matrix.mulVec_mulVec, (commute_negParityProj hcomm).eq, ← Matrix.mulVec_mulVec, hPw]
        rw [← add_zero (A *ᵥ WithLp.ofLp w), ← h1P_w, ← h1, ← Matrix.add_mulVec,
          ← parityRestrictedHam_def, hw_ham]
      have hw_in : occProj hA *ᵥ WithLp.ofLp w = WithLp.ofLp w := by
        rw [← WithLp.ofLp_toLp 2 (occProj hA *ᵥ WithLp.ofLp w)]
        refine congrArg WithLp.ofLp ?_
        rw [occProj_mulVec]
        calc
          ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i < 0),
              ⟪(hA.eigenvectorBasis i : EuclideanSpace ℂ (Fin n)), w⟫_ℂ •
              (hA.eigenvectorBasis i : EuclideanSpace ℂ (Fin n))
              = ∑ i ∈ Finset.univ, ⟪(hA.eigenvectorBasis i : EuclideanSpace ℂ (Fin n)), w⟫_ℂ •
                  (hA.eigenvectorBasis i : EuclideanSpace ℂ (Fin n)) := by
                refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
                have hk_pos : 0 < hA.eigenvalues k := lt_of_le_of_ne
                  (not_lt.mp fun hlt ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩))
                  (hinv k).symm
                rw [inner_eigenvector_eq_zero_of_mulVec hA hAw (ne_of_gt (hneg.trans hk_pos)),
                  zero_smul]
          _ = w := hA.eigenvectorBasis.sum_repr' w
      dsimp only [Q]; rw [← Matrix.mulVec_mulVec, hw_in, hPw]
    · simp only [μ, hneg, ↓reduceIte]
      have hμ_pos : 0 < μ := lt_of_le_of_ne (not_lt.mp hneg) (hHam_inv j).symm
      set x : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (negParityProj R *ᵥ WithLp.ofLp w)
      have hx_P : negParityProj R *ᵥ WithLp.ofLp x = WithLp.ofLp x := by
        dsimp only [x]; rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, negParityProj_mul_self hsq]
      have hx_A : A *ᵥ WithLp.ofLp x = (μ : ℂ) • WithLp.ofLp x := by
        have hP_ham : negParityProj R * parityRestrictedHam R A =
            negParityProj R * A * negParityProj R := by
          rw [parityRestrictedHam_def, mul_add, mul_sub, Matrix.mul_one,
            negParityProj_mul_self hsq, sub_self, add_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            negParityProj_mul_self hsq]
        have h1 : (negParityProj R * A * negParityProj R) *ᵥ WithLp.ofLp w =
            (μ : ℂ) • WithLp.ofLp x := by
          have := congrArg (negParityProj R *ᵥ ·) hw_ham
          rwa [Matrix.mulVec_mulVec, hP_ham, Matrix.mulVec_smul] at this
        have h2 : (negParityProj R * A * negParityProj R) *ᵥ WithLp.ofLp w =
            A *ᵥ WithLp.ofLp x := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            show negParityProj R *ᵥ WithLp.ofLp w = WithLp.ofLp x from rfl,
            Matrix.mulVec_mulVec, (commute_negParityProj hcomm).eq, ← Matrix.mulVec_mulVec, hx_P]
        exact h2.symm.trans h1
      have hx_occ : occProj hA *ᵥ WithLp.ofLp x = 0 := by
        rw [← WithLp.ofLp_toLp 2 (occProj hA *ᵥ WithLp.ofLp x)]
        have h0 : WithLp.toLp 2 (occProj hA *ᵥ WithLp.ofLp x) = 0 := by
          rw [occProj_mulVec]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [inner_eigenvector_eq_zero_of_mulVec hA hx_A
            (ne_of_lt ((Finset.mem_filter.mp hi).2.trans hμ_pos)), zero_smul]
        rw [h0]; rfl
      have hcommP := commute_negParityProj (commute_of_mulVec_invariant hR hA hcomm hinv)
      dsimp only [Q]
      rw [hcommP.eq, ← Matrix.mulVec_mulVec,
        show negParityProj R *ᵥ WithLp.ofLp w = WithLp.ofLp x from rfl, hx_occ]; rfl
  have htr_occHam : (occProj hHam).trace = (negParityCount R A : ℂ) := by
    rw [negParityCount_eq_card_eigenvalues hHam, occProj, Matrix.trace_sum]
    trans ∑ _j ∈ Finset.univ.filter (fun j ↦ hHam.eigenvalues j < 0), (1 : ℂ)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hinner : star (WithLp.ofLp (hHam.eigenvectorBasis j : EuclideanSpace ℂ (Fin n))) ⬝ᵥ
          WithLp.ofLp (hHam.eigenvectorBasis j : EuclideanSpace ℂ (Fin n)) = 1 := by
        rw [star_dotProduct_eq_inner, inner_self_eq_norm_sq_to_K,
          hHam.eigenvectorBasis.orthonormal.norm_eq_one j]; norm_num
      simpa [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct, mul_comm] using hinner
    · simp
  have htr_Q : Q.trace =
      ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i < 0),
        (1 - star (WithLp.ofLp (hA.eigenvectorBasis i : EuclideanSpace ℂ (Fin n))) ⬝ᵥ
          (R *ᵥ WithLp.ofLp (hA.eigenvectorBasis i : EuclideanSpace ℂ (Fin n)))) / 2 := by
    dsimp only [Q]; rw [occProj, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set u := WithLp.ofLp (hA.eigenvectorBasis i : EuclideanSpace ℂ (Fin n))
    have htr_term : (negParityProj R * Matrix.vecMulVec u (star u)).trace =
        star u ⬝ᵥ (negParityProj R *ᵥ u) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
        Matrix.mulVec]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
    have hu1 : star u ⬝ᵥ u = 1 := by
      rw [star_dotProduct_eq_inner, inner_self_eq_norm_sq_to_K,
        hA.eigenvectorBasis.orthonormal.norm_eq_one i]; norm_num
    rw [htr_term, negParityProj_def, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      dotProduct_smul, dotProduct_sub, smul_eq_mul, hu1]
    ring
  simpa using (congrArg Complex.re
    (htr_Q.symm.trans ((congrArg Matrix.trace hQ_eq).trans htr_occHam))).symm

/-- `negParityCount R A` is bounded above by the total number of negative eigenvalues of `A`. -/
theorem negParityCount_le_card_neg {n m : ℕ} {R A : Matrix (Fin n) (Fin n) ℂ}
    (hU : R ∈ Matrix.unitaryGroup (Fin n) ℂ) (hsq : R * R = 1)
    (hg : IsGappedNBandHermitian n m A) (hcomm : Commute R A) :
    negParityCount R A ≤ m := by
  have hA := hg.isHermitian
  have hR := isHermitian_of_mem_unitaryGroup_sq_one hU hsq
  have hle : (negParityCount R A : ℝ) ≤
      (Finset.univ.filter (fun i ↦ hA.eigenvalues i < 0)).card := by
    rw [negParityCount_eq_sum_eigenbasis hU hsq hA hcomm hg.eigenvalues_ne_zero]
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
    set u : EuclideanSpace ℂ (Fin n) := hA.eigenvectorBasis i
    have hnorm_u : ‖u‖ = 1 := hA.eigenvectorBasis.orthonormal.norm_eq_one i
    have hnorm_Ru : ‖R.toEuclideanLin u‖ = 1 := by
      have hinner_eq : ⟪R.toEuclideanLin u, R.toEuclideanLin u⟫_ℂ = 1 := by
        rw [Matrix.isSymmetric_toEuclideanLin_iff.mpr hR _ _]
        have hRR : R.toEuclideanLin (R.toEuclideanLin u) = u := by
          apply WithLp.ofLp_injective 2; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hsq]
        rw [hRR, inner_self_eq_norm_sq_to_K, hnorm_u]; norm_num
      rw [inner_self_eq_norm_sq_to_K] at hinner_eq
      have hsq1 : ‖R.toEuclideanLin u‖ ^ 2 = 1 :=
        Complex.ofReal_injective (by simpa using hinner_eq)
      nlinarith [norm_nonneg (R.toEuclideanLin u)]
    have hre : star (WithLp.ofLp u) ⬝ᵥ (R *ᵥ WithLp.ofLp u) = ⟪u, R.toEuclideanLin u⟫_ℂ := by
      rw [star_dotProduct_eq_inner]; simp [Matrix.toLpLin_apply]
    have hcs : |(star (WithLp.ofLp u) ⬝ᵥ (R *ᵥ WithLp.ofLp u)).re| ≤ 1 := by
      rw [hre]
      exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (by
        rw [hnorm_u, hnorm_Ru, mul_one]))
    linarith [(abs_le.mp hcs).1]
  rw [hg.card_neg_eigenvalues] at hle
  exact_mod_cast hle

/-! ### Homotopy invariance via Weyl (`main.tex:945`) -/

/-- **Homotopy invariance of the parity index `N_-`** (`main.tex:945`): along any continuous
family of gapped Hermitian Hamiltonians `H(s)` commuting with a continuous family of unitary
involutions `R(s)`, the count `negParityCount (R s) (H s)` is constant on `unitInterval`. -/
theorem negParityCount_homotopy_invariant {n : ℕ}
    (R H : C(unitInterval, Matrix (Fin n) (Fin n) ℂ))
    (hR : ∀ s, R s ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ R s * R s = 1)
    (hH : ∀ s, ∃ m_s, IsGappedNBandHermitian n m_s (H s))
    (hcomm : ∀ s, Commute (R s) (H s)) :
    negParityCount (R 0) (H 0) = negParityCount (R 1) (H 1) := by
  let M : unitInterval → Matrix (Fin n) (Fin n) ℂ := fun s ↦ parityRestrictedHam (R s) (H s)
  have hM_cont : Continuous M := by
    have hP : Continuous fun s ↦ negParityProj (R s) :=
      Continuous.const_smul (continuous_const.sub R.continuous) (1 / 2 : ℂ)
    exact ((hP.mul H.continuous).mul hP).add (continuous_const.sub hP)
  have hM_herm : ∀ s, (M s).IsHermitian := fun s ↦
    isHermitian_parityRestrictedHam (hR s).1 (hR s).2 (hH s).choose_spec.isHermitian
  have hM_ne : ∀ s (j : Fin (Fintype.card (Fin n))), (hM_herm s).eigenvalues₀ j ≠ 0 := by
    intro s j
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (by simp)
    simpa [Matrix.IsHermitian.eigenvalues, e] using
      parityRestrictedHam_eigenvalues_ne_zero (hR s).1 (hR s).2 (hH s).choose_spec.isHermitian
        (hcomm s) (hH s).choose_spec.eigenvalues_ne_zero (e j)
  have hfilter : (Finset.univ.filter fun j ↦ (hM_herm 0).eigenvalues₀ j < 0) =
      (Finset.univ.filter fun j ↦ (hM_herm 1).eigenvalues₀ j < 0) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcont_j := PaperLib.Matrix.IsHermitian.continuous_eigenvalues₀ hM_herm hM_cont j
    let S : Set unitInterval := {s | (hM_herm s).eigenvalues₀ j < 0}
    have hopen : IsOpen S := isOpen_lt hcont_j continuous_const
    have hclosed : IsClosed S := by
      have hS_eq : S = {s | (hM_herm s).eigenvalues₀ j ≤ 0} := by
        ext s; simp only [Set.mem_ofPred_eq, S]
        exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (hM_ne s j)⟩
      rw [hS_eq]; exact isClosed_le hcont_j continuous_const
    rcases isClopen_iff.mp ⟨hclosed, hopen⟩ with hE | hU
    · have h0 : (0 : unitInterval) ∉ S := by simp [hE]
      have h1 : (1 : unitInterval) ∉ S := by simp [hE]
      exact ⟨fun h ↦ absurd h h0, fun h ↦ absurd h h1⟩
    · have h0 : (0 : unitInterval) ∈ S := by simp [hU]
      have h1 : (1 : unitInterval) ∈ S := by simp [hU]
      exact ⟨fun _ ↦ h1, fun _ ↦ h0⟩
  rw [negParityCount_eq_card_eigenvalues₀ (hM_herm 0),
    negParityCount_eq_card_eigenvalues₀ (hM_herm 1), hfilter]

/-! ### Realizability of `(m + 1)^2` phases (`main.tex:949`) -/

private lemma isHermitian_diagonal_ofReal {n : ℕ} (d : Fin n → ℝ) :
    (Matrix.diagonal fun i ↦ (d i : ℂ)).IsHermitian := by
  ext i j
  by_cases h : i = j <;> [subst h; skip] <;> simp [Matrix.conjTranspose_apply, *, Ne.symm]

private lemma multiset_map_eigenvalues_diagonal {n : ℕ} (d : Fin n → ℝ) :
    Multiset.map (isHermitian_diagonal_ofReal d).eigenvalues Finset.univ.val =
      Multiset.map d Finset.univ.val := by
  have h1 := (isHermitian_diagonal_ofReal d).roots_charpoly_eq_eigenvalues
  have h2 : (Matrix.diagonal fun i ↦ (d i : ℂ)).charpoly.roots =
      Multiset.map (fun i ↦ (d i : ℂ)) Finset.univ.val := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp [Polynomial.roots_X_sub_C]
  simpa [Multiset.map_map, Function.comp_def] using
    congrArg (Multiset.map Complex.re) (h1.symm.trans h2)

private lemma card_filter_lt_zero_of_multiset {n : ℕ} {f g : Fin n → ℝ}
    (hm : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    (Finset.univ.filter fun i ↦ f i < 0).card = (Finset.univ.filter fun j ↦ g j < 0).card := by
  have hfilt (h : Fin n → ℝ) : (Finset.univ.filter fun i ↦ h i < 0).card =
      ((Multiset.map h Finset.univ.val).filter (· < 0)).card := by
    rw [← Finset.card_val, Finset.filter_val, ← Multiset.card_map h, Multiset.filter_map]; rfl
  rw [hfilt f, hm, ← hfilt g]

private lemma isGappedNBandHermitian_diagonal_ofReal {n m : ℕ} (d : Fin n → ℝ)
    (hne : ∀ j, d j ≠ 0) (hcard : (Finset.univ.filter fun j ↦ d j < 0).card = m) :
    IsGappedNBandHermitian n m (Matrix.diagonal fun i ↦ (d i : ℂ)) := by
  have hD := isHermitian_diagonal_ofReal d
  have hm := multiset_map_eigenvalues_diagonal d
  refine ⟨hD, fun i ↦ ?_, (card_filter_lt_zero_of_multiset hm).trans hcard⟩
  have hmem : hD.eigenvalues i ∈ Multiset.map d Finset.univ.val :=
    hm ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmem
  exact hj ▸ hne j

private lemma negParityCount_eq_card_of_parityRestrictedHam_eq_diagonal {n : ℕ}
    (R A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ)
    (hdiag : parityRestrictedHam R A = Matrix.diagonal fun i ↦ (d i : ℂ)) :
    negParityCount R A = (Finset.univ.filter fun j ↦ d j < 0).card := by
  have hH : (parityRestrictedHam R A).IsHermitian := hdiag ▸ isHermitian_diagonal_ofReal d
  have hD := isHermitian_diagonal_ofReal d
  have heq : hH.eigenvalues = hD.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hH hD).mpr (by rw [hdiag])
  rw [negParityCount_eq_card_eigenvalues hH]
  refine card_filter_lt_zero_of_multiset ?_
  rw [show Multiset.map hH.eigenvalues Finset.univ.val =
    Multiset.map hD.eigenvalues Finset.univ.val by simp [heq]]
  exact multiset_map_eigenvalues_diagonal d

/-- The canonical `2m × 2m` block reflection involution `R = diag((+1)^m, (-1)^m)` with `m`
positive-parity and `m` negative-parity orbitals (`main.tex:949`). -/
def blockReflInvolution (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  Matrix.diagonal fun i : Fin (2 * m) ↦ if i.1 < m then (1 : ℂ) else -1

theorem blockReflInvolution_mul_self (m : ℕ) :
    blockReflInvolution m * blockReflInvolution m = 1 := by
  rw [blockReflInvolution, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
  split_ifs <;> norm_num

theorem blockReflInvolution_mem_unitaryGroup (m : ℕ) :
    blockReflInvolution m ∈ Matrix.unitaryGroup (Fin (2 * m)) ℂ := by
  have hstar : star (blockReflInvolution m) = blockReflInvolution m := by
    ext i j
    by_cases hij : i = j <;> [subst hij; skip]
    · simp only [blockReflInvolution, Matrix.star_apply, Matrix.diagonal_apply_eq]
      split_ifs <;> simp
    · simp [blockReflInvolution, hij, Ne.symm hij]
  rw [Matrix.mem_unitaryGroup_iff, hstar, blockReflInvolution_mul_self]

private def pairEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  finSumFinEquiv.trans (finCongr (two_mul m).symm)

private lemma pairEquiv_inl_val {m : ℕ} (a : Fin m) : (pairEquiv m (Sum.inl a)).1 = a.1 := by
  simp [pairEquiv]

private lemma pairEquiv_inr_val {m : ℕ} (a : Fin m) : (pairEquiv m (Sum.inr a)).1 = m + a.1 := by
  simp [pairEquiv, add_comm]

private lemma reindex_pair_mul {m : ℕ} (A B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) :
    Matrix.reindex (pairEquiv m) (pairEquiv m) (A * B) =
      Matrix.reindex (pairEquiv m) (pairEquiv m) A *
        Matrix.reindex (pairEquiv m) (pairEquiv m) B := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp (pairEquiv m).symm _).symm

private lemma reindex_pair_one {m : ℕ} :
    Matrix.reindex (pairEquiv m) (pairEquiv m)
        (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) =
      (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) := by
  ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]

private lemma reindex_fromBlocks_diagonal {m : ℕ} (d₁ d₂ : Fin m → ℂ) :
    Matrix.reindex (pairEquiv m) (pairEquiv m)
        (Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂)) =
      Matrix.diagonal (fun j : Fin (2 * m) ↦
        if h : j.1 < m then d₁ ⟨j.1, h⟩ else d₂ ⟨j.1 - m, by omega⟩) := by
  ext i j
  obtain ⟨x, rfl⟩ := (pairEquiv m).surjective i
  obtain ⟨y, rfl⟩ := (pairEquiv m).surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases x with a | a <;> rcases y with b | b
  · by_cases hab : a = b
    · subst hab; simp [pairEquiv_inl_val]
    · simp [hab, (pairEquiv m).injective.ne (fun h ↦ hab (Sum.inl.inj h))]
  · simp [(pairEquiv m).injective.ne Sum.inl_ne_inr]
  · simp [(pairEquiv m).injective.ne Sum.inr_ne_inl]
  · have hnlt : ¬ (pairEquiv m (Sum.inr a)).1 < m := by
      rw [pairEquiv_inr_val]; exact Nat.not_lt.mpr (Nat.le_add_right m a.1)
    by_cases hab : a = b
    · subst hab
      have hsub : (⟨(pairEquiv m (Sum.inr a)).1 - m, by omega⟩ : Fin m) = a := by
        ext; simp [pairEquiv_inr_val]
      simp [hnlt, hsub]
    · simp [hab, (pairEquiv m).injective.ne (fun h ↦ hab (Sum.inr.inj h))]

private def diagPairSign {m : ℕ} (a : Fin (m + 1)) (i : Fin m) : ℝ :=
  if i.1 < a.1 then 1 else -1

private def diagPairReal (m : ℕ) (a : Fin (m + 1)) (j : Fin (2 * m)) : ℝ :=
  if h : j.1 < m then diagPairSign a ⟨j.1, h⟩ else -diagPairSign a ⟨j.1 - m, by omega⟩

private lemma diagPairReal_lt_zero_iff {m : ℕ} {a : Fin (m + 1)} {j : Fin (2 * m)} :
    diagPairReal m a j < 0 ↔
      (j.1 < m ∧ ¬ j.1 < a.1) ∨ (¬ j.1 < m ∧ j.1 - m < a.1) := by
  dsimp only [diagPairReal, diagPairSign]
  by_cases hjm : j.1 < m <;> simp only [hjm, ↓reduceDIte, true_and, false_and, false_or] <;>
    split_ifs <;> norm_num <;> omega

private def diagPairMat (m : ℕ) (a : Fin (m + 1)) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  Matrix.diagonal fun j ↦ (diagPairReal m a j : ℂ)

private lemma diagPairMat_eq_reindex (m : ℕ) (a : Fin (m + 1)) :
    diagPairMat m a = Matrix.reindex (pairEquiv m) (pairEquiv m)
      (Matrix.fromBlocks (Matrix.diagonal fun i ↦ (diagPairSign a i : ℂ)) 0 0
        (Matrix.diagonal fun i ↦ -(diagPairSign a i : ℂ))) := by
  rw [reindex_fromBlocks_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp only [diagPairMat, Matrix.diagonal_apply_eq, diagPairReal]; split_ifs <;> simp
  · simp [diagPairMat, hij]

private lemma isGappedNBandHermitian_diagPairMat (m : ℕ) (a : Fin (m + 1)) :
    IsGappedNBandHermitian (2 * m) m (diagPairMat m a) := by
  refine isGappedNBandHermitian_diagonal_ofReal (diagPairReal m a)
    (fun j ↦ by dsimp only [diagPairReal, diagPairSign]; split_ifs <;> norm_num) ?_
  let f : Fin m → Fin (2 * m) := fun i ↦ pairEquiv m (if i.1 < a.1 then Sum.inr i else Sum.inl i)
  refine Eq.trans (Finset.card_bij (fun i _ ↦ f i) (fun i _ ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_)
      (fun j hj ↦ ?_)).symm (Finset.card_fin m)
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, diagPairReal_lt_zero_iff.mpr ?_⟩
    by_cases hi : i.1 < a.1
    · right; simp [f, hi, pairEquiv_inr_val]
    · left; simp [f, hi, pairEquiv_inl_val]
  · have hsum := (pairEquiv m).injective h
    by_cases h1 : i₁.1 < a.1 <;> by_cases h2 : i₂.1 < a.1 <;>
      simp only [h1, h2, ↓reduceIte] at hsum
    · exact Sum.inr.inj hsum
    · exact absurd hsum Sum.inr_ne_inl
    · exact absurd hsum Sum.inl_ne_inr
    · exact Sum.inl.inj hsum
  · rw [Finset.mem_filter] at hj
    rcases diagPairReal_lt_zero_iff.mp hj.2 with ⟨hjm, hja⟩ | ⟨hjm, hja⟩
    · exact ⟨⟨j.1, hjm⟩, Finset.mem_univ _, by
        simp only [f, hja, ↓reduceIte]; ext; simp [pairEquiv_inl_val]⟩
    · exact ⟨⟨j.1 - m, by omega⟩, Finset.mem_univ _, by
        simp only [f, hja, ↓reduceIte]; ext; simp only [pairEquiv_inr_val]; omega⟩

private def parityDiagReal (m : ℕ) (a : Fin (m + 1)) (j : Fin (2 * m)) : ℝ :=
  if h : j.1 < m then 1 else -diagPairSign a ⟨j.1 - m, by omega⟩

private lemma parityDiagReal_lt_zero_iff {m : ℕ} {a : Fin (m + 1)} {j : Fin (2 * m)} :
    parityDiagReal m a j < 0 ↔ ¬ j.1 < m ∧ j.1 - m < a.1 := by
  dsimp only [parityDiagReal, diagPairSign]
  by_cases hjm : j.1 < m
  · simp [hjm]
  · simp only [hjm, ↓reduceDIte]; split_ifs <;> norm_num <;> omega

private lemma parityRestrictedHam_blockRefl_diagPairMat (m : ℕ) (a : Fin (m + 1)) :
    parityRestrictedHam (blockReflInvolution m) (diagPairMat m a) =
      Matrix.diagonal fun j : Fin (2 * m) ↦ (parityDiagReal m a j : ℂ) := by
  have hP : negParityProj (blockReflInvolution m) =
      Matrix.diagonal fun j : Fin (2 * m) ↦ if j.1 < m then (0 : ℂ) else 1 := by
    rw [negParityProj_def, blockReflInvolution]
    ext i j; by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
    split_ifs <;> norm_num
  have h1P : 1 - negParityProj (blockReflInvolution m) =
      Matrix.diagonal fun j : Fin (2 * m) ↦ if j.1 < m then (1 : ℂ) else 0 := by
    rw [hP]; ext i j; by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
    split_ifs <;> norm_num
  rw [parityRestrictedHam_def, h1P, hP, diagPairMat, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
    dsimp only [parityDiagReal, diagPairReal]; by_cases hi : i.1 < m <;> simp [hi]
  · simp [hij]

private lemma negParityCount_blockRefl_diagPairMat (m : ℕ) (a : Fin (m + 1)) :
    negParityCount (blockReflInvolution m) (diagPairMat m a) = a.1 := by
  rw [negParityCount_eq_card_of_parityRestrictedHam_eq_diagonal _ _ _
    (parityRestrictedHam_blockRefl_diagPairMat m a)]
  refine Eq.trans (Finset.card_bij (fun k _ ↦ (⟨m + k.1, by omega⟩ : Fin (2 * m)))
      (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ ?_) (fun j hj ↦ ?_)).symm (Finset.card_fin a.1)
  · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, parityDiagReal_lt_zero_iff.mpr ?_⟩
    change ¬ (m + k.1 < m) ∧ m + k.1 - m < a.1; omega
  · ext; have := congrArg Fin.val h; dsimp at this; omega
  · rw [Finset.mem_filter] at hj
    obtain ⟨_, hja⟩ := parityDiagReal_lt_zero_iff.mp hj.2
    exact ⟨⟨j.1 - m, hja⟩, Finset.mem_univ _, by ext; dsimp; omega⟩

private def pairFlip {m : ℕ} (a b : Fin (m + 1)) (i : Fin m) : Bool :=
  decide (i.1 < a.1) != decide (i.1 < b.1)

private noncomputable def pairAngle {m : ℕ} (a b : Fin (m + 1)) (k : ℝ) (i : Fin m) : ℝ :=
  if pairFlip a b i then k / 2 else 0

private lemma continuous_pairAngle {m : ℕ} (a b : Fin (m + 1)) (i : Fin m) :
    Continuous fun k ↦ pairAngle a b k i := by
  by_cases h : pairFlip a b i
  · simp only [pairAngle, h, ↓reduceIte]; fun_prop
  · simp only [pairAngle, h, Bool.false_eq_true, ↓reduceIte]; exact continuous_const

private noncomputable def rotBlock {m : ℕ} (a b : Fin (m + 1)) (k : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
  Matrix.fromBlocks
    (Matrix.diagonal fun i ↦ (Real.cos (pairAngle a b k i) : ℂ))
    (Matrix.diagonal fun i ↦ -(Real.sin (pairAngle a b k i) : ℂ))
    (Matrix.diagonal fun i ↦ (Real.sin (pairAngle a b k i) : ℂ))
    (Matrix.diagonal fun i ↦ (Real.cos (pairAngle a b k i) : ℂ))

private noncomputable def rotUnitary {m : ℕ} (a b : Fin (m + 1)) (k : ℝ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  Matrix.reindex (pairEquiv m) (pairEquiv m) (rotBlock a b k)

private lemma conjTranspose_diagonal_ofReal {n : ℕ} (f : Fin n → ℝ) :
    (Matrix.diagonal fun i ↦ (f i : ℂ))ᴴ = Matrix.diagonal fun i ↦ (f i : ℂ) := by
  ext i j; by_cases hij : i = j <;> [subst hij; skip] <;>
    simp [Matrix.conjTranspose_apply, *, Ne.symm]

private lemma conjTranspose_diagonal_neg_ofReal {n : ℕ} (f : Fin n → ℝ) :
    (Matrix.diagonal fun i ↦ -(f i : ℂ))ᴴ = Matrix.diagonal fun i ↦ -(f i : ℂ) := by
  ext i j; by_cases hij : i = j <;> [subst hij; skip] <;>
    simp [Matrix.conjTranspose_apply, *, Ne.symm]

private lemma rotUnitary_mem_unitaryGroup {m : ℕ} (a b : Fin (m + 1)) (k : ℝ) :
    rotUnitary a b k ∈ Matrix.unitaryGroup (Fin (2 * m)) ℂ := by
  have hstar : star (rotUnitary a b k) =
      Matrix.reindex (pairEquiv m) (pairEquiv m) (rotBlock a b k)ᴴ := by
    rw [Matrix.star_eq_conjTranspose, rotUnitary, Matrix.conjTranspose_reindex]
  rw [Matrix.mem_unitaryGroup_iff, hstar, rotUnitary, ← reindex_pair_mul]
  have hmul : rotBlock a b k * (rotBlock a b k)ᴴ = 1 := by
    rw [rotBlock, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp only [conjTranspose_diagonal_ofReal, conjTranspose_diagonal_neg_ofReal,
      Matrix.diagonal_mul_diagonal]
    rw [← Matrix.fromBlocks_one]
    congr 1
    · ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
          ← sq, neg_sq]
        exact_mod_cast Real.cos_sq_add_sin_sq (pairAngle a b k i)
      · simp [hij]
    · ext i j; by_cases hij : i = j <;> simp [hij]; ring
    · ext i j; by_cases hij : i = j <;> simp [hij]; ring
    · ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← sq]
        exact_mod_cast Real.sin_sq_add_cos_sq (pairAngle a b k i)
      · simp [hij]
  rw [hmul, reindex_pair_one]

private noncomputable def realizeHalfRight {m : ℕ} (a b : Fin (m + 1)) (k : ℝ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  rotUnitary a b k * diagPairMat m a * star (rotUnitary a b k)

private lemma continuous_realizeHalfRight {m : ℕ} (a b : Fin (m + 1)) :
    Continuous (realizeHalfRight a b) := by
  have hrot : Continuous (rotUnitary a b) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [rotUnitary, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases (pairEquiv m).symm i with x | x <;> rcases (pairEquiv m).symm j with y | y <;>
      by_cases hxy : x = y
    · subst hxy; simp only [rotBlock, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq]
      exact Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_pairAngle a b x))
    · simp only [rotBlock, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_ne _ hxy]
      exact continuous_const
    · subst hxy; simp only [rotBlock, Matrix.fromBlocks_apply₁₂, Matrix.diagonal_apply_eq]
      exact (Complex.continuous_ofReal.comp
        (Real.continuous_sin.comp (continuous_pairAngle a b x))).neg
    · simp only [rotBlock, Matrix.fromBlocks_apply₁₂, Matrix.diagonal_apply_ne _ hxy]
      exact continuous_const
    · subst hxy; simp only [rotBlock, Matrix.fromBlocks_apply₂₁, Matrix.diagonal_apply_eq]
      exact Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_pairAngle a b x))
    · simp only [rotBlock, Matrix.fromBlocks_apply₂₁, Matrix.diagonal_apply_ne _ hxy]
      exact continuous_const
    · subst hxy; simp only [rotBlock, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq]
      exact Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_pairAngle a b x))
    · simp only [rotBlock, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_ne _ hxy]
      exact continuous_const
  exact (hrot.mul continuous_const).mul hrot.star

private lemma realizeHalfRight_zero {m : ℕ} (a b : Fin (m + 1)) :
    realizeHalfRight a b 0 = diagPairMat m a := by
  have hrot0 : rotUnitary a b 0 = 1 := by
    have hb : rotBlock a b 0 = 1 := by
      have hpa : ∀ i, pairAngle a b 0 i = 0 := fun i ↦ by simp [pairAngle]
      simp only [rotBlock, hpa, Real.cos_zero, Complex.ofReal_one, Real.sin_zero,
        Complex.ofReal_zero, neg_zero]
      rw [show (Matrix.diagonal fun _ : Fin m ↦ (1 : ℂ)) = 1 from rfl,
        show (Matrix.diagonal fun _ : Fin m ↦ (0 : ℂ)) = 0 from by ext i j; simp]
      exact Matrix.fromBlocks_one
    rw [rotUnitary, hb, reindex_pair_one]
  simp [realizeHalfRight, hrot0]

private lemma realizeHalfRight_pi {m : ℕ} (a b : Fin (m + 1)) :
    realizeHalfRight a b Real.pi = diagPairMat m b := by
  have hstar : star (rotUnitary a b Real.pi) =
      Matrix.reindex (pairEquiv m) (pairEquiv m) (rotBlock a b Real.pi)ᴴ := by
    rw [Matrix.star_eq_conjTranspose, rotUnitary, Matrix.conjTranspose_reindex]
  rw [realizeHalfRight, hstar, diagPairMat_eq_reindex, diagPairMat_eq_reindex, rotUnitary,
    ← reindex_pair_mul, ← reindex_pair_mul]
  congr 1
  rw [rotBlock, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [conjTranspose_diagonal_ofReal, conjTranspose_diagonal_neg_ofReal, Matrix.mul_zero,
    add_zero, zero_add, Matrix.diagonal_mul_diagonal]
  have hcs (i : Fin m) :
      Real.cos (pairAngle a b Real.pi i) * Real.sin (pairAngle a b Real.pi i) = 0 := by
    dsimp only [pairAngle]; split_ifs <;> simp [Real.cos_pi_div_two, Real.sin_zero]
  have hflip (i : Fin m) :
      (Real.cos (pairAngle a b Real.pi i) ^ 2 - Real.sin (pairAngle a b Real.pi i) ^ 2) *
        diagPairSign a i = diagPairSign b i := by
    dsimp only [pairAngle, pairFlip, diagPairSign]
    by_cases ha : i.1 < a.1 <;> by_cases hb : i.1 < b.1 <;>
      simp [ha, hb, Real.cos_pi_div_two, Real.sin_pi_div_two]
  congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [hij] <;> subst hij
  · have hfl := congrArg Complex.ofReal (hflip i); push_cast at hfl; linear_combination hfl
  · have hc := congrArg Complex.ofReal (hcs i)
    push_cast at hc; linear_combination (2 * (diagPairSign a i : ℂ)) * hc
  · have hc := congrArg Complex.ofReal (hcs i)
    push_cast at hc; linear_combination (2 * (diagPairSign a i : ℂ)) * hc
  · have hfl := congrArg Complex.ofReal (hflip i); push_cast at hfl; linear_combination -hfl

private lemma blockRefl_conj_diagPairMat (m : ℕ) (a : Fin (m + 1)) :
    blockReflInvolution m * diagPairMat m a * blockReflInvolution m = diagPairMat m a := by
  rw [blockReflInvolution, diagPairMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
  split_ifs <;> simp [diagPairReal]

private noncomputable def realizeHalfArc {m : ℕ} (a b : Fin (m + 1)) :
    C(Set.Icc (-Real.pi) Real.pi, Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :=
  let fR : C(Set.Icc (0 : ℝ) Real.pi, Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :=
    ⟨fun k ↦ realizeHalfRight a b k.1,
      (continuous_realizeHalfRight a b).comp continuous_subtype_val⟩
  let fL : C(Set.Icc (-Real.pi) 0, Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :=
    ⟨fun k ↦ blockReflInvolution m * realizeHalfRight a b (-k.1) * blockReflInvolution m,
      (continuous_const.mul ((continuous_realizeHalfRight a b).comp
        continuous_subtype_val.neg)).mul continuous_const⟩
  glueIccPi fL fR (by
    change blockReflInvolution m * realizeHalfRight a b (-0) * blockReflInvolution m =
      realizeHalfRight a b 0
    rw [neg_zero, realizeHalfRight_zero, blockRefl_conj_diagPairMat])

private lemma realizeHalfArc_pi_eq {m : ℕ} (a b : Fin (m + 1)) :
    realizeHalfArc a b ⟨-Real.pi, neg_pi_mem_iccPi⟩ =
      realizeHalfArc a b ⟨Real.pi, pi_mem_iccPi⟩ := by
  dsimp only [realizeHalfArc]
  rw [glueIccPi_of_nonpos _ _ _ _ (neg_nonpos.mpr Real.pi_pos.le),
    glueIccPi_of_nonneg _ _ _ _ Real.pi_pos.le]
  change blockReflInvolution m * realizeHalfRight a b (-(-Real.pi)) * blockReflInvolution m =
    realizeHalfRight a b Real.pi
  rw [neg_neg, realizeHalfRight_pi, blockRefl_conj_diagPairMat]

/-- Explicit continuous loop of `2m × 2m` gapped `m`-occupied Hamiltonians realizing any pair
`(a, b) ∈ Fin (m + 1) × Fin (m + 1)` as `(N_-(0), N_-(π))` with respect to `blockReflInvolution m`
(`main.tex:949`). -/
noncomputable def realizeParityPairLoop {m : ℕ} (a b : Fin (m + 1)) :
    C(Circle, Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :=
  descendFromIccPi (realizeHalfArc a b) (realizeHalfArc_pi_eq a b)

theorem realizeParityPairLoop_isGapped {m : ℕ} (a b : Fin (m + 1)) (z : Circle) :
    IsGappedNBandHermitian (2 * m) m (realizeParityPairLoop a b z) := by
  obtain ⟨k, rfl⟩ := iccPiToCircle_surjective z
  rw [realizeParityPairLoop, descendFromIccPi_apply]
  dsimp only [realizeHalfArc]
  rcases le_total k.1 0 with hk | hk
  · rw [glueIccPi_of_nonpos _ _ _ _ hk]
    have hR_star : blockReflInvolution m = star (blockReflInvolution m) :=
      (isHermitian_of_mem_unitaryGroup_sq_one (blockReflInvolution_mem_unitaryGroup m)
        (blockReflInvolution_mul_self m)).eq.symm
    change IsGappedNBandHermitian (2 * m) m
      (blockReflInvolution m * realizeHalfRight a b (-k.1) * blockReflInvolution m)
    rw [show blockReflInvolution m * realizeHalfRight a b (-k.1) * blockReflInvolution m =
        blockReflInvolution m * realizeHalfRight a b (-k.1) * star (blockReflInvolution m) from
      congrArg (blockReflInvolution m * realizeHalfRight a b (-k.1) * ·) hR_star,
      isGappedNBandHermitian_unitary_conj_iff (blockReflInvolution_mem_unitaryGroup m),
      realizeHalfRight,
      isGappedNBandHermitian_unitary_conj_iff (rotUnitary_mem_unitaryGroup a b _)]
    exact isGappedNBandHermitian_diagPairMat m a
  · rw [glueIccPi_of_nonneg _ _ _ _ hk]
    change IsGappedNBandHermitian (2 * m) m (realizeHalfRight a b k.1)
    rw [realizeHalfRight,
      isGappedNBandHermitian_unitary_conj_iff (rotUnitary_mem_unitaryGroup a b _)]
    exact isGappedNBandHermitian_diagPairMat m a

theorem realizeParityPairLoop_reflSymm {m : ℕ} (a b : Fin (m + 1)) (z : Circle) :
    realizeParityPairLoop a b z =
      blockReflInvolution m * realizeParityPairLoop a b z⁻¹ * blockReflInvolution m := by
  obtain ⟨k, rfl⟩ := iccPiToCircle_surjective z
  have hinv : (iccPiToCircle k)⁻¹ =
      iccPiToCircle ⟨-k.1, neg_le_neg k.2.2, neg_le.mp k.2.1⟩ := by
    simp [iccPiToCircle_apply, Circle.exp_neg]
  rw [hinv, realizeParityPairLoop, descendFromIccPi_apply, descendFromIccPi_apply]
  dsimp only [realizeHalfArc]
  rcases le_total k.1 0 with hk | hk
  · rw [glueIccPi_of_nonpos _ _ _ _ hk, glueIccPi_of_nonneg _ _ _ _ (neg_nonneg.mpr hk)]; rfl
  · rw [glueIccPi_of_nonneg _ _ _ _ hk, glueIccPi_of_nonpos _ _ _ _ (neg_nonpos.mpr hk)]
    change realizeHalfRight a b k.1 = blockReflInvolution m *
      (blockReflInvolution m * realizeHalfRight a b (-(-k.1)) * blockReflInvolution m) *
      blockReflInvolution m
    rw [neg_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, blockReflInvolution_mul_self,
      Matrix.one_mul, Matrix.mul_assoc, blockReflInvolution_mul_self, Matrix.mul_one]

theorem realizeParityPairLoop_negParityCount {m : ℕ} (a b : Fin (m + 1)) :
    negParityCount (blockReflInvolution m) (realizeParityPairLoop a b 1) = a.1 ∧
      negParityCount (blockReflInvolution m) (realizeParityPairLoop a b (-1)) = b.1 := by
  have h1 : (1 : Circle) = iccPiToCircle ⟨0, neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩ := by
    simp [iccPiToCircle_apply]
  have hm1 : (-1 : Circle) = iccPiToCircle ⟨Real.pi, pi_mem_iccPi⟩ := by
    ext1; simp [iccPiToCircle_apply, Complex.exp_pi_mul_I]
  constructor
  · rw [h1, realizeParityPairLoop, descendFromIccPi_apply]
    dsimp only [realizeHalfArc]; rw [glueIccPi_of_nonneg _ _ _ _ le_rfl]
    change negParityCount (blockReflInvolution m) (realizeHalfRight a b 0) = a.1
    rw [realizeHalfRight_zero]; exact negParityCount_blockRefl_diagPairMat m a
  · rw [hm1, realizeParityPairLoop, descendFromIccPi_apply]
    dsimp only [realizeHalfArc]; rw [glueIccPi_of_nonneg _ _ _ _ Real.pi_pos.le]
    change negParityCount (blockReflInvolution m) (realizeHalfRight a b Real.pi) = b.1
    rw [realizeHalfRight_pi]; exact negParityCount_blockRefl_diagPairMat m b

/-- **Lower bound of `(m + 1)^2` phases (`main.tex:949`)**: distinct pairs `(a, b) ≠ (a', b')` in
`Fin (m + 1) × Fin (m + 1)` determine non-homotopic `2m`-band `m`-occupied reflection-symmetric
Bloch loops. -/
theorem realizeParityPair_not_homotopic {m : ℕ} {a b a' b' : Fin (m + 1)}
    (hne : (a, b) ≠ (a', b')) :
    ¬ ContinuousMap.HomotopicWith (realizeParityPairLoop a b) (realizeParityPairLoop a' b')
        (fun H ↦ (∀ z, IsGappedNBandHermitian (2 * m) m (H z)) ∧
          (∀ z, H z = blockReflInvolution m * H z⁻¹ * blockReflInvolution m)) := by
  rintro ⟨F⟩
  have hpt (z : Circle) (hz : z⁻¹ = z) :
      negParityCount (blockReflInvolution m) (realizeParityPairLoop a b z) =
        negParityCount (blockReflInvolution m) (realizeParityPairLoop a' b' z) := by
    let Hz : C(unitInterval, Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :=
      ⟨fun s ↦ F (s, z), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have hcomm (s : unitInterval) : Commute (blockReflInvolution m) (Hz s) := by
      have hsym := (F.prop s).2 z; rw [hz] at hsym
      have hmul := congrArg (· * blockReflInvolution m) hsym
      rw [Matrix.mul_assoc, blockReflInvolution_mul_self, Matrix.mul_one] at hmul
      exact hmul.symm
    have hinv := negParityCount_homotopy_invariant
      (ContinuousMap.const unitInterval (blockReflInvolution m)) Hz
      (fun _ ↦ ⟨blockReflInvolution_mem_unitaryGroup m, blockReflInvolution_mul_self m⟩)
      (fun s ↦ ⟨m, (F.prop s).1 z⟩) hcomm
    change negParityCount (blockReflInvolution m) (Hz 0) =
      negParityCount (blockReflInvolution m) (Hz 1) at hinv
    rwa [show Hz 0 = realizeParityPairLoop a b z from F.map_zero_left z,
      show Hz 1 = realizeParityPairLoop a' b' z from F.map_one_left z] at hinv
  have ha := hpt 1 inv_one
  have hb := hpt (-1) inv_neg_one
  rw [(realizeParityPairLoop_negParityCount a b).1,
    (realizeParityPairLoop_negParityCount a' b').1] at ha
  rw [(realizeParityPairLoop_negParityCount a b).2,
    (realizeParityPairLoop_negParityCount a' b').2] at hb
  exact hne (Prod.ext (Fin.ext ha) (Fin.ext hb))

/-! ### Specialization to `n = 2, m = 1` for `B` and `S` (`main.tex:953–955`) -/

private lemma negParityCount_one_right {n : ℕ} {R A : Matrix (Fin n) (Fin n) ℂ}
    (h : parityRestrictedHam R A = 1) : negParityCount R A = 0 := by
  have hdiag : parityRestrictedHam R A = Matrix.diagonal fun _ : Fin n ↦ ((1 : ℝ) : ℂ) := by
    rw [h]; ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [negParityCount_eq_card_of_parityRestrictedHam_eq_diagonal _ _ _ hdiag]
  simp

private lemma negParityCount_one_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    negParityCount (1 : Matrix (Fin n) (Fin n) ℂ) A = 0 := by
  refine negParityCount_one_right ?_
  have hP : negParityProj (1 : Matrix (Fin n) (Fin n) ℂ) = 0 := by simp [negParityProj_def]
  rw [parityRestrictedHam_def, hP, zero_mul, zero_mul, zero_add, sub_zero]

private lemma parityRestrictedHam_self_of_sq_one {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hsq : R * R = 1) : parityRestrictedHam R R = R := by
  have hPR : negParityProj R * R = -negParityProj R := by
    rw [negParityProj_def, smul_mul_assoc, sub_mul, one_mul, hsq, ← smul_neg, neg_sub]
  rw [parityRestrictedHam_def, hPR, neg_mul, negParityProj_mul_self hsq, negParityProj_def]
  ext i j; by_cases hij : i = j <;> simp [hij] <;> ring

private lemma parityRestrictedHam_neg_self_of_sq_one {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hsq : R * R = 1) : parityRestrictedHam R (-R) = 1 := by
  have hPR : negParityProj R * (-R) = negParityProj R := by
    rw [negParityProj_def, mul_neg, smul_mul_assoc, sub_mul, one_mul, hsq, ← smul_neg, neg_sub]
  rw [parityRestrictedHam_def, hPR, negParityProj_mul_self hsq, add_sub_cancel]

private lemma negParityCount_self_of_isGappedTwoOne {R : Matrix (Fin 2) (Fin 2) ℂ}
    (hsq : R * R = 1) (hg : IsGappedNBandHermitian 2 1 R) : negParityCount R R = 1 := by
  have hH : (parityRestrictedHam R R).IsHermitian := by
    rw [parityRestrictedHam_self_of_sq_one hsq]; exact hg.isHermitian
  have heig : hH.eigenvalues = hg.isHermitian.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hH hg.isHermitian).mpr
      (by rw [parityRestrictedHam_self_of_sq_one hsq])
  rw [negParityCount_eq_card_eigenvalues hH]
  simpa [heig] using hg.card_neg_eigenvalues

private lemma unitBlochLoop_at_eq_of {S : SymmetryClass} (H : GappedSymmLoop S) (z : Circle)
    {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : H.toContinuousMap z = B)
    (htr : traceHalf B = 0) (hn : ‖blochVecL2 B‖ = 1) :
    (unitBlochLoop H).toContinuousMap z = B := by
  rw [unitBlochLoop_apply, coe_unitBlochVec, hB, hn, inv_one, one_smul]
  have hof : WithLp.ofLp (blochVecL2 B) = blochVec B := by ext i; simp
  have hBm : B.IsHermitian := hB ▸ (H.gapped z).isHermitian
  rw [hof]
  simpa [htr] using pauliDecomp_eq hBm

private lemma norm_blochVecL2_sigmaX : ‖blochVecL2 sigmaX‖ = 1 := by
  have hsq : ‖blochVecL2 sigmaX‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [sigmaX_def, Fin.sum_univ_three]
  nlinarith [norm_nonneg (blochVecL2 sigmaX)]

private lemma norm_blochVecL2_sigmaZ : ‖blochVecL2 sigmaZ‖ = 1 := by
  have hsq : ‖blochVecL2 sigmaZ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [sigmaZ_def, Fin.sum_univ_three]
  nlinarith [norm_nonneg (blochVecL2 sigmaZ)]

private lemma norm_blochVecL2_neg (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖blochVecL2 (-A)‖ = ‖blochVecL2 A‖ := by
  have h : blochVecL2 (-A) = -blochVecL2 A := by ext i; simp
  rw [h, norm_neg]

private lemma negParityCount_unitBlochLoop_invariant_at {S : SymmetryClass}
    {H₀ H₁ : GappedSymmLoop S} (h : GappedSymmHomotopic S H₀ H₁)
    (z : Circle) (R : Matrix (Fin 2) (Fin 2) ℂ)
    (hRU : R ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hRsq : R * R = 1)
    (hcomm : ∀ H : GappedSymmLoop S, Commute R ((unitBlochLoop H).toContinuousMap z)) :
    negParityCount R ((unitBlochLoop H₀).toContinuousMap z) =
      negParityCount R ((unitBlochLoop H₁).toContinuousMap z) := by
  obtain ⟨F⟩ := (gappedSymmHomotopic_iff H₀ H₁).mp h
  let Hs : unitInterval → GappedSymmLoop S := fun s ↦ ⟨F.curry s, (F.prop s).1, (F.prop s).2⟩
  let U : C(unitInterval, Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨fun s ↦ (unitBlochLoop (Hs s)).toContinuousMap z, by
      have hc : Continuous fun s : unitInterval ↦
          TauCeti.pauli (WithLp.ofLp
            (unitBlochVec (F (s, z)) ((Hs s).gapped z) : EuclideanSpace ℝ (Fin 3))) :=
        continuous_pauli_comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
          (continuous_unitBlochVec (X := unitInterval)
            (F.continuous.comp (continuous_id.prodMk (continuous_const (y := z))))
            fun s ↦ (Hs s).gapped z))
      exact hc.congr fun s ↦ by rw [unitBlochLoop_apply]; rfl⟩
  have hinv := negParityCount_homotopy_invariant (ContinuousMap.const unitInterval R) U
    (fun _ ↦ ⟨hRU, hRsq⟩) (fun s ↦ ⟨1, isGappedNBandHermitian_unitBlochLoop (Hs s) z⟩)
    (fun s ↦ hcomm (Hs s))
  have h0 : U 0 = (unitBlochLoop H₀).toContinuousMap z := by
    change (unitBlochLoop (Hs 0)).toContinuousMap z = (unitBlochLoop H₀).toContinuousMap z
    have heq : (Hs 0).toContinuousMap z = H₀.toContinuousMap z := F.map_zero_left z
    simp only [unitBlochLoop_apply, coe_unitBlochVec, heq]
  have h1 : U 1 = (unitBlochLoop H₁).toContinuousMap z := by
    change (unitBlochLoop (Hs 1)).toContinuousMap z = (unitBlochLoop H₁).toContinuousMap z
    have heq : (Hs 1).toContinuousMap z = H₁.toContinuousMap z := F.map_one_left z
    simp only [unitBlochLoop_apply, coe_unitBlochVec, heq]
  change negParityCount R (U 0) = negParityCount R (U 1) at hinv
  rwa [h0, h1] at hinv

private lemma commute_sigmaX_of_bondRefl (H : GappedSymmLoop .bondRefl)
    {z : Circle} (hz : z⁻¹ = z) : Commute sigmaX (H.toContinuousMap z) := by
  have h := (satisfiesSymmetry_bondRefl _).mp H.satisfies z
  rw [hz] at h
  have hm := congrArg (· * sigmaX) h
  rw [Matrix.mul_assoc, sigmaX_mul_sigmaX, Matrix.mul_one] at hm
  exact hm.symm

theorem commute_sigmaX_tracelessLoop_at_one (H : GappedSymmLoop .bondRefl) :
    Commute sigmaX ((tracelessLoop H).toContinuousMap 1) :=
  commute_sigmaX_of_bondRefl (tracelessLoop H) inv_one

theorem commute_sigmaX_tracelessLoop_at_neg_one (H : GappedSymmLoop .bondRefl) :
    Commute sigmaX ((tracelessLoop H).toContinuousMap (-1)) :=
  commute_sigmaX_of_bondRefl (tracelessLoop H) inv_neg_one

theorem commute_sigmaX_unitBlochLoop_at_one (H : GappedSymmLoop .bondRefl) :
    Commute sigmaX ((unitBlochLoop H).toContinuousMap 1) :=
  commute_sigmaX_of_bondRefl (unitBlochLoop H) inv_one

theorem commute_sigmaX_unitBlochLoop_at_neg_one (H : GappedSymmLoop .bondRefl) :
    Commute sigmaX ((unitBlochLoop H).toContinuousMap (-1)) :=
  commute_sigmaX_of_bondRefl (unitBlochLoop H) inv_neg_one

/-- The pair `(N_-(0), N_-(π))` for bond reflection `B` (`R = σ_x`) on a `2 × 2` loop
(`main.tex:953–954`). -/
noncomputable def bondReflParityInvariant (H : GappedSymmLoop .bondRefl) : ℕ × ℕ :=
  (negParityCount sigmaX ((unitBlochLoop H).toContinuousMap 1),
    negParityCount sigmaX ((unitBlochLoop H).toContinuousMap (-1)))

theorem bondReflParityInvariant_le (H : GappedSymmLoop .bondRefl) :
    (bondReflParityInvariant H).1 ≤ 1 ∧ (bondReflParityInvariant H).2 ≤ 1 :=
  ⟨negParityCount_le_card_neg sigmaX_mem_unitaryGroup sigmaX_mul_sigmaX
    (isGappedNBandHermitian_unitBlochLoop H 1) (commute_sigmaX_unitBlochLoop_at_one H),
   negParityCount_le_card_neg sigmaX_mem_unitaryGroup sigmaX_mul_sigmaX
    (isGappedNBandHermitian_unitBlochLoop H (-1)) (commute_sigmaX_unitBlochLoop_at_neg_one H)⟩

theorem bondReflParityInvariant_invariant {H₀ H₁ : GappedSymmLoop .bondRefl}
    (h : GappedSymmHomotopic .bondRefl H₀ H₁) :
    bondReflParityInvariant H₀ = bondReflParityInvariant H₁ :=
  Prod.ext
    (negParityCount_unitBlochLoop_invariant_at h 1 sigmaX sigmaX_mem_unitaryGroup
      sigmaX_mul_sigmaX commute_sigmaX_unitBlochLoop_at_one)
    (negParityCount_unitBlochLoop_invariant_at h (-1) sigmaX sigmaX_mem_unitaryGroup
      sigmaX_mul_sigmaX commute_sigmaX_unitBlochLoop_at_neg_one)

/-- Canonical `+σ_x` representative in `GappedSymmLoop .bondRefl`. -/
noncomputable def bondReflPosSigmaXLoop : GappedSymmLoop .bondRefl where
  toContinuousMap := constBlochLoop sigmaX
  isGapped := isGappedBlochLoop_constBlochLoop.mpr isGappedHermitian_sigmaX
  satisfies := (satisfiesSymmetry_bondRefl _).mpr fun _ ↦ by simp

/-- Canonical `-σ_x` representative in `GappedSymmLoop .bondRefl`. -/
noncomputable def bondReflNegSigmaXLoop : GappedSymmLoop .bondRefl where
  toContinuousMap := constBlochLoop (-sigmaX)
  isGapped :=
    isGappedBlochLoop_constBlochLoop.mpr (isGappedHermitian_neg.mpr isGappedHermitian_sigmaX)
  satisfies := (satisfiesSymmetry_bondRefl _).mpr fun _ ↦ by simp

private lemma windingMatrix_one_bondRefl (z : Circle) :
    windingMatrix 1 z = sigmaX * windingMatrix 1 z⁻¹ * sigmaX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, sigmaX_apply, windingMatrix_apply]

/-- Canonical `+R_1` representative in `GappedSymmLoop .bondRefl`. -/
noncomputable def bondReflPosR1Loop : GappedSymmLoop .bondRefl where
  toContinuousMap := windingMatrix 1
  isGapped := isGappedBlochLoop_windingMatrix 1
  satisfies := (satisfiesSymmetry_bondRefl _).mpr windingMatrix_one_bondRefl

/-- Canonical `-R_1` representative in `GappedSymmLoop .bondRefl`. -/
noncomputable def bondReflNegR1Loop : GappedSymmLoop .bondRefl where
  toContinuousMap := ⟨fun z ↦ -windingMatrix 1 z, (windingMatrix 1).continuous.neg⟩
  isGapped := (isGappedBlochLoop_def _).mpr fun z ↦
    isGappedHermitian_neg.mpr (isGappedHermitian_windingMatrix 1 z)
  satisfies := (satisfiesSymmetry_bondRefl _).mpr fun z ↦ by
    dsimp only [ContinuousMap.coe_mk]
    rw [Matrix.mul_neg, Matrix.neg_mul, ← windingMatrix_one_bondRefl z]

private lemma negParityCount_sigmaX_unitBloch_one {S : SymmetryClass} {H : GappedSymmLoop S}
    {z : Circle} (hz : H.toContinuousMap z = sigmaX) :
    negParityCount sigmaX ((unitBlochLoop H).toContinuousMap z) = 1 := by
  rw [unitBlochLoop_at_eq_of H z hz (by rw [sigmaX_def, traceHalf_pauli]) norm_blochVecL2_sigmaX]
  exact negParityCount_self_of_isGappedTwoOne sigmaX_mul_sigmaX
    (isGappedNBandHermitian_of_isGappedHermitian_traceHalf_zero isGappedHermitian_sigmaX
      (by rw [sigmaX_def, traceHalf_pauli]))

private lemma negParityCount_sigmaX_unitBloch_zero {S : SymmetryClass} {H : GappedSymmLoop S}
    {z : Circle} (hz : H.toContinuousMap z = -sigmaX) :
    negParityCount sigmaX ((unitBlochLoop H).toContinuousMap z) = 0 := by
  rw [unitBlochLoop_at_eq_of H z hz (by rw [traceHalf_neg, sigmaX_def, traceHalf_pauli, neg_zero])
    (by rw [norm_blochVecL2_neg]; exact norm_blochVecL2_sigmaX)]
  exact negParityCount_one_right (parityRestrictedHam_neg_self_of_sq_one sigmaX_mul_sigmaX)

theorem bondReflParityInvariant_posSigmaX :
    bondReflParityInvariant bondReflPosSigmaXLoop = (1, 1) :=
  Prod.ext (negParityCount_sigmaX_unitBloch_one (constBlochLoop_apply sigmaX 1))
    (negParityCount_sigmaX_unitBloch_one (constBlochLoop_apply sigmaX (-1)))

theorem bondReflParityInvariant_negSigmaX :
    bondReflParityInvariant bondReflNegSigmaXLoop = (0, 0) :=
  Prod.ext (negParityCount_sigmaX_unitBloch_zero (constBlochLoop_apply (-sigmaX) 1))
    (negParityCount_sigmaX_unitBloch_zero (constBlochLoop_apply (-sigmaX) (-1)))

theorem bondReflParityInvariant_posR1 :
    bondReflParityInvariant bondReflPosR1Loop = (1, 0) :=
  Prod.ext (negParityCount_sigmaX_unitBloch_one (windingMatrix_at_one 1))
    (negParityCount_sigmaX_unitBloch_zero (by
      change windingMatrix 1 (-1) = -sigmaX; simp [windingMatrix_at_neg_one]))

theorem bondReflParityInvariant_negR1 :
    bondReflParityInvariant bondReflNegR1Loop = (0, 1) :=
  Prod.ext
    (negParityCount_sigmaX_unitBloch_zero (by
      change -windingMatrix 1 1 = -sigmaX; rw [windingMatrix_at_one]))
    (negParityCount_sigmaX_unitBloch_one (by
      change -windingMatrix 1 (-1) = sigmaX; simp [windingMatrix_at_neg_one]))

/-- **Realizability of all 4 parity pairs for bond reflection `B`** (`main.tex:953–954`):
`{±σ_x, ±R_1}` realizes every pair `(a, b) ∈ {0, 1} × {0, 1}` as `(N_-(0), N_-(π))`. -/
theorem bondReflParityInvariant_realizes_four_pairs (p : ℕ × ℕ) (hp1 : p.1 ≤ 1) (hp2 : p.2 ≤ 1) :
    ∃ H : GappedSymmLoop .bondRefl, bondReflParityInvariant H = p := by
  rcases p with ⟨a, b⟩
  dsimp only at hp1 hp2
  interval_cases a <;> interval_cases b
  · exact ⟨bondReflNegSigmaXLoop, bondReflParityInvariant_negSigmaX⟩
  · exact ⟨bondReflNegR1Loop, bondReflParityInvariant_negR1⟩
  · exact ⟨bondReflPosR1Loop, bondReflParityInvariant_posR1⟩
  · exact ⟨bondReflPosSigmaXLoop, bondReflParityInvariant_posSigmaX⟩

/-- For site reflection `S` (`R_k = G_k`), `G_1 = 1` forces `N_-(0) = 0` (`main.tex:955`). -/
theorem siteRefl_negParityCount_at_one (H : GappedSymmLoop .siteRefl) :
    negParityCount (gaugeMatrix 1) ((unitBlochLoop H).toContinuousMap 1) = 0 := by
  rw [gaugeMatrix_one]
  exact negParityCount_one_left _

private lemma commute_sigmaZ_of_siteRefl (H : GappedSymmLoop .siteRefl) :
    Commute (gaugeMatrix (-1)) (H.toContinuousMap (-1)) := by
  have h := (satisfiesSymmetry_siteRefl _).mp H.satisfies (-1)
  rw [inv_neg_one, star_gaugeMatrix, inv_neg_one, gaugeMatrix_neg_one] at h
  have hm := congrArg (· * sigmaZ) h
  rw [Matrix.mul_assoc, sigmaZ_mul_sigmaZ, Matrix.mul_one] at hm
  rw [gaugeMatrix_neg_one]
  exact hm.symm

theorem commute_sigmaZ_tracelessLoop_at_neg_one (H : GappedSymmLoop .siteRefl) :
    Commute (gaugeMatrix (-1)) ((tracelessLoop H).toContinuousMap (-1)) :=
  commute_sigmaZ_of_siteRefl (tracelessLoop H)

theorem commute_sigmaZ_unitBlochLoop_at_neg_one (H : GappedSymmLoop .siteRefl) :
    Commute (gaugeMatrix (-1)) ((unitBlochLoop H).toContinuousMap (-1)) :=
  commute_sigmaZ_of_siteRefl (unitBlochLoop H)

/-- The nontrivial parity index `N_-(π)` for site reflection `S` (`R_{-1} = G_{-1} = σ_z`)
(`main.tex:955`). -/
noncomputable def siteReflParityPi (H : GappedSymmLoop .siteRefl) : ℕ :=
  negParityCount (gaugeMatrix (-1)) ((unitBlochLoop H).toContinuousMap (-1))

theorem siteReflParityPi_le_one (H : GappedSymmLoop .siteRefl) : siteReflParityPi H ≤ 1 := by
  rw [siteReflParityPi, gaugeMatrix_neg_one]
  exact negParityCount_le_card_neg sigmaZ_mem_unitaryGroup sigmaZ_mul_sigmaZ
    (isGappedNBandHermitian_unitBlochLoop H (-1))
    (by simpa [gaugeMatrix_neg_one] using commute_sigmaZ_unitBlochLoop_at_neg_one H)

theorem siteReflParityPi_invariant {H₀ H₁ : GappedSymmLoop .siteRefl}
    (h : GappedSymmHomotopic .siteRefl H₀ H₁) :
    siteReflParityPi H₀ = siteReflParityPi H₁ :=
  negParityCount_unitBlochLoop_invariant_at h (-1) (gaugeMatrix (-1))
    (by rw [gaugeMatrix_neg_one]; exact sigmaZ_mem_unitaryGroup)
    (by rw [gaugeMatrix_neg_one, sigmaZ_mul_sigmaZ])
    commute_sigmaZ_unitBlochLoop_at_neg_one

private lemma gaugeMatrix_conj_sigmaZ (z : Circle) :
    gaugeMatrix z * sigmaZ * star (gaugeMatrix z) = sigmaZ := by
  rw [star_gaugeMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, gaugeMatrix_apply, sigmaZ_apply]

/-- Canonical `+σ_z` representative in `GappedSymmLoop .siteRefl`. -/
noncomputable def siteReflPosSigmaZLoop : GappedSymmLoop .siteRefl where
  toContinuousMap := constBlochLoop sigmaZ
  isGapped := isGappedBlochLoop_constBlochLoop.mpr isGappedHermitian_sigmaZ
  satisfies := (satisfiesSymmetry_siteRefl _).mpr fun z ↦ by
    rw [constBlochLoop_apply, constBlochLoop_apply, gaugeMatrix_conj_sigmaZ z]

/-- Canonical `-σ_z` representative in `GappedSymmLoop .siteRefl`. -/
noncomputable def siteReflNegSigmaZLoop : GappedSymmLoop .siteRefl where
  toContinuousMap := constBlochLoop (-sigmaZ)
  isGapped :=
    isGappedBlochLoop_constBlochLoop.mpr (isGappedHermitian_neg.mpr isGappedHermitian_sigmaZ)
  satisfies := (satisfiesSymmetry_siteRefl _).mpr fun z ↦ by
    rw [constBlochLoop_apply, constBlochLoop_apply, Matrix.mul_neg, Matrix.neg_mul,
      gaugeMatrix_conj_sigmaZ z]

theorem siteReflParityPi_posSigmaZ : siteReflParityPi siteReflPosSigmaZLoop = 1 := by
  have hm1 := unitBlochLoop_at_eq_of siteReflPosSigmaZLoop (-1)
    (constBlochLoop_apply sigmaZ (-1)) (by rw [sigmaZ_def, traceHalf_pauli]) norm_blochVecL2_sigmaZ
  rw [siteReflParityPi, hm1, gaugeMatrix_neg_one]
  exact negParityCount_self_of_isGappedTwoOne sigmaZ_mul_sigmaZ
    (isGappedNBandHermitian_of_isGappedHermitian_traceHalf_zero isGappedHermitian_sigmaZ
      (by rw [sigmaZ_def, traceHalf_pauli]))

theorem siteReflParityPi_negSigmaZ : siteReflParityPi siteReflNegSigmaZLoop = 0 := by
  have hm1 := unitBlochLoop_at_eq_of siteReflNegSigmaZLoop (-1)
    (constBlochLoop_apply (-sigmaZ) (-1))
    (by rw [traceHalf_neg, sigmaZ_def, traceHalf_pauli, neg_zero])
    (by rw [norm_blochVecL2_neg]; exact norm_blochVecL2_sigmaZ)
  rw [siteReflParityPi, hm1, gaugeMatrix_neg_one]
  exact negParityCount_one_right (parityRestrictedHam_neg_self_of_sq_one sigmaZ_mul_sigmaZ)

/-- **Realizability of `{0, 1}` for site reflection `S`** (`main.tex:955`): while `N_-(0) = 0` for
every loop, `N_-(π)` realizes both `1` (on `σ_z`) and `0` (on `-σ_z`). -/
theorem siteRefl_negParityCount_realizes_two_values (b : ℕ) (hb : b ≤ 1) :
    ∃ H : GappedSymmLoop .siteRefl,
      negParityCount (gaugeMatrix 1) ((unitBlochLoop H).toContinuousMap 1) = 0 ∧
        siteReflParityPi H = b := by
  interval_cases b
  · exact ⟨siteReflNegSigmaZLoop, siteRefl_negParityCount_at_one _, siteReflParityPi_negSigmaZ⟩
  · exact ⟨siteReflPosSigmaZLoop, siteRefl_negParityCount_at_one _, siteReflParityPi_posSigmaZ⟩

theorem siteRefl_two_classes_not_homotopic :
    ¬ GappedSymmHomotopic .siteRefl siteReflPosSigmaZLoop siteReflNegSigmaZLoop := by
  intro h
  have heq := siteReflParityPi_invariant h
  rw [siteReflParityPi_posSigmaZ, siteReflParityPi_negSigmaZ] at heq
  omega

end Papers.arxiv_2212_07529
