module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajendra Bhatia, Rajesh Sharma, "Extensions
   of the Schur majorisation inequalities", arXiv:2204.11299v1, https://arxiv.org/abs/2204.11299.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11299.InterlacingBounds
public import Papers.arxiv_2204_11299.SchurExtensions

/-!
# Literal `(1.9)` / `(2.9)` Disproofs, Example 1 Independence, and Joint Complex Witness

This module formalizes concrete counterexamples, independence witnesses, and intended-domain
certifications for Rajendra Bhatia and Rajesh Sharma, "Extensions of the Schur majorisation
inequalities" (`arXiv:2204.11299v1`), proved under standard Lean axioms:

1. **Index-range erratum disproofs (`th2_literal_eq1_9_disproof`, `eq2_9_literal_disproof`)**:
   explicit verification that for `A = ![![0, 0, 3], ![0, 0, 0], ![3, 0, 8]]` with `r = 1` and
   `t = 2` (1-based `r = 1`, `t = 3`, `n = 3`), all standing hypotheses (Hermiticity, monotone
   diagonal real parts `0 ≤ 0 ≤ 8`, non-diagonality of both `A` and its `{0, 2}` principal
   submatrix `P`, and strict positivity of the literal denominator `8`) hold while both literal
   printed inequalities `(1.9)` and `(2.9)` fail (`-1 > -9 / 8`).
2. **Example 1 mutual independence (`bhatiaSharma_example1_independence`)**: certifies all standing
   hypotheses on Bhatia and Sharma's `3 × 3` matrices `A` and `B`, proving that Theorem 2 `(1.9)`
   (`10 / 3`) is strictly sharper than Theorem 3 `(1.10)` (`(9 - √5) / 2`) on `A`, whereas
   Theorem 3 `(1.10)` (`-2`) is strictly sharper than Theorem 2 `(1.9)` (`-11 / 7`) on `B`.
3. **Joint non-real complex witness (`bhatiaSharma_joint_complex_witness`)**: certifies on a
   genuinely non-real `3 × 3` complex Hermitian matrix with strictly increasing diagonals that all
   hypotheses of Theorems 1, 2, and 3 hold simultaneously with strictly positive denominators and
   non-trivial eigenvalue bounds.

## Source correspondence

`main.tex`:
- ,  (literal eq. `(1.9)` for `t > r + 1`): `th2_literal_eq1_9_disproof`.
-  (literal eq. `(2.9)` for `t > r + 1`): `eq2_9_literal_disproof`.
- Example 1 (lines 178–197): `bhatiaSharma_example1_independence`.
-/

public section

namespace Papers.arxiv_2204_11299

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

section ErrataDisproofsAndExamples

private lemma complex_norm_add_mul_I (a b c : ℝ) (hc : 0 ≤ c) (hsq : a ^ 2 + b ^ 2 = c ^ 2) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ = c := by
  rw [← Real.sqrt_sq hc, ← hsq, Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  ring

private lemma sum_re_le_three_mul_maxEigenvalue {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : A.IsHermitian) :
    (∑ i : Fin 3, ∑ j : Fin 3, RCLike.re (A i j)) ≤ 3 * hA.maxEigenvalue := by
  set x : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℂ))
  have hx : ∀ i : Fin 3, x i = 1 := fun _ ↦ rfl
  have hnorm : ‖x‖ ^ 2 = 3 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, hx, norm_one, one_pow]
    norm_num
  have hinner : RCLike.re ⟪x, A.toEuclideanLin x⟫_ℂ =
      ∑ i : Fin 3, ∑ j : Fin 3, RCLike.re (A i j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply]
    have hx' : x.ofLp = fun _ : Fin 3 ↦ (1 : ℂ) := rfl
    simp only [dotProduct, mulVec, Pi.star_apply, Fin.sum_univ_three, hx', star_one,
      mul_one, map_add]
  have hquad := hA.re_inner_le_maxEigenvalue_mul_norm_sq x
  rw [hnorm, hinner] at hquad
  linarith

private lemma counterexample_literal_inf_eq :
    let A : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![(0 : ℂ), 0, 3], ![0, 0, 0], ![3, 0, 8]]
    let S : Finset (Fin 3) := Finset.univ.filter fun s : Fin 3 ↦ s.1 < 1 + 1
    (principalPrefixIndexSet 1 (2 : Fin 3)).inf' (principalPrefixIndexSet_nonempty 1 2)
      (fun i ↦ RCLike.re (A i i) - ∑ s ∈ S.erase i, ‖A i s‖) = 0 := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![(0 : ℂ), 0, 3], ![0, 0, 0], ![3, 0, 8]]
  set S : Finset (Fin 3) := Finset.univ.filter fun s : Fin 3 ↦ s.1 < 1 + 1
  have h0 : RCLike.re (A 0 0) - ∑ s ∈ S.erase 0, ‖A 0 s‖ = 0 := by
    have hS0 : S.erase 0 = {1} := by decide
    rw [hS0, Finset.sum_singleton]
    simp [A]
  have h2 : RCLike.re (A 2 2) - ∑ s ∈ S.erase 2, ‖A 2 s‖ = 5 := by
    have hS2 : S.erase 2 = {0, 1} := by decide
    rw [hS2, Finset.sum_pair (by decide)]
    simp [A]
    norm_num
  refine le_antisymm ?_ ?_
  · exact (Finset.inf'_le _ (by decide : (0 : Fin 3) ∈ principalPrefixIndexSet 1 2)).trans_eq h0
  · refine Finset.le_inf' (principalPrefixIndexSet_nonempty 1 2) _ fun i hi ↦ ?_
    fin_cases i
    · exact h0.ge
    · exfalso; revert hi; decide
    · change 0 ≤ RCLike.re (A 2 2) - ∑ s ∈ S.erase 2, ‖A 2 s‖
      rw [h2]; norm_num

/-- Concrete counterexample refuting the literal printed `(1.9)` inequality when `r < t.1`
(1-based `t > r + 1`): on `A = ![![0, 0, 3], ![0, 0, 0], ![3, 0, 8]]` with `r = 1` and `t = 2`,
all standing hypotheses hold and the literal denominator equals `8 > 0`, yet
`λ₀(A) ≥ -1 > -9 / 8`. -/
theorem th2_literal_eq1_9_disproof :
    (let A : Matrix (Fin 3) (Fin 3) ℂ :=
       Matrix.of ![![(0 : ℂ), 0, 3], ![0, 0, 0], ![3, 0, 8]]
     let r : ℕ := 1
     let t : Fin 3 := 2
     let S : Finset (Fin 3) := Finset.univ.filter fun s : Fin 3 ↦ s.1 < r + 1
     ∃ hA : A.IsHermitian,
       Monotone (fun i ↦ RCLike.re (A i i)) ∧
       (∃ i j, i ≠ j ∧ A i j ≠ 0) ∧
       (1 ≤ r ∧ r ≤ 3 - 1 ∧ r < t.1) ∧
       0 < RCLike.re (A t t) -
         (principalPrefixIndexSet r t).inf' (principalPrefixIndexSet_nonempty r t)
           (fun i ↦ RCLike.re (A i i) - ∑ s ∈ S.erase i, ‖A i s‖) ∧
       ¬ (∑ i : Fin r, hA.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩ ≤
         ∑ i : Fin r, RCLike.re (A ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) -
           (∑ s : Fin r, ‖A t ⟨s.1, by omega⟩‖ ^ 2) /
             (RCLike.re (A t t) -
               (principalPrefixIndexSet r t).inf' (principalPrefixIndexSet_nonempty r t)
                 (fun i ↦ RCLike.re (A i i) - ∑ s ∈ S.erase i, ‖A i s‖)))) := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![(0 : ℂ), 0, 3], ![0, 0, 0], ![3, 0, 8]]
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hmono : Monotone (fun i ↦ RCLike.re (A i i)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
  have hnd : ∃ i j, i ≠ j ∧ A i j ≠ 0 := ⟨0, 2, by decide, by norm_num [A]⟩
  have hpsd : (A - (-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).PosSemidef := by
    have hM : A - (-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
        Matrix.of ![![(1 : ℂ), 0, 3], ![0, 1, 0], ![3, 0, 9]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num
    have hher : (A - (-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).IsHermitian := by
      rw [hM]; ext i j; fin_cases i <;> fin_cases j <;> simp
    refine PosSemidef.of_dotProduct_mulVec_nonneg hher fun x ↦ ?_
    have hx : star x ⬝ᵥ (A - (-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ x =
        ((‖x 0 + 3 * x 2‖ ^ 2 + ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
      have hconj1 : ((‖x 0 + 3 * x 2‖ ^ 2 : ℝ) : ℂ) =
          (star (x 0) + 3 * star (x 2)) * (x 0 + 3 * x 2) := by
        rw [Complex.ofReal_pow, ← Complex.conj_mul']
        simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofNat]
      have hconj2 : ((‖x 1‖ ^ 2 : ℝ) : ℂ) = star (x 1) * x 1 := by
        rw [Complex.ofReal_pow, ← Complex.conj_mul']; rfl
      rw [hM, Complex.ofReal_add, hconj1, hconj2]
      simp only [dotProduct, mulVec, Pi.star_apply, Fin.sum_univ_three, of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      ring
    rw [hx, RCLike.le_iff_re_im]
    simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.zero_re, Complex.zero_im,
      Complex.ofReal_re, Complex.ofReal_im, and_true]
    positivity
  have hge : (-1 : ℝ) ≤ hA.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
    have hle : (-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ≤ A :=
      sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr hpsd)
    have hspec := (hA.smul_one_le_iff_le_spectrum (-1)).mp hle
    have hmem : hA.minEigenvalue ∈ spectrum ℝ A := by
      rw [hA.spectrum_real_eq_range_eigenvalues]
      exact hA.isLeast_range_eigenvalues_minEigenvalue.1
    simpa only [IsHermitian.minEigenvalue_def] using hspec _ hmem
  have hinf := counterexample_literal_inf_eq
  dsimp only at hinf
  have hnum : ∑ s : Fin 1, ‖A 2 ⟨s.1, by omega⟩‖ ^ 2 = 9 := by
    simp [A]; norm_num
  have hdiag : ∑ i : Fin 1, RCLike.re (A ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) = 0 := by
    simp [A]
  have hatt : RCLike.re (A 2 2) = 8 := by simp [A]
  refine ⟨hA, hmono, hnd, by decide, ?_, ?_⟩
  · rw [hatt, hinf]; norm_num
  · rw [hdiag, hnum, hatt, hinf, Fin.sum_univ_one]
    intro hle
    have hval : (-1 : ℝ) ≤ 0 - 9 / (8 - 0) :=
      (le_trans hge (le_of_eq (congrArg hA.eigenvaluesInc (Fin.ext rfl)))).trans hle
    norm_num at hval

/-- Concrete counterexample refuting the literal printed `(2.9)` inequality when `r < t.1`
(1-based `t > r + 1`): on the same matrix `A` as `th2_literal_eq1_9_disproof` and its `{0, 2}`
principal submatrix `P`, all standing hypotheses hold (including non-diagonality of `P` and strict
positivity of the literal denominator `8`), yet `λ₀(P) = -1 > -9 / 8`. -/
theorem eq2_9_literal_disproof :
    (let A : Matrix (Fin 3) (Fin 3) ℂ :=
       Matrix.of ![![(0 : ℂ), 0, 3], ![0, 0, 0], ![3, 0, 8]]
     let r : ℕ := 1
     let t : Fin 3 := 2
     let P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
       A.submatrix (principalPrefixInsertEmbed t (by omega))
         (principalPrefixInsertEmbed t (by omega))
     let S : Finset (Fin 3) := Finset.univ.filter fun s : Fin 3 ↦ s.1 < r + 1
     ∃ (hA : A.IsHermitian) (hP : P.IsHermitian),
       Monotone (fun i ↦ RCLike.re (A i i)) ∧
       (∃ i j, i ≠ j ∧ A i j ≠ 0) ∧
       (∃ i j, i ≠ j ∧ P i j ≠ 0) ∧
       (1 ≤ r ∧ r ≤ 3 - 1 ∧ r < t.1) ∧
       0 < RCLike.re (A t t) -
         (principalPrefixIndexSet r t).inf' (principalPrefixIndexSet_nonempty r t)
           (fun i ↦ RCLike.re (A i i) - ∑ s ∈ S.erase i, ‖A i s‖) ∧
       ¬ (∑ i : Fin r, hP.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩ ≤
         ∑ i : Fin r, RCLike.re (A ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) -
           (∑ s : Fin r, ‖A t ⟨s.1, by omega⟩‖ ^ 2) /
             (RCLike.re (A t t) -
               (principalPrefixIndexSet r t).inf' (principalPrefixIndexSet_nonempty r t)
                 (fun i ↦ RCLike.re (A i i) - ∑ s ∈ S.erase i, ‖A i s‖)))) := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![(0 : ℂ), 0, 3], ![0, 0, 0], ![3, 0, 8]]
  set f := principalPrefixInsertEmbed (r := 1) (2 : Fin 3) (by decide)
  have hf0 : f 0 = 0 := rfl
  have hf1 : f 1 = 2 := rfl
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hP : (A.submatrix f f).IsHermitian := hA.submatrix f
  have hmono : Monotone (fun i ↦ RCLike.re (A i i)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
  have hndA : ∃ i j, i ≠ j ∧ A i j ≠ 0 := ⟨0, 2, by decide, by norm_num [A]⟩
  have hndP : ∃ i j, i ≠ j ∧ (A.submatrix f f) i j ≠ 0 :=
    ⟨0, 1, by decide, by simp [submatrix_apply, hf0, hf1, A]⟩
  have htr : RCLike.re (A.submatrix f f).trace = 8 := by
    simp [trace_fin_two, submatrix_apply, hf0, hf1, A]
  have hdet : RCLike.re (A.submatrix f f).det = -9 := by
    simp [det_fin_two, submatrix_apply, hf0, hf1, A]
    norm_num
  have hdisc : (RCLike.re (A.submatrix f f).trace) ^ 2 - 4 * RCLike.re (A.submatrix f f).det =
      10 ^ 2 := by
    rw [htr, hdet]; norm_num
  have hmin : hP.minEigenvalue = -1 := by
    rw [hP.minEigenvalue_fin_two, hdisc, Real.sqrt_sq (by norm_num), htr]; norm_num
  have hinf := counterexample_literal_inf_eq
  dsimp only at hinf
  have hnum : ∑ s : Fin 1, ‖A 2 ⟨s.1, by omega⟩‖ ^ 2 = 9 := by simp [A]; norm_num
  have hdiag : ∑ i : Fin 1, RCLike.re (A ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) = 0 := by simp [A]
  have hatt : RCLike.re (A 2 2) = 8 := by simp [A]
  refine ⟨hA, hP, hmono, hndA, hndP, by decide, ?_, ?_⟩
  · rw [hatt, hinf]; norm_num
  · rw [Fin.sum_univ_one, hdiag, hnum, hatt, hinf]
    intro hle
    have hle' : hP.minEigenvalue ≤ 0 - 9 / (8 - 0) := by
      rw [IsHermitian.minEigenvalue_def]
      exact (le_of_eq (congrArg hP.eigenvaluesInc (Fin.ext rfl))).trans hle
    linarith [hmin, hle']

/-- Mutual independence of the Gershgorin-based (`(1.9)`) and `2 × 2`-interlacing (`(1.10)`)
bounds on prefixes (Example 1): both `A` and `B` satisfy all standing hypotheses (Hermiticity,
monotone diagonal real parts, non-diagonality, and strictly positive denominators); on `A`,
`(1.9)` yields `10 / 3 < (9 - √5) / 2`; on `B`, `(1.10)` at `k = 1` yields `-2 < -11 / 7`. -/
theorem bhatiaSharma_example1_independence :
    (let A : Matrix (Fin 3) (Fin 3) ℂ :=
       Matrix.of ![![(2 : ℂ), 1, 1], ![1, 2, 1], ![1, 1, 3]]
     let B : Matrix (Fin 3) (Fin 3) ℂ :=
       Matrix.of ![![(1 : ℂ), 2, 3], ![2, 1, 4], ![3, 4, 1]]
     ∃ (hA : A.IsHermitian) (hB : B.IsHermitian),
       Monotone (fun i ↦ RCLike.re (A i i)) ∧
       (∃ i j, i ≠ j ∧ A i j ≠ 0) ∧
       0 < RCLike.re (A 2 2) -
         (principalPrefixIndexSet 2 (2 : Fin 3)).inf' (principalPrefixIndexSet_nonempty 2 2)
           (fun i ↦ RCLike.re (A i i) -
             ∑ s ∈ (principalPrefixIndexSet 2 (2 : Fin 3)).erase i, ‖A i s‖) ∧
       Monotone (fun i ↦ RCLike.re (B i i)) ∧
       (∃ i j, i ≠ j ∧ B i j ≠ 0) ∧
       0 < RCLike.re (B 2 2) -
         (principalPrefixIndexSet 2 (2 : Fin 3)).inf' (principalPrefixIndexSet_nonempty 2 2)
           (fun i ↦ RCLike.re (B i i) -
             ∑ s ∈ (principalPrefixIndexSet 2 (2 : Fin 3)).erase i, ‖B i s‖) ∧
       (∑ i : Fin 2, RCLike.re (A ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) -
         (∑ s : Fin 2, ‖A 2 ⟨s.1, by omega⟩‖ ^ 2) /
           (RCLike.re (A 2 2) -
             (principalPrefixIndexSet 2 (2 : Fin 3)).inf' (principalPrefixIndexSet_nonempty 2 2)
               (fun i ↦ RCLike.re (A i i) -
                 ∑ s ∈ (principalPrefixIndexSet 2 (2 : Fin 3)).erase i, ‖A i s‖)) = 10 / 3) ∧
       (∀ k : Fin 3, k.1 < 2 →
         ∑ i : Fin 2, RCLike.re (A ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) -
           (Real.sqrt ((RCLike.re (A 2 2) - RCLike.re (A k k)) ^ 2 + 4 * ‖A 2 k‖ ^ 2) -
             (RCLike.re (A 2 2) - RCLike.re (A k k))) / 2 = (9 - Real.sqrt 5) / 2) ∧
       (10 / 3 : ℝ) < (9 - Real.sqrt 5) / 2 ∧
       (∑ i : Fin 2, hA.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩) < 10 / 3 ∧
       (∑ i : Fin 2, RCLike.re (B ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) -
         (∑ s : Fin 2, ‖B 2 ⟨s.1, by omega⟩‖ ^ 2) /
           (RCLike.re (B 2 2) -
             (principalPrefixIndexSet 2 (2 : Fin 3)).inf' (principalPrefixIndexSet_nonempty 2 2)
               (fun i ↦ RCLike.re (B i i) -
                 ∑ s ∈ (principalPrefixIndexSet 2 (2 : Fin 3)).erase i, ‖B i s‖)) = -11 / 7) ∧
       (∑ i : Fin 2, RCLike.re (B ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) -
         (Real.sqrt ((RCLike.re (B 2 2) - RCLike.re (B 1 1)) ^ 2 + 4 * ‖B 2 1‖ ^ 2) -
           (RCLike.re (B 2 2) - RCLike.re (B 1 1))) / 2 = -2) ∧
       (-2 : ℝ) < -11 / 7 ∧
       (∑ i : Fin 2, hB.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩) ≤ -2 ∧
       (∑ i : Fin 2, hB.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩) < -11 / 7) := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![(2 : ℂ), 1, 1], ![1, 2, 1], ![1, 1, 3]]
  set B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![(1 : ℂ), 2, 3], ![2, 1, 4], ![3, 4, 1]]
  have hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hmonoA : Monotone (fun i ↦ RCLike.re (A i i)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢ <;> norm_num
  have hmonoB : Monotone (fun i ↦ RCLike.re (B i i)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [B] at hij ⊢
  have hndA : ∃ i j, i ≠ j ∧ A i j ≠ 0 := ⟨0, 1, by decide, by norm_num [A]⟩
  have hndB : ∃ i j, i ≠ j ∧ B i j ≠ 0 := ⟨0, 1, by decide, by norm_num [B]⟩
  have hinfA : (principalPrefixIndexSet 2 (2 : Fin 3)).inf' (principalPrefixIndexSet_nonempty 2 2)
      (fun i ↦ RCLike.re (A i i) -
        ∑ s ∈ (principalPrefixIndexSet 2 (2 : Fin 3)).erase i, ‖A i s‖) = 0 := by
    have h0 : RCLike.re (A 0 0) -
        ∑ s ∈ (principalPrefixIndexSet 2 (2 : Fin 3)).erase 0, ‖A 0 s‖ = 0 := by
      have he : (principalPrefixIndexSet 2 (2 : Fin 3)).erase 0 = {1, 2} := by decide
      rw [he, Finset.sum_pair (by decide)]; simp [A]; norm_num
    have h1 : RCLike.re (A 1 1) -
        ∑ s ∈ (principalPrefixIndexSet 2 (2 : Fin 3)).erase 1, ‖A 1 s‖ = 0 := by
      have he : (principalPrefixIndexSet 2 (2 : Fin 3)).erase 1 = {0, 2} := by decide
      rw [he, Finset.sum_pair (by decide)]; simp [A]; norm_num
    have h2 : RCLike.re (A 2 2) -
        ∑ s ∈ (principalPrefixIndexSet 2 (2 : Fin 3)).erase 2, ‖A 2 s‖ = 1 := by
      have he : (principalPrefixIndexSet 2 (2 : Fin 3)).erase 2 = {0, 1} := by decide
      rw [he, Finset.sum_pair (by decide)]; simp [A]; norm_num
    refine le_antisymm ((Finset.inf'_le _ (by decide : (0 : Fin 3) ∈ _)).trans_eq h0)
      (Finset.le_inf' (principalPrefixIndexSet_nonempty 2 2) _ fun i _ ↦ ?_)
    fin_cases i
    · exact h0.ge
    · exact h1.ge
    · change 0 ≤ RCLike.re (A 2 2) -
        ∑ s ∈ (principalPrefixIndexSet 2 (2 : Fin 3)).erase 2, ‖A 2 s‖
      rw [h2]; norm_num
  have hdenomA : 0 < RCLike.re (A 2 2) -
      (principalPrefixIndexSet 2 (2 : Fin 3)).inf' (principalPrefixIndexSet_nonempty 2 2)
        (fun i ↦ RCLike.re (A i i) -
          ∑ s ∈ (principalPrefixIndexSet 2 (2 : Fin 3)).erase i, ‖A i s‖) := by
    rw [hinfA]; simp [A]
  have hA_g :
      ∑ i : Fin 2, RCLike.re (A ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) -
        (∑ s : Fin 2, ‖A 2 ⟨s.1, by omega⟩‖ ^ 2) /
          (RCLike.re (A 2 2) -
            (principalPrefixIndexSet 2 (2 : Fin 3)).inf' (principalPrefixIndexSet_nonempty 2 2)
              (fun i ↦ RCLike.re (A i i) -
                ∑ s ∈ (principalPrefixIndexSet 2 (2 : Fin 3)).erase i, ‖A i s‖)) = 10 / 3 := by
    rw [hinfA]
    simp [A, Fin.sum_univ_two]
    norm_num
  have hA_i : ∀ k : Fin 3, k.1 < 2 →
      ∑ i : Fin 2, RCLike.re (A ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) -
        (Real.sqrt ((RCLike.re (A 2 2) - RCLike.re (A k k)) ^ 2 + 4 * ‖A 2 k‖ ^ 2) -
          (RCLike.re (A 2 2) - RCLike.re (A k k))) / 2 = (9 - Real.sqrt 5) / 2 := fun k hk ↦ by
    fin_cases k <;> dsimp at hk ⊢
    · simp [A, Fin.sum_univ_two]; norm_num; ring
    · simp [A, Fin.sum_univ_two]; norm_num; ring
    · exfalso; omega
  have hsepA : (10 / 3 : ℝ) < (9 - Real.sqrt 5) / 2 := by
    have hsq : Real.sqrt 5 < 7 / 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith
  have hA_strict :
      (∑ i : Fin 2, hA.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩) < 10 / 3 := by
    have hsum := sum_re_le_three_mul_maxEigenvalue hA
    have hentries : (∑ i : Fin 3, ∑ j : Fin 3, RCLike.re (A i j)) = 13 := by
      simp [A, Fin.sum_univ_three]; norm_num
    have hlam := maxEigenvalue_eq_re_trace_sub_sum_eigenvaluesInc_init hA
    have htr : RCLike.re A.trace = 7 := by simp [A, trace, Fin.sum_univ_three]; norm_num
    rw [hentries] at hsum
    rw [htr] at hlam
    linarith
  have hinfB : (principalPrefixIndexSet 2 (2 : Fin 3)).inf' (principalPrefixIndexSet_nonempty 2 2)
      (fun i ↦ RCLike.re (B i i) -
        ∑ s ∈ (principalPrefixIndexSet 2 (2 : Fin 3)).erase i, ‖B i s‖) = -6 := by
    have h0 : RCLike.re (B 0 0) -
        ∑ s ∈ (principalPrefixIndexSet 2 (2 : Fin 3)).erase 0, ‖B 0 s‖ = -4 := by
      have he : (principalPrefixIndexSet 2 (2 : Fin 3)).erase 0 = {1, 2} := by decide
      rw [he, Finset.sum_pair (by decide)]; simp [B]; norm_num
    have h1 : RCLike.re (B 1 1) -
        ∑ s ∈ (principalPrefixIndexSet 2 (2 : Fin 3)).erase 1, ‖B 1 s‖ = -5 := by
      have he : (principalPrefixIndexSet 2 (2 : Fin 3)).erase 1 = {0, 2} := by decide
      rw [he, Finset.sum_pair (by decide)]; simp [B]; norm_num
    have h2 : RCLike.re (B 2 2) -
        ∑ s ∈ (principalPrefixIndexSet 2 (2 : Fin 3)).erase 2, ‖B 2 s‖ = -6 := by
      have he : (principalPrefixIndexSet 2 (2 : Fin 3)).erase 2 = {0, 1} := by decide
      rw [he, Finset.sum_pair (by decide)]; simp [B]; norm_num
    refine le_antisymm ((Finset.inf'_le _ (by decide : (2 : Fin 3) ∈ _)).trans_eq h2)
      (Finset.le_inf' (principalPrefixIndexSet_nonempty 2 2) _ fun i _ ↦ ?_)
    fin_cases i
    · change -6 ≤ RCLike.re (B 0 0) -
        ∑ s ∈ (principalPrefixIndexSet 2 (2 : Fin 3)).erase 0, ‖B 0 s‖
      rw [h0]; norm_num
    · change -6 ≤ RCLike.re (B 1 1) -
        ∑ s ∈ (principalPrefixIndexSet 2 (2 : Fin 3)).erase 1, ‖B 1 s‖
      rw [h1]; norm_num
    · exact h2.ge
  have hdenomB : 0 < RCLike.re (B 2 2) -
      (principalPrefixIndexSet 2 (2 : Fin 3)).inf' (principalPrefixIndexSet_nonempty 2 2)
        (fun i ↦ RCLike.re (B i i) -
          ∑ s ∈ (principalPrefixIndexSet 2 (2 : Fin 3)).erase i, ‖B i s‖) := by
    rw [hinfB]; simp [B]; norm_num
  have hB_g :
      ∑ i : Fin 2, RCLike.re (B ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) -
        (∑ s : Fin 2, ‖B 2 ⟨s.1, by omega⟩‖ ^ 2) /
          (RCLike.re (B 2 2) -
            (principalPrefixIndexSet 2 (2 : Fin 3)).inf' (principalPrefixIndexSet_nonempty 2 2)
              (fun i ↦ RCLike.re (B i i) -
                ∑ s ∈ (principalPrefixIndexSet 2 (2 : Fin 3)).erase i, ‖B i s‖)) = -11 / 7 := by
    rw [hinfB]
    simp [B, Fin.sum_univ_two]
    norm_num
  have hB_i :
      ∑ i : Fin 2, RCLike.re (B ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) -
        (Real.sqrt ((RCLike.re (B 2 2) - RCLike.re (B 1 1)) ^ 2 + 4 * ‖B 2 1‖ ^ 2) -
          (RCLike.re (B 2 2) - RCLike.re (B 1 1))) / 2 = -2 := by
    have hb11 : RCLike.re (B 1 1) = 1 := by simp [B]
    have hb22 : RCLike.re (B 2 2) = 1 := by simp [B]
    have hn21 : ‖B 2 1‖ = 4 := by simp [B]
    have hdiag2 : ∑ i : Fin 2, RCLike.re (B ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) = 2 := by
      simp [B, Fin.sum_univ_two]; norm_num
    rw [hdiag2, hb22, hb11, hn21]
    rw [show ((1 - 1 : ℝ) ^ 2 + 4 * 4 ^ 2) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hB_le :
      (∑ i : Fin 2, hB.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩) ≤ -2 :=
    (sum_eigenvaluesInc_prefix_le_sub_half_sqrt_diff hB 2 1 2
      (by decide) (by decide)).trans_eq hB_i
  exact ⟨hA, hB, hmonoA, hndA, hdenomA, hmonoB, hndB, hdenomB, hA_g, hA_i, hsepA, hA_strict,
    hB_g, hB_i, by norm_num, hB_le, lt_of_le_of_lt hB_le (by norm_num)⟩

/-- Joint intended-domain complex non-vacuity witness: on a genuinely non-real `3 × 3` complex
Hermitian matrix `C` with strictly increasing diagonals `1 < 2 < 4`, all hypotheses of Theorems 1,
2, and 3 hold simultaneously with strictly positive denominators and non-trivial numerical
bounds. -/
theorem bhatiaSharma_joint_complex_witness :
    (let C : Matrix (Fin 3) (Fin 3) ℂ :=
       Matrix.of ![![(1 : ℂ), 3 + 4 * Complex.I, 2 * Complex.I],
                   ![3 - 4 * Complex.I, 2, 1],
                   ![-2 * Complex.I, 1, 4]]
     ∃ hC : C.IsHermitian,
       Monotone (fun i ↦ RCLike.re (C i i)) ∧
       (∃ i j, i ≠ j ∧ C i j ≠ 0) ∧
       C 0 1 ∉ Set.range ((↑) : ℝ → ℂ) ∧
       (0 < Finset.univ.sup' Finset.univ_nonempty
            (fun i ↦ RCLike.re (C i i) + C.offDiagRowSum i) - RCLike.re (C 0 0) ∧
        0 < RCLike.re (C 2 2) -
            Finset.univ.inf' Finset.univ_nonempty (fun i ↦ RCLike.re (C i i) - C.offDiagRowSum i) ∧
        hC.minEigenvalue ≤ -22 / 7 ∧
        (9 / 2 : ℝ) ≤ hC.maxEigenvalue) ∧
       0 < RCLike.re (C 2 2) -
         (principalPrefixIndexSet 1 (2 : Fin 3)).inf' (principalPrefixIndexSet_nonempty 1 2)
           (fun i ↦ RCLike.re (C i i) -
             ∑ s ∈ (principalPrefixIndexSet 1 (2 : Fin 3)).erase i, ‖C i s‖) ∧
       hC.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤ 1 / 5 ∧
       hC.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤ 0) := by
  dsimp only
  set C : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![(1 : ℂ), 3 + 4 * Complex.I, 2 * Complex.I],
                ![3 - 4 * Complex.I, 2, 1],
                ![-2 * Complex.I, 1, 4]]
  have hC : C.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C]; ring
  have hmono : Monotone (fun i ↦ RCLike.re (C i i)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [C] at hij ⊢; norm_num
  have hnd : ∃ i j, i ≠ j ∧ C i j ≠ 0 :=
    ⟨0, 1, by decide, fun h ↦ by
      have him := congrArg Complex.im h
      simp [C] at him⟩
  have hnonreal : C 0 1 ∉ Set.range ((↑) : ℝ → ℂ) := by
    rintro ⟨r, hr⟩
    have him := congrArg Complex.im hr
    simp [C] at him
  have hn01 : ‖C 0 1‖ = 5 := by
    simpa [C] using complex_norm_add_mul_I 3 4 5 (by norm_num) (by norm_num)
  have hn10 : ‖C 1 0‖ = 5 := by
    simpa [C, sub_eq_add_neg, neg_mul] using
      complex_norm_add_mul_I 3 (-4) 5 (by norm_num) (by norm_num)
  have hn02 : ‖C 0 2‖ = 2 := by simp [C]
  have hn20 : ‖C 2 0‖ = 2 := by simp [C]
  have hn12 : ‖C 1 2‖ = 1 := by simp [C]
  have hn21 : ‖C 2 1‖ = 1 := by simp [C]
  have hc00 : RCLike.re (C 0 0) = 1 := by simp [C]
  have hc11 : RCLike.re (C 1 1) = 2 := by simp [C]
  have hc22 : RCLike.re (C 2 2) = 4 := by simp [C]
  have hr0 : C.offDiagRowSum 0 = 7 := by
    rw [offDiagRowSum_def, show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
      Finset.sum_pair (by decide), hn01, hn02]
    norm_num
  have hr1 : C.offDiagRowSum 1 = 6 := by
    rw [offDiagRowSum_def, show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
      Finset.sum_pair (by decide), hn10, hn12]
    norm_num
  have hr2 : C.offDiagRowSum 2 = 3 := by
    rw [offDiagRowSum_def, show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide,
      Finset.sum_pair (by decide), hn20, hn21]
    norm_num
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ RCLike.re (C i i) + C.offDiagRowSum i) = 8 := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
    · fin_cases i
      · change RCLike.re (C 0 0) + C.offDiagRowSum 0 ≤ 8; rw [hc00, hr0]; norm_num
      · change RCLike.re (C 1 1) + C.offDiagRowSum 1 ≤ 8; rw [hc11, hr1]; norm_num
      · change RCLike.re (C 2 2) + C.offDiagRowSum 2 ≤ 8; rw [hc22, hr2]; norm_num
    · have h08 : (8 : ℝ) ≤ RCLike.re (C 0 0) + C.offDiagRowSum 0 := by
        rw [hc00, hr0]; norm_num
      exact h08.trans (Finset.le_sup' (fun i ↦ RCLike.re (C i i) + C.offDiagRowSum i)
        (Finset.mem_univ (0 : Fin 3)))
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ RCLike.re (C i i) - C.offDiagRowSum i) = -6 := by
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
    · have h06 : RCLike.re (C 0 0) - C.offDiagRowSum 0 = -6 := by
        rw [hc00, hr0]; norm_num
      exact (Finset.inf'_le (fun i ↦ RCLike.re (C i i) - C.offDiagRowSum i)
        (Finset.mem_univ (0 : Fin 3))).trans_eq h06
    · fin_cases i
      · change -6 ≤ RCLike.re (C 0 0) - C.offDiagRowSum 0; rw [hc00, hr0]; norm_num
      · change -6 ≤ RCLike.re (C 1 1) - C.offDiagRowSum 1; rw [hc11, hr1]; norm_num
      · change -6 ≤ RCLike.re (C 2 2) - C.offDiagRowSum 2; rw [hc22, hr2]; norm_num
  have hq0 : C.offDiagSqSum 0 = 29 := by
    rw [offDiagSqSum_def, show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
      Finset.sum_pair (by decide), hn01, hn02]
    norm_num
  have hq2 : C.offDiagSqSum 2 = 5 := by
    rw [offDiagSqSum_def, show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide,
      Finset.sum_pair (by decide), hn20, hn21]
    norm_num
  have hth1 := schur_extreme_eigenvalues hC hmono hnd
  have h2_eq : (⟨3 - 1, Nat.sub_lt (NeZero.pos 3) zero_lt_one⟩ : Fin 3) = 2 := rfl
  have hmin_le : hC.minEigenvalue ≤ -22 / 7 := by
    have h := hth1.1
    rw [hsup, hc00, hq0] at h
    linarith
  have hmax_ge : (9 / 2 : ℝ) ≤ hC.maxEigenvalue := by
    have h := hth1.2
    rw [h2_eq, hc22, hinf, hq2] at h
    linarith
  have hinf12 : (principalPrefixIndexSet 1 (2 : Fin 3)).inf' (principalPrefixIndexSet_nonempty 1 2)
      (fun i ↦ RCLike.re (C i i) -
        ∑ s ∈ (principalPrefixIndexSet 1 (2 : Fin 3)).erase i, ‖C i s‖) = -1 := by
    have h0 : RCLike.re (C 0 0) -
        ∑ s ∈ (principalPrefixIndexSet 1 (2 : Fin 3)).erase 0, ‖C 0 s‖ = -1 := by
      have he : (principalPrefixIndexSet 1 (2 : Fin 3)).erase 0 = {2} := by decide
      rw [he, Finset.sum_singleton, hc00, hn02]; norm_num
    have h2 : RCLike.re (C 2 2) -
        ∑ s ∈ (principalPrefixIndexSet 1 (2 : Fin 3)).erase 2, ‖C 2 s‖ = 2 := by
      have he : (principalPrefixIndexSet 1 (2 : Fin 3)).erase 2 = {0} := by decide
      rw [he, Finset.sum_singleton, hc22, hn20]; norm_num
    refine le_antisymm ((Finset.inf'_le _ (by decide : (0 : Fin 3) ∈ _)).trans_eq h0)
      (Finset.le_inf' (principalPrefixIndexSet_nonempty 1 2) _ fun i hi ↦ ?_)
    fin_cases i
    · exact h0.ge
    · exfalso; revert hi; decide
    · change -1 ≤ RCLike.re (C 2 2) -
        ∑ s ∈ (principalPrefixIndexSet 1 (2 : Fin 3)).erase 2, ‖C 2 s‖
      rw [h2]; norm_num
  have hth2 := sum_eigenvaluesInc_prefix_le_sub_offDiagSqSum_div hC 1 2 (by decide)
  have hth2' : hC.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤ 1 / 5 := by
    have hnum : ∑ s : Fin 1, ‖C 2 ⟨s.1, by omega⟩‖ ^ 2 = 4 := by
      rw [Fin.sum_univ_one]
      have hidx : (⟨(0 : Fin 1).1, by omega⟩ : Fin 3) = 0 := rfl
      rw [hidx, hn20]
      norm_num
    have hdiag1 : ∑ i : Fin 1, RCLike.re (C ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) = 1 := by
      simp [C]
    have hlhs_eq : ∑ i : Fin 1, hC.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩ =
        hC.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
      rw [Fin.sum_univ_one]
      exact congrArg hC.eigenvaluesInc (Fin.ext rfl)
    rw [hlhs_eq, hdiag1, hnum, hc22, hinf12] at hth2
    linarith
  have hth3 := sum_eigenvaluesInc_prefix_le_sub_half_sqrt_diff hC 1 0 2 (by decide) (by decide)
  have hth3' : hC.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤ 0 := by
    have hlhs_eq : ∑ i : Fin 1, hC.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩ =
        hC.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
      rw [Fin.sum_univ_one]
      exact congrArg hC.eigenvaluesInc (Fin.ext rfl)
    have hdiag1 : ∑ i : Fin 1, RCLike.re (C ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) = 1 := by
      simp [C]
    rw [hlhs_eq, hdiag1, hc22, hc00, hn20] at hth3
    rw [show ((4 - 1 : ℝ) ^ 2 + 4 * 2 ^ 2) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hth3
    linarith
  refine ⟨hC, hmono, hnd, hnonreal, ?_, ?_, hth2', hth3'⟩
  · refine ⟨?_, ?_, hmin_le, hmax_ge⟩
    · rw [hsup, hc00]; norm_num
    · rw [hc22, hinf]; norm_num
  · rw [hc22, hinf12]; norm_num

end ErrataDisproofsAndExamples

end Papers.arxiv_2204_11299
