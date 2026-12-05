module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Reshma Sanjhira, "On the
   matrix function $_pR_q(A, B; z)$ and its fractional calculus properties", arXiv:2210.12354,
   https://arxiv.org/abs/2210.12354, DOI: https://doi.org/10.46298/cm.10205. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12354.Convergence

/-!
# Case-2 Refutations and Non-Vacuity Witnesses for Theorem 3.1(2)–(4) and Theorem 5.1 Line 349

This module provides:

1. An explicit non-vacuity witness (`nonvacuity_theorem_3_1_hypotheses`) showing that all standing
   and local hypotheses of Theorem 3.1 of Dwivedi–Sanjhira (`arXiv:2210.12354`) are jointly
   inhabited by non-scalar, non-normal, upper-triangular `Fin 2` matrices (including the
   non-diagonalizable Jordan block `Matrix.matrixGammaJordanWitness` and the non-normal shear
   `Matrix.schurExpNonNormalWitness`, for both `(p = 3, q = 1)` with
   $\sum \beta(D_j) > \sum \alpha(C_i)$ and `(p = 4, q = 1)`).
2. Explicit, standard-Lean-axioms-only refutations of Theorem 3.1 parts (2a), (2b), (3), and (4)
   (`CiM-573-Dwivedi_Sanjhira.tex` L138–L142), as well as the bundled Theorem 3.1 negation
   (`refuted_theorem_3_1`), showing that all four claims fail under all standing and local
   positive-stability hypotheses even for scalar matrices.
3. A disproof (`refuted_theorem_5_1_proof_line_349`) of the intermediate absolute-convergence claim
   at line 349 of the proof of Theorem 5.1 (`CiM-573-Dwivedi_Sanjhira.tex` L349) for general
   positive-stable `A` with $p \le q + 2$ and $|z| < 1$.

## Main declarations

* `Papers.arxiv_2210_12354.nonvacuity_theorem_3_1_hypotheses`
* `Papers.arxiv_2210_12354.refuted_theorem_3_1_2a`
* `Papers.arxiv_2210_12354.refuted_theorem_3_1_2b`
* `Papers.arxiv_2210_12354.refuted_theorem_3_1_3`
* `Papers.arxiv_2210_12354.refuted_theorem_3_1_4`
* `Papers.arxiv_2210_12354.refuted_theorem_3_1_of_nonempty`
* `Papers.arxiv_2210_12354.refuted_theorem_3_1`
* `Papers.arxiv_2210_12354.refuted_theorem_5_1_proof_line_349`

## Source correspondence

* `CiM-573-Dwivedi_Sanjhira.tex` (Section 3, Theorem 3.1(2)–(4),
  L134–L142; Section 5, proof line L349).

## Formalization Notes

See `README.md#formalization-notes` for full mathematical diagnostics of each refuted claim.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_12354

open Complex Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Scalar Matrix Helpers and Non-Vacuity Witnesses -/

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Euclidean operator norm of a scalar matrix `c • 1` on a nonempty finite index type. -/
theorem l2_opNorm_smul_one [Nonempty ι] (c : ℂ) :
    ‖c • (1 : Matrix ι ι ℂ)‖ = ‖c‖ := by
  have hdiag : c • (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ : ι ↦ c) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg c)]
    intro _
    exact le_rfl
  · exact norm_le_pi_norm (fun _ : ι ↦ c) (Classical.arbitrary ι)

private lemma isPositiveStable_smul_one_iff [Nonempty ι] {c : ℂ} :
    (c • (1 : Matrix ι ι ℂ)).IsPositiveStable ↔ 0 < c.re := by
  have hdiag : c • (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ : ι ↦ c) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.isPositiveStable_diagonal_iff]
  simp

private lemma spectrum_smul_one [Nonempty ι] (c : ℂ) :
    spectrum ℂ (c • (1 : Matrix ι ι ℂ)) = {c} := by
  ext z
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
  have hsub : z • (1 : Matrix ι ι ℂ) - c • (1 : Matrix ι ι ℂ) =
      Matrix.diagonal (fun _ : ι ↦ z - c) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsub, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, isUnit_iff_ne_zero,
    not_not, pow_eq_zero_iff Fintype.card_ne_zero, sub_eq_zero, Set.mem_singleton_iff]

private lemma spectralLowerRe_smul_one [Nonempty ι] (c : ℂ) :
    (c • (1 : Matrix ι ι ℂ)).spectralLowerRe = c.re := by
  rw [Matrix.spectralLowerRe_def, spectrum_smul_one]
  have himg : Complex.re '' ({c} : Set ℂ) = {c.re} := by simp
  rw [himg, csInf_singleton]

private lemma spectralUpperRe_smul_one [Nonempty ι] (c : ℂ) :
    (c • (1 : Matrix ι ι ℂ)).spectralUpperRe = c.re := by
  rw [Matrix.spectralUpperRe_def, spectrum_smul_one]
  have himg : Complex.re '' ({c} : Set ℂ) = {c.re} := by simp
  rw [himg, csSup_singleton]

private lemma orderedMatProd_smul_one {k : ℕ} (s : Fin k → ℂ) :
    orderedMatProd (fun i : Fin k ↦ (s i) • (1 : Matrix ι ι ℂ)) =
      (∏ i : Fin k, s i) • (1 : Matrix ι ι ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [orderedMatProd_succ_left, Fin.prod_univ_succ, ih (fun i : Fin k ↦ s i.succ),
      smul_mul_smul_comm, Matrix.mul_one]

private lemma smul_one_inv {w : ℂ} (hw : w ≠ 0) :
    (w • (1 : Matrix ι ι ℂ))⁻¹ = w⁻¹ • (1 : Matrix ι ι ℂ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, Matrix.mul_one, mul_inv_cancel₀ hw, one_smul]

private lemma ascPochhammer_eval_ne_zero_of_re_pos {c : ℂ} (hc : 0 < c.re) (n : ℕ) :
    (ascPochhammer ℂ n).eval c ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    refine mul_ne_zero ih ?_
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Evaluation of `pRqTerm` on scalar matrix parameters. -/
theorem pRqTerm_scalar {p q : ℕ} (a b : ℂ) (c : Fin p → ℂ) (d : Fin q → ℂ)
    (hd : ∀ j, 0 < (d j).re) (z : ℂ) (n : ℕ) :
    pRqTerm (a • (1 : Matrix ι ι ℂ)) (b • (1 : Matrix ι ι ℂ))
        (fun i ↦ (c i) • (1 : Matrix ι ι ℂ)) (fun j ↦ (d j) • (1 : Matrix ι ι ℂ)) z n =
      ((z ^ n / (n.factorial : ℂ)) * (Complex.Gamma ((n : ℂ) * a + b))⁻¹ *
        (∏ i : Fin p, (ascPochhammer ℂ n).eval (c i)) *
        (∏ j : Fin q, ((ascPochhammer ℂ n).eval (d j))⁻¹)) •
        (1 : Matrix ι ι ℂ) := by
  rw [pRqTerm_def, pRqCoeff_def]
  have hAB : n • (a • (1 : Matrix ι ι ℂ)) + b • (1 : Matrix ι ι ℂ) =
      ((n : ℂ) * a + b) • (1 : Matrix ι ι ℂ) := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← add_smul]
  have hC : orderedMatProd (fun i : Fin p ↦ Matrix.pochhammer ((c i) • (1 : Matrix ι ι ℂ)) n) =
      (∏ i : Fin p, (ascPochhammer ℂ n).eval (c i)) • (1 : Matrix ι ι ℂ) := by
    simp_rw [Matrix.pochhammer_scalar]
    exact orderedMatProd_smul_one _
  have hD : orderedMatProd
      (fun j : Fin q ↦ (Matrix.pochhammer ((d j) • (1 : Matrix ι ι ℂ)) n)⁻¹) =
      (∏ j : Fin q, ((ascPochhammer ℂ n).eval (d j))⁻¹) • (1 : Matrix ι ι ℂ) := by
    have hinv : (fun j : Fin q ↦ (Matrix.pochhammer ((d j) • (1 : Matrix ι ι ℂ)) n)⁻¹) =
        fun j : Fin q ↦ ((ascPochhammer ℂ n).eval (d j))⁻¹ • (1 : Matrix ι ι ℂ) := by
      ext1 j
      rw [Matrix.pochhammer_scalar, smul_one_inv (ascPochhammer_eval_ne_zero_of_re_pos (hd j) n)]
    rw [hinv]
    exact orderedMatProd_smul_one _
  rw [hAB, Matrix.invGamma_scalar, hC, hD, smul_mul_smul_comm, smul_mul_smul_comm,
    Matrix.mul_one, Matrix.mul_one, smul_smul]
  ring_nf

private lemma pRqTerm_ones_single {p : ℕ} (a : ℂ) (C : Fin p → Matrix ι ι ℂ)
    (hC : ∀ i, C i = 1) (d : ℂ) (hd : 0 < d.re) (z : ℂ) (n : ℕ) :
    pRqTerm (a • (1 : Matrix ι ι ℂ)) 1 C ![d • (1 : Matrix ι ι ℂ)] z n =
      ((z ^ n / (n.factorial : ℂ)) * (Complex.Gamma ((n : ℂ) * a + 1))⁻¹ *
        ((n.factorial : ℂ) ^ p) * ((ascPochhammer ℂ n).eval d)⁻¹) •
        (1 : Matrix ι ι ℂ) := by
  have hCeq : C = fun _ : Fin p ↦ (1 : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext1 i; rw [hC i, one_smul]
  have hDeq : (![d • (1 : Matrix ι ι ℂ)] : Fin 1 → Matrix ι ι ℂ) =
      fun _ : Fin 1 ↦ d • (1 : Matrix ι ι ℂ) := by
    ext1 j; fin_cases j; rfl
  have hBeq : (1 : ℂ) • (1 : Matrix ι ι ℂ) = 1 := one_smul ℂ 1
  have hterm := pRqTerm_scalar (ι := ι) (p := p) (q := 1) a 1
    (fun _ : Fin p ↦ 1) (fun _ : Fin 1 ↦ d) (fun _ ↦ hd) z n
  rw [← hCeq, ← hDeq, hBeq] at hterm
  simpa using hterm

private lemma pRqTerm_ones_one {p : ℕ} (a : ℂ) (C : Fin p → Matrix ι ι ℂ)
    (hC : ∀ i, C i = 1) (D : Fin 1 → Matrix ι ι ℂ) (hD : D 0 = 1) (z : ℂ) (n : ℕ) :
    pRqTerm (a • (1 : Matrix ι ι ℂ)) 1 C D z n =
      ((z ^ n / (n.factorial : ℂ)) * (Complex.Gamma ((n : ℂ) * a + 1))⁻¹ *
        ((n.factorial : ℂ) ^ p) * (n.factorial : ℂ)⁻¹) •
        (1 : Matrix ι ι ℂ) := by
  have hDeq : D = ![(1 : ℂ) • (1 : Matrix ι ι ℂ)] := by
    ext1 j; fin_cases j; simp [hD]
  rw [hDeq, pRqTerm_ones_single a C hC 1 (by norm_num) z n]
  simp

private lemma isPositiveStable_smul_one_of_re_pos {a : ℂ} (ha : 0 < a.re) :
    (a • (1 : Matrix ι ι ℂ)).IsPositiveStable := by
  have hdiag : a • (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ : ι ↦ a) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.isPositiveStable_diagonal_iff]
  exact fun _ ↦ ha

private lemma ascPochhammer_eval_four (n : ℕ) :
    6 * (ascPochhammer ℂ n).eval (4 : ℂ) = ((n + 3).factorial : ℂ) := by
  induction n with
  | zero => norm_num [Nat.factorial]
  | succ n ih =>
    have hn4 : (4 : ℂ) + (n : ℂ) = (((n + 3) + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih, hn4, mul_comm ((n + 3).factorial : ℂ),
      ← Nat.cast_mul, ← Nat.factorial_succ, show (n + 3) + 1 = n + 1 + 3 by omega]

private lemma not_summable_of_even_norm_ge_one {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → E} (hbd : ∀ m : ℕ, 3 ≤ m → 1 ≤ ‖f (2 * m)‖) :
    ¬ Summable f := by
  intro hsum
  have htend : Tendsto (fun n : ℕ ↦ ‖f n‖) atTop (𝓝 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 htend).2 1 zero_lt_one)
  let m : ℕ := max 3 N
  have hm3 : 3 ≤ m := le_max_left 3 N
  have hmN : N ≤ 2 * m := (le_max_right 3 N).trans (by omega)
  linarith [hbd m hm3, hN (2 * m) hmN]

end Helpers

/-! ### 2. Non-Vacuity of Theorem 3.1 Hypotheses on Non-Scalar Non-Normal `Fin 2` Matrices -/

section NonVacuity

/-- **Non-vacuity of Theorem 3.1 hypotheses**: there exist non-scalar, non-normal,
upper-triangular `Fin 2` matrices `A, B, C₃, C₄, D₁` (with `A = Matrix.matrixGammaJordanWitness`
non-diagonalizable and `B = Matrix.schurExpNonNormalWitness`) satisfying all standing and local
hypotheses of Theorem 3.1 for both `(p = 3, q = 1)` (with
`∑ i, (C₃ i).spectralUpperRe < ∑ j, (D₁ j).spectralLowerRe`) and `(p = 4, q = 1)` (with
`p > q + 2`). -/
theorem nonvacuity_theorem_3_1_hypotheses :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℂ) (C₃ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
      (C₄ : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (D₁ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ),
      A.IsPositiveStable ∧ B.IsPositiveStable ∧
      (∀ i, (C₃ i).IsPositiveStable) ∧ (∀ i, (C₄ i).IsPositiveStable) ∧
      (∀ j, (D₁ j).IsPositiveStable) ∧ IsDenomInvertible D₁ ∧
      ¬ IsStarNormal A ∧ ¬ IsStarNormal B ∧
      (∀ i, ¬ IsStarNormal (C₃ i)) ∧ (∀ i, ¬ IsStarNormal (C₄ i)) ∧
      (∀ j, ¬ IsStarNormal (D₁ j)) ∧
      (∀ c : ℂ, A ≠ c • 1) ∧ (∀ c : ℂ, B ≠ c • 1) ∧
      (¬ ∃ (P : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ),
        IsUnit P.det ∧ A = P * Matrix.diagonal d * P⁻¹) ∧
      A.IsUpperTriangular ∧ B.IsUpperTriangular ∧
      (∀ i, (C₃ i).IsUpperTriangular) ∧ (∀ i, (C₄ i).IsUpperTriangular) ∧
      (∀ j, (D₁ j).IsUpperTriangular) ∧
      (∑ i : Fin 3, (C₃ i).spectralUpperRe < ∑ j : Fin 1, (D₁ j).spectralLowerRe) := by
  let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.matrixGammaJordanWitness
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.schurExpNonNormalWitness
  let C₃ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![J, J, J]
  let C₄ : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := ![J, S, J, S]
  let D₁ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := ![(4 : ℂ) • S]
  obtain ⟨hJ_pos, hJ_nn, _, _, _⟩ := Matrix.matrixGammaJordanWitness_props
  obtain ⟨hS_pos, hS_nn, hS_low, _⟩ := Matrix.schurExpNonNormalWitness_props
  have hJ_spec : spectrum ℂ J = {(1 : ℂ)} := by
    ext z
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
    have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J).det = (z - 1) * (z - 1) := by
      rw [Matrix.det_fin_two]
      simp [J]
    rw [hdet, isUnit_iff_ne_zero, not_not, mul_eq_zero, or_self, sub_eq_zero,
      Set.mem_singleton_iff]
  have hJ_upp : J.spectralUpperRe = 1 := by
    rw [Matrix.spectralUpperRe_def, hJ_spec]
    have himg : Complex.re '' ({(1 : ℂ)} : Set ℂ) = {(1 : ℝ)} := by simp
    rw [himg, csSup_singleton]
  have h4S_low : ((4 : ℂ) • S).spectralLowerRe = 4 := by
    have hsm := Matrix.spectralLowerRe_smul_of_nonneg (c := (4 : ℝ)) (by norm_num) S
    rw [Complex.ofReal_ofNat, hS_low] at hsm
    linarith
  have h4S_pos : ((4 : ℂ) • S).IsPositiveStable := by
    rw [Matrix.isPositiveStable_iff_spectralLowerRe_pos, h4S_low]
    norm_num
  have h4S_nn : ¬ IsStarNormal ((4 : ℂ) • S) := by
    intro h
    have heq := congrFun (congrFun (star_comm_self' ((4 : ℂ) • S)) 0) 0
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at heq
    simp [S, Matrix.star_apply] at heq
  have hJ_nonscalar : ∀ c : ℂ, J ≠ c • 1 := fun c hc ↦ by
    have h01 := congrFun (congrFun hc 0) 1
    simp [J] at h01
  have hS_nonscalar : ∀ c : ℂ, S ≠ c • 1 := fun c hc ↦ by
    have h01 := congrFun (congrFun hc 0) 1
    simp [S] at h01
  have hJ_nondiag : ¬ ∃ (P : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ),
      IsUnit P.det ∧ J = P * Matrix.diagonal d * P⁻¹ := by
    rintro ⟨P, d, hP, hJeq⟩
    have hd : ∀ i : Fin 2, d i = 1 := fun i ↦ by
      have hi : d i ∈ spectrum ℂ (P * Matrix.diagonal d * P⁻¹) := by
        rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
        have hconj : d i • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P * Matrix.diagonal d * P⁻¹ =
            P * (d i • 1 - Matrix.diagonal d) * P⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            Matrix.mul_nonsing_inv P hP]
        rw [hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, mul_right_comm,
          Ring.mul_inverse_cancel P.det hP, one_mul]
        have hsub : d i • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Matrix.diagonal d =
            Matrix.diagonal (fun k ↦ d i - d k) := by
          ext a b
          by_cases hab : a = b <;> simp [hab]
        rw [hsub, Matrix.det_diagonal, isUnit_iff_ne_zero, not_not]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
      rw [← hJeq, hJ_spec, Set.mem_singleton_iff] at hi
      exact hi
    have hdiag1 : Matrix.diagonal d = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext a b
      by_cases hab : a = b <;> simp [hab, hd, Matrix.one_apply]
    have hJ1 : J = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hJeq, hdiag1, Matrix.mul_one, Matrix.mul_nonsing_inv P hP]
    exact hJ_nonscalar 1 (by simpa using hJ1)
  have hJ_tri : J.IsUpperTriangular := by
    intro a b hba
    fin_cases a <;> fin_cases b <;> simp_all [J]
  have hS_tri : S.IsUpperTriangular := by
    intro a b hba
    fin_cases a <;> fin_cases b <;> simp_all [S]
  have h4S_tri : ((4 : ℂ) • S).IsUpperTriangular := by
    intro a b hba
    simp [Matrix.smul_apply, hS_tri hba]
  refine ⟨J, S, C₃, C₄, D₁, hJ_pos, hS_pos, ?_, ?_, ?_, ?_, hJ_nn, hS_nn, ?_, ?_, ?_,
    hJ_nonscalar, hS_nonscalar, hJ_nondiag, hJ_tri, hS_tri, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> exact hJ_pos
  · intro i; fin_cases i <;> first | exact hJ_pos | exact hS_pos
  · intro j; fin_cases j; exact h4S_pos
  · exact IsDenomInvertible.of_isPositiveStable fun j ↦ by fin_cases j; exact h4S_pos
  · intro i; fin_cases i <;> exact hJ_nn
  · intro i; fin_cases i <;> first | exact hJ_nn | exact hS_nn
  · intro j; fin_cases j; exact h4S_nn
  · intro i; fin_cases i <;> exact hJ_tri
  · intro i; fin_cases i <;> first | exact hJ_tri | exact hS_tri
  · intro j; fin_cases j; exact h4S_tri
  · simp [C₃, D₁, Fin.sum_univ_three, hJ_upp, h4S_low]
    norm_num

end NonVacuity

/-! ### 3. Arithmetic Bounds for Factorial Counterexamples -/

section ArithmeticBounds

private lemma factorial_mul_four_pow_le_two_mul_factorial {m : ℕ} (hm : 3 ≤ m) :
    m.factorial * 4 ^ m ≤ (2 * m).factorial := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    have hstep : 4 * (k + 1) ≤ (2 * k + 2) * (2 * k + 1) := by nlinarith
    have hfac : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
        show 2 * k + 1 = 2 * k + 1 by rfl, Nat.factorial_succ]
      ring
    calc (k + 1).factorial * 4 ^ (k + 1)
        = (4 * (k + 1)) * (k.factorial * 4 ^ k) := by
          rw [Nat.factorial_succ, pow_succ']; ring
      _ ≤ ((2 * k + 2) * (2 * k + 1)) * (2 * k).factorial :=
          Nat.mul_le_mul hstep ih
      _ = (2 * (k + 1)).factorial := hfac.symm

private lemma factorial_mul_poly_le_six_mul_two_mul_factorial {m : ℕ} (hm : 3 ≤ m) :
    m.factorial * (2 * m + 3) * (2 * m + 2) * (2 * m + 1) ≤ 6 * (2 * m).factorial := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    have hpoly : (k + 1) * (2 * k + 5) * (2 * k + 4) ≤
        ((2 * k + 2) * (2 * k + 1)) * ((2 * k + 2) * (2 * k + 1)) := by nlinarith
    have h1 : (k + 1).factorial * (2 * (k + 1) + 3) * (2 * (k + 1) + 2) * (2 * (k + 1) + 1) =
        (k.factorial * (2 * k + 3)) * ((k + 1) * (2 * k + 5) * (2 * k + 4)) := by
      rw [Nat.factorial_succ]; ring
    have h2 : (k.factorial * (2 * k + 3)) *
          (((2 * k + 2) * (2 * k + 1)) * ((2 * k + 2) * (2 * k + 1))) =
        ((2 * k + 2) * (2 * k + 1)) * (k.factorial * (2 * k + 3) * (2 * k + 2) * (2 * k + 1)) := by
      ring
    have h3 : ((2 * k + 2) * (2 * k + 1)) * (6 * (2 * k).factorial) =
        6 * (2 * (k + 1)).factorial := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]
      ring
    calc (k + 1).factorial * (2 * (k + 1) + 3) * (2 * (k + 1) + 2) * (2 * (k + 1) + 1)
        = (k.factorial * (2 * k + 3)) * ((k + 1) * (2 * k + 5) * (2 * k + 4)) := h1
      _ ≤ (k.factorial * (2 * k + 3)) *
            (((2 * k + 2) * (2 * k + 1)) * ((2 * k + 2) * (2 * k + 1))) :=
          Nat.mul_le_mul_left _ hpoly
      _ = ((2 * k + 2) * (2 * k + 1)) *
            (k.factorial * (2 * k + 3) * (2 * k + 2) * (2 * k + 1)) := h2
      _ ≤ ((2 * k + 2) * (2 * k + 1)) * (6 * (2 * k).factorial) := Nat.mul_le_mul_left _ ih
      _ = 6 * (2 * (k + 1)).factorial := h3

private lemma factorial_pow_three_le_three_mul_factorial (n : ℕ) :
    n.factorial ^ 3 ≤ (3 * n).factorial := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : n + 1 ≤ 3 * n + 1 := by omega
    have h2 : n + 1 ≤ 3 * n + 2 := by omega
    have h3 : n + 1 ≤ 3 * n + 3 := by omega
    have hpoly : (n + 1) ^ 3 ≤ (3 * n + 3) * (3 * n + 2) * (3 * n + 1) := by
      calc (n + 1) ^ 3 = (n + 1) * (n + 1) * (n + 1) := by ring
        _ ≤ (3 * n + 3) * (3 * n + 2) * (3 * n + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul h3 h2) h1
    have hfac : (3 * (n + 1)).factorial =
        ((3 * n + 3) * (3 * n + 2) * (3 * n + 1)) * (3 * n).factorial := by
      rw [show 3 * (n + 1) = (3 * n + 2) + 1 by omega, Nat.factorial_succ,
        show 3 * n + 2 = (3 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    calc (n + 1).factorial ^ 3
        = (n + 1) ^ 3 * n.factorial ^ 3 := by rw [Nat.factorial_succ]; ring
      _ ≤ ((3 * n + 3) * (3 * n + 2) * (3 * n + 1)) * (3 * n).factorial :=
          Nat.mul_le_mul hpoly ih
      _ = (3 * (n + 1)).factorial := hfac.symm

end ArithmeticBounds

/-! ### 4. Individual and Bundled Case-2 Refutations of Theorem 3.1(2)–(4) -/

section Theorem31Refutations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Case-2 Refutation of Theorem 3.1(2), Part (a)** (`CiM-573-Dwivedi_Sanjhira.tex` L138):
for `p = 3, q = 1`, `A = (1 / 2) • 1`, `B = 1`, `C = ![1, 1, 1]`, `D = ![1]`, and `z = 1 / 2`,
all parameters are positive stable, `IsDenomInvertible D` holds, and `‖z‖ < 1`, yet at `n = 2 * m`
the series terms satisfy `‖pRqTerm A B C D z (2 * m)‖ ≥ 1` for all `m ≥ 3`, so the series
diverges. -/
theorem refuted_theorem_3_1_2a [Nonempty ι] :
    let A : Matrix ι ι ℂ := (1 / 2 : ℂ) • 1
    let B : Matrix ι ι ℂ := 1
    let C : Fin 3 → Matrix ι ι ℂ := ![1, 1, 1]
    let D : Fin 1 → Matrix ι ι ℂ := ![1]
    let z : ℂ := 1 / 2
    A.IsPositiveStable ∧ B.IsPositiveStable ∧
      (∀ i, (C i).IsPositiveStable) ∧ (∀ j, (D j).IsPositiveStable) ∧
      IsDenomInvertible D ∧ ‖z‖ < 1 ∧
      (∀ m : ℕ, 3 ≤ m →
        ‖pRqTerm A B C D z (2 * m)‖ =
          ((2 * m).factorial : ℝ) / ((m.factorial : ℝ) * 4 ^ m) ∧
        1 ≤ ‖pRqTerm A B C D z (2 * m)‖) ∧
      ¬ Summable (pRqTerm A B C D z) ∧
      ¬ Summable fun n : ℕ ↦ ‖pRqTerm A B C D z n‖ := by
  intro A B C D z
  have hA : A.IsPositiveStable := isPositiveStable_smul_one_iff.mpr (by norm_num)
  have hB : B.IsPositiveStable := by
    rw [show B = (1 : ℂ) • (1 : Matrix ι ι ℂ) from (one_smul ℂ 1).symm]
    exact isPositiveStable_smul_one_iff.mpr (by norm_num)
  have hC : ∀ i, (C i).IsPositiveStable := fun i ↦ by fin_cases i <;> exact hB
  have hD : ∀ j, (D j).IsPositiveStable := fun j ↦ by fin_cases j; exact hB
  have hDI : IsDenomInvertible D := IsDenomInvertible.of_isPositiveStable hD
  have hz : ‖z‖ < 1 := by simp only [z]; norm_num
  have hterm : ∀ m : ℕ,
      pRqTerm A B C D z (2 * m) =
        (((2 * m).factorial : ℂ) / ((m.factorial : ℂ) * (4 : ℂ) ^ m)) •
          (1 : Matrix ι ι ℂ) := fun m ↦ by
    rw [pRqTerm_ones_one (1 / 2 : ℂ) C (fun i ↦ by fin_cases i <;> rfl) D rfl (1 / 2 : ℂ)
      (2 * m)]
    have hgam : Complex.Gamma (((2 * m : ℕ) : ℂ) * (1 / 2 : ℂ) + 1) = (m.factorial : ℂ) := by
      have heq : ((2 * m : ℕ) : ℂ) * (1 / 2 : ℂ) + 1 = (m : ℂ) + 1 := by push_cast; ring
      rw [heq, Complex.Gamma_nat_eq_factorial]
    have hpow : (1 / 2 : ℂ) ^ (2 * m) = ((4 : ℂ) ^ m)⁻¹ := by
      rw [pow_mul, show (1 / 2 : ℂ) ^ 2 = (4 : ℂ)⁻¹ by norm_num, inv_pow]
    rw [hgam, hpow]
    congr 1
    have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h2m_ne : ((2 * m).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
    have h4_ne : (4 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp [hm_ne, h2m_ne, h4_ne]
  have heven : ∀ m : ℕ, 3 ≤ m →
      ‖pRqTerm A B C D z (2 * m)‖ = ((2 * m).factorial : ℝ) / ((m.factorial : ℝ) * 4 ^ m) ∧
      1 ≤ ‖pRqTerm A B C D z (2 * m)‖ := fun m hm ↦ by
    rw [hterm m, l2_opNorm_smul_one]
    have hcast : (((2 * m).factorial : ℂ) / ((m.factorial : ℂ) * (4 : ℂ) ^ m)) =
        ((((2 * m).factorial : ℝ) / ((m.factorial : ℝ) * (4 : ℝ) ^ m) : ℝ) : ℂ) := by
      push_cast; rfl
    have hpos : 0 ≤ ((2 * m).factorial : ℝ) / ((m.factorial : ℝ) * (4 : ℝ) ^ m) := by positivity
    have hnorm : ‖(((2 * m).factorial : ℂ) / ((m.factorial : ℂ) * (4 : ℂ) ^ m))‖ =
        ((2 * m).factorial : ℝ) / ((m.factorial : ℝ) * 4 ^ m) := by
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg hpos]
    refine ⟨hnorm, ?_⟩
    rw [hnorm, one_le_div (by positivity)]
    exact_mod_cast factorial_mul_four_pow_le_two_mul_factorial hm
  have hnsum : ¬ Summable (pRqTerm A B C D z) :=
    not_summable_of_even_norm_ge_one fun m hm ↦ (heven m hm).2
  have hnsum_norm : ¬ Summable fun n : ℕ ↦ ‖pRqTerm A B C D z n‖ := fun h ↦ hnsum h.of_norm
  exact ⟨hA, hB, hC, hD, hDI, hz, heven, hnsum, hnsum_norm⟩

/-- **Case-2 Refutation of Theorem 3.1(2), Part (b)** (`CiM-573-Dwivedi_Sanjhira.tex` L138):
for `p = 3, q = 1`, `A = 2 • 1`, `B = 1`, `C = ![1, 1, 1]`, `D = ![1]`, and `z = 2`, all parameters
are positive stable, `IsDenomInvertible D` holds, and `1 < ‖z‖`, yet
`‖pRqTerm A B C D z n‖ ≤ (1 / 2) ^ n` for all `n ≥ 3`, so the series converges absolutely. -/
theorem refuted_theorem_3_1_2b :
    let A : Matrix ι ι ℂ := (2 : ℂ) • 1
    let B : Matrix ι ι ℂ := 1
    let C : Fin 3 → Matrix ι ι ℂ := ![1, 1, 1]
    let D : Fin 1 → Matrix ι ι ℂ := ![1]
    let z : ℂ := 2
    A.IsPositiveStable ∧ B.IsPositiveStable ∧
      (∀ i, (C i).IsPositiveStable) ∧ (∀ j, (D j).IsPositiveStable) ∧
      IsDenomInvertible D ∧ 1 < ‖z‖ ∧
      (∀ n : ℕ, 3 ≤ n → ‖pRqTerm A B C D z n‖ ≤ (1 / 2 : ℝ) ^ n) ∧
      (Summable fun n : ℕ ↦ ‖pRqTerm A B C D z n‖) ∧
      Summable (pRqTerm A B C D z) := by
  intro A B C D z
  have hA : A.IsPositiveStable := isPositiveStable_smul_one_of_re_pos (by norm_num)
  have hB : B.IsPositiveStable := by
    rw [show B = (1 : ℂ) • (1 : Matrix ι ι ℂ) from (one_smul ℂ 1).symm]
    exact isPositiveStable_smul_one_of_re_pos (by norm_num)
  have hC : ∀ i, (C i).IsPositiveStable := fun i ↦ by fin_cases i <;> exact hB
  have hD : ∀ j, (D j).IsPositiveStable := fun j ↦ by fin_cases j; exact hB
  have hDI : IsDenomInvertible D := IsDenomInvertible.of_isPositiveStable hD
  have hz : 1 < ‖z‖ := by simp only [z]; norm_num
  have hterm : ∀ n : ℕ,
      pRqTerm A B C D z n =
        (((n.factorial : ℂ) * (2 : ℂ) ^ n) / ((2 * n).factorial : ℂ)) •
          (1 : Matrix ι ι ℂ) := fun n ↦ by
    rw [pRqTerm_ones_one (2 : ℂ) C (fun i ↦ by fin_cases i <;> rfl) D rfl (2 : ℂ) n]
    have hgam : Complex.Gamma ((n : ℂ) * 2 + 1) = ((2 * n).factorial : ℂ) := by
      have heq : (n : ℂ) * 2 + 1 = ((2 * n : ℕ) : ℂ) + 1 := by push_cast; ring
      rw [heq, Complex.Gamma_nat_eq_factorial]
    rw [hgam]
    congr 1
    have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2n_ne : ((2 * n).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
    field_simp [hn_ne, h2n_ne]
  have hbd : ∀ n : ℕ, 3 ≤ n → ‖pRqTerm A B C D z n‖ ≤ (1 / 2 : ℝ) ^ n := fun n hn ↦ by
    rw [hterm n, norm_smul]
    have h1_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
    have hcast : (((n.factorial : ℂ) * (2 : ℂ) ^ n) / ((2 * n).factorial : ℂ)) =
        ((((n.factorial : ℝ) * (2 : ℝ) ^ n) / ((2 * n).factorial : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    have hpos : 0 ≤ ((n.factorial : ℝ) * (2 : ℝ) ^ n) / ((2 * n).factorial : ℝ) := by positivity
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hpos]
    have hmul1 : (((n.factorial : ℝ) * (2 : ℝ) ^ n) / ((2 * n).factorial : ℝ)) *
          ‖(1 : Matrix ι ι ℂ)‖ ≤
        ((n.factorial : ℝ) * (2 : ℝ) ^ n) / ((2 * n).factorial : ℝ) := by
      calc _ ≤ (((n.factorial : ℝ) * (2 : ℝ) ^ n) / ((2 * n).factorial : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left h1_le hpos
        _ = _ := mul_one _
    refine hmul1.trans ?_
    have hfac : (n.factorial : ℝ) * 4 ^ n ≤ ((2 * n).factorial : ℝ) := by
      exact_mod_cast factorial_mul_four_pow_le_two_mul_factorial hn
    have h24 : ((n.factorial : ℝ) * (2 : ℝ) ^ n) / ((2 * n).factorial : ℝ) ≤
        ((n.factorial : ℝ) * (2 : ℝ) ^ n) / ((n.factorial : ℝ) * 4 ^ n) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    refine h24.trans_eq ?_
    have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h4_eq : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    rw [h4_eq, one_div, inv_pow]
    field_simp [hn_ne]
  have hsum_norm : Summable fun n : ℕ ↦ ‖pRqTerm A B C D z n‖ := by
    rw [← summable_nat_add_iff 3]
    have hgeom : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 3) :=
      (summable_geometric_two).comp_injective (fun _ _ h ↦ by omega)
    exact hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ hbd (n + 3) (by omega)
  exact ⟨hA, hB, hC, hD, hDI, hz, hbd, hsum_norm, hsum_norm.of_norm⟩

/-- **Case-2 Refutation of Theorem 3.1(3)** (`CiM-573-Dwivedi_Sanjhira.tex` L139–L140):
for `p = 3, q = 1`, `A = (1 / 2) • 1`, `B = 1`, `C = ![1, 1, 1]`, `D = ![4 • 1]`, and `z = 1`,
all parameters are positive stable, `IsDenomInvertible D` holds, `‖z‖ = 1`, and
`∑ i, (C i).spectralUpperRe = 3 < 4 = ∑ j, (D j).spectralLowerRe`, yet at `n = 2 * m` we have
`1 ≤ ‖pRqTerm A B C D z (2 * m)‖` for all `m ≥ 3`, so the series diverges. -/
theorem refuted_theorem_3_1_3 [Nonempty ι] :
    let A : Matrix ι ι ℂ := (1 / 2 : ℂ) • 1
    let B : Matrix ι ι ℂ := 1
    let C : Fin 3 → Matrix ι ι ℂ := ![1, 1, 1]
    let D : Fin 1 → Matrix ι ι ℂ := ![(4 : ℂ) • 1]
    let z : ℂ := 1
    A.IsPositiveStable ∧ B.IsPositiveStable ∧
      (∀ i, (C i).IsPositiveStable) ∧ (∀ j, (D j).IsPositiveStable) ∧
      IsDenomInvertible D ∧ ‖z‖ = 1 ∧
      (∑ i : Fin 3, (C i).spectralUpperRe < ∑ j : Fin 1, (D j).spectralLowerRe) ∧
      (∀ m : ℕ, 3 ≤ m →
        ‖pRqTerm A B C D z (2 * m)‖ =
          6 * ((2 * m).factorial : ℝ) /
            ((m.factorial : ℝ) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1)) ∧
        1 ≤ ‖pRqTerm A B C D z (2 * m)‖) ∧
      ¬ Summable (pRqTerm A B C D z) ∧
      ¬ Summable fun n : ℕ ↦ ‖pRqTerm A B C D z n‖ := by
  intro A B C D z
  have hA : A.IsPositiveStable := isPositiveStable_smul_one_iff.mpr (by norm_num)
  have hB : B.IsPositiveStable := by
    rw [show B = (1 : ℂ) • (1 : Matrix ι ι ℂ) from (one_smul ℂ 1).symm]
    exact isPositiveStable_smul_one_iff.mpr (by norm_num)
  have hC : ∀ i, (C i).IsPositiveStable := fun i ↦ by fin_cases i <;> exact hB
  have hD : ∀ j, (D j).IsPositiveStable := fun j ↦ by
    fin_cases j
    exact isPositiveStable_smul_one_iff.mpr (by norm_num)
  have hDI : IsDenomInvertible D := IsDenomInvertible.of_isPositiveStable hD
  have hz : ‖z‖ = 1 := by simp [z]
  have hspec : ∑ i : Fin 3, (C i).spectralUpperRe < ∑ j : Fin 1, (D j).spectralLowerRe := by
    have hC1 : ∀ i : Fin 3, (C i).spectralUpperRe = 1 := fun i ↦ by
      fin_cases i
      all_goals
        simpa [C, one_smul] using spectralUpperRe_smul_one (ι := ι) (1 : ℂ)
    have hD4 : (D 0).spectralLowerRe = 4 := by
      simpa [D] using spectralLowerRe_smul_one (ι := ι) (4 : ℂ)
    simp only [Fin.sum_univ_three, Fin.sum_univ_one, hC1, hD4]
    norm_num
  have hterm : ∀ m : ℕ,
      pRqTerm A B C D z (2 * m) =
        (6 * ((2 * m).factorial : ℂ) /
          ((m.factorial : ℂ) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1))) •
          (1 : Matrix ι ι ℂ) := fun m ↦ by
    rw [pRqTerm_ones_single (1 / 2 : ℂ) C (fun i ↦ by fin_cases i <;> rfl) 4 (by norm_num) 1
      (2 * m)]
    have hgam : Complex.Gamma (((2 * m : ℕ) : ℂ) * (1 / 2 : ℂ) + 1) = (m.factorial : ℂ) := by
      have heq : ((2 * m : ℕ) : ℂ) * (1 / 2 : ℂ) + 1 = (m : ℂ) + 1 := by push_cast; ring
      rw [heq, Complex.Gamma_nat_eq_factorial]
    have hpoch4 : (ascPochhammer ℂ (2 * m)).eval (4 : ℂ) =
        ((2 * m + 3).factorial : ℂ) / 6 := by
      have h6 := ascPochhammer_eval_four (2 * m)
      exact eq_div_of_mul_eq (by norm_num) (by rw [mul_comm]; exact h6)
    have hfac23 : ((2 * m + 3).factorial : ℂ) =
        ((2 * m : ℂ) + 3) * ((2 * m : ℂ) + 2) * ((2 * m : ℂ) + 1) *
          ((2 * m).factorial : ℂ) := by
      rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, Nat.factorial_succ,
        show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    rw [hgam, hpoch4, inv_div, hfac23, one_pow]
    congr 1
    have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h2m_ne : ((2 * m).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
    have h2m1 : (2 * (m : ℂ) + 1) ≠ 0 := by
      have : (2 * m + 1 : ℕ) ≠ 0 := by omega
      exact_mod_cast this
    have h2m2 : (2 * (m : ℂ) + 2) ≠ 0 := by
      have : (2 * m + 2 : ℕ) ≠ 0 := by omega
      exact_mod_cast this
    have h2m3 : (2 * (m : ℂ) + 3) ≠ 0 := by
      have : (2 * m + 3 : ℕ) ≠ 0 := by omega
      exact_mod_cast this
    field_simp [hm_ne, h2m_ne, h2m1, h2m2, h2m3]
  have heven : ∀ m : ℕ, 3 ≤ m →
      ‖pRqTerm A B C D z (2 * m)‖ =
        6 * ((2 * m).factorial : ℝ) /
          ((m.factorial : ℝ) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1)) ∧
      1 ≤ ‖pRqTerm A B C D z (2 * m)‖ := fun m hm ↦ by
    rw [hterm m, l2_opNorm_smul_one]
    have hcast : (6 * ((2 * m).factorial : ℂ) /
          ((m.factorial : ℂ) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1))) =
        ((6 * ((2 * m).factorial : ℝ) /
          ((m.factorial : ℝ) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1)) : ℝ) : ℂ) := by
      push_cast; rfl
    have hpos : 0 ≤ 6 * ((2 * m).factorial : ℝ) /
        ((m.factorial : ℝ) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1)) := by positivity
    have hnorm : ‖6 * ((2 * m).factorial : ℂ) /
          ((m.factorial : ℂ) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1))‖ =
        6 * ((2 * m).factorial : ℝ) /
          ((m.factorial : ℝ) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1)) := by
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg hpos]
    refine ⟨hnorm, ?_⟩
    rw [hnorm, one_le_div (by positivity)]
    exact_mod_cast factorial_mul_poly_le_six_mul_two_mul_factorial hm
  have hnsum : ¬ Summable (pRqTerm A B C D z) :=
    not_summable_of_even_norm_ge_one fun m hm ↦ (heven m hm).2
  have hnsum_norm : ¬ Summable fun n : ℕ ↦ ‖pRqTerm A B C D z n‖ := fun h ↦ hnsum h.of_norm
  exact ⟨hA, hB, hC, hD, hDI, hz, hspec, heven, hnsum, hnsum_norm⟩

/-- **Case-2 Refutation of Theorem 3.1(4)** (`CiM-573-Dwivedi_Sanjhira.tex` L141):
for `p = 4, q = 1` (`p > q + 2`), `A = 3 • 1`, `B = 1`, `C = ![1, 1, 1, 1]`, `D = ![1]`, and
`z = 1`, all parameters are positive stable, `IsDenomInvertible D` holds, and `z ≠ 0`, yet
`‖pRqTerm A B C D z n‖ ≤ 1 / n!` for all `n : ℕ`, so the series converges absolutely. -/
theorem refuted_theorem_3_1_4 :
    let A : Matrix ι ι ℂ := (3 : ℂ) • 1
    let B : Matrix ι ι ℂ := 1
    let C : Fin 4 → Matrix ι ι ℂ := ![1, 1, 1, 1]
    let D : Fin 1 → Matrix ι ι ℂ := ![1]
    let z : ℂ := 1
    A.IsPositiveStable ∧ B.IsPositiveStable ∧
      (∀ i, (C i).IsPositiveStable) ∧ (∀ j, (D j).IsPositiveStable) ∧
      IsDenomInvertible D ∧ (1 + 2 < (4 : ℕ)) ∧ z ≠ 0 ∧
      (∀ n : ℕ, ‖pRqTerm A B C D z n‖ ≤ 1 / (n.factorial : ℝ)) ∧
      (Summable fun n : ℕ ↦ ‖pRqTerm A B C D z n‖) ∧
      Summable (pRqTerm A B C D z) := by
  intro A B C D z
  have hA : A.IsPositiveStable := isPositiveStable_smul_one_of_re_pos (by norm_num)
  have hB : B.IsPositiveStable := by
    rw [show B = (1 : ℂ) • (1 : Matrix ι ι ℂ) from (one_smul ℂ 1).symm]
    exact isPositiveStable_smul_one_of_re_pos (by norm_num)
  have hC : ∀ i, (C i).IsPositiveStable := fun i ↦ by fin_cases i <;> exact hB
  have hD : ∀ j, (D j).IsPositiveStable := fun j ↦ by fin_cases j; exact hB
  have hDI : IsDenomInvertible D := IsDenomInvertible.of_isPositiveStable hD
  have hterm : ∀ n : ℕ,
      pRqTerm A B C D z n =
        (((n.factorial : ℂ) ^ 2) / ((3 * n).factorial : ℂ)) • (1 : Matrix ι ι ℂ) := fun n ↦ by
    rw [pRqTerm_ones_one (3 : ℂ) C (fun i ↦ by fin_cases i <;> rfl) D rfl (1 : ℂ) n]
    have hgam : Complex.Gamma ((n : ℂ) * 3 + 1) = ((3 * n).factorial : ℂ) := by
      have heq : (n : ℂ) * 3 + 1 = ((3 * n : ℕ) : ℂ) + 1 := by push_cast; ring
      rw [heq, Complex.Gamma_nat_eq_factorial]
    rw [hgam, one_pow]
    congr 1
    have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h3n_ne : ((3 * n).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (3 * n))
    field_simp [hn_ne, h3n_ne]
  have hbd : ∀ n : ℕ, ‖pRqTerm A B C D z n‖ ≤ 1 / (n.factorial : ℝ) := fun n ↦ by
    rw [hterm n, norm_smul]
    have h1_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
    have hcast : (((n.factorial : ℂ) ^ 2) / ((3 * n).factorial : ℂ)) =
        ((((n.factorial : ℝ) ^ 2) / ((3 * n).factorial : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    have hpos : 0 ≤ ((n.factorial : ℝ) ^ 2) / ((3 * n).factorial : ℝ) := by positivity
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hpos]
    have hmul1 : (((n.factorial : ℝ) ^ 2) / ((3 * n).factorial : ℝ)) * ‖(1 : Matrix ι ι ℂ)‖ ≤
        ((n.factorial : ℝ) ^ 2) / ((3 * n).factorial : ℝ) := by
      calc _ ≤ (((n.factorial : ℝ) ^ 2) / ((3 * n).factorial : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left h1_le hpos
        _ = _ := mul_one _
    refine hmul1.trans ?_
    have h3 : (n.factorial : ℝ) ^ 3 ≤ ((3 * n).factorial : ℝ) := by
      exact_mod_cast factorial_pow_three_le_three_mul_factorial n
    have hn_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have h3n_pos : (0 : ℝ) < ((3 * n).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (3 * n))
    rw [div_le_div_iff₀ h3n_pos hn_pos, one_mul]
    simpa [pow_succ] using h3
  have hsum_norm : Summable fun n : ℕ ↦ ‖pRqTerm A B C D z n‖ := by
    have hexp : Summable fun n : ℕ ↦ (1 : ℝ) ^ n / (n.factorial : ℝ) :=
      Real.summable_pow_div_factorial 1
    exact hexp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      simpa only [one_pow] using hbd n
  exact ⟨hA, hB, hC, hD, hDI, by norm_num, one_ne_zero, hbd, hsum_norm, hsum_norm.of_norm⟩

/-- **Componentwise Case-2 Refutation of Theorem 3.1(2)–(4)** for any nonempty finite index type
`ι`: each of claims (2a), (2b), (3), and (4) individually fails under all standing and local
positive-stability hypotheses. -/
theorem refuted_theorem_3_1_parts_of_nonempty [Nonempty ι] :
    (¬ ∀ {p q : ℕ} {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ},
        A.IsPositiveStable → B.IsPositiveStable →
        (∀ i, (C i).IsPositiveStable) → (∀ j, (D j).IsPositiveStable) →
        IsDenomInvertible D → p = q + 2 → ∀ z : ℂ, ‖z‖ < 1 →
        Summable (pRqTerm A B C D z)) ∧
    (¬ ∀ {p q : ℕ} {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ},
        A.IsPositiveStable → B.IsPositiveStable →
        (∀ i, (C i).IsPositiveStable) → (∀ j, (D j).IsPositiveStable) →
        IsDenomInvertible D → p = q + 2 → ∀ z : ℂ, 1 < ‖z‖ →
        ¬ Summable (pRqTerm A B C D z)) ∧
    (¬ ∀ {p q : ℕ} {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ},
        A.IsPositiveStable → B.IsPositiveStable →
        (∀ i, (C i).IsPositiveStable) → (∀ j, (D j).IsPositiveStable) →
        IsDenomInvertible D → p = q + 2 → ∀ z : ℂ, ‖z‖ = 1 →
        (∑ i : Fin p, (C i).spectralUpperRe < ∑ j : Fin q, (D j).spectralLowerRe) →
        Summable fun n : ℕ ↦ ‖pRqTerm A B C D z n‖) ∧
    (¬ ∀ {p q : ℕ} {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ},
        A.IsPositiveStable → B.IsPositiveStable →
        (∀ i, (C i).IsPositiveStable) → (∀ j, (D j).IsPositiveStable) →
        IsDenomInvertible D → q + 2 < p → ∀ z : ℂ, z ≠ 0 →
        ¬ Summable (pRqTerm A B C D z)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨hA, hB, hC, hD, hDI, hz, _, hnsum, _⟩ := refuted_theorem_3_1_2a (ι := ι)
    exact hnsum (h hA hB hC hD hDI rfl (1 / 2 : ℂ) hz)
  · intro h
    obtain ⟨hA, hB, hC, hD, hDI, hz, _, _, hsum⟩ := refuted_theorem_3_1_2b (ι := ι)
    exact h hA hB hC hD hDI rfl (2 : ℂ) hz hsum
  · intro h
    obtain ⟨hA, hB, hC, hD, hDI, hz, hspec, _, _, hnsum_norm⟩ := refuted_theorem_3_1_3 (ι := ι)
    exact hnsum_norm (h hA hB hC hD hDI rfl (1 : ℂ) hz hspec)
  · intro h
    obtain ⟨hA, hB, hC, hD, hDI, hpq, hz, _, _, hsum⟩ := refuted_theorem_3_1_4 (ι := ι)
    exact h hA hB hC hD hDI hpq (1 : ℂ) hz hsum

/-- **Bundled Case-2 Refutation of Theorem 3.1(2)–(4)** for any nonempty finite index type `ι`. -/
theorem refuted_theorem_3_1_of_nonempty [Nonempty ι] :
    ¬ (∀ {p q : ℕ} {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ},
        A.IsPositiveStable → B.IsPositiveStable →
        (∀ i, (C i).IsPositiveStable) → (∀ j, (D j).IsPositiveStable) →
        IsDenomInvertible D →
        ((p = q + 2 → ∀ z : ℂ,
          (‖z‖ < 1 → Summable (pRqTerm A B C D z)) ∧
          (1 < ‖z‖ → ¬ Summable (pRqTerm A B C D z))) ∧
         (p = q + 2 → ∀ z : ℂ, ‖z‖ = 1 →
          (∑ i : Fin p, (C i).spectralUpperRe < ∑ j : Fin q, (D j).spectralLowerRe) →
          Summable fun n : ℕ ↦ ‖pRqTerm A B C D z n‖) ∧
         (q + 2 < p → ∀ z : ℂ, z ≠ 0 → ¬ Summable (pRqTerm A B C D z)))) := by
  intro h
  exact refuted_theorem_3_1_parts_of_nonempty (ι := ι) |>.1
    fun hA hB hC hD hDI hpq z hz ↦ (h hA hB hC hD hDI).1 hpq z |>.1 hz

/-- **Bundled Case-2 Refutation of Theorem 3.1(2)–(4)** on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem refuted_theorem_3_1 :
    ¬ (∀ {p q : ℕ} {A B : Matrix (Fin 2) (Fin 2) ℂ}
        {C : Fin p → Matrix (Fin 2) (Fin 2) ℂ} {D : Fin q → Matrix (Fin 2) (Fin 2) ℂ},
        A.IsPositiveStable → B.IsPositiveStable →
        (∀ i, (C i).IsPositiveStable) → (∀ j, (D j).IsPositiveStable) →
        IsDenomInvertible D →
        ((p = q + 2 → ∀ z : ℂ,
          (‖z‖ < 1 → Summable (pRqTerm A B C D z)) ∧
          (1 < ‖z‖ → ¬ Summable (pRqTerm A B C D z))) ∧
         (p = q + 2 → ∀ z : ℂ, ‖z‖ = 1 →
          (∑ i : Fin p, (C i).spectralUpperRe < ∑ j : Fin q, (D j).spectralLowerRe) →
          Summable fun n : ℕ ↦ ‖pRqTerm A B C D z n‖) ∧
         (q + 2 < p → ∀ z : ℂ, z ≠ 0 → ¬ Summable (pRqTerm A B C D z)))) :=
  refuted_theorem_3_1_of_nonempty (ι := Fin 2)

end Theorem31Refutations

/-! ### 5. Disproof of Theorem 5.1 Proof Line 349 -/

section Theorem51ProofErratum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Disproof of Theorem 5.1 proof line 349** (`CiM-573-Dwivedi_Sanjhira.tex` L349):
for `p = 4, q = 2`, `A = (1 / 2) • 1`, `B = 1`, `C = ![1, 1, 1, 1]`, `D = ![1, 2 • 1]`, and
`z = 1 / 2`, all hypotheses of Theorem 5.1 hold (`A, B, C_i, D_j` positive stable,
`D_last - C_last = 1` positive stable, `C_last` commutes with every `D_j`, `p - 1 = (q - 1) + 2`,
and `‖z‖ < 1`), yet the truncated integrand series `n ↦ pRqTerm A B (C ∘ Fin.castSucc)
(D ∘ Fin.castSucc) z n` claimed to converge absolutely at L349 diverges. -/
theorem refuted_theorem_5_1_proof_line_349 [Nonempty ι] :
    let A : Matrix ι ι ℂ := (1 / 2 : ℂ) • 1
    let B : Matrix ι ι ℂ := 1
    let C : Fin 4 → Matrix ι ι ℂ := ![1, 1, 1, 1]
    let D : Fin 2 → Matrix ι ι ℂ := ![1, (2 : ℂ) • 1]
    let z : ℂ := 1 / 2
    A.IsPositiveStable ∧ B.IsPositiveStable ∧
      (∀ i, (C i).IsPositiveStable) ∧ (∀ j, (D j).IsPositiveStable) ∧
      IsDenomInvertible D ∧
      (D (Fin.last 1) - C (Fin.last 3)).IsPositiveStable ∧
      (∀ j, Commute (C (Fin.last 3)) (D j)) ∧
      ((3 : ℕ) = 1 + 2) ∧ ‖z‖ < 1 ∧
      ¬ Summable (pRqTerm A B (C ∘ Fin.castSucc) (D ∘ Fin.castSucc) z) ∧
      ¬ Summable fun n : ℕ ↦ ‖pRqTerm A B (C ∘ Fin.castSucc) (D ∘ Fin.castSucc) z n‖ := by
  intro A B C D z
  obtain ⟨hA, hB, _, _, _, hz, _, hnsum, hnsum_norm⟩ := refuted_theorem_3_1_2a (ι := ι)
  have hC4 : ∀ i : Fin 4, (C i).IsPositiveStable := fun i ↦ by fin_cases i <;> exact hB
  have hD2 : ∀ j : Fin 2, (D j).IsPositiveStable := fun j ↦ by
    fin_cases j
    · exact hB
    · exact isPositiveStable_smul_one_iff.mpr (by norm_num)
  have hDI : IsDenomInvertible D := IsDenomInvertible.of_isPositiveStable hD2
  have hDC : (D (Fin.last 1) - C (Fin.last 3)).IsPositiveStable := by
    have heq : D (Fin.last 1) - C (Fin.last 3) = (1 : Matrix ι ι ℂ) := by
      simp [D, C, Fin.last, two_smul]
    rw [heq]
    exact hB
  have hcomm : ∀ j : Fin 2, Commute (C (Fin.last 3)) (D j) := fun j ↦ by
    simp only [C, Fin.last]
    exact Commute.one_left (D j)
  have hCcast : C ∘ Fin.castSucc = ![1, 1, 1] := by
    ext1 i; fin_cases i <;> rfl
  have hDcast : D ∘ Fin.castSucc = ![1] := by
    ext1 j; fin_cases j; rfl
  rw [hCcast, hDcast]
  exact ⟨hA, hB, hC4, hD2, hDI, hDC, hcomm, rfl, hz, hnsum, hnsum_norm⟩

end Theorem51ProofErratum

end Papers.arxiv_2210_12354
