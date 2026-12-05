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

public import PaperLib.Analysis.BanachAlgebra.MittagLeffler
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Papers.arxiv_2210_12354.Convergence

/-!
# Special Functions and Matrix Polynomials as Particular Cases of ${}_pR_q(A, B; z)$

This module formalizes Section 7 and Figure 1 of Dwivedi–Sanjhira (`arXiv:2210.12354`):

1. **Hypergeometric matrix functions** (`L430–L441`): generalized `${}_{p}F_q` (`genHypergeom`),
   Gauss `${}_2F_1` (`gaussHypergeom`), and confluent `${}_1F_1` (`confluentHypergeom`), together
   with their `${}_pR_q` identifications and convergence corollaries.
2. **Generalized matrix $M$-series** (Eq. (4.2), `L442–L451`): `genMSeries`, `pRq_eq_genMSeries`,
   and convergence bounds.
3. **Mittag-Leffler and generalized matrix functions** (Eqs. (4.3)–(4.6), `L452–L484`):
   `mittagLefflerOneMat` ($E_A$), `mittagLefflerTwoMat` ($E_{A, B}$), `prabhakarMat`
   ($E_{A, B}^C$), and `salimMat` ($E_{A, B}^{C, D}$), their `${}_pR_q` reductions, entire
   convergence, and bridges to `Complex.{prabhakar,mittagLeffler,mittagLefflerOne}`,
   `Real.{mittagLeffler,mittagLefflerOne}`, and `NormedSpace.{mittagLeffler,mittagLefflerOne}`.
4. **Generalized Bessel–Maitland matrix function** (Eq. (e4.4), `L486–L494`):
   `besselMaitlandMat`, `pRq_eq_besselMaitlandMat`, and entire convergence.
5. **Matrix polynomials from Figure 1** (`L496–L553`): Jacobi (`jacobiMatrixPoly`), Legendre
   (`legendreMatrixPoly`), Gegenbauer (`gegenbauerMatrixPoly`), Chebyshev first/second kind
   (`chebyshevFirstMatrixPoly`, `chebyshevSecondMatrixPoly`), Konhauser (`konhauserMatrixPoly`,
   Eq. (7.12)), and Laguerre (`laguerreMatrixPoly`), including finite-sum polynomial forms,
   inter-family dependency theorems matching Figure 1, and Case-1 refutations
   (`refuted_legendre_free_B`, `refuted_gegenbauer_free_B`) of the free parameter $B$ in L531–L544.

## Source correspondence

* `CiM-573-Dwivedi_Sanjhira.tex` (Section 7 & Figure 1, L427–L555).

## Formalization Notes

In `arXiv:2210.12354` (L531–L544), the displayed formulas for the Legendre and Gegenbauer matrix
polynomials leave the second parameter $B$ in ${}_2R_1(\dots \mid 0, B; \frac{1-x}{2})$ arbitrary
rather than specifying $B = I$. See `refuted_legendre_free_B`, `refuted_gegenbauer_free_B`, and
`README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2210_12354

/-! ### 1. Scalar Pochhammer, Reciprocal Gamma, and Polynomial Truncation Helpers -/

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma ascPochhammer_eval_neg_nat_eq_zero :
    ∀ {m n : ℕ}, m < n → (ascPochhammer ℂ n).eval (-(m : ℂ)) = 0
  | _, 0, h => by omega
  | m, n + 1, h => by
    rw [ascPochhammer_succ_eval]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with hlt | rfl
    · rw [ascPochhammer_eval_neg_nat_eq_zero hlt, zero_mul]
    · simp

/-- When `m < n`, the matrix Pochhammer symbol `Matrix.pochhammer (-(m : ℂ) • 1) n` vanishes. -/
theorem pochhammer_neg_natCast_eq_zero_of_lt {m n : ℕ} (hmn : m < n) :
    Matrix.pochhammer (-(m : ℂ) • (1 : Matrix ι ι ℂ)) n = 0 := by
  rw [Matrix.pochhammer_scalar, ascPochhammer_eval_neg_nat_eq_zero hmn, zero_smul]

private lemma pRq_eq_sum_of_term_vanish {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} {z : ℂ} (N : ℕ)
    (hvan : ∀ n : ℕ, N < n → pRqTerm A B C D z n = 0) :
    pRq A B C D z = ∑ n ∈ Finset.range (N + 1), pRqTerm A B C D z n := by
  rw [pRq_def]
  exact tsum_eq_sum fun n hn ↦ hvan n (by simp only [Finset.mem_range, not_lt] at hn; omega)

/-- Whenever some numerator matrix parameter `C i₀` equals `-(m : ℂ) • 1`, `pRq A B C D z`
truncates to a finite polynomial sum over `Finset.range (m + 1)`. -/
theorem pRq_eq_sum_of_neg_natCast {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} {z : ℂ}
    (i₀ : Fin p) (m : ℕ) (hCi : C i₀ = -(m : ℂ) • 1) :
    pRq A B C D z = ∑ n ∈ Finset.range (m + 1), pRqTerm A B C D z n := by
  refine pRq_eq_sum_of_term_vanish m fun n hmn ↦ ?_
  rw [pRqTerm_def, pRqCoeff_def,
    orderedMatProd_eq_prefix_mul_suffix (fun i ↦ Matrix.pochhammer (C i) n) i₀,
    hCi, pochhammer_neg_natCast_eq_zero_of_lt hmn]
  simp

private lemma pochhammer_one_eq (n : ℕ) :
    Matrix.pochhammer (1 : Matrix ι ι ℂ) n = (n.factorial : ℂ) • (1 : Matrix ι ι ℂ) := by
  nth_rw 1 [← one_smul ℂ (1 : Matrix ι ι ℂ)]
  rw [Matrix.pochhammer_scalar, ascPochhammer_eval_one]

private lemma invGamma_one_add_nsmul (n : ℕ) :
    Matrix.invGamma (n • (1 : Matrix ι ι ℂ) + 1) =
      (n.factorial : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) := by
  nth_rw 2 [← one_smul ℂ (1 : Matrix ι ι ℂ)]
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← add_smul, Matrix.invGamma_scalar,
    Complex.Gamma_nat_eq_factorial]

private lemma pRqTerm_snoc_one {p q : ℕ} (A B : Matrix ι ι ℂ)
    (C : Fin p → Matrix ι ι ℂ) (D : Fin q → Matrix ι ι ℂ) (z : ℂ) (n : ℕ) :
    pRqTerm A B (Fin.snoc C 1) D z n =
      z ^ n • (Matrix.invGamma (n • A + B) *
        orderedMatProd (fun i : Fin p ↦ Matrix.pochhammer (C i) n) *
        orderedMatProd (fun j : Fin q ↦ (Matrix.pochhammer (D j) n)⁻¹)) := by
  rw [pRqTerm_def, pRqCoeff_def]
  nth_rw 1 [orderedMatProd_succ_right]
  simp_rw [Fin.snoc_castSucc]
  rw [Fin.snoc_last, pochhammer_one_eq]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
  congr 1
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_eq_mul_inv]
  field_simp [hfn]

private lemma isPositiveStable_scalar_mat {c : ℂ} (hc : 0 < c.re) :
    (c • (1 : Matrix ι ι ℂ)).IsPositiveStable := by
  have hsc : c • (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ ↦ c) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hsc, Matrix.isPositiveStable_diagonal_iff]
  exact fun _ ↦ hc

omit [Fintype ι] in
private lemma tsum_smul_one_eq (f : ℕ → ℂ) :
    (∑' n : ℕ, f n • (1 : Matrix ι ι ℂ)) = (∑' n : ℕ, f n) • (1 : Matrix ι ι ℂ) := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact Subsingleton.elim _ _
  · by_cases hf : Summable f
    · exact (hf.hasSum.smul_const (1 : Matrix ι ι ℂ)).tsum_eq
    · let ev : Matrix ι ι ℂ →L[ℂ] ℂ :=
        { toFun := fun M ↦ M i₀ i₀
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ by simp
          cont := continuous_apply_apply i₀ i₀ }
      have hM : ¬Summable fun n : ℕ ↦ f n • (1 : Matrix ι ι ℂ) := fun h ↦
        hf ((ev.summable h).congr fun n ↦ by change f n * (1 : Matrix ι ι ℂ) i₀ i₀ = f n; simp)
      rw [tsum_eq_zero_of_not_summable hM, tsum_eq_zero_of_not_summable hf, zero_smul]

private lemma ascPochhammer_eval_ofReal_c (n : ℕ) (r : ℝ) :
    (ascPochhammer ℂ n).eval (r : ℂ) = (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; rfl

end Helpers

/-! ### 2. Generalized, Gauss, and Confluent Hypergeometric Matrix Functions (`L430–L441`) -/

section Hypergeometric

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Generalized hypergeometric matrix function ${}_pF_q(C; D; z)$ (`arXiv:2210.12354`,
Section 7, `L430–L438`). -/
def genHypergeom {p q : ℕ} (C : Fin p → Matrix ι ι ℂ) (D : Fin q → Matrix ι ι ℂ)
    (z : ℂ) : Matrix ι ι ℂ :=
  ∑' n : ℕ, (z ^ n / (n.factorial : ℂ)) •
    (orderedMatProd (fun i : Fin p ↦ Matrix.pochhammer (C i) n) *
      orderedMatProd (fun j : Fin q ↦ (Matrix.pochhammer (D j) n)⁻¹))

/-- Definitional unfolding of `genHypergeom`. -/
theorem genHypergeom_def {p q : ℕ} (C : Fin p → Matrix ι ι ℂ)
    (D : Fin q → Matrix ι ι ℂ) (z : ℂ) :
    genHypergeom C D z =
      ∑' n : ℕ, (z ^ n / (n.factorial : ℂ)) •
        (orderedMatProd (fun i : Fin p ↦ Matrix.pochhammer (C i) n) *
          orderedMatProd (fun j : Fin q ↦ (Matrix.pochhammer (D j) n)⁻¹)) := by
  rw [genHypergeom]

/-- Gauss hypergeometric matrix function ${}_2F_1(A_1, B_1; C; z)$ (`arXiv:2210.12354`,
Section 7, `L439`). -/
def gaussHypergeom (A₁ B₁ C : Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  genHypergeom ![A₁, B₁] ![C] z

/-- Definitional unfolding of `gaussHypergeom`. -/
theorem gaussHypergeom_def (A₁ B₁ C : Matrix ι ι ℂ) (z : ℂ) :
    gaussHypergeom A₁ B₁ C z = genHypergeom ![A₁, B₁] ![C] z := by
  rw [gaussHypergeom]

/-- Confluent hypergeometric matrix function ${}_1F_1(A_1; C; z)$ (`arXiv:2210.12354`,
Section 7, `L440`). -/
def confluentHypergeom (A₁ C : Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  genHypergeom ![A₁] ![C] z

/-- Definitional unfolding of `confluentHypergeom`. -/
theorem confluentHypergeom_def (A₁ C : Matrix ι ι ℂ) (z : ℂ) :
    confluentHypergeom A₁ C z = genHypergeom ![A₁] ![C] z := by
  rw [confluentHypergeom]

private lemma pRqTerm_one_one_snoc_eq {p q : ℕ} (C : Fin p → Matrix ι ι ℂ)
    (D : Fin q → Matrix ι ι ℂ) (z : ℂ) (n : ℕ) :
    pRqTerm 1 1 (Fin.snoc C 1) D z n =
      (z ^ n / (n.factorial : ℂ)) •
        (orderedMatProd (fun i : Fin p ↦ Matrix.pochhammer (C i) n) *
          orderedMatProd (fun j : Fin q ↦ (Matrix.pochhammer (D j) n)⁻¹)) := by
  rw [pRqTerm_snoc_one, invGamma_one_add_nsmul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mul, smul_smul, div_eq_mul_inv, mul_comm (z ^ n)]

/-- Reduction of ${}_{p+1}R_q(C_1, \dots, C_p, I; D_1, \dots, D_q \mid I, I; z)$ to
`genHypergeom C D z` (`arXiv:2210.12354`, Section 7, `L431–L438`). -/
theorem pRq_eq_genHypergeom {p q : ℕ} (C : Fin p → Matrix ι ι ℂ)
    (D : Fin q → Matrix ι ι ℂ) (z : ℂ) :
    pRq 1 1 (Fin.snoc C 1) D z = genHypergeom C D z := by
  rw [pRq_def, genHypergeom_def]
  exact tsum_congr (pRqTerm_one_one_snoc_eq C D z)

/-- Reduction of ${}_3R_1(A_1, B_1, I; C \mid I, I; z)$ to `gaussHypergeom A₁ B₁ C z`
(`arXiv:2210.12354`, Section 7, `L439`). -/
theorem pRq_eq_gaussHypergeom (A₁ B₁ C : Matrix ι ι ℂ) (z : ℂ) :
    pRq 1 1 ![A₁, B₁, 1] ![C] z = gaussHypergeom A₁ B₁ C z := by
  have hsn : (![A₁, B₁, 1] : Fin 3 → Matrix ι ι ℂ) = Fin.snoc ![A₁, B₁] 1 := by
    ext i a b; fin_cases i <;> rfl
  rw [hsn, pRq_eq_genHypergeom, gaussHypergeom_def]

/-- Reduction of ${}_2R_1(A_1, I; C \mid I, I; z)$ to `confluentHypergeom A₁ C z`
(`arXiv:2210.12354`, Section 7, `L440`). -/
theorem pRq_eq_confluentHypergeom (A₁ C : Matrix ι ι ℂ) (z : ℂ) :
    pRq 1 1 ![A₁, 1] ![C] z = confluentHypergeom A₁ C z := by
  have hsn : (![A₁, 1] : Fin 2 → Matrix ι ι ℂ) = Fin.snoc ![A₁] 1 := by
    ext i a b; fin_cases i <;> rfl
  rw [hsn, pRq_eq_genHypergeom, confluentHypergeom_def]

/-- Entire absolute convergence of `genHypergeom C D z` when `p ≤ q` and each `D j` is positive
stable. -/
theorem summable_norm_genHypergeom_of_le {p q : ℕ} {C : Fin p → Matrix ι ι ℂ}
    {D : Fin q → Matrix ι ι ℂ} (hpq : p ≤ q) (hD : ∀ j, (D j).IsPositiveStable) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖(z ^ n / (n.factorial : ℂ)) •
      (orderedMatProd (fun i : Fin p ↦ Matrix.pochhammer (C i) n) *
        orderedMatProd (fun j : Fin q ↦ (Matrix.pochhammer (D j) n)⁻¹))‖ := by
  have h1 : (1 : Matrix ι ι ℂ).IsPositiveStable := by
    rw [← one_smul ℂ (1 : Matrix ι ι ℂ)]
    exact isPositiveStable_scalar_mat (by norm_num)
  refine (summable_norm_pRqTerm_of_le h1 hD (B := 1) (C := Fin.snoc C 1)
    (by omega) z).congr fun n ↦ ?_
  rw [pRqTerm_one_one_snoc_eq]

/-- Unit-disk absolute convergence of `genHypergeom C D z` when `p ≤ q + 1`, `‖z‖ < 1`, and
each `D j` is positive stable. -/
theorem summable_norm_genHypergeom_of_succ_le {p q : ℕ} {C : Fin p → Matrix ι ι ℂ}
    {D : Fin q → Matrix ι ι ℂ} (hpq : p ≤ q + 1) (hD : ∀ j, (D j).IsPositiveStable)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ ‖(z ^ n / (n.factorial : ℂ)) •
      (orderedMatProd (fun i : Fin p ↦ Matrix.pochhammer (C i) n) *
        orderedMatProd (fun j : Fin q ↦ (Matrix.pochhammer (D j) n)⁻¹))‖ := by
  have h1 : (1 : Matrix ι ι ℂ).IsPositiveStable := by
    rw [← one_smul ℂ (1 : Matrix ι ι ℂ)]
    exact isPositiveStable_scalar_mat (by norm_num)
  refine (summable_norm_pRqTerm_one_of_le h1 hD (C := Fin.snoc C 1) (by omega) hz).congr fun n ↦ ?_
  rw [pRqTerm_one_one_snoc_eq]

/-- Unit-disk absolute convergence of `gaussHypergeom A₁ B₁ C z` for positive-stable `C` and
`‖z‖ < 1`. -/
theorem summable_norm_gaussHypergeom (A₁ B₁ : Matrix ι ι ℂ) {C : Matrix ι ι ℂ}
    (hC : C.IsPositiveStable) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ ‖(z ^ n / (n.factorial : ℂ)) •
      (orderedMatProd (fun i : Fin 2 ↦ Matrix.pochhammer (![A₁, B₁] i) n) *
        orderedMatProd (fun j : Fin 1 ↦ (Matrix.pochhammer (![C] j) n)⁻¹))‖ :=
  summable_norm_genHypergeom_of_succ_le (C := ![A₁, B₁]) (D := ![C]) (by decide : 2 ≤ 1 + 1)
    (fun j ↦ by fin_cases j; exact hC) hz

/-- Entire absolute convergence of `confluentHypergeom A₁ C z` for positive-stable `C` and all
`z : ℂ`. -/
theorem summable_norm_confluentHypergeom (A₁ : Matrix ι ι ℂ) {C : Matrix ι ι ℂ}
    (hC : C.IsPositiveStable) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖(z ^ n / (n.factorial : ℂ)) •
      (orderedMatProd (fun i : Fin 1 ↦ Matrix.pochhammer (![A₁] i) n) *
        orderedMatProd (fun j : Fin 1 ↦ (Matrix.pochhammer (![C] j) n)⁻¹))‖ :=
  summable_norm_genHypergeom_of_le (C := ![A₁]) (D := ![C]) (by decide : 1 ≤ 1)
    (fun j ↦ by fin_cases j; exact hC) z

end Hypergeometric

/-! ### 3. Generalized Matrix $M$-Series (`L442–L451`, Eq. (4.2)) -/

section MSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Generalized matrix $M$-series ${}_pM_q^{(A, B)}(C; D; z)$ (`arXiv:2210.12354`, Section 7,
Eq. (4.2)). -/
def genMSeries {p q : ℕ} (A B : Matrix ι ι ℂ) (C : Fin p → Matrix ι ι ℂ)
    (D : Fin q → Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  ∑' n : ℕ, z ^ n • (Matrix.invGamma (n • A + B) *
    orderedMatProd (fun i : Fin p ↦ Matrix.pochhammer (C i) n) *
    orderedMatProd (fun j : Fin q ↦ (Matrix.pochhammer (D j) n)⁻¹))

/-- Definitional unfolding of `genMSeries`. -/
theorem genMSeries_def {p q : ℕ} (A B : Matrix ι ι ℂ) (C : Fin p → Matrix ι ι ℂ)
    (D : Fin q → Matrix ι ι ℂ) (z : ℂ) :
    genMSeries A B C D z =
      ∑' n : ℕ, z ^ n • (Matrix.invGamma (n • A + B) *
        orderedMatProd (fun i : Fin p ↦ Matrix.pochhammer (C i) n) *
        orderedMatProd (fun j : Fin q ↦ (Matrix.pochhammer (D j) n)⁻¹)) := by
  rw [genMSeries]

/-- Reduction of ${}_{p+1}R_q(C_1, \dots, C_p, I; D_1, \dots, D_q \mid A, B; z)$ to
`genMSeries A B C D z` (`arXiv:2210.12354`, Section 7, Eq. (4.2)). -/
theorem pRq_eq_genMSeries {p q : ℕ} (A B : Matrix ι ι ℂ) (C : Fin p → Matrix ι ι ℂ)
    (D : Fin q → Matrix ι ι ℂ) (z : ℂ) :
    pRq A B (Fin.snoc C 1) D z = genMSeries A B C D z := by
  rw [pRq_def, genMSeries_def]
  exact tsum_congr (pRqTerm_snoc_one A B C D z)

/-- Entire absolute convergence of `genMSeries A B C D z` when `p ≤ q` and `A, D j` are
positive stable. -/
theorem summable_norm_genMSeries_of_le {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ}
    (hpq : p ≤ q) (hA : A.IsPositiveStable) (hD : ∀ j, (D j).IsPositiveStable) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖z ^ n • (Matrix.invGamma (n • A + B) *
      orderedMatProd (fun i : Fin p ↦ Matrix.pochhammer (C i) n) *
      orderedMatProd (fun j : Fin q ↦ (Matrix.pochhammer (D j) n)⁻¹))‖ := by
  refine (summable_norm_pRqTerm_of_le hA hD (C := Fin.snoc C 1) (B := B)
    (by omega) z).congr fun n ↦ ?_
  rw [pRqTerm_snoc_one]

/-- Unit-disk absolute convergence of `genMSeries 1 B C D z` when `p ≤ q + 1`, `B, D j` are
positive stable, and `‖z‖ < 1`. -/
theorem summable_norm_genMSeries_one_of_le {p q : ℕ} {B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ}
    (hpq : p ≤ q + 1) (hB : B.IsPositiveStable) (hD : ∀ j, (D j).IsPositiveStable)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ ‖z ^ n • (Matrix.invGamma (n • (1 : Matrix ι ι ℂ) + B) *
      orderedMatProd (fun i : Fin p ↦ Matrix.pochhammer (C i) n) *
      orderedMatProd (fun j : Fin q ↦ (Matrix.pochhammer (D j) n)⁻¹))‖ := by
  refine (summable_norm_pRqTerm_one_of_le hB hD (C := Fin.snoc C 1) (by omega) hz).congr fun n ↦ ?_
  rw [pRqTerm_snoc_one]

end MSeries

/-! ### 4. Mittag-Leffler, Prabhakar, Salim, and Bessel–Maitland Matrix Functions (`L452–L494`) -/

section MittagLefflerAndBessel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One-parameter matrix Mittag-Leffler function $E_A(z) = \sum_{n \ge 0} \Gamma^{-1}(n A + I)
z^n$ (`arXiv:2210.12354`, Section 7, Eq. (4.3)). -/
def mittagLefflerOneMat (A : Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  ∑' n : ℕ, z ^ n • Matrix.invGamma (n • A + 1)

/-- Definitional unfolding of `mittagLefflerOneMat`. -/
theorem mittagLefflerOneMat_def (A : Matrix ι ι ℂ) (z : ℂ) :
    mittagLefflerOneMat A z = ∑' n : ℕ, z ^ n • Matrix.invGamma (n • A + 1) := by
  rw [mittagLefflerOneMat]

/-- Two-parameter matrix Mittag-Leffler (Wiman) function $E_{A, B}(z) = \sum_{n \ge 0}
\Gamma^{-1}(n A + B) z^n$ (`arXiv:2210.12354`, Section 7, Eq. (4.4)). -/
def mittagLefflerTwoMat (A B : Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  ∑' n : ℕ, z ^ n • Matrix.invGamma (n • A + B)

/-- Definitional unfolding of `mittagLefflerTwoMat`. -/
theorem mittagLefflerTwoMat_def (A B : Matrix ι ι ℂ) (z : ℂ) :
    mittagLefflerTwoMat A B z = ∑' n : ℕ, z ^ n • Matrix.invGamma (n • A + B) := by
  rw [mittagLefflerTwoMat]

/-- Three-parameter matrix Mittag-Leffler (Prabhakar) function $E_{A, B}^C(z) = \sum_{n \ge 0}
\Gamma^{-1}(n A + B) (C)_n z^n / n!$ (`arXiv:2210.12354`, Section 7, Eq. (4.5)). -/
def prabhakarMat (A B C : Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  ∑' n : ℕ, (z ^ n / (n.factorial : ℂ)) • (Matrix.invGamma (n • A + B) * Matrix.pochhammer C n)

/-- Definitional unfolding of `prabhakarMat`. -/
theorem prabhakarMat_def (A B C : Matrix ι ι ℂ) (z : ℂ) :
    prabhakarMat A B C z =
      ∑' n : ℕ, (z ^ n / (n.factorial : ℂ)) •
        (Matrix.invGamma (n • A + B) * Matrix.pochhammer C n) := by
  rw [prabhakarMat]

/-- Four-parameter matrix Mittag-Leffler (Salim) function $E_{A, B}^{C, D}(z) = \sum_{n \ge 0}
\Gamma^{-1}(n A + B) (C)_n (D)_n^{-1} z^n$ (`arXiv:2210.12354`, Section 7, Eq. (4.6)). -/
def salimMat (A B C D : Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  ∑' n : ℕ, z ^ n •
    (Matrix.invGamma (n • A + B) * Matrix.pochhammer C n * (Matrix.pochhammer D n)⁻¹)

/-- Definitional unfolding of `salimMat`. -/
theorem salimMat_def (A B C D : Matrix ι ι ℂ) (z : ℂ) :
    salimMat A B C D z =
      ∑' n : ℕ, z ^ n •
        (Matrix.invGamma (n • A + B) * Matrix.pochhammer C n * (Matrix.pochhammer D n)⁻¹) := by
  rw [salimMat]

/-- Reduction $E_A(z) = E_{A, I}(z)$. -/
theorem mittagLefflerOneMat_eq_mittagLefflerTwoMat (A : Matrix ι ι ℂ) (z : ℂ) :
    mittagLefflerOneMat A z = mittagLefflerTwoMat A 1 z := by
  rw [mittagLefflerOneMat_def, mittagLefflerTwoMat_def]

/-- Reduction ${}_1R_0(I; - \mid A, B; z) = E_{A, B}(z)$ (`arXiv:2210.12354`, Eq. (4.4)). -/
theorem pRq_eq_mittagLefflerTwoMat (A B : Matrix ι ι ℂ) (z : ℂ) :
    pRq A B ![1] ![] z = mittagLefflerTwoMat A B z := by
  have hsn : (![1] : Fin 1 → Matrix ι ι ℂ) = Fin.snoc ![] 1 := by
    ext i a b; fin_cases i; rfl
  rw [hsn, pRq_eq_genMSeries, genMSeries_def, mittagLefflerTwoMat_def]
  refine tsum_congr fun n ↦ ?_
  rw [orderedMatProd_zero, orderedMatProd_zero, Matrix.mul_one, Matrix.mul_one]

/-- Reduction ${}_1R_0(I; - \mid A, I; z) = E_A(z)$ (`arXiv:2210.12354`, Eq. (4.3)). -/
theorem pRq_eq_mittagLefflerOneMat (A : Matrix ι ι ℂ) (z : ℂ) :
    pRq A 1 ![1] ![] z = mittagLefflerOneMat A z := by
  rw [mittagLefflerOneMat_eq_mittagLefflerTwoMat, pRq_eq_mittagLefflerTwoMat]

/-- Reduction ${}_1R_0(C; - \mid A, B; z) = E_{A, B}^C(z)$ (`arXiv:2210.12354`, Eq. (4.5)). -/
theorem pRq_eq_prabhakarMat (A B C : Matrix ι ι ℂ) (z : ℂ) :
    pRq A B ![C] ![] z = prabhakarMat A B C z := by
  rw [pRq_def, prabhakarMat_def]
  refine tsum_congr fun n ↦ ?_
  rw [pRqTerm_def, pRqCoeff_def, orderedMatProd_one, orderedMatProd_zero, Matrix.mul_one,
    Matrix.cons_val_zero]

/-- Reduction ${}_2R_1(C, I; D \mid A, B; z) = E_{A, B}^{C, D}(z)$
(`arXiv:2210.12354`, Eq. (4.6)). -/
theorem pRq_eq_salimMat (A B C D : Matrix ι ι ℂ) (z : ℂ) :
    pRq A B ![C, 1] ![D] z = salimMat A B C D z := by
  have hsn : (![C, 1] : Fin 2 → Matrix ι ι ℂ) = Fin.snoc ![C] 1 := by
    ext i a b; fin_cases i <;> rfl
  rw [hsn, pRq_eq_genMSeries, genMSeries_def, salimMat_def]
  refine tsum_congr fun n ↦ ?_
  rw [orderedMatProd_one, orderedMatProd_one, Matrix.cons_val_zero, Matrix.cons_val_zero]

/-- Entire absolute convergence of `mittagLefflerTwoMat A B z` for positive-stable `A`. -/
theorem summable_norm_mittagLefflerTwoMat {A : Matrix ι ι ℂ} (hA : A.IsPositiveStable)
    (B : Matrix ι ι ℂ) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖z ^ n • Matrix.invGamma (n • A + B)‖ := by
  refine (summable_norm_genMSeries_of_le (p := 0) (q := 0) le_rfl hA
    (fun j ↦ Fin.elim0 j) (C := ![]) (D := ![]) (B := B) z).congr fun n ↦ ?_
  rw [orderedMatProd_zero, orderedMatProd_zero, Matrix.mul_one, Matrix.mul_one]

/-- Entire absolute convergence of `mittagLefflerOneMat A z` for positive-stable `A`. -/
theorem summable_norm_mittagLefflerOneMat {A : Matrix ι ι ℂ} (hA : A.IsPositiveStable)
    (z : ℂ) :
    Summable fun n : ℕ ↦ ‖z ^ n • Matrix.invGamma (n • A + 1)‖ :=
  summable_norm_mittagLefflerTwoMat hA 1 z

/-- Entire absolute convergence of `prabhakarMat A B C z` for positive-stable `A`. -/
theorem summable_norm_prabhakarMat {A : Matrix ι ι ℂ} (hA : A.IsPositiveStable)
    (B C : Matrix ι ι ℂ) (z : ℂ) :
    Summable fun n : ℕ ↦
      ‖(z ^ n / (n.factorial : ℂ)) • (Matrix.invGamma (n • A + B) * Matrix.pochhammer C n)‖ := by
  refine (summable_norm_pRqTerm_of_le (p := 1) (q := 0) hA (fun j ↦ Fin.elim0 j)
    (by decide) (C := ![C]) (D := ![]) (B := B) z).congr fun n ↦ ?_
  rw [pRqTerm_def, pRqCoeff_def, orderedMatProd_one, orderedMatProd_zero, Matrix.mul_one,
    Matrix.cons_val_zero]

/-- Entire absolute convergence of `salimMat A B C D z` for positive-stable `A` and `D`. -/
theorem summable_norm_salimMat {A : Matrix ι ι ℂ} (hA : A.IsPositiveStable)
    (B C : Matrix ι ι ℂ) {D : Matrix ι ι ℂ} (hD : D.IsPositiveStable) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖z ^ n •
      (Matrix.invGamma (n • A + B) * Matrix.pochhammer C n * (Matrix.pochhammer D n)⁻¹)‖ := by
  refine (summable_norm_genMSeries_of_le (p := 1) (q := 1) le_rfl hA
    (fun j ↦ by fin_cases j; exact hD) (C := ![C]) (D := ![D]) (B := B) z).congr fun n ↦ ?_
  rw [orderedMatProd_one, orderedMatProd_one, Matrix.cons_val_zero, Matrix.cons_val_zero]

/-- Scalar evaluation of `prabhakarMat` matching `Complex.prabhakar`. -/
theorem prabhakarMat_scalar (α β γ z : ℂ) :
    prabhakarMat (α • (1 : Matrix ι ι ℂ)) (β • 1) (γ • 1) z =
      Complex.prabhakar α β γ z • (1 : Matrix ι ι ℂ) := by
  rw [prabhakarMat_def, Complex.prabhakar_def, ← tsum_smul_one_eq]
  refine tsum_congr fun n ↦ ?_
  have hAB : n • (α • (1 : Matrix ι ι ℂ)) + β • 1 = (α * n + β) • (1 : Matrix ι ι ℂ) := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← add_smul, mul_comm α]
  rw [hAB, Matrix.invGamma_scalar, Matrix.pochhammer_scalar]
  simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]
  congr 1; ring

/-- Scalar evaluation of `mittagLefflerTwoMat` matching `Complex.mittagLeffler`. -/
theorem mittagLefflerTwoMat_scalar (α β z : ℂ) :
    mittagLefflerTwoMat (α • (1 : Matrix ι ι ℂ)) (β • 1) z =
      Complex.mittagLeffler α β z • (1 : Matrix ι ι ℂ) := by
  rw [← Complex.prabhakar_one_gamma, ← prabhakarMat_scalar, prabhakarMat_def,
    mittagLefflerTwoMat_def]
  refine tsum_congr fun n ↦ ?_
  rw [one_smul, pochhammer_one_eq, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  congr 1
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfn]

/-- Scalar evaluation of `mittagLefflerOneMat` matching `Complex.mittagLefflerOne`. -/
theorem mittagLefflerOneMat_scalar (α z : ℂ) :
    mittagLefflerOneMat (α • (1 : Matrix ι ι ℂ)) z =
      Complex.mittagLefflerOne α z • (1 : Matrix ι ι ℂ) := by
  rw [mittagLefflerOneMat_eq_mittagLefflerTwoMat, Complex.mittagLefflerOne_def]
  conv_lhs => arg 2; rw [← one_smul ℂ (1 : Matrix ι ι ℂ)]
  rw [mittagLefflerTwoMat_scalar]

/-- Bridge on real scalar parameters between `mittagLefflerTwoMat`, `Real.mittagLeffler`, and
`NormedSpace.mittagLeffler` on `Matrix ι ι ℝ`. -/
theorem mittagLefflerTwoMat_ofReal_scalar (α β x : ℝ) :
    mittagLefflerTwoMat ((α : ℂ) • (1 : Matrix ι ι ℂ)) ((β : ℂ) • 1) (x : ℂ) =
      (NormedSpace.mittagLeffler α β (x • (1 : Matrix ι ι ℝ))).map Complex.ofReal := by
  rw [mittagLefflerTwoMat_scalar, Matrix.mittagLeffler_smul_one, ← Complex.ofReal_mittagLeffler]
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Bridge on real scalar parameters between `mittagLefflerOneMat`, `Real.mittagLefflerOne`, and
`NormedSpace.mittagLefflerOne` on `Matrix ι ι ℝ`. -/
theorem mittagLefflerOneMat_ofReal_scalar (α x : ℝ) :
    mittagLefflerOneMat ((α : ℂ) • (1 : Matrix ι ι ℂ)) (x : ℂ) =
      (NormedSpace.mittagLefflerOne α (x • (1 : Matrix ι ι ℝ))).map Complex.ofReal := by
  rw [mittagLefflerOneMat_eq_mittagLefflerTwoMat, NormedSpace.mittagLefflerOne_def]
  conv_lhs => arg 2; rw [show (1 : Matrix ι ι ℂ) = ((1 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) by simp]
  rw [mittagLefflerTwoMat_ofReal_scalar]

/-- Bridge between `NormedSpace.mittagLeffler` on `Matrix ι ι ℂ` and `mittagLefflerTwoMat` on
scalar matrices. -/
theorem normedSpace_mittagLeffler_smul_one_eq (α β : ℝ) (z : ℂ) :
    NormedSpace.mittagLeffler α β (z • (1 : Matrix ι ι ℂ)) =
      mittagLefflerTwoMat ((α : ℂ) • 1) ((β : ℂ) • 1) z := by
  rw [NormedSpace.mittagLeffler_def, mittagLefflerTwoMat_scalar, Complex.mittagLeffler_def,
    ← tsum_smul_one_eq]
  refine tsum_congr fun n ↦ ?_
  have hpow : (z • (1 : Matrix ι ι ℂ)) ^ n = z ^ n • (1 : Matrix ι ι ℂ) := by
    rw [smul_pow, one_pow]
  have hG : (Real.Gamma (α * n + β) : ℂ) = Complex.Gamma ((α : ℂ) * n + (β : ℂ)) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  rw [hpow, ← Complex.coe_smul, smul_smul, Complex.ofReal_inv, hG, inv_mul_eq_div]

/-- Generalized Bessel–Maitland matrix function $J_A^B(z) = \sum_{n \ge 0} \Gamma^{-1}(n A + B + I)
(-z)^n / n!$ (`arXiv:2210.12354`, Section 7, Eq. (e4.4)). -/
def besselMaitlandMat (A B : Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  ∑' n : ℕ, ((-z) ^ n / (n.factorial : ℂ)) • Matrix.invGamma (n • A + (B + 1))

/-- Definitional unfolding of `besselMaitlandMat`. -/
theorem besselMaitlandMat_def (A B : Matrix ι ι ℂ) (z : ℂ) :
    besselMaitlandMat A B z =
      ∑' n : ℕ, ((-z) ^ n / (n.factorial : ℂ)) • Matrix.invGamma (n • A + (B + 1)) := by
  rw [besselMaitlandMat]

/-- Reduction ${}_0R_0(-; - \mid A, B + I; -z) = J_A^B(z)$ (`arXiv:2210.12354`, Eq. (e4.4)). -/
theorem pRq_eq_besselMaitlandMat (A B : Matrix ι ι ℂ) (z : ℂ) :
    pRq A (B + 1) ![] ![] (-z) = besselMaitlandMat A B z := by
  rw [pRq_def, besselMaitlandMat_def]
  refine tsum_congr fun n ↦ ?_
  rw [pRqTerm_def, pRqCoeff_def, orderedMatProd_zero, orderedMatProd_zero, Matrix.mul_one,
    Matrix.mul_one]

/-- Entire absolute convergence of `besselMaitlandMat A B z` for positive-stable `A`. -/
theorem summable_norm_besselMaitlandMat {A : Matrix ι ι ℂ} (hA : A.IsPositiveStable)
    (B : Matrix ι ι ℂ) (z : ℂ) :
    Summable fun n : ℕ ↦
      ‖((-z) ^ n / (n.factorial : ℂ)) • Matrix.invGamma (n • A + (B + 1))‖ := by
  refine (summable_norm_pRqTerm_of_le (p := 0) (q := 0) hA (fun j ↦ Fin.elim0 j)
    (by decide) (C := ![]) (D := ![]) (B := B + 1) (-z)).congr fun n ↦ ?_
  rw [pRqTerm_def, pRqCoeff_def, orderedMatProd_zero, orderedMatProd_zero, Matrix.mul_one,
    Matrix.mul_one]

end MittagLefflerAndBessel

/-! ### 5. Figure 1 Matrix Polynomials and Case-1 Errata (`L496–L553`) -/

section MatrixPolynomials

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Jacobi matrix polynomial $P_k^{(A, C)}(x)$ expressed via ${}_2R_1$ (`arXiv:2210.12354`,
Section 7, `L525–L530`). -/
def jacobiMatrixPoly (k : ℕ) (A C : Matrix ι ι ℂ) (x : ℂ) : Matrix ι ι ℂ :=
  ((-1 : ℂ) ^ k / (k.factorial : ℂ)) •
    (pRq 0 (C + 1) ![A + C + ((k + 1 : ℕ) : ℂ) • 1, -((k : ℕ) : ℂ) • 1] ![C + 1] ((1 + x) / 2) *
      Matrix.gamma (C + ((k + 1 : ℕ) : ℂ) • 1))

/-- Definitional unfolding of `jacobiMatrixPoly`. -/
theorem jacobiMatrixPoly_def (k : ℕ) (A C : Matrix ι ι ℂ) (x : ℂ) :
    jacobiMatrixPoly k A C x =
      ((-1 : ℂ) ^ k / (k.factorial : ℂ)) •
        (pRq 0 (C + 1) ![A + C + ((k + 1 : ℕ) : ℂ) • 1, -((k : ℕ) : ℂ) • 1] ![C + 1]
            ((1 + x) / 2) *
          Matrix.gamma (C + ((k + 1 : ℕ) : ℂ) • 1)) := by
  rw [jacobiMatrixPoly]

/-- Finite polynomial sum representation of `jacobiMatrixPoly k A C x`. -/
theorem jacobiMatrixPoly_eq_sum (k : ℕ) (A C : Matrix ι ι ℂ) (x : ℂ) :
    jacobiMatrixPoly k A C x =
      ((-1 : ℂ) ^ k / (k.factorial : ℂ)) •
        ((∑ n ∈ Finset.range (k + 1), pRqTerm 0 (C + 1)
            ![A + C + ((k + 1 : ℕ) : ℂ) • 1, -((k : ℕ) : ℂ) • 1] ![C + 1] ((1 + x) / 2) n) *
          Matrix.gamma (C + ((k + 1 : ℕ) : ℂ) • 1)) := by
  rw [jacobiMatrixPoly_def,
    pRq_eq_sum_of_neg_natCast (i₀ := 1) k (by simp)]

/-- Value of `jacobiMatrixPoly k A C` at `x = -1` when `C + 1` is positive stable:
$P_k^{(A, C)}(-1) = \frac{(-1)^k}{k!} (C + I)_k$. -/
theorem jacobiMatrixPoly_at_neg_one (k : ℕ) (A : Matrix ι ι ℂ) {C : Matrix ι ι ℂ}
    (hC1 : (C + 1).IsPositiveStable) :
    jacobiMatrixPoly k A C (-1) =
      ((-1 : ℂ) ^ k / (k.factorial : ℂ)) • Matrix.pochhammer (C + 1) k := by
  rw [jacobiMatrixPoly_def, show (1 + (-1 : ℂ)) / 2 = 0 by norm_num, pRq_zero, Nat.cast_add,
    Nat.cast_one, add_smul, one_smul, ← add_assoc C ((k : ℂ) • 1) 1, add_right_comm C _ 1,
    ← Matrix.pochhammer_eq_invGamma_mul_gamma hC1.spectrum_ne_neg_natCast k]

/-- **Case-1 refutation of the free parameter `B` in the Legendre matrix polynomial formula**
(`arXiv:2210.12354`, Section 7, `L531–L537`): leaving `B` unspecified in
`{}_2R_1((k+1)I, -kI; D \mid 0, B; \frac{1-x}{2})` makes the right-hand side depend on `B` (for
example, `B = 1` gives `1` while `B = 3 • 1` gives `(1 / 2) • 1` at `k = 0`, `x = 1`, `D = 1`). -/
theorem refuted_legendre_free_B :
    let D : Matrix (Fin 1) (Fin 1) ℂ := 1
    let B₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let B₂ : Matrix (Fin 1) (Fin 1) ℂ := (3 : ℂ) • 1
    pRq 0 B₁ ![((0 + 1 : ℕ) : ℂ) • 1, -((0 : ℕ) : ℂ) • 1] ![D] ((1 - (1 : ℂ)) / 2) ≠
      pRq 0 B₂ ![((0 + 1 : ℕ) : ℂ) • 1, -((0 : ℕ) : ℂ) • 1] ![D] ((1 - (1 : ℂ)) / 2) := by
  dsimp only
  rw [show (1 - (1 : ℂ)) / 2 = 0 by norm_num, pRq_zero, pRq_zero, Matrix.invGamma_one,
    Matrix.invGamma_scalar, show (3 : ℂ) = ((2 : ℕ) : ℂ) + 1 by norm_num,
    Complex.Gamma_nat_eq_factorial]
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) heq
  norm_num at h00

/-- Repaired Legendre matrix polynomial $P_k(x, D)$ with the missing parameter fixed to $B = I$
(`arXiv:2210.12354`, Section 7, repaired `L531–L537`). -/
def legendreMatrixPoly (k : ℕ) (D : Matrix ι ι ℂ) (x : ℂ) : Matrix ι ι ℂ :=
  pRq 0 1 ![((k + 1 : ℕ) : ℂ) • 1, -((k : ℕ) : ℂ) • 1] ![D] ((1 - x) / 2)

/-- Definitional unfolding of `legendreMatrixPoly`. -/
theorem legendreMatrixPoly_def (k : ℕ) (D : Matrix ι ι ℂ) (x : ℂ) :
    legendreMatrixPoly k D x =
      pRq 0 1 ![((k + 1 : ℕ) : ℂ) • 1, -((k : ℕ) : ℂ) • 1] ![D] ((1 - x) / 2) := by
  rw [legendreMatrixPoly]

/-- Finite polynomial sum representation of `legendreMatrixPoly k D x`. -/
theorem legendreMatrixPoly_eq_sum (k : ℕ) (D : Matrix ι ι ℂ) (x : ℂ) :
    legendreMatrixPoly k D x =
      ∑ n ∈ Finset.range (k + 1),
        pRqTerm 0 1 ![((k + 1 : ℕ) : ℂ) • 1, -((k : ℕ) : ℂ) • 1] ![D] ((1 - x) / 2) n := by
  rw [legendreMatrixPoly_def, pRq_eq_sum_of_neg_natCast (i₀ := 1) k (by simp)]

/-- Endpoint normalization `legendreMatrixPoly k D 1 = 1`. -/
@[simp]
theorem legendreMatrixPoly_at_one (k : ℕ) (D : Matrix ι ι ℂ) :
    legendreMatrixPoly k D 1 = 1 := by
  rw [legendreMatrixPoly_def, sub_self, zero_div, pRq_zero, Matrix.invGamma_one]

private lemma shiftedLegendre_term_eq (k n : ℕ) (hn : n ≤ k) :
    (ascPochhammer ℂ n).eval ((k + 1 : ℕ) : ℂ) * (ascPochhammer ℂ n).eval (-(k : ℂ)) =
      (-1 : ℂ) ^ n * ((k.choose n : ℂ) * ((k + n).choose k : ℂ)) * (n.factorial : ℂ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnk : n ≤ k := Nat.le_of_succ_le hn
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_mul_mul_comm, ih hnk]
    have h1 : ((k + 1 : ℕ) : ℂ) + (n : ℂ) = ((k + n + 1 : ℕ) : ℂ) := by push_cast; ring
    have h2 : -(k : ℂ) + (n : ℂ) = -((k - n : ℕ) : ℂ) := by
      rw [Nat.cast_sub hnk]; ring
    have hch : k.choose (n + 1) * (k + (n + 1)).choose k * (n + 1) ^ 2 =
        k.choose n * (k + n).choose k * (k + n + 1) * (k - n) := by
      have h1' : k.choose (n + 1) * (n + 1) = k.choose n * (k - n) := by
        have hmul : k.choose (n + 1) * (n + 1) * (n.factorial * (k - (n + 1)).factorial) =
            k.choose n * (k - n) * (n.factorial * (k - (n + 1)).factorial) := by
          have ha := Nat.choose_mul_factorial_mul_factorial hn
          have hb := Nat.choose_mul_factorial_mul_factorial hnk
          have hsub : k - n = (k - (n + 1)) + 1 := by omega
          calc k.choose (n + 1) * (n + 1) * (n.factorial * (k - (n + 1)).factorial)
              = k.choose (n + 1) * ((n + 1) * n.factorial) * (k - (n + 1)).factorial := by ring
            _ = k.choose (n + 1) * (n + 1).factorial * (k - (n + 1)).factorial := by
                rw [Nat.factorial_succ]
            _ = k.factorial := ha
            _ = k.choose n * n.factorial * (k - n).factorial := hb.symm
            _ = k.choose n * n.factorial * ((k - n) * (k - (n + 1)).factorial) := by
                rw [hsub, Nat.factorial_succ]
            _ = k.choose n * (k - n) * (n.factorial * (k - (n + 1)).factorial) := by ring
        exact Nat.eq_of_mul_eq_mul_right
          (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hmul
      have h2' : (k + n + 1).choose k * (n + 1) = (k + n).choose k * (k + n + 1) := by
        have hmul : (k + n + 1).choose k * (n + 1) * (k.factorial * n.factorial) =
            (k + n).choose k * (k + n + 1) * (k.factorial * n.factorial) := by
          have ha := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ k + n + 1)
          have hb := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ k + n)
          rw [show k + n + 1 - k = n + 1 by omega, Nat.factorial_succ n] at ha
          rw [show k + n - k = n by omega] at hb
          calc (k + n + 1).choose k * (n + 1) * (k.factorial * n.factorial)
              = (k + n + 1).choose k * k.factorial * ((n + 1) * n.factorial) := by ring
            _ = (k + n + 1).factorial := ha
            _ = (k + n + 1) * (k + n).factorial := Nat.factorial_succ (k + n)
            _ = (k + n + 1) * ((k + n).choose k * k.factorial * n.factorial) := by rw [← hb]
            _ = (k + n).choose k * (k + n + 1) * (k.factorial * n.factorial) := by ring
        exact Nat.eq_of_mul_eq_mul_right
          (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hmul
      calc k.choose (n + 1) * (k + (n + 1)).choose k * (n + 1) ^ 2
          = (k.choose (n + 1) * (n + 1)) * ((k + n + 1).choose k * (n + 1)) := by
            rw [Nat.add_assoc]; ring
        _ = (k.choose n * (k - n)) * ((k + n).choose k * (k + n + 1)) := by rw [h1', h2']
        _ = k.choose n * (k + n).choose k * (k + n + 1) * (k - n) := by ring
    have hch_c : (k.choose (n + 1) : ℂ) * ((k + (n + 1)).choose k : ℂ) *
          ((n + 1 : ℕ) : ℂ) ^ 2 =
        (k.choose n : ℂ) * ((k + n).choose k : ℂ) * ((k + n + 1 : ℕ) : ℂ) *
          ((k - n : ℕ) : ℂ) := by exact_mod_cast hch
    rw [h1, h2, Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ (-1 : ℂ)]
    calc (-1 : ℂ) ^ n * ((k.choose n : ℂ) * ((k + n).choose k : ℂ)) * (n.factorial : ℂ) ^ 2 *
          (((k + n + 1 : ℕ) : ℂ) * -((k - n : ℕ) : ℂ))
        = (-1 : ℂ) ^ n * (-1) *
            ((k.choose n : ℂ) * ((k + n).choose k : ℂ) * ((k + n + 1 : ℕ) : ℂ) *
              ((k - n : ℕ) : ℂ)) * (n.factorial : ℂ) ^ 2 := by ring
      _ = (-1 : ℂ) ^ n * (-1) *
            ((k.choose (n + 1) : ℂ) * ((k + (n + 1)).choose k : ℂ) * ((n + 1 : ℕ) : ℂ) ^ 2) *
            (n.factorial : ℂ) ^ 2 := by rw [← hch_c]
      _ = (-1 : ℂ) ^ n * (-1) * ((k.choose (n + 1) : ℂ) * ((k + (n + 1)).choose k : ℂ)) *
            (((n + 1 : ℕ) : ℂ) ^ 2 * (n.factorial : ℂ) ^ 2) := by ring

private lemma pRq_legendre_eq_shiftedLegendre (k : ℕ) (u : ℂ) :
    pRq 0 1 ![((k + 1 : ℕ) : ℂ) • 1, -((k : ℕ) : ℂ) • 1] ![1] u =
      Polynomial.aeval u (Polynomial.shiftedLegendre k) • (1 : Matrix ι ι ℂ) := by
  rw [pRq_eq_sum_of_neg_natCast (i₀ := 1) k (by simp), Polynomial.shiftedLegendre, map_sum,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [pRqTerm_def, pRqCoeff_def, smul_zero, zero_add, Matrix.invGamma_one, Matrix.one_mul,
    orderedMatProd_two, orderedMatProd_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Matrix.pochhammer_scalar, Matrix.pochhammer_scalar, pochhammer_one_eq]
  have hinv : ((n.factorial : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ =
      (n.factorial : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) := by
    have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hfn, one_smul]
  rw [hinv]
  simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]
  rw [mul_comm ((ascPochhammer ℂ n).eval (-(k : ℂ))), shiftedLegendre_term_eq k n hnk]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, Polynomial.aeval_X]
  congr 1
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfn]

/-- Identification of `legendreMatrixPoly k 1 x` with Mathlib's `Polynomial.shiftedLegendre k`
evaluated at `(1 - x) / 2`. -/
theorem legendreMatrixPoly_eq_shiftedLegendre (k : ℕ) (x : ℂ) :
    legendreMatrixPoly k 1 x =
      Polynomial.aeval ((1 - x) / 2) (Polynomial.shiftedLegendre k) • (1 : Matrix ι ι ℂ) := by
  rw [legendreMatrixPoly_def, pRq_legendre_eq_shiftedLegendre]

/-- Figure 1 reduction `Jacobi -> Legendre`: `jacobiMatrixPoly k 0 0 x = legendreMatrixPoly k 1 x`.
-/
theorem jacobiMatrixPoly_zero_zero_eq_legendre (k : ℕ) (x : ℂ) :
    jacobiMatrixPoly (ι := ι) k 0 0 x = legendreMatrixPoly k 1 x := by
  have hgam : Matrix.gamma (((k + 1 : ℕ) : ℂ) • (1 : Matrix ι ι ℂ)) = (k.factorial : ℂ) • 1 := by
    rw [Matrix.gamma_scalar (fun m hm ↦ by
      have := congrArg Complex.re hm; simp at this
      linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]),
      Nat.cast_add, Nat.cast_one, Complex.Gamma_nat_eq_factorial]
  rw [jacobiMatrixPoly_def]
  simp only [zero_add]
  rw [hgam, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [div_mul_cancel₀ _ hfac, pRq_legendre_eq_shiftedLegendre,
    legendreMatrixPoly_eq_shiftedLegendre, smul_smul,
    Polynomial.shiftedLegendre_eval_symm k ((1 - x) / 2),
    show 1 - (1 - x) / 2 = (1 + x) / 2 by ring]

/-- Direct reflection symmetry between `jacobiMatrixPoly k 0 0 (-x)` and
`legendreMatrixPoly k 1 x`. -/
theorem jacobiMatrixPoly_zero_zero_neg_eq_legendre (k : ℕ) (x : ℂ) :
    jacobiMatrixPoly (ι := ι) k 0 0 (-x) = (-1 : ℂ) ^ k • legendreMatrixPoly k 1 x := by
  rw [jacobiMatrixPoly_zero_zero_eq_legendre, legendreMatrixPoly_eq_shiftedLegendre,
    legendreMatrixPoly_eq_shiftedLegendre, smul_smul,
    Polynomial.shiftedLegendre_eval_symm k ((1 - -x) / 2),
    show 1 - (1 - -x) / 2 = (1 - x) / 2 by ring]

/-- **Case-1 refutation of the free parameter `B` in the Gegenbauer matrix polynomial formula**
(`arXiv:2210.12354`, Section 7, `L538–L544`). -/
theorem refuted_gegenbauer_free_B :
    let D : Matrix (Fin 1) (Fin 1) ℂ := 1
    let B₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let B₂ : Matrix (Fin 1) (Fin 1) ℂ := (3 : ℂ) • 1
    ((0 : ℕ).factorial : ℂ)⁻¹ • (Matrix.pochhammer ((2 : ℂ) • D) 0 *
        pRq 0 B₁ ![(2 : ℂ) • D + (0 : ℂ) • 1, -((0 : ℕ) : ℂ) • 1]
          ![D + (1 / 2 : ℂ) • 1] ((1 - (1 : ℂ)) / 2)) ≠
      ((0 : ℕ).factorial : ℂ)⁻¹ • (Matrix.pochhammer ((2 : ℂ) • D) 0 *
        pRq 0 B₂ ![(2 : ℂ) • D + (0 : ℂ) • 1, -((0 : ℕ) : ℂ) • 1]
          ![D + (1 / 2 : ℂ) • 1] ((1 - (1 : ℂ)) / 2)) := by
  dsimp only
  rw [show (1 - (1 : ℂ)) / 2 = 0 by norm_num, Matrix.pochhammer_zero, Matrix.one_mul,
    pRq_zero, pRq_zero, Matrix.invGamma_one, Matrix.invGamma_scalar,
    show (3 : ℂ) = ((2 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) heq
  norm_num at h00

/-- Repaired Gegenbauer matrix polynomial $C_k^D(x)$ with the missing parameter fixed to $B = I$
(`arXiv:2210.12354`, Section 7, repaired `L538–L544`). -/
def gegenbauerMatrixPoly (k : ℕ) (D : Matrix ι ι ℂ) (x : ℂ) : Matrix ι ι ℂ :=
  (k.factorial : ℂ)⁻¹ • (Matrix.pochhammer ((2 : ℂ) • D) k *
    pRq 0 1 ![(2 : ℂ) • D + (k : ℂ) • 1, -((k : ℕ) : ℂ) • 1]
      ![D + (1 / 2 : ℂ) • 1] ((1 - x) / 2))

/-- Definitional unfolding of `gegenbauerMatrixPoly`. -/
theorem gegenbauerMatrixPoly_def (k : ℕ) (D : Matrix ι ι ℂ) (x : ℂ) :
    gegenbauerMatrixPoly k D x =
      (k.factorial : ℂ)⁻¹ • (Matrix.pochhammer ((2 : ℂ) • D) k *
        pRq 0 1 ![(2 : ℂ) • D + (k : ℂ) • 1, -((k : ℕ) : ℂ) • 1]
          ![D + (1 / 2 : ℂ) • 1] ((1 - x) / 2)) := by
  rw [gegenbauerMatrixPoly]

/-- Finite polynomial sum representation of `gegenbauerMatrixPoly k D x`. -/
theorem gegenbauerMatrixPoly_eq_sum (k : ℕ) (D : Matrix ι ι ℂ) (x : ℂ) :
    gegenbauerMatrixPoly k D x =
      (k.factorial : ℂ)⁻¹ • (Matrix.pochhammer ((2 : ℂ) • D) k *
        ∑ n ∈ Finset.range (k + 1),
          pRqTerm 0 1 ![(2 : ℂ) • D + (k : ℂ) • 1, -((k : ℕ) : ℂ) • 1]
            ![D + (1 / 2 : ℂ) • 1] ((1 - x) / 2) n) := by
  rw [gegenbauerMatrixPoly_def, pRq_eq_sum_of_neg_natCast (i₀ := 1) k (by simp)]

/-- Endpoint evaluation `gegenbauerMatrixPoly k D 1 = (k!)⁻¹ • (2D)_k`. -/
@[simp]
theorem gegenbauerMatrixPoly_at_one (k : ℕ) (D : Matrix ι ι ℂ) :
    gegenbauerMatrixPoly k D 1 =
      (k.factorial : ℂ)⁻¹ • Matrix.pochhammer ((2 : ℂ) • D) k := by
  rw [gegenbauerMatrixPoly_def, sub_self, zero_div, pRq_zero, Matrix.invGamma_one, Matrix.mul_one]

/-- Figure 1 reduction `Gegenbauer -> Legendre`: at `D = (1 / 2 : ℂ) • 1`,
`gegenbauerMatrixPoly k ((1 / 2 : ℂ) • 1) x = legendreMatrixPoly k 1 x`. -/
theorem gegenbauerMatrixPoly_half_eq_legendre (k : ℕ) (x : ℂ) :
    gegenbauerMatrixPoly k ((1 / 2 : ℂ) • (1 : Matrix ι ι ℂ)) x =
      legendreMatrixPoly k 1 x := by
  rw [gegenbauerMatrixPoly_def, legendreMatrixPoly_def, smul_smul,
    show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul, pochhammer_one_eq,
    Matrix.smul_mul, Matrix.one_mul, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_smul,
    show (1 : Matrix ι ι ℂ) + (k : ℂ) • (1 : Matrix ι ι ℂ) = ((k + 1 : ℕ) : ℂ) • 1 by
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel,
    show (1 / 2 : ℂ) • (1 : Matrix ι ι ℂ) + (1 / 2 : ℂ) • 1 = 1 by
      rw [← add_smul]; norm_num]

private lemma commute_nonsing_inv_right' {X Y : Matrix ι ι ℂ} (hY : IsUnit Y.det)
    (hXY : Commute X Y) : Commute X Y⁻¹ := by
  rw [Commute, SemiconjBy]
  calc X * Y⁻¹ = (Y⁻¹ * Y) * X * Y⁻¹ := by rw [Matrix.nonsing_inv_mul Y hY, Matrix.one_mul]
    _ = Y⁻¹ * (X * Y) * Y⁻¹ := by simp only [Matrix.mul_assoc, hXY.eq]
    _ = Y⁻¹ * X * (Y * Y⁻¹) := by simp only [Matrix.mul_assoc]
    _ = Y⁻¹ * X := by rw [Matrix.mul_nonsing_inv Y hY, Matrix.mul_one]

private lemma pRq_zero_const_B_eq_invGamma_mul {p q : ℕ} (B : Matrix ι ι ℂ)
    (C : Fin p → Matrix ι ι ℂ) (D : Fin q → Matrix ι ι ℂ) (z : ℂ)
    (i₀ : Fin p) (m : ℕ) (hCi : C i₀ = -(m : ℂ) • 1) :
    pRq 0 B C D z = Matrix.invGamma B * pRq 0 1 C D z := by
  rw [pRq_eq_sum_of_neg_natCast i₀ m hCi, pRq_eq_sum_of_neg_natCast i₀ m hCi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [pRqTerm_def, pRqTerm_def, pRqCoeff_def, pRqCoeff_def, smul_zero, zero_add, zero_add,
    Matrix.invGamma_one, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_assoc]

private lemma commute_pRq_zero_of_commute {p q : ℕ} {X : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} (z : ℂ)
    (hC : ∀ i, Commute X (C i)) (hD : ∀ j, Commute X (D j))
    (hD_det : ∀ j (n : ℕ), IsUnit (Matrix.pochhammer (D j) n).det)
    (i₀ : Fin p) (m : ℕ) (hCi : C i₀ = -(m : ℂ) • 1) :
    Commute X (pRq 0 1 C D z) := by
  rw [pRq_eq_sum_of_neg_natCast i₀ m hCi]
  refine Commute.sum_right _ _ _ fun n _ ↦ ?_
  rw [pRqTerm_def, pRqCoeff_def, smul_zero, zero_add, Matrix.invGamma_one, Matrix.one_mul]
  refine Commute.smul_right (Commute.mul_right ?_ ?_) _
  · exact commute_orderedMatProd fun i ↦ (Matrix.pochhammer_comm (hC i).symm n).symm
  · exact commute_orderedMatProd fun j ↦
      commute_nonsing_inv_right' (hD_det j n) (Matrix.pochhammer_comm (hD j).symm n).symm

/-- Figure 1 reduction `Jacobi -> Gegenbauer`: when `D + (1 / 2 : ℂ) • 1` is positive stable,
`gegenbauerMatrixPoly k D x` reduces to `jacobiMatrixPoly k (D - 1/2) (D - 1/2) (-x)`. -/
theorem gegenbauerMatrixPoly_eq_jacobi (k : ℕ) {D : Matrix ι ι ℂ}
    (hD : (D + (1 / 2 : ℂ) • 1).IsPositiveStable) (x : ℂ) :
    gegenbauerMatrixPoly k D x =
      (-1 : ℂ) ^ k • (Matrix.pochhammer ((2 : ℂ) • D) k *
        (Matrix.pochhammer (D + (1 / 2 : ℂ) • 1) k)⁻¹ *
        jacobiMatrixPoly k (D - (1 / 2 : ℂ) • 1) (D - (1 / 2 : ℂ) • 1) (-x)) := by
  let D' : Matrix ι ι ℂ := D + (1 / 2 : ℂ) • 1
  have hjac_par : (D - (1 / 2 : ℂ) • (1 : Matrix ι ι ℂ)) + (D - (1 / 2 : ℂ) • 1) +
      ((k + 1 : ℕ) : ℂ) • 1 = (2 : ℂ) • D + (k : ℂ) • 1 := by
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, two_smul, sub_eq_add_neg]; module
  have hD'_eq : (D - (1 / 2 : ℂ) • (1 : Matrix ι ι ℂ)) + 1 = D' := by
    dsimp only [D']
    rw [sub_add_eq_add_sub, add_sub_assoc]
    congr 1
    rw [← one_smul ℂ (1 : Matrix ι ι ℂ), smul_smul, mul_one, ← sub_smul]; norm_num
  have hgam_eq : (D - (1 / 2 : ℂ) • (1 : Matrix ι ι ℂ)) + ((k + 1 : ℕ) : ℂ) • 1 =
      D' + (k : ℂ) • 1 := by
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, ← add_assoc, add_right_comm, hD'_eq]
  have hcomm_C : ∀ i : Fin 2, Commute D'
      (![(2 : ℂ) • D + (k : ℂ) • 1, -((k : ℕ) : ℂ) • 1] i) := fun i ↦ by
    fin_cases i
    · dsimp only [D']
      exact (((Commute.refl D).smul_right 2).add_right
        ((Commute.one_right D).smul_right _)).add_left ((Commute.one_left _).smul_left _)
    · exact (Commute.one_right _).smul_right _
  have hcomm_D : ∀ j : Fin 1, Commute D' ((![D'] : Fin 1 → Matrix ι ι ℂ) j) := fun j ↦ by
    fin_cases j; exact Commute.refl D'
  have hD_det : ∀ (j : Fin 1) (n : ℕ), IsUnit (Matrix.pochhammer ((![D'] : Fin 1 → _) j) n).det :=
    fun j n ↦ by fin_cases j; exact hD.pochhammer_isUnit_det n
  let S : Matrix ι ι ℂ :=
    pRq 0 1 ![(2 : ℂ) • D + (k : ℂ) • 1, -((k : ℕ) : ℂ) • 1] ![D'] ((1 - x) / 2)
  have hcomm_invG : Commute (Matrix.invGamma D') S :=
    commute_pRq_zero_of_commute ((1 - x) / 2) (fun i ↦ Matrix.invGamma_comm (hcomm_C i))
      (fun j ↦ Matrix.invGamma_comm (hcomm_D j)) hD_det 1 k (by simp)
  have hcomm_Pk : Commute (Matrix.pochhammer D' k) S :=
    commute_pRq_zero_of_commute ((1 - x) / 2) (fun i ↦ Matrix.pochhammer_comm (hcomm_C i) k)
      (fun j ↦ Matrix.pochhammer_comm (hcomm_D j) k) hD_det 1 k (by simp)
  rw [gegenbauerMatrixPoly_def, jacobiMatrixPoly_def, hjac_par, hD'_eq, hgam_eq,
    show (1 + -x) / 2 = (1 - x) / 2 by ring,
    pRq_zero_const_B_eq_invGamma_mul D' _ _ _ 1 k (by simp)]
  change (k.factorial : ℂ)⁻¹ • (Matrix.pochhammer ((2 : ℂ) • D) k * S) =
    (-1 : ℂ) ^ k • (Matrix.pochhammer ((2 : ℂ) • D) k * (Matrix.pochhammer D' k)⁻¹ *
      (((-1 : ℂ) ^ k / (k.factorial : ℂ)) •
        ((Matrix.invGamma D' * S) * Matrix.gamma (D' + (k : ℂ) • 1))))
  rw [hcomm_invG.eq, Matrix.mul_assoc S (Matrix.invGamma D'),
    ← Matrix.pochhammer_eq_invGamma_mul_gamma hD.spectrum_ne_neg_natCast k, ← hcomm_Pk.eq]
  simp only [Matrix.mul_smul, smul_smul]
  rw [div_eq_mul_inv, ← mul_assoc ((-1 : ℂ) ^ k), ← mul_pow,
    show (-1 : ℂ) * (-1) = 1 by norm_num, one_pow, one_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.pochhammer D' k)⁻¹,
    Matrix.nonsing_inv_mul _ (hD.pochhammer_isUnit_det k), Matrix.one_mul]

/-- Chebyshev matrix polynomial of the first kind $T_k(x) I$ expressed via ${}_2R_1$
(Figure 1, `arXiv:2210.12354`, Section 7). -/
def chebyshevFirstMatrixPoly (k : ℕ) (x : ℂ) : Matrix ι ι ℂ :=
  pRq 0 1 ![(k : ℂ) • (1 : Matrix ι ι ℂ), -((k : ℕ) : ℂ) • 1] ![(1 / 2 : ℂ) • 1]
    ((1 - x) / 2)

/-- Definitional unfolding of `chebyshevFirstMatrixPoly`. -/
theorem chebyshevFirstMatrixPoly_def (k : ℕ) (x : ℂ) :
    chebyshevFirstMatrixPoly k x =
      pRq 0 1 ![(k : ℂ) • (1 : Matrix ι ι ℂ), -((k : ℕ) : ℂ) • 1] ![(1 / 2 : ℂ) • 1]
        ((1 - x) / 2) := by
  rw [chebyshevFirstMatrixPoly]

/-- Finite polynomial sum representation of `chebyshevFirstMatrixPoly k x`. -/
theorem chebyshevFirstMatrixPoly_eq_sum (k : ℕ) (x : ℂ) :
    chebyshevFirstMatrixPoly k x =
      ∑ n ∈ Finset.range (k + 1),
        pRqTerm 0 1 ![(k : ℂ) • (1 : Matrix ι ι ℂ), -((k : ℕ) : ℂ) • 1] ![(1 / 2 : ℂ) • 1]
          ((1 - x) / 2) n := by
  rw [chebyshevFirstMatrixPoly_def, pRq_eq_sum_of_neg_natCast (i₀ := 1) k (by simp)]

/-- Endpoint normalization `chebyshevFirstMatrixPoly k 1 = 1`. -/
@[simp]
theorem chebyshevFirstMatrixPoly_at_one (k : ℕ) :
    chebyshevFirstMatrixPoly (ι := ι) k 1 = 1 := by
  rw [chebyshevFirstMatrixPoly_def, sub_self, zero_div, pRq_zero, Matrix.invGamma_one]

/-- Figure 1 reduction `Jacobi -> Chebyshev` (first kind):
$T_k(x) I = (-1)^k \frac{k!}{(1/2)_k} P_k^{(-1/2, -1/2)}(-x)$. -/
theorem chebyshevFirstMatrixPoly_eq_jacobi (k : ℕ) (x : ℂ) :
    chebyshevFirstMatrixPoly k x =
      (-1 : ℂ) ^ k • ((k.factorial : ℂ) •
        ((Matrix.pochhammer ((1 / 2 : ℂ) • (1 : Matrix ι ι ℂ)) k)⁻¹ *
          jacobiMatrixPoly k (-(1 / 2 : ℂ) • 1) (-(1 / 2 : ℂ) • 1) (-x))) := by
  let D' : Matrix ι ι ℂ := (1 / 2 : ℂ) • 1
  have hD' : D'.IsPositiveStable := isPositiveStable_scalar_mat (by norm_num)
  have hjac_par : (-(1 / 2 : ℂ) • (1 : Matrix ι ι ℂ)) + (-(1 / 2 : ℂ) • 1) +
      ((k + 1 : ℕ) : ℂ) • 1 = (k : ℂ) • 1 := by
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, ← add_smul]
    have h1 : (-(1 / 2 : ℂ) + -(1 / 2 : ℂ)) • (1 : Matrix ι ι ℂ) + 1 = 0 := by
      nth_rw 2 [← one_smul ℂ (1 : Matrix ι ι ℂ)]; rw [← add_smul]; norm_num
    rw [← add_assoc, add_right_comm, h1, zero_add]
  have hD'_eq : -(1 / 2 : ℂ) • (1 : Matrix ι ι ℂ) + 1 = D' := by
    dsimp only [D']
    rw [← one_smul ℂ (1 : Matrix ι ι ℂ), smul_smul, mul_one, ← add_smul]; norm_num
  have hgam_eq : -(1 / 2 : ℂ) • (1 : Matrix ι ι ℂ) + ((k + 1 : ℕ) : ℂ) • 1 =
      D' + (k : ℂ) • 1 := by
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, ← add_assoc, add_right_comm, hD'_eq]
  have hcomm_invG : Commute (Matrix.invGamma D')
      (pRq 0 1 ![(k : ℂ) • 1, -((k : ℕ) : ℂ) • 1] ![D'] ((1 - x) / 2)) := by
    rw [Matrix.invGamma_scalar]
    exact ((Commute.one_left _).smul_left _)
  rw [chebyshevFirstMatrixPoly_def, jacobiMatrixPoly_def, hjac_par, hD'_eq, hgam_eq,
    show (1 + -x) / 2 = (1 - x) / 2 by ring,
    pRq_zero_const_B_eq_invGamma_mul D' _ _ _ 1 k (by simp), hcomm_invG.eq,
    Matrix.mul_assoc _ (Matrix.invGamma D'),
    ← Matrix.pochhammer_eq_invGamma_mul_gamma hD'.spectrum_ne_neg_natCast k]
  simp only [Matrix.mul_smul, smul_smul]
  have hcomm_Pk : Commute (Matrix.pochhammer D' k)
      (pRq 0 1 ![(k : ℂ) • 1, -((k : ℕ) : ℂ) • 1] ![D'] ((1 - x) / 2)) := by
    dsimp only [D']; rw [Matrix.pochhammer_scalar]
    exact (Commute.one_left _).smul_left _
  rw [← hcomm_Pk.eq, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (hD'.pochhammer_isUnit_det k), Matrix.one_mul]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← mul_assoc ((-1 : ℂ) ^ k), mul_assoc ((-1 : ℂ) ^ k) (k.factorial : ℂ),
    mul_div_cancel₀ _ hfac, ← mul_pow, show (-1 : ℂ) * (-1) = 1 by norm_num, one_pow, one_smul]

/-- Chebyshev matrix polynomial of the second kind $U_k(x) I$ (`gegenbauerMatrixPoly k 1 x`,
Figure 1, `arXiv:2210.12354`, Section 7). -/
def chebyshevSecondMatrixPoly (k : ℕ) (x : ℂ) : Matrix ι ι ℂ :=
  gegenbauerMatrixPoly k (1 : Matrix ι ι ℂ) x

/-- Definitional unfolding of `chebyshevSecondMatrixPoly`. -/
theorem chebyshevSecondMatrixPoly_def (k : ℕ) (x : ℂ) :
    chebyshevSecondMatrixPoly k x = gegenbauerMatrixPoly k (1 : Matrix ι ι ℂ) x := by
  rw [chebyshevSecondMatrixPoly]

/-- Finite polynomial sum representation of `chebyshevSecondMatrixPoly k x`. -/
theorem chebyshevSecondMatrixPoly_eq_sum (k : ℕ) (x : ℂ) :
    chebyshevSecondMatrixPoly k x =
      (k.factorial : ℂ)⁻¹ • (Matrix.pochhammer ((2 : ℂ) • (1 : Matrix ι ι ℂ)) k *
        ∑ n ∈ Finset.range (k + 1),
          pRqTerm 0 1 ![(2 : ℂ) • 1 + (k : ℂ) • 1, -((k : ℕ) : ℂ) • 1]
            ![(1 : Matrix ι ι ℂ) + (1 / 2 : ℂ) • 1] ((1 - x) / 2) n) := by
  rw [chebyshevSecondMatrixPoly_def, gegenbauerMatrixPoly_eq_sum]

private lemma ascPochhammer_eval_two (k : ℕ) :
    (ascPochhammer ℂ k).eval (2 : ℂ) = ((k + 1).factorial : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1), Nat.cast_mul]
    push_cast; ring

/-- Endpoint evaluation `chebyshevSecondMatrixPoly k 1 = ((k + 1 : ℕ) : ℂ) • 1`. -/
@[simp]
theorem chebyshevSecondMatrixPoly_at_one (k : ℕ) :
    chebyshevSecondMatrixPoly (ι := ι) k 1 = ((k + 1 : ℕ) : ℂ) • 1 := by
  rw [chebyshevSecondMatrixPoly_def, gegenbauerMatrixPoly_at_one, Matrix.pochhammer_scalar,
    ascPochhammer_eval_two, smul_smul, Nat.factorial_succ, Nat.cast_mul]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [mul_comm ((k + 1 : ℕ) : ℂ), ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- Figure 1 reduction `Gegenbauer -> Chebyshev` (second kind). -/
theorem chebyshevSecondMatrixPoly_eq_gegenbauer (k : ℕ) (x : ℂ) :
    chebyshevSecondMatrixPoly (ι := ι) k x = gegenbauerMatrixPoly k (1 : Matrix ι ι ℂ) x := by
  rw [chebyshevSecondMatrixPoly_def]

/-- Figure 1 reduction `Jacobi -> Chebyshev` (second kind):
$U_k(x) I = (-1)^k \frac{(k+1)!}{(3/2)_k} P_k^{(1/2, 1/2)}(-x)$. -/
theorem chebyshevSecondMatrixPoly_eq_jacobi (k : ℕ) (x : ℂ) :
    chebyshevSecondMatrixPoly (ι := ι) k x =
      (-1 : ℂ) ^ k • (((k + 1).factorial : ℂ) •
        ((Matrix.pochhammer ((3 / 2 : ℂ) • 1) k)⁻¹ *
          jacobiMatrixPoly k ((1 / 2 : ℂ) • 1) ((1 / 2 : ℂ) • 1) (-x))) := by
  have h32 : (1 : Matrix ι ι ℂ) + (1 / 2 : ℂ) • 1 = (3 / 2 : ℂ) • 1 := by
    rw [← one_smul ℂ (1 : Matrix ι ι ℂ), smul_smul, mul_one, ← add_smul]; norm_num
  have h12 : (1 : Matrix ι ι ℂ) - (1 / 2 : ℂ) • 1 = (1 / 2 : ℂ) • 1 := by
    rw [← one_smul ℂ (1 : Matrix ι ι ℂ), smul_smul, mul_one, ← sub_smul]; norm_num
  have hpos : ((1 : Matrix ι ι ℂ) + (1 / 2 : ℂ) • 1).IsPositiveStable := by
    rw [h32]; exact isPositiveStable_scalar_mat (by norm_num)
  rw [chebyshevSecondMatrixPoly_def, gegenbauerMatrixPoly_eq_jacobi k hpos x, h32, h12,
    Matrix.pochhammer_scalar, ascPochhammer_eval_two, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mul]

private lemma pRq_two_one_scalar (a b c u : ℂ) (k : ℕ) (hb : b = -(k : ℂ)) :
    pRq 0 1 ![a • (1 : Matrix ι ι ℂ), b • 1] ![c • 1] u =
      (∑ n ∈ Finset.range (k + 1),
        (u ^ n / (n.factorial : ℂ)) * ((ascPochhammer ℂ n).eval a *
          (ascPochhammer ℂ n).eval b * ((ascPochhammer ℂ n).eval c)⁻¹)) •
        (1 : Matrix ι ι ℂ) := by
  rw [pRq_eq_sum_of_neg_natCast (i₀ := 1) k (by simp [hb]), Finset.sum_smul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [pRqTerm_def, pRqCoeff_def, smul_zero, zero_add, Matrix.invGamma_one, Matrix.one_mul,
    orderedMatProd_two, orderedMatProd_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.pochhammer_scalar]
  by_cases hcn : (ascPochhammer ℂ n).eval c = 0
  · simp [hcn]
  · have hinv : ((ascPochhammer ℂ n).eval c • (1 : Matrix ι ι ℂ))⁻¹ =
        ((ascPochhammer ℂ n).eval c)⁻¹ • (1 : Matrix ι ι ℂ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hcn,
        one_smul]
    rw [hinv]
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]
    congr 1; ring

/-- Degree-`0` Chebyshev matrix polynomial of the first kind: $T_0(x) I = I$. -/
@[simp]
theorem chebyshevFirstMatrixPoly_zero (x : ℂ) :
    chebyshevFirstMatrixPoly (ι := ι) 0 x = 1 := by
  rw [chebyshevFirstMatrixPoly_def]
  have h := pRq_two_one_scalar (ι := ι) 0 (-0) (1 / 2) ((1 - x) / 2) 0 (by simp)
  simp only [Nat.cast_zero, zero_smul, neg_zero] at h ⊢
  rw [h]; simp

/-- Degree-`1` Chebyshev matrix polynomial of the first kind: $T_1(x) I = x I$. -/
@[simp]
theorem chebyshevFirstMatrixPoly_one (x : ℂ) :
    chebyshevFirstMatrixPoly (ι := ι) 1 x = x • 1 := by
  rw [chebyshevFirstMatrixPoly_def]
  have h := pRq_two_one_scalar (ι := ι) 1 (-1) (1 / 2) ((1 - x) / 2) 1 (by simp)
  simp only [Nat.cast_one, one_smul, neg_smul] at h ⊢
  rw [h, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ascPochhammer_zero,
    Polynomial.eval_one, mul_one, inv_one, pow_one, Nat.factorial_one, ascPochhammer_one,
    Polynomial.eval_X]
  congr 1; ring

/-- Degree-`2` Chebyshev matrix polynomial of the first kind: $T_2(x) I = (2x^2 - 1) I$. -/
@[simp]
theorem chebyshevFirstMatrixPoly_two (x : ℂ) :
    chebyshevFirstMatrixPoly (ι := ι) 2 x = (2 * x ^ 2 - 1) • 1 := by
  rw [chebyshevFirstMatrixPoly_def]
  have h := pRq_two_one_scalar (ι := ι) 2 (-2) (1 / 2) ((1 - x) / 2) 2 (by simp)
  simp only [Nat.cast_ofNat, neg_smul] at h ⊢
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ascPochhammer_zero,
    Polynomial.eval_one, mul_one, inv_one, pow_one, Nat.factorial_one, ascPochhammer_one,
    Polynomial.eval_X, ascPochhammer_succ_eval]
  congr 1; norm_num; ring

/-- Degree-`0` Chebyshev matrix polynomial of the second kind: $U_0(x) I = I$. -/
@[simp]
theorem chebyshevSecondMatrixPoly_zero (x : ℂ) :
    chebyshevSecondMatrixPoly (ι := ι) 0 x = 1 := by
  rw [chebyshevSecondMatrixPoly_def, gegenbauerMatrixPoly_def]
  have h := pRq_two_one_scalar (ι := ι) 2 (-0) (3 / 2) ((1 - x) / 2) 0 (by simp)
  have h32 : (1 : Matrix ι ι ℂ) + (1 / 2 : ℂ) • 1 = (3 / 2 : ℂ) • 1 := by
    rw [← one_smul ℂ (1 : Matrix ι ι ℂ), smul_smul, mul_one, ← add_smul]; norm_num
  simp only [Nat.cast_zero, zero_smul, add_zero, neg_zero, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul, Matrix.pochhammer_zero, Matrix.one_mul, h32] at h ⊢
  rw [h]; simp

/-- Degree-`1` Chebyshev matrix polynomial of the second kind: $U_1(x) I = (2 x) I$. -/
@[simp]
theorem chebyshevSecondMatrixPoly_one (x : ℂ) :
    chebyshevSecondMatrixPoly (ι := ι) 1 x = (2 * x) • 1 := by
  rw [chebyshevSecondMatrixPoly_def, gegenbauerMatrixPoly_def]
  have h := pRq_two_one_scalar (ι := ι) 3 (-1) (3 / 2) ((1 - x) / 2) 1 (by simp)
  have h32 : (1 : Matrix ι ι ℂ) + (1 / 2 : ℂ) • 1 = (3 / 2 : ℂ) • 1 := by
    rw [← one_smul ℂ (1 : Matrix ι ι ℂ), smul_smul, mul_one, ← add_smul]; norm_num
  have h23 : (2 : ℂ) • (1 : Matrix ι ι ℂ) + ((1 : ℕ) : ℂ) • 1 = (3 : ℂ) • 1 := by
    rw [Nat.cast_one, one_smul]
    nth_rw 2 [← one_smul ℂ (1 : Matrix ι ι ℂ)]
    rw [← add_smul]; norm_num
  simp only [neg_smul, one_smul] at h
  rw [Matrix.pochhammer_one, h32, h23, Nat.cast_one, neg_smul, one_smul, Nat.factorial_one,
    Nat.cast_one, inv_one, one_smul, Matrix.smul_mul, Matrix.one_mul, h, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ascPochhammer_zero,
    Polynomial.eval_one, mul_one, inv_one, pow_one, Nat.factorial_one, ascPochhammer_one,
    Polynomial.eval_X, smul_smul]
  congr 1; ring

/-- Degree-`2` Chebyshev matrix polynomial of the second kind: $U_2(x) I = (4x^2 - 1) I$. -/
@[simp]
theorem chebyshevSecondMatrixPoly_two (x : ℂ) :
    chebyshevSecondMatrixPoly (ι := ι) 2 x = (4 * x ^ 2 - 1) • 1 := by
  rw [chebyshevSecondMatrixPoly_def, gegenbauerMatrixPoly_def]
  have h := pRq_two_one_scalar (ι := ι) 4 (-2) (3 / 2) ((1 - x) / 2) 2 (by simp)
  have h32 : (1 : Matrix ι ι ℂ) + (1 / 2 : ℂ) • 1 = (3 / 2 : ℂ) • 1 := by
    rw [← one_smul ℂ (1 : Matrix ι ι ℂ), smul_smul, mul_one, ← add_smul]; norm_num
  have h24 : (2 : ℂ) • (1 : Matrix ι ι ℂ) + ((2 : ℕ) : ℂ) • 1 = (4 : ℂ) • 1 := by
    rw [Nat.cast_ofNat, ← add_smul]; norm_num
  have hp2 : Matrix.pochhammer ((2 : ℂ) • (1 : Matrix ι ι ℂ)) 2 = (6 : ℂ) • 1 := by
    rw [Matrix.pochhammer_scalar, ascPochhammer_eval_two]; norm_num
  rw [hp2, h32, h24, show -((2 : ℕ) : ℂ) • (1 : Matrix ι ι ℂ) = (-2 : ℂ) • 1 by norm_num]
  rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, h, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ascPochhammer_zero,
    Polynomial.eval_one, mul_one, inv_one, pow_one, Nat.factorial_one, ascPochhammer_one,
    Polynomial.eval_X, ascPochhammer_succ_eval, smul_smul]
  congr 1; norm_num; ring

/-- Generalized Konhauser matrix polynomial $Z_m^C(x, k)$ expressed via ${}_1R_0$
(`arXiv:2210.12354`, Section 7, Eq. (7.12)). -/
def konhauserMatrixPoly (m k : ℕ) (C : Matrix ι ι ℂ) (x : ℂ) : Matrix ι ι ℂ :=
  (m.factorial : ℂ)⁻¹ • (Matrix.gamma (C + ((k * m + 1 : ℕ) : ℂ) • 1) *
    pRq ((k : ℂ) • 1) (C + 1) ![-(m : ℂ) • 1] ![] (x ^ k))

/-- Definitional unfolding of `konhauserMatrixPoly`. -/
theorem konhauserMatrixPoly_def (m k : ℕ) (C : Matrix ι ι ℂ) (x : ℂ) :
    konhauserMatrixPoly m k C x =
      (m.factorial : ℂ)⁻¹ • (Matrix.gamma (C + ((k * m + 1 : ℕ) : ℂ) • 1) *
        pRq ((k : ℂ) • 1) (C + 1) ![-(m : ℂ) • 1] ![] (x ^ k)) := by
  rw [konhauserMatrixPoly]

/-- Finite polynomial sum representation of `konhauserMatrixPoly m k C x`. -/
theorem konhauserMatrixPoly_eq_sum (m k : ℕ) (C : Matrix ι ι ℂ) (x : ℂ) :
    konhauserMatrixPoly m k C x =
      (m.factorial : ℂ)⁻¹ • (Matrix.gamma (C + ((k * m + 1 : ℕ) : ℂ) • 1) *
        ∑ n ∈ Finset.range (m + 1),
          pRqTerm ((k : ℂ) • 1) (C + 1) ![-(m : ℂ) • 1] ![] (x ^ k) n) := by
  rw [konhauserMatrixPoly_def, pRq_eq_sum_of_neg_natCast (i₀ := 0) m (by simp)]

/-- Laguerre matrix polynomial $L_m^C(x) = Z_m^C(x, 1)$ (`arXiv:2210.12354`, Section 7,
`L552`). -/
def laguerreMatrixPoly (m : ℕ) (C : Matrix ι ι ℂ) (x : ℂ) : Matrix ι ι ℂ :=
  konhauserMatrixPoly m 1 C x

/-- Definitional unfolding of `laguerreMatrixPoly`. -/
theorem laguerreMatrixPoly_def (m : ℕ) (C : Matrix ι ι ℂ) (x : ℂ) :
    laguerreMatrixPoly m C x = konhauserMatrixPoly m 1 C x := by
  rw [laguerreMatrixPoly]

/-- Figure 1 reduction `Konhauser -> Laguerre` (`k = 1` in Eq. (7.12)). -/
theorem laguerreMatrixPoly_eq_konhauser (m : ℕ) (C : Matrix ι ι ℂ) (x : ℂ) :
    laguerreMatrixPoly m C x = konhauserMatrixPoly m 1 C x := by
  rw [laguerreMatrixPoly_def]

/-- Finite polynomial sum representation of `laguerreMatrixPoly m C x`. -/
theorem laguerreMatrixPoly_eq_sum (m : ℕ) (C : Matrix ι ι ℂ) (x : ℂ) :
    laguerreMatrixPoly m C x =
      (m.factorial : ℂ)⁻¹ • (Matrix.gamma (C + ((m + 1 : ℕ) : ℂ) • 1) *
        ∑ n ∈ Finset.range (m + 1),
          pRqTerm 1 (C + 1) ![-(m : ℂ) • 1] ![] x n) := by
  rw [laguerreMatrixPoly_def, konhauserMatrixPoly_eq_sum, one_mul, Nat.cast_one, one_smul, pow_one]

/-- Degree-`0` Laguerre matrix polynomial evaluation: $L_0^C(x) = I$ when `C + 1` is positive
stable. -/
theorem laguerreMatrixPoly_zero {C : Matrix ι ι ℂ} (hC1 : (C + 1).IsPositiveStable) (x : ℂ) :
    laguerreMatrixPoly 0 C x = 1 := by
  rw [laguerreMatrixPoly_eq_sum, Finset.range_one, Finset.sum_singleton, pRqTerm_zero]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, zero_add, one_smul]
  exact Matrix.gamma_mul_invGamma hC1.spectrum_ne_neg_natCast

/-- Degree-`1` Laguerre matrix polynomial evaluation: $L_1^C(x) = (C + I) - x I$ when `C + 1` is
positive stable. -/
theorem laguerreMatrixPoly_one {C : Matrix ι ι ℂ} (hC1 : (C + 1).IsPositiveStable) (x : ℂ) :
    laguerreMatrixPoly 1 C x = (C + 1) - x • 1 := by
  rw [laguerreMatrixPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_one, pRqTerm_zero,
    pRqTerm_def, pRqCoeff_def, orderedMatProd_one, orderedMatProd_zero]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, div_one, pow_one,
    Matrix.cons_val_zero, Matrix.pochhammer_one, Matrix.mul_one]
  have hC2_eq : C + (2 : ℂ) • (1 : Matrix ι ι ℂ) = (C + 1) + (1 : ℂ) • 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul, add_assoc]
  have hgam2 : Matrix.gamma (C + (2 : ℂ) • 1) = (C + 1) * Matrix.gamma (C + 1) := by
    rw [hC2_eq, one_smul]
    exact Matrix.gamma_add_one hC1.spectrum_ne_neg_natCast
  have h1C2 : (1 : Matrix ι ι ℂ) + (C + 1) = C + (2 : ℂ) • 1 := by
    rw [hC2_eq, one_smul, add_comm (1 : Matrix ι ι ℂ) (C + 1)]
  have hC2_pos : (C + (2 : ℂ) • 1).IsPositiveStable := by
    rw [hC2_eq]
    exact hC1.add_scalar_of_nonneg (by norm_num)
  rw [show ((1 + 1 : ℕ) : ℂ) = 2 by norm_num, h1C2, Matrix.mul_add, Matrix.mul_smul, neg_smul,
    one_smul, ← Matrix.mul_assoc (Matrix.gamma (C + (2 : ℂ) • 1)),
    Matrix.gamma_mul_invGamma hC2_pos.spectrum_ne_neg_natCast, Matrix.one_mul,
    smul_neg, hgam2, Matrix.mul_assoc,
    Matrix.gamma_mul_invGamma hC1.spectrum_ne_neg_natCast, Matrix.mul_one, ← sub_eq_add_neg]

end MatrixPolynomials

end Papers.arxiv_2210_12354
