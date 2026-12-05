module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amílcar Branquinho, Ana Foulquié Moreno, Teresa E. Pérez, "Quadratic decomposition of bivariate
orthogonal polynomials", arXiv:2202.09575 (2022-02-19), https://arxiv.org/abs/2202.09575.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2202_09575.SymmetricMOPS

/-!
# Symmetric Three-Term Recurrences and Big-Polynomial Relations

Formalization of the first half of Section 5 of Branquinho, Foulquié Moreno,
and Pérez (`arXiv:2202.09575`):
1. Vanishing of the diagonal recurrence matrix `bivariateRecD` for centrally symmetric weights
   (`\eqref{S_monic_3tr}`).
2. Short relations between the four big polynomial vectors (`Lemma `,
   `\eqref{eq-2}`, `\eqref{eq-1}`, `\eqref{eq-4}`, `\eqref{eq-3}`).
3. Three-term recurrences for the four big polynomial families (`Lemma `,
   `\eqref{Big-P0-TTR}`–`\eqref{Big-R1-TTR}`).

## Indexing convention

In `Quad_22_02_04.tex`, `k ∈ {1, 2}` indexes `x_1 = x, x_2 = y`, with superscript pairs
`(2 - k, k - 1)` and `(k - 1, 2 - k)`. In Lean 0-based `k : Fin 2` (`X 0 = x`, `X 1 = y`),
`(2 - k_paper, k_paper - 1)` corresponds to `(1 - k, k)` and `(k_paper - 1, 2 - k_paper)`
corresponds to `(k, 1 - k)`.

## Main declarations

* **Central-symmetry recurrence**: `bivariateRecD_eq_zero_of_isCentrallySymmetric`,
  `symm_three_term_recurrence_zero`, `symm_three_term_recurrence_succ`.
* **Big-polynomial short relations**: `shortRel_bigPoly_eq2_zero`,
  `shortRel_bigPoly_eq2_succ`, `shortRel_bigPoly_eq1`, `shortRel_bigPoly_eq4_zero`,
  `shortRel_bigPoly_eq4_succ`, `shortRel_bigPoly_eq3`.
* **Big-polynomial three-term recurrences**:
  `ttr_bigPoly_00_zero`, `ttr_bigPoly_00_succ`, `ttr_bigPoly_11_zero`, `ttr_bigPoly_11_succ`,
  `ttr_bigPoly_10_zero`, `ttr_bigPoly_10_succ`, `ttr_bigPoly_01_zero`, `ttr_bigPoly_01_succ`.

## Source correspondence

`Quad_22_02_04.tex` (`arXiv:2202.09575`),
Section :
* Lines 590–603 (`\eqref{S_monic_3tr}`): simplified three-term recurrence for centrally symmetric
  weights.
* Lemma  (`\eqref{eq-2}`–`\eqref{eq-3}`, lines 693–874): short
  relations between big polynomial vectors.
* Lemma  (`\eqref{Big-P0-TTR}`–`\eqref{Big-R1-TTR}`, lines 881–903):
  three-term relations for big polynomial vectors.

## Formalization Notes

None in this module (see `BlockFactorizations.lean` and `README.md#formalization-notes` for
the index/superscript misprints in the small-polynomial equations of Section 5).
-/

public section
noncomputable section

namespace Papers.arxiv_2202_09575

open BivariateOrthogonal

open Finset MeasureTheory MvPolynomial
open scoped Matrix

/-! ### 1. Central Symmetry of the Three-Term Recurrence -/

section CentralSymmetryRecurrence

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- For a bivariate MOPS `(S, G)` associated with a centrally symmetric weight `W` on a measurable
domain `Ω`, the diagonal recurrence matrix `bivariateRecD Ω W S G k n` vanishes identically. -/
theorem bivariateRecD_eq_zero_of_isCentrallySymmetric {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsCentrallySymmetricWeight Ω W) (k : Fin 2) (n : ℕ) :
    bivariateRecD Ω W S G k n = 0 := by
  rw [bivariateRecD_def]
  have hgram : bivariateGram Ω W (fun i ↦ X k * S n i) (S n) = 0 := by
    ext i j
    rw [bivariateGram_apply, Matrix.zero_apply, bivariateInner_def]
    refine integral_eq_zero_of_neg_neg hΩ_meas hW.1 fun x y hxy ↦ ?_
    have hSi := isCentrallySymmetricPoly_of_isCentrallySymmetricWeight hS hΩ_meas hW n i (x, y)
    have hSj := isCentrallySymmetricPoly_of_isCentrallySymmetricWeight hS hΩ_meas hW n j (x, y)
    have hXk : eval2Prod (X k) (-x, -y) = -eval2Prod (X k) (x, y) := by
      fin_cases k <;> simp
    rw [eval2Prod_mul, hXk, hSi, hSj, hW.2 x y hxy]
    calc (-eval2Prod (X k) (x, y) * ((-1 : ℝ) ^ n * eval2Prod (S n i) (x, y))) *
            ((-1 : ℝ) ^ n * eval2Prod (S n j) (x, y)) * W (x, y)
        = -(((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
            (eval2Prod (X k) (x, y) * eval2Prod (S n i) (x, y) *
              eval2Prod (S n j) (x, y) * W (x, y))) := by ring
      _ = -(eval2Prod (X k * S n i) (x, y) * eval2Prod (S n j) (x, y) * W (x, y)) := by
          rw [neg_one_pow_mul_self, one_mul, eval2Prod_mul]
  rw [hgram, Matrix.zero_mul]

/-- Degree-`0` three-term recurrence for a centrally symmetric bivariate MOPS:
`X k * S 0 = L_{0,k} *ᵥ S 1`. -/
theorem symm_three_term_recurrence_zero {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsCentrallySymmetricWeight Ω W) (k : Fin 2) :
    (fun i ↦ X k * S 0 i) = ((bivariateShiftMat ℝ k 0).map C) *ᵥ S 1 := by
  rw [hS.three_term_recurrence_zero k,
    bivariateRecD_eq_zero_of_isCentrallySymmetric hS hΩ_meas hW,
    Matrix.map_zero C (map_zero C), Matrix.zero_mulVec, add_zero]

/-- Degree-`(n + 1)` three-term recurrence for a centrally symmetric bivariate MOPS:
`X k * S (n + 1) = L_{n+1,k} *ᵥ S (n + 2) + Γ_{n+1,k} *ᵥ S n`. -/
theorem symm_three_term_recurrence_succ {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsCentrallySymmetricWeight Ω W) (k : Fin 2) (n : ℕ) :
    (fun i ↦ X k * S (n + 1) i) =
      ((bivariateShiftMat ℝ k (n + 1)).map C) *ᵥ S (n + 2) +
        ((bivariateRecC G k (n + 1)).map C) *ᵥ S n := by
  rw [hS.three_term_recurrence_succ k n,
    bivariateRecD_eq_zero_of_isCentrallySymmetric hS hΩ_meas hW,
    Matrix.map_zero C (map_zero C), Matrix.zero_mulVec, add_zero]

end CentralSymmetryRecurrence

/-! ### 2. Short Relations Between Big Polynomial Vectors (Lemma ) -/

section ShortRelBigPoly

private lemma quadSubst_matrix_mulVec {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ)
    (v : Fin s → MvPolynomial (Fin 2) ℝ) (i : Fin r) :
    quadSubst (((M.map C) *ᵥ v) i) = ((M.map C) *ᵥ fun j ↦ quadSubst (v j)) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, quadSubst_sum, quadSubst_mul, quadSubst_C]

private lemma eq_of_X_one_mul_quadSubst_add_X_zero_mul {a₀ a₁ b₀ b₁ : MvPolynomial (Fin 2) ℝ}
    (heq : X 1 * quadSubst a₀ + X 0 * quadSubst a₁ = X 1 * quadSubst b₀ + X 0 * quadSubst b₁) :
    a₀ = b₀ ∧ a₁ = b₁ := by
  have hp₀ : IsXSymmetricPoly (false : Bool).toNat (X 1 * quadSubst a₀) :=
    isXSymmetricPoly_X_one.mul (isXSymmetricPoly_quadSubst a₀)
  have hq₀ : IsXSymmetricPoly (false : Bool).toNat (X 1 * quadSubst b₀) :=
    isXSymmetricPoly_X_one.mul (isXSymmetricPoly_quadSubst b₀)
  have hpair := parity_pair_eq_of_add_X_mul_eq false hp₀ (isXSymmetricPoly_quadSubst a₁)
    hq₀ (isXSymmetricPoly_quadSubst b₁) heq
  exact ⟨quadSubst_injective (mul_left_cancel₀ (X_ne_zero (1 : Fin 2)) hpair.1),
    quadSubst_injective hpair.2⟩

private lemma eq_of_quadSubst_add_X_zero_mul_X_one {a₀ a₁ b₀ b₁ : MvPolynomial (Fin 2) ℝ}
    (heq : quadSubst a₀ + X 0 * (X 1 * quadSubst a₁) = quadSubst b₀ + X 0 * (X 1 * quadSubst b₁)) :
    a₀ = b₀ ∧ a₁ = b₁ := by
  have hp₁ : IsXSymmetricPoly (false : Bool).toNat (X 1 * quadSubst a₁) :=
    isXSymmetricPoly_X_one.mul (isXSymmetricPoly_quadSubst a₁)
  have hq₁ : IsXSymmetricPoly (false : Bool).toNat (X 1 * quadSubst b₁) :=
    isXSymmetricPoly_X_one.mul (isXSymmetricPoly_quadSubst b₁)
  have hpair := parity_pair_eq_of_add_X_mul_eq false (isXSymmetricPoly_quadSubst a₀) hp₁
    (isXSymmetricPoly_quadSubst b₀) hq₁ heq
  exact ⟨quadSubst_injective hpair.1,
    quadSubst_injective (mul_left_cancel₀ (X_ne_zero (1 : Fin 2)) hpair.2)⟩

private lemma eq_of_X_zero_mul_quadSubst_add_X_one_mul {a₀ a₁ b₀ b₁ : MvPolynomial (Fin 2) ℝ}
    (heq : X 0 * quadSubst a₀ + X 1 * quadSubst a₁ = X 0 * quadSubst b₀ + X 1 * quadSubst b₁) :
    a₀ = b₀ ∧ a₁ = b₁ := by
  have hp₀ : IsYSymmetricPoly (false : Bool).toNat (X 0 * quadSubst a₀) :=
    isYSymmetricPoly_X_zero.mul (isYSymmetricPoly_quadSubst a₀)
  have hq₀ : IsYSymmetricPoly (false : Bool).toNat (X 0 * quadSubst b₀) :=
    isYSymmetricPoly_X_zero.mul (isYSymmetricPoly_quadSubst b₀)
  have hpair := parity_pair_eq_of_add_Y_mul_eq false hp₀ (isYSymmetricPoly_quadSubst a₁)
    hq₀ (isYSymmetricPoly_quadSubst b₁) heq
  exact ⟨quadSubst_injective (mul_left_cancel₀ (X_ne_zero (0 : Fin 2)) hpair.1),
    quadSubst_injective hpair.2⟩

private lemma eq_of_quadSubst_add_X_one_mul_X_zero {a₀ a₁ b₀ b₁ : MvPolynomial (Fin 2) ℝ}
    (heq : quadSubst a₀ + X 1 * (X 0 * quadSubst a₁) = quadSubst b₀ + X 1 * (X 0 * quadSubst b₁)) :
    a₀ = b₀ ∧ a₁ = b₁ := by
  have hp₁ : IsYSymmetricPoly (false : Bool).toNat (X 0 * quadSubst a₁) :=
    isYSymmetricPoly_X_zero.mul (isYSymmetricPoly_quadSubst a₁)
  have hq₁ : IsYSymmetricPoly (false : Bool).toNat (X 0 * quadSubst b₁) :=
    isYSymmetricPoly_X_zero.mul (isYSymmetricPoly_quadSubst b₁)
  have hpair := parity_pair_eq_of_add_Y_mul_eq false (isYSymmetricPoly_quadSubst a₀) hp₁
    (isYSymmetricPoly_quadSubst b₀) hq₁ heq
  exact ⟨quadSubst_injective hpair.1,
    quadSubst_injective (mul_left_cancel₀ (X_ne_zero (0 : Fin 2)) hpair.2)⟩

private lemma mulVec_odd_split {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ)
    (u v : Fin s → MvPolynomial (Fin 2) ℝ) (i : Fin r) :
    ((M.map C) *ᵥ fun j ↦ X 0 * quadSubst (u j) + X 1 * quadSubst (v j)) i =
      X 1 * quadSubst (((M.map C) *ᵥ v) i) + X 0 * quadSubst (((M.map C) *ᵥ u) i) := by
  rw [quadSubst_matrix_mulVec M v i, quadSubst_matrix_mulVec M u i]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma mulVec_even_split {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ)
    (u v : Fin s → MvPolynomial (Fin 2) ℝ) (i : Fin r) :
    ((M.map C) *ᵥ fun j ↦ quadSubst (u j) + X 0 * X 1 * quadSubst (v j)) i =
      quadSubst (((M.map C) *ᵥ u) i) + X 0 * (X 1 * quadSubst (((M.map C) *ᵥ v) i)) := by
  rw [quadSubst_matrix_mulVec M u i, quadSubst_matrix_mulVec M v i]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma S_eq_cast (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    {a b : ℕ} (h : a = b) :
    S a = fun i : Fin (a + 1) ↦ S b (i.cast (by omega)) := by
  subst h; rfl

private lemma bivariateShiftMat_eq_cast (k : Fin 2) {a b : ℕ} (h : a = b) :
    bivariateShiftMat ℝ k a =
      (bivariateShiftMat ℝ k b).submatrix (Fin.cast (by omega)) (Fin.cast (by omega)) := by
  subst h; rfl

private lemma bivariateRecC_eq_cast (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (k : Fin 2) {a b : ℕ} (h : a = b) :
    bivariateRecC G k a =
      (bivariateRecC G k b).submatrix (Fin.cast (by omega)) (Fin.cast (by omega)) := by
  subst h; rfl

private lemma submatrix_map_C_mulVec_cast {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (M : Matrix (Fin m₂) (Fin n₂) ℝ) (v : Fin n₂ → MvPolynomial (Fin 2) ℝ) :
    ((M.submatrix (Fin.cast hm) (Fin.cast hn)).map C) *ᵥ (fun j : Fin n₁ ↦ v (j.cast hn)) =
      fun i : Fin m₁ ↦ ((M.map C) *ᵥ v) (i.cast hm) := by
  subst hm; subst hn; rfl

private lemma mulVec_odd_split_apply {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ)
    (u v : Fin s → MvPolynomial (Fin 2) ℝ) (i : Fin r) :
    ((M.map C) *ᵥ fun j ↦ X 0 * quadSubst (u j) + X 1 * quadSubst (v j)) i =
      X 0 * quadSubst (((M.map C) *ᵥ u) i) + X 1 * quadSubst (((M.map C) *ᵥ v) i) := by
  rw [mulVec_odd_split]; ring

private lemma mulVec_even_split_apply {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ)
    (u v : Fin s → MvPolynomial (Fin 2) ℝ) (i : Fin r) :
    ((M.map C) *ᵥ fun j ↦ quadSubst (u j) + X 0 * X 1 * quadSubst (v j)) i =
      quadSubst (((M.map C) *ᵥ u) i) + X 0 * (X 1 * quadSubst (((M.map C) *ᵥ v) i)) :=
  mulVec_even_split M u v i

private lemma shortRel_bigPoly_k0_zero_even {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) :
    bigPolyVec S 0 0 0 = ((bivariateShiftMat ℝ 0 0).map C) *ᵥ bigPolyVec S 1 0 0 := by
  have hSsym := isXYSymmetricMonicPS_of_isXYSymmetricWeight hS hΩ_meas hW
  have hrec := symm_three_term_recurrence_zero hS hΩ_meas
    (isCentrallySymmetricWeight_of_isXYSymmetricWeight hW) 0
  rw [symmMOPS_zero_eq_bigPolyVec hSsym, symmMOPS_odd_eq_bigPolyVec hSsym 0] at hrec
  funext i
  have hr : ((bivariateShiftMat ℝ 0 0).map C *ᵥ
      (fun j ↦ X 0 * quadSubst (bigPolyVec S 1 0 0 j) +
        X 1 * quadSubst (bigPolyVec S 0 1 0 j))) i =
      X 1 * quadSubst (((bivariateShiftMat ℝ 0 0).map C *ᵥ bigPolyVec S 0 1 0) i) +
        X 0 * quadSubst (((bivariateShiftMat ℝ 0 0).map C *ᵥ bigPolyVec S 1 0 0) i) :=
    mulVec_odd_split (bivariateShiftMat ℝ 0 0) (bigPolyVec S 1 0 0) (bigPolyVec S 0 1 0) i
  have hi' : X 1 * quadSubst 0 + X 0 * quadSubst (bigPolyVec S 0 0 0 i) =
      X 1 * quadSubst (((bivariateShiftMat ℝ 0 0).map C *ᵥ bigPolyVec S 0 1 0) i) +
        X 0 * quadSubst (((bivariateShiftMat ℝ 0 0).map C *ᵥ bigPolyVec S 1 0 0) i) := by
    rw [quadSubst_zero, mul_zero, zero_add]
    exact (congrFun hrec i).trans hr
  exact (eq_of_X_one_mul_quadSubst_add_X_zero_mul hi').2

private lemma shortRel_bigPoly_k0_succ_even {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (m : ℕ) :
    bigPolyVec S 0 0 (m + 1) =
      ((bivariateShiftMat ℝ 0 (2 * (m + 1))).map C) *ᵥ bigPolyVec S 1 0 (m + 1) +
        ((bivariateRecC G 0 (2 * (m + 1))).map C) *ᵥ bigPolyVec S 1 0 m ∧
    (fun r ↦ X 0 * bigPolyVec S 1 1 m r) =
      ((bivariateShiftMat ℝ 0 (2 * (m + 1))).map C) *ᵥ bigPolyVec S 0 1 (m + 1) +
        ((bivariateRecC G 0 (2 * (m + 1))).map C) *ᵥ bigPolyVec S 0 1 m := by
  have hSsym := isXYSymmetricMonicPS_of_isXYSymmetricWeight hS hΩ_meas hW
  have hrec := symm_three_term_recurrence_succ hS hΩ_meas
    (isCentrallySymmetricWeight_of_isXYSymmetricWeight hW) 0 (2 * m + 1)
  have hidx1 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
  have hidx2 : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
  rw [S_eq_cast S hidx1, S_eq_cast S hidx2, symmMOPS_even_succ_eq_bigPolyVec hSsym m,
    symmMOPS_odd_eq_bigPolyVec hSsym (m + 1), symmMOPS_odd_eq_bigPolyVec hSsym m] at hrec
  rw [bivariateShiftMat_eq_cast 0 hidx1, bivariateRecC_eq_cast G 0 hidx1,
    submatrix_map_C_mulVec_cast] at hrec
  have hrow (i : Fin (2 * (m + 1) + 1)) :
      (fun r ↦ X 0 * bigPolyVec S 1 1 m r) i =
        (((bivariateShiftMat ℝ 0 (2 * (m + 1))).map C) *ᵥ bigPolyVec S 0 1 (m + 1) +
          ((bivariateRecC G 0 (2 * (m + 1))).map C) *ᵥ bigPolyVec S 0 1 m) i ∧
      bigPolyVec S 0 0 (m + 1) i =
        (((bivariateShiftMat ℝ 0 (2 * (m + 1))).map C) *ᵥ bigPolyVec S 1 0 (m + 1) +
          ((bivariateRecC G 0 (2 * (m + 1))).map C) *ᵥ bigPolyVec S 1 0 m) i := by
    have hi := congrFun hrec i
    change X 0 * (quadSubst (bigPolyVec S 0 0 (m + 1) i) +
        X 0 * X 1 * quadSubst (bigPolyVec S 1 1 m i)) =
      ((bivariateShiftMat ℝ 0 (2 * (m + 1))).map C *ᵥ fun j ↦
          X 0 * quadSubst (bigPolyVec S 1 0 (m + 1) j) +
            X 1 * quadSubst (bigPolyVec S 0 1 (m + 1) j)) i +
        ((bivariateRecC G 0 (2 * (m + 1))).map C *ᵥ fun j ↦
          X 0 * quadSubst (bigPolyVec S 1 0 m j) +
            X 1 * quadSubst (bigPolyVec S 0 1 m j)) i at hi
    rw [mulVec_odd_split_apply, mulVec_odd_split_apply] at hi
    refine eq_of_X_one_mul_quadSubst_add_X_zero_mul ?_
    simp only [Pi.add_apply, quadSubst_add, quadSubst_mul, quadSubst_X_zero]
    calc X 1 * (X 0 ^ 2 * quadSubst (bigPolyVec S 1 1 m i)) +
            X 0 * quadSubst (bigPolyVec S 0 0 (m + 1) i)
        = X 0 * (quadSubst (bigPolyVec S 0 0 (m + 1) i) +
            X 0 * X 1 * quadSubst (bigPolyVec S 1 1 m i)) := by ring
      _ = _ := by rw [hi]; ring
  exact ⟨funext fun i ↦ (hrow i).2, funext fun i ↦ (hrow i).1⟩

private lemma shortRel_bigPoly_k0_odd {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (n : ℕ) :
    (fun r ↦ X 0 * bigPolyVec S 1 0 n r) =
      ((bivariateShiftMat ℝ 0 (2 * n + 1)).map C) *ᵥ bigPolyVec S 0 0 (n + 1) +
        ((bivariateRecC G 0 (2 * n + 1)).map C) *ᵥ bigPolyVec S 0 0 n ∧
    (n = 0 → bigPolyVec S 0 1 0 = ((bivariateShiftMat ℝ 0 1).map C) *ᵥ bigPolyVec S 1 1 0) ∧
    (∀ m, n = m + 1 → bigPolyVec S 0 1 (m + 1) =
      ((bivariateShiftMat ℝ 0 (2 * (m + 1) + 1)).map C) *ᵥ bigPolyVec S 1 1 (m + 1) +
        ((bivariateRecC G 0 (2 * (m + 1) + 1)).map C) *ᵥ bigPolyVec S 1 1 m) := by
  have hSsym := isXYSymmetricMonicPS_of_isXYSymmetricWeight hS hΩ_meas hW
  have hrec := symm_three_term_recurrence_succ hS hΩ_meas
    (isCentrallySymmetricWeight_of_isXYSymmetricWeight hW) 0 (2 * n)
  have hidx2 : 2 * n + 2 = 2 * (n + 1) := by omega
  rw [S_eq_cast S hidx2, symmMOPS_odd_eq_bigPolyVec hSsym n,
    symmMOPS_even_succ_eq_bigPolyVec hSsym n] at hrec
  cases n with
  | zero =>
    rw [symmMOPS_zero_eq_bigPolyVec hSsym] at hrec
    have hrow (i : Fin 2) :
        (fun r ↦ X 0 * bigPolyVec S 1 0 0 r) i =
          (((bivariateShiftMat ℝ 0 (2 * 0 + 1)).map C) *ᵥ bigPolyVec S 0 0 (0 + 1) +
            ((bivariateRecC G 0 (2 * 0 + 1)).map C) *ᵥ bigPolyVec S 0 0 0) i ∧
        bigPolyVec S 0 1 0 i =
          (((bivariateShiftMat ℝ 0 1).map C) *ᵥ bigPolyVec S 1 1 0) i := by
      have hi := congrFun hrec i
      change X 0 * (X 0 * quadSubst (bigPolyVec S 1 0 0 i) +
          X 1 * quadSubst (bigPolyVec S 0 1 0 i)) =
        ((bivariateShiftMat ℝ 0 (2 * 0 + 1)).map C *ᵥ fun j ↦
            quadSubst (bigPolyVec S 0 0 (0 + 1) j) +
              X 0 * X 1 * quadSubst (bigPolyVec S 1 1 0 j)) i +
          ((bivariateRecC G 0 (2 * 0 + 1)).map C *ᵥ
            fun r ↦ quadSubst (bigPolyVec S 0 0 0 r)) i at hi
      rw [mulVec_even_split_apply, ← quadSubst_matrix_mulVec] at hi
      refine eq_of_quadSubst_add_X_zero_mul_X_one ?_
      simp only [Pi.add_apply, quadSubst_add, quadSubst_mul, quadSubst_X_zero]
      calc X 0 ^ 2 * quadSubst (bigPolyVec S 1 0 0 i) +
              X 0 * (X 1 * quadSubst (bigPolyVec S 0 1 0 i))
          = X 0 * (X 0 * quadSubst (bigPolyVec S 1 0 0 i) +
              X 1 * quadSubst (bigPolyVec S 0 1 0 i)) := by ring
        _ = _ := by rw [hi]; ring
    exact ⟨funext fun i ↦ (hrow i).1, fun _ ↦ funext fun i ↦ (hrow i).2, fun m h ↦ by omega⟩
  | succ m =>
    rw [symmMOPS_even_succ_eq_bigPolyVec hSsym m] at hrec
    have hrow (i : Fin (2 * (m + 1) + 2)) :
        (fun r ↦ X 0 * bigPolyVec S 1 0 (m + 1) r) i =
          (((bivariateShiftMat ℝ 0 (2 * (m + 1) + 1)).map C) *ᵥ bigPolyVec S 0 0 (m + 1 + 1) +
            ((bivariateRecC G 0 (2 * (m + 1) + 1)).map C) *ᵥ bigPolyVec S 0 0 (m + 1)) i ∧
        bigPolyVec S 0 1 (m + 1) i =
          (((bivariateShiftMat ℝ 0 (2 * (m + 1) + 1)).map C) *ᵥ bigPolyVec S 1 1 (m + 1) +
            ((bivariateRecC G 0 (2 * (m + 1) + 1)).map C) *ᵥ bigPolyVec S 1 1 m) i := by
      have hi := congrFun hrec i
      change X 0 * (X 0 * quadSubst (bigPolyVec S 1 0 (m + 1) i) +
          X 1 * quadSubst (bigPolyVec S 0 1 (m + 1) i)) =
        ((bivariateShiftMat ℝ 0 (2 * (m + 1) + 1)).map C *ᵥ fun j ↦
            quadSubst (bigPolyVec S 0 0 (m + 1 + 1) j) +
              X 0 * X 1 * quadSubst (bigPolyVec S 1 1 (m + 1) j)) i +
          ((bivariateRecC G 0 (2 * (m + 1) + 1)).map C *ᵥ fun j ↦
            quadSubst (bigPolyVec S 0 0 (m + 1) j) +
              X 0 * X 1 * quadSubst (bigPolyVec S 1 1 m j)) i at hi
      rw [mulVec_even_split_apply, mulVec_even_split_apply] at hi
      refine eq_of_quadSubst_add_X_zero_mul_X_one ?_
      simp only [Pi.add_apply, quadSubst_add, quadSubst_mul, quadSubst_X_zero]
      calc X 0 ^ 2 * quadSubst (bigPolyVec S 1 0 (m + 1) i) +
              X 0 * (X 1 * quadSubst (bigPolyVec S 0 1 (m + 1) i))
          = X 0 * (X 0 * quadSubst (bigPolyVec S 1 0 (m + 1) i) +
              X 1 * quadSubst (bigPolyVec S 0 1 (m + 1) i)) := by ring
        _ = _ := by rw [hi]; ring
    refine ⟨funext fun i ↦ (hrow i).1, fun h ↦ by omega, fun m' hm' ↦ ?_⟩
    obtain rfl : m' = m := by omega
    exact funext fun i ↦ (hrow i).2

private lemma shortRel_bigPoly_k1_zero_even {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) :
    bigPolyVec S 0 0 0 = ((bivariateShiftMat ℝ 1 0).map C) *ᵥ bigPolyVec S 0 1 0 := by
  have hSsym := isXYSymmetricMonicPS_of_isXYSymmetricWeight hS hΩ_meas hW
  have hrec := symm_three_term_recurrence_zero hS hΩ_meas
    (isCentrallySymmetricWeight_of_isXYSymmetricWeight hW) 1
  rw [symmMOPS_zero_eq_bigPolyVec hSsym, symmMOPS_odd_eq_bigPolyVec hSsym 0] at hrec
  funext i
  have hr : ((bivariateShiftMat ℝ 1 0).map C *ᵥ
      (fun j ↦ X 0 * quadSubst (bigPolyVec S 1 0 0 j) +
        X 1 * quadSubst (bigPolyVec S 0 1 0 j))) i =
      X 0 * quadSubst (((bivariateShiftMat ℝ 1 0).map C *ᵥ bigPolyVec S 1 0 0) i) +
        X 1 * quadSubst (((bivariateShiftMat ℝ 1 0).map C *ᵥ bigPolyVec S 0 1 0) i) :=
    mulVec_odd_split_apply (bivariateShiftMat ℝ 1 0) (bigPolyVec S 1 0 0) (bigPolyVec S 0 1 0) i
  have hi' : X 0 * quadSubst 0 + X 1 * quadSubst (bigPolyVec S 0 0 0 i) =
      X 0 * quadSubst (((bivariateShiftMat ℝ 1 0).map C *ᵥ bigPolyVec S 1 0 0) i) +
        X 1 * quadSubst (((bivariateShiftMat ℝ 1 0).map C *ᵥ bigPolyVec S 0 1 0) i) := by
    rw [quadSubst_zero, mul_zero, zero_add]
    exact (congrFun hrec i).trans hr
  exact (eq_of_X_zero_mul_quadSubst_add_X_one_mul hi').2

private lemma shortRel_bigPoly_k1_succ_even {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (m : ℕ) :
    bigPolyVec S 0 0 (m + 1) =
      ((bivariateShiftMat ℝ 1 (2 * (m + 1))).map C) *ᵥ bigPolyVec S 0 1 (m + 1) +
        ((bivariateRecC G 1 (2 * (m + 1))).map C) *ᵥ bigPolyVec S 0 1 m ∧
    (fun r ↦ X 1 * bigPolyVec S 1 1 m r) =
      ((bivariateShiftMat ℝ 1 (2 * (m + 1))).map C) *ᵥ bigPolyVec S 1 0 (m + 1) +
        ((bivariateRecC G 1 (2 * (m + 1))).map C) *ᵥ bigPolyVec S 1 0 m := by
  have hSsym := isXYSymmetricMonicPS_of_isXYSymmetricWeight hS hΩ_meas hW
  have hrec := symm_three_term_recurrence_succ hS hΩ_meas
    (isCentrallySymmetricWeight_of_isXYSymmetricWeight hW) 1 (2 * m + 1)
  have hidx1 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
  have hidx2 : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
  rw [S_eq_cast S hidx1, S_eq_cast S hidx2, symmMOPS_even_succ_eq_bigPolyVec hSsym m,
    symmMOPS_odd_eq_bigPolyVec hSsym (m + 1), symmMOPS_odd_eq_bigPolyVec hSsym m] at hrec
  rw [bivariateShiftMat_eq_cast 1 hidx1, bivariateRecC_eq_cast G 1 hidx1,
    submatrix_map_C_mulVec_cast] at hrec
  have hrow (i : Fin (2 * (m + 1) + 1)) :
      (fun r ↦ X 1 * bigPolyVec S 1 1 m r) i =
        (((bivariateShiftMat ℝ 1 (2 * (m + 1))).map C) *ᵥ bigPolyVec S 1 0 (m + 1) +
          ((bivariateRecC G 1 (2 * (m + 1))).map C) *ᵥ bigPolyVec S 1 0 m) i ∧
      bigPolyVec S 0 0 (m + 1) i =
        (((bivariateShiftMat ℝ 1 (2 * (m + 1))).map C) *ᵥ bigPolyVec S 0 1 (m + 1) +
          ((bivariateRecC G 1 (2 * (m + 1))).map C) *ᵥ bigPolyVec S 0 1 m) i := by
    have hi := congrFun hrec i
    change X 1 * (quadSubst (bigPolyVec S 0 0 (m + 1) i) +
        X 0 * X 1 * quadSubst (bigPolyVec S 1 1 m i)) =
      ((bivariateShiftMat ℝ 1 (2 * (m + 1))).map C *ᵥ fun j ↦
          X 0 * quadSubst (bigPolyVec S 1 0 (m + 1) j) +
            X 1 * quadSubst (bigPolyVec S 0 1 (m + 1) j)) i +
        ((bivariateRecC G 1 (2 * (m + 1))).map C *ᵥ fun j ↦
          X 0 * quadSubst (bigPolyVec S 1 0 m j) +
            X 1 * quadSubst (bigPolyVec S 0 1 m j)) i at hi
    rw [mulVec_odd_split_apply, mulVec_odd_split_apply] at hi
    refine eq_of_X_zero_mul_quadSubst_add_X_one_mul ?_
    simp only [Pi.add_apply, quadSubst_add, quadSubst_mul, quadSubst_X_one]
    calc X 0 * (X 1 ^ 2 * quadSubst (bigPolyVec S 1 1 m i)) +
            X 1 * quadSubst (bigPolyVec S 0 0 (m + 1) i)
        = X 1 * (quadSubst (bigPolyVec S 0 0 (m + 1) i) +
            X 0 * X 1 * quadSubst (bigPolyVec S 1 1 m i)) := by ring
      _ = _ := by rw [hi]; ring
  exact ⟨funext fun i ↦ (hrow i).2, funext fun i ↦ (hrow i).1⟩

private lemma shortRel_bigPoly_k1_odd {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (n : ℕ) :
    (fun r ↦ X 1 * bigPolyVec S 0 1 n r) =
      ((bivariateShiftMat ℝ 1 (2 * n + 1)).map C) *ᵥ bigPolyVec S 0 0 (n + 1) +
        ((bivariateRecC G 1 (2 * n + 1)).map C) *ᵥ bigPolyVec S 0 0 n ∧
    (n = 0 → bigPolyVec S 1 0 0 = ((bivariateShiftMat ℝ 1 1).map C) *ᵥ bigPolyVec S 1 1 0) ∧
    (∀ m, n = m + 1 → bigPolyVec S 1 0 (m + 1) =
      ((bivariateShiftMat ℝ 1 (2 * (m + 1) + 1)).map C) *ᵥ bigPolyVec S 1 1 (m + 1) +
        ((bivariateRecC G 1 (2 * (m + 1) + 1)).map C) *ᵥ bigPolyVec S 1 1 m) := by
  have hSsym := isXYSymmetricMonicPS_of_isXYSymmetricWeight hS hΩ_meas hW
  have hrec := symm_three_term_recurrence_succ hS hΩ_meas
    (isCentrallySymmetricWeight_of_isXYSymmetricWeight hW) 1 (2 * n)
  have hidx2 : 2 * n + 2 = 2 * (n + 1) := by omega
  rw [S_eq_cast S hidx2, symmMOPS_odd_eq_bigPolyVec hSsym n,
    symmMOPS_even_succ_eq_bigPolyVec hSsym n] at hrec
  cases n with
  | zero =>
    rw [symmMOPS_zero_eq_bigPolyVec hSsym] at hrec
    have hrow (i : Fin 2) :
        (fun r ↦ X 1 * bigPolyVec S 0 1 0 r) i =
          (((bivariateShiftMat ℝ 1 (2 * 0 + 1)).map C) *ᵥ bigPolyVec S 0 0 (0 + 1) +
            ((bivariateRecC G 1 (2 * 0 + 1)).map C) *ᵥ bigPolyVec S 0 0 0) i ∧
        bigPolyVec S 1 0 0 i =
          (((bivariateShiftMat ℝ 1 1).map C) *ᵥ bigPolyVec S 1 1 0) i := by
      have hi := congrFun hrec i
      change X 1 * (X 0 * quadSubst (bigPolyVec S 1 0 0 i) +
          X 1 * quadSubst (bigPolyVec S 0 1 0 i)) =
        ((bivariateShiftMat ℝ 1 (2 * 0 + 1)).map C *ᵥ fun j ↦
            quadSubst (bigPolyVec S 0 0 (0 + 1) j) +
              X 0 * X 1 * quadSubst (bigPolyVec S 1 1 0 j)) i +
          ((bivariateRecC G 1 (2 * 0 + 1)).map C *ᵥ
            fun r ↦ quadSubst (bigPolyVec S 0 0 0 r)) i at hi
      rw [mulVec_even_split_apply, ← quadSubst_matrix_mulVec] at hi
      refine eq_of_quadSubst_add_X_one_mul_X_zero ?_
      simp only [Pi.add_apply, quadSubst_add, quadSubst_mul, quadSubst_X_one]
      calc X 1 ^ 2 * quadSubst (bigPolyVec S 0 1 0 i) +
              X 1 * (X 0 * quadSubst (bigPolyVec S 1 0 0 i))
          = X 1 * (X 0 * quadSubst (bigPolyVec S 1 0 0 i) +
              X 1 * quadSubst (bigPolyVec S 0 1 0 i)) := by ring
        _ = _ := by rw [hi]; ring
    exact ⟨funext fun i ↦ (hrow i).1, fun _ ↦ funext fun i ↦ (hrow i).2, fun m h ↦ by omega⟩
  | succ m =>
    rw [symmMOPS_even_succ_eq_bigPolyVec hSsym m] at hrec
    have hrow (i : Fin (2 * (m + 1) + 2)) :
        (fun r ↦ X 1 * bigPolyVec S 0 1 (m + 1) r) i =
          (((bivariateShiftMat ℝ 1 (2 * (m + 1) + 1)).map C) *ᵥ bigPolyVec S 0 0 (m + 1 + 1) +
            ((bivariateRecC G 1 (2 * (m + 1) + 1)).map C) *ᵥ bigPolyVec S 0 0 (m + 1)) i ∧
        bigPolyVec S 1 0 (m + 1) i =
          (((bivariateShiftMat ℝ 1 (2 * (m + 1) + 1)).map C) *ᵥ bigPolyVec S 1 1 (m + 1) +
            ((bivariateRecC G 1 (2 * (m + 1) + 1)).map C) *ᵥ bigPolyVec S 1 1 m) i := by
      have hi := congrFun hrec i
      change X 1 * (X 0 * quadSubst (bigPolyVec S 1 0 (m + 1) i) +
          X 1 * quadSubst (bigPolyVec S 0 1 (m + 1) i)) =
        ((bivariateShiftMat ℝ 1 (2 * (m + 1) + 1)).map C *ᵥ fun j ↦
            quadSubst (bigPolyVec S 0 0 (m + 1 + 1) j) +
              X 0 * X 1 * quadSubst (bigPolyVec S 1 1 (m + 1) j)) i +
          ((bivariateRecC G 1 (2 * (m + 1) + 1)).map C *ᵥ fun j ↦
            quadSubst (bigPolyVec S 0 0 (m + 1) j) +
              X 0 * X 1 * quadSubst (bigPolyVec S 1 1 m j)) i at hi
      rw [mulVec_even_split_apply, mulVec_even_split_apply] at hi
      refine eq_of_quadSubst_add_X_one_mul_X_zero ?_
      simp only [Pi.add_apply, quadSubst_add, quadSubst_mul, quadSubst_X_one]
      calc X 1 ^ 2 * quadSubst (bigPolyVec S 0 1 (m + 1) i) +
              X 1 * (X 0 * quadSubst (bigPolyVec S 1 0 (m + 1) i))
          = X 1 * (X 0 * quadSubst (bigPolyVec S 1 0 (m + 1) i) +
              X 1 * quadSubst (bigPolyVec S 0 1 (m + 1) i)) := by ring
        _ = _ := by rw [hi]; ring
    exact ⟨funext fun i ↦ (hrow i).1, fun h ↦ by omega, fun m' hm' ↦ by
      obtain rfl : m' = m := by omega
      exact funext fun i ↦ (hrow i).2⟩

/-- Dimension identity `2n + 2 = 2n + 1 + (1 - k) + k` for `k : Fin 2`. -/
theorem dim_one_sub_self (k : Fin 2) (n : ℕ) :
    2 * n + 2 = 2 * n + 1 + (1 - k).1 + k.1 := by fin_cases k <;> omega

/-- Dimension identity `2n + 2 = 2n + 1 + k + (1 - k)` for `k : Fin 2`. -/
theorem dim_self_one_sub (k : Fin 2) (n : ℕ) :
    2 * n + 2 = 2 * n + 1 + k.1 + (1 - k).1 := by fin_cases k <;> omega

/-- Lemma , degree-`0` case of `\eqref{eq-2}`:
`P_0^{(0,0)} = L_{0,k} P_0^{(1-k, k)}`. -/
theorem shortRel_bigPoly_eq2_zero {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) :
    bigPolyVec S 0 0 0 =
      ((bivariateShiftMat ℝ k 0).map C) *ᵥ
        (fun r : Fin 2 ↦ bigPolyVec S (1 - k) k 0 (r.cast (dim_one_sub_self k 0))) := by
  fin_cases k
  · funext i
    simp only [Fin.isValue, Fin.cast_refl, id_eq]
    exact congrFun (shortRel_bigPoly_k0_zero_even hS hΩ_meas hW) i
  · funext i
    simp only [Fin.isValue, Fin.cast_refl, id_eq]
    exact congrFun (shortRel_bigPoly_k1_zero_even hS hΩ_meas hW) i

/-- Lemma , step case of `\eqref{eq-2}` (`n = m + 1`):
`P_{m+1}^{(0,0)} = L_{2(m+1),k} P_{m+1}^{(1-k, k)} + Γ_{2(m+1),k} P_m^{(1-k, k)}`. -/
theorem shortRel_bigPoly_eq2_succ {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) (m : ℕ) :
    bigPolyVec S 0 0 (m + 1) =
      ((bivariateShiftMat ℝ k (2 * (m + 1))).map C) *ᵥ
          (fun r : Fin (2 * (m + 1) + 2) ↦
            bigPolyVec S (1 - k) k (m + 1) (r.cast (dim_one_sub_self k (m + 1)))) +
        ((bivariateRecC G k (2 * (m + 1))).map C) *ᵥ
          (fun r : Fin (2 * m + 2) ↦
            bigPolyVec S (1 - k) k m (r.cast (dim_one_sub_self k m))) := by
  fin_cases k
  · funext i
    simp only [Fin.isValue, Fin.cast_refl, id_eq]
    exact congrFun (shortRel_bigPoly_k0_succ_even hS hΩ_meas hW m).1 i
  · funext i
    simp only [Fin.isValue, Fin.cast_refl, id_eq]
    exact congrFun (shortRel_bigPoly_k1_succ_even hS hΩ_meas hW m).1 i

/-- Lemma , relation `\eqref{eq-1}` (`n = m + 1`):
`X k * P_m^{(1,1)} = L_{2(m+1),k} P_{m+1}^{(k, 1-k)} + Γ_{2(m+1),k} P_m^{(k, 1-k)}`. -/
theorem shortRel_bigPoly_eq1 {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) (m : ℕ) :
    (fun r ↦ X k * bigPolyVec S 1 1 m r) =
      ((bivariateShiftMat ℝ k (2 * (m + 1))).map C) *ᵥ
          (fun r : Fin (2 * (m + 1) + 2) ↦
            bigPolyVec S k (1 - k) (m + 1) (r.cast (dim_self_one_sub k (m + 1)))) +
        ((bivariateRecC G k (2 * (m + 1))).map C) *ᵥ
          (fun r : Fin (2 * m + 2) ↦
            bigPolyVec S k (1 - k) m (r.cast (dim_self_one_sub k m))) := by
  fin_cases k
  · funext i
    simp only [Fin.isValue, Fin.cast_refl, id_eq]
    exact congrFun (shortRel_bigPoly_k0_succ_even hS hΩ_meas hW m).2 i
  · funext i
    simp only [Fin.isValue, Fin.cast_refl, id_eq]
    exact congrFun (shortRel_bigPoly_k1_succ_even hS hΩ_meas hW m).2 i

/-- Lemma , degree-`0` case of `\eqref{eq-4}`:
`P_0^{(k, 1-k)} = L_{1,k} P_0^{(1,1)}`. -/
theorem shortRel_bigPoly_eq4_zero {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) :
    (fun r : Fin 2 ↦ bigPolyVec S k (1 - k) 0 (r.cast (dim_self_one_sub k 0))) =
      ((bivariateShiftMat ℝ k 1).map C) *ᵥ bigPolyVec S 1 1 0 := by
  fin_cases k
  · funext i
    simp only [Fin.isValue, Fin.cast_refl, id_eq]
    exact congrFun ((shortRel_bigPoly_k0_odd hS hΩ_meas hW 0).2.1 rfl) i
  · funext i
    simp only [Fin.isValue, Fin.cast_refl, id_eq]
    exact congrFun ((shortRel_bigPoly_k1_odd hS hΩ_meas hW 0).2.1 rfl) i

/-- Lemma , step case of `\eqref{eq-4}` (`n = m + 1`):
`P_{m+1}^{(k, 1-k)} = L_{2(m+1)+1,k} P_{m+1}^{(1,1)} + Γ_{2(m+1)+1,k} P_m^{(1,1)}`. -/
theorem shortRel_bigPoly_eq4_succ {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) (m : ℕ) :
    (fun r : Fin (2 * (m + 1) + 2) ↦
        bigPolyVec S k (1 - k) (m + 1) (r.cast (dim_self_one_sub k (m + 1)))) =
      ((bivariateShiftMat ℝ k (2 * (m + 1) + 1)).map C) *ᵥ bigPolyVec S 1 1 (m + 1) +
        ((bivariateRecC G k (2 * (m + 1) + 1)).map C) *ᵥ bigPolyVec S 1 1 m := by
  fin_cases k
  · funext i
    simp only [Fin.isValue, Fin.cast_refl, id_eq]
    exact congrFun ((shortRel_bigPoly_k0_odd hS hΩ_meas hW (m + 1)).2.2 m rfl) i
  · funext i
    simp only [Fin.isValue, Fin.cast_refl, id_eq]
    exact congrFun ((shortRel_bigPoly_k1_odd hS hΩ_meas hW (m + 1)).2.2 m rfl) i

/-- Lemma , relation `\eqref{eq-3}`:
`X k * P_n^{(1-k, k)} = L_{2n+1,k} P_{n+1}^{(0,0)} + Γ_{2n+1,k} P_n^{(0,0)}`. -/
theorem shortRel_bigPoly_eq3 {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) (n : ℕ) :
    (fun r : Fin (2 * n + 2) ↦
        X k * bigPolyVec S (1 - k) k n (r.cast (dim_one_sub_self k n))) =
      ((bivariateShiftMat ℝ k (2 * n + 1)).map C) *ᵥ bigPolyVec S 0 0 (n + 1) +
        ((bivariateRecC G k (2 * n + 1)).map C) *ᵥ bigPolyVec S 0 0 n := by
  fin_cases k
  · funext i
    simp only [Fin.isValue, Fin.cast_refl, id_eq]
    exact congrFun (shortRel_bigPoly_k0_odd hS hΩ_meas hW n).1 i
  · funext i
    simp only [Fin.isValue, Fin.cast_refl, id_eq]
    exact congrFun (shortRel_bigPoly_k1_odd hS hΩ_meas hW n).1 i

end ShortRelBigPoly

/-! ### 3. Three-Term Recurrences for Big Polynomial Vectors (Lemma ) -/

section TTRBigPoly

private lemma matrix_map_C_mul_mulVec {m r n : ℕ}
    (M : Matrix (Fin m) (Fin r) ℝ) (N : Matrix (Fin r) (Fin n) ℝ)
    (v : Fin n → MvPolynomial (Fin 2) ℝ) :
    ((M * N).map C) *ᵥ v = (M.map C) *ᵥ ((N.map C) *ᵥ v) := by
  have hmul : (M * N).map (C (σ := Fin 2)) = M.map C * N.map C := by
    ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  rw [hmul, Matrix.mulVec_mulVec]

private lemma matrix_map_C_add_mulVec {m n : ℕ}
    (M N : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → MvPolynomial (Fin 2) ℝ) :
    ((M + N).map C) *ᵥ v = (M.map C) *ᵥ v + (N.map C) *ᵥ v := by
  have hadd : (M + N).map (C (σ := Fin 2)) = M.map C + N.map C := by
    ext i j; simp
  rw [hadd, Matrix.add_mulVec]

private lemma mul_matrix_map_C_mulVec {m n : ℕ} (p : MvPolynomial (Fin 2) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → MvPolynomial (Fin 2) ℝ) :
    (fun i ↦ p * ((M.map C) *ᵥ v) i) = (M.map C) *ᵥ (fun j ↦ p * v j) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma mul_matrix_map_C_mulVec_apply {m n : ℕ} (p : MvPolynomial (Fin 2) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → MvPolynomial (Fin 2) ℝ) (i : Fin m) :
    p * ((M.map C) *ᵥ v) i = ((M.map C) *ᵥ (fun j ↦ p * v j)) i :=
  congrFun (mul_matrix_map_C_mulVec p M v) i

/-- Lemma , degree-`0` case of `\eqref{Big-P0-TTR}`:
`X k * P_0^{(0,0)} = (L_{0,k} L_{1,k}) P_1^{(0,0)} + (L_{0,k} Γ_{1,k}) P_0^{(0,0)}`. -/
theorem ttr_bigPoly_00_zero {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) :
    (fun r ↦ X k * bigPolyVec S 0 0 0 r) =
      ((bivariateShiftMat ℝ k 0 * bivariateShiftMat ℝ k 1).map C) *ᵥ bigPolyVec S 0 0 1 +
        ((bivariateShiftMat ℝ k 0 * bivariateRecC G k 1).map C) *ᵥ bigPolyVec S 0 0 0 := by
  have h0 := shortRel_bigPoly_eq2_zero hS hΩ_meas hW k
  calc (fun r ↦ X k * bigPolyVec S 0 0 0 r)
      = (fun r ↦ X k * (((bivariateShiftMat ℝ k 0).map C) *ᵥ
          (fun j : Fin 2 ↦ bigPolyVec S (1 - k) k 0 (j.cast (dim_one_sub_self k 0)))) r) := by
          rw [h0]; rfl
    _ = ((bivariateShiftMat ℝ k 0).map C) *ᵥ
          (fun j : Fin 2 ↦ X k * bigPolyVec S (1 - k) k 0 (j.cast (dim_one_sub_self k 0))) :=
          mul_matrix_map_C_mulVec _ _ _
    _ = _ := by
          rw [shortRel_bigPoly_eq3 hS hΩ_meas hW k 0, Matrix.mulVec_add,
            matrix_map_C_mul_mulVec, matrix_map_C_mul_mulVec]

/-- Lemma , step case of `\eqref{Big-P0-TTR}` (`n = m + 1`). -/
theorem ttr_bigPoly_00_succ {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) (m : ℕ) :
    (fun r ↦ X k * bigPolyVec S 0 0 (m + 1) r) =
      ((bivariateShiftMat ℝ k (2 * (m + 1)) * bivariateShiftMat ℝ k (2 * (m + 1) + 1)).map C) *ᵥ
          bigPolyVec S 0 0 (m + 2) +
        ((bivariateShiftMat ℝ k (2 * (m + 1)) * bivariateRecC G k (2 * (m + 1) + 1) +
            bivariateRecC G k (2 * (m + 1)) * bivariateShiftMat ℝ k (2 * m + 1)).map C) *ᵥ
          bigPolyVec S 0 0 (m + 1) +
        ((bivariateRecC G k (2 * (m + 1)) * bivariateRecC G k (2 * m + 1)).map C) *ᵥ
          bigPolyVec S 0 0 m := by
  have hs := shortRel_bigPoly_eq2_succ hS hΩ_meas hW k m
  calc (fun r ↦ X k * bigPolyVec S 0 0 (m + 1) r)
      = ((bivariateShiftMat ℝ k (2 * (m + 1))).map C) *ᵥ
          (fun r : Fin (2 * (m + 1) + 2) ↦
            X k * bigPolyVec S (1 - k) k (m + 1) (r.cast (dim_one_sub_self k (m + 1)))) +
        ((bivariateRecC G k (2 * (m + 1))).map C) *ᵥ
          (fun r : Fin (2 * m + 2) ↦
            X k * bigPolyVec S (1 - k) k m (r.cast (dim_one_sub_self k m))) := by
          rw [hs]
          funext i
          simp only [Pi.add_apply, mul_add, mul_matrix_map_C_mulVec_apply]
          rfl
    _ = _ := by
          rw [shortRel_bigPoly_eq3 hS hΩ_meas hW k (m + 1), shortRel_bigPoly_eq3 hS hΩ_meas hW k m]
          simp only [Matrix.mulVec_add, matrix_map_C_add_mulVec, matrix_map_C_mul_mulVec]
          abel

/-- Lemma , degree-`0` case of `\eqref{Big-R0-TTR}`:
`X k * P_0^{(1,1)} = (L_{2,k} L_{3,k}) P_1^{(1,1)} +
(L_{2,k} Γ_{3,k} + Γ_{2,k} L_{1,k}) P_0^{(1,1)}`. -/
theorem ttr_bigPoly_11_zero {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) :
    (fun r ↦ X k * bigPolyVec S 1 1 0 r) =
      ((bivariateShiftMat ℝ k 2 * bivariateShiftMat ℝ k 3).map C) *ᵥ bigPolyVec S 1 1 1 +
        ((bivariateShiftMat ℝ k 2 * bivariateRecC G k 3 +
            bivariateRecC G k 2 * bivariateShiftMat ℝ k 1).map C) *ᵥ bigPolyVec S 1 1 0 := by
  rw [shortRel_bigPoly_eq1 hS hΩ_meas hW k 0, shortRel_bigPoly_eq4_succ hS hΩ_meas hW k 0,
    shortRel_bigPoly_eq4_zero hS hΩ_meas hW k]
  simp only [Matrix.mulVec_add, matrix_map_C_add_mulVec, matrix_map_C_mul_mulVec]
  abel

/-- Lemma , step case of `\eqref{Big-R0-TTR}` (`n = m + 2`). -/
theorem ttr_bigPoly_11_succ {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) (m : ℕ) :
    (fun r ↦ X k * bigPolyVec S 1 1 (m + 1) r) =
      ((bivariateShiftMat ℝ k (2 * (m + 1) + 2) *
            bivariateShiftMat ℝ k (2 * (m + 1) + 3)).map C) *ᵥ bigPolyVec S 1 1 (m + 2) +
        ((bivariateShiftMat ℝ k (2 * (m + 1) + 2) * bivariateRecC G k (2 * (m + 1) + 3) +
            bivariateRecC G k (2 * (m + 1) + 2) *
              bivariateShiftMat ℝ k (2 * (m + 1) + 1)).map C) *ᵥ bigPolyVec S 1 1 (m + 1) +
        ((bivariateRecC G k (2 * (m + 1) + 2) *
            bivariateRecC G k (2 * (m + 1) + 1)).map C) *ᵥ bigPolyVec S 1 1 m := by
  rw [shortRel_bigPoly_eq1 hS hΩ_meas hW k (m + 1),
    shortRel_bigPoly_eq4_succ hS hΩ_meas hW k (m + 1),
    shortRel_bigPoly_eq4_succ hS hΩ_meas hW k m]
  simp only [Matrix.mulVec_add, matrix_map_C_add_mulVec, matrix_map_C_mul_mulVec]
  abel

private lemma ttr_bigPoly_one_sub_self_zero {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) :
    (fun r : Fin 2 ↦
        X k * bigPolyVec S (1 - k) k 0 (r.cast (dim_one_sub_self k 0))) =
      ((bivariateShiftMat ℝ k 1 * bivariateShiftMat ℝ k 2).map C) *ᵥ
          (fun r : Fin 4 ↦
            bigPolyVec S (1 - k) k 1 (r.cast (dim_one_sub_self k 1))) +
        ((bivariateShiftMat ℝ k 1 * bivariateRecC G k 2 +
            bivariateRecC G k 1 * bivariateShiftMat ℝ k 0).map C) *ᵥ
          (fun r : Fin 2 ↦
            bigPolyVec S (1 - k) k 0 (r.cast (dim_one_sub_self k 0))) := by
  rw [shortRel_bigPoly_eq3 hS hΩ_meas hW k 0, shortRel_bigPoly_eq2_succ hS hΩ_meas hW k 0,
    shortRel_bigPoly_eq2_zero hS hΩ_meas hW k]
  simp only [Matrix.mulVec_add, matrix_map_C_add_mulVec, matrix_map_C_mul_mulVec]
  abel

private lemma ttr_bigPoly_one_sub_self_succ {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) (m : ℕ) :
    (fun r : Fin (2 * (m + 1) + 2) ↦
        X k * bigPolyVec S (1 - k) k (m + 1) (r.cast (dim_one_sub_self k (m + 1)))) =
      ((bivariateShiftMat ℝ k (2 * (m + 1) + 1) *
            bivariateShiftMat ℝ k (2 * (m + 1) + 2)).map C) *ᵥ
          (fun r : Fin (2 * (m + 2) + 2) ↦
            bigPolyVec S (1 - k) k (m + 2) (r.cast (dim_one_sub_self k (m + 2)))) +
        ((bivariateShiftMat ℝ k (2 * (m + 1) + 1) * bivariateRecC G k (2 * (m + 1) + 2) +
            bivariateRecC G k (2 * (m + 1) + 1) *
              bivariateShiftMat ℝ k (2 * (m + 1))).map C) *ᵥ
          (fun r : Fin (2 * (m + 1) + 2) ↦
            bigPolyVec S (1 - k) k (m + 1) (r.cast (dim_one_sub_self k (m + 1)))) +
        ((bivariateRecC G k (2 * (m + 1) + 1) *
            bivariateRecC G k (2 * (m + 1))).map C) *ᵥ
          (fun r : Fin (2 * m + 2) ↦
            bigPolyVec S (1 - k) k m (r.cast (dim_one_sub_self k m))) := by
  have hidx : 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by omega
  rw [shortRel_bigPoly_eq3 hS hΩ_meas hW k (m + 1),
    shortRel_bigPoly_eq2_succ hS hΩ_meas hW k (m + 1),
    shortRel_bigPoly_eq2_succ hS hΩ_meas hW k m]
  simp only [bivariateShiftMat_eq_cast k hidx, bivariateRecC_eq_cast G k hidx,
    Fin.cast_refl, Matrix.submatrix_id_id, Matrix.mulVec_add, matrix_map_C_add_mulVec,
    matrix_map_C_mul_mulVec]
  abel

private lemma bivariateShiftMat_zero_mulVec_bigPolyVec_self_one_sub
    (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) (k : Fin 2) :
    ((bivariateShiftMat ℝ k 0).map C) *ᵥ
      (fun r : Fin 2 ↦ bigPolyVec S k (1 - k) 0 (r.cast (dim_self_one_sub k 0))) = 0 := by
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, bigPolyVec_apply]

private lemma ttr_bigPoly_self_one_sub_zero {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) :
    (fun r : Fin 2 ↦
        X k * bigPolyVec S k (1 - k) 0 (r.cast (dim_self_one_sub k 0))) =
      ((bivariateShiftMat ℝ k 1 * bivariateShiftMat ℝ k 2).map C) *ᵥ
          (fun r : Fin 4 ↦
            bigPolyVec S k (1 - k) 1 (r.cast (dim_self_one_sub k 1))) +
        ((bivariateShiftMat ℝ k 1 * bivariateRecC G k 2 +
            bivariateRecC G k 1 * bivariateShiftMat ℝ k 0).map C) *ᵥ
          (fun r : Fin 2 ↦
            bigPolyVec S k (1 - k) 0 (r.cast (dim_self_one_sub k 0))) := by
  have h0 := shortRel_bigPoly_eq4_zero hS hΩ_meas hW k
  have h1 := shortRel_bigPoly_eq1 hS hΩ_meas hW k 0
  have hidx : 2 * (0 + 1) = 2 := by omega
  rw [bivariateShiftMat_eq_cast k hidx, bivariateRecC_eq_cast G k hidx] at h1
  simp only [Fin.cast_refl, Matrix.submatrix_id_id] at h1
  calc (fun r : Fin 2 ↦
          X k * bigPolyVec S k (1 - k) 0 (r.cast (dim_self_one_sub k 0)))
      = (fun r : Fin 2 ↦
          X k * (((bivariateShiftMat ℝ k 1).map C) *ᵥ bigPolyVec S 1 1 0) r) := by
          funext r; rw [congrFun h0 r]
    _ = ((bivariateShiftMat ℝ k 1).map C) *ᵥ (fun r ↦ X k * bigPolyVec S 1 1 0 r) :=
          mul_matrix_map_C_mulVec _ _ _
    _ = ((bivariateShiftMat ℝ k 1).map C) *ᵥ
          (((bivariateShiftMat ℝ k 2).map C) *ᵥ
              (fun r : Fin 4 ↦
                bigPolyVec S k (1 - k) 1 (r.cast (dim_self_one_sub k 1))) +
            ((bivariateRecC G k 2).map C) *ᵥ
              (fun r : Fin 2 ↦
                bigPolyVec S k (1 - k) 0 (r.cast (dim_self_one_sub k 0)))) :=
          congrArg (((bivariateShiftMat ℝ k 1).map C) *ᵥ ·) h1
    _ = _ := by
          simp only [Matrix.mulVec_add, matrix_map_C_add_mulVec, matrix_map_C_mul_mulVec,
            bivariateShiftMat_zero_mulVec_bigPolyVec_self_one_sub, Matrix.mulVec_zero, add_zero]

private lemma ttr_bigPoly_self_one_sub_succ {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) (m : ℕ) :
    (fun r : Fin (2 * (m + 1) + 2) ↦
        X k * bigPolyVec S k (1 - k) (m + 1) (r.cast (dim_self_one_sub k (m + 1)))) =
      ((bivariateShiftMat ℝ k (2 * (m + 1) + 1) *
            bivariateShiftMat ℝ k (2 * (m + 1) + 2)).map C) *ᵥ
          (fun r : Fin (2 * (m + 2) + 2) ↦
            bigPolyVec S k (1 - k) (m + 2) (r.cast (dim_self_one_sub k (m + 2)))) +
        ((bivariateShiftMat ℝ k (2 * (m + 1) + 1) * bivariateRecC G k (2 * (m + 1) + 2) +
            bivariateRecC G k (2 * (m + 1) + 1) *
              bivariateShiftMat ℝ k (2 * (m + 1))).map C) *ᵥ
          (fun r : Fin (2 * (m + 1) + 2) ↦
            bigPolyVec S k (1 - k) (m + 1) (r.cast (dim_self_one_sub k (m + 1)))) +
        ((bivariateRecC G k (2 * (m + 1) + 1) *
            bivariateRecC G k (2 * (m + 1))).map C) *ᵥ
          (fun r : Fin (2 * m + 2) ↦
            bigPolyVec S k (1 - k) m (r.cast (dim_self_one_sub k m))) := by
  have hidx : 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by omega
  have hs := shortRel_bigPoly_eq4_succ hS hΩ_meas hW k m
  have hm1 := shortRel_bigPoly_eq1 hS hΩ_meas hW k (m + 1)
  have hm0 := shortRel_bigPoly_eq1 hS hΩ_meas hW k m
  rw [bivariateShiftMat_eq_cast k hidx, bivariateRecC_eq_cast G k hidx] at hm1
  simp only [Fin.cast_refl, Matrix.submatrix_id_id] at hm1
  calc (fun r : Fin (2 * (m + 1) + 2) ↦
          X k * bigPolyVec S k (1 - k) (m + 1) (r.cast (dim_self_one_sub k (m + 1))))
      = (fun r : Fin (2 * (m + 1) + 2) ↦
          X k * (((bivariateShiftMat ℝ k (2 * (m + 1) + 1)).map C) *ᵥ
              bigPolyVec S 1 1 (m + 1) +
            ((bivariateRecC G k (2 * (m + 1) + 1)).map C) *ᵥ bigPolyVec S 1 1 m) r) := by
          funext r; rw [congrFun hs r]
    _ = ((bivariateShiftMat ℝ k (2 * (m + 1) + 1)).map C) *ᵥ
          (fun r ↦ X k * bigPolyVec S 1 1 (m + 1) r) +
        ((bivariateRecC G k (2 * (m + 1) + 1)).map C) *ᵥ
          (fun r ↦ X k * bigPolyVec S 1 1 m r) := by
          funext i
          simp only [Pi.add_apply, mul_add, mul_matrix_map_C_mulVec_apply]
    _ = ((bivariateShiftMat ℝ k (2 * (m + 1) + 1)).map C) *ᵥ
          (((bivariateShiftMat ℝ k (2 * (m + 1) + 2)).map C) *ᵥ
              (fun r : Fin (2 * (m + 2) + 2) ↦
                bigPolyVec S k (1 - k) (m + 2) (r.cast (dim_self_one_sub k (m + 2)))) +
            ((bivariateRecC G k (2 * (m + 1) + 2)).map C) *ᵥ
              (fun r : Fin (2 * (m + 1) + 2) ↦
                bigPolyVec S k (1 - k) (m + 1) (r.cast (dim_self_one_sub k (m + 1))))) +
        ((bivariateRecC G k (2 * (m + 1) + 1)).map C) *ᵥ
          (((bivariateShiftMat ℝ k (2 * (m + 1))).map C) *ᵥ
              (fun r : Fin (2 * (m + 1) + 2) ↦
                bigPolyVec S k (1 - k) (m + 1) (r.cast (dim_self_one_sub k (m + 1)))) +
            ((bivariateRecC G k (2 * (m + 1))).map C) *ᵥ
              (fun r : Fin (2 * m + 2) ↦
                bigPolyVec S k (1 - k) m (r.cast (dim_self_one_sub k m)))) :=
          congrArg₂ (· + ·)
            (congrArg (((bivariateShiftMat ℝ k (2 * (m + 1) + 1)).map C) *ᵥ ·) hm1)
            (congrArg (((bivariateRecC G k (2 * (m + 1) + 1)).map C) *ᵥ ·) hm0)
    _ = _ := by
          simp only [Matrix.mulVec_add, matrix_map_C_add_mulVec, matrix_map_C_mul_mulVec]
          abel

/-- Lemma , degree-`0` case of `\eqref{Big-P1-TTR}`:
`X k * P_0^{(1,0)} = (L_{1,k} L_{2,k}) P_1^{(1,0)} +
(L_{1,k} Γ_{2,k} + Γ_{1,k} L_{0,k}) P_0^{(1,0)}`. -/
theorem ttr_bigPoly_10_zero {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) :
    (fun r ↦ X k * bigPolyVec S 1 0 0 r) =
      ((bivariateShiftMat ℝ k 1 * bivariateShiftMat ℝ k 2).map C) *ᵥ bigPolyVec S 1 0 1 +
        ((bivariateShiftMat ℝ k 1 * bivariateRecC G k 2 +
            bivariateRecC G k 1 * bivariateShiftMat ℝ k 0).map C) *ᵥ bigPolyVec S 1 0 0 := by
  fin_cases k
  · funext i
    have h := congrFun (ttr_bigPoly_one_sub_self_zero hS hΩ_meas hW 0) i
    simpa [Fin.isValue] using h
  · funext i
    have h := congrFun (ttr_bigPoly_self_one_sub_zero hS hΩ_meas hW 1) i
    simpa [Fin.isValue] using h

/-- Lemma , step case of `\eqref{Big-P1-TTR}` (`n = m + 1`). -/
theorem ttr_bigPoly_10_succ {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) (m : ℕ) :
    (fun r ↦ X k * bigPolyVec S 1 0 (m + 1) r) =
      ((bivariateShiftMat ℝ k (2 * (m + 1) + 1) *
            bivariateShiftMat ℝ k (2 * (m + 1) + 2)).map C) *ᵥ bigPolyVec S 1 0 (m + 2) +
        ((bivariateShiftMat ℝ k (2 * (m + 1) + 1) * bivariateRecC G k (2 * (m + 1) + 2) +
            bivariateRecC G k (2 * (m + 1) + 1) *
              bivariateShiftMat ℝ k (2 * (m + 1))).map C) *ᵥ bigPolyVec S 1 0 (m + 1) +
        ((bivariateRecC G k (2 * (m + 1) + 1) *
            bivariateRecC G k (2 * (m + 1))).map C) *ᵥ bigPolyVec S 1 0 m := by
  fin_cases k
  · funext i
    have h := congrFun (ttr_bigPoly_one_sub_self_succ hS hΩ_meas hW 0 m) i
    simpa [Fin.isValue] using h
  · funext i
    have h := congrFun (ttr_bigPoly_self_one_sub_succ hS hΩ_meas hW 1 m) i
    simpa [Fin.isValue] using h

/-- Lemma , degree-`0` case of `\eqref{Big-R1-TTR}`:
`X k * P_0^{(0,1)} = (L_{1,k} L_{2,k}) P_1^{(0,1)} +
(L_{1,k} Γ_{2,k} + Γ_{1,k} L_{0,k}) P_0^{(0,1)}`. -/
theorem ttr_bigPoly_01_zero {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) :
    (fun r ↦ X k * bigPolyVec S 0 1 0 r) =
      ((bivariateShiftMat ℝ k 1 * bivariateShiftMat ℝ k 2).map C) *ᵥ bigPolyVec S 0 1 1 +
        ((bivariateShiftMat ℝ k 1 * bivariateRecC G k 2 +
            bivariateRecC G k 1 * bivariateShiftMat ℝ k 0).map C) *ᵥ bigPolyVec S 0 1 0 := by
  fin_cases k
  · funext i
    have h := congrFun (ttr_bigPoly_self_one_sub_zero hS hΩ_meas hW 0) i
    simpa [Fin.isValue] using h
  · funext i
    have h := congrFun (ttr_bigPoly_one_sub_self_zero hS hΩ_meas hW 1) i
    simpa [Fin.isValue] using h

/-- Lemma , step case of `\eqref{Big-R1-TTR}` (`n = m + 1`). -/
theorem ttr_bigPoly_01_succ {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) (m : ℕ) :
    (fun r ↦ X k * bigPolyVec S 0 1 (m + 1) r) =
      ((bivariateShiftMat ℝ k (2 * (m + 1) + 1) *
            bivariateShiftMat ℝ k (2 * (m + 1) + 2)).map C) *ᵥ bigPolyVec S 0 1 (m + 2) +
        ((bivariateShiftMat ℝ k (2 * (m + 1) + 1) * bivariateRecC G k (2 * (m + 1) + 2) +
            bivariateRecC G k (2 * (m + 1) + 1) *
              bivariateShiftMat ℝ k (2 * (m + 1))).map C) *ᵥ bigPolyVec S 0 1 (m + 1) +
        ((bivariateRecC G k (2 * (m + 1) + 1) *
            bivariateRecC G k (2 * (m + 1))).map C) *ᵥ bigPolyVec S 0 1 m := by
  fin_cases k
  · funext i
    have h := congrFun (ttr_bigPoly_self_one_sub_succ hS hΩ_meas hW 0 m) i
    simpa [Fin.isValue] using h
  · funext i
    have h := congrFun (ttr_bigPoly_one_sub_self_succ hS hΩ_meas hW 1 m) i
    simpa [Fin.isValue] using h

end TTRBigPoly

end Papers.arxiv_2202_09575
