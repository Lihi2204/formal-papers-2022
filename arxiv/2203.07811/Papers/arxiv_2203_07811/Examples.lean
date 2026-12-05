module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Ran, Michal Wojtylak, "Global
   properties of eigenvalues of parametric rank one perturbations for unstructured and
   structured matrices II", arXiv:2203.07811, https://arxiv.org/abs/2203.07811. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07811.AsymptoticCurves
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Specializations and Concrete Matrix Examples

This module formalizes Remark 3 (specializations $\kappa = 0$ and $k = 1$ of Theorem 1) and
Examples 1–3 from Section 4 of Ran and Wojtylak (`arXiv:2203.07811`), together with compiling
counterexamples and exact repaired statements for arithmetic and indexing discrepancies in the
compiled source.

## Main declarations

- `Papers.arxiv_2203_07811.remark3_kappa_zero`,
  `Papers.arxiv_2203_07811.remark3_k_one`:
  specializations of the Puiseux coefficients and asymptotic expansions at $\infty$ ($\kappa = 0$)
  and at a simple root of $p_{uv}$ ($k = 1$).
- `Papers.arxiv_2203_07811.exampleOneA`, `Papers.arxiv_2203_07811.exampleOneVec`,
  `Papers.arxiv_2203_07811.example1_moments_and_perturbPoly`,
  `Papers.arxiv_2203_07811.remark1_kappa_erratum`,
  `Papers.arxiv_2203_07811.example1_eigenvalues_behavior`:
  Example 1 ($\mathrm{diag}(1, 1/2, 3/2)$ with shared root $\lambda = 1$ of $m_A$ and $p_{uv}$),
  including the disproof of $\kappa = 1$ in Remark 1 and Example 1.
- `Papers.arxiv_2203_07811.exampleTwoA`, `Papers.arxiv_2203_07811.exampleTwoU`,
  `Papers.arxiv_2203_07811.exampleTwoV`, `Papers.arxiv_2203_07811.exampleTwoZeta1`,
  `Papers.arxiv_2203_07811.exampleTwoZeta2`,
  `Papers.arxiv_2203_07811.example2_moments_and_perturbPoly`,
  `Papers.arxiv_2203_07811.example2_root_coefficients`,
  `Papers.arxiv_2203_07811.example2_infty_coeffs_and_erratum`:
  Example 2, including exact algebraic values and certified bounds for $b_1(\zeta_j)$,
  $b_2(\zeta_j)$, $c_{-1}, c_0, c_1 = 5/54$ and disproofs of $c_1 = 23/216$ and
  $b_2(\zeta_2) \approx -0.062$.
- `Papers.arxiv_2203_07811.exampleThreeV`,
  `Papers.arxiv_2203_07811.example3_moments_and_perturbPoly`,
  `Papers.arxiv_2203_07811.example3_infty_coeffs_and_erratum`:
  Example 3 ($\kappa = 1$), including exact $c_{-1}, c_0, c_1 = -\frac{11\sqrt{2}}{24\sqrt{3}}i$,
  polar expansion, and disproof of both the coefficient $-\frac{5\sqrt{2}}{24\sqrt{3}}i$ and the
  polar sign error.

## Source correspondence

Corresponds to Remark 1 (Section 2) and Section 4 (Remark 3 and Examples 1–3) of
`Erratum_2021_12_13_arXiv_version.tex` (arXiv:2203.07811).

## Formalization Notes

Documents and resolves three compiled-source discrepancies:
1. Remark 1 (`L149`) and Example 1 (`L375`) write $\kappa = 1$ when $v^* u \neq 0$, whereas the
   nonvanishing condition `v* u = ... = v* A^(κ-1) u = 0, v* A^κ u ≠ 0` gives $\kappa = 0$.
2. Example 2 states $c_1 = 23/216$ (`L436`) and $46/216$ at $t = 1/2$ (`L447`), whereas the exact
   value is $c_1 = 5/54 = 20/216$ ($40/216$ at $t = 1/2$); it also prints $b_2(\zeta_2) \approx
   -0.062$ (`L425`), whereas $b_2(\zeta_2) = -7/1944 - 241\sqrt{13}/328536 \in (-0.0063, -0.0062)$.
3. Example 3 states $c_1 = -\frac{5\sqrt{2}}{24\sqrt{3}}i$ (`L459`) and writes a minus sign on the
   polar $c_1$ term (`L466`), whereas $c_1 = -\frac{11\sqrt{2}}{24\sqrt{3}}i$ and the polar $c_1$
   term carries a plus sign.
-/

@[expose] public section

open Complex Polynomial Filter Metric Topology
open scoped Matrix Real

namespace Papers.arxiv_2203_07811

section DiagonalHelpers

private lemma aeval_diagonal_fin3 (d : Fin 3 → ℂ) (P : ℂ[X]) :
    Polynomial.aeval (Matrix.diagonal d) P = Matrix.diagonal (fun i ↦ P.eval (d i)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, hP, hQ]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.diagonal_pow]
    ext i j
    by_cases hij : i = j <;> simp [hij]

private lemma notMem_spectrum_diagonal_iff {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℂ) (z : ℂ) :
    z ∉ spectrum ℂ (Matrix.diagonal d) ↔ ∀ i : n, z ≠ d i := by
  rw [← isUnit_sub_iff_notMem_spectrum]
  have hsub : z • (1 : Matrix n n ℂ) - Matrix.diagonal d = Matrix.diagonal (fun i ↦ z - d i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsub, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  simp [isUnit_iff_ne_zero, sub_ne_zero]

private lemma inv_sub_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℂ) {z : ℂ} (hz : ∀ i : n, z ≠ d i) :
    (z • (1 : Matrix n n ℂ) - Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (z - d i)⁻¹) := by
  have hsub : z • (1 : Matrix n n ℂ) - Matrix.diagonal d = Matrix.diagonal (fun i ↦ z - d i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsub]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [mul_inv_cancel₀ (sub_ne_zero.mpr (hz i))]
  · simp [hij]

private lemma minpoly_diagonal_fin3 {d : Fin 3 → ℂ} (hd : Function.Injective d) :
    minpoly ℂ (Matrix.diagonal d) =
      (X - C (d 0)) * (X - C (d 1)) * (X - C (d 2)) ∧
    (minpoly ℂ (Matrix.diagonal d)).natDegree = 3 := by
  let P : ℂ[X] := (X - C (d 0)) * (X - C (d 1)) * (X - C (d 2))
  have hP_monic : P.Monic :=
    ((monic_X_sub_C _).mul (monic_X_sub_C _)).mul (monic_X_sub_C _)
  have hP_deg : P.natDegree = 3 := by
    dsimp only [P]
    rw [natDegree_mul (((monic_X_sub_C _).mul (monic_X_sub_C _)).ne_zero)
        (monic_X_sub_C _).ne_zero,
      natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero]
    simp
  have hP_aeval : Polynomial.aeval (Matrix.diagonal d) P = 0 := by
    rw [aeval_diagonal_fin3]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [P, eval_mul, eval_sub, eval_X, eval_C, Matrix.diagonal_apply_eq,
        Matrix.zero_apply]
      fin_cases i <;> simp
    · simp [hij]
  have hdvd : minpoly ℂ (Matrix.diagonal d) ∣ P := minpoly.dvd ℂ (Matrix.diagonal d) hP_aeval
  have hmin_monic : (minpoly ℂ (Matrix.diagonal d)).Monic :=
    minpoly.monic (Algebra.IsIntegral.isIntegral (Matrix.diagonal d))
  have hmin_eval : ∀ i : Fin 3, (minpoly ℂ (Matrix.diagonal d)).eval (d i) = 0 := by
    intro i
    have ha := minpoly.aeval ℂ (Matrix.diagonal d)
    rw [aeval_diagonal_fin3] at ha
    have hdiag := congrFun (congrFun ha i) i
    simpa using hdiag
  obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr (hmin_eval 0)
  have hQ₁_root1 : Q₁.eval (d 1) = 0 := by
    have h0 := hmin_eval 1
    rw [hQ₁, eval_mul, eval_sub, eval_X, eval_C] at h0
    have hne : d 1 - d 0 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by cases hd h)
    exact (mul_eq_zero.mp h0).resolve_left hne
  obtain ⟨Q₂, hQ₂⟩ := Polynomial.dvd_iff_isRoot.mpr hQ₁_root1
  have hQ₂_root2 : Q₂.eval (d 2) = 0 := by
    have h0 := hmin_eval 2
    rw [hQ₁, hQ₂, eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C] at h0
    have hne0 : d 2 - d 0 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by cases hd h)
    have hne1 : d 2 - d 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by cases hd h)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hne0)).resolve_left hne1
  obtain ⟨Q₃, hQ₃⟩ := Polynomial.dvd_iff_isRoot.mpr hQ₂_root2
  have hdvd' : P ∣ minpoly ℂ (Matrix.diagonal d) := by
    refine ⟨Q₃, ?_⟩
    rw [hQ₁, hQ₂, hQ₃]
    dsimp only [P]
    ring
  have heq : minpoly ℂ (Matrix.diagonal d) = P :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hP_monic hmin_monic hdvd'
      (Polynomial.natDegree_le_of_dvd hdvd hP_monic.ne_zero)
  exact ⟨heq, heq ▸ hP_deg⟩

private lemma diagonal_fin3_perturbPoly {d : Fin 3 → ℂ} (hd : Function.Injective d)
    (u v : Fin 3 → ℂ) :
    perturbPoly (Matrix.diagonal d) u v =
      C (star (v 0) * u 0) * (X - C (d 1)) * (X - C (d 2)) +
      C (star (v 1) * u 1) * (X - C (d 0)) * (X - C (d 2)) +
      C (star (v 2) * u 2) * (X - C (d 0)) * (X - C (d 1)) := by
  let A := Matrix.diagonal d
  let Rhs : ℂ[X] :=
    C (star (v 0) * u 0) * (X - C (d 1)) * (X - C (d 2)) +
    C (star (v 1) * u 1) * (X - C (d 0)) * (X - C (d 2)) +
    C (star (v 2) * u 2) * (X - C (d 0)) * (X - C (d 1))
  have hmin := (minpoly_diagonal_fin3 hd).1
  have hinf : Set.Infinite {z : ℂ | (perturbPoly A u v).eval z = Rhs.eval z} := by
    have hsub : {z : ℂ | ∀ i : Fin 3, z ≠ d i} ⊆
        {z : ℂ | (perturbPoly A u v).eval z = Rhs.eval z} := by
      intro z hz
      change (perturbPoly A u v).eval z = Rhs.eval z
      have hz_not : z ∉ spectrum ℂ A := (notMem_spectrum_diagonal_iff d z).mpr hz
      rw [eval_perturbPoly_eq_mul_resolventForm A u v hz_not, hmin, resolventForm_def,
        inv_sub_diagonal d hz]
      have hdot : dotProduct (star v) ((Matrix.diagonal (fun i ↦ (z - d i)⁻¹)) *ᵥ u) =
          ∑ i : Fin 3, star (v i) * u i * (z - d i)⁻¹ := by
        simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three, Pi.star_apply]
        ring
      rw [hdot]
      simp only [eval_mul, eval_sub, eval_X, eval_C, eval_add, Rhs, Fin.sum_univ_three]
      have h0 : z - d 0 ≠ 0 := sub_ne_zero.mpr (hz 0)
      have h1 : z - d 1 ≠ 0 := sub_ne_zero.mpr (hz 1)
      have h2 : z - d 2 ≠ 0 := sub_ne_zero.mpr (hz 2)
      field_simp
    have hfin_set : ({d 0, d 1, d 2} : Set ℂ).Finite := by simp
    have hcompl_inf : ({d 0, d 1, d 2} : Set ℂ)ᶜ.Infinite := by
      intro hfin
      exact Set.infinite_univ (Set.union_compl_self ({d 0, d 1, d 2} : Set ℂ) ▸ hfin_set.union hfin)
    refine hcompl_inf.mono ?_
    intro z hz
    refine hsub fun i hzi ↦ hz ?_
    fin_cases i <;> simp [hzi]
  exact Polynomial.eq_of_infinite_eval_eq (perturbPoly A u v) Rhs hinf

private lemma diagonal_fin3_moment (d u v : Fin 3 → ℂ) (j : ℕ) :
    dotProduct (star v) (((Matrix.diagonal d) ^ j) *ᵥ u) =
      star (v 0) * u 0 * d 0 ^ j + star (v 1) * u 1 * d 1 ^ j +
        star (v 2) * u 2 * d 2 ^ j := by
  rw [Matrix.diagonal_pow, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.mulVec_diagonal, Pi.star_apply, Pi.pow_apply]
  ring

private lemma diagonal_fin3_resolventMoment (d u v : Fin 3 → ℂ) {z : ℂ}
    (hz : ∀ i : Fin 3, z ≠ d i) (m : ℕ) :
    resolventMoment (Matrix.diagonal d) u v z m =
      star (v 0) * u 0 * (z - d 0)⁻¹ ^ m +
      star (v 1) * u 1 * (z - d 1)⁻¹ ^ m +
      star (v 2) * u 2 * (z - d 2)⁻¹ ^ m := by
  rw [resolventMoment_def, inv_sub_diagonal d hz, Matrix.diagonal_pow, dotProduct,
    Fin.sum_univ_three]
  simp only [Matrix.mulVec_diagonal, Pi.star_apply, Pi.pow_apply]
  ring

end DiagonalHelpers

section RemarkThree

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Specialization of Theorem 1(iii) to the generic case `κ = 0` (`v* u ≠ 0`):
explicit formulas for `c_{-1}`, `c_0`, `c_1` together with the first- and second-order
asymptotic approximations of the single diverging eigenvalue. -/
theorem remark3_kappa_zero (A : Matrix n n ℂ) (u v : n → ℂ)
    (h₀ : dotProduct (star v) u ≠ 0) :
    puiseuxInftyCoeffNegOne A u v 0 = dotProduct (star v) u ∧
    puiseuxInftyCoeffZero A u v 0 = dotProduct (star v) (A *ᵥ u) / dotProduct (star v) u ∧
    puiseuxInftyCoeffOne A u v 0 =
      (1 / (dotProduct (star v) u) ^ 2) *
        (dotProduct (star v) ((A ^ 2) *ᵥ u) -
          (dotProduct (star v) (A *ᵥ u)) ^ 2 / dotProduct (star v) u) ∧
    ∃ R > (0 : ℝ), ∃ C₀ ≥ (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ lam : ℂ → ℂ,
      Filter.Tendsto (fun τ ↦ ‖lam τ‖) (Bornology.cobounded ℂ) atTop ∧
      ∀ τ : ℂ, R < ‖τ‖ →
        lam τ ∈ spectrum ℂ (perturbMatrix A u v τ) \ spectrum ℂ A ∧
        ‖lam τ - (dotProduct (star v) u * τ +
          dotProduct (star v) (A *ᵥ u) / dotProduct (star v) u)‖ ≤ C₀ * ‖τ‖⁻¹ ∧
        ‖lam τ - (dotProduct (star v) u * τ +
          dotProduct (star v) (A *ᵥ u) / dotProduct (star v) u +
          (1 / (dotProduct (star v) u) ^ 2) *
            (dotProduct (star v) ((A ^ 2) *ᵥ u) -
              (dotProduct (star v) (A *ᵥ u)) ^ 2 / dotProduct (star v) u) * τ⁻¹)‖ ≤
          C₁ * ‖τ‖ ^ (-2 : ℝ) := by
  have hc_m1 : puiseuxInftyCoeffNegOne A u v 0 = dotProduct (star v) u := by
    simp [puiseuxInftyCoeffNegOne_def]
  have hc_0 : puiseuxInftyCoeffZero A u v 0 =
      dotProduct (star v) (A *ᵥ u) / dotProduct (star v) u := by
    simp [puiseuxInftyCoeffZero_def]
  have hc_1 : puiseuxInftyCoeffOne A u v 0 =
      (1 / (dotProduct (star v) u) ^ 2) *
        (dotProduct (star v) ((A ^ 2) *ᵥ u) -
          (dotProduct (star v) (A *ᵥ u)) ^ 2 / dotProduct (star v) u) := by
    rw [puiseuxInftyCoeffOne_def, puiseuxInftyCoeffOneWith_def, hc_m1]
    simp only [Nat.cast_zero, zero_add, pow_zero, Matrix.one_mulVec, pow_one]
    ring
  refine ⟨hc_m1, hc_0, hc_1, ?_⟩
  have h₀' : dotProduct (star v) ((A ^ 0) *ᵥ u) ≠ 0 := by simpa using h₀
  obtain ⟨R, hR, C₁, hC₁, lam_fn, hdiv, hmain⟩ :=
    exists_eigenvalues_puiseux_at_infty A u v 0 (fun j hj ↦ (Nat.not_lt_zero j hj).elim) h₀'
  set c₁ := puiseuxInftyCoeffOne A u v 0
  refine ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _), ‖c₁‖ + C₁,
    add_nonneg (norm_nonneg _) hC₁, C₁, hC₁, lam_fn 0, hdiv 0, fun τ hτ_gt ↦ ?_⟩
  have hτ_R : R < ‖τ‖ := lt_of_le_of_lt (le_max_left _ _) hτ_gt
  have hτ_one : 1 < ‖τ‖ := lt_of_le_of_lt (le_max_right _ _) hτ_gt
  have hτ_pos : 0 < ‖τ‖ := lt_trans one_pos hτ_one
  obtain ⟨hspec, _, hbd, _⟩ := hmain τ hτ_R
  have hc_exp1 : (τ ^ ((1 : ℂ) / ((0 : ℕ) + 1 : ℂ))) = τ := by simp
  have hc_exp_m1 : (τ ^ (-(1 : ℂ) / ((0 : ℕ) + 1 : ℂ))) = τ⁻¹ := by
    rw [Nat.cast_zero, zero_add, div_one, Complex.cpow_neg_one]
  have hrpow_m2 : ‖τ‖ ^ (-(2 : ℝ) / ((0 : ℕ) + 1 : ℝ)) = ‖τ‖ ^ (-2 : ℝ) := by
    rw [Nat.cast_zero, zero_add, div_one]
  have hbd2 : ‖lam_fn 0 τ - (dotProduct (star v) u * τ +
      dotProduct (star v) (A *ᵥ u) / dotProduct (star v) u + c₁ * τ⁻¹)‖ ≤ C₁ * ‖τ‖ ^ (-2 : ℝ) := by
    rw [hc_m1, hc_0, hc_exp1, hc_exp_m1, hrpow_m2] at hbd
    exact hbd
  refine ⟨hspec 0, ?_, ?_⟩
  · set L0 := dotProduct (star v) u * τ + dotProduct (star v) (A *ᵥ u) / dotProduct (star v) u
    have hsplit : lam_fn 0 τ - L0 = (lam_fn 0 τ - (L0 + c₁ * τ⁻¹)) + c₁ * τ⁻¹ := by ring
    have hpow_le : ‖τ‖ ^ (-2 : ℝ) ≤ ‖τ‖⁻¹ := by
      have h1 : ‖τ‖ ^ (-1 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hτ_one.le (by norm_num)
      have h2 : ‖τ‖ ^ (-2 : ℝ) = ‖τ‖⁻¹ * ‖τ‖ ^ (-1 : ℝ) := by
        rw [show (-2 : ℝ) = (-1 : ℝ) + (-1 : ℝ) by norm_num, Real.rpow_add hτ_pos]
        rw [Real.rpow_neg_one]
      rw [h2]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hτ_pos.le) h1
    have htri : ‖lam_fn 0 τ - L0‖ ≤ ‖lam_fn 0 τ - (L0 + c₁ * τ⁻¹)‖ + ‖c₁‖ * ‖τ‖⁻¹ := by
      rw [hsplit, ← norm_inv, ← norm_mul]
      exact norm_add_le _ _
    have hmul_le : C₁ * ‖τ‖ ^ (-2 : ℝ) ≤ C₁ * ‖τ‖⁻¹ :=
      mul_le_mul_of_nonneg_left hpow_le hC₁
    linarith
  · rw [← hc_1]
    exact hbd2

/-- Specialization of Theorem 1(iv) to the generic simple-root case `k = 1`:
explicit formulas for `b_1(ζ)` and `b_2(ζ)` together with the first- and second-order
asymptotic approximations around `ζ`. -/
theorem remark3_k_one (A : Matrix n n ℂ) (u v : n → ℂ) {ζ : ℂ}
    (hmult : (perturbPoly A u v).rootMultiplicity ζ = 1)
    (hmin : (minpoly ℂ A).eval ζ ≠ 0) :
    resolventMoment A u v ζ 2 ≠ 0 ∧
    puiseuxRootCoeffOne A u v ζ 1 = (resolventMoment A u v ζ 2)⁻¹ ∧
    puiseuxRootCoeffTwo A u v ζ 1 =
      -(resolventMoment A u v ζ 3) / (resolventMoment A u v ζ 2) ^ 3 ∧
    ∃ R > (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ), ∃ lam : ℂ → ℂ,
      ∀ τ : ℂ, R < ‖τ‖ →
        lam τ ∈ spectrum ℂ (perturbMatrix A u v τ) \ spectrum ℂ A ∧
        ‖lam τ - (ζ - (resolventMoment A u v ζ 2)⁻¹ * τ⁻¹)‖ ≤ C₁ * ‖τ‖ ^ (-2 : ℝ) ∧
        ‖lam τ - (ζ - (resolventMoment A u v ζ 2)⁻¹ * τ⁻¹ -
          (-(resolventMoment A u v ζ 3) / (resolventMoment A u v ζ 2) ^ 3) * (τ ^ 2)⁻¹)‖ ≤
          C₂ * ‖τ‖ ^ (-3 : ℝ) := by
  have ha2 : resolventMoment A u v ζ 2 ≠ 0 :=
    resolventMoment_succ_ne_zero A u v le_rfl hmult hmin
  have hb1 : puiseuxRootCoeffOne A u v ζ 1 = (resolventMoment A u v ζ 2)⁻¹ := by
    rw [puiseuxRootCoeffOne_def]
    simp only [Nat.cast_one, one_add_one_eq_two, div_one, Complex.cpow_neg_one]
  have hb2 : puiseuxRootCoeffTwo A u v ζ 1 =
      -(resolventMoment A u v ζ 3) / (resolventMoment A u v ζ 2) ^ 3 := by
    rw [puiseuxRootCoeffTwo_def, puiseuxRootCoeffTwoWith_def, hb1]
    simp only [Nat.cast_one]
    field_simp
  refine ⟨ha2, hb1, hb2, ?_⟩
  obtain ⟨_, R, hR, C₂, hC₂, _, lam_fn, _, _, _, hmain⟩ :=
    exists_eigenvalues_puiseux_at_root A u v le_rfl hmult hmin
  set b₂ := puiseuxRootCoeffTwo A u v ζ 1
  refine ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _), ‖b₂‖ + C₂,
    add_nonneg (norm_nonneg _) hC₂, C₂, hC₂, lam_fn 0, fun τ hτ_gt ↦ ?_⟩
  have hτ_R : R < ‖τ‖ := lt_of_le_of_lt (le_max_left _ _) hτ_gt
  have hτ_one : 1 < ‖τ‖ := lt_of_le_of_lt (le_max_right _ _) hτ_gt
  have hτ_pos : 0 < ‖τ‖ := lt_trans one_pos hτ_one
  obtain ⟨hspec, _, hbd, _⟩ := hmain τ hτ_R
  have hexp1 : (τ ^ (-(1 : ℂ) / ((1 : ℕ) : ℂ))) = τ⁻¹ := by
    rw [Nat.cast_one, div_one, Complex.cpow_neg_one]
  have hexp2 : (τ ^ (-(2 : ℂ) / ((1 : ℕ) : ℂ))) = (τ ^ 2)⁻¹ := by
    rw [Nat.cast_one, div_one, show (-(2 : ℂ)) = ((-2 : ℤ) : ℂ) by norm_num,
      Complex.cpow_intCast, zpow_neg, zpow_ofNat]
  have hrpow_m3 : ‖τ‖ ^ (-(3 : ℝ) / ((1 : ℕ) : ℝ)) = ‖τ‖ ^ (-3 : ℝ) := by
    rw [Nat.cast_one, div_one]
  have hbd3 : ‖lam_fn 0 τ - (ζ - (resolventMoment A u v ζ 2)⁻¹ * τ⁻¹ - b₂ * (τ ^ 2)⁻¹)‖ ≤
      C₂ * ‖τ‖ ^ (-3 : ℝ) := by
    rw [hb1, hexp1, hexp2, hrpow_m3] at hbd
    exact hbd
  refine ⟨hspec 0, ?_, ?_⟩
  · set L1 := ζ - (resolventMoment A u v ζ 2)⁻¹ * τ⁻¹
    have hsplit :
        lam_fn 0 τ - L1 = (lam_fn 0 τ - (L1 - b₂ * (τ ^ 2)⁻¹)) - b₂ * (τ ^ 2)⁻¹ := by ring
    have hpow_le : ‖τ‖ ^ (-3 : ℝ) ≤ ‖τ‖ ^ (-2 : ℝ) := by
      have h1 : ‖τ‖ ^ (-1 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hτ_one.le (by norm_num)
      have h2 : ‖τ‖ ^ (-3 : ℝ) = ‖τ‖ ^ (-2 : ℝ) * ‖τ‖ ^ (-1 : ℝ) := by
        rw [show (-3 : ℝ) = (-2 : ℝ) + (-1 : ℝ) by norm_num, Real.rpow_add hτ_pos]
      rw [h2]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hτ_pos.le _) h1
    have hnorm_sq : ‖(τ ^ 2)⁻¹‖ = ‖τ‖ ^ (-2 : ℝ) := by
      rw [norm_inv, norm_pow, ← Real.rpow_natCast, ← Real.rpow_neg hτ_pos.le]
      norm_num
    have htri : ‖lam_fn 0 τ - L1‖ ≤
        ‖lam_fn 0 τ - (L1 - b₂ * (τ ^ 2)⁻¹)‖ + ‖b₂‖ * ‖τ‖ ^ (-2 : ℝ) := by
      rw [hsplit, ← hnorm_sq, ← norm_mul]
      exact norm_sub_le _ _
    have hmul_le : C₂ * ‖τ‖ ^ (-3 : ℝ) ≤ C₂ * ‖τ‖ ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow_le hC₂
    linarith
  · rw [← hb2]
    exact hbd3

end RemarkThree

section ExampleOneAndRemarkOne

/-- Matrix `A = diag(1, 1/2, 3/2)` of Example 1. -/
noncomputable def exampleOneA : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![(1 : ℂ), (1 / 2 : ℂ), (3 / 2 : ℂ)]

/-- Defining formula for `exampleOneA`. -/
theorem exampleOneA_def :
    exampleOneA = Matrix.diagonal ![(1 : ℂ), (1 / 2 : ℂ), (3 / 2 : ℂ)] :=
  rfl

/-- Perturbation vector `u = v = (0, 1, 1)^T` of Example 1. -/
noncomputable def exampleOneVec : Fin 3 → ℂ := ![0, 1, 1]

/-- Defining formula for `exampleOneVec`. -/
theorem exampleOneVec_def : exampleOneVec = ![0, 1, 1] := rfl

private lemma exampleOne_diag_inj : Function.Injective ![(1 : ℂ), (1 / 2 : ℂ), (3 / 2 : ℂ)] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij

/-- Exact minimal polynomial, zeroth moment (`v* u = 2 ≠ 0`, so `κ = 0`), and perturbation
polynomial `p_{uv}(λ) = 2(λ - 1)^2` for Example 1, showing that `1` is a common root of `m_A`
and `p_{uv}`. -/
theorem example1_moments_and_perturbPoly :
    (minpoly ℂ exampleOneA).natDegree = 3 ∧
    (minpoly ℂ exampleOneA).eval 1 = 0 ∧
    dotProduct (star exampleOneVec) exampleOneVec = 2 ∧
    dotProduct (star exampleOneVec) (exampleOneA *ᵥ exampleOneVec) = 2 ∧
    dotProduct (star exampleOneVec) ((exampleOneA ^ 2) *ᵥ exampleOneVec) = 5 / 2 ∧
    perturbPoly exampleOneA exampleOneVec exampleOneVec = C 2 * (X - 1) ^ 2 ∧
    (perturbPoly exampleOneA exampleOneVec exampleOneVec).natDegree = 2 ∧
    (perturbPoly exampleOneA exampleOneVec exampleOneVec).rootMultiplicity 1 = 2 := by
  have hmin := minpoly_diagonal_fin3 exampleOne_diag_inj
  have hmin_eq : minpoly ℂ exampleOneA =
      (X - C 1) * (X - C (1 / 2 : ℂ)) * (X - C (3 / 2 : ℂ)) := hmin.1
  have hm0 : dotProduct (star exampleOneVec) exampleOneVec = 2 := by
    rw [← Matrix.one_mulVec exampleOneVec, ← pow_zero exampleOneA, exampleOneA_def,
      diagonal_fin3_moment, exampleOneVec_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    norm_num
  have hm1 : dotProduct (star exampleOneVec) (exampleOneA *ᵥ exampleOneVec) = 2 := by
    rw [← pow_one exampleOneA, exampleOneA_def, diagonal_fin3_moment, exampleOneVec_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    norm_num
  have hm2 : dotProduct (star exampleOneVec) ((exampleOneA ^ 2) *ᵥ exampleOneVec) = 5 / 2 := by
    rw [exampleOneA_def, diagonal_fin3_moment, exampleOneVec_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    norm_num
  have hp : perturbPoly exampleOneA exampleOneVec exampleOneVec = C 2 * (X - 1) ^ 2 := by
    rw [exampleOneA_def, diagonal_fin3_perturbPoly exampleOne_diag_inj, exampleOneVec_def]
    apply Polynomial.funext
    intro z
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, star_zero, star_one, eval_add, eval_mul, eval_sub, eval_pow, eval_X,
      eval_C, eval_one]
    ring
  have hmult : (perturbPoly exampleOneA exampleOneVec exampleOneVec).rootMultiplicity 1 = 2 := by
    rw [hp, show (X - 1 : ℂ[X]) = X - C 1 by simp,
      rootMultiplicity_C_mul (by norm_num : (2 : ℂ) ≠ 0), rootMultiplicity_X_sub_C_pow]
  have hdeg_p : (perturbPoly exampleOneA exampleOneVec exampleOneVec).natDegree = 2 := by
    rw [hp]
    compute_degree!
  refine ⟨hmin.2, ?_, hm0, hm1, hm2, hp, hdeg_p, hmult⟩
  rw [hmin_eq]
  simp

/-- Disproof of the claim in Remark 1 (`L149`) and Example 1 (`L375`) that `v* u ≠ 0` gives
`κ = 1`: whenever `v* u ≠ 0`, any index `κ` satisfying the nonvanishing condition
`(∀ j < κ, v* A^j u = 0) ∧ v* A^κ u ≠ 0` must equal `0` (never `1`). In particular, Example 1
satisfies the condition at `κ = 0` and fails it at `κ = 1`. -/
theorem remark1_kappa_erratum.{u} :
    (∀ {m : Type u} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) (u v : m → ℂ) (κ : ℕ),
      dotProduct (star v) u ≠ 0 →
      (∀ j < κ, dotProduct (star v) ((A ^ j) *ᵥ u) = 0) →
      dotProduct (star v) ((A ^ κ) *ᵥ u) ≠ 0 → κ = 0) ∧
    (0 < (minpoly ℂ exampleOneA).natDegree ∧
      (∀ j < 0, dotProduct (star exampleOneVec) ((exampleOneA ^ j) *ᵥ exampleOneVec) = 0) ∧
      dotProduct (star exampleOneVec) ((exampleOneA ^ 0) *ᵥ exampleOneVec) ≠ 0) ∧
    ¬ ((∀ j < 1, dotProduct (star exampleOneVec) ((exampleOneA ^ j) *ᵥ exampleOneVec) = 0) ∧
      dotProduct (star exampleOneVec) ((exampleOneA ^ 1) *ᵥ exampleOneVec) ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m _ _ A u v κ hvu hzero _
    by_contra hne0
    have h0 := hzero 0 (Nat.pos_of_ne_zero hne0)
    rw [pow_zero, Matrix.one_mulVec] at h0
    exact hvu h0
  · refine ⟨by linarith [example1_moments_and_perturbPoly.1],
      fun j hj ↦ (Nat.not_lt_zero j hj).elim, ?_⟩
    simp [example1_moments_and_perturbPoly.2.2.1]
  · rintro ⟨hzero, _⟩
    have h0 := hzero 0 zero_lt_one
    simp [example1_moments_and_perturbPoly.2.2.1] at h0

/-- Exact eigenvalue structure of `B(τ) = exampleOneA + τ u v*` in Example 1:
`(B(τ)).charpoly = (X - 1) * (X^2 - C (2 + 2τ) X + C (3/4 + 2τ))`, so `1` remains a simple
eigenvalue for every `τ ∈ ℂ`, while for `‖τ‖ ≥ 1` the remaining two eigenvalues split cleanly
into one inside `Metric.ball 1 (1 / 2)` (converging to `1` at rate `O(‖τ‖⁻¹)`) and one outside
`Metric.closedBall 1 1` (diverging to `∞`). -/
theorem example1_eigenvalues_behavior :
    (∀ τ : ℂ,
      (perturbMatrix exampleOneA exampleOneVec exampleOneVec τ).charpoly =
        (X - 1) * (X ^ 2 - C (2 + 2 * τ) * X + C (3 / 4 + 2 * τ))) ∧
    (∀ τ : ℂ,
      1 ∈ spectrum ℂ (perturbMatrix exampleOneA exampleOneVec exampleOneVec τ) ∧
      (perturbMatrix exampleOneA exampleOneVec exampleOneVec τ).charpoly.rootMultiplicity 1 = 1) ∧
    (∀ τ : ℂ, 1 ≤ ‖τ‖ →
      (∃! z ∈ Metric.ball (1 : ℂ) (1 / 2),
        z ∈ spectrum ℂ (perturbMatrix exampleOneA exampleOneVec exampleOneVec τ) ∧ z ≠ 1) ∧
      (∃ z : ℂ, ‖z - 1‖ > 1 ∧
        z ∈ spectrum ℂ (perturbMatrix exampleOneA exampleOneVec exampleOneVec τ))) := by
  have hcof : charpolyCofactor exampleOneA = 1 := by
    have hchar : exampleOneA.charpoly = minpoly ℂ exampleOneA := by
      rw [exampleOneA_def, Matrix.charpoly_diagonal, (minpoly_diagonal_fin3 exampleOne_diag_inj).1,
        Fin.prod_univ_three]
    have hfac := charpoly_eq_charpolyCofactor_mul_minpoly exampleOneA
    rw [hchar] at hfac
    have hmonic : (minpoly ℂ exampleOneA).Monic :=
      minpoly.monic (Algebra.IsIntegral.isIntegral exampleOneA)
    have hmul : charpolyCofactor exampleOneA * minpoly ℂ exampleOneA =
        1 * minpoly ℂ exampleOneA := by rw [← hfac, one_mul]
    exact mul_right_cancel₀ hmonic.ne_zero hmul
  have hchar_eq : ∀ τ : ℂ,
      (perturbMatrix exampleOneA exampleOneVec exampleOneVec τ).charpoly =
        (X - 1) * (X ^ 2 - C (2 + 2 * τ) * X + C (3 / 4 + 2 * τ)) := by
    intro τ
    have hmin : minpoly ℂ exampleOneA =
        (X - C (![(1 : ℂ), 1 / 2, 3 / 2] 0)) * (X - C (![(1 : ℂ), 1 / 2, 3 / 2] 1)) *
          (X - C (![(1 : ℂ), 1 / 2, 3 / 2] 2)) :=
      exampleOneA_def ▸ (minpoly_diagonal_fin3 exampleOne_diag_inj).1
    have hp := example1_moments_and_perturbPoly.2.2.2.2.2.1
    rw [charpoly_perturbMatrix, hcof, one_mul, hmin, hp]
    apply Polynomial.funext
    intro z
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C, eval_one]
    ring
  refine ⟨hchar_eq, ?_, ?_⟩
  · intro τ
    let Qτ : ℂ[X] := X ^ 2 - C (2 + 2 * τ) * X + C (3 / 4 + 2 * τ)
    have hQτ_1 : Qτ.eval 1 = -(1 / 4 : ℂ) := by
      simp only [Qτ, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
      ring
    have hQτ_ne : Qτ.eval 1 ≠ 0 := by
      rw [hQτ_1]
      norm_num
    refine ⟨?_, ?_⟩
    · rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hchar_eq τ, eval_mul]
      simp
    · have hchar_ne : (perturbMatrix exampleOneA exampleOneVec exampleOneVec τ).charpoly ≠ 0 :=
        (Matrix.charpoly_monic _).ne_zero
      rw [hchar_eq τ] at hchar_ne ⊢
      have hQ_root : Qτ.rootMultiplicity 1 = 0 :=
        Polynomial.rootMultiplicity_eq_zero hQτ_ne
      rw [rootMultiplicity_mul hchar_ne, show (X - 1 : ℂ[X]) = X - C 1 by simp,
        rootMultiplicity_X_sub_C, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hQ_root, add_zero]
  · intro τ hτ_ge
    let Qτ : ℂ[X] := X ^ 2 - C (2 + 2 * τ) * X + C (3 / 4 + 2 * τ)
    have hQτ_monic : Qτ.Monic := by
      dsimp only [Qτ]
      monicity!
    have hdeg_Q : Qτ.natDegree = 2 := by
      dsimp only [Qτ]
      compute_degree!
    have hsplit : Qτ.Splits := IsAlgClosed.splits Qτ
    have hcard : Qτ.roots.card = 2 := by
      rw [← Polynomial.Splits.natDegree_eq_card_roots hsplit, hdeg_Q]
    obtain ⟨w₁, w₂, hw_roots⟩ := Multiset.card_eq_two.mp hcard
    have hvieta : Qτ = (X - C w₁) * (X - C w₂) := by
      have hprod := Polynomial.Splits.eq_prod_roots_of_monic hsplit hQτ_monic
      rw [hw_roots] at hprod
      simpa using hprod
    have hroots_eq : ∀ z : ℂ, Qτ.eval z = 0 ↔ z = w₁ ∨ z = w₂ := by
      intro z
      rw [hvieta]
      simp [sub_eq_zero]
    have hQτ_w : ∀ w : ℂ, Qτ.eval w = (w - 1) ^ 2 - 2 * τ * (w - 1) - 1 / 4 := by
      intro w
      simp only [Qτ, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
      ring
    have hsum : (w₁ - 1) + (w₂ - 1) = 2 * τ := by
      have hq0 := congrArg (fun P : ℂ[X] ↦ P.eval 0) hvieta
      have hq1 := congrArg (fun P : ℂ[X] ↦ P.eval 1) hvieta
      simp only [Qτ, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hq0 hq1
      linear_combination hq1 - hq0
    have hprod : (w₁ - 1) * (w₂ - 1) = -(1 / 4 : ℂ) := by
      have hq1 := congrArg (fun P : ℂ[X] ↦ P.eval 1) hvieta
      rw [hQτ_w 1] at hq1
      simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_pow two_ne_zero, mul_zero,
        zero_sub] at hq1
      linear_combination -hq1
    have hnorm_prod : ‖w₁ - 1‖ * ‖w₂ - 1‖ = 1 / 4 := by
      calc ‖w₁ - 1‖ * ‖w₂ - 1‖ = ‖(w₁ - 1) * (w₂ - 1)‖ := (norm_mul _ _).symm
        _ = ‖(-(1 / 4 : ℂ))‖ := by rw [hprod]
        _ = 1 / 4 := by norm_num
    have hnorm_sum : 2 * ‖τ‖ ≤ ‖w₁ - 1‖ + ‖w₂ - 1‖ := by
      calc 2 * ‖τ‖ = ‖2 * τ‖ := by rw [norm_mul, Complex.norm_ofNat]
        _ = ‖(w₁ - 1) + (w₂ - 1)‖ := by rw [hsum]
        _ ≤ ‖w₁ - 1‖ + ‖w₂ - 1‖ := norm_add_le _ _
    have hw_ne1 : ∀ w : ℂ, Qτ.eval w = 0 → w ≠ 1 := by
      intro w hw heq
      rw [heq, hQτ_w 1] at hw
      norm_num at hw
    have hspec_Q : ∀ z : ℂ,
        z ∈ spectrum ℂ (perturbMatrix exampleOneA exampleOneVec exampleOneVec τ) ↔
          z = 1 ∨ Qτ.eval z = 0 := by
      intro z
      rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hchar_eq τ, eval_mul,
        eval_sub, eval_X, eval_one, mul_eq_zero, sub_eq_zero]
    have hdichot : (‖w₁ - 1‖ < 1 / 2 ∧ 1 < ‖w₂ - 1‖) ∨
        (‖w₂ - 1‖ < 1 / 2 ∧ 1 < ‖w₁ - 1‖) := by
      by_cases h1 : ‖w₁ - 1‖ < 1 / 2
      · left
        refine ⟨h1, ?_⟩
        linarith
      · have h1ge : 1 / 2 ≤ ‖w₁ - 1‖ := not_lt.mp h1
        have h2le : ‖w₂ - 1‖ ≤ 1 / 2 := by
          nlinarith [norm_nonneg (w₁ - 1), norm_nonneg (w₂ - 1)]
        by_cases h2eq : ‖w₂ - 1‖ = 1 / 2
        · exfalso
          have h1eq : ‖w₁ - 1‖ = 1 / 2 := by nlinarith
          linarith
        · right
          have h2lt : ‖w₂ - 1‖ < 1 / 2 := lt_of_le_of_ne h2le h2eq
          refine ⟨h2lt, ?_⟩
          linarith
    rcases hdichot with ⟨h1lt, h2gt⟩ | ⟨h2lt, h1gt⟩
    · refine ⟨⟨w₁, ⟨Metric.mem_ball.mpr (by simpa [dist_eq_norm] using h1lt),
        (hspec_Q w₁).mpr (Or.inr ((hroots_eq w₁).mpr (Or.inl rfl))),
        hw_ne1 w₁ ((hroots_eq w₁).mpr (Or.inl rfl))⟩, ?_⟩,
        ⟨w₂, h2gt, (hspec_Q w₂).mpr (Or.inr ((hroots_eq w₂).mpr (Or.inr rfl)))⟩⟩
      rintro z ⟨hz_ball, hz_spec, hz_ne1⟩
      rcases (hspec_Q z).mp hz_spec with rfl | hQz
      · exact (hz_ne1 rfl).elim
      · rcases (hroots_eq z).mp hQz with rfl | rfl
        · rfl
        · exfalso
          rw [Metric.mem_ball, dist_eq_norm] at hz_ball
          linarith
    · refine ⟨⟨w₂, ⟨Metric.mem_ball.mpr (by simpa [dist_eq_norm] using h2lt),
        (hspec_Q w₂).mpr (Or.inr ((hroots_eq w₂).mpr (Or.inr rfl))),
        hw_ne1 w₂ ((hroots_eq w₂).mpr (Or.inr rfl))⟩, ?_⟩,
        ⟨w₁, h1gt, (hspec_Q w₁).mpr (Or.inr ((hroots_eq w₁).mpr (Or.inl rfl)))⟩⟩
      rintro z ⟨hz_ball, hz_spec, hz_ne1⟩
      rcases (hspec_Q z).mp hz_spec with rfl | hQz
      · exact (hz_ne1 rfl).elim
      · rcases (hroots_eq z).mp hQz with rfl | rfl
        · exfalso
          rw [Metric.mem_ball, dist_eq_norm] at hz_ball
          linarith
        · rfl

end ExampleOneAndRemarkOne

section ExampleTwo

/-- Matrix `A = diag(-1, 0, 1)` of Examples 2 and 3. -/
noncomputable def exampleTwoA : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![(-1 : ℂ), 0, 1]

/-- Defining formula for `exampleTwoA`. -/
theorem exampleTwoA_def : exampleTwoA = Matrix.diagonal ![(-1 : ℂ), 0, 1] := rfl

/-- Vector `u = (1, 1, 1)^T` of Examples 2 and 3. -/
noncomputable def exampleTwoU : Fin 3 → ℂ := ![1, 1, 1]

/-- Defining formula for `exampleTwoU`. -/
theorem exampleTwoU_def : exampleTwoU = ![1, 1, 1] := rfl

/-- Vector `v = (1, 2, 3)^T` of Example 2. -/
noncomputable def exampleTwoV : Fin 3 → ℂ := ![1, 2, 3]

/-- Defining formula for `exampleTwoV`. -/
theorem exampleTwoV_def : exampleTwoV = ![1, 2, 3] := rfl

/-- First root `ζ₁ = (-1 + √13) / 6` of `p_{uv}(λ) = 6λ^2 + 2λ - 2` in Example 2. -/
noncomputable def exampleTwoZeta1 : ℂ := (((-1 + Real.sqrt 13) / 6 : ℝ) : ℂ)

/-- Defining formula for `exampleTwoZeta1`. -/
theorem exampleTwoZeta1_def :
    exampleTwoZeta1 = (((-1 + Real.sqrt 13) / 6 : ℝ) : ℂ) :=
  rfl

/-- Second root `ζ₂ = (-1 - √13) / 6` of `p_{uv}(λ) = 6λ^2 + 2λ - 2` in Example 2. -/
noncomputable def exampleTwoZeta2 : ℂ := (((-1 - Real.sqrt 13) / 6 : ℝ) : ℂ)

/-- Defining formula for `exampleTwoZeta2`. -/
theorem exampleTwoZeta2_def :
    exampleTwoZeta2 = (((-1 - Real.sqrt 13) / 6 : ℝ) : ℂ) :=
  rfl

private lemma exampleTwo_diag_inj : Function.Injective ![(-1 : ℂ), 0, 1] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij

private lemma sqrt_13_bounds : (3.6055 : ℝ) < Real.sqrt 13 ∧ Real.sqrt 13 < 3.6056 := by
  have h1 : (3.6055 : ℝ) ^ 2 < 13 := by norm_num
  have h2 : (13 : ℝ) < 3.6056 ^ 2 := by norm_num
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr h1
  · exact (Real.sqrt_lt' (by norm_num)).mpr h2

/-- Minimal polynomial, moments, perturbation polynomial `p_{uv}(λ) = 6λ^2 + 2λ - 2`, and simple
roots `ζ₁`, `ζ₂` (disjoint from `spectrum ℂ A`) in Example 2. -/
theorem example2_moments_and_perturbPoly :
    (minpoly ℂ exampleTwoA).natDegree = 3 ∧
    minpoly ℂ exampleTwoA = X ^ 3 - X ∧
    dotProduct (star exampleTwoV) exampleTwoU = 6 ∧
    dotProduct (star exampleTwoV) (exampleTwoA *ᵥ exampleTwoU) = 2 ∧
    dotProduct (star exampleTwoV) ((exampleTwoA ^ 2) *ᵥ exampleTwoU) = 4 ∧
    perturbPoly exampleTwoA exampleTwoU exampleTwoV = C 6 * X ^ 2 + C 2 * X - C 2 ∧
    exampleTwoZeta1 ≠ exampleTwoZeta2 ∧
    (perturbPoly exampleTwoA exampleTwoU exampleTwoV).rootMultiplicity exampleTwoZeta1 = 1 ∧
    (perturbPoly exampleTwoA exampleTwoU exampleTwoV).rootMultiplicity exampleTwoZeta2 = 1 ∧
    (minpoly ℂ exampleTwoA).eval exampleTwoZeta1 ≠ 0 ∧
    (minpoly ℂ exampleTwoA).eval exampleTwoZeta2 ≠ 0 ∧
    (0.4342 < exampleTwoZeta1.re ∧ exampleTwoZeta1.re < 0.4343) ∧
    (-0.7676 < exampleTwoZeta2.re ∧ exampleTwoZeta2.re < -0.7675) := by
  have hmin := minpoly_diagonal_fin3 exampleTwo_diag_inj
  have hmin_eq : minpoly ℂ exampleTwoA = X ^ 3 - X := by
    rw [exampleTwoA_def, hmin.1]
    apply Polynomial.funext
    intro z
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, eval_mul, eval_sub, eval_pow, eval_X, eval_C]
    ring
  have hm0 : dotProduct (star exampleTwoV) exampleTwoU = 6 := by
    rw [← Matrix.one_mulVec exampleTwoU, ← pow_zero exampleTwoA, exampleTwoA_def,
      diagonal_fin3_moment, exampleTwoU_def, exampleTwoV_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, star_one, star_ofNat]
    norm_num
  have hm1 : dotProduct (star exampleTwoV) (exampleTwoA *ᵥ exampleTwoU) = 2 := by
    rw [← pow_one exampleTwoA, exampleTwoA_def, diagonal_fin3_moment, exampleTwoU_def,
      exampleTwoV_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, star_one, star_ofNat]
    norm_num
  have hm2 : dotProduct (star exampleTwoV) ((exampleTwoA ^ 2) *ᵥ exampleTwoU) = 4 := by
    rw [exampleTwoA_def, diagonal_fin3_moment, exampleTwoU_def, exampleTwoV_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, star_one, star_ofNat]
    norm_num
  have hp : perturbPoly exampleTwoA exampleTwoU exampleTwoV = C 6 * X ^ 2 + C 2 * X - C 2 := by
    rw [exampleTwoA_def, diagonal_fin3_perturbPoly exampleTwo_diag_inj, exampleTwoU_def,
      exampleTwoV_def]
    apply Polynomial.funext
    intro z
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, star_one, star_ofNat, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
      eval_C]
    ring
  have hsq : (Real.sqrt 13 : ℂ) ^ 2 = 13 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
  have hne : exampleTwoZeta1 ≠ exampleTwoZeta2 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [exampleTwoZeta1_def, exampleTwoZeta2_def, Complex.ofReal_re] at hre
    linarith [sqrt_13_bounds.1]
  have hfac : perturbPoly exampleTwoA exampleTwoU exampleTwoV =
      C 6 * ((X - C exampleTwoZeta1) * (X - C exampleTwoZeta2)) := by
    rw [hp]
    apply Polynomial.funext
    intro z
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      exampleTwoZeta1_def, exampleTwoZeta2_def]
    push_cast
    linear_combination (1 / 6 : ℂ) * hsq
  have hprod_nz : ((X - C exampleTwoZeta1) * (X - C exampleTwoZeta2) : ℂ[X]) ≠ 0 :=
    mul_ne_zero (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero
  have hmult1 :
      (perturbPoly exampleTwoA exampleTwoU exampleTwoV).rootMultiplicity exampleTwoZeta1 = 1 := by
    rw [hfac, rootMultiplicity_C_mul (by norm_num : (6 : ℂ) ≠ 0), rootMultiplicity_mul hprod_nz,
      rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      ite_eq_right_iff.mpr fun h ↦ (hne h).elim, add_zero]
  have hmult2 :
      (perturbPoly exampleTwoA exampleTwoU exampleTwoV).rootMultiplicity exampleTwoZeta2 = 1 := by
    rw [hfac, rootMultiplicity_C_mul (by norm_num : (6 : ℂ) ≠ 0), rootMultiplicity_mul hprod_nz,
      rootMultiplicity_X_sub_C,
      ite_eq_right_iff.mpr fun h ↦ (hne.symm h).elim,
      rootMultiplicity_X_sub_C,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, zero_add]
  have hz1_re : 0.4342 < exampleTwoZeta1.re ∧ exampleTwoZeta1.re < 0.4343 := by
    rw [exampleTwoZeta1_def, Complex.ofReal_re]
    constructor <;> linarith [sqrt_13_bounds.1, sqrt_13_bounds.2]
  have hz2_re : -0.7676 < exampleTwoZeta2.re ∧ exampleTwoZeta2.re < -0.7675 := by
    rw [exampleTwoZeta2_def, Complex.ofReal_re]
    constructor <;> linarith [sqrt_13_bounds.1, sqrt_13_bounds.2]
  have hmin1 : (minpoly ℂ exampleTwoA).eval exampleTwoZeta1 ≠ 0 := by
    rw [hmin_eq, eval_sub, eval_pow, eval_X]
    intro h0
    have hfac_eval : exampleTwoZeta1 * (exampleTwoZeta1 - 1) * (exampleTwoZeta1 + 1) = 0 := by
      linear_combination h0
    rcases mul_eq_zero.mp hfac_eval with hmul0 | hp1
    · rcases mul_eq_zero.mp hmul0 with hz0 | hm1'
      · rw [hz0, Complex.zero_re] at hz1_re
        linarith
      · have h1' : exampleTwoZeta1 = 1 := sub_eq_zero.mp hm1'
        rw [h1', Complex.one_re] at hz1_re
        linarith
    · have hm1' : exampleTwoZeta1 = -1 := eq_neg_of_add_eq_zero_left hp1
      rw [hm1', Complex.neg_re, Complex.one_re] at hz1_re
      linarith
  have hmin2 : (minpoly ℂ exampleTwoA).eval exampleTwoZeta2 ≠ 0 := by
    rw [hmin_eq, eval_sub, eval_pow, eval_X]
    intro h0
    have hfac_eval : exampleTwoZeta2 * (exampleTwoZeta2 - 1) * (exampleTwoZeta2 + 1) = 0 := by
      linear_combination h0
    rcases mul_eq_zero.mp hfac_eval with hmul0 | hp1
    · rcases mul_eq_zero.mp hmul0 with hz0 | hm1'
      · rw [hz0, Complex.zero_re] at hz2_re
        linarith
      · have h1' : exampleTwoZeta2 = 1 := sub_eq_zero.mp hm1'
        rw [h1', Complex.one_re] at hz2_re
        linarith
    · have hm1' : exampleTwoZeta2 = -1 := eq_neg_of_add_eq_zero_left hp1
      rw [hm1', Complex.neg_re, Complex.one_re] at hz2_re
      linarith
  exact ⟨hmin.2, hmin_eq, hm0, hm1, hm2, hp, hne, hmult1, hmult2, hmin1, hmin2, hz1_re, hz2_re⟩

private lemma exampleTwo_zeta_ne_diag (z : ℂ) (hz : (minpoly ℂ exampleTwoA).eval z ≠ 0) :
    ∀ i : Fin 3, z ≠ ![(-1 : ℂ), 0, 1] i := by
  have hz_not : z ∉ spectrum ℂ exampleTwoA := notMem_spectrum_of_eval_minpoly_ne_zero _ hz
  rw [exampleTwoA_def, notMem_spectrum_diagonal_iff] at hz_not
  exact hz_not

/-- Exact algebraic expressions and certified decimal bounds for `b_1(ζ₁)`, `b_1(ζ₂)`, `b_2(ζ₁)`,
and `b_2(ζ₂)` in Example 2, together with a formal disproof of the paper's `b_2(ζ₂) ≈ -0.062`
(`L425`), which misses a zero after the decimal point (`b_2(ζ₂) = -7/1944 - 241√13/328536 ≈
-0.006246`). -/
theorem example2_root_coefficients :
    puiseuxRootCoeffOne exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta1 1 =
      (((5 : ℝ) / 108 + Real.sqrt 13 / 1404 : ℝ) : ℂ) ∧
    puiseuxRootCoeffOne exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta2 1 =
      (((5 : ℝ) / 108 - Real.sqrt 13 / 1404 : ℝ) : ℂ) ∧
    puiseuxRootCoeffTwo exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta1 1 =
      (((-(7 : ℝ) / 1944 + 241 * Real.sqrt 13 / 328536 : ℝ) : ℂ)) ∧
    puiseuxRootCoeffTwo exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta2 1 =
      (((-(7 : ℝ) / 1944 - 241 * Real.sqrt 13 / 328536 : ℝ) : ℂ)) ∧
    (0.0488 < (puiseuxRootCoeffOne exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta1 1).re ∧
      (puiseuxRootCoeffOne exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta1 1).re < 0.0490) ∧
    (0.0437 < (puiseuxRootCoeffOne exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta2 1).re ∧
      (puiseuxRootCoeffOne exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta2 1).re < 0.0438) ∧
    (-0.000956 < (puiseuxRootCoeffTwo exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta1 1).re ∧
      (puiseuxRootCoeffTwo exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta1 1).re < -0.000955) ∧
    (-0.0063 < (puiseuxRootCoeffTwo exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta2 1).re ∧
      (puiseuxRootCoeffTwo exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta2 1).re < -0.0062) ∧
    (0.05 : ℝ) <
      ‖puiseuxRootCoeffTwo exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta2 1 -
        (-0.062 : ℂ)‖ ∧
    puiseuxRootCoeffTwo exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta2 1 ≠ (-0.062 : ℂ) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hmin1, hmin2, _, _⟩ := example2_moments_and_perturbPoly
  have hz1_ne := exampleTwo_zeta_ne_diag exampleTwoZeta1 hmin1
  have hz2_ne := exampleTwo_zeta_ne_diag exampleTwoZeta2 hmin2
  set s : ℂ := (Real.sqrt 13 : ℂ)
  have hs2 : s ^ 2 = 13 := by
    change (Real.sqrt 13 : ℂ) ^ 2 = 13
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
  have hrm : ∀ (z : ℂ) (hz : ∀ i : Fin 3, z ≠ ![(-1 : ℂ), 0, 1] i) (m : ℕ),
      resolventMoment exampleTwoA exampleTwoU exampleTwoV z m =
        (z + 1)⁻¹ ^ m + 2 * z⁻¹ ^ m + 3 * (z - 1)⁻¹ ^ m := by
    intro z hz m
    rw [exampleTwoA_def, diagonal_fin3_resolventMoment _ _ _ hz m, exampleTwoU_def, exampleTwoV_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, star_one, star_ofNat]
    ring_nf
  -- Explicit rationalized inverses of `ζ_j + 1`, `ζ_j`, `ζ_j - 1`
  have hz1_p1_inv : (exampleTwoZeta1 + 1)⁻¹ = (5 - s) / 2 := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [exampleTwoZeta1_def]
    push_cast
    change (((-1 + s) / 6) + 1) * ((5 - s) / 2) = 1
    linear_combination -(1 / 12 : ℂ) * hs2
  have hz1_inv : exampleTwoZeta1⁻¹ = (1 + s) / 2 := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [exampleTwoZeta1_def]
    push_cast
    change ((-1 + s) / 6) * ((1 + s) / 2) = 1
    linear_combination (1 / 12 : ℂ) * hs2
  have hz1_m1_inv : (exampleTwoZeta1 - 1)⁻¹ = (-21 - 3 * s) / 18 := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [exampleTwoZeta1_def]
    push_cast
    change (((-1 + s) / 6) - 1) * ((-21 - 3 * s) / 18) = 1
    linear_combination -(1 / 36 : ℂ) * hs2
  have hz2_p1_inv : (exampleTwoZeta2 + 1)⁻¹ = (5 + s) / 2 := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [exampleTwoZeta2_def]
    push_cast
    change (((-1 - s) / 6) + 1) * ((5 + s) / 2) = 1
    linear_combination -(1 / 12 : ℂ) * hs2
  have hz2_inv : exampleTwoZeta2⁻¹ = (1 - s) / 2 := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [exampleTwoZeta2_def]
    push_cast
    change ((-1 - s) / 6) * ((1 - s) / 2) = 1
    linear_combination (1 / 12 : ℂ) * hs2
  have hz2_m1_inv : (exampleTwoZeta2 - 1)⁻¹ = (-21 + 3 * s) / 18 := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [exampleTwoZeta2_def]
    push_cast
    change (((-1 - s) / 6) - 1) * ((-21 + 3 * s) / 18) = 1
    linear_combination -(1 / 36 : ℂ) * hs2
  have hs3 : s ^ 3 = 13 * s := by
    rw [pow_succ, hs2]
  have hs4 : s ^ 4 = 169 := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = 169 := by rw [hs2]; norm_num
  have ha2_1 : resolventMoment exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta1 2 =
      (65 - s) / 3 := by
    rw [hrm exampleTwoZeta1 hz1_ne 2, hz1_p1_inv, hz1_inv, hz1_m1_inv]
    ring_nf
    rw [hs2]
    ring
  have ha2_2 : resolventMoment exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta2 2 =
      (65 + s) / 3 := by
    rw [hrm exampleTwoZeta2 hz2_ne 2, hz2_p1_inv, hz2_inv, hz2_m1_inv]
    ring_nf
    rw [hs2]
    ring
  have ha3_1 : resolventMoment exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta1 3 =
      (373 - 83 * s) / 9 := by
    rw [hrm exampleTwoZeta1 hz1_ne 3, hz1_p1_inv, hz1_inv, hz1_m1_inv]
    ring_nf
    rw [hs3, hs2]
    ring
  have ha3_2 : resolventMoment exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta2 3 =
      (373 + 83 * s) / 9 := by
    rw [hrm exampleTwoZeta2 hz2_ne 3, hz2_p1_inv, hz2_inv, hz2_m1_inv]
    ring_nf
    rw [hs3, hs2]
    ring
  have hb1_1 : puiseuxRootCoeffOne exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta1 1 =
      (((5 : ℝ) / 108 + Real.sqrt 13 / 1404 : ℝ) : ℂ) := by
    rw [puiseuxRootCoeffOne_def]
    simp only [Nat.cast_one, one_add_one_eq_two, div_one, Complex.cpow_neg_one, ha2_1]
    refine inv_eq_of_mul_eq_one_right ?_
    push_cast
    change ((65 - s) / 3) * (5 / 108 + s / 1404) = 1
    linear_combination -(1 / 4212 : ℂ) * hs2
  have hb1_2 : puiseuxRootCoeffOne exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta2 1 =
      (((5 : ℝ) / 108 - Real.sqrt 13 / 1404 : ℝ) : ℂ) := by
    rw [puiseuxRootCoeffOne_def]
    simp only [Nat.cast_one, one_add_one_eq_two, div_one, Complex.cpow_neg_one, ha2_2]
    refine inv_eq_of_mul_eq_one_right ?_
    push_cast
    change ((65 + s) / 3) * (5 / 108 - s / 1404) = 1
    linear_combination -(1 / 4212 : ℂ) * hs2
  have ha2_1_inv : ((65 - s) / 3)⁻¹ = 5 / 108 + s / 1404 := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination -(1 / 4212 : ℂ) * hs2
  have ha2_2_inv : ((65 + s) / 3)⁻¹ = 5 / 108 - s / 1404 := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination -(1 / 4212 : ℂ) * hs2
  have hb2_1 : puiseuxRootCoeffTwo exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta1 1 =
      (((-(7 : ℝ) / 1944 + 241 * Real.sqrt 13 / 328536 : ℝ) : ℂ)) := by
    rw [puiseuxRootCoeffTwo_def, puiseuxRootCoeffTwoWith_def, hb1_1]
    simp only [Nat.cast_one, one_add_one_eq_two]
    rw [show (1 + 2 : ℕ) = 3 from rfl, ha2_1, ha3_1,
      div_eq_mul_inv (_ * ((373 - 83 * s) / 9)), ha2_1_inv]
    push_cast
    rw [show (Real.sqrt 13 : ℂ) = s from rfl]
    ring_nf
    rw [hs4, hs3, hs2]
    ring
  have hb2_2 : puiseuxRootCoeffTwo exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta2 1 =
      (((-(7 : ℝ) / 1944 - 241 * Real.sqrt 13 / 328536 : ℝ) : ℂ)) := by
    rw [puiseuxRootCoeffTwo_def, puiseuxRootCoeffTwoWith_def, hb1_2]
    simp only [Nat.cast_one, one_add_one_eq_two]
    rw [show (1 + 2 : ℕ) = 3 from rfl, ha2_2, ha3_2,
      div_eq_mul_inv (_ * ((373 + 83 * s) / 9)), ha2_2_inv]
    push_cast
    rw [show (Real.sqrt 13 : ℂ) = s from rfl]
    ring_nf
    rw [hs4, hs3, hs2]
    ring
  have hdist_b2 : (0.05 : ℝ) <
      ‖puiseuxRootCoeffTwo exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta2 1 -
        (-0.062 : ℂ)‖ := by
    have hre_diff :
        (puiseuxRootCoeffTwo exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta2 1 -
          (-0.062 : ℂ)).re =
          (-(7 : ℝ) / 1944 - 241 * Real.sqrt 13 / 328536) - (-0.062) := by
      rw [Complex.sub_re, hb2_2, Complex.ofReal_re]
      congr 1
    have hre_gt : (0.05 : ℝ) <
        (puiseuxRootCoeffTwo exampleTwoA exampleTwoU exampleTwoV exampleTwoZeta2 1 -
          (-0.062 : ℂ)).re := by
      rw [hre_diff]
      linarith [sqrt_13_bounds.2]
    exact lt_of_lt_of_le hre_gt (Complex.re_le_norm _)
  refine ⟨hb1_1, hb1_2, hb2_1, hb2_2, ?_, ?_, ?_, ?_, hdist_b2, ?_⟩
  · rw [hb1_1, Complex.ofReal_re]
    constructor <;> linarith [sqrt_13_bounds.1, sqrt_13_bounds.2]
  · rw [hb1_2, Complex.ofReal_re]
    constructor <;> linarith [sqrt_13_bounds.1, sqrt_13_bounds.2]
  · rw [hb2_1, Complex.ofReal_re]
    constructor <;> linarith [sqrt_13_bounds.1, sqrt_13_bounds.2]
  · rw [hb2_2, Complex.ofReal_re]
    constructor <;> linarith [sqrt_13_bounds.1, sqrt_13_bounds.2]
  · intro heq
    rw [heq, sub_self, norm_zero] at hdist_b2
    linarith

/-- Exact Puiseux coefficients at `∞` (`c_{-1} = 6`, `c_0 = 1/3`, `c_1 = 5/54 = 20/216`) in
Example 2, together with formal disproofs of the source's stated `c_1 = 23/216` (`L436`) and its
`t = 1/2` second-approximation coefficient `46/216` (`L447`). -/
theorem example2_infty_coeffs_and_erratum :
    puiseuxInftyCoeffNegOne exampleTwoA exampleTwoU exampleTwoV 0 = 6 ∧
    puiseuxInftyCoeffZero exampleTwoA exampleTwoU exampleTwoV 0 = 1 / 3 ∧
    puiseuxInftyCoeffOne exampleTwoA exampleTwoU exampleTwoV 0 = 5 / 54 ∧
    puiseuxInftyCoeffOne exampleTwoA exampleTwoU exampleTwoV 0 = 20 / 216 ∧
    puiseuxInftyCoeffOne exampleTwoA exampleTwoU exampleTwoV 0 ≠ 23 / 216 ∧
    (1 / 2 : ℂ)⁻¹ * puiseuxInftyCoeffOne exampleTwoA exampleTwoU exampleTwoV 0 = 40 / 216 ∧
    (1 / 2 : ℂ)⁻¹ * puiseuxInftyCoeffOne exampleTwoA exampleTwoU exampleTwoV 0 ≠ 46 / 216 := by
  have h2 := example2_moments_and_perturbPoly
  have hm0 : dotProduct (star exampleTwoV) exampleTwoU = 6 := h2.2.2.1
  have hm1 : dotProduct (star exampleTwoV) (exampleTwoA *ᵥ exampleTwoU) = 2 := h2.2.2.2.1
  have hm2 : dotProduct (star exampleTwoV) ((exampleTwoA ^ 2) *ᵥ exampleTwoU) = 4 := h2.2.2.2.2.1
  have hrem := remark3_kappa_zero exampleTwoA exampleTwoU exampleTwoV (by rw [hm0]; norm_num)
  have hc_m1 : puiseuxInftyCoeffNegOne exampleTwoA exampleTwoU exampleTwoV 0 = 6 := by
    rw [hrem.1, hm0]
  have hc_0 : puiseuxInftyCoeffZero exampleTwoA exampleTwoU exampleTwoV 0 = 1 / 3 := by
    rw [hrem.2.1, hm0, hm1]
    norm_num
  have hc_1 : puiseuxInftyCoeffOne exampleTwoA exampleTwoU exampleTwoV 0 = 5 / 54 := by
    rw [hrem.2.2.1, hm0, hm1, hm2]
    norm_num
  refine ⟨hc_m1, hc_0, hc_1, ?_, ?_, ?_, ?_⟩
  · rw [hc_1]
    norm_num
  · rw [hc_1]
    norm_num
  · rw [hc_1]
    norm_num
  · rw [hc_1]
    norm_num

end ExampleTwo

section ExampleThree

/-- Vector `v = (1, -1/2, -1/2)^T` of Example 3. -/
noncomputable def exampleThreeV : Fin 3 → ℂ := ![1, -1 / 2, -1 / 2]

/-- Defining formula for `exampleThreeV`. -/
theorem exampleThreeV_def : exampleThreeV = ![1, -1 / 2, -1 / 2] := rfl

/-- Exact moments (`v* u = 0`, `v* A u = -3/2 ≠ 0` giving `κ = 1`, `v* A^2 u = 1/2`,
`v* A^3 u = -3/2`) and perturbation polynomial `p_{uv}(λ) = -3/2 λ + 1/2` for Example 3. -/
theorem example3_moments_and_perturbPoly :
    dotProduct (star exampleThreeV) exampleTwoU = 0 ∧
    dotProduct (star exampleThreeV) (exampleTwoA *ᵥ exampleTwoU) = -(3 / 2 : ℂ) ∧
    dotProduct (star exampleThreeV) ((exampleTwoA ^ 2) *ᵥ exampleTwoU) = 1 / 2 ∧
    dotProduct (star exampleThreeV) ((exampleTwoA ^ 3) *ᵥ exampleTwoU) = -(3 / 2 : ℂ) ∧
    perturbPoly exampleTwoA exampleTwoU exampleThreeV = C (-(3 / 2 : ℂ)) * X + C (1 / 2) ∧
    (perturbPoly exampleTwoA exampleTwoU exampleThreeV).natDegree = 1 := by
  have hm0 : dotProduct (star exampleThreeV) exampleTwoU = 0 := by
    rw [← Matrix.one_mulVec exampleTwoU, ← pow_zero exampleTwoA, exampleTwoA_def,
      diagonal_fin3_moment, exampleTwoU_def, exampleThreeV_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, star_one, star_neg, star_div₀, star_ofNat]
    norm_num
  have hm1 : dotProduct (star exampleThreeV) (exampleTwoA *ᵥ exampleTwoU) = -(3 / 2 : ℂ) := by
    rw [← pow_one exampleTwoA, exampleTwoA_def, diagonal_fin3_moment, exampleTwoU_def,
      exampleThreeV_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, star_one, star_neg, star_div₀, star_ofNat]
    norm_num
  have hm2 : dotProduct (star exampleThreeV) ((exampleTwoA ^ 2) *ᵥ exampleTwoU) = 1 / 2 := by
    rw [exampleTwoA_def, diagonal_fin3_moment, exampleTwoU_def, exampleThreeV_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, star_one, star_neg, star_div₀, star_ofNat]
    norm_num
  have hm3 : dotProduct (star exampleThreeV) ((exampleTwoA ^ 3) *ᵥ exampleTwoU) = -(3 / 2 : ℂ) := by
    rw [exampleTwoA_def, diagonal_fin3_moment, exampleTwoU_def, exampleThreeV_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, star_one, star_neg, star_div₀, star_ofNat]
    norm_num
  have hp : perturbPoly exampleTwoA exampleTwoU exampleThreeV =
      C (-(3 / 2 : ℂ)) * X + C (1 / 2) := by
    rw [exampleTwoA_def, diagonal_fin3_perturbPoly exampleTwo_diag_inj, exampleTwoU_def,
      exampleThreeV_def]
    apply Polynomial.funext
    intro z
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, star_one, star_neg, star_div₀, star_ofNat, eval_add, eval_mul, eval_sub,
      eval_X, eval_C]
    ring
  have hdeg : (perturbPoly exampleTwoA exampleTwoU exampleThreeV).natDegree = 1 := by
    rw [hp]
    compute_degree!
  exact ⟨hm0, hm1, hm2, hm3, hp, hdeg⟩

/-- Exact Puiseux coefficients at `∞` (`c_{-1} = √(3/2) i`, `c_0 = -1/6`,
`c_1 = -(11√2 / (24√3)) i`) and polar expansion in Example 3, together with formal disproofs of
both the paper's `c_1 = -(5√2 / (24√3)) i` (`L459`) and the minus sign on its polar correction
term (`L466`). -/
theorem example3_infty_coeffs_and_erratum :
    puiseuxInftyCoeffNegOne exampleTwoA exampleTwoU exampleThreeV 1 =
      (Real.sqrt (3 / 2) : ℂ) * Complex.I ∧
    puiseuxInftyCoeffZero exampleTwoA exampleTwoU exampleThreeV 1 = -(1 / 6 : ℂ) ∧
    puiseuxInftyCoeffOne exampleTwoA exampleTwoU exampleThreeV 1 =
      -(((11 * Real.sqrt 2 / (24 * Real.sqrt 3) : ℝ) : ℂ)) * Complex.I ∧
    puiseuxInftyCoeffOne exampleTwoA exampleTwoU exampleThreeV 1 ≠
      -(((5 * Real.sqrt 2 / (24 * Real.sqrt 3) : ℝ) : ℂ)) * Complex.I ∧
    (∀ (t : ℝ) (θ : ℝ) (w : ℂ), 0 < t → (t * Complex.exp (I * θ)) * w ^ 2 = 1 →
      ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
        puiseuxInftyCoeffNegOne exampleTwoA exampleTwoU exampleThreeV 1 * w⁻¹ +
            puiseuxInftyCoeffZero exampleTwoA exampleTwoU exampleThreeV 1 =
          -(1 / 6 : ℂ) + s *
            ((Real.sqrt (3 / 2) : ℂ) * (Real.sqrt t : ℂ) *
              (-Real.sin (θ / 2) + I * Real.cos (θ / 2))) ∧
        puiseuxInftyCoeffNegOne exampleTwoA exampleTwoU exampleThreeV 1 * w⁻¹ +
            puiseuxInftyCoeffZero exampleTwoA exampleTwoU exampleThreeV 1 +
            puiseuxInftyCoeffOne exampleTwoA exampleTwoU exampleThreeV 1 * w =
          -(1 / 6 : ℂ) + s *
            ((Real.sqrt (3 / 2) : ℂ) * (Real.sqrt t : ℂ) *
                (-Real.sin (θ / 2) + I * Real.cos (θ / 2)) +
              ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                ((11 * Real.sqrt 2 / (24 * Real.sqrt 3) : ℝ) : ℂ) *
                (Real.sin (-θ / 2) - I * Real.cos (-θ / 2)))) ∧
    (∀ s : ℂ, s = 1 ∨ s = -1 →
      let w : ℂ := (4 : ℂ) ^ (-(1 : ℂ) / 2)
      puiseuxInftyCoeffNegOne exampleTwoA exampleTwoU exampleThreeV 1 * w⁻¹ +
          puiseuxInftyCoeffZero exampleTwoA exampleTwoU exampleThreeV 1 +
          puiseuxInftyCoeffOne exampleTwoA exampleTwoU exampleThreeV 1 * w ≠
        -(1 / 6 : ℂ) + s *
          ((Real.sqrt (3 / 2) : ℂ) * (Real.sqrt 4 : ℂ) *
              (-Real.sin (0 / 2) + I * Real.cos (0 / 2)) -
            ((4 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((5 * Real.sqrt 2 / (24 * Real.sqrt 3) : ℝ) : ℂ) *
              (Real.sin (-0 / 2) - I * Real.cos (-0 / 2)))) := by
  have h3 := example3_moments_and_perturbPoly
  have hm1 : dotProduct (star exampleThreeV) (exampleTwoA *ᵥ exampleTwoU) = -(3 / 2 : ℂ) :=
    h3.2.1
  have hm2 : dotProduct (star exampleThreeV) ((exampleTwoA ^ 2) *ᵥ exampleTwoU) = 1 / 2 :=
    h3.2.2.1
  have hm3 : dotProduct (star exampleThreeV) ((exampleTwoA ^ 3) *ᵥ exampleTwoU) = -(3 / 2 : ℂ) :=
    h3.2.2.2.1
  have hc_m1 : puiseuxInftyCoeffNegOne exampleTwoA exampleTwoU exampleThreeV 1 =
      (Real.sqrt (3 / 2) : ℂ) * Complex.I := by
    rw [puiseuxInftyCoeffNegOne_def, pow_one, hm1]
    have hneg : -(3 / 2 : ℂ) = (((-(3 / 2 : ℝ) : ℝ) : ℂ)) := by push_cast; ring
    have harg : ((-(3 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := by norm_num
    rw [hneg, Complex.cpow_def_of_ne_zero harg]
    have hlog : Complex.log (((-(3 / 2 : ℝ) : ℝ) : ℂ)) =
        (Real.log (3 / 2) : ℂ) + π * I := by
      apply Complex.ext
      · rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.log_re,
          Complex.norm_real, Real.norm_of_nonpos (by norm_num)]
        norm_num
      · rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero,
          Complex.log_im, Complex.arg_ofReal_of_neg (by norm_num : -(3 / 2 : ℝ) < 0)]
    rw [hlog, show ((Real.log (3 / 2) : ℂ) + π * I) * (1 / ((1 : ℕ) + 1 : ℂ)) =
        ((Real.log (3 / 2) / 2 : ℝ) : ℂ) + π / 2 * I by push_cast; ring]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_pi_div_two_mul_I]
    have hsqrt : Real.exp (Real.log (3 / 2) / 2) = Real.sqrt (3 / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      ring_nf
    rw [hsqrt]
  have hc_0 : puiseuxInftyCoeffZero exampleTwoA exampleTwoU exampleThreeV 1 = -(1 / 6 : ℂ) := by
    rw [puiseuxInftyCoeffZero_def, pow_one, show (1 + 1 : ℕ) = 2 from rfl, hm1, hm2]
    norm_num
  have hc_1 : puiseuxInftyCoeffOne exampleTwoA exampleTwoU exampleThreeV 1 =
      -(((11 * Real.sqrt 2 / (24 * Real.sqrt 3) : ℝ) : ℂ)) * Complex.I := by
    rw [puiseuxInftyCoeffOne_def, puiseuxInftyCoeffOneWith_def, hc_m1]
    rw [pow_one, show (1 + 1 : ℕ) = 2 from rfl, show (1 + 2 : ℕ) = 3 from rfl, hm1, hm2, hm3]
    have hsqrt_rel : Real.sqrt (3 / 2) * Real.sqrt 2 = Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      norm_num
    have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt32_pos : (0 : ℝ) < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
    have hinv_eq : (Real.sqrt (3 / 2) : ℂ)⁻¹ = ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ) := by
      have hr : (Real.sqrt (3 / 2))⁻¹ = Real.sqrt 2 / Real.sqrt 3 := by
        rw [inv_eq_one_div, div_eq_div_iff hsqrt32_pos.ne' hsqrt3_pos.ne', one_mul,
          mul_comm (Real.sqrt 2), hsqrt_rel]
      exact_mod_cast hr
    have hrhs : -(((11 * Real.sqrt 2 / (24 * Real.sqrt 3) : ℝ) : ℂ)) * I =
        (11 / 24 : ℂ) * ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ) * (-I) := by
      push_cast
      ring
    rw [hrhs]
    simp only [Nat.cast_one]
    calc ((1 : ℂ) / (1 + 1)) * (1 / (-(3 / 2) * ((Real.sqrt (3 / 2) : ℂ) * I))) *
          (-(3 / 2) - (1 + 2) / (2 * (1 + 1)) * ((1 / 2) ^ 2 / -(3 / 2)))
        = (11 / 24 : ℂ) * (Real.sqrt (3 / 2) : ℂ)⁻¹ * I⁻¹ := by ring
      _ = (11 / 24 : ℂ) * ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ) * (-I) := by
          rw [hinv_eq, Complex.inv_I]
  refine ⟨hc_m1, hc_0, hc_1, ?_, ?_, ?_⟩
  · intro heq
    rw [hc_1] at heq
    have hmul := mul_right_cancel₀ I_ne_zero heq
    have hneg_eq := neg_inj.mp hmul
    have hr : 11 * Real.sqrt 2 / (24 * Real.sqrt 3) = 5 * Real.sqrt 2 / (24 * Real.sqrt 3) :=
      Complex.ofReal_inj.mp hneg_eq
    have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hpos : 0 < Real.sqrt 2 / (24 * Real.sqrt 3) :=
      div_pos hsqrt2_pos (by positivity)
    linarith [show 11 * (Real.sqrt 2 / (24 * Real.sqrt 3)) =
        5 * (Real.sqrt 2 / (24 * Real.sqrt 3)) by ring_nf at hr ⊢; exact hr]
  · intro t θ w ht_pos hτw
    let u₀ : ℂ := (Real.sqrt t : ℂ) * Complex.exp (I * ((θ / 2 : ℝ) : ℂ))
    have hsq_eq : (w⁻¹) ^ 2 = u₀ ^ 2 := by
      have hw_ne : w ≠ 0 := by
        intro h0
        rw [h0, zero_pow two_ne_zero, mul_zero] at hτw
        exact zero_ne_one hτw
      have hwinv : (w⁻¹) ^ 2 = (t : ℂ) * Complex.exp (I * (θ : ℂ)) := by
        rw [inv_pow]
        exact (eq_inv_of_mul_eq_one_left hτw).symm
      have hu₀_sq : u₀ ^ 2 = (t : ℂ) * Complex.exp (I * (θ : ℂ)) := by
        simp only [u₀, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt ht_pos.le,
          ← Complex.exp_nat_mul]
        congr 2
        push_cast
        ring
      rw [hwinv, hu₀_sq]
    have he1 : Complex.exp (I * ((θ / 2 : ℝ) : ℂ)) =
        (Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ) * I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have he2 : Complex.exp (-I * ((θ / 2 : ℝ) : ℂ)) =
        (Real.cos (-θ / 2) : ℂ) + (Real.sin (-θ / 2) : ℂ) * I := by
      rw [show -I * ((θ / 2 : ℝ) : ℂ) = (((-θ / 2 : ℝ) : ℂ)) * I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hsqrt_inv : (Real.sqrt t)⁻¹ = t ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht_pos.le]
    have hpm : w⁻¹ = u₀ ∨ w⁻¹ = -u₀ := sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq
    rcases hpm with hw_pos | hw_neg
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · rw [hc_m1, hc_0, hw_pos, one_mul]
        dsimp only [u₀]
        rw [he1]
        linear_combination
          ((Real.sqrt (3 / 2) : ℂ) * (Real.sqrt t : ℂ) * (Real.sin (θ / 2) : ℂ)) * Complex.I_sq
      · have hw_eq :
            w = ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-I * ((θ / 2 : ℝ) : ℂ)) := by
          rw [← inv_inv w, hw_pos]
          simp only [u₀, mul_inv_rev, ← Complex.exp_neg, ← Complex.ofReal_inv, hsqrt_inv]
          rw [mul_comm]
          congr 2
          ring
        rw [hc_m1, hc_0, hc_1, hw_pos, hw_eq, one_mul]
        dsimp only [u₀]
        rw [he1, he2]
        linear_combination
          ((Real.sqrt (3 / 2) : ℂ) * (Real.sqrt t : ℂ) * (Real.sin (θ / 2) : ℂ) -
            ((11 * Real.sqrt 2 / (24 * Real.sqrt 3) : ℝ) : ℂ) *
              ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Real.sin (-θ / 2) : ℂ)) * Complex.I_sq
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
      · rw [hc_m1, hc_0, hw_neg]
        dsimp only [u₀]
        rw [he1]
        linear_combination
          (-(Real.sqrt (3 / 2) : ℂ) * (Real.sqrt t : ℂ) * (Real.sin (θ / 2) : ℂ)) * Complex.I_sq
      · have hw_eq :
            w = -(((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-I * ((θ / 2 : ℝ) : ℂ))) := by
          rw [← inv_inv w, hw_neg, inv_neg]
          simp only [u₀, mul_inv_rev, ← Complex.exp_neg, ← Complex.ofReal_inv, hsqrt_inv]
          rw [mul_comm]
          congr 3
          ring
        rw [hc_m1, hc_0, hc_1, hw_neg, hw_eq]
        dsimp only [u₀]
        rw [he1, he2]
        linear_combination
          (-(Real.sqrt (3 / 2) : ℂ) * (Real.sqrt t : ℂ) * (Real.sin (θ / 2) : ℂ) +
            ((11 * Real.sqrt 2 / (24 * Real.sqrt 3) : ℝ) : ℂ) *
              ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Real.sin (-θ / 2) : ℂ)) * Complex.I_sq
  · intro s hs w heq
    have h4sqrt : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h4rpow : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, h4sqrt]
      norm_num
    have hw_val : w = (1 / 2 : ℂ) := by
      dsimp only [w]
      have hc : (4 : ℂ) ^ (-(1 : ℂ) / 2) = (((4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
        rw [show (4 : ℂ) = (((4 : ℝ) : ℂ)) by norm_num,
          show (-(1 : ℂ) / 2) = (((-(1 / 2 : ℝ) : ℝ) : ℂ)) by push_cast; ring,
          Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4)]
      rw [hc, h4rpow]
      push_cast
      ring
    rw [hc_m1, hc_0, hc_1, hw_val, h4sqrt, h4rpow] at heq
    simp only [zero_div, neg_zero, Real.sin_zero, Real.cos_zero, ofReal_zero,
      ofReal_one, zero_sub, mul_one, mul_neg, zero_add] at heq
    have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt32_pos : (0 : ℝ) < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
    set q : ℝ := Real.sqrt 2 / Real.sqrt 3
    have hq_pos : 0 < q := div_pos hsqrt2_pos hsqrt3_pos
    rcases hs with rfl | rfl
    · have hclean :
          (((2 * Real.sqrt (3 / 2) - 11 / 48 * q : ℝ) : ℂ)) * I =
            (((2 * Real.sqrt (3 / 2) + 5 / 48 * q : ℝ) : ℂ)) * I := by
        have hlin :
            ((Real.sqrt (3 / 2) : ℂ) * I * (1 / 2 : ℂ)⁻¹ + -(1 / 6 : ℂ) +
              -(((11 * Real.sqrt 2 / (24 * Real.sqrt 3) : ℝ) : ℂ)) * I * (1 / 2 : ℂ)) -
            (-(1 / 6 : ℂ) + 1 * ((Real.sqrt (3 / 2) : ℂ) * (2 : ℂ) * I -
              -(((1 / 2 : ℝ) : ℂ) *
                (((5 * Real.sqrt 2 / (24 * Real.sqrt 3) : ℝ) : ℂ)) * I))) = 0 :=
          sub_eq_zero.mpr heq
        apply sub_eq_zero.mp
        push_cast [q] at hlin ⊢
        linear_combination hlin
      have hr := Complex.ofReal_inj.mp (mul_right_cancel₀ I_ne_zero hclean)
      linarith
    · have hclean :
          (((2 * Real.sqrt (3 / 2) - 11 / 48 * q : ℝ) : ℂ)) * I =
            (((-2 * Real.sqrt (3 / 2) - 5 / 48 * q : ℝ) : ℂ)) * I := by
        have hlin :
            ((Real.sqrt (3 / 2) : ℂ) * I * (1 / 2 : ℂ)⁻¹ + -(1 / 6 : ℂ) +
              -(((11 * Real.sqrt 2 / (24 * Real.sqrt 3) : ℝ) : ℂ)) * I * (1 / 2 : ℂ)) -
            (-(1 / 6 : ℂ) + (-1) * ((Real.sqrt (3 / 2) : ℂ) * (2 : ℂ) * I -
              -(((1 / 2 : ℝ) : ℂ) *
                (((5 * Real.sqrt 2 / (24 * Real.sqrt 3) : ℝ) : ℂ)) * I))) = 0 :=
          sub_eq_zero.mpr heq
        apply sub_eq_zero.mp
        push_cast [q] at hlin ⊢
        linear_combination hlin
      have hr := Complex.ofReal_inj.mp (mul_right_cancel₀ I_ne_zero hclean)
      have hsqrt_rel : Real.sqrt (3 / 2) * Real.sqrt 2 = Real.sqrt 3 := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        norm_num
      have hq_eq : q * Real.sqrt (3 / 2) = 1 := by
        dsimp only [q]
        rw [div_mul_eq_mul_div, mul_comm (Real.sqrt 2), hsqrt_rel, div_self hsqrt3_pos.ne']
      have hgt1 : 1 < Real.sqrt (3 / 2) := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      have hlt_q : q < 1 := by
        nlinarith
      linarith

end ExampleThree

end Papers.arxiv_2203_07811
