module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Mitchell, Abbie Natkin, Paige
   Robertson, Marika Sullivan, Xuechen Yu, Chenxin Zhu, "Decomposition and conformal mapping
   techniques for the quadrature of nearly singular integrals", arXiv:2210.09954,
   https://arxiv.org/abs/2210.09954, DOI: https://doi.org/10.1007/s10543-023-00984-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
import PaperLib.NumericalAnalysis.Approximation.VectorBernsteinEllipse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Gauss–Legendre Quadrature Convergence and Bernstein Ellipse Parameters

Formalization in Lean with standard Lean axioms of Theorem 2 and Equation (3) in Section 2 of
William Mitchell, Abbie Natkin, Paige
Robertson, Marika Sullivan, Xuechen Yu, and Chenxin Zhu, *Decomposition and conformal mapping
techniques for the quadrature of nearly singular integrals* (`arXiv:2210.09954`).

## Main declarations

* `Papers.arxiv_2210_09954.gaussLegendreNode`, `Papers.arxiv_2210_09954.gaussLegendreWeight`,
  `Papers.arxiv_2210_09954.gaussLegendreQuad`, `Papers.arxiv_2210_09954.gaussLegendreQuadReal`,
  `Papers.arxiv_2210_09954.gaussLegendreConst`: $n$-point Gauss–Legendre rule on $[-1, 1]$ and
  its geometric prefactor $64\rho^2 / (15(1 - \rho^{-2}))$.
* `Papers.arxiv_2210_09954.norm_integral_sub_gaussLegendreQuad_le_of_le`,
  `Papers.arxiv_2210_09954.norm_integral_sub_gaussLegendreQuad_le`:
  geometric convergence bound $C(\rho) M / \rho^{2n}$ on open Bernstein ellipses.
* `Papers.arxiv_2210_09954.realUnitSegment`, `Papers.arxiv_2210_09954.bernsteinParam`,
  `Papers.arxiv_2210_09954.bernsteinParam_sign_choice`,
  `Papers.arxiv_2210_09954.mem_frontier_bernsteinEllipse_bernsteinParam`,
  `Papers.arxiv_2210_09954.mem_bernsteinEllipse_iff_bernsteinParam_lt`:
  af Klinteberg and Barnett's Bernstein ellipse parameter
  $\rho(z) = \max(\|z \pm \sqrt{z^2 - 1}\|)$.
* `Papers.arxiv_2210_09954.norm_integral_sub_gaussLegendreQuad_inv_sub_two_le`:
  concrete analytic benchmark on $(z - 2)^{-1}$.

## Source correspondence

`template.tex`:
* Section 2 (`\label{sec:thms}`, Theorem 2 `\label{thm:gl}`, lines 93–98):
  `gaussLegendreNode`, `gaussLegendreWeight`, `gaussLegendreQuad`, `gaussLegendreQuadReal`,
  `gaussLegendreConst`, `norm_integral_sub_gaussLegendreQuad_le_of_le`,
  `norm_integral_sub_gaussLegendreQuad_le`.
* Section 2 (`\label{sec:thms}`, Eq. `\label{eq:rhofromz}`, lines 99–104):
  `realUnitSegment`, `bernsteinParam`, `bernsteinParam_sign_choice`,
  `mem_frontier_bernsteinEllipse_bernsteinParam`, `mem_bernsteinEllipse_iff_bernsteinParam_lt`.

## Formalization Notes

None in Theorem 2 or Equation (3).
-/

public section

open scoped Polynomial Topology

namespace Papers.arxiv_2210_09954

open Quadrature

/-- The `j`-th $n$-point Gauss–Legendre quadrature node on $[-1, 1]$, obtained by affinely mapping
`Quadrature.gaussLegendreUnitNodes (n - 1)` from $[0, 1]$ onto $[-1, 1]$. -/
noncomputable def gaussLegendreNode (n : ℕ) (j : Fin n) : ℝ :=
  2 * gaussLegendreUnitNodes (n - 1)
    (Fin.cast (Nat.sub_add_cancel (Nat.one_le_of_lt j.isLt)).symm j) - 1

/-- Explicit formula for `gaussLegendreNode`. -/
theorem gaussLegendreNode_def (n : ℕ) (j : Fin n) :
    gaussLegendreNode n j =
      2 * gaussLegendreUnitNodes (n - 1)
        (Fin.cast (Nat.sub_add_cancel (Nat.one_le_of_lt j.isLt)).symm j) - 1 := by rfl

/-- The `j`-th $n$-point Gauss–Legendre quadrature weight on $[-1, 1]$, obtained by scaling the
unit-interval weights of `Quadrature.gaussLegendreUnitRule (n - 1)` by $2$. -/
noncomputable def gaussLegendreWeight (n : ℕ) (j : Fin n) : ℝ :=
  2 * (gaussLegendreUnitRule (n - 1)).weights
    (Fin.cast (Nat.sub_add_cancel (Nat.one_le_of_lt j.isLt)).symm j)

/-- Explicit formula for `gaussLegendreWeight`. -/
theorem gaussLegendreWeight_def (n : ℕ) (j : Fin n) :
    gaussLegendreWeight n j =
      2 * (gaussLegendreUnitRule (n - 1)).weights
        (Fin.cast (Nat.sub_add_cancel (Nat.one_le_of_lt j.isLt)).symm j) := by rfl

/-- The $n$-point Gauss–Legendre quadrature approximation
$\sum_{j=0}^{n-1} w_j f(x_j)$ to $\int_{-1}^1 f(x)\,dx$ for $f : \mathbb{C} \to \mathbb{C}$. -/
noncomputable def gaussLegendreQuad (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  ∑ j : Fin n, (gaussLegendreWeight n j : ℂ) * f (gaussLegendreNode n j : ℂ)

/-- Explicit finite-sum formula for `gaussLegendreQuad`. -/
theorem gaussLegendreQuad_def (f : ℂ → ℂ) (n : ℕ) :
    gaussLegendreQuad f n =
      ∑ j : Fin n, (gaussLegendreWeight n j : ℂ) * f (gaussLegendreNode n j : ℂ) := by rfl

@[simp, grind =]
theorem gaussLegendreQuad_zero_right (f : ℂ → ℂ) : gaussLegendreQuad f 0 = 0 := by
  simp [gaussLegendreQuad_def]

/-- The real $n$-point Gauss–Legendre quadrature approximation
$\sum_{j=0}^{n-1} w_j f(x_j)$ to $\int_{-1}^1 f(x)\,dx$ for $f : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def gaussLegendreQuadReal (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ j : Fin n, gaussLegendreWeight n j * f (gaussLegendreNode n j)

/-- Explicit finite-sum formula for `gaussLegendreQuadReal`. -/
theorem gaussLegendreQuadReal_def (f : ℝ → ℝ) (n : ℕ) :
    gaussLegendreQuadReal f n =
      ∑ j : Fin n, gaussLegendreWeight n j * f (gaussLegendreNode n j) := by rfl

@[simp, grind =]
theorem gaussLegendreQuadReal_zero_right (f : ℝ → ℝ) : gaussLegendreQuadReal f 0 = 0 := by
  simp [gaussLegendreQuadReal_def]

/-- The prefactor $C(\rho) = \frac{64\rho^2}{15(1 - \rho^{-2})}$ in the Gauss–Legendre
Bernstein-ellipse error bound. -/
noncomputable def gaussLegendreConst (ρ : ℝ) : ℝ :=
  64 * ρ ^ 2 / (15 * (1 - ρ ^ (-2 : ℤ)))

/-- Explicit formula for `gaussLegendreConst`. -/
theorem gaussLegendreConst_def (ρ : ℝ) :
    gaussLegendreConst ρ = 64 * ρ ^ 2 / (15 * (1 - ρ ^ (-2 : ℤ))) := by rfl

/-- For $\rho > 1$, `gaussLegendreConst ρ` is strictly positive. -/
theorem gaussLegendreConst_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < gaussLegendreConst ρ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hzpow : ρ ^ (-2 : ℤ) < 1 := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hρ two_ne_zero)
  have hsub : 0 < 1 - ρ ^ (-2 : ℤ) := sub_pos.mpr hzpow
  rw [gaussLegendreConst_def]
  positivity

private lemma gaussLegendreNode_succ (m : ℕ) (j : Fin (m + 1)) :
    gaussLegendreNode (m + 1) j = 2 * gaussLegendreUnitNodes m j - 1 := by
  rw [gaussLegendreNode_def]
  congr 2

private lemma gaussLegendreWeight_succ (m : ℕ) (j : Fin (m + 1)) :
    gaussLegendreWeight (m + 1) j = 2 * (gaussLegendreUnitRule m).weights j := by
  rw [gaussLegendreWeight_def]
  congr 2

/-- The $n$-point Gauss–Legendre nodes on $[-1, 1]$ are strictly increasing. -/
theorem strictMono_gaussLegendreNode (n : ℕ) : StrictMono (gaussLegendreNode n) := by
  cases n with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ m =>
    intro i j hij
    rw [gaussLegendreNode_succ, gaussLegendreNode_succ]
    linarith [strictMono_gaussLegendreUnitNodes m hij]

/-- The $n$-point Gauss–Legendre nodes on $[-1, 1]$ are pairwise distinct. -/
theorem injective_gaussLegendreNode (n : ℕ) : Function.Injective (gaussLegendreNode n) :=
  (strictMono_gaussLegendreNode n).injective

/-- Every Gauss–Legendre node lies in the open interval $(-1, 1)$. -/
theorem gaussLegendreNode_mem_Ioo (n : ℕ) (j : Fin n) :
    gaussLegendreNode n j ∈ Set.Ioo (-1 : ℝ) 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt j.isLt)
  rw [gaussLegendreNode_succ]
  have hmem := gaussLegendreUnitNodes_mem_Ioo m j
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Every Gauss–Legendre node lies in the closed interval $[-1, 1]$. -/
theorem gaussLegendreNode_mem_Icc (n : ℕ) (j : Fin n) :
    gaussLegendreNode n j ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (gaussLegendreNode_mem_Ioo n j)

/-- Every $n$-point Gauss–Legendre node is a root of the degree-$n$ Legendre polynomial
`Polynomial.legendre n`. -/
theorem eval_legendre_gaussLegendreNode (n : ℕ) (j : Fin n) :
    (Polynomial.legendre n).eval (gaussLegendreNode n j) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt j.isLt)
  rw [gaussLegendreNode_succ, Polynomial.legendre_eval_eq_neg_one_pow_mul_aeval_add_one_div_two,
    show (2 * gaussLegendreUnitNodes m j - 1 + 1) / 2 = gaussLegendreUnitNodes m j by ring,
    Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hmap : (Polynomial.shiftedLegendre (m + 1)).map (algebraMap ℤ ℝ) =
      shiftedLegendreReal (m + 1) := by
    rw [shiftedLegendreReal_def]; rfl
  rw [hmap, eval_shiftedLegendreReal_gaussLegendreUnitNodes, mul_zero]

/-- Every Gauss–Legendre quadrature weight on $[-1, 1]$ is strictly positive. -/
theorem gaussLegendreWeight_pos (n : ℕ) (j : Fin n) : 0 < gaussLegendreWeight n j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt j.isLt)
  rw [gaussLegendreWeight_succ]
  exact mul_pos two_pos (isPositive_gaussLegendreUnitRule m j)

private lemma gaussLegendreQuadReal_succ_eq_evalInterval (m : ℕ) (f : ℝ → ℝ) :
    gaussLegendreQuadReal f (m + 1) = (gaussLegendreUnitRule m).evalInterval (-1) 2 f := by
  rw [gaussLegendreQuadReal_def, UnitRule.evalInterval_apply, gaussLegendreUnitRule_nodes,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gaussLegendreWeight_succ, gaussLegendreNode_succ, smul_eq_mul]
  ring_nf

/-- **Real polynomial exactness of Gauss–Legendre quadrature**: for $n \ge 1$, the $n$-point
Gauss–Legendre rule on $[-1, 1]$ integrates every real polynomial of degree at most $2n - 1$
exactly. -/
theorem gaussLegendreQuadReal_eval_poly {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * n - 1) :
    gaussLegendreQuadReal (fun x ↦ p.eval x) n = ∫ x in (-1 : ℝ)..1, p.eval x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [gaussLegendreQuadReal_succ_eq_evalInterval,
    (isExactOfDegree_gaussLegendreUnitRule m).evalInterval_poly (-1) 2 (by omega)]
  norm_num

/-- **Complex polynomial exactness of Gauss–Legendre quadrature**: for $n \ge 1$, the $n$-point
Gauss–Legendre rule on $[-1, 1]$ integrates every complex polynomial of degree at most $2n - 1$
exactly. -/
theorem gaussLegendreQuad_eval_poly {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.natDegree ≤ 2 * n - 1) :
    gaussLegendreQuad (fun z ↦ p.eval z) n = ∫ x in (-1 : ℝ)..1, p.eval (x : ℂ) := by
  have hexpand : ∀ z : ℂ,
      p.eval z = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * z ^ k := fun z ↦ by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    simp [Polynomial.eval_finsetSum]
  have hlhs : gaussLegendreQuad (fun z ↦ p.eval z) n =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * ((gaussLegendreQuadReal (fun x ↦ x ^ k) n : ℝ) : ℂ) := by
    rw [gaussLegendreQuad_def]
    simp_rw [hexpand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [gaussLegendreQuadReal_def, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  have hrhs : (∫ x in (-1 : ℝ)..1, p.eval (x : ℂ)) =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * ((∫ x in (-1 : ℝ)..1, x ^ k : ℝ) : ℂ) := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (by fun_prop : Continuous fun x : ℝ ↦ p.coeff k * (x : ℂ) ^ k).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hpow_int : IntervalIntegrable (fun x : ℝ ↦ x ^ k) MeasureTheory.volume (-1) 1 :=
      (continuous_pow k).intervalIntegrable _ _
    simpa using Complex.ofRealCLM.intervalIntegral_comp_comm hpow_int
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_deg : (Polynomial.X ^ k : ℝ[X]).natDegree ≤ 2 * n - 1 := by
    rw [Polynomial.natDegree_X_pow]
    exact (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hp
  have hexact := gaussLegendreQuadReal_eval_poly hn hk_deg
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hexact
  rw [hexact]

/-- For $n \ge 1$, the $n$-point Gauss–Legendre weights on $[-1, 1]$ sum to $2$. -/
theorem sum_gaussLegendreWeight {n : ℕ} (hn : 1 ≤ n) :
    ∑ j : Fin n, gaussLegendreWeight n j = 2 := by
  have h1 := gaussLegendreQuadReal_eval_poly hn (p := 1) (by simp)
  rw [gaussLegendreQuadReal_def] at h1
  norm_num at h1
  exact h1

private lemma gaussLegendreUnitNodes_rev (m : ℕ) (j : Fin (m + 1)) :
    gaussLegendreUnitNodes m j.rev = 1 - gaussLegendreUnitNodes m j := by
  let η : Fin (m + 1) → ℝ := fun i ↦ 1 - gaussLegendreUnitNodes m i.rev
  have hmono : StrictMono η := fun i₁ i₂ hlt ↦ by
    dsimp only [η]
    linarith [strictMono_gaussLegendreUnitNodes m (Fin.rev_lt_rev.mpr hlt)]
  have hroot : ∀ i : Fin (m + 1), (shiftedLegendreReal (m + 1)).eval (η i) = 0 := fun i ↦ by
    have hsym := Polynomial.shiftedLegendre_eval_symm (m + 1) (gaussLegendreUnitNodes m i.rev)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hsym
    have hmap : (Polynomial.shiftedLegendre (m + 1)).map (algebraMap ℤ ℝ) =
        shiftedLegendreReal (m + 1) := by rw [shiftedLegendreReal_def]; rfl
    rw [hmap, eval_shiftedLegendreReal_gaussLegendreUnitNodes] at hsym
    have hpow_ne : ((-1 : ℝ) ^ (m + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp hsym.symm).resolve_left hpow_ne
  have hEq := congr_fun (eq_gaussLegendreUnitNodes_of_strictMono_roots hmono hroot) j.rev
  dsimp only [η] at hEq
  rw [Fin.rev_rev] at hEq
  linarith

/-- Reflection antisymmetry $x_{n - 1 - j} = -x_j$ of the Gauss–Legendre nodes on $[-1, 1]$. -/
theorem gaussLegendreNode_rev (n : ℕ) (j : Fin n) :
    gaussLegendreNode n j.rev = -gaussLegendreNode n j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt j.isLt)
  rw [gaussLegendreNode_succ, gaussLegendreNode_succ, gaussLegendreUnitNodes_rev]
  ring

/-- Reflection symmetry $w_{n - 1 - j} = w_j$ of the Gauss–Legendre weights on $[-1, 1]$. -/
theorem gaussLegendreWeight_rev (n : ℕ) (j : Fin n) :
    gaussLegendreWeight n j.rev = gaussLegendreWeight n j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt j.isLt)
  rw [gaussLegendreWeight_succ, gaussLegendreWeight_succ]
  let ξ := gaussLegendreUnitNodes m
  let w := (gaussLegendreUnitRule m).weights
  let Q' : UnitRule (m + 1) := ⟨ξ, fun i ↦ w i.rev⟩
  have hQ'_exact : Q'.IsExactOfDegree m := by
    intro p hp
    rw [UnitRule.eval_apply]
    simp only [Q', smul_eq_mul]
    rw [← Equiv.sum_comp Fin.revPerm (fun i ↦ w i.rev * p.eval (ξ i))]
    have hsum_eq : ∑ i : Fin (m + 1), w (Fin.revPerm i).rev * p.eval (ξ (Fin.revPerm i)) =
        (gaussLegendreUnitRule m).eval (fun t ↦ (p.comp (1 - Polynomial.X)).eval t) := by
      rw [UnitRule.eval_apply, gaussLegendreUnitRule_nodes]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.revPerm_apply, Fin.rev_rev, smul_eq_mul, Polynomial.eval_comp,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, w, ξ]
      rw [gaussLegendreUnitNodes_rev]
    rw [hsum_eq]
    have h1X : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hcomp_deg : (p.comp (1 - Polynomial.X)).natDegree ≤ 2 * m + 1 :=
      (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ h1X)).trans (by omega)
    rw [isExactOfDegree_gaussLegendreUnitRule m _ hcomp_deg]
    simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    have hsub := intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ p.eval t) (1 : ℝ)
      (a := (0 : ℝ)) (b := 1)
    simpa using hsub
  have hEq : Q' = gaussLegendreUnitRule m := by
    rw [gaussLegendreUnitRule_def]
    exact eq_interpolatoryUnitRule_of_isExactOfDegree (injective_gaussLegendreUnitNodes m) hQ'_exact
  have hw_eq := congr_fun (congr_arg UnitRule.weights hEq) j
  dsimp only [Q', w] at hw_eq
  rw [hw_eq]

private lemma gaussLegendreQuadReal_eval_T_odd (n m : ℕ) :
    gaussLegendreQuadReal (fun x ↦ (Polynomial.Chebyshev.T ℝ (2 * (m : ℤ) + 1)).eval x) n = 0 := by
  rw [gaussLegendreQuadReal_def]
  set S := ∑ j : Fin n,
    gaussLegendreWeight n j *
      (Polynomial.Chebyshev.T ℝ (2 * (m : ℤ) + 1)).eval (gaussLegendreNode n j)
  have hrev : S = -S := by
    dsimp only [S]
    conv_lhs =>
      rw [← Equiv.sum_comp Fin.revPerm (fun j ↦
        gaussLegendreWeight n j *
          (Polynomial.Chebyshev.T ℝ (2 * (m : ℤ) + 1)).eval (gaussLegendreNode n j))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.revPerm_apply, gaussLegendreWeight_rev, gaussLegendreNode_rev,
      Polynomial.Chebyshev.T_eval_neg, Int.negOnePow_odd _ ⟨m, rfl⟩, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one]
    ring
  linarith

private lemma abs_gaussLegendreQuadReal_le {f : ℝ → ℝ} {M : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ M) :
    |gaussLegendreQuadReal f n| ≤ 2 * M := by
  rw [gaussLegendreQuadReal_def]
  calc |∑ j : Fin n, gaussLegendreWeight n j * f (gaussLegendreNode n j)|
      ≤ ∑ j : Fin n, |gaussLegendreWeight n j * f (gaussLegendreNode n j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, gaussLegendreWeight n j * M := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_pos (gaussLegendreWeight_pos n j)]
        exact mul_le_mul_of_nonneg_left (hf _ (gaussLegendreNode_mem_Icc n j))
          (gaussLegendreWeight_pos n j).le
    _ = 2 * M := by rw [← Finset.sum_mul, sum_gaussLegendreWeight hn]

private lemma norm_gaussLegendreQuad_le {f : ℂ → ℂ} {M : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖f (x : ℂ)‖ ≤ M) :
    ‖gaussLegendreQuad f n‖ ≤ 2 * M := by
  rw [gaussLegendreQuad_def]
  calc ‖∑ j : Fin n, (gaussLegendreWeight n j : ℂ) * f (gaussLegendreNode n j : ℂ)‖
      ≤ ∑ j : Fin n, ‖(gaussLegendreWeight n j : ℂ) * f (gaussLegendreNode n j : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j : Fin n, gaussLegendreWeight n j * M := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussLegendreWeight_pos n j).le]
        exact mul_le_mul_of_nonneg_left (hf _ (gaussLegendreNode_mem_Icc n j))
          (gaussLegendreWeight_pos n j).le
    _ = 2 * M := by rw [← Finset.sum_mul, sum_gaussLegendreWeight hn]

/-- **Geometric convergence of Gauss–Legendre quadrature on Bernstein ellipses** (non-strict bound
form): if $f : \mathbb{C} \to \mathbb{C}$ is holomorphic and satisfies $\|f(z)\| \le M$ on
`Complex.bernsteinEllipse ρ` ($\rho > 1$), then for every $n \ge 1$,
$$\left\|\int_{-1}^1 f(x)\,dx - I_n\right\| \le \frac{C(\rho)\,M}{\rho^{2n}}, \qquad
  C(\rho) = \frac{64\rho^2}{15(1 - \rho^{-2})}.$$ -/
theorem norm_integral_sub_gaussLegendreQuad_le_of_le {f : ℂ → ℂ} {ρ M : ℝ}
    (hρ : 1 < ρ) (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ))
    (hM : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖f z‖ ≤ M) {n : ℕ} (hn : 1 ≤ n) :
    ‖(∫ x in (-1 : ℝ)..1, f x) - gaussLegendreQuad f n‖ ≤
      gaussLegendreConst ρ * M / ρ ^ (2 * n) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hM_nn : 0 ≤ M :=
    (norm_nonneg _).trans (hM 0 (Complex.zero_mem_bernsteinEllipse hρ))
  have hzpow_pos : 0 < ρ ^ (-2 : ℤ) := zpow_pos hρ0 _
  have hzpow_lt : ρ ^ (-2 : ℤ) < 1 := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hρ two_ne_zero)
  have h1sub_pos : 0 < 1 - ρ ^ (-2 : ℤ) := sub_pos.mpr hzpow_lt
  have hf_Icc : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖f (x : ℂ)‖ ≤ M := fun x hx ↦
    hM (x : ℂ) (Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨x, hx, rfl⟩)
  by_cases hn2 : n = 1
  · subst hn2
    have hint_le : ‖∫ x in (-1 : ℝ)..1, f x‖ ≤ 2 * M := by
      have hpt : ∀ x ∈ Set.uIoc (-1 : ℝ) 1, ‖f (x : ℂ)‖ ≤ M := fun x hx ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at hx
        exact hf_Icc x (Set.Ioc_subset_Icc_self hx)
      calc ‖∫ x in (-1 : ℝ)..1, f x‖
          ≤ M * |(1 : ℝ) - (-1)| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        _ = 2 * M := by norm_num; ring
    have hquad_le : ‖gaussLegendreQuad f 1‖ ≤ 2 * M := norm_gaussLegendreQuad_le le_rfl hf_Icc
    have h4M : ‖(∫ x in (-1 : ℝ)..1, f x) - gaussLegendreQuad f 1‖ ≤ 4 * M := by
      calc ‖(∫ x in (-1 : ℝ)..1, f x) - gaussLegendreQuad f 1‖
          ≤ ‖∫ x in (-1 : ℝ)..1, f x‖ + ‖gaussLegendreQuad f 1‖ := norm_sub_le _ _
        _ ≤ 2 * M + 2 * M := add_le_add hint_le hquad_le
        _ = 4 * M := by ring
    refine h4M.trans ?_
    rw [gaussLegendreConst_def, show 2 * 1 = 2 by rfl]
    have hsimp : 64 * ρ ^ 2 / (15 * (1 - ρ ^ (-2 : ℤ))) * M / ρ ^ 2 =
        (64 / (15 * (1 - ρ ^ (-2 : ℤ)))) * M := by
      field_simp [(pow_pos hρ0 2).ne', h1sub_pos.ne']
    rw [hsimp]
    have h4_le : (4 : ℝ) ≤ 64 / (15 * (1 - ρ ^ (-2 : ℤ))) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hzpow_pos]
    exact mul_le_mul_of_nonneg_right h4_le hM_nn
  · have hn_ge2 : 2 ≤ n := by omega
    let c : ℕ → ℂ := Polynomial.Chebyshev.vectorChebyshevCoeff f
    have hpt_sum : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        HasSum (fun k : ℕ ↦ c k * (((Polynomial.Chebyshev.T ℝ k).eval x : ℝ) : ℂ)) (f x) := by
      intro x hx
      have hmem := Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨x, hx, rfl⟩
      refine (Polynomial.Chebyshev.hasSum_vectorChebyshevCoeff hρ hf hmem).congr_fun fun k ↦ ?_
      rw [smul_eq_mul, mul_comm, Polynomial.Chebyshev.complex_ofReal_eval_T]
    have hquad_sum : HasSum
        (fun k : ℕ ↦ c k *
          ((gaussLegendreQuadReal (fun x ↦ (Polynomial.Chebyshev.T ℝ k).eval x) n : ℝ) : ℂ))
        (gaussLegendreQuad f n) := by
      rw [gaussLegendreQuad_def]
      have hsum_nodes := hasSum_sum fun (j : Fin n) (_ : j ∈ (Finset.univ : Finset (Fin n))) ↦
        (hpt_sum (gaussLegendreNode n j) (gaussLegendreNode_mem_Icc n j)).mul_left
          (gaussLegendreWeight n j : ℂ)
      refine hsum_nodes.congr_fun fun k ↦ ?_
      rw [gaussLegendreQuadReal_def, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; ring
    have hint_sum : HasSum
        (fun k : ℕ ↦ c k *
          ((∫ x in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval x : ℝ) : ℂ))
        (∫ x in (-1 : ℝ)..1, f x) := by
      have hdom : HasSum
          (fun k : ℕ ↦ ∫ x in (-1 : ℝ)..1,
            c k * (((Polynomial.Chebyshev.T ℝ k).eval x : ℝ) : ℂ))
          (∫ x in (-1 : ℝ)..1, f x) := by
        refine intervalIntegral.hasSum_integral_of_dominated_convergence
          (fun k _ ↦ 2 * M * (ρ⁻¹) ^ k) (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_ ?_
        · exact (by fun_prop : Continuous fun x : ℝ ↦
            c k * (((Polynomial.Chebyshev.T ℝ k).eval x : ℝ) : ℂ)).aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun x hx ↦ ?_
          rw [Set.uIoc_of_le (by norm_num)] at hx
          have hx_Icc : x ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self hx
          have hT_le : |(Polynomial.Chebyshev.T ℝ k).eval x| ≤ 1 :=
            Polynomial.Chebyshev.abs_eval_T_real_le_one k (abs_le.mpr hx_Icc)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hck_le : ‖c k‖ ≤ 2 * M * (ρ⁻¹) ^ k := by
            rcases eq_or_ne k 0 with rfl | hk0
            · simp only [pow_zero, mul_one]
              linarith [Polynomial.Chebyshev.norm_vectorChebyshevCoeff_zero_le hρ hf hM]
            · simpa [c, zpow_neg, zpow_natCast, inv_pow] using
                Polynomial.Chebyshev.norm_vectorChebyshevCoeff_le hρ hf hM
                  (Nat.one_le_iff_ne_zero.mpr hk0)
          calc ‖c k‖ * |(Polynomial.Chebyshev.T ℝ k).eval x|
              ≤ ‖c k‖ * 1 := mul_le_mul_of_nonneg_left hT_le (norm_nonneg _)
            _ = ‖c k‖ := mul_one _
            _ ≤ 2 * M * (ρ⁻¹) ^ k := hck_le
        · exact Filter.Eventually.of_forall fun _ _ ↦
            (summable_geometric_of_lt_one (inv_nonneg.mpr hρ0.le)
              (inv_lt_one_of_one_lt₀ hρ)).mul_left (2 * M)
        · exact intervalIntegrable_const
        · refine Filter.Eventually.of_forall fun x hx ↦ ?_
          rw [Set.uIoc_of_le (by norm_num)] at hx
          exact hpt_sum x (Set.Ioc_subset_Icc_self hx)
      refine hdom.congr_fun fun k ↦ ?_
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hTk_int : IntervalIntegrable (fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ k).eval x)
          MeasureTheory.volume (-1) 1 :=
        ((Polynomial.Chebyshev.T ℝ k).continuous).intervalIntegrable _ _
      simpa using (Complex.ofRealCLM.intervalIntegral_comp_comm hTk_int).symm
    let δ : ℕ → ℝ := fun k ↦
      (∫ x in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval x) -
        gaussLegendreQuadReal (fun x ↦ (Polynomial.Chebyshev.T ℝ k).eval x) n
    have herr_sum : HasSum (fun k : ℕ ↦ c k * (δ k : ℂ))
        ((∫ x in (-1 : ℝ)..1, f x) - gaussLegendreQuad f n) := by
      refine (hint_sum.sub hquad_sum).congr_fun fun k ↦ ?_
      dsimp only [δ]; push_cast; ring
    have hδ_low : ∀ k : ℕ, k ≤ 2 * n - 1 → δ k = 0 := fun k hk ↦ by
      have hdeg : (Polynomial.Chebyshev.T ℝ k).natDegree ≤ 2 * n - 1 :=
        (Polynomial.natDegree_le_of_degree_le
          (by rw [Polynomial.Chebyshev.degree_T, Int.natAbs_natCast])).trans hk
      dsimp only [δ]
      rw [gaussLegendreQuadReal_eval_poly hn hdeg, sub_self]
    have hδ_odd : ∀ m : ℕ, δ (2 * m + 1) = 0 := fun m ↦ by
      dsimp only [δ]
      have hcast : ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by push_cast; ring
      rw [hcast, Polynomial.Chebyshev.integral_eval_T_odd m,
        gaussLegendreQuadReal_eval_T_odd n m, sub_self]
    let φ : ℕ → ℕ := fun j ↦ 2 * (n + j)
    have hφ_inj : Function.Injective φ := fun j₁ j₂ hEq ↦ by dsimp only [φ] at hEq; omega
    have hφ_zero : ∀ k : ℕ, k ∉ Set.range φ → c k * (δ k : ℂ) = 0 := fun k hk ↦ by
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · by_cases hnm : n ≤ m
        · exact False.elim (hk ⟨m - n, by dsimp only [φ]; omega⟩)
        · rw [hδ_low (2 * m) (by omega), Complex.ofReal_zero, mul_zero]
      · rw [hδ_odd m, Complex.ofReal_zero, mul_zero]
    have htail_sum : HasSum (fun j : ℕ ↦ c (2 * (n + j)) * (δ (2 * (n + j)) : ℂ))
        ((∫ x in (-1 : ℝ)..1, f x) - gaussLegendreQuad f n) :=
      (hφ_inj.hasSum_iff hφ_zero).mpr herr_sum
    let r : ℝ := ρ ^ (-2 : ℤ)
    have hterm_le : ∀ j : ℕ,
        ‖c (2 * (n + j)) * (δ (2 * (n + j)) : ℂ)‖ ≤
          (64 / 15 : ℝ) * M * r ^ n * r ^ j := by
      intro j
      set m : ℕ := n + j
      have hm2 : 2 ≤ m := by omega
      have hm_cast : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm2
      have hden_ge : (15 : ℝ) ≤ 4 * (m : ℝ) ^ 2 - 1 := by nlinarith
      have hden_pos : (0 : ℝ) < 4 * (m : ℝ) ^ 2 - 1 := by linarith
      have hint_even : |∫ x in (-1 : ℝ)..1,
          (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x| ≤ 2 / 15 := by
        rw [show ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) by push_cast; ring,
          Polynomial.Chebyshev.integral_eval_T_even (by omega : 1 ≤ m),
          abs_div, abs_neg, abs_of_pos two_pos, abs_of_pos hden_pos]
        exact div_le_div_of_nonneg_left two_pos.le (by norm_num) hden_ge
      have hquad_even : |gaussLegendreQuadReal
          (fun x ↦ (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x) n| ≤ 2 := by
        simpa using abs_gaussLegendreQuadReal_le (M := 1) hn fun x hx ↦
          Polynomial.Chebyshev.abs_eval_T_real_le_one _ (abs_le.mpr hx)
      have hδ_le : |δ (2 * m)| ≤ 32 / 15 := by
        calc |δ (2 * m)|
            ≤ |∫ x in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x| +
                |gaussLegendreQuadReal
                  (fun x ↦ (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x) n| :=
              abs_sub _ _
          _ ≤ 2 / 15 + 2 := add_le_add hint_even hquad_even
          _ = 32 / 15 := by norm_num
      have hc_le : ‖c (2 * m)‖ ≤ 2 * M * ρ ^ (-((2 * m : ℕ) : ℤ)) :=
        Polynomial.Chebyshev.norm_vectorChebyshevCoeff_le hρ hf hM (by omega)
      have hzpow_eq : ρ ^ (-((2 * m : ℕ) : ℤ)) = r ^ n * r ^ j := by
        dsimp only [r, m]
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (zpow_ne_zero _ hρ0.ne'),
          ← zpow_mul]
        congr 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖c (2 * m)‖ * |δ (2 * m)|
          ≤ (2 * M * ρ ^ (-((2 * m : ℕ) : ℤ))) * (32 / 15) :=
            mul_le_mul hc_le hδ_le (abs_nonneg _) (by positivity)
        _ = (64 / 15 : ℝ) * M * r ^ n * r ^ j := by rw [hzpow_eq]; ring
    have hmaj : HasSum (fun j : ℕ ↦ (64 / 15 : ℝ) * M * r ^ n * r ^ j)
        ((64 / (15 * (1 - r))) * M / ρ ^ (2 * n)) := by
      have hgeom := (hasSum_geometric_of_lt_one hzpow_pos.le hzpow_lt).mul_left
        ((64 / 15 : ℝ) * M * r ^ n)
      have hrn : r ^ n = (ρ ^ (2 * n))⁻¹ := by
        dsimp only [r]
        rw [← zpow_natCast, ← zpow_mul,
          show (-2 : ℤ) * (n : ℤ) = -((2 * n : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast]
      have hrhs : (64 / 15 : ℝ) * M * r ^ n * (1 - r)⁻¹ =
          (64 / (15 * (1 - r))) * M / ρ ^ (2 * n) := by
        rw [hrn]
        field_simp [(pow_pos hρ0 (2 * n)).ne', h1sub_pos.ne']
      rwa [hrhs] at hgeom
    refine (htail_sum.norm_le_of_bounded hmaj hterm_le).trans ?_
    rw [gaussLegendreConst_def]
    have hρ2 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ.le
    gcongr
    linarith

/-- **Geometric convergence of Gauss–Legendre quadrature**: if $f : \mathbb{C} \to \mathbb{C}$ is
complex-differentiable and satisfies $\|f(z)\| < M$ on `Complex.bernsteinEllipse ρ` ($\rho > 1$),
then for every $n \ge 1$,
$$\left\|\int_{-1}^1 f(x)\,dx - I_n\right\| \le \frac{C(\rho)\,M}{\rho^{2n}}, \qquad
  C(\rho) = \frac{64\rho^2}{15(1 - \rho^{-2})}.$$ -/
theorem norm_integral_sub_gaussLegendreQuad_le {f : ℂ → ℂ} {ρ M : ℝ}
    (hρ : 1 < ρ) (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ))
    (hM : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖f z‖ < M) {n : ℕ} (hn : 1 ≤ n) :
    ‖(∫ x in (-1 : ℝ)..1, f x) - gaussLegendreQuad f n‖ ≤
      gaussLegendreConst ρ * M / ρ ^ (2 * n) :=
  norm_integral_sub_gaussLegendreQuad_le_of_le hρ hf (fun z hz ↦ (hM z hz).le) hn

/-- The closed unit real segment $[-1, 1] \subset \mathbb{C}$, i.e., the focal segment of all
Bernstein ellipses. -/
def realUnitSegment : Set ℂ :=
  Complex.ofReal '' Set.Icc (-1 : ℝ) 1

/-- Explicit set-image formula for `realUnitSegment`. -/
theorem realUnitSegment_def :
    realUnitSegment = Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by rfl

@[simp, grind =]
theorem mem_realUnitSegment_iff {z : ℂ} :
    z ∈ realUnitSegment ↔ z.im = 0 ∧ z.re ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [realUnitSegment_def]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Complex.ofReal_im x, by simpa using hx⟩
  · rintro ⟨him, hre⟩
    exact ⟨z.re, hre, Complex.ext rfl him.symm⟩

/-- af Klinteberg and Barnett's Bernstein ellipse parameter
$\rho(z) = \max\bigl(\|z + \sqrt{z^2 - 1}\|,\; \|z - \sqrt{z^2 - 1}\|\bigr)$, choosing the sign
branch of $z \pm \sqrt{z^2 - 1}$ of larger modulus. -/
noncomputable def bernsteinParam (z : ℂ) : ℝ :=
  max ‖z + (z ^ 2 - 1) ^ (1 / 2 : ℂ)‖ ‖z - (z ^ 2 - 1) ^ (1 / 2 : ℂ)‖

/-- Explicit formula for `bernsteinParam`. -/
theorem bernsteinParam_def (z : ℂ) :
    bernsteinParam z =
      max ‖z + (z ^ 2 - 1) ^ (1 / 2 : ℂ)‖ ‖z - (z ^ 2 - 1) ^ (1 / 2 : ℂ)‖ := by rfl

private lemma cpow_half_sq (u : ℂ) : (u ^ (1 / 2 : ℂ)) ^ 2 = u := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [Complex.zero_cpow (by norm_num)]; norm_num
  · rw [Complex.cpow_def_of_ne_zero hu, ← Complex.exp_nat_mul,
      show (2 : ℕ) * (Complex.log u * (1 / 2 : ℂ)) = Complex.log u by push_cast; ring,
      Complex.exp_log hu]

/-- Branch-independence of `bernsteinParam`: for any square root $w$ satisfying
$w^2 = z^2 - 1$, $\rho(z) = \max(\|z + w\|, \|z - w\|)$. -/
theorem bernsteinParam_eq_of_sq_eq {z w : ℂ} (hw : w ^ 2 = z ^ 2 - 1) :
    bernsteinParam z = max ‖z + w‖ ‖z - w‖ := by
  set s : ℂ := (z ^ 2 - 1) ^ (1 / 2 : ℂ)
  have hs : w ^ 2 = s ^ 2 := hw.trans (cpow_half_sq (z ^ 2 - 1)).symm
  rw [bernsteinParam_def]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with rfl | rfl
  · rfl
  · rw [show z + -s = z - s by ring, show z - -s = z + s by ring, max_comm]

/-- Reciprocal-modulus identity $\|z + w\| \cdot \|z - w\| = 1$ for any $w$ satisfying
$w^2 = z^2 - 1$. -/
theorem mul_norm_add_sub_eq_one {z w : ℂ} (hw : w ^ 2 = z ^ 2 - 1) :
    ‖z + w‖ * ‖z - w‖ = 1 := by
  rw [← norm_mul, show (z + w) * (z - w) = z ^ 2 - w ^ 2 by ring, hw]
  simp

private lemma joukowsky_add_of_sq_eq {z w : ℂ} (hw : w ^ 2 = z ^ 2 - 1) :
    Complex.joukowsky (z + w) = z ∧ Complex.joukowsky (z - w) = z := by
  have hmul : (z + w) * (z - w) = 1 := by
    calc (z + w) * (z - w) = z ^ 2 - w ^ 2 := by ring
      _ = 1 := by rw [hw]; ring
  have hzw_ne : z + w ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have hzw_sub_ne : z - w ≠ 0 := right_ne_zero_of_mul_eq_one hmul
  have hinv₁ : (z + w)⁻¹ = z - w := inv_eq_of_mul_eq_one_right hmul
  have hinv₂ : (z - w)⁻¹ = z + w := inv_eq_of_mul_eq_one_left hmul
  rw [Complex.joukowsky_def, Complex.joukowsky_def, hinv₁, hinv₂]
  exact ⟨by ring, by ring⟩

private lemma bernsteinParam_joukowsky {u : ℂ} (hu : u ≠ 0) :
    bernsteinParam (Complex.joukowsky u) = max ‖u‖ ‖u‖⁻¹ := by
  let w : ℂ := (u - u⁻¹) / 2
  have hw : w ^ 2 = (Complex.joukowsky u) ^ 2 - 1 := by
    dsimp only [w]
    rw [Complex.joukowsky_def]
    field_simp [hu]
    ring
  rw [bernsteinParam_eq_of_sq_eq hw,
    show Complex.joukowsky u + w = u by dsimp only [w]; rw [Complex.joukowsky_def]; ring,
    show Complex.joukowsky u - w = u⁻¹ by dsimp only [w]; rw [Complex.joukowsky_def]; ring,
    norm_inv]

/-- Sign-choice dichotomy for `bernsteinParam`: for every $z \notin [-1, 1]$, exactly
one of $z \pm \sqrt{z^2 - 1}$ has modulus strictly greater than $1$ (giving `bernsteinParam z`)
while the other has modulus strictly less than $1$. -/
theorem bernsteinParam_sign_choice {z : ℂ} (hz : z ∉ realUnitSegment) :
    (1 < ‖z + (z ^ 2 - 1) ^ (1 / 2 : ℂ)‖ ∧
      ‖z - (z ^ 2 - 1) ^ (1 / 2 : ℂ)‖ < 1 ∧
      bernsteinParam z = ‖z + (z ^ 2 - 1) ^ (1 / 2 : ℂ)‖) ∨
    (1 < ‖z - (z ^ 2 - 1) ^ (1 / 2 : ℂ)‖ ∧
      ‖z + (z ^ 2 - 1) ^ (1 / 2 : ℂ)‖ < 1 ∧
      bernsteinParam z = ‖z - (z ^ 2 - 1) ^ (1 / 2 : ℂ)‖) := by
  set s : ℂ := (z ^ 2 - 1) ^ (1 / 2 : ℂ)
  have hs : s ^ 2 = z ^ 2 - 1 := cpow_half_sq _
  have hmul : ‖z + s‖ * ‖z - s‖ = 1 := mul_norm_add_sub_eq_one hs
  have hj := (joukowsky_add_of_sq_eq hs).1
  have hne1 : ‖z + s‖ ≠ 1 := fun h1 ↦ by
    apply hz
    rw [realUnitSegment_def, ← Complex.image_joukowsky_sphere_one]
    exact ⟨z + s, mem_sphere_zero_iff_norm.mpr h1, hj⟩
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · right
    have hgt' : 1 < ‖z - s‖ := by nlinarith [hmul, norm_nonneg (z + s), norm_nonneg (z - s)]
    exact ⟨hgt', hlt, by rw [bernsteinParam_def, max_eq_right (hlt.trans hgt').le]⟩
  · left
    have hlt' : ‖z - s‖ < 1 := by nlinarith [hmul, norm_nonneg (z + s), norm_nonneg (z - s)]
    exact ⟨hgt, hlt', by rw [bernsteinParam_def, max_eq_left (hlt'.trans hgt).le]⟩

/-- For every $z \notin [-1, 1]$, `bernsteinParam z` strictly exceeds $1$. -/
theorem one_lt_bernsteinParam {z : ℂ} (hz : z ∉ realUnitSegment) :
    1 < bernsteinParam z := by
  rcases bernsteinParam_sign_choice hz with ⟨h1, _, hEq⟩ | ⟨h1, _, hEq⟩ <;> linarith

/-- Every point $z \notin [-1, 1]$ lies on the boundary `frontier` of the Bernstein ellipse of
parameter `bernsteinParam z`. -/
theorem mem_frontier_bernsteinEllipse_bernsteinParam {z : ℂ} (hz : z ∉ realUnitSegment) :
    z ∈ frontier (Complex.bernsteinEllipse (bernsteinParam z)) := by
  rw [← Complex.image_joukowsky_sphere_eq_frontier_bernsteinEllipse (one_lt_bernsteinParam hz)]
  set s : ℂ := (z ^ 2 - 1) ^ (1 / 2 : ℂ)
  have hj := joukowsky_add_of_sq_eq (cpow_half_sq (z ^ 2 - 1))
  rcases bernsteinParam_sign_choice hz with ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩
  · exact ⟨z + s, mem_sphere_zero_iff_norm.mpr hEq.symm, hj.1⟩
  · exact ⟨z - s, mem_sphere_zero_iff_norm.mpr hEq.symm, hj.2⟩

/-- For $z \notin [-1, 1]$ and $\rho > 1$, $z$ lies in the open Bernstein ellipse
`Complex.bernsteinEllipse ρ` if and only if `bernsteinParam z < ρ`. -/
theorem mem_bernsteinEllipse_iff_bernsteinParam_lt {z : ℂ} {ρ : ℝ}
    (hz : z ∉ realUnitSegment) (hρ : 1 < ρ) :
    z ∈ Complex.bernsteinEllipse ρ ↔ bernsteinParam z < ρ := by
  constructor
  · intro hzE
    have hmem : z ∈ Complex.bernsteinEllipse ρ \ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :=
      ⟨hzE, by rwa [← realUnitSegment_def]⟩
    obtain ⟨u, ⟨hu1, huρ⟩, rfl⟩ := (Complex.bijOn_joukowsky_annulus hρ).surjOn hmem
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hu1).ne'
    rw [bernsteinParam_joukowsky hu_ne,
      max_eq_left ((inv_lt_one_of_one_lt₀ hu1).trans hu1).le]
    exact huρ
  · intro hlt
    set s : ℂ := (z ^ 2 - 1) ^ (1 / 2 : ℂ)
    have hj := joukowsky_add_of_sq_eq (cpow_half_sq (z ^ 2 - 1))
    have hinv : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
    rcases bernsteinParam_sign_choice hz with ⟨h1, _, hEq⟩ | ⟨h1, _, hEq⟩
    · rw [← hj.1]
      exact Complex.joukowsky_mem_bernsteinEllipse (hinv.trans h1) (hEq ▸ hlt)
    · rw [← hj.2]
      exact Complex.joukowsky_mem_bernsteinEllipse (hinv.trans h1) (hEq ▸ hlt)

/-- Exterior characterization: for $z \notin [-1, 1]$ and $\rho > 1$, $z$ lies outside the open
Bernstein ellipse `Complex.bernsteinEllipse ρ` if and only if
$\rho \le \mathrm{bernsteinParam}\,z$. -/
theorem notMem_bernsteinEllipse_iff_le_bernsteinParam {z : ℂ} {ρ : ℝ}
    (hz : z ∉ realUnitSegment) (hρ : 1 < ρ) :
    z ∉ Complex.bernsteinEllipse ρ ↔ ρ ≤ bernsteinParam z := by
  rw [mem_bernsteinEllipse_iff_bernsteinParam_lt hz hρ, not_lt]

/-- Evenness $\rho(-z) = \rho(z)$ of `bernsteinParam`. -/
@[simp, grind =]
theorem bernsteinParam_neg (z : ℂ) : bernsteinParam (-z) = bernsteinParam z := by
  set s : ℂ := (z ^ 2 - 1) ^ (1 / 2 : ℂ)
  have hs : s ^ 2 = (-z) ^ 2 - 1 := by rw [neg_sq]; exact cpow_half_sq (z ^ 2 - 1)
  rw [bernsteinParam_eq_of_sq_eq hs, bernsteinParam_def,
    show -z + s = -(z - s) by ring, show -z - s = -(z + s) by ring,
    norm_neg, norm_neg, max_comm]

/-- Complex-conjugation invariance $\rho(\bar{z}) = \rho(z)$ of `bernsteinParam`. -/
@[simp, grind =]
theorem bernsteinParam_conj (z : ℂ) :
    bernsteinParam (starRingEnd ℂ z) = bernsteinParam z := by
  set s : ℂ := (z ^ 2 - 1) ^ (1 / 2 : ℂ)
  let w : ℂ := starRingEnd ℂ s
  have hw : w ^ 2 = (starRingEnd ℂ z) ^ 2 - 1 := by
    dsimp only [w]
    rw [← map_pow, cpow_half_sq, map_sub, map_pow, map_one]
  rw [bernsteinParam_eq_of_sq_eq hw, bernsteinParam_def]
  dsimp only [w]
  rw [← map_add, ← map_sub, Complex.norm_conj, Complex.norm_conj]

/-- Closed form $\rho(bi) = b + \sqrt{b^2 + 1}$ along the positive imaginary axis ($b > 0$). -/
theorem bernsteinParam_mul_I {b : ℝ} (hb : 0 < b) :
    bernsteinParam ((b : ℂ) * Complex.I) = b + Real.sqrt (b ^ 2 + 1) := by
  let w : ℂ := (Real.sqrt (b ^ 2 + 1) : ℂ) * Complex.I
  have hsq : Real.sqrt (b ^ 2 + 1) ^ 2 = b ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hw : w ^ 2 = ((b : ℂ) * Complex.I) ^ 2 - 1 := by
    dsimp only [w]
    rw [mul_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hsq]
    push_cast; ring
  rw [bernsteinParam_eq_of_sq_eq hw]
  have hnorm₁ : ‖(b : ℂ) * Complex.I + w‖ = b + Real.sqrt (b ^ 2 + 1) := by
    dsimp only [w]
    rw [show (b : ℂ) * Complex.I + (Real.sqrt (b ^ 2 + 1) : ℂ) * Complex.I =
        ((b + Real.sqrt (b ^ 2 + 1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hnorm₂ : ‖(b : ℂ) * Complex.I - w‖ = Real.sqrt (b ^ 2 + 1) - b := by
    have hle : b ≤ Real.sqrt (b ^ 2 + 1) := by
      nlinarith [Real.sqrt_nonneg (b ^ 2 + 1)]
    dsimp only [w]
    rw [show (b : ℂ) * Complex.I - (Real.sqrt (b ^ 2 + 1) : ℂ) * Complex.I =
        -((Real.sqrt (b ^ 2 + 1) - b : ℝ) : ℂ) * Complex.I by push_cast; ring,
      norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hle)]
  rw [hnorm₁, hnorm₂, max_eq_left_of_lt (by linarith)]

/-- Closed form $\rho(a) = |a| + \sqrt{a^2 - 1}$ on the exterior real axis ($|a| > 1$). -/
theorem bernsteinParam_ofReal {a : ℝ} (ha : 1 < |a|) :
    bernsteinParam (a : ℂ) = |a| + Real.sqrt (a ^ 2 - 1) := by
  have ha_sq : 1 < a ^ 2 := by nlinarith [sq_abs a]
  let w : ℂ := (Real.sqrt (a ^ 2 - 1) : ℂ)
  have hsq : Real.sqrt (a ^ 2 - 1) ^ 2 = a ^ 2 - 1 := Real.sq_sqrt (by linarith)
  have hw : w ^ 2 = (a : ℂ) ^ 2 - 1 := by
    dsimp only [w]
    rw [← Complex.ofReal_pow, hsq]
    push_cast; ring
  rw [bernsteinParam_eq_of_sq_eq hw]
  dsimp only [w]
  rw [← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hsqrt_pos : 0 < Real.sqrt (a ^ 2 - 1) := Real.sqrt_pos.mpr (by linarith)
  rcases lt_abs.mp ha with ha1 | ha_neg1
  · have ha_pos : 0 < a := zero_lt_one.trans ha1
    have hsub_nn : 0 ≤ a - Real.sqrt (a ^ 2 - 1) := by nlinarith
    rw [abs_of_pos (by positivity : 0 < a + Real.sqrt (a ^ 2 - 1)), abs_of_nonneg hsub_nn,
      abs_of_pos ha_pos, max_eq_left_of_lt (by linarith)]
  · have ha_neg : a < 0 := by linarith
    have hadd_le : a + Real.sqrt (a ^ 2 - 1) ≤ 0 := by nlinarith
    have hsub_le : a - Real.sqrt (a ^ 2 - 1) ≤ 0 := by linarith
    rw [abs_of_nonpos hadd_le, abs_of_nonpos hsub_le, abs_of_neg ha_neg,
      show -(a - Real.sqrt (a ^ 2 - 1)) = -a + Real.sqrt (a ^ 2 - 1) by ring,
      max_eq_right_of_lt (by linarith)]

/-- Concrete Bernstein-ellipse benchmark instantiating `norm_integral_sub_gaussLegendreQuad_le` on
the rational integrand $f(z) = (z - 2)^{-1}$ over `Complex.bernsteinEllipse 2` (whose pole at
$z = 2$ has Bernstein parameter $\rho(2) = 2 + \sqrt{3} > 2$): for every $n \ge 1$, the $n$-point
Gauss–Legendre error is bounded by `gaussLegendreConst 2 * (4 / 3) / 2 ^ (2 * n)`. -/
theorem norm_integral_sub_gaussLegendreQuad_inv_sub_two_le {n : ℕ} (hn : 1 ≤ n) :
    bernsteinParam (2 : ℂ) = 2 + Real.sqrt 3 ∧
      (2 : ℂ) ∉ Complex.bernsteinEllipse 2 ∧
      ‖(∫ x in (-1 : ℝ)..1, ((x : ℂ) - 2)⁻¹) -
          gaussLegendreQuad (fun z ↦ (z - 2)⁻¹) n‖ ≤
        gaussLegendreConst 2 * (4 / 3) / 2 ^ (2 * n) := by
  have hparam : bernsteinParam (2 : ℂ) = 2 + Real.sqrt 3 := by
    have h := bernsteinParam_ofReal (a := 2) (by norm_num)
    norm_num at h
    exact h
  have h2_not_seg : (2 : ℂ) ∉ realUnitSegment := by
    simp
  have h2_not_ell : (2 : ℂ) ∉ Complex.bernsteinEllipse 2 := by
    rw [notMem_bernsteinEllipse_iff_le_bernsteinParam h2_not_seg one_lt_two, hparam]
    linarith [Real.sqrt_nonneg 3]
  have hsub_gt : ∀ z ∈ Complex.bernsteinEllipse 2, (3 / 4 : ℝ) < ‖z - 2‖ := by
    intro z hz
    rw [Complex.mem_bernsteinEllipse_iff one_lt_two] at hz
    have ha : Complex.bernsteinSemiMajor 2 = 5 / 4 := by
      rw [Complex.bernsteinSemiMajor_def]; norm_num
    rw [ha] at hz
    have hre_sq : (z.re / (5 / 4)) ^ 2 < 1 := by
      nlinarith [sq_nonneg (z.im / Complex.bernsteinSemiMinor 2)]
    have hre_lt : z.re < 5 / 4 := by
      by_contra! hge
      nlinarith
    have hre_sub : 3 / 4 < (2 - z).re := by
      simp only [Complex.sub_re, Complex.re_ofNat]; linarith
    calc (3 / 4 : ℝ) < (2 - z).re := hre_sub
      _ ≤ |(2 - z).re| := le_abs_self _
      _ ≤ ‖(2 : ℂ) - z‖ := Complex.abs_re_le_norm _
      _ = ‖z - 2‖ := norm_sub_rev 2 z
  have hbound : ∀ z ∈ Complex.bernsteinEllipse 2, ‖(z - 2)⁻¹‖ < 4 / 3 := by
    intro z hz
    rw [norm_inv, inv_lt_comm₀ (by linarith [hsub_gt z hz]) (by norm_num)]
    simpa using hsub_gt z hz
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (z - 2)⁻¹) (Complex.bernsteinEllipse 2) :=
    (differentiableOn_id.sub_const (2 : ℂ)).inv fun z hz ↦ by
      dsimp only [id_eq]
      exact norm_ne_zero_iff.mp (by linarith [hsub_gt z hz])
  exact ⟨hparam, h2_not_ell, norm_integral_sub_gaussLegendreQuad_le one_lt_two hdiff hbound hn⟩

end Papers.arxiv_2210_09954

end
