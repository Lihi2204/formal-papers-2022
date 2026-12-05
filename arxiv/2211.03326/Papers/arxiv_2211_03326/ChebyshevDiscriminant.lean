module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kaminaga, "Perturbation of
   discriminant for one-dimensional discrete Schr\"odinger operator with sparse periodic
   potential", arXiv:2211.03326 (v1), https://arxiv.org/abs/2211.03326. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03326.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevII
import Papers.arxiv_2211_03326.SpectralCharacterization

/-!
# Chebyshev Representation and Integral Identities for the Sparse Discriminant

Formalizes Section 3 (and root simplicity from Section 6) of Kaminaga (`arXiv:2211.03326v1`):
Chebyshev polynomial identities, orthogonality relations (with a counterexample and repair for
$T_0$), zero-product factorizations and root simplicity, powers of the free transfer matrix, the
Chebyshev representation $\Delta_L(E) = 2T_L(E/2) - v U_{L-1}(E/2)$, root and band-edge values on
$[-2, 2]$, spectral inclusion/exclusion corollaries (`cor:zeros`), the oscillation integral
$\int_{-2}^2 \Delta_L(E)\,dE$ (with counterexamples and repair for the missing factor of $2$), and
the Parseval weighted $L^2$ identity on $[-2, 2]$.

## Main declarations

- `T_real_cos_eq`, `U_real_cos_eq`, `U_real_cos_eq_div`, `T_neg_eval`, `U_neg_eval`,
  `T_small_eq`, `U_small_eq`, `T_real_cosh_eq`, `U_real_cosh_eq`, `T_recurrence`,
  `U_recurrence`, `two_mul_T_eq_U_sub_U_nat`, `derivative_T_nat`,
  `sq_sub_one_mul_derivative_U`, `derivative_U_eval_eq_div`: Section 3 Chebyshev formulas.
- `chebyshev_T_orthogonality_literal_false`, `chebyshev_T_orthogonality_repaired`,
  `chebyshev_U_orthogonality`: $T_n$ and $U_n$ orthogonality with the $n = m = 0$ counterexample
  and repair.
- `T_eq_prod_roots`, `T_complex_eq_prod_roots`, `U_eq_prod_roots`, `U_complex_eq_prod_roots`,
  `derivative_T_complex_eval_ne_zero_of_isRoot`, `derivative_U_complex_eval_ne_zero_of_isRoot`:
  root factorizations and simplicity of all roots of $T_n$ and $U_n$.
- `freeStepMat`, `freeStepMat_pow_distinct`, `freeStepMat_pow_double`, `freeStepMat_pow_eq_U`,
  `trace_freeStepMat_pow`: free transfer matrix powers and trace formula.
- `free_mul_proj_trace`, `discriminant_eq_chebyshev`, `discriminantPoly_eq_chebyshev`,
  `discriminant_zero_eq_two_mul_T`: Chebyshev representation of $\Delta_L(E)$.
- `alphaRoot`, `betaRoot`, `discriminant_betaRoot`, `discriminant_two_eq`,
  `discriminant_neg_two_eq`, `discriminant_two_mem_Icc_iff`, `discriminant_neg_two_mem_Icc_iff`,
  `discriminant_pm_two_notMem_Icc_of_im_ne_zero`, `betaRoot_mem_spectrum_sparseSchrodinger`,
  `two_mem_spectrum_sparseSchrodinger_iff`, `neg_two_mem_spectrum_sparseSchrodinger_iff`,
  `pm_two_notMem_spectrum_of_im_ne_zero`: interior roots, band-edge characterizations, and
  `cor:zeros` spectrum membership.
- `discriminant_integral_literal_odd_false`, `discriminant_integral_literal_even_false`,
  `integral_discriminant_Icc`, `tendsto_integral_discriminant`: oscillation integral, factor-of-2
  disproofs, repaired formula, and $L \to \infty$ limit.
- `integral_norm_sq_discriminant_one`, `integral_norm_sq_discriminant_ge_two`: Parseval weighted
  $L^2$ identities on $[-2, 2]$.

## Source correspondence

Corresponds to `SparsePeriodicPotentialArXiv.tex`
(`arXiv:2211.03326v1`), Section 3 (`defn:Chebyshev`, `prop:identity`, `prop:identity-diff`,
`prop:orthogonality`, `prop:Chebyshevzeros`, `lem:poermatrix`, `thm:represent`, `cor:zeros`,
`rem:osc`, `thm:Parseval`, lines 302–551) and Section 6 root simplicity (line 724).
-/

public section

noncomputable section

open scoped Matrix Topology
open Polynomial Polynomial.Chebyshev Filter
open PaperLib.Polynomial.Chebyshev (integral_sqrt_one_sub_sq_mul_U_mul_U)

namespace Papers.arxiv_2211_03326

/-! ### Chebyshev Definitions, Parity, Hyperbolic Formulas, and Identities -/

private lemma coe_negOnePow_natCast (R : Type*) [CommRing R] (n : ℕ) :
    (((n : ℤ).negOnePow : ℤ) : R) = (-1 : R) ^ n := by
  rw [Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val]
  simp

/-- Trigonometric definition $T_n(\cos\theta) = \cos(n\theta)$ for $n \in \mathbb{N}$. -/
theorem T_real_cos_eq (n : ℕ) (θ : ℝ) :
    (T ℝ (n : ℤ)).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ) := by
  simp

/-- Trigonometric relation $U_n(\cos\theta)\sin\theta = \sin((n+1)\theta)$ for
$n \in \mathbb{N}$. -/
theorem U_real_cos_eq (n : ℕ) (θ : ℝ) :
    (U ℝ (n : ℤ)).eval (Real.cos θ) * Real.sin θ = Real.sin (((n : ℝ) + 1) * θ) := by
  simp

/-- Quotient form $U_n(\cos\theta) = \sin((n+1)\theta)/\sin\theta$ when $\sin\theta \ne 0$. -/
theorem U_real_cos_eq_div (n : ℕ) {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    (U ℝ (n : ℤ)).eval (Real.cos θ) = Real.sin (((n : ℝ) + 1) * θ) / Real.sin θ :=
  PaperLib.Polynomial.Chebyshev.U_real_cos_eq_div hθ n

/-- Parity identity $T_n(-x) = (-1)^n T_n(x)$ over any commutative ring. -/
theorem T_neg_eval {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (T R (n : ℤ)).eval (-x) = (-1 : R) ^ n * (T R (n : ℤ)).eval x := by
  rw [T_eval_neg, coe_negOnePow_natCast]

/-- Parity identity $U_n(-x) = (-1)^n U_n(x)$ over any commutative ring. -/
theorem U_neg_eval {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (U R (n : ℤ)).eval (-x) = (-1 : R) ^ n * (U R (n : ℤ)).eval x := by
  rw [U_eval_neg, coe_negOnePow_natCast]

/-- Explicit Chebyshev polynomials $T_0, T_1, T_2, T_3$ over any commutative ring. -/
theorem T_small_eq (R : Type*) [CommRing R] :
    T R 0 = 1 ∧ T R 1 = X ∧ T R 2 = 2 * X ^ 2 - 1 ∧ T R 3 = 4 * X ^ 3 - 3 * X := by
  refine ⟨T_zero R, T_one R, T_two R, ?_⟩
  have h3 := T_add_two R 1
  rw [show (1 : ℤ) + 2 = 3 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num, T_two, T_one] at h3
  rw [h3]
  ring

/-- Explicit Chebyshev polynomials $U_0, U_1, U_2, U_3$ over any commutative ring. -/
theorem U_small_eq (R : Type*) [CommRing R] :
    U R 0 = 1 ∧ U R 1 = 2 * X ∧ U R 2 = 4 * X ^ 2 - 1 ∧ U R 3 = 8 * X ^ 3 - 4 * X := by
  refine ⟨U_zero R, U_one R, U_two R, ?_⟩
  have h3 := U_add_two R 1
  rw [show (1 : ℤ) + 2 = 3 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num, U_two, U_one] at h3
  rw [h3]
  ring

/-- Hyperbolic identity $T_n(\cosh\xi) = \cosh(n\xi)$ for $n \in \mathbb{N}$. -/
theorem T_real_cosh_eq (n : ℕ) (ξ : ℝ) :
    (T ℝ (n : ℤ)).eval (Real.cosh ξ) = Real.cosh ((n : ℝ) * ξ) := by
  simp

/-- Hyperbolic quotient identity $U_n(\cosh\xi) = \sinh((n+1)\xi)/\sinh\xi$ when
$\sinh\xi \ne 0$. -/
theorem U_real_cosh_eq (n : ℕ) {ξ : ℝ} (hξ : Real.sinh ξ ≠ 0) :
    (U ℝ (n : ℤ)).eval (Real.cosh ξ) = Real.sinh (((n : ℝ) + 1) * ξ) / Real.sinh ξ := by
  have h := U_real_cosh ξ (n : ℤ)
  push_cast at h
  exact eq_div_of_mul_eq hξ h

/-- Three-term recurrence $T_{n+1} = 2X T_n - T_{n-1}$ for $n \ge 1$. -/
theorem T_recurrence (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    T R ((n + 1 : ℕ) : ℤ) = 2 * X * T R (n : ℤ) - T R ((n - 1 : ℕ) : ℤ) := by
  have h := T_add_one R (n : ℤ)
  rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega,
    show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega] at h
  exact h

/-- Three-term recurrence $U_{n+1} = 2X U_n - U_{n-1}$ for $n \ge 1$. -/
theorem U_recurrence (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    U R ((n + 1 : ℕ) : ℤ) = 2 * X * U R (n : ℤ) - U R ((n - 1 : ℕ) : ℤ) := by
  have h := U_add_one R (n : ℤ)
  rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega,
    show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega] at h
  exact h

/-- Relation $2 T_n = U_n - U_{n-2}$ for $n \ge 2$. -/
theorem two_mul_T_eq_U_sub_U_nat (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    2 * T R (n : ℤ) = U R (n : ℤ) - U R ((n - 2 : ℕ) : ℤ) := by
  have h := two_mul_T_eq_U_sub_U R ((n - 2 : ℕ) : ℤ)
  rw [show ((n - 2 : ℕ) : ℤ) + 2 = (n : ℤ) by omega] at h
  exact h

/-- Halved relation $T_n = \frac{1}{2}(U_n - U_{n-2})$ for $n \ge 2$ when $2 \ne 0$. -/
theorem T_eq_half_U_sub_U {K : Type*} [Field K] [NeZero (2 : K)] {n : ℕ} (hn : 2 ≤ n) :
    T K (n : ℤ) = Polynomial.C (1 / 2 : K) * (U K (n : ℤ) - U K ((n - 2 : ℕ) : ℤ)) := by
  have h := two_mul_T_eq_U_sub_U_nat K hn
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  calc
    T K (n : ℤ) = Polynomial.C (1 / 2 : K) * (2 * T K (n : ℤ)) := by
      rw [← mul_assoc, ← Polynomial.C_ofNat (2 : ℕ), ← Polynomial.C_mul]
      simp [h2]
    _ = Polynomial.C (1 / 2 : K) * (U K (n : ℤ) - U K ((n - 2 : ℕ) : ℤ)) := by rw [h]

/-- Derivative identity $T_n' = n U_{n-1}$ for $n \ge 1$. -/
theorem derivative_T_nat (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.derivative (T R (n : ℤ)) = (n : R[X]) * U R ((n - 1 : ℕ) : ℤ) := by
  have h := T_derivative_eq_U (R := R) (n : ℤ)
  rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega] at h
  simpa using h

/-- Polynomial derivative identity $(X^2 - 1) U_n' = (n + 1) T_{n+1} - X U_n$. -/
theorem sq_sub_one_mul_derivative_U (R : Type*) [CommRing R] (n : ℕ) :
    (X ^ 2 - 1 : R[X]) * Polynomial.derivative (U R (n : ℤ)) =
      ((n : R[X]) + 1) * T R ((n + 1 : ℕ) : ℤ) - X * U R (n : ℤ) := by
  have h := add_one_mul_T_eq_poly_in_U (R := R) (n : ℤ)
  rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega, Int.cast_natCast] at h
  linear_combination -h

/-- Division form $U_n'(x) = \frac{(n+1)T_{n+1}(x) - x U_n(x)}{x^2 - 1}$ for $x \ne \pm 1$. -/
theorem derivative_U_eval_eq_div {K : Type*} [Field K] (n : ℕ) {x : K}
    (hx1 : x ≠ 1) (hxm1 : x ≠ -1) :
    (Polynomial.derivative (U K (n : ℤ))).eval x =
      (((n : K) + 1) * (T K ((n + 1 : ℕ) : ℤ)).eval x - x * (U K (n : ℤ)).eval x) /
        (x ^ 2 - 1) := by
  have hne : x ^ 2 - 1 ≠ 0 := by
    rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hx1) (add_eq_zero_iff_eq_neg.not.mpr hxm1)
  have hev := congrArg (Polynomial.eval x) (sq_sub_one_mul_derivative_U K n)
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_add, eval_natCast] at hev
  exact (eq_div_iff hne).mpr (by linear_combination hev)

/-! ### Orthogonality Relations (with Erratum 1 Counterexample and Repair) -/

private lemma integral_T_mul_T_measureT_eq (n m : ℕ) :
    ∫ x in (-1 : ℝ)..1, (T ℝ (n : ℤ)).eval x * (T ℝ (m : ℤ)).eval x *
        Real.sqrt (1 - x ^ 2)⁻¹ =
      ∫ x, (T ℝ (n : ℤ)).eval x * (T ℝ (m : ℤ)).eval x ∂measureT := by
  rw [integral_measureT]

/-- Disproof of the literal `T_n` orthogonality formula in `prop:orthogonality` at $n = m = 0$:
the normalized integral equals $2 \ne 1$. -/
theorem chebyshev_T_orthogonality_literal_false :
    (2 / Real.pi) * ∫ x in (-1 : ℝ)..1,
        (T ℝ 0).eval x * (T ℝ 0).eval x * Real.sqrt (1 - x ^ 2)⁻¹ ≠ 1 := by
  have hval : (2 / Real.pi) * ∫ x in (-1 : ℝ)..1,
      (T ℝ 0).eval x * (T ℝ 0).eval x * Real.sqrt (1 - x ^ 2)⁻¹ = 2 := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, integral_T_mul_T_measureT_eq 0 0,
      Nat.cast_zero, integral_eval_T_real_mul_self_measureT_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
  rw [hval]
  norm_num

/-- Repaired `T_n` orthogonality on $[-1, 1]$: equals $2$ for $n = m = 0$, $1$ for
$n = m \ge 1$, and $0$ for $n \ne m$. -/
theorem chebyshev_T_orthogonality_repaired (n m : ℕ) :
    (2 / Real.pi) * ∫ x in (-1 : ℝ)..1,
        (T ℝ (n : ℤ)).eval x * (T ℝ (m : ℤ)).eval x * Real.sqrt (1 - x ^ 2)⁻¹ =
      if n ≠ m then 0 else if n = 0 then 2 else 1 := by
  rw [integral_T_mul_T_measureT_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  split_ifs with hnm hn0
  · rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne hnm, mul_zero]
  · have heq : n = m := not_not.mp hnm
    subst heq
    subst hn0
    rw [Nat.cast_zero, integral_eval_T_real_mul_self_measureT_zero]
    field_simp [hpi]
  · have heq : n = m := not_not.mp hnm
    subst heq
    rw [integral_T_real_mul_self_measureT_of_ne_zero hn0]
    field_simp [hpi]

/-- Exact $U_n$ orthogonality on $[-1, 1]$ with semicircle weight $\sqrt{1 - x^2}$. -/
theorem chebyshev_U_orthogonality (n m : ℕ) :
    (2 / Real.pi) * ∫ x in (-1 : ℝ)..1,
        (U ℝ (n : ℤ)).eval x * (U ℝ (m : ℤ)).eval x * Real.sqrt (1 - x ^ 2) =
      if n = m then 1 else 0 := by
  have heq : ∀ x : ℝ,
      (U ℝ (n : ℤ)).eval x * (U ℝ (m : ℤ)).eval x * Real.sqrt (1 - x ^ 2) =
        Real.sqrt (1 - x ^ 2) * (U ℝ (n : ℤ)).eval x * (U ℝ (m : ℤ)).eval x := by
    intro x; ring
  simp_rw [heq, integral_sqrt_one_sub_sq_mul_U_mul_U]
  split_ifs with hnm
  · have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
  · simp

/-! ### Zero Product Factorizations and Root Simplicity -/

private lemma finset_image_succ_range (n : ℕ) :
    (Finset.range n).image (· + 1) = Finset.Icc 1 n := by
  ext k
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · rintro ⟨hk1, hkn⟩; exact ⟨k - 1, by omega, by omega⟩

private lemma prod_Icc_eq_prod_range {α : Type*} [CommMonoid α] (n : ℕ) (g : ℕ → α) :
    ∏ k ∈ Finset.Icc 1 n, g k = ∏ j ∈ Finset.range n, g (j + 1) := by
  rw [← finset_image_succ_range n, Finset.prod_image (fun a _ b _ hab ↦ by omega)]

private lemma prod_range_eq_multiset_prod {R : Type*} [CommRing R] [DecidableEq R]
    (s : Finset ℕ) (f : ℕ → R) (hinj : Set.InjOn f s) :
    ∏ j ∈ s, (X - C (f j)) =
      (Multiset.map (fun a : R ↦ X - C a) (s.image f).val).prod := by
  rw [Finset.image_val_of_injOn hinj, Multiset.map_map, Function.comp_def,
    Finset.prod_eq_multiset_prod]

/-- Zero-product factorization
$T_n(X) = 2^{n-1}\prod_{k=1}^n \bigl(X - \cos\frac{(2k-1)\pi}{2n}\bigr)$ over $\mathbb{R}$ for
$n \ge 1$. -/
theorem T_eq_prod_roots {n : ℕ} (hn : 1 ≤ n) :
    T ℝ (n : ℤ) = Polynomial.C ((2 : ℝ) ^ (n - 1)) *
      ∏ k ∈ Finset.Icc 1 n,
        (Polynomial.X - Polynomial.C (Real.cos ((2 * (k : ℝ) - 1) * Real.pi / (2 * (n : ℝ))))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let f : ℕ → ℝ := fun j ↦ Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ)))
  have hinj : Set.InjOn f (Finset.range (m + 1)) :=
    (Finset.range (m + 1)).nodup_map_iff_injOn.mp (roots_T_real_nodup (m + 1))
  have hroots : (T ℝ ((m + 1 : ℕ) : ℤ)).roots = ((Finset.range (m + 1)).image f).val := by
    simpa [f] using roots_T_real (m + 1)
  have hcard : (T ℝ ((m + 1 : ℕ) : ℤ)).roots.card = (T ℝ ((m + 1 : ℕ) : ℤ)).natDegree := by
    rw [hroots, Finset.card_val, Finset.card_image_of_injOn hinj, Finset.card_range,
      natDegree_T, Int.natAbs_natCast]
  have hsplit := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hlead : (T ℝ ((m + 1 : ℕ) : ℤ)).leadingCoeff = (2 : ℝ) ^ (m + 1 - 1) := by
    rw [leadingCoeff_T, Int.natAbs_natCast]
  rw [hlead, hroots, ← prod_range_eq_multiset_prod (Finset.range (m + 1)) f hinj] at hsplit
  rw [← hsplit]
  congr 1
  rw [prod_Icc_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp only [f]
  congr 3
  push_cast
  ring

/-- Complex zero-product factorization of $T_n$ over $\mathbb{C}$ for $n \ge 1$. -/
theorem T_complex_eq_prod_roots {n : ℕ} (hn : 1 ≤ n) :
    T ℂ (n : ℤ) = Polynomial.C ((2 : ℂ) ^ (n - 1)) *
      ∏ k ∈ Finset.Icc 1 n,
        (Polynomial.X -
          Polynomial.C (Real.cos ((2 * (k : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) : ℂ)) := by
  have h := congrArg (Polynomial.map (algebraMap ℝ ℂ)) (T_eq_prod_roots hn)
  rw [map_T] at h
  simpa [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_C,
    Polynomial.map_X, map_pow] using h

/-- Zero-product factorization $U_n(X) = 2^n \prod_{k=1}^n \bigl(X - \cos\frac{k\pi}{n+1}\bigr)$
over $\mathbb{R}$ for $n \in \mathbb{N}$. -/
theorem U_eq_prod_roots (n : ℕ) :
    U ℝ (n : ℤ) = Polynomial.C ((2 : ℝ) ^ n) *
      ∏ k ∈ Finset.Icc 1 n,
        (Polynomial.X - Polynomial.C (Real.cos ((k : ℝ) * Real.pi / ((n : ℝ) + 1)))) := by
  let f : ℕ → ℝ := fun j ↦ Real.cos (((j : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))
  have hinj : Set.InjOn f (Finset.range n) :=
    (Finset.range n).nodup_map_iff_injOn.mp (roots_U_real_nodup n)
  have hroots : (U ℝ (n : ℤ)).roots = ((Finset.range n).image f).val := by
    simpa [f] using roots_U_real n
  have hcard : (U ℝ (n : ℤ)).roots.card = (U ℝ (n : ℤ)).natDegree := by
    rw [hroots, Finset.card_val, Finset.card_image_of_injOn hinj, Finset.card_range,
      natDegree_U_natCast]
  have hsplit := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hlead : (U ℝ (n : ℤ)).leadingCoeff = (2 : ℝ) ^ n := leadingCoeff_U_natCast ℝ n
  rw [hlead, hroots, ← prod_range_eq_multiset_prod (Finset.range n) f hinj] at hsplit
  rw [← hsplit]
  congr 1
  rw [prod_Icc_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  push_cast [f]
  rfl

/-- Complex zero-product factorization of $U_n$ over $\mathbb{C}$ for $n \in \mathbb{N}$. -/
theorem U_complex_eq_prod_roots (n : ℕ) :
    U ℂ (n : ℤ) = Polynomial.C ((2 : ℂ) ^ n) *
      ∏ k ∈ Finset.Icc 1 n,
        (Polynomial.X -
          Polynomial.C (Real.cos ((k : ℝ) * Real.pi / ((n : ℝ) + 1)) : ℂ)) := by
  have h := congrArg (Polynomial.map (algebraMap ℝ ℂ)) (U_eq_prod_roots n)
  rw [map_U] at h
  simpa [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_C,
    Polynomial.map_X, map_pow] using h

private lemma simple_root_of_eq_C_mul_prod {K : Type*} [Field K] {c : K} (hc : c ≠ 0)
    {s : Finset ℕ} {f : ℕ → K} (hinj : Set.InjOn f s) {p : K[X]}
    (hp : p = Polynomial.C c * ∏ k ∈ s, (Polynomial.X - Polynomial.C (f k)))
    {z : K} (hz : p.IsRoot z) :
    p.rootMultiplicity z = 1 ∧ (Polynomial.derivative p).eval z ≠ 0 := by
  classical
  have hne : p ≠ 0 := by
    rw [hp]
    refine mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_)
    exact Polynomial.X_sub_C_ne_zero (f k)
  have hz_mem : z ∈ p.roots := (Polynomial.mem_roots hne).mpr hz
  have hroots : p.roots = s.val.map f := by
    rw [hp, Polynomial.roots_C_mul _ hc,
      Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦
        Polynomial.X_sub_C_ne_zero (f k))]
    simp only [Polynomial.roots_X_sub_C]
    clear hp hz hne hz_mem
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.insert_val_of_notMem hk, Multiset.cons_bind, Multiset.singleton_add,
        Multiset.map_cons, ih (hinj.mono (Finset.subset_insert k s))]
  have hnodup : p.roots.Nodup := by
    rw [hroots]
    exact Multiset.Nodup.map_on (fun a ha b hb hab ↦ hinj ha hb hab) s.nodup
  have hmult : p.rootMultiplicity z = 1 := by
    rw [← Polynomial.count_roots]
    exact Multiset.count_eq_one_of_mem hnodup hz_mem
  rw [hroots, Multiset.mem_map] at hz_mem
  obtain ⟨k₀, hk₀, hfk₀⟩ := hz_mem
  have hk₀_fin : k₀ ∈ s := hk₀
  have hp' : p = (Polynomial.X - Polynomial.C z) *
      (Polynomial.C c * ∏ k ∈ s.erase k₀, (Polynomial.X - Polynomial.C (f k))) := by
    rw [hp, ← Finset.mul_prod_erase s _ hk₀_fin, hfk₀]
    ring
  have hderiv : (Polynomial.derivative p).eval z =
      c * ∏ k ∈ s.erase k₀, (z - f k) := by
    simp [hp', Polynomial.derivative_mul, Polynomial.eval_prod]
  have hne_deriv : (Polynomial.derivative p).eval z ≠ 0 := by
    rw [hderiv]
    refine mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_)
    rw [Finset.mem_erase] at hk
    rw [← hfk₀]
    exact sub_ne_zero.mpr fun heq ↦ hk.1 (hinj hk.2 hk₀_fin heq.symm)
  exact ⟨hmult, hne_deriv⟩

private lemma injOn_T_roots_complex (n : ℕ) :
    Set.InjOn
      (fun k : ℕ ↦ (Real.cos ((2 * (k : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) : ℂ))
      (Finset.Icc 1 n) := by
  have hinjR : Set.InjOn
      (fun j : ℕ ↦ Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (n : ℝ))))
      (Finset.range n) :=
    (Finset.range n).nodup_map_iff_injOn.mp (roots_T_real_nodup n)
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
  have habR : Real.cos ((2 * (a : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) =
      Real.cos ((2 * (b : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) :=
    Complex.ofReal_injective hab
  have ha1 : 2 * ((a - 1 : ℕ) : ℝ) + 1 = 2 * (a : ℝ) - 1 := by
    rw [Nat.cast_sub ha.1]; push_cast; ring
  have hb1 : 2 * ((b - 1 : ℕ) : ℝ) + 1 = 2 * (b : ℝ) - 1 := by
    rw [Nat.cast_sub hb.1]; push_cast; ring
  rw [← ha1, ← hb1] at habR
  have heq := hinjR (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) habR
  omega

private lemma injOn_U_roots_complex (n : ℕ) :
    Set.InjOn
      (fun k : ℕ ↦ (Real.cos ((k : ℝ) * Real.pi / ((n : ℝ) + 1)) : ℂ))
      (Finset.Icc 1 n) := by
  have hinjR : Set.InjOn
      (fun j : ℕ ↦ Real.cos (((j : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)))
      (Finset.range n) :=
    (Finset.range n).nodup_map_iff_injOn.mp (roots_U_real_nodup n)
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
  have habR : Real.cos ((a : ℝ) * Real.pi / ((n : ℝ) + 1)) =
      Real.cos ((b : ℝ) * Real.pi / ((n : ℝ) + 1)) :=
    Complex.ofReal_injective hab
  have ha1 : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by
    rw [Nat.cast_sub ha.1]; push_cast; ring
  have hb1 : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by
    rw [Nat.cast_sub hb.1]; push_cast; ring
  rw [← ha1, ← hb1] at habR
  have heq := hinjR (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) habR
  omega

/-- Every real root of $T_n$ ($n \ge 1$) is simple. -/
theorem T_rootMultiplicity_eq_one_of_isRoot {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : (T ℝ (n : ℤ)).IsRoot x) : (T ℝ (n : ℤ)).rootMultiplicity x = 1 := by
  have hc : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  have hinj : Set.InjOn
      (fun k : ℕ ↦ Real.cos ((2 * (k : ℝ) - 1) * Real.pi / (2 * (n : ℝ))))
      (Finset.Icc 1 n) := fun a ha b hb hab ↦
    injOn_T_roots_complex n ha hb (congrArg ((↑) : ℝ → ℂ) hab)
  exact (simple_root_of_eq_C_mul_prod hc hinj (T_eq_prod_roots hn) hx).1

/-- Every complex root of $T_n$ ($n \ge 1$) is simple. -/
theorem T_complex_rootMultiplicity_eq_one_of_isRoot {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : (T ℂ (n : ℤ)).IsRoot z) : (T ℂ (n : ℤ)).rootMultiplicity z = 1 :=
  (simple_root_of_eq_C_mul_prod (pow_ne_zero _ two_ne_zero)
    (injOn_T_roots_complex n) (T_complex_eq_prod_roots hn) hz).1

/-- The derivative $T_n'$ is nonzero at every complex root of $T_n$ ($n \ge 1$). -/
theorem derivative_T_complex_eval_ne_zero_of_isRoot {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : (T ℂ (n : ℤ)).IsRoot z) : (Polynomial.derivative (T ℂ (n : ℤ))).eval z ≠ 0 :=
  (simple_root_of_eq_C_mul_prod (pow_ne_zero _ two_ne_zero)
    (injOn_T_roots_complex n) (T_complex_eq_prod_roots hn) hz).2

/-- Every real root of $U_n$ is simple. -/
theorem U_rootMultiplicity_eq_one_of_isRoot (n : ℕ) {x : ℝ}
    (hx : (U ℝ (n : ℤ)).IsRoot x) : (U ℝ (n : ℤ)).rootMultiplicity x = 1 := by
  have hc : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hinj : Set.InjOn
      (fun k : ℕ ↦ Real.cos ((k : ℝ) * Real.pi / ((n : ℝ) + 1)))
      (Finset.Icc 1 n) := fun a ha b hb hab ↦
    injOn_U_roots_complex n ha hb (congrArg ((↑) : ℝ → ℂ) hab)
  exact (simple_root_of_eq_C_mul_prod hc hinj (U_eq_prod_roots n) hx).1

/-- Every complex root of $U_n$ is simple. -/
theorem U_complex_rootMultiplicity_eq_one_of_isRoot (n : ℕ) {z : ℂ}
    (hz : (U ℂ (n : ℤ)).IsRoot z) : (U ℂ (n : ℤ)).rootMultiplicity z = 1 :=
  (simple_root_of_eq_C_mul_prod (pow_ne_zero _ two_ne_zero)
    (injOn_U_roots_complex n) (U_complex_eq_prod_roots n) hz).1

/-- The derivative $U_n'$ is nonzero at every complex root of $U_n$. -/
theorem derivative_U_complex_eval_ne_zero_of_isRoot (n : ℕ) {z : ℂ}
    (hz : (U ℂ (n : ℤ)).IsRoot z) : (Polynomial.derivative (U ℂ (n : ℤ))).eval z ≠ 0 :=
  (simple_root_of_eq_C_mul_prod (pow_ne_zero _ two_ne_zero)
    (injOn_U_roots_complex n) (U_complex_eq_prod_roots n) hz).2

/-! ### Free Transfer Matrix Powers (`lem:poermatrix`) -/

/-- Free one-step transfer matrix $\Phi_0(E) = \begin{pmatrix} E & -1 \\ 1 & 0 \end{pmatrix}$. -/
def freeStepMat (E : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  stepTransfer (fun _ ↦ 0) E 0

/-- Definitional equality for `freeStepMat`. -/
lemma freeStepMat_def (E : ℂ) : freeStepMat E = stepTransfer (fun _ ↦ 0) E 0 := by rfl

/-- Explicit $2 \times 2$ matrix entries of `freeStepMat E`. -/
lemma freeStepMat_eq_matrix (E : ℂ) :
    freeStepMat E = Matrix.of ![![E, -1], ![1, 0]] := by
  rw [freeStepMat_def, stepTransfer_def]
  simp

/-- Cayley–Hamilton relation $\Phi_0(E)^2 = E\Phi_0(E) - I$. -/
lemma freeStepMat_sq (E : ℂ) : freeStepMat E ^ 2 = E • freeStepMat E - 1 := by
  rw [sq, freeStepMat_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, sub_eq_add_neg]

/-- Distinct-eigenvalue power formula (`eq:power`): for $\lambda_1 \ne 0$, $\lambda_1^2 \ne 1$,
$E = \lambda_1 + \lambda_1^{-1}$, and $n \ge 1$,
$\Phi_0(E)^n = \frac{\lambda_1^n - \lambda_1^{-n}}{\lambda_1 - \lambda_1^{-1}}\Phi_0(E) -
\frac{\lambda_1^{n-1} - \lambda_1^{-(n-1)}}{\lambda_1 - \lambda_1^{-1}} I$. -/
theorem freeStepMat_pow_distinct {lam E : ℂ} (hlam0 : lam ≠ 0) (hlam1 : lam ^ 2 ≠ 1)
    (hE : E = lam + lam⁻¹) {n : ℕ} (hn : 1 ≤ n) :
    freeStepMat E ^ n =
      ((lam ^ n - lam⁻¹ ^ n) / (lam - lam⁻¹)) • freeStepMat E -
        ((lam ^ (n - 1) - lam⁻¹ ^ (n - 1)) / (lam - lam⁻¹)) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hden : lam - lam⁻¹ ≠ 0 := by
    intro h0
    apply hlam1
    have hmul := congrArg (· * lam) h0
    simp only [sub_mul, inv_mul_cancel₀ hlam0, zero_mul] at hmul
    linear_combination hmul
  induction n, hn using Nat.le_induction with
  | base =>
    simp [hden]
  | succ k hk ih =>
    rw [pow_succ', ih, mul_sub]
    simp_rw [mul_smul_comm, mul_one]
    rw [← sq, freeStepMat_sq, hE]
    have hcoeff :
        ((lam ^ k - lam⁻¹ ^ k) / (lam - lam⁻¹)) * (lam + lam⁻¹) -
          (lam ^ (k - 1) - lam⁻¹ ^ (k - 1)) / (lam - lam⁻¹) =
          (lam ^ (k + 1) - lam⁻¹ ^ (k + 1)) / (lam - lam⁻¹) := by
      have hk1 : lam ^ k = lam ^ (k - 1) * lam := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      have hk2 : lam⁻¹ ^ k = lam⁻¹ ^ (k - 1) * lam⁻¹ := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      rw [pow_succ lam k, pow_succ lam⁻¹ k, hk1, hk2]
      field_simp [hlam0, hden]
      ring
    simp only [smul_sub, smul_smul, Nat.add_sub_cancel]
    rw [sub_sub, add_comm (((lam ^ k - lam⁻¹ ^ k) / (lam - lam⁻¹)) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)),
      ← sub_sub, ← sub_smul, hcoeff]

/-- Double-root power formula (`eq:power2`): for $s = \pm 1$, $E = 2s$, and $n \ge 1$,
$\Phi_0(E)^n = n s^{n-1} \Phi_0(E) - (n - 1) s^n I$. -/
theorem freeStepMat_pow_double {s E : ℂ} (hs : s = 1 ∨ s = -1) (hE : E = 2 * s)
    {n : ℕ} (hn : 1 ≤ n) :
    freeStepMat E ^ n =
      ((n : ℂ) * s ^ (n - 1)) • freeStepMat E -
        (((n - 1 : ℕ) : ℂ) * s ^ n) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [pow_succ', ih, mul_sub]
    simp_rw [mul_smul_comm, mul_one]
    rw [← sq, freeStepMat_sq, hE]
    have hkc : ((k : ℂ) * s ^ (k - 1)) * (2 * s) - ((k - 1 : ℕ) : ℂ) * s ^ k =
        ((k + 1 : ℕ) : ℂ) * s ^ k := by
      have hk1 : s ^ (k - 1) * s = s ^ k := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      have hcast : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
        rw [Nat.cast_sub hk]; simp
      rw [hcast]
      calc
        ((k : ℂ) * s ^ (k - 1)) * (2 * s) - ((k : ℂ) - 1) * s ^ k
            = 2 * (k : ℂ) * (s ^ (k - 1) * s) - ((k : ℂ) - 1) * s ^ k := by ring
        _ = 2 * (k : ℂ) * s ^ k - ((k : ℂ) - 1) * s ^ k := by rw [hk1]
        _ = ((k + 1 : ℕ) : ℂ) * s ^ k := by push_cast; ring
    have hpow : s ^ (k - 1) = s ^ (k + 1) := by
      calc
        s ^ (k - 1) = s ^ (k - 1) * s ^ 2 := by rw [hs2, mul_one]
        _ = s ^ (k - 1 + 2) := (pow_add s (k - 1) 2).symm
        _ = s ^ (k + 1) := by rw [show k - 1 + 2 = k + 1 by omega]
    simp only [smul_sub, smul_smul, Nat.add_sub_cancel]
    rw [← hpow]
    calc
      (((k : ℂ) * s ^ (k - 1)) * (2 * s)) • freeStepMat (2 * s) -
          ((k : ℂ) * s ^ (k - 1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (((k - 1 : ℕ) : ℂ) * s ^ k) • freeStepMat (2 * s)
          = (((k : ℂ) * s ^ (k - 1)) * (2 * s) - ((k - 1 : ℕ) : ℂ) * s ^ k) •
              freeStepMat (2 * s) -
              ((k : ℂ) * s ^ (k - 1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [sub_smul]; abel
      _ = (((k + 1 : ℕ) : ℂ) * s ^ k) • freeStepMat (2 * s) -
            ((k : ℂ) * s ^ (k - 1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hkc]

/-- Universal Chebyshev power formula $\Phi_0(E)^n = U_{n-1}(E/2)\Phi_0(E) - U_{n-2}(E/2)I$
for all $n \in \mathbb{N}$ and $E \in \mathbb{C}$. -/
theorem freeStepMat_pow_eq_U (n : ℕ) (E : ℂ) :
    freeStepMat E ^ n =
      (U ℂ ((n : ℤ) - 1)).eval (E / 2) • freeStepMat E -
        (U ℂ ((n : ℤ) - 2)).eval (E / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  induction n with
  | zero =>
    simp [U_neg_one, U_neg_two]
  | succ n ih =>
    rw [pow_succ', ih, mul_sub]
    simp_rw [mul_smul_comm, mul_one]
    rw [← sq, freeStepMat_sq]
    have hrec : (U ℂ ((n : ℤ) - 1)).eval (E / 2) * E - (U ℂ ((n : ℤ) - 2)).eval (E / 2) =
        (U ℂ (((n + 1 : ℕ) : ℤ) - 1)).eval (E / 2) := by
      have hu := congrArg (Polynomial.eval (E / 2)) (U_add_two ℂ ((n : ℤ) - 2))
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hu
      rw [show (n : ℤ) - 2 + 2 = ((n + 1 : ℕ) : ℤ) - 1 by omega,
        show (n : ℤ) - 2 + 1 = (n : ℤ) - 1 by omega,
        show (2 : ℂ) * (E / 2) = E by ring] at hu
      rw [hu]; ring
    have hsub : ((n + 1 : ℕ) : ℤ) - 2 = (n : ℤ) - 1 := by omega
    rw [hsub]
    simp only [smul_sub, smul_smul]
    calc
      ((U ℂ ((n : ℤ) - 1)).eval (E / 2) * E) • freeStepMat E -
          (U ℂ ((n : ℤ) - 1)).eval (E / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (U ℂ ((n : ℤ) - 2)).eval (E / 2) • freeStepMat E
          = ((U ℂ ((n : ℤ) - 1)).eval (E / 2) * E - (U ℂ ((n : ℤ) - 2)).eval (E / 2)) •
              freeStepMat E -
              (U ℂ ((n : ℤ) - 1)).eval (E / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [sub_smul]; abel
      _ = (U ℂ (((n + 1 : ℕ) : ℤ) - 1)).eval (E / 2) • freeStepMat E -
            (U ℂ ((n : ℤ) - 1)).eval (E / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [hrec]

/-- Trace formula `lem:poermatrix`: $\mathrm{tr}(\Phi_0(E)^n) = 2 T_n(E/2)$ for all
$n \in \mathbb{N}$ and $E \in \mathbb{C}$. -/
theorem trace_freeStepMat_pow (n : ℕ) (E : ℂ) :
    (freeStepMat E ^ n).trace = 2 * (T ℂ (n : ℤ)).eval (E / 2) := by
  rw [freeStepMat_pow_eq_U, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul]
  have htrM : (freeStepMat E).trace = E := by
    rw [freeStepMat_eq_matrix, Matrix.trace_fin_two]
    simp
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
    rw [Matrix.trace_fin_two]
    norm_num
  rw [htrM, htr1]
  have hT2 := congrArg (Polynomial.eval (E / 2)) (two_mul_T_eq_U_sub_U ℂ ((n : ℤ) - 2))
  have hU := congrArg (Polynomial.eval (E / 2)) (U_add_two ℂ ((n : ℤ) - 2))
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hT2 hU
  rw [show (n : ℤ) - 2 + 2 = (n : ℤ) by omega] at hT2
  rw [show (n : ℤ) - 2 + 2 = (n : ℤ) by omega, show (n : ℤ) - 2 + 1 = (n : ℤ) - 1 by omega,
    show (2 : ℂ) * (E / 2) = E by ring] at hU
  rw [hT2, hU]
  ring

/-! ### Main Representation Theorem (`thm:represent`) -/

/-- Projection trace identity (`eq:U`): for $L \ge 1$,
$\mathrm{tr}\bigl(\Phi_0(E)^{L-1} E_{11}\bigr) = U_{L-1}(E/2)$. -/
theorem free_mul_proj_trace {L : ℕ} (hL : 1 ≤ L) (E : ℂ) :
    (freeStepMat E ^ (L - 1) * Matrix.of ![![1, 0], ![0, 0]]).trace =
      (U ℂ ((L - 1 : ℕ) : ℤ)).eval (E / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 0]]
  have htrMP : (freeStepMat E * P).trace = E := by
    rw [freeStepMat_eq_matrix, Matrix.trace_fin_two]
    simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have htrP : P.trace = 1 := by
    rw [Matrix.trace_fin_two]
    simp [P]
  rw [freeStepMat_pow_eq_U (m + 1 - 1) E, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    htrMP, htrP, mul_one]
  have hu := congrArg (Polynomial.eval (E / 2)) (U_add_two ℂ (((m + 1 - 1 : ℕ) : ℤ) - 2))
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hu
  rw [show (((m + 1 - 1 : ℕ) : ℤ) - 2) + 2 = ((m + 1 - 1 : ℕ) : ℤ) by omega,
    show (((m + 1 - 1 : ℕ) : ℤ) - 2) + 1 = ((m + 1 - 1 : ℕ) : ℤ) - 1 by omega,
    show (2 : ℂ) * (E / 2) = E by ring] at hu
  rw [hu]
  ring

private lemma transferMat_sparse_interior {L : ℕ} (v E : ℂ) :
    ∀ k ≤ L - 1, transferMat (sparsePotentialFun L v) E (k : ℤ) = freeStepMat E ^ k := by
  intro k hk
  induction k with
  | zero => simp [transferMat_zero]
  | succ k ih =>
    have hk' : k ≤ L - 1 := by omega
    have hlt : k + 1 < L := by omega
    have hpot : sparsePotentialFun L v ((k : ℤ) + 1) = 0 := by
      simpa [Nat.cast_succ] using sparsePotentialFun_of_pos_lt (Nat.succ_pos k) hlt v
    have hstep : stepTransfer (sparsePotentialFun L v) E ((k : ℤ) + 1) = freeStepMat E := by
      rw [freeStepMat_def]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hpot]
    rw [Nat.cast_succ, transferMat_add_one, hstep, ih hk', pow_succ']

/-- Main Chebyshev representation theorem (`thm:represent`): for $L \ge 1$ and $v, E \in
\mathbb{C}$, $\Delta_L(E) = 2 T_L(E/2) - v U_{L-1}(E/2)$. -/
theorem discriminant_eq_chebyshev {L : ℕ} (hL : 1 ≤ L) (v E : ℂ) :
    discriminant L v E =
      2 * (T ℂ (L : ℤ)).eval (E / 2) - v * (U ℂ ((L - 1 : ℕ) : ℤ)).eval (E / 2) := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 0]]
  have hstepL : stepTransfer (sparsePotentialFun L v) E (L : ℤ) = freeStepMat E - v • P := by
    have hpot : sparsePotentialFun L v (L : ℤ) = v := by
      simpa using sparsePotentialFun_mul_period L v 1
    rw [freeStepMat_eq_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, hpot]
  have hsplit : (L : ℤ) = ((L - 1 : ℕ) : ℤ) + 1 := by omega
  have hmat : transferMat (sparsePotentialFun L v) E (L : ℤ) =
      (freeStepMat E - v • P) * freeStepMat E ^ (L - 1) := by
    rw [hsplit, transferMat_add_one, ← hsplit, hstepL,
      transferMat_sparse_interior v E (L - 1) le_rfl]
  rw [discriminant_def, hillDiscriminant_def, hmat, Matrix.trace_mul_comm, mul_sub, mul_smul_comm,
    ← pow_succ, show L - 1 + 1 = L by omega, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    trace_freeStepMat_pow, free_mul_proj_trace hL]

/-- Polynomial identity for the sparse discriminant (`thm:represent`): for $L \ge 1$,
$\Delta_L(X) = 2 T_L(X/2) - v U_{L-1}(X/2)$. -/
theorem discriminantPoly_eq_chebyshev {L : ℕ} (hL : 1 ≤ L) (v : ℂ) :
    discriminantPoly L v =
      2 * (T ℂ (L : ℤ)).comp (Polynomial.C (1 / 2 : ℂ) * Polynomial.X) -
        Polynomial.C v *
          (U ℂ ((L - 1 : ℕ) : ℤ)).comp (Polynomial.C (1 / 2 : ℂ) * Polynomial.X) := by
  refine Polynomial.funext fun E ↦ ?_
  simp only [eval_discriminantPoly, discriminant_eq_chebyshev hL, eval_sub, eval_mul, eval_ofNat,
    eval_C, eval_comp, eval_X]
  have he : (1 / 2 : ℂ) * E = E / 2 := by ring
  rw [he]

/-- Free-Laplacian discriminant ($v = 0$): $\Delta_L(E) = 2 T_L(E/2)$ for $L \ge 1$. -/
theorem discriminant_zero_eq_two_mul_T {L : ℕ} (hL : 1 ≤ L) (E : ℂ) :
    discriminant L 0 E = 2 * (T ℂ (L : ℤ)).eval (E / 2) := by
  rw [discriminant_eq_chebyshev hL, zero_mul, sub_zero]

/-! ### Roots $\alpha_j$, $\beta_k$, and Band-Edge Values (`cor:zeros`) -/

/-- Root $\alpha_j = 2\cos\frac{(2j-1)\pi}{2L}$ of $T_L(E/2)$ ($1 \le j \le L$). -/
def alphaRoot (L j : ℕ) : ℝ :=
  2 * Real.cos ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ)))

/-- Definitional equality for `alphaRoot`. -/
lemma alphaRoot_def (L j : ℕ) :
    alphaRoot L j = 2 * Real.cos ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))) := by rfl

/-- Root $\beta_k = 2\cos\frac{k\pi}{L}$ of $U_{L-1}(E/2)$ ($1 \le k < L$). -/
def betaRoot (L k : ℕ) : ℝ :=
  2 * Real.cos ((k : ℝ) * Real.pi / (L : ℝ))

/-- Definitional equality for `betaRoot`. -/
lemma betaRoot_def (L k : ℕ) :
    betaRoot L k = 2 * Real.cos ((k : ℝ) * Real.pi / (L : ℝ)) := by rfl

/-- Each $\alpha_j$ ($1 \le j \le L$) lies strictly in $(-2, 2)$. -/
theorem alphaRoot_mem_Ioo {L j : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L) :
    alphaRoot L j ∈ Set.Ioo (-2 : ℝ) 2 := by
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hnum : 0 < 2 * (j : ℝ) - 1 := by linarith
  have hpos : 0 < (2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ)) := by positivity
  have hlt : (2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ)) < Real.pi := by
    have hjL' : (j : ℝ) ≤ (L : ℝ) := by exact_mod_cast hjL
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hcos : Real.cos ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))) ∈ Set.Ioo (-1 : ℝ) 1 := by
    constructor
    · rw [← Real.cos_pi]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hpos.le le_rfl hlt
    · have hlt1 : Real.cos ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))) < Real.cos 0 :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hlt.le hpos
      rwa [Real.cos_zero] at hlt1
  rw [alphaRoot_def]
  constructor <;> linarith [hcos.1, hcos.2]

/-- Each $\beta_k$ ($1 \le k < L$) lies strictly in $(-2, 2)$. -/
theorem betaRoot_mem_Ioo {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L) :
    betaRoot L k ∈ Set.Ioo (-2 : ℝ) 2 := by
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkL' : (k : ℝ) < (L : ℝ) := by exact_mod_cast hkL
  have hpos : 0 < (k : ℝ) * Real.pi / (L : ℝ) := by positivity
  have hlt : (k : ℝ) * Real.pi / (L : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hL]
    nlinarith [Real.pi_pos]
  have hcos : Real.cos ((k : ℝ) * Real.pi / (L : ℝ)) ∈ Set.Ioo (-1 : ℝ) 1 := by
    constructor
    · rw [← Real.cos_pi]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hpos.le le_rfl hlt
    · have hlt1 : Real.cos ((k : ℝ) * Real.pi / (L : ℝ)) < Real.cos 0 :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hlt.le hpos
      rwa [Real.cos_zero] at hlt1
  rw [betaRoot_def]
  constructor <;> linarith [hcos.1, hcos.2]

/-- Real root property $T_L(\alpha_j/2) = 0$ for $1 \le j \le L$. -/
theorem T_eval_half_alphaRoot {L j : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L) :
    (T ℝ (L : ℤ)).eval (alphaRoot L j / 2) = 0 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [alphaRoot_def, mul_div_cancel_left₀ _ two_ne_zero, T_real_cos_eq]
  have harg : (L : ℝ) * ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))) =
      ((2 * (j : ℝ) - 1) * Real.pi) / 2 := by
    field_simp [hL]
  rw [harg, show (2 * (j : ℝ) - 1) * Real.pi / 2 =
      ((j - 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 by
    rw [Nat.cast_sub hj]; push_cast; ring]
  rw [Real.cos_add, Real.cos_pi_div_two, mul_zero, zero_sub, Real.sin_nat_mul_pi, zero_mul,
    neg_zero]

/-- Complex root property $T_L(\alpha_j/2) = 0$ for $1 \le j \le L$. -/
theorem T_complex_eval_half_alphaRoot {L j : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L) :
    (T ℂ (L : ℤ)).eval ((alphaRoot L j : ℂ) / 2) = 0 := by
  rw [show (alphaRoot L j : ℂ) / 2 = ((alphaRoot L j / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← complex_ofReal_eval_T, T_eval_half_alphaRoot hj hjL, Complex.ofReal_zero]

/-- Real root property $U_{L-1}(\beta_k/2) = 0$ for $1 \le k < L$. -/
theorem U_eval_half_betaRoot {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L) :
    (U ℝ ((L - 1 : ℕ) : ℤ)).eval (betaRoot L k / 2) = 0 := by
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkL' : (k : ℝ) < (L : ℝ) := by exact_mod_cast hkL
  have hpos : 0 < (k : ℝ) * Real.pi / (L : ℝ) := by positivity
  have hlt : (k : ℝ) * Real.pi / (L : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hL]
    nlinarith [Real.pi_pos]
  have hsin : Real.sin ((k : ℝ) * Real.pi / (L : ℝ)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
  rw [betaRoot_def, mul_div_cancel_left₀ _ two_ne_zero, U_real_cos_eq_div _ hsin]
  have harg : (((L - 1 : ℕ) : ℝ) + 1) * ((k : ℝ) * Real.pi / (L : ℝ)) =
      (k : ℝ) * Real.pi := by
    rw [Nat.cast_sub (by omega : 1 ≤ L)]
    push_cast
    field_simp [hL.ne']
    ring
  rw [harg, Real.sin_nat_mul_pi, zero_div]

/-- Complex root property $U_{L-1}(\beta_k/2) = 0$ for $1 \le k < L$. -/
theorem U_complex_eval_half_betaRoot {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L) :
    (U ℂ ((L - 1 : ℕ) : ℤ)).eval ((betaRoot L k : ℂ) / 2) = 0 := by
  rw [show (betaRoot L k : ℂ) / 2 = ((betaRoot L k / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← complex_ofReal_eval_U, U_eval_half_betaRoot hk hkL, Complex.ofReal_zero]

/-- Chebyshev value $T_L(\beta_k/2) = (-1)^k$ for $1 \le k < L$. -/
theorem T_complex_eval_half_betaRoot {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L) :
    (T ℂ (L : ℤ)).eval ((betaRoot L k : ℂ) / 2) = (-1 : ℂ) ^ k := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hR : (T ℝ (L : ℤ)).eval (betaRoot L k / 2) = (-1 : ℝ) ^ k := by
    rw [betaRoot_def, mul_div_cancel_left₀ _ two_ne_zero, T_real_cos_eq]
    have harg : (L : ℝ) * ((k : ℝ) * Real.pi / (L : ℝ)) = (k : ℝ) * Real.pi := by
      field_simp [hL]
    rw [harg, Real.cos_nat_mul_pi]
  rw [show (betaRoot L k : ℂ) / 2 = ((betaRoot L k / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← complex_ofReal_eval_T, hR]
  push_cast
  rfl

/-- `cor:zeros` value at $\beta_k$: $\Delta_L(\beta_k) = 2(-1)^k$ for $1 \le k < L$. -/
theorem discriminant_betaRoot {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L) (v : ℂ) :
    discriminant L v (betaRoot L k) = 2 * (-1 : ℂ) ^ k := by
  rw [discriminant_eq_chebyshev (by omega : 1 ≤ L), T_complex_eval_half_betaRoot hk hkL,
    U_complex_eval_half_betaRoot hk hkL, mul_zero, sub_zero]

/-- `cor:zeros` containment in $[-2, 2]$: for $1 \le k < L$, $\Delta_L(\beta_k) \in [-2, 2]$. -/
theorem discriminant_betaRoot_mem_Icc {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L) (v : ℂ) :
    ∃ x ∈ Set.Icc (-2 : ℝ) 2, discriminant L v (betaRoot L k) = (x : ℂ) := by
  refine ⟨2 * (-1 : ℝ) ^ k, ?_, ?_⟩
  · rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> constructor <;> norm_num
  · rw [discriminant_betaRoot hk hkL v]
    push_cast
    rfl

/-- Band-edge value at $E = 2$: $\Delta_L(2) = 2 - Lv$ for $L \ge 1$. -/
theorem discriminant_two_eq {L : ℕ} (hL : 1 ≤ L) (v : ℂ) :
    discriminant L v 2 = 2 - (L : ℂ) * v := by
  rw [discriminant_eq_chebyshev hL, show (2 : ℂ) / 2 = 1 by norm_num, T_eval_one, U_eval_one,
    Nat.cast_sub hL]
  push_cast
  ring

/-- Band-edge value at $E = -2$: $\Delta_L(-2) = (-1)^L (2 + Lv)$ for $L \ge 1$. -/
theorem discriminant_neg_two_eq {L : ℕ} (hL : 1 ≤ L) (v : ℂ) :
    discriminant L v (-2) = (-1 : ℂ) ^ L * (2 + (L : ℂ) * v) := by
  rw [discriminant_eq_chebyshev hL, show (-2 : ℂ) / 2 = -1 by norm_num, T_eval_neg_one,
    U_eval_neg_one, Int.cast_negOnePow_natCast, Int.cast_negOnePow_natCast, Nat.cast_sub hL]
  have hpow : ((-1 : ℂ) ^ (L - 1)) = -((-1 : ℂ) ^ L) := by
    have h1 : L = (L - 1) + 1 := by omega
    conv_rhs => rw [h1, pow_succ]
    ring
  push_cast
  rw [hpow]
  ring

/-- Band-edge characterization at $E = 2$ (`cor:zeros`): $\Delta_L(2) \in [-2, 2]$ iff
$v \in \mathbb{R}$ and $0 \le v \le 4/L$. -/
theorem discriminant_two_mem_Icc_iff {L : ℕ} (hL : 1 ≤ L) (v : ℂ) :
    (∃ x ∈ Set.Icc (-2 : ℝ) 2, discriminant L v 2 = (x : ℂ)) ↔
      v.im = 0 ∧ v.re ∈ Set.Icc (0 : ℝ) (4 / (L : ℝ)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [discriminant_two_eq hL]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, hx⟩
    have him := congrArg Complex.im hx
    have hre := congrArg Complex.re hx
    simp only [Complex.sub_im, Complex.im_ofNat, Complex.mul_im, Complex.natCast_re,
      Complex.natCast_im, zero_mul, add_zero, zero_sub, neg_eq_zero, Complex.ofReal_im,
      Complex.sub_re, Complex.re_ofNat, Complex.mul_re, sub_zero, Complex.ofReal_re] at him hre
    have hvim : v.im = 0 := (mul_eq_zero.mp him).resolve_left hLpos.ne'
    have hmul0 : 0 ≤ (L : ℝ) * v.re := by linarith
    have hmul4 : (L : ℝ) * v.re ≤ 4 := by linarith
    refine ⟨hvim, nonneg_of_mul_nonneg_right hmul0 hLpos, ?_⟩
    exact (le_div_iff₀ hLpos).mpr (by linarith)
  · rintro ⟨hvim, hvre0, hvre4⟩
    refine ⟨2 - (L : ℝ) * v.re, ?_, ?_⟩
    · have hmul : (L : ℝ) * v.re ≤ 4 := by
        rw [mul_comm]
        exact (le_div_iff₀ hLpos).mp hvre4
      have hnonneg : 0 ≤ (L : ℝ) * v.re := mul_nonneg hLpos.le hvre0
      constructor <;> linarith
    · apply Complex.ext <;> simp [hvim]

/-- Band-edge characterization at $E = -2$ (`cor:zeros`): $\Delta_L(-2) \in [-2, 2]$ iff
$v \in \mathbb{R}$ and $-4/L \le v \le 0$. -/
theorem discriminant_neg_two_mem_Icc_iff {L : ℕ} (hL : 1 ≤ L) (v : ℂ) :
    (∃ x ∈ Set.Icc (-2 : ℝ) 2, discriminant L v (-2) = (x : ℂ)) ↔
      v.im = 0 ∧ v.re ∈ Set.Icc (-4 / (L : ℝ)) 0 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [discriminant_neg_two_eq hL]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, hx⟩
    let y : ℝ := (-1 : ℝ) ^ L * x
    have hy : (y : ℂ) = 2 + (L : ℂ) * v := by
      have hmul := congrArg ((-1 : ℂ) ^ L * ·) hx
      have hsq : (-1 : ℂ) ^ L * (-1 : ℂ) ^ L = 1 := by
        rw [← mul_pow]; norm_num
      rw [← mul_assoc, hsq, one_mul] at hmul
      simpa [y] using hmul.symm
    have him := congrArg Complex.im hy
    have hre := congrArg Complex.re hy
    simp only [Complex.ofReal_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im,
      Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero, zero_add, Complex.ofReal_re,
      Complex.add_re, Complex.re_ofNat, Complex.mul_re, sub_zero] at him hre
    have hvim : v.im = 0 := (mul_eq_zero.mp him.symm).resolve_left hLpos.ne'
    have hy_bnd : y ∈ Set.Icc (-2 : ℝ) 2 := by
      rcases neg_one_pow_eq_or ℝ L with h | h <;> simp only [y, h] <;> constructor <;> linarith
    refine ⟨hvim, (div_le_iff₀ hLpos).mpr (by linarith [hy_bnd.1]), ?_⟩
    by_contra! hvre_pos
    have hmul_pos : 0 < (L : ℝ) * v.re := mul_pos hLpos hvre_pos
    linarith [hy_bnd.2]
  · rintro ⟨hvim, hvre_lo, hvre_hi⟩
    refine ⟨(-1 : ℝ) ^ L * (2 + (L : ℝ) * v.re), ?_, ?_⟩
    · have hmul_lo : -4 ≤ (L : ℝ) * v.re := by
        rw [mul_comm]
        exact (div_le_iff₀ hLpos).mp hvre_lo
      have hmul_hi : (L : ℝ) * v.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hLpos.le hvre_hi
      rcases neg_one_pow_eq_or ℝ L with h | h <;> rw [h] <;> constructor <;> linarith
    · apply Complex.ext
      · rcases neg_one_pow_eq_or ℝ L with h | h
        · have hC : (-1 : ℂ) ^ L = 1 := by exact_mod_cast h
          simp [h, hC]
        · have hC : (-1 : ℂ) ^ L = -1 := by exact_mod_cast h
          simp [h, hC]
      · rcases neg_one_pow_eq_or ℝ L with h | h
        · have hC : (-1 : ℂ) ^ L = 1 := by exact_mod_cast h
          simp [hC, hvim]
        · have hC : (-1 : ℂ) ^ L = -1 := by exact_mod_cast h
          simp [hC, hvim]

/-- Non-real coupling excludes $\pm 2$ from $\Delta_L^{-1}([-2, 2])$ (`cor:zeros`). -/
theorem discriminant_pm_two_notMem_Icc_of_im_ne_zero {L : ℕ} (hL : 1 ≤ L)
    {v : ℂ} (hv : v.im ≠ 0) :
    (¬ ∃ x ∈ Set.Icc (-2 : ℝ) 2, discriminant L v 2 = (x : ℂ)) ∧
      (¬ ∃ x ∈ Set.Icc (-2 : ℝ) 2, discriminant L v (-2) = (x : ℂ)) :=
  ⟨fun h ↦ hv ((discriminant_two_mem_Icc_iff hL v).mp h).1,
   fun h ↦ hv ((discriminant_neg_two_mem_Icc_iff hL v).mp h).1⟩

/-- Every $\beta_k = 2\cos\frac{k\pi}{L}$ ($1 \le k < L$) belongs to $\sigma(H)$ (`cor:zeros`). -/
theorem betaRoot_mem_spectrum_sparseSchrodinger {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L) (v : ℂ) :
    (betaRoot L k : ℂ) ∈ spectrum ℂ (sparseSchrodinger L v) :=
  (mem_spectrum_sparseSchrodinger_iff (by omega : 1 ≤ L) v _).mpr
    (discriminant_betaRoot_mem_Icc hk hkL v)

/-- Spectral band-edge characterization at $E = 2$ (`cor:zeros`):
$2 \in \sigma(H)$ if and only if $v \in \mathbb{R}$ and $0 \le v \le 4/L$. -/
theorem two_mem_spectrum_sparseSchrodinger_iff {L : ℕ} (hL : 1 ≤ L) (v : ℂ) :
    (2 : ℂ) ∈ spectrum ℂ (sparseSchrodinger L v) ↔
      v.im = 0 ∧ v.re ∈ Set.Icc (0 : ℝ) (4 / (L : ℝ)) := by
  rw [mem_spectrum_sparseSchrodinger_iff hL, discriminant_two_mem_Icc_iff hL]

/-- Spectral band-edge characterization at $E = -2$ (`cor:zeros`):
$-2 \in \sigma(H)$ if and only if $v \in \mathbb{R}$ and $-4/L \le v \le 0$. -/
theorem neg_two_mem_spectrum_sparseSchrodinger_iff {L : ℕ} (hL : 1 ≤ L) (v : ℂ) :
    (-2 : ℂ) ∈ spectrum ℂ (sparseSchrodinger L v) ↔
      v.im = 0 ∧ v.re ∈ Set.Icc (-4 / (L : ℝ)) 0 := by
  rw [mem_spectrum_sparseSchrodinger_iff hL, discriminant_neg_two_mem_Icc_iff hL]

/-- Non-real coupling excludes $\pm 2$ from $\sigma(H)$ (`cor:zeros`). -/
theorem pm_two_notMem_spectrum_of_im_ne_zero {L : ℕ} (hL : 1 ≤ L) {v : ℂ} (hv : v.im ≠ 0) :
    (2 : ℂ) ∉ spectrum ℂ (sparseSchrodinger L v) ∧
      (-2 : ℂ) ∉ spectrum ℂ (sparseSchrodinger L v) := by
  rw [mem_spectrum_sparseSchrodinger_iff hL, mem_spectrum_sparseSchrodinger_iff hL]
  exact discriminant_pm_two_notMem_Icc_of_im_ne_zero hL hv

/-! ### Oscillation Integral (`rem:osc`) — Counterexamples and Repair -/

private lemma integral_U_half_Icc (m : ℕ) :
    ∫ E in (-2 : ℝ)..2, (U ℝ (m : ℤ)).eval (E / 2) =
      if Even (m + 1) then 0 else 4 / ((m : ℝ) + 1) := by
  let F : ℝ → ℝ := fun E ↦ (2 / ((m : ℝ) + 1)) * (T ℝ ((m + 1 : ℕ) : ℤ)).eval (E / 2)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hderiv : ∀ E ∈ Set.uIcc (-2 : ℝ) 2,
      HasDerivAt F ((U ℝ (m : ℤ)).eval (E / 2)) E := by
    intro E _
    have hE : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) E := by
      simpa using (hasDerivAt_id E).div_const (2 : ℝ)
    have hT := (Polynomial.hasDerivAt (T ℝ ((m + 1 : ℕ) : ℤ)) (E / 2)).comp E hE
    have hconst : HasDerivAt F
        ((2 / ((m : ℝ) + 1)) *
          ((Polynomial.derivative (T ℝ ((m + 1 : ℕ) : ℤ))).eval (E / 2) * (1 / 2))) E := by
      simpa [F, Function.comp_def] using hT.const_mul (2 / ((m : ℝ) + 1))
    convert hconst using 1
    rw [derivative_T_nat ℝ (by omega : 1 ≤ m + 1)]
    simp only [Nat.add_sub_cancel, eval_mul, eval_add, eval_natCast, eval_one,
      Nat.cast_add, Nat.cast_one]
    field_simp [hm1]
  have hint : IntervalIntegrable (fun E : ℝ ↦ (U ℝ (m : ℤ)).eval (E / 2))
      MeasureTheory.volume (-2) 2 := by
    have hcont : Continuous (fun E : ℝ ↦ (U ℝ (m : ℤ)).eval (E / 2)) :=
      (U ℝ (m : ℤ)).continuous.comp (continuous_id.div_const 2)
    exact hcont.intervalIntegrable (-2) 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, show (2 : ℝ) / 2 = 1 by norm_num, show (-2 : ℝ) / 2 = -1 by norm_num,
    T_eval_one, T_eval_neg_one, Int.cast_negOnePow_natCast]
  by_cases hev : Even (m + 1)
  · simp [hev, hev.neg_one_pow]
  · simp [hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow]
    ring

private lemma integral_two_mul_T_half_Icc {L : ℕ} (hL : 1 ≤ L) :
    ∫ E in (-2 : ℝ)..2, 2 * (T ℝ (L : ℤ)).eval (E / 2) =
      if Even L then -8 / ((L : ℝ) ^ 2 - 1) else 0 := by
  by_cases hL1 : L = 1
  · subst hL1
    have hid : ∀ E : ℝ, 2 * (T ℝ (1 : ℤ)).eval (E / 2) = E := fun E ↦ by simp; ring
    simp only [Nat.cast_one]
    rw [intervalIntegral.integral_congr (fun E _ ↦ hid E), integral_id]
    norm_num
  · have hL2 : 2 ≤ L := by omega
    have heq : ∀ E : ℝ, 2 * (T ℝ (L : ℤ)).eval (E / 2) =
        (U ℝ (L : ℤ)).eval (E / 2) - (U ℝ ((L - 2 : ℕ) : ℤ)).eval (E / 2) := by
      intro E
      have h := congrArg (Polynomial.eval (E / 2)) (two_mul_T_eq_U_sub_U_nat ℝ hL2)
      simpa using h
    have hi1 : IntervalIntegrable (fun E : ℝ ↦ (U ℝ (L : ℤ)).eval (E / 2))
        MeasureTheory.volume (-2) 2 :=
      ((U ℝ (L : ℤ)).continuous.comp (continuous_id.div_const 2)).intervalIntegrable (-2) 2
    have hi2 : IntervalIntegrable (fun E : ℝ ↦ (U ℝ ((L - 2 : ℕ) : ℤ)).eval (E / 2))
        MeasureTheory.volume (-2) 2 :=
      ((U ℝ ((L - 2 : ℕ) : ℤ)).continuous.comp
        (continuous_id.div_const 2)).intervalIntegrable (-2) 2
    rw [intervalIntegral.integral_congr (fun E _ ↦ heq E), intervalIntegral.integral_sub hi1 hi2,
      integral_U_half_Icc L, integral_U_half_Icc (L - 2)]
    have hLsub : L - 2 + 1 = L - 1 := by omega
    rw [hLsub]
    by_cases hev : Even L
    · have hodd1 : ¬ Even (L + 1) := by
        rw [Nat.even_add_one]; exact not_not.mpr hev
      have hodd2 : ¬ Even (L - 1) := by
        have h : L = (L - 1) + 1 := by omega
        rw [h, Nat.even_add_one] at hev
        exact hev
      simp only [hev, hodd1, hodd2, ↓reduceIte]
      rw [Nat.cast_sub (by omega : 2 ≤ L)]
      push_cast
      have hL2R : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
      have hp1 : (L : ℝ) + 1 ≠ 0 := by positivity
      have hm1 : (L : ℝ) - 1 ≠ 0 := by linarith
      have hsq : (L : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      rw [show (L : ℝ) - 2 + 1 = (L : ℝ) - 1 by ring]
      field_simp [hp1, hm1, hsq]
      ring
    · have hev1 : Even (L + 1) := Nat.even_add_one.mpr hev
      have hev2 : Even (L - 1) := by
        have h : L = (L - 1) + 1 := by omega
        rw [h, Nat.even_add_one] at hev
        exact not_not.mp hev
      simp [hev, hev1, hev2]

/-- Repaired oscillation integral (`rem:osc`): for $L \ge 1$ and $v \in \mathbb{C}$,
$\int_{-2}^2 \Delta_L(E)\,dE = -8/(L^2 - 1)$ if $L$ is even and $-4v/L$ if $L$ is odd. -/
theorem integral_discriminant_Icc {L : ℕ} (hL : 1 ≤ L) (v : ℂ) :
    ∫ E in (-2 : ℝ)..2, discriminant L v (E : ℂ) =
      if Even L then -8 / ((L : ℂ) ^ 2 - 1) else -4 * v / (L : ℂ) := by
  have heq : ∀ E : ℝ, discriminant L v (E : ℂ) =
      ((2 * (T ℝ (L : ℤ)).eval (E / 2) : ℝ) : ℂ) -
        v * ((U ℝ ((L - 1 : ℕ) : ℤ)).eval (E / 2) : ℝ) := by
    intro E
    rw [discriminant_eq_chebyshev hL]
    have hT : (T ℂ (L : ℤ)).eval ((E : ℂ) / 2) = (((T ℝ (L : ℤ)).eval (E / 2) : ℝ) : ℂ) := by
      rw [show (E : ℂ) / 2 = ((E / 2 : ℝ) : ℂ) by push_cast; rfl, ← complex_ofReal_eval_T]
    have hU : (U ℂ ((L - 1 : ℕ) : ℤ)).eval ((E : ℂ) / 2) =
        (((U ℝ ((L - 1 : ℕ) : ℤ)).eval (E / 2) : ℝ) : ℂ) := by
      rw [show (E : ℂ) / 2 = ((E / 2 : ℝ) : ℂ) by push_cast; rfl, ← complex_ofReal_eval_U]
    rw [hT, hU]
    push_cast
    ring
  have hiT : IntervalIntegrable (fun E : ℝ ↦ ((2 * (T ℝ (L : ℤ)).eval (E / 2) : ℝ) : ℂ))
      MeasureTheory.volume (-2) 2 :=
    (Complex.continuous_ofReal.comp (continuous_const.mul
      ((T ℝ (L : ℤ)).continuous.comp (continuous_id.div_const 2)))).intervalIntegrable (-2) 2
  have hiU : IntervalIntegrable
      (fun E : ℝ ↦ v * (((U ℝ ((L - 1 : ℕ) : ℤ)).eval (E / 2) : ℝ) : ℂ))
      MeasureTheory.volume (-2) 2 :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      ((U ℝ ((L - 1 : ℕ) : ℤ)).continuous.comp
        (continuous_id.div_const 2)))).intervalIntegrable (-2) 2
  have hiU_real : ∫ E in (-2 : ℝ)..2, v * (((U ℝ ((L - 1 : ℕ) : ℤ)).eval (E / 2) : ℝ) : ℂ) =
      v * ((∫ E in (-2 : ℝ)..2, (U ℝ ((L - 1 : ℕ) : ℤ)).eval (E / 2) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rw [intervalIntegral.integral_congr (fun E _ ↦ heq E), intervalIntegral.integral_sub hiT hiU,
    intervalIntegral.integral_ofReal, hiU_real, integral_two_mul_T_half_Icc hL,
    integral_U_half_Icc (L - 1), show L - 1 + 1 = L by omega, Nat.cast_sub hL]
  by_cases hev : Even L
  · simp [hev]
  · simp [hev]
    ring

/-- Odd-$L$ disproof of the literal formula in `rem:osc` at $L = 1, v = 1$:
$\int_{-2}^2 \Delta_1(E)\,dE = -4 \ne -2$. -/
theorem discriminant_integral_literal_odd_false :
    ∫ E in (-2 : ℝ)..2, discriminant 1 1 (E : ℂ) ≠ -2 * (1 : ℂ) / 1 := by
  rw [integral_discriminant_Icc (by omega : 1 ≤ 1)]
  have hodd : ¬ Even (1 : ℕ) := by decide
  simp only [hodd, ↓reduceIte, Nat.cast_one, div_one, mul_one]
  norm_num

/-- Even-$L$ disproof of the literal formula in `rem:osc` at $L = 2, v = 0$:
$\int_{-2}^2 \Delta_2(E)\,dE = -8/3 \ne -4/3$. -/
theorem discriminant_integral_literal_even_false :
    ∫ E in (-2 : ℝ)..2, discriminant 2 0 (E : ℂ) ≠ -4 / ((2 : ℂ) ^ 2 - 1) := by
  rw [integral_discriminant_Icc (by omega : 1 ≤ 2)]
  have hev : Even (2 : ℕ) := by decide
  simp only [hev, ↓reduceIte, Nat.cast_ofNat]
  norm_num

/-- Asymptotic vanishing $\lim_{L \to \infty} \int_{-2}^2 \Delta_L(E)\,dE = 0$. -/
theorem tendsto_integral_discriminant (v : ℂ) :
    Tendsto (fun L : ℕ ↦ ∫ E in (-2 : ℝ)..2, discriminant L v (E : ℂ)) atTop (𝓝 0) := by
  have ht1 : Tendsto (fun L : ℕ ↦ (8 : ℝ) / ((L : ℝ) ^ 2 - 1)) atTop (𝓝 0) := by
    have hden : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ 2 - 1) atTop atTop :=
      Filter.Tendsto.atTop_add
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
        tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hden
  have ht2 : Tendsto (fun L : ℕ ↦ 4 * ‖v‖ / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp ht1 ε hε
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp ht2 ε hε
  refine ⟨max 2 (max N1 N2), fun L hL ↦ ?_⟩
  have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hL
  have hL1 : 1 ≤ L := by omega
  have hLN1 : N1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLN2 : N2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  rw [dist_zero_right, integral_discriminant_Icc hL1]
  by_cases hev : Even L
  · simp only [hev, ↓reduceIte, norm_div, norm_neg, Complex.norm_ofNat]
    have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 - 1 := by
      have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
      nlinarith
    have hnorm : ‖((L : ℂ) ^ 2 - 1)‖ = (L : ℝ) ^ 2 - 1 := by
      have heq : (L : ℂ) ^ 2 - 1 = (((L : ℝ) ^ 2 - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [heq, Complex.norm_real, Real.norm_of_nonneg hLpos.le]
    rw [hnorm]
    have hdist : dist ((8 : ℝ) / ((L : ℝ) ^ 2 - 1)) 0 < ε := hN1 L hLN1
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (by norm_num) hLpos)] at hdist
    exact hdist
  · simp only [hev, ↓reduceIte, norm_div, norm_mul, norm_neg, Complex.norm_ofNat,
      Complex.norm_natCast]
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
    have hdist : dist (4 * ‖v‖ / (L : ℝ)) 0 < ε := hN2 L hLN2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by positivity) hLpos.le)] at hdist
    exact hdist

/-! ### Parseval Weighted $L^2$ Identity (`thm:Parseval`) -/

private lemma integral_Icc_two_scale (g : ℝ → ℝ) :
    ∫ E in (-2 : ℝ)..2, g E = 2 * ∫ x in (-1 : ℝ)..1, g (2 * x) := by
  have hsub := intervalIntegral.integral_comp_mul_left g (two_ne_zero : (2 : ℝ) ≠ 0)
    (a := (-1 : ℝ)) (b := 1)
  rw [show (2 : ℝ) * (-1) = -2 by norm_num, show (2 : ℝ) * 1 = 2 by norm_num] at hsub
  rw [hsub]
  ring

private lemma intervalIntegrable_sqrt_one_sub_sq_mul_U_mul_U (n m : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2) * (U ℝ (n : ℤ)).eval x * (U ℝ (m : ℤ)).eval x)
      MeasureTheory.volume (-1) 1 := by
  have hcont : Continuous
      (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2) * (U ℝ (n : ℤ)).eval x * (U ℝ (m : ℤ)).eval x) :=
    ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).mul
      (U ℝ (n : ℤ)).continuous).mul (U ℝ (m : ℤ)).continuous
  exact hcont.intervalIntegrable (-1) 1

private lemma norm_sq_sub_sub_mul (a b c : ℝ) (v : ℂ) :
    ‖((a : ℂ) - (b : ℂ) - v * (c : ℂ))‖ ^ 2 =
      a ^ 2 + b ^ 2 + ‖v‖ ^ 2 * c ^ 2 - 2 * (a * b) - 2 * v.re * (a * c) +
        2 * v.re * (b * c) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hvnorm : ‖v‖ ^ 2 = v.re * v.re + v.im * v.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.sub_im, Complex.mul_im, zero_sub]
  rw [hvnorm]
  ring

private lemma integral_sqrt_U_combination (n m k : ℕ) (hnm : n ≠ m) (hnk : n ≠ k) (hmk : m ≠ k)
    (v : ℂ) :
    ∫ x in (-1 : ℝ)..1,
      ((U ℝ (n : ℤ)).eval x ^ 2 + (U ℝ (m : ℤ)).eval x ^ 2 + ‖v‖ ^ 2 * (U ℝ (k : ℤ)).eval x ^ 2 -
          2 * ((U ℝ (n : ℤ)).eval x * (U ℝ (m : ℤ)).eval x) -
          2 * v.re * ((U ℝ (n : ℤ)).eval x * (U ℝ (k : ℤ)).eval x) +
          2 * v.re * ((U ℝ (m : ℤ)).eval x * (U ℝ (k : ℤ)).eval x)) *
        Real.sqrt (1 - x ^ 2) =
      Real.pi / 2 * (2 + ‖v‖ ^ 2) := by
  let f : ℕ → ℕ → ℝ → ℝ := fun p q x ↦
    Real.sqrt (1 - x ^ 2) * (U ℝ (p : ℤ)).eval x * (U ℝ (q : ℤ)).eval x
  have hrewrite : ∀ x : ℝ,
      ((U ℝ (n : ℤ)).eval x ^ 2 + (U ℝ (m : ℤ)).eval x ^ 2 + ‖v‖ ^ 2 * (U ℝ (k : ℤ)).eval x ^ 2 -
          2 * ((U ℝ (n : ℤ)).eval x * (U ℝ (m : ℤ)).eval x) -
          2 * v.re * ((U ℝ (n : ℤ)).eval x * (U ℝ (k : ℤ)).eval x) +
          2 * v.re * ((U ℝ (m : ℤ)).eval x * (U ℝ (k : ℤ)).eval x)) *
        Real.sqrt (1 - x ^ 2) =
      f n n x + f m m x + ‖v‖ ^ 2 * f k k x - 2 * f n m x -
        2 * v.re * f n k x + 2 * v.re * f m k x := by
    intro x
    simp only [f]
    ring
  have hi := intervalIntegrable_sqrt_one_sub_sq_mul_U_mul_U
  simp_rw [hrewrite]
  rw [intervalIntegral.integral_add
      (((((hi n n).add (hi m m)).add ((hi k k).const_mul _)).sub
        ((hi n m).const_mul _)).sub ((hi n k).const_mul _))
      ((hi m k).const_mul _),
    intervalIntegral.integral_sub
      ((((hi n n).add (hi m m)).add ((hi k k).const_mul _)).sub ((hi n m).const_mul _))
      ((hi n k).const_mul _),
    intervalIntegral.integral_sub
      (((hi n n).add (hi m m)).add ((hi k k).const_mul _)) ((hi n m).const_mul _),
    intervalIntegral.integral_add ((hi n n).add (hi m m)) ((hi k k).const_mul _),
    intervalIntegral.integral_add (hi n n) (hi m m)]
  simp only [intervalIntegral.integral_const_mul]
  change (∫ x in (-1 : ℝ)..1, f n n x) + (∫ x in (-1 : ℝ)..1, f m m x) +
      ‖v‖ ^ 2 * (∫ x in (-1 : ℝ)..1, f k k x) -
      2 * (∫ x in (-1 : ℝ)..1, f n m x) -
      2 * v.re * (∫ x in (-1 : ℝ)..1, f n k x) +
      2 * v.re * (∫ x in (-1 : ℝ)..1, f m k x) = Real.pi / 2 * (2 + ‖v‖ ^ 2)
  simp only [f, integral_sqrt_one_sub_sq_mul_U_mul_U, ↓reduceIte, hnm, hnk, hmk]
  ring

/-- Parseval weighted $L^2$ identity (`thm:Parseval`) for $L = 1$:
$\frac{1}{2\pi}\int_{-2}^2 \|\Delta_1(E)\|^2\sqrt{4 - E^2}\,dE = 1 + \|v\|^2$. -/
theorem integral_norm_sq_discriminant_one (v : ℂ) :
    (1 / (2 * Real.pi)) *
        ∫ E in (-2 : ℝ)..2, ‖discriminant 1 v (E : ℂ)‖ ^ 2 * Real.sqrt (4 - E ^ 2) =
      1 + ‖v‖ ^ 2 := by
  let f : ℕ → ℕ → ℝ → ℝ := fun p q x ↦
    Real.sqrt (1 - x ^ 2) * (U ℝ (p : ℤ)).eval x * (U ℝ (q : ℤ)).eval x
  have heq : ∀ x : ℝ,
      ‖discriminant 1 v ((2 * x : ℝ) : ℂ)‖ ^ 2 * Real.sqrt (4 - (2 * x) ^ 2) =
        2 * (f 1 1 x + ‖v‖ ^ 2 * f 0 0 x - 2 * v.re * f 1 0 x) := by
    intro x
    have hdiscr : discriminant 1 v ((2 * x : ℝ) : ℂ) =
        (((U ℝ (1 : ℤ)).eval x : ℝ) : ℂ) - (0 : ℝ) - v * (((U ℝ (0 : ℤ)).eval x : ℝ) : ℂ) := by
      rw [discriminant_one, U_one, U_zero]
      simp
    have hsq : Real.sqrt (4 - (2 * x) ^ 2) = 2 * Real.sqrt (1 - x ^ 2) := by
      rw [show 4 - (2 * x) ^ 2 = 4 * (1 - x ^ 2) by ring, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hdiscr, norm_sq_sub_sub_mul, hsq]
    simp only [f, Nat.cast_one, Nat.cast_zero]
    ring
  have hi := intervalIntegrable_sqrt_one_sub_sq_mul_U_mul_U
  rw [integral_Icc_two_scale, intervalIntegral.integral_congr (fun x _ ↦ heq x),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((hi 1 1).add ((hi 0 0).const_mul _)) ((hi 1 0).const_mul _),
    intervalIntegral.integral_add (hi 1 1) ((hi 0 0).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  change (1 / (2 * Real.pi)) * (2 * (2 * ((∫ x in (-1 : ℝ)..1, f 1 1 x) +
      ‖v‖ ^ 2 * (∫ x in (-1 : ℝ)..1, f 0 0 x) -
      2 * v.re * (∫ x in (-1 : ℝ)..1, f 1 0 x)))) = 1 + ‖v‖ ^ 2
  simp only [f, integral_sqrt_one_sub_sq_mul_U_mul_U, ↓reduceIte, Nat.one_ne_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-- Parseval weighted $L^2$ identity (`thm:Parseval`) for $L \ge 2$:
$\frac{1}{2\pi}\int_{-2}^2 \|\Delta_L(E)\|^2\sqrt{4 - E^2}\,dE = 2 + \|v\|^2$. -/
theorem integral_norm_sq_discriminant_ge_two {L : ℕ} (hL : 2 ≤ L) (v : ℂ) :
    (1 / (2 * Real.pi)) *
        ∫ E in (-2 : ℝ)..2, ‖discriminant L v (E : ℂ)‖ ^ 2 * Real.sqrt (4 - E ^ 2) =
      2 + ‖v‖ ^ 2 := by
  have heq : ∀ x : ℝ,
      ‖discriminant L v ((2 * x : ℝ) : ℂ)‖ ^ 2 * Real.sqrt (4 - (2 * x) ^ 2) =
        2 * (((U ℝ (L : ℤ)).eval x ^ 2 + (U ℝ ((L - 2 : ℕ) : ℤ)).eval x ^ 2 +
            ‖v‖ ^ 2 * (U ℝ ((L - 1 : ℕ) : ℤ)).eval x ^ 2 -
            2 * ((U ℝ (L : ℤ)).eval x * (U ℝ ((L - 2 : ℕ) : ℤ)).eval x) -
            2 * v.re * ((U ℝ (L : ℤ)).eval x * (U ℝ ((L - 1 : ℕ) : ℤ)).eval x) +
            2 * v.re * ((U ℝ ((L - 2 : ℕ) : ℤ)).eval x * (U ℝ ((L - 1 : ℕ) : ℤ)).eval x)) *
          Real.sqrt (1 - x ^ 2)) := by
    intro x
    have hdiscr : discriminant L v ((2 * x : ℝ) : ℂ) =
        (((U ℝ (L : ℤ)).eval x : ℝ) : ℂ) -
          (((U ℝ ((L - 2 : ℕ) : ℤ)).eval x : ℝ) : ℂ) -
          v * (((U ℝ ((L - 1 : ℕ) : ℤ)).eval x : ℝ) : ℂ) := by
      rw [discriminant_eq_chebyshev (by omega : 1 ≤ L)]
      have h2T : 2 * (T ℂ (L : ℤ)).eval (((2 * x : ℝ) : ℂ) / 2) =
          (((U ℝ (L : ℤ)).eval x : ℝ) : ℂ) - (((U ℝ ((L - 2 : ℕ) : ℤ)).eval x : ℝ) : ℂ) := by
        have hT := congrArg (Polynomial.eval x) (two_mul_T_eq_U_sub_U_nat ℝ hL)
        simp only [eval_mul, eval_ofNat, eval_sub] at hT
        have hTC := congrArg ((↑) : ℝ → ℂ) hT
        push_cast [← complex_ofReal_eval_T, ← complex_ofReal_eval_U] at hTC
        simpa [show ((2 * x : ℝ) : ℂ) / 2 = (x : ℂ) by push_cast; ring] using hTC
      have hU : (U ℂ ((L - 1 : ℕ) : ℤ)).eval (((2 * x : ℝ) : ℂ) / 2) =
          (((U ℝ ((L - 1 : ℕ) : ℤ)).eval x : ℝ) : ℂ) := by
        rw [show ((2 * x : ℝ) : ℂ) / 2 = (x : ℂ) by push_cast; ring, ← complex_ofReal_eval_U]
      rw [h2T, hU]
    have hsq : Real.sqrt (4 - (2 * x) ^ 2) = 2 * Real.sqrt (1 - x ^ 2) := by
      rw [show 4 - (2 * x) ^ 2 = 4 * (1 - x ^ 2) by ring, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hdiscr, norm_sq_sub_sub_mul, hsq]
    ring
  rw [integral_Icc_two_scale, intervalIntegral.integral_congr (fun x _ ↦ heq x),
    intervalIntegral.integral_const_mul,
    integral_sqrt_U_combination L (L - 2) (L - 1) (by omega) (by omega) (by omega) v]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]

end Papers.arxiv_2211_03326
