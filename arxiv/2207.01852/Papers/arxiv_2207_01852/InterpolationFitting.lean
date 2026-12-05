module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Niu, Hui Zhang, Youzhou Zhou,
   "Confluent Vandermonde with Arnoldi", arXiv:2207.01852, https://arxiv.org/abs/2207.01852v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01852.LeastSquaresRegimes
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Hessenberg
public import PaperLib.NumericalAnalysis.Approximation.Hermite
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Chebyshev Interpolation, Two-Interval Least Squares, and Indefinite Integration

Formalization under standard Lean axioms of Qiang Niu, Hui Zhang, and Youzhou Zhou,
*Confluent Vandermonde with Arnoldi* (`arXiv:2207.01852v1`), covering:

1. Chebyshev-Lobatto grid (`chebyshevGrid`), exact recovery of `Lagrange.hermiteInterpolant` and
   `Lagrange.interpolate`, and Example 1 on `rungeFun` ($1 / (1 + 25 x^2)$).
2. Two-interval equidistant grids (`equidistantGrid`, `twoIntervalGrid`) and Example 2 least-squares
   fitting of `sqrtAbsFun` ($\sqrt{|x|}$) on $[-1, -1/3] \cup [1/5, 1]$.
3. Indefinite integration (`arnoldiDerivSubmatrix`, `polyfitAihCoeff`), column-space and full-rank
   lemmas, exact FTC recovery on `Polynomial.degreeLT ℝ n`, and Example 7 (`Real.sign`).

## Main declarations

- Chebyshev: `chebyshevGrid`, `strictMono_chebyshevGrid`,
  `polyvalAh_polyfitAh_eq_hermiteInterpolant`,
  `chebyshev_polyvalAh_polyfitAh_eq_hermiteInterpolant`,
  `polyvalAh_polyfitA_eq_lagrange_interpolate`,
  `chebyshev_polyvalAh_polyfitA_eq_lagrange_interpolate`, `rungeFun`, `contDiff_rungeFun`,
  `deriv_rungeFun`, `chebyshev_runge_hermite_interpolation`,
  `chebyshev_runge_lagrange_interpolation`.
- Two-interval: `equidistantGrid`, `twoIntervalGrid`, `strictMono_twoIntervalGrid`, `sqrtAbsFun`,
  `hasDerivAt_sqrtAbsFun`, `twoInterval_sqrtAbs_hermite_leastSquares`,
  `twoInterval_sqrtAbs_lagrange_leastSquares`.
- Indefinite integration: `arnoldiDerivSubmatrix`, `polyfitAihCoeff`,
  `mulVec_arnoldiDerivSubmatrix_injective`, `range_mulVecLin_arnoldiDerivSubmatrix_eq`,
  `existsUnique_min_residual_polyfitAih`, `polyfitAih_ftc_recovery`,
  `twoInterval_sign_polyfitAih_leastSquares`, `twoInterval_ftc_recovery`.

## Source correspondence & formalization notes

- `vand.tex` (`arXiv:2207.01852v1`): Sections 2–3 and 8 (Example 7).
- Formalization notes: None.
-/

public section

open scoped Matrix ComplexOrder
open Polynomial

namespace Papers.arxiv_2207_01852

/-! ### 1. Example 1: Interpolation in Chebyshev Points -/

section ChebyshevInterpolation

/-- The $m$-point Chebyshev-Lobatto grid on $[-1, 1]$, sorted in increasing order. -/
noncomputable def chebyshevGrid (m : ℕ) (j : Fin m) : ℝ :=
  Real.cos ((((m - 1 - (j : ℕ) : ℕ) : ℝ) * Real.pi) / ((m - 1 : ℕ) : ℝ))

/-- Definitional expansion of `chebyshevGrid`. -/
theorem chebyshevGrid_def (m : ℕ) (j : Fin m) : chebyshevGrid m j =
    Real.cos ((((m - 1 - (j : ℕ) : ℕ) : ℝ) * Real.pi) / ((m - 1 : ℕ) : ℝ)) := by rfl

/-- Entrywise evaluation of `chebyshevGrid`. -/
@[simp, grind =] theorem chebyshevGrid_apply (m : ℕ) (j : Fin m) : chebyshevGrid m j =
    Real.cos ((((m - 1 - (j : ℕ) : ℕ) : ℝ) * Real.pi) / ((m - 1 : ℕ) : ℝ)) := by rfl

/-- Left endpoint of `chebyshevGrid`: for `2 ≤ m`, `chebyshevGrid m ⟨0, _⟩ = -1`. -/
theorem chebyshevGrid_zero {m : ℕ} (hm : 2 ≤ m) : chebyshevGrid m ⟨0, by omega⟩ = -1 := by
  have hm1 : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [chebyshevGrid_def, Fin.val_mk, Nat.sub_zero, mul_div_cancel_left₀ _ hm1, Real.cos_pi]

/-- Right endpoint of `chebyshevGrid`: for `2 ≤ m`, `chebyshevGrid m ⟨m - 1, _⟩ = 1`. -/
theorem chebyshevGrid_last {m : ℕ} (hm : 2 ≤ m) : chebyshevGrid m ⟨m - 1, by omega⟩ = 1 := by
  rw [chebyshevGrid_def, Fin.val_mk, Nat.sub_self, Nat.cast_zero, zero_mul, zero_div,
    Real.cos_zero]

/-- Every point of `chebyshevGrid m` lies in `[-1, 1]`. -/
theorem chebyshevGrid_mem_Icc (m : ℕ) (j : Fin m) : chebyshevGrid m j ∈ Set.Icc (-1) 1 :=
  Real.cos_mem_Icc _

/-- For `2 ≤ m`, `chebyshevGrid m` is strictly increasing on `Fin m`. -/
theorem strictMono_chebyshevGrid {m : ℕ} (hm : 2 ≤ m) : StrictMono (chebyshevGrid m) := by
  intro i j hij
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set θ : Fin m → ℝ := fun k ↦ (((m - 1 - (k : ℕ) : ℕ) : ℝ) * Real.pi) / ((m - 1 : ℕ) : ℝ)
  have hmem (k : Fin m) : θ k ∈ Set.Icc 0 Real.pi := by
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) hm1_pos.le, ?_⟩
    rw [div_le_iff₀ hm1_pos, mul_comm Real.pi]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (m - 1) (k : ℕ)) Real.pi_pos.le
  have hlt : m - 1 - (j : ℕ) < m - 1 - (i : ℕ) := by
    have := i.2; have := j.2; have := Fin.lt_def.mp hij; omega
  exact Real.strictAntiOn_cos (hmem j) (hmem i)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) Real.pi_pos) hm1_pos)

/-- For `2 ≤ m`, `chebyshevGrid m` is injective. -/
theorem injective_chebyshevGrid {m : ℕ} (hm : 2 ≤ m) : Function.Injective (chebyshevGrid m) :=
  (strictMono_chebyshevGrid hm).injective

/-- For `k + 1` distinct nodes, degree `2 * k + 1` Hermite confluent Arnoldi does not break down. -/
theorem finrank_krylovSubspace_hermite_of_injective {k : ℕ} {x : Fin (k + 1) → ℝ}
    (hx : Function.Injective x) :
    Module.finrank ℝ (Module.End.krylovSubspace (confluentKrylovOp x 1).toEuclideanLin
      (confluentInitEucl (k + 1) 1) (2 * k + 2)) = 2 * k + 2 := by
  rw [confluentInitEucl_def]
  exact finrank_krylovSubspace_confluentKrylovOp_of_injective hx (n := 2 * k + 1) (ℓ := 1)
    (by omega)

/-- Exact equivalence between `polyfitAh` + `polyvalAh` and `Lagrange.hermiteInterpolant`. -/
theorem polyvalAh_polyfitAh_eq_hermiteInterpolant {k M : ℕ} {x : Fin (k + 1) → ℝ}
    (hx : Function.Injective x) (f f' : Fin (k + 1) → ℝ) (s : Fin M → ℝ) :
    let rhs : Fin 2 × Fin (k + 1) → ℝ := fun p ↦ if p.1 = 0 then f p.2 else f' p.2
    let d := (confluentArnoldiQ x (2 * k + 1) 1).pinv *ᵥ rhs
    (confluentArnoldiQ x (2 * k + 1) 1).pinv =
        ((k + 1 : ℝ)⁻¹) • (confluentArnoldiQ x (2 * k + 1) 1)ᴴ ∧
      (confluentArnoldiQ x (2 * k + 1) 1).pinvCondNumber = 1 ∧
      d = polyfitArnoldiCoeff x (2 * k + 1) 1 1 rhs ∧
      (∀ i : Fin M, (confluentEvalMatrix (confluentArnoldiH x (2 * k + 1) 1) s 1 *ᵥ d) (0, i) =
        (Lagrange.hermiteInterpolant x f f').eval (s i)) ∧
      (∀ i : Fin M, (confluentEvalMatrix (confluentArnoldiH x (2 * k + 1) 1) s 1 *ᵥ d) (1, i) =
        (Lagrange.hermiteInterpolant x f f').derivative.eval (s i)) := by
  dsimp only; let rhs : Fin 2 × Fin (k + 1) → ℝ := fun p ↦ if p.1 = 0 then f p.2 else f' p.2
  have hdim : Module.finrank ℝ (Module.End.krylovSubspace (confluentKrylovOp x 1).toEuclideanLin
      (confluentInitEucl (k + 1) 1) (2 * k + 1 + 1)) = 2 * k + 1 + 1 := by
    simpa only [show 2 * k + 1 + 1 = 2 * k + 2 by omega] using
      finrank_krylovSubspace_hermite_of_injective hx
  have hd_eq := (polyfitArnoldiCoeff_self_eq_pinv_confluentArnoldiQ hdim rhs).symm
  have hcard : (2 * k + 1) + 1 ≤ (1 + 1) * (Finset.univ.image x).card := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_fin]; omega
  set H := Lagrange.hermiteInterpolant x f f'
  have hH_mem : H ∈ Polynomial.degreeLE ℝ ((2 * k + 1 : ℕ) : WithBot ℕ) :=
    Polynomial.mem_degreeLE.mpr (Polynomial.natDegree_le_iff_degree_le.mp
      (Lagrange.natDegree_hermiteInterpolant_le x f f'))
  have hH_rhs : confluentVandermonde x (2 * k + 1) 1 *ᵥ polyCoeffVec (2 * k + 1) H = rhs := by
    rw [confluentVandermonde_mulVec_polyCoeffVec (n := 2 * k + 1) x 1 hH_mem]
    ext ⟨r, j⟩; fin_cases r
    · simp [rhs, H, Lagrange.eval_hermiteInterpolant_at_node hx f f' j]
    · simp [rhs, H, Lagrange.eval_derivative_hermiteInterpolant_at_node hx f f' j]
  have hconfl : polyfitConfluentCoeff x (2 * k + 1) 1 rhs = polyCoeffVec (2 * k + 1) H := by
    rw [polyfitConfluentCoeff_def, ← hH_rhs, Matrix.mulVec_mulVec,
      Matrix.pinv_mul_self_of_mulVec_injective (mulVec_confluentVandermonde_injective hcard),
      Matrix.one_mulVec]
  have hs_eval : confluentEvalMatrix (confluentArnoldiH x (2 * k + 1) 1) s 1 *ᵥ
      ((confluentArnoldiQ x (2 * k + 1) 1).pinv *ᵥ rhs) = confluentEvalVec s 1 H := by
    rw [hd_eq, confluentEvalMatrix_mulVec_polyfitArnoldiCoeff_eq (ℓ_basis := 1) (ℓ_fit := 1)
      (ℓ_eval := 1) hcard hcard s rhs, hconfl,
      confluentVandermonde_mulVec_polyCoeffVec (n := 2 * k + 1) s 1 hH_mem]
  refine ⟨by simpa only [Nat.cast_add, Nat.cast_one] using pinv_confluentArnoldiQ hdim,
    pinvCondNumber_confluentArnoldiQ hdim, hd_eq, fun i ↦ ?_, fun i ↦ ?_⟩
  · simpa [confluentEvalVec_apply] using congr_fun hs_eval (0, i)
  · simpa [confluentEvalVec_apply] using congr_fun hs_eval (1, i)

/-- Chebyshev-Lobatto specialization of `polyvalAh_polyfitAh_eq_hermiteInterpolant`. -/
theorem chebyshev_polyvalAh_polyfitAh_eq_hermiteInterpolant (k M : ℕ)
    (f f' : Fin (k + 2) → ℝ) (s : Fin M → ℝ) :
    let x := chebyshevGrid (k + 2)
    let rhs : Fin 2 × Fin (k + 2) → ℝ := fun p ↦ if p.1 = 0 then f p.2 else f' p.2
    let d := (confluentArnoldiQ x (2 * k + 3) 1).pinv *ᵥ rhs
    Module.finrank ℝ (Module.End.krylovSubspace (confluentKrylovOp x 1).toEuclideanLin
        (confluentInitEucl (k + 2) 1) (2 * k + 4)) = 2 * k + 4 ∧
      (confluentArnoldiQ x (2 * k + 3) 1).pinvCondNumber = 1 ∧
      (∀ i : Fin M, (confluentEvalMatrix (confluentArnoldiH x (2 * k + 3) 1) s 1 *ᵥ d) (0, i) =
        (Lagrange.hermiteInterpolant x f f').eval (s i)) ∧
      (∀ i : Fin M, (confluentEvalMatrix (confluentArnoldiH x (2 * k + 3) 1) s 1 *ᵥ d) (1, i) =
        (Lagrange.hermiteInterpolant x f f').derivative.eval (s i)) := by
  dsimp only; have hx := injective_chebyshevGrid (m := k + 2) (by omega)
  have hdim := finrank_krylovSubspace_hermite_of_injective (k := k + 1) hx
  obtain ⟨-, hcond, -, h0, h1⟩ := polyvalAh_polyfitAh_eq_hermiteInterpolant (k := k + 1) hx f f' s
  rw [show 2 * (k + 1) + 2 = 2 * k + 4 by omega] at hdim
  rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega] at hcond h0 h1
  exact ⟨hdim, hcond, h0, h1⟩

/-- For `n + 1` distinct nodes, degree `n` Lagrange Arnoldi (`polyfitA`) does not break down. -/
theorem finrank_krylovSubspace_lagrange_of_injective {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : Function.Injective x) :
    Module.finrank ℝ (Module.End.krylovSubspace (confluentKrylovOp x 0).toEuclideanLin
      (confluentInitEucl (n + 1) 0) (n + 1)) = n + 1 := by
  rw [confluentInitEucl_def]
  exact finrank_krylovSubspace_confluentKrylovOp_of_injective hx (n := n) (ℓ := 0) (by omega)

/-- Exact equivalence between `polyfitA` + `polyvalAh` and `Lagrange.interpolate`. -/
theorem polyvalAh_polyfitA_eq_lagrange_interpolate {n M : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : Function.Injective x) (f : Fin (n + 1) → ℝ) (s : Fin M → ℝ) :
    let rhs : Fin 1 × Fin (n + 1) → ℝ := fun p ↦ f p.2
    let d := (confluentArnoldiQ x n 0).pinv *ᵥ rhs
    (confluentArnoldiQ x n 0).pinv = ((n + 1 : ℝ)⁻¹) • (confluentArnoldiQ x n 0)ᴴ ∧
      (confluentArnoldiQ x n 0).pinvCondNumber = 1 ∧ d = polyfitArnoldiCoeff x n 0 0 rhs ∧
      (∀ i : Fin M, (confluentEvalMatrix (confluentArnoldiH x n 0) s 1 *ᵥ d) (0, i) =
        (Lagrange.interpolate Finset.univ x f).eval (s i)) ∧
      (∀ i : Fin M, (confluentEvalMatrix (confluentArnoldiH x n 0) s 1 *ᵥ d) (1, i) =
        (Lagrange.interpolate Finset.univ x f).derivative.eval (s i)) := by
  dsimp only; let rhs : Fin 1 × Fin (n + 1) → ℝ := fun p ↦ f p.2
  have hdim := finrank_krylovSubspace_lagrange_of_injective hx
  have hd_eq := (polyfitArnoldiCoeff_self_eq_pinv_confluentArnoldiQ hdim rhs).symm
  have hcard : n + 1 ≤ (0 + 1) * (Finset.univ.image x).card := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_fin]; omega
  set L := Lagrange.interpolate Finset.univ x f
  have hL_deg_lt : L.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_lt (s := Finset.univ) f hx.injOn
  have hL_mem : L ∈ Polynomial.degreeLE ℝ (n : WithBot ℕ) := by
    rw [← Polynomial.degreeLT_succ_eq_degreeLE]; exact Polynomial.mem_degreeLT.mpr hL_deg_lt
  have hL_rhs : confluentVandermonde x n 0 *ᵥ polyCoeffVec n L = rhs := by
    rw [confluentVandermonde_mulVec_polyCoeffVec x 0 hL_mem]
    ext ⟨r, j⟩; fin_cases r
    rw [confluentEvalVec_apply]; simp only [Function.iterate_zero, id_eq]
    exact Lagrange.eval_interpolate_at_node f hx.injOn (Finset.mem_univ j)
  have hconfl : polyfitConfluentCoeff x n 0 rhs = polyCoeffVec n L := by
    rw [polyfitConfluentCoeff_def, ← hL_rhs, Matrix.mulVec_mulVec,
      Matrix.pinv_mul_self_of_mulVec_injective (mulVec_confluentVandermonde_injective hcard),
      Matrix.one_mulVec]
  have hs_eval : confluentEvalMatrix (confluentArnoldiH x n 0) s 1 *ᵥ
      ((confluentArnoldiQ x n 0).pinv *ᵥ rhs) = confluentEvalVec s 1 L := by
    rw [hd_eq, confluentEvalMatrix_mulVec_polyfitArnoldiCoeff_eq (ℓ_basis := 0) (ℓ_fit := 0)
      (ℓ_eval := 1) hcard hcard s rhs, hconfl, confluentVandermonde_mulVec_polyCoeffVec s 1 hL_mem]
  refine ⟨by simpa only [Nat.cast_add, Nat.cast_one] using pinv_confluentArnoldiQ hdim,
    pinvCondNumber_confluentArnoldiQ hdim, hd_eq, fun i ↦ ?_, fun i ↦ ?_⟩
  · simpa [confluentEvalVec_apply] using congr_fun hs_eval (0, i)
  · simpa [confluentEvalVec_apply] using congr_fun hs_eval (1, i)

/-- Chebyshev-Lobatto specialization of `polyvalAh_polyfitA_eq_lagrange_interpolate`. -/
theorem chebyshev_polyvalAh_polyfitA_eq_lagrange_interpolate (k M : ℕ)
    (f : Fin (k + 2) → ℝ) (s : Fin M → ℝ) :
    let x := chebyshevGrid (k + 2)
    let rhs : Fin 1 × Fin (k + 2) → ℝ := fun p ↦ f p.2
    let d := (confluentArnoldiQ x (k + 1) 0).pinv *ᵥ rhs
    Module.finrank ℝ (Module.End.krylovSubspace (confluentKrylovOp x 0).toEuclideanLin
        (confluentInitEucl (k + 2) 0) (k + 2)) = k + 2 ∧
      (confluentArnoldiQ x (k + 1) 0).pinvCondNumber = 1 ∧
      (∀ i : Fin M, (confluentEvalMatrix (confluentArnoldiH x (k + 1) 0) s 1 *ᵥ d) (0, i) =
        (Lagrange.interpolate Finset.univ x f).eval (s i)) ∧
      (∀ i : Fin M, (confluentEvalMatrix (confluentArnoldiH x (k + 1) 0) s 1 *ᵥ d) (1, i) =
        (Lagrange.interpolate Finset.univ x f).derivative.eval (s i)) := by
  have hx := injective_chebyshevGrid (m := k + 2) (by omega)
  obtain ⟨-, hcond, -, h0, h1⟩ := polyvalAh_polyfitA_eq_lagrange_interpolate hx f s
  exact ⟨finrank_krylovSubspace_lagrange_of_injective hx, hcond, h0, h1⟩

/-- The Runge function $f(x) = 1 / (1 + 25 x^2)$. -/
noncomputable def rungeFun (x : ℝ) : ℝ := 1 / (1 + 25 * x ^ 2)

/-- Definitional expansion of `rungeFun`. -/
theorem rungeFun_def (x : ℝ) : rungeFun x = 1 / (1 + 25 * x ^ 2) := by rfl

/-- Evaluation of `rungeFun`. -/
@[simp, grind =] theorem rungeFun_apply (x : ℝ) : rungeFun x = 1 / (1 + 25 * x ^ 2) := by rfl

private lemma one_add_25_sq_ne_zero (x : ℝ) : 1 + 25 * x ^ 2 ≠ 0 := by positivity

/-- `rungeFun` is globally `C^∞` on `ℝ`. -/
theorem contDiff_rungeFun : ContDiff ℝ ⊤ rungeFun :=
  contDiff_const.div (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))
    one_add_25_sq_ne_zero

/-- Explicit derivative formula `HasDerivAt rungeFun (-50 * x / (1 + 25 * x ^ 2) ^ 2) x`. -/
theorem hasDerivAt_rungeFun (x : ℝ) :
    HasDerivAt rungeFun (-50 * x / (1 + 25 * x ^ 2) ^ 2) x := by
  have hden : HasDerivAt (fun y : ℝ ↦ 1 + 25 * y ^ 2) (50 * x) x := by
    convert HasDerivAt.const_add (1 : ℝ) (HasDerivAt.const_mul (25 : ℝ) (hasDerivAt_pow 2 x))
      using 1; ring
  have hfn : rungeFun = fun y ↦ (1 + 25 * y ^ 2)⁻¹ :=
    funext fun y ↦ by rw [rungeFun_def, one_div]
  rw [hfn]; convert hden.inv (one_add_25_sq_ne_zero x) using 1; ring

/-- Explicit derivative of `rungeFun`. -/
theorem deriv_rungeFun (x : ℝ) : deriv rungeFun x = -50 * x / (1 + 25 * x ^ 2) ^ 2 :=
  (hasDerivAt_rungeFun x).deriv

/-- **Example 1 (Chebyshev Hermite interpolation of the Runge function)**. -/
theorem chebyshev_runge_hermite_interpolation (k M : ℕ) (s : Fin M → ℝ) :
    let x := chebyshevGrid (k + 2)
    let f : Fin (k + 2) → ℝ := fun j ↦ rungeFun (x j)
    let f' : Fin (k + 2) → ℝ := fun j ↦ -50 * x j / (1 + 25 * x j ^ 2) ^ 2
    let rhs : Fin 2 × Fin (k + 2) → ℝ := fun p ↦ if p.1 = 0 then f p.2 else f' p.2
    let d := (confluentArnoldiQ x (2 * k + 3) 1).pinv *ᵥ rhs
    (confluentArnoldiQ x (2 * k + 3) 1).pinvCondNumber = 1 ∧
      (∀ i : Fin M, (confluentEvalMatrix (confluentArnoldiH x (2 * k + 3) 1) s 1 *ᵥ d) (0, i) =
        (Lagrange.hermiteInterpolant x f f').eval (s i)) ∧
      (∀ i : Fin M, (confluentEvalMatrix (confluentArnoldiH x (2 * k + 3) 1) s 1 *ᵥ d) (1, i) =
        (Lagrange.hermiteInterpolant x f f').derivative.eval (s i)) ∧
      (∀ i : Fin M, s i ∈ Set.Icc (-1 : ℝ) 1 → ∃ ξ ∈ Set.Ioo (-1 : ℝ) 1,
        rungeFun (s i) -
            (confluentEvalMatrix (confluentArnoldiH x (2 * k + 3) 1) s 1 *ᵥ d) (0, i) =
          (iteratedDeriv (2 * (k + 1) + 2) rungeFun ξ / ((2 * (k + 1) + 2).factorial : ℝ)) *
            ∏ j : Fin (k + 2), (s i - x j) ^ 2) := by
  dsimp only; let x := chebyshevGrid (k + 2)
  let f : Fin (k + 2) → ℝ := fun j ↦ rungeFun (x j)
  let f' : Fin (k + 2) → ℝ := fun j ↦ -50 * x j / (1 + 25 * x j ^ 2) ^ 2
  have hf'_eq : f' = deriv rungeFun ∘ x := by ext j; simp [f', deriv_rungeFun]
  obtain ⟨-, hcond, h0, h1⟩ := chebyshev_polyvalAh_polyfitAh_eq_hermiteInterpolant k M f f' s
  refine ⟨hcond, h0, h1, fun i hsi ↦ ?_⟩
  have hmono := strictMono_chebyshevGrid (m := k + 2) (by omega)
  have hx0 : x 0 = -1 := chebyshevGrid_zero (m := k + 2) (by omega)
  have hx_last : x (Fin.last (k + 1)) = 1 := chebyshevGrid_last (m := k + 2) (by omega)
  obtain ⟨ξ, hξ, hrem⟩ := Lagrange.exists_hermite_interp_error_eq_of_contDiff (n := k + 1)
    (x := x) (t := s i) (by omega) hmono (contDiff_rungeFun.of_le le_top)
    (by rwa [hx0, hx_last])
  rw [hx0, hx_last] at hξ; rw [show rungeFun ∘ x = f from rfl, ← hf'_eq] at hrem
  exact ⟨ξ, hξ, by rw [h0 i]; exact hrem⟩

/-- **Example 1 (Chebyshev Lagrange interpolation of the Runge function)**. -/
theorem chebyshev_runge_lagrange_interpolation (k M : ℕ) (s : Fin M → ℝ) :
    let x := chebyshevGrid (k + 2)
    let f : Fin (k + 2) → ℝ := fun j ↦ rungeFun (x j)
    let rhs : Fin 1 × Fin (k + 2) → ℝ := fun p ↦ f p.2
    let d := (confluentArnoldiQ x (k + 1) 0).pinv *ᵥ rhs
    (confluentArnoldiQ x (k + 1) 0).pinvCondNumber = 1 ∧
      (∀ i : Fin M, (confluentEvalMatrix (confluentArnoldiH x (k + 1) 0) s 1 *ᵥ d) (0, i) =
        (Lagrange.interpolate Finset.univ x f).eval (s i)) ∧
      (∀ i : Fin M, (confluentEvalMatrix (confluentArnoldiH x (k + 1) 0) s 1 *ᵥ d) (1, i) =
        (Lagrange.interpolate Finset.univ x f).derivative.eval (s i)) :=
  let ⟨_, hcond, h0, h1⟩ := chebyshev_polyvalAh_polyfitA_eq_lagrange_interpolate k M
    (fun j ↦ rungeFun (chebyshevGrid (k + 2) j)) s
  ⟨hcond, h0, h1⟩

end ChebyshevInterpolation

/-! ### 3. Example 2: Least-Squares Fitting on Two Intervals -/

section TwoIntervalLeastSquares

/-- Equidistant grid of $m$ points on $[a, b]$. -/
noncomputable def equidistantGrid (a b : ℝ) (m : ℕ) (j : Fin m) : ℝ :=
  a + ((j : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) * (b - a)

/-- Definitional expansion of `equidistantGrid`. -/
theorem equidistantGrid_def (a b : ℝ) (m : ℕ) (j : Fin m) :
    equidistantGrid a b m j = a + ((j : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) * (b - a) := by rfl

/-- Entrywise evaluation of `equidistantGrid`. -/
@[simp, grind =] theorem equidistantGrid_apply (a b : ℝ) (m : ℕ) (j : Fin m) :
    equidistantGrid a b m j = a + ((j : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) * (b - a) := by rfl

/-- Initial node of `equidistantGrid`. -/
theorem equidistantGrid_zero {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    equidistantGrid a b m ⟨0, hm⟩ = a := by simp

/-- Final node of `equidistantGrid`. -/
theorem equidistantGrid_last {a b : ℝ} {m : ℕ} (hm : 2 ≤ m) :
    equidistantGrid a b m ⟨m - 1, by omega⟩ = b := by
  have hm1 : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [equidistantGrid_def, Fin.val_mk, div_self hm1, one_mul, add_sub_cancel]

/-- Every node of `equidistantGrid a b m` lies in `[a, b]` whenever `a ≤ b`. -/
theorem equidistantGrid_mem_Icc {a b : ℝ} (hab : a ≤ b) (m : ℕ) (j : Fin m) :
    equidistantGrid a b m j ∈ Set.Icc a b := by
  rw [equidistantGrid_def]
  have hdiv_nn : 0 ≤ ((j : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hdiv_le : ((j : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) ≤ 1 := by
    rcases eq_or_lt_of_le (Nat.zero_le (m - 1)) with h0 | _
    · have hj0 : (j : ℕ) = 0 := by have := j.2; omega
      simp [← h0, hj0]
    · exact div_le_one_of_le₀ (by exact_mod_cast Nat.le_sub_one_of_lt j.2) (Nat.cast_nonneg _)
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  exact ⟨by linarith [mul_nonneg hdiv_nn hba], by linarith [mul_le_mul_of_nonneg_right hdiv_le hba]⟩

/-- For `a < b` and `2 ≤ m`, `equidistantGrid a b m` is strictly increasing. -/
theorem strictMono_equidistantGrid {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 2 ≤ m) :
    StrictMono (equidistantGrid a b m) := fun i j hij ↦ by
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hij' : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hij)
  rw [equidistantGrid_def, equidistantGrid_def]; gcongr

/-- Combined equidistant grid on $[a_1, b_1] \cup [a_2, b_2]$ with $m$ points per interval. -/
noncomputable def twoIntervalGrid (a₁ b₁ a₂ b₂ : ℝ) (m : ℕ) (j : Fin (2 * m)) : ℝ :=
  if h : (j : ℕ) < m then equidistantGrid a₁ b₁ m ⟨(j : ℕ), h⟩
  else equidistantGrid a₂ b₂ m ⟨(j : ℕ) - m, by omega⟩

/-- Definitional expansion of `twoIntervalGrid`. -/
theorem twoIntervalGrid_def (a₁ b₁ a₂ b₂ : ℝ) (m : ℕ) (j : Fin (2 * m)) :
    twoIntervalGrid a₁ b₁ a₂ b₂ m j = if h : (j : ℕ) < m then equidistantGrid a₁ b₁ m ⟨(j : ℕ), h⟩
      else equidistantGrid a₂ b₂ m ⟨(j : ℕ) - m, by omega⟩ := by rfl

/-- Left-interval evaluation of `twoIntervalGrid`. -/
theorem twoIntervalGrid_of_lt (a₁ b₁ a₂ b₂ : ℝ) {m : ℕ} {j : Fin (2 * m)} (hj : (j : ℕ) < m) :
    twoIntervalGrid a₁ b₁ a₂ b₂ m j = equidistantGrid a₁ b₁ m ⟨(j : ℕ), hj⟩ := dite_eq_left hj

/-- Right-interval evaluation of `twoIntervalGrid`. -/
theorem twoIntervalGrid_of_ge (a₁ b₁ a₂ b₂ : ℝ) {m : ℕ} {j : Fin (2 * m)} (hj : m ≤ (j : ℕ)) :
    twoIntervalGrid a₁ b₁ a₂ b₂ m j = equidistantGrid a₂ b₂ m ⟨(j : ℕ) - m, by omega⟩ :=
  dite_eq_right (Nat.not_lt_of_ge hj)

/-- Every point of `twoIntervalGrid a₁ b₁ a₂ b₂ m` lies in `[a₁, b₁] ∪ [a₂, b₂]`. -/
theorem twoIntervalGrid_mem_union {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (m : ℕ)
    (j : Fin (2 * m)) : twoIntervalGrid a₁ b₁ a₂ b₂ m j ∈ Set.Icc a₁ b₁ ∪ Set.Icc a₂ b₂ := by
  by_cases hj : (j : ℕ) < m
  · rw [twoIntervalGrid_of_lt _ _ _ _ hj]; exact Or.inl (equidistantGrid_mem_Icc h₁ m _)
  · rw [twoIntervalGrid_of_ge _ _ _ _ (Nat.le_of_not_lt hj)]
    exact Or.inr (equidistantGrid_mem_Icc h₂ m _)

/-- For separated intervals `a₁ < b₁ < a₂ < b₂` and `2 ≤ m`, `twoIntervalGrid` is strictly
increasing. -/
theorem strictMono_twoIntervalGrid {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (hgap : b₁ < a₂)
    (h₂ : a₂ < b₂) {m : ℕ} (hm : 2 ≤ m) : StrictMono (twoIntervalGrid a₁ b₁ a₂ b₂ m) := by
  intro i j hij; have hij' : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp hij
  by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m
  · rw [twoIntervalGrid_of_lt _ _ _ _ hi, twoIntervalGrid_of_lt _ _ _ _ hj]
    exact strictMono_equidistantGrid h₁ hm (Fin.mk_lt_mk.mpr hij')
  · rw [twoIntervalGrid_of_lt _ _ _ _ hi, twoIntervalGrid_of_ge _ _ _ _ (Nat.le_of_not_lt hj)]
    exact lt_of_le_of_lt (equidistantGrid_mem_Icc h₁.le m _).2
      (lt_of_lt_of_le hgap (equidistantGrid_mem_Icc h₂.le m _).1)
  · omega
  · rw [twoIntervalGrid_of_ge _ _ _ _ (Nat.le_of_not_lt hi),
      twoIntervalGrid_of_ge _ _ _ _ (Nat.le_of_not_lt hj)]
    exact strictMono_equidistantGrid h₂ hm (Fin.mk_lt_mk.mpr (by omega))

/-- For separated intervals `a₁ < b₁ < a₂ < b₂` and `2 ≤ m`, `twoIntervalGrid` is injective. -/
theorem injective_twoIntervalGrid {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (hgap : b₁ < a₂)
    (h₂ : a₂ < b₂) {m : ℕ} (hm : 2 ≤ m) : Function.Injective (twoIntervalGrid a₁ b₁ a₂ b₂ m) :=
  (strictMono_twoIntervalGrid h₁ hgap h₂ hm).injective

/-- The Example 2 target function $f(x) = \sqrt{|x|}$. -/
noncomputable def sqrtAbsFun (x : ℝ) : ℝ := Real.sqrt |x|
/-- Definitional expansion of `sqrtAbsFun`. -/
theorem sqrtAbsFun_def (x : ℝ) : sqrtAbsFun x = Real.sqrt |x| := by rfl
/-- Evaluation of `sqrtAbsFun`. -/
@[simp, grind =] theorem sqrtAbsFun_apply (x : ℝ) : sqrtAbsFun x = Real.sqrt |x| := by rfl

/-- Every point of $[-1, -1/3] \cup [1/5, 1]$ is nonzero. -/
theorem ne_zero_of_mem_twoInterval_sqrtAbs {z : ℝ}
    (hz : z ∈ Set.Icc (-1 : ℝ) (-1 / 3) ∪ Set.Icc (1 / 5) 1) : z ≠ 0 := by
  rcases hz with h | h <;> linarith [h.1, h.2]

/-- Every node of `twoIntervalGrid (-1) (-1 / 3) (1 / 5) 1 m` is nonzero. -/
theorem twoIntervalGrid_sqrtAbs_ne_zero (m : ℕ) (j : Fin (2 * m)) :
    twoIntervalGrid (-1) (-1 / 3) (1 / 5) 1 m j ≠ 0 :=
  ne_zero_of_mem_twoInterval_sqrtAbs (twoIntervalGrid_mem_union (by norm_num) (by norm_num) m j)

/-- Explicit derivative of `sqrtAbsFun` away from `0`. -/
theorem hasDerivAt_sqrtAbsFun {z : ℝ} (hz : z ≠ 0) : HasDerivAt sqrtAbsFun
    (if 0 < z then 1 / (2 * Real.sqrt z) else -1 / (2 * Real.sqrt (-z))) z := by
  rcases hz.lt_or_gt with hneg | hpos
  · rw [ite_eq_right hneg.not_gt]
    have hsqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (-y)) (-1 / (2 * Real.sqrt (-z))) z := by
      simpa [neg_div] using (hasDerivAt_id z).neg.sqrt (by linarith : -z ≠ 0)
    refine hsqrt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with y hy; simp [abs_of_neg hy]
  · rw [ite_eq_left hpos]
    refine (Real.hasDerivAt_sqrt hpos.ne').congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with y hy; simp [abs_of_pos hy]

/-- Derivative value of `sqrtAbsFun` away from `0`. -/
theorem deriv_sqrtAbsFun {z : ℝ} (hz : z ≠ 0) :
    deriv sqrtAbsFun z = if 0 < z then 1 / (2 * Real.sqrt z) else -1 / (2 * Real.sqrt (-z)) :=
  (hasDerivAt_sqrtAbsFun hz).deriv

/-- **Example 2 (Hermite least-squares fitting of $\sqrt{|x|}$ on $[-1, -1/3] \cup [1/5, 1]$)**. -/
theorem twoInterval_sqrtAbs_hermite_leastSquares (n M : ℕ) (s : Fin M → ℝ) :
    let m := 5 * (n + 1)
    let x := twoIntervalGrid (-1) (-1 / 3) (1 / 5) 1 m
    let rhs : Fin 2 × Fin (2 * m) → ℝ := fun p ↦
      if p.1 = 0 then sqrtAbsFun (x p.2) else deriv sqrtAbsFun (x p.2)
    let d := polyfitArnoldiCoeff x n 1 1 rhs
    let P_sol : ℝ[X] := ∑ k : Fin (n + 1),
      Polynomial.C (d k) * arnoldiBasisPoly (confluentArnoldiH x n 1) k
    StrictMono x ∧ (∀ j : Fin (2 * m), x j ≠ 0) ∧
      (∀ j : Fin (2 * m), HasDerivAt sqrtAbsFun
        (if 0 < x j then 1 / (2 * Real.sqrt (x j)) else -1 / (2 * Real.sqrt (-x j))) (x j)) ∧
      (confluentArnoldiQ x n 1).pinvCondNumber = 1 ∧
      d = ((2 * m : ℝ)⁻¹) • ((confluentArnoldiQ x n 1)ᴴ *ᵥ rhs) ∧
      Matrix.IsLeastSquaresSol (confluentEvalMatrix (confluentArnoldiH x n 1) x 1)
        (WithLp.toLp 2 rhs) (WithLp.toLp 2 d) ∧
      P_sol ∈ Polynomial.degreeLE ℝ n ∧
      (∀ P ∈ Polynomial.degreeLE ℝ n,
        ∑ p : Fin 2 × Fin (2 * m),
          ‖(Polynomial.derivative^[(p.1 : ℕ)] P_sol).eval (x p.2) - rhs p‖ ^ 2 ≤
          ∑ p : Fin 2 × Fin (2 * m),
            ‖(Polynomial.derivative^[(p.1 : ℕ)] P).eval (x p.2) - rhs p‖ ^ 2) ∧
      confluentEvalMatrix (confluentArnoldiH x n 1) s 1 *ᵥ d =
        confluentVandermonde s n 1 *ᵥ polyfitConfluentCoeff x n 1 rhs := by
  dsimp only; let m := 5 * (n + 1); let x := twoIntervalGrid (-1) (-1 / 3) (1 / 5) 1 m
  let rhs : Fin 2 × Fin (2 * m) → ℝ := fun p ↦
    if p.1 = 0 then sqrtAbsFun (x p.2) else deriv sqrtAbsFun (x p.2)
  have hmono := strictMono_twoIntervalGrid (a₁ := (-1 : ℝ)) (b₁ := -1 / 3) (a₂ := 1 / 5) (b₂ := 1)
    (m := m) (by norm_num) (by norm_num) (by norm_num) (by dsimp [m]; omega)
  have hne := twoIntervalGrid_sqrtAbs_ne_zero m
  have hcard : n + 1 ≤ 2 * (Finset.univ.image x).card := by
    rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_fin]; dsimp [m]; omega
  obtain ⟨hcond, hd_proj, heval_eq⟩ := regime1_polyfitAh_polyvalAh_eq hcard s rhs
  obtain ⟨hP_mem, hP_min⟩ := polyfitArnoldiCoeff_minimizes_hermite_residual (ℓ_basis := 1)
    (ℓ_fit := 1) (by simpa only [one_add_one_eq_two] using hcard) rhs
  refine ⟨hmono, hne, fun j ↦ hasDerivAt_sqrtAbsFun (hne j), hcond, ?_,
    isLeastSquaresSol_polyfitArnoldiCoeff x rhs, hP_mem, hP_min, heval_eq⟩
  simpa only [m, x, rhs, Nat.cast_mul, Nat.cast_ofNat] using hd_proj

/-- **Example 2 (Lagrange least-squares fitting of $\sqrt{|x|}$ on $[-1, -1/3] \cup [1/5, 1]$)**. -/
theorem twoInterval_sqrtAbs_lagrange_leastSquares (n M : ℕ) (s : Fin M → ℝ) :
    let m := 10 * (n + 1)
    let x := twoIntervalGrid (-1) (-1 / 3) (1 / 5) 1 m
    let rhs : Fin 1 × Fin (2 * m) → ℝ := fun p ↦ sqrtAbsFun (x p.2)
    let d := polyfitArnoldiCoeff x n 0 0 rhs
    let P_sol : ℝ[X] := ∑ k : Fin (n + 1),
      Polynomial.C (d k) * arnoldiBasisPoly (confluentArnoldiH x n 0) k
    StrictMono x ∧ (∀ j : Fin (2 * m), x j ≠ 0) ∧
      (confluentArnoldiQ x n 0).pinvCondNumber = 1 ∧
      d = ((2 * m : ℝ)⁻¹) • ((confluentArnoldiQ x n 0)ᴴ *ᵥ rhs) ∧
      Matrix.IsLeastSquaresSol (confluentEvalMatrix (confluentArnoldiH x n 0) x 0)
        (WithLp.toLp 2 rhs) (WithLp.toLp 2 d) ∧
      P_sol ∈ Polynomial.degreeLE ℝ n ∧
      (∀ P ∈ Polynomial.degreeLE ℝ n,
        ∑ j : Fin (2 * m), (P_sol.eval (x j) - sqrtAbsFun (x j)) ^ 2 ≤
          ∑ j : Fin (2 * m), (P.eval (x j) - sqrtAbsFun (x j)) ^ 2) ∧
      (∀ i : Fin M, (confluentEvalMatrix (confluentArnoldiH x n 0) s 1 *ᵥ d) (0, i) =
          P_sol.eval (s i) ∧
        (confluentEvalMatrix (confluentArnoldiH x n 0) s 1 *ᵥ d) (1, i) =
          P_sol.derivative.eval (s i)) ∧
      confluentEvalMatrix (confluentArnoldiH x n 0) s 1 *ᵥ d =
        confluentVandermonde s n 1 *ᵥ polyfitConfluentCoeff x n 0 rhs := by
  dsimp only; let m := 10 * (n + 1); let x := twoIntervalGrid (-1) (-1 / 3) (1 / 5) 1 m
  let rhs : Fin 1 × Fin (2 * m) → ℝ := fun p ↦ sqrtAbsFun (x p.2)
  let d := polyfitArnoldiCoeff x n 0 0 rhs
  have hmono := strictMono_twoIntervalGrid (a₁ := (-1 : ℝ)) (b₁ := -1 / 3) (a₂ := 1 / 5) (b₂ := 1)
    (m := m) (by norm_num) (by norm_num) (by norm_num) (by dsimp [m]; omega)
  have hcard : n + 1 ≤ (Finset.univ.image x).card := by
    rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_fin]; dsimp [m]; omega
  obtain ⟨hcond, hd_proj, heval_eq⟩ := regime2_polyfitA_polyvalAh_eq hcard s rhs
  have hcard0 : n + 1 ≤ (0 + 1) * (Finset.univ.image x).card := by simpa only [zero_add, one_mul]
  obtain ⟨hP_mem, hP_min⟩ := polyfitArnoldiCoeff_minimizes_hermite_residual (ℓ_basis := 0)
    (ℓ_fit := 0) hcard0 rhs
  have h0_eq (Q : ℝ[X]) : (∑ p : Fin (0 + 1) × Fin (2 * m),
      ‖(Polynomial.derivative^[(p.1 : ℕ)] Q).eval (x p.2) - rhs p‖ ^ 2) =
      ∑ j : Fin (2 * m), (Q.eval (x j) - sqrtAbsFun (x j)) ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp [Real.norm_eq_abs, sq_abs, rhs]
  refine ⟨hmono, twoIntervalGrid_sqrtAbs_ne_zero m, hcond, ?_,
    isLeastSquaresSol_polyfitArnoldiCoeff x rhs, hP_mem, fun P hP ↦ ?_, fun i ↦ ?_, heval_eq⟩
  · simpa only [m, x, rhs, Nat.cast_mul, Nat.cast_ofNat] using hd_proj
  · have h := hP_min P hP; rw [h0_eq, h0_eq] at h; simpa only [m, x, rhs] using h
  · exact ⟨confluentEvalMatrix_mulVec_apply (confluentArnoldiH x n 0) s 1 d 0 i,
      confluentEvalMatrix_mulVec_apply (confluentArnoldiH x n 0) s 1 d 1 i⟩

end TwoIntervalLeastSquares

/-! ### 4. Example 7: Indefinite Integral on Two Intervals (`polyfitAih`) -/

section IndefiniteIntegral

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Derivative submatrix formed by deleting column `0` from block `1` of `confluentEvalMatrix`. -/
noncomputable def arnoldiDerivSubmatrix {m : ℕ} (x : Fin m → 𝕜) (n ℓ_basis : ℕ) :
    Matrix (Fin m) (Fin n) 𝕜 :=
  (confluentBlock (confluentEvalMatrix (confluentArnoldiH x n ℓ_basis) x 1) 1).submatrix
    id Fin.succ
/-- Definitional expansion of `arnoldiDerivSubmatrix`. -/
theorem arnoldiDerivSubmatrix_def {m : ℕ} (x : Fin m → 𝕜) (n ℓ_basis : ℕ) :
    arnoldiDerivSubmatrix x n ℓ_basis = (confluentBlock
      (confluentEvalMatrix (confluentArnoldiH x n ℓ_basis) x 1) 1).submatrix id Fin.succ := by rfl
/-- Entrywise evaluation of `arnoldiDerivSubmatrix`. -/
@[simp, grind =] theorem arnoldiDerivSubmatrix_apply {m : ℕ} (x : Fin m → 𝕜) (n ℓ_basis : ℕ)
    (i : Fin m) (k : Fin n) : arnoldiDerivSubmatrix x n ℓ_basis i k =
      confluentEvalMatrix (confluentArnoldiH x n ℓ_basis) x 1 (1, i) k.succ := by
  rw [arnoldiDerivSubmatrix_def, Matrix.submatrix_apply, confluentBlock_apply, id_eq]
/-- Derivative polynomial entry formula `(arnoldiDerivSubmatrix x n ℓ_basis) i k = p_{k+1}'(x_i)`.
-/
theorem arnoldiDerivSubmatrix_apply_eq_eval_derivative {m : ℕ} (x : Fin m → 𝕜)
    (n ℓ_basis : ℕ) (i : Fin m) (k : Fin n) : arnoldiDerivSubmatrix x n ℓ_basis i k =
      (arnoldiBasisPoly (confluentArnoldiH x n ℓ_basis) k.succ).derivative.eval (x i) := by
  rw [arnoldiDerivSubmatrix_apply, confluentEvalMatrix_apply_eq_eval_iterate_derivative]; rfl

/-- Indefinite-integral Arnoldi coefficient vector `d = [0; Q(m+1:2*m, 2:n+1) \ f]`. -/
noncomputable def polyfitAihCoeff {m : ℕ} (x : Fin m → 𝕜) (n ℓ_basis : ℕ) (f : Fin m → 𝕜) :
    Fin (n + 1) → 𝕜 :=
  Fin.cons 0 ((arnoldiDerivSubmatrix x n ℓ_basis).pinv *ᵥ f)
/-- Definitional expansion of `polyfitAihCoeff`. -/
theorem polyfitAihCoeff_def {m : ℕ} (x : Fin m → 𝕜) (n ℓ_basis : ℕ) (f : Fin m → 𝕜) :
    polyfitAihCoeff x n ℓ_basis f =
      Fin.cons 0 ((arnoldiDerivSubmatrix x n ℓ_basis).pinv *ᵥ f) := by rfl
/-- Initial constant-basis coordinate of `polyfitAihCoeff` is `0`. -/
@[simp, grind =] theorem polyfitAihCoeff_zero {m : ℕ} (x : Fin m → 𝕜) (n ℓ_basis : ℕ)
    (f : Fin m → 𝕜) : polyfitAihCoeff x n ℓ_basis f 0 = 0 := by rfl
/-- Tail coordinates of `polyfitAihCoeff` match `(arnoldiDerivSubmatrix x n ℓ_basis).pinv *ᵥ f`. -/
@[simp, grind =] theorem polyfitAihCoeff_succ {m : ℕ} (x : Fin m → 𝕜) (n ℓ_basis : ℕ)
    (f : Fin m → 𝕜) (k : Fin n) : polyfitAihCoeff x n ℓ_basis f k.succ =
      ((arnoldiDerivSubmatrix x n ℓ_basis).pinv *ᵥ f) k := by rfl

private lemma derivative_sum_C_mul_arnoldiBasisPoly {K : Type*} [Field K] {n : ℕ}
    (H : Matrix (Fin (n + 1)) (Fin n) K) (d : Fin (n + 1) → K) :
    (∑ k : Fin (n + 1), Polynomial.C (d k) * arnoldiBasisPoly H k).derivative =
      ∑ k : Fin n, Polynomial.C (d k.succ) * (arnoldiBasisPoly H k.succ).derivative := by
  rw [Fin.sum_univ_succ, Polynomial.derivative_add, Polynomial.derivative_C_mul,
    arnoldiBasisPoly_zero, Polynomial.derivative_one, mul_zero, zero_add, Polynomial.derivative_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Polynomial.derivative_C_mul _ _

private lemma mulVec_arnoldiDerivSubmatrix_apply_eq_eval_derivative {m n ℓ_basis : ℕ}
    (x : Fin m → 𝕜) (c : Fin n → 𝕜) (d₀ : 𝕜) (i : Fin m) :
    (arnoldiDerivSubmatrix x n ℓ_basis *ᵥ c) i =
      (∑ k : Fin (n + 1), Polynomial.C ((Fin.cons d₀ c : Fin (n + 1) → 𝕜) k) *
        arnoldiBasisPoly (confluentArnoldiH x n ℓ_basis) k).derivative.eval (x i) := by
  rw [derivative_sum_C_mul_arnoldiBasisPoly, Polynomial.eval_finsetSum, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [arnoldiDerivSubmatrix_apply_eq_eval_derivative, Fin.cons_succ, Polynomial.eval_mul,
      Polynomial.eval_C, mul_comm]

private noncomputable def arnoldiDerivCoeffMatrix {K : Type*} [Field K] {n : ℕ}
    (H : Matrix (Fin (n + 1)) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun j k ↦ (arnoldiBasisPoly H k.succ).derivative.coeff (j : ℕ)

private lemma natDegree_derivative_arnoldiBasisPoly_succ_lt {K : Type*} [Field K] {n : ℕ}
    (H : Matrix (Fin (n + 1)) (Fin n) K) (k : Fin n) :
    (arnoldiBasisPoly H k.succ).derivative.natDegree ≤ (k : ℕ) :=
  (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_of_le_add
    (by simpa [Fin.val_succ] using natDegree_arnoldiBasisPoly_le H k.succ))

private lemma isUnit_arnoldiDerivCoeffMatrix {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {H : Matrix (Fin (n + 1)) (Fin n) K} (hH : ∀ k : Fin n, H k.succ k ≠ 0) :
    IsUnit (arnoldiDerivCoeffMatrix H) := by
  have htri : (arnoldiDerivCoeffMatrix H).IsUpperTriangular :=
    Matrix.matrixOfPolynomials_isUpperTriangular
      (fun k : Fin n ↦ (arnoldiBasisPoly H k.succ).derivative)
      (natDegree_derivative_arnoldiBasisPoly_succ_lt H)
  rw [(arnoldiDerivCoeffMatrix H).isUnit_iff_isUnit_det, isUnit_iff_ne_zero, htri.det_ne_zero_iff]
  intro k
  have hdeg_succ : (arnoldiBasisPoly H k.succ).natDegree = (k : ℕ) + 1 := by
    simpa [Fin.val_succ] using natDegree_arnoldiBasisPoly hH k.succ
  have hdeg_deriv : (arnoldiBasisPoly H k.succ).derivative.natDegree = (k : ℕ) := by
    rw [Polynomial.natDegree_derivative, hdeg_succ, Nat.add_sub_cancel]
  rw [Matrix.diag_apply]
  change (arnoldiBasisPoly H k.succ).derivative.coeff (k : ℕ) ≠ 0
  rw [← hdeg_deriv, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_derivative, hdeg_succ]
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (arnoldiBasisPoly_ne_zero hH k.succ))
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k : ℕ)))

private lemma arnoldiDerivSubmatrix_eq_vandermonde_zero_mul {m n' ℓ_basis : ℕ} (x : Fin m → 𝕜) :
    arnoldiDerivSubmatrix x (n' + 1) ℓ_basis =
      vandermondeDerivMatrix x n' 0 *
        arnoldiDerivCoeffMatrix (confluentArnoldiH x (n' + 1) ℓ_basis) := by
  ext i k
  let q := (arnoldiBasisPoly (confluentArnoldiH x (n' + 1) ℓ_basis) k.succ).derivative
  have hq_mem : q ∈ Polynomial.degreeLE 𝕜 (n' : WithBot ℕ) := Polynomial.mem_degreeLE.mpr <|
    Polynomial.natDegree_le_iff_degree_le.mp <|
      (natDegree_derivative_arnoldiBasisPoly_succ_lt _ k).trans (Nat.lt_succ_iff.mp k.2)
  have h0i := congr_fun (confluentVandermonde_mulVec_polyCoeffVec x 0 hq_mem) (0, i)
  rw [confluentEvalVec_apply] at h0i; simp only [Fin.val_zero, Function.iterate_zero, id_eq] at h0i
  rw [arnoldiDerivSubmatrix_apply_eq_eval_derivative]; change q.eval (x i) = _; rw [← h0i]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, arnoldiDerivCoeffMatrix, q]

private lemma mulVec_vandermondeDerivMatrix_zero_injective [DecidableEq 𝕜] {m n' : ℕ}
    {x : Fin m → 𝕜} (hcard : n' + 1 ≤ (Finset.univ.image x).card) :
    Function.Injective (vandermondeDerivMatrix x n' 0).mulVec := by
  intro u v huv
  refine mulVec_confluentVandermonde_injective (ℓ := 0) (by simpa only [zero_add, one_mul]) ?_
  ext ⟨r, i⟩; fin_cases r
  simpa only [Matrix.mulVec, dotProduct, confluentVandermonde_apply, Fin.val_zero] using
    congr_fun huv i

/-- Full column rank of `arnoldiDerivSubmatrix`. -/
theorem mulVec_arnoldiDerivSubmatrix_injective [DecidableEq 𝕜] {m n ℓ_basis : ℕ}
    {x : Fin m → 𝕜} (hcard_basis : n + 1 ≤ (ℓ_basis + 1) * (Finset.univ.image x).card)
    (hcard_deriv : n ≤ (Finset.univ.image x).card) :
    Function.Injective (arnoldiDerivSubmatrix x n ℓ_basis).mulVec := by
  rcases n with _ | n'
  · intro u v _; ext k; exact k.elim0
  · have hH := confluentArnoldiH_succ_ne_zero (finrank_krylovSubspace_confluentInitEucl hcard_basis)
    intro u v huv
    rw [arnoldiDerivSubmatrix_eq_vandermonde_zero_mul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec] at huv
    exact Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_arnoldiDerivCoeffMatrix hH)
      (mulVec_vandermondeDerivMatrix_zero_injective hcard_deriv huv)

private lemma eq_zero_of_mem_degreeLT_zero {K : Type*} [Semiring K] {p : K[X]}
    (hp : p ∈ Polynomial.degreeLT K 0) : p = 0 := by
  ext j; exact (Polynomial.degree_lt_iff_coeff_zero p 0).mp
    (Polynomial.mem_degreeLT.mp hp) j (Nat.zero_le j)

private lemma natDegree_lt_of_mem_degreeLT_succ {K : Type*} [Semiring K] {n : ℕ} {p : K[X]}
    (hp : p ∈ Polynomial.degreeLT K (n + 1)) : p.natDegree < n + 1 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · have hdeg := Polynomial.mem_degreeLT.mp hp
    rw [Polynomial.degree_eq_natDegree hp0] at hdeg; exact WithBot.coe_lt_coe.mp hdeg

private lemma aeval_self_eq_eval {K : Type*} [CommSemiring K] (r : K) (p : K[X]) :
    Polynomial.aeval r p = p.eval r := by
  change Polynomial.eval₂ (RingHom.id K) r p = p.eval r; rw [Polynomial.eval₂_id]

private lemma eq_zero_of_natDegree_lt_card_roots {K : Type*} [Field K] {p : K[X]} {S : Finset K}
    (hdeg : p.natDegree < S.card) (hroots : ∀ a ∈ S, p.eval a = 0) : p = 0 := by
  by_contra hp
  exact (Polynomial.card_le_degree_of_subset_roots fun a ha ↦
    (Polynomial.mem_roots hp).mpr (hroots a (Finset.mem_def.mpr ha))).not_gt hdeg

/-- Under non-breakdown, `LinearMap.range (arnoldiDerivSubmatrix x n ℓ_basis).mulVecLin`
coincides with the evaluation image of `Polynomial.degreeLT 𝕜 n` on `x`. -/
theorem range_mulVecLin_arnoldiDerivSubmatrix_eq [DecidableEq 𝕜] {m n ℓ_basis : ℕ}
    {x : Fin m → 𝕜} (hcard_basis : n + 1 ≤ (ℓ_basis + 1) * (Finset.univ.image x).card) :
    LinearMap.range (arnoldiDerivSubmatrix x n ℓ_basis).mulVecLin =
      (Polynomial.degreeLT 𝕜 n).map
        (LinearMap.pi fun i : Fin m ↦ (Polynomial.aeval (x i)).toLinearMap) := by
  let evalMap : 𝕜[X] →ₗ[𝕜] (Fin m → 𝕜) :=
    LinearMap.pi fun i : Fin m ↦ (Polynomial.aeval (x i)).toLinearMap
  rcases n with _ | n'
  · have hbot1 : LinearMap.range (arnoldiDerivSubmatrix x 0 ℓ_basis).mulVecLin = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨c, rfl⟩; have hc0 : c = 0 := funext fun k ↦ k.elim0; simp [hc0]
    have hbot2 : (Polynomial.degreeLT 𝕜 0).map evalMap = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨q, hq, rfl⟩; simp [eq_zero_of_mem_degreeLT_zero hq]
    rw [hbot1, hbot2]
  · have hH := confluentArnoldiH_succ_ne_zero (finrank_krylovSubspace_confluentInitEucl hcard_basis)
    have hR_det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_arnoldiDerivCoeffMatrix hH)
    ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_map]
    constructor
    · rintro ⟨c, rfl⟩
      let q : 𝕜[X] := ∑ k : Fin (n' + 1), Polynomial.C (c k) *
        (arnoldiBasisPoly (confluentArnoldiH x (n' + 1) ℓ_basis) k.succ).derivative
      have hq_mem : q ∈ Polynomial.degreeLT 𝕜 (n' + 1) := Submodule.sum_mem _ fun k _ ↦ by
        rw [← Polynomial.smul_eq_C_mul]
        refine Submodule.smul_mem _ (c k) (Polynomial.mem_degreeLT.mpr ?_)
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr
          (Nat.lt_succ_of_le ((natDegree_derivative_arnoldiBasisPoly_succ_lt _ k).trans
            (Nat.lt_succ_iff.mp k.2))))
      refine ⟨q, hq_mem, ?_⟩; ext i
      change (LinearMap.pi fun j : Fin m ↦ (Polynomial.aeval (x j)).toLinearMap) q i =
        (arnoldiDerivSubmatrix x (n' + 1) ℓ_basis *ᵥ c) i
      rw [LinearMap.pi_apply, AlgHom.toLinearMap_apply, aeval_self_eq_eval]
      simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Matrix.mulVec, dotProduct, arnoldiDerivSubmatrix_apply_eq_eval_derivative]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    · rintro ⟨q, hq, rfl⟩
      have hq_le : q ∈ Polynomial.degreeLE 𝕜 (n' : WithBot ℕ) := by
        rwa [← Polynomial.degreeLT_succ_eq_degreeLE]
      refine ⟨(arnoldiDerivCoeffMatrix (confluentArnoldiH x (n' + 1) ℓ_basis))⁻¹ *ᵥ
        polyCoeffVec n' q, ?_⟩
      rw [arnoldiDerivSubmatrix_eq_vandermonde_zero_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hR_det, Matrix.mul_one]; ext i
      have h0i := congr_fun (confluentVandermonde_mulVec_polyCoeffVec x 0 hq_le) (0, i)
      rw [confluentEvalVec_apply] at h0i
      simp only [Fin.val_zero, Function.iterate_zero, id_eq] at h0i
      have hcol_i : (vandermondeDerivMatrix x n' 0 *ᵥ polyCoeffVec n' q) i =
          (confluentVandermonde x n' 0 *ᵥ polyCoeffVec n' q) (0, i) := by
        simp only [Matrix.mulVec, dotProduct, confluentVandermonde_apply, Fin.val_zero]
      change (vandermondeDerivMatrix x n' 0 *ᵥ polyCoeffVec n' q) i =
        (LinearMap.pi fun j : Fin m ↦ (Polynomial.aeval (x j)).toLinearMap) q i
      rw [LinearMap.pi_apply, AlgHom.toLinearMap_apply, aeval_self_eq_eval, hcol_i, h0i]

/-- Pointwise membership equivalence for
`LinearMap.range (arnoldiDerivSubmatrix x n ℓ_basis).mulVecLin`. -/
theorem mem_range_mulVecLin_arnoldiDerivSubmatrix_iff [DecidableEq 𝕜] {m n ℓ_basis : ℕ}
    {x : Fin m → 𝕜} (hcard_basis : n + 1 ≤ (ℓ_basis + 1) * (Finset.univ.image x).card)
    (v : Fin m → 𝕜) :
    v ∈ LinearMap.range (arnoldiDerivSubmatrix x n ℓ_basis).mulVecLin ↔
      ∃ q ∈ Polynomial.degreeLT 𝕜 n, (fun i ↦ q.eval (x i)) = v := by
  rw [range_mulVecLin_arnoldiDerivSubmatrix_eq hcard_basis, Submodule.mem_map]
  exact ⟨fun ⟨q, hq, hv⟩ ↦ ⟨q, hq, by
      ext i; have hvi := congr_fun hv i
      rw [LinearMap.pi_apply, AlgHom.toLinearMap_apply, aeval_self_eq_eval] at hvi; exact hvi⟩,
    fun ⟨q, hq, hv⟩ ↦ ⟨q, hq, by
      ext i; rw [LinearMap.pi_apply, AlgHom.toLinearMap_apply, aeval_self_eq_eval]
      exact congr_fun hv i⟩⟩

/-- Unconditional least-squares optimality of the tail of `polyfitAihCoeff`. -/
theorem isLeastSquaresSol_polyfitAihCoeff {m n ℓ_basis : ℕ} (x : Fin m → 𝕜) (f : Fin m → 𝕜) :
    Matrix.IsLeastSquaresSol (arnoldiDerivSubmatrix x n ℓ_basis) (WithLp.toLp 2 f)
      (WithLp.toLp 2 ((arnoldiDerivSubmatrix x n ℓ_basis).pinv *ᵥ f)) := by
  have hsol : (arnoldiDerivSubmatrix x n ℓ_basis).pinv.toEuclideanLin (WithLp.toLp 2 f) =
      WithLp.toLp 2 ((arnoldiDerivSubmatrix x n ℓ_basis).pinv *ᵥ f) := by
    apply WithLp.ofLp_injective 2; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [← hsol]; exact Matrix.isLeastSquaresSol_pinv _ (WithLp.toLp 2 f)

/-- The derivative of the `polyfitAih` polynomial unconditionally lies in `Polynomial.degreeLT 𝕜 n`.
-/
theorem polyfitAih_derivative_mem_degreeLT {m n ℓ_basis : ℕ} (x : Fin m → 𝕜) (f : Fin m → 𝕜) :
    (∑ k : Fin (n + 1),
        Polynomial.C (polyfitAihCoeff x n ℓ_basis f k) *
          arnoldiBasisPoly (confluentArnoldiH x n ℓ_basis) k).derivative ∈
      Polynomial.degreeLT 𝕜 n := by
  rcases n with _ | n'
  · simp
  · have hmem := mem_degreeLE_sum_C_mul_arnoldiBasisPoly (confluentArnoldiH x (n' + 1) ℓ_basis)
      (polyfitAihCoeff x (n' + 1) ℓ_basis f)
    have hnat : (∑ k : Fin (n' + 2),
        Polynomial.C (polyfitAihCoeff x (n' + 1) ℓ_basis f k) *
          arnoldiBasisPoly (confluentArnoldiH x (n' + 1) ℓ_basis) k).natDegree ≤ n' + 1 :=
      Polynomial.natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp hmem)
    rw [Polynomial.mem_degreeLT]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr
      ((Polynomial.natDegree_derivative_le _).trans_lt
        (Nat.lt_succ_of_le (Nat.sub_le_of_le_add hnat))))

/-- Variational polynomial minimization theorem for `polyfitAih`. -/
theorem polyfitAih_derivative_minimizes_residual [DecidableEq 𝕜] {m n ℓ_basis : ℕ}
    {x : Fin m → 𝕜} (hcard_basis : n + 1 ≤ (ℓ_basis + 1) * (Finset.univ.image x).card)
    (f : Fin m → 𝕜) :
    let P : 𝕜[X] := ∑ k : Fin (n + 1),
      Polynomial.C (polyfitAihCoeff x n ℓ_basis f k) *
        arnoldiBasisPoly (confluentArnoldiH x n ℓ_basis) k
    P.derivative ∈ Polynomial.degreeLT 𝕜 n ∧
      ∀ q ∈ Polynomial.degreeLT 𝕜 n,
        ∑ i : Fin m, ‖P.derivative.eval (x i) - f i‖ ^ 2 ≤
          ∑ i : Fin m, ‖q.eval (x i) - f i‖ ^ 2 := by
  dsimp only; let D := arnoldiDerivSubmatrix x n ℓ_basis; let c := D.pinv *ᵥ f
  refine ⟨polyfitAih_derivative_mem_degreeLT x f, fun q hq ↦ ?_⟩
  obtain ⟨c_q, hc_q⟩ := LinearMap.mem_range.mp
    ((mem_range_mulVecLin_arnoldiDerivSubmatrix_iff hcard_basis _).mpr ⟨q, hq, rfl⟩)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (Matrix.isLeastSquaresSol_iff.mp
    (isLeastSquaresSol_polyfitAihCoeff (n := n) (ℓ_basis := ℓ_basis) x f) (WithLp.toLp 2 c_q)) 2
  rw [norm_sq_toEuclideanLin_sub_toLp, norm_sq_toEuclideanLin_sub_toLp] at hsq
  refine hsq.trans_eq (Finset.sum_congr rfl fun i _ ↦ by
      have hqi : (D *ᵥ c_q) i = q.eval (x i) := congr_fun hc_q i; rw [hqi])
    |>.trans_eq' (Finset.sum_congr rfl fun i _ ↦ by
      have hev := mulVec_arnoldiDerivSubmatrix_apply_eq_eval_derivative
        (ℓ_basis := ℓ_basis) x c 0 i
      rw [← polyfitAihCoeff_def] at hev; rw [hev])

/-- Unique variational polynomial characterization of `polyfitAih`. -/
theorem existsUnique_min_residual_polyfitAih [DecidableEq 𝕜] {m n ℓ_basis : ℕ} {x : Fin m → 𝕜}
    (hcard_basis : n + 1 ≤ (ℓ_basis + 1) * (Finset.univ.image x).card)
    (hcard_deriv : n ≤ (Finset.univ.image x).card) (f : Fin m → 𝕜) :
    let P : 𝕜[X] := ∑ k : Fin (n + 1),
      Polynomial.C (polyfitAihCoeff x n ℓ_basis f k) *
        arnoldiBasisPoly (confluentArnoldiH x n ℓ_basis) k
    (∃! q : 𝕜[X], q ∈ Polynomial.degreeLT 𝕜 n ∧
      ∀ r ∈ Polynomial.degreeLT 𝕜 n,
        ∑ i : Fin m, ‖q.eval (x i) - f i‖ ^ 2 ≤
          ∑ i : Fin m, ‖r.eval (x i) - f i‖ ^ 2) ∧
    (∀ q ∈ Polynomial.degreeLT 𝕜 n,
      (∀ r ∈ Polynomial.degreeLT 𝕜 n,
        ∑ i : Fin m, ‖q.eval (x i) - f i‖ ^ 2 ≤
          ∑ i : Fin m, ‖r.eval (x i) - f i‖ ^ 2) → q = P.derivative) := by
  dsimp only; let D := arnoldiDerivSubmatrix x n ℓ_basis; let c := D.pinv *ᵥ f
  let P : 𝕜[X] := ∑ k : Fin (n + 1), Polynomial.C (polyfitAihCoeff x n ℓ_basis f k) *
    arnoldiBasisPoly (confluentArnoldiH x n ℓ_basis) k
  obtain ⟨hP_mem, hP_min⟩ := polyfitAih_derivative_minimizes_residual hcard_basis f
  have hinj_D := mulVec_arnoldiDerivSubmatrix_injective hcard_basis hcard_deriv
  have huniq : ∀ q ∈ Polynomial.degreeLT 𝕜 n, (∀ r ∈ Polynomial.degreeLT 𝕜 n,
      ∑ i : Fin m, ‖q.eval (x i) - f i‖ ^ 2 ≤ ∑ i : Fin m, ‖r.eval (x i) - f i‖ ^ 2) →
      q = P.derivative := by
    intro q hq hminq
    obtain ⟨c_q, hc_q⟩ := LinearMap.mem_range.mp
      ((mem_range_mulVecLin_arnoldiDerivSubmatrix_iff hcard_basis _).mpr ⟨q, hq, rfl⟩)
    have hLS_q : D.IsLeastSquaresSol (WithLp.toLp 2 f) (WithLp.toLp 2 c_q) := by
      rw [Matrix.isLeastSquaresSol_iff]; intro y; let yv := y.ofLp
      have hy : y = WithLp.toLp 2 yv := by apply WithLp.ofLp_injective 2; rfl
      obtain ⟨r, hr, hr_eq⟩ := (mem_range_mulVecLin_arnoldiDerivSubmatrix_iff hcard_basis _).mp
        (LinearMap.mem_range.mpr ⟨yv, rfl⟩)
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [hy, norm_sq_toEuclideanLin_sub_toLp, norm_sq_toEuclideanLin_sub_toLp]
      exact (hminq r hr).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
          have hri : r.eval (x i) = (D *ᵥ yv) i := congr_fun hr_eq i; rw [hri])
        |>.trans_eq' (Finset.sum_congr rfl fun i _ ↦ by
          have hqi : (D *ᵥ c_q) i = q.eval (x i) := congr_fun hc_q i; rw [hqi])
    have hlin := (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hLS_q).trans
      (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
        (isLeastSquaresSol_polyfitAihCoeff (n := n) (ℓ_basis := ℓ_basis) x f)).symm
    have hcc : c_q = c := hinj_D <| by
      simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp] using
        congr_arg (WithLp.ofLp (p := 2)) hlin
    have heval_eq (i : Fin m) : q.eval (x i) = P.derivative.eval (x i) := by
      have hqi : (D *ᵥ c_q) i = q.eval (x i) := congr_fun hc_q i
      have hev := mulVec_arnoldiDerivSubmatrix_apply_eq_eval_derivative
        (ℓ_basis := ℓ_basis) x c 0 i
      rw [← polyfitAihCoeff_def] at hev; rw [← hqi, hcc, hev]
    have hdiff : q - P.derivative ∈ Polynomial.degreeLT 𝕜 n := Submodule.sub_mem _ hq hP_mem
    rcases n with _ | n'
    · exact sub_eq_zero.mp (eq_zero_of_mem_degreeLT_zero hdiff)
    · refine sub_eq_zero.mp (eq_zero_of_natDegree_lt_card_roots
        (lt_of_lt_of_le (natDegree_lt_of_mem_degreeLT_succ hdiff) hcard_deriv) fun a ha ↦ ?_)
      rcases Finset.mem_image.mp ha with ⟨i, -, rfl⟩; simp [heval_eq i]
  exact ⟨⟨P.derivative, ⟨hP_mem, hP_min⟩, fun q ⟨hq, hminq⟩ ↦ huniq q hq hminq⟩, huniq⟩

/-- **Exact Fundamental Theorem of Calculus recovery (`polyfitAih`)** on `Polynomial.degreeLT ℝ n`.
-/
theorem polyfitAih_ftc_recovery {m n ℓ_basis : ℕ} {x : Fin m → ℝ}
    (hcard_basis : n + 1 ≤ (ℓ_basis + 1) * (Finset.univ.image x).card)
    (hcard_deriv : n ≤ (Finset.univ.image x).card)
    {f₀ : ℝ[X]} (hf₀ : f₀ ∈ Polynomial.degreeLT ℝ n) (a : ℝ) :
    let f : Fin m → ℝ := fun i ↦ f₀.eval (x i)
    let P : ℝ[X] := ∑ k : Fin (n + 1), Polynomial.C (polyfitAihCoeff x n ℓ_basis f k) *
      arnoldiBasisPoly (confluentArnoldiH x n ℓ_basis) k
    let g_approx : ℝ → ℝ := fun t ↦ P.eval t - P.eval a
    P.derivative = f₀ ∧ g_approx a = 0 ∧
      (∀ t : ℝ, HasDerivAt g_approx (f₀.eval t) t ∧ deriv g_approx t = f₀.eval t) ∧
      (∀ t : ℝ, g_approx t = ∫ τ in a..t, f₀.eval τ) := by
  dsimp only; let f : Fin m → ℝ := fun i ↦ f₀.eval (x i)
  let P : ℝ[X] := ∑ k : Fin (n + 1), Polynomial.C (polyfitAihCoeff x n ℓ_basis f k) *
    arnoldiBasisPoly (confluentArnoldiH x n ℓ_basis) k
  let g_approx : ℝ → ℝ := fun t ↦ P.eval t - P.eval a
  have hf₀_min : ∀ r ∈ Polynomial.degreeLT ℝ n,
      ∑ i : Fin m, ‖f₀.eval (x i) - f i‖ ^ 2 ≤ ∑ i : Fin m, ‖r.eval (x i) - f i‖ ^ 2 :=
    fun r _ ↦ by
      rw [show (∑ i : Fin m, ‖f₀.eval (x i) - f i‖ ^ 2) = 0 from
        Finset.sum_eq_zero fun i _ ↦ by simp [f]]
      positivity
  have hPderiv : P.derivative = f₀ :=
    ((existsUnique_min_residual_polyfitAih hcard_basis hcard_deriv f).2 f₀ hf₀ hf₀_min).symm
  have hhasDeriv (t : ℝ) : HasDerivAt g_approx (f₀.eval t) t := by
    simpa only [hPderiv] using (P.hasDerivAt t).sub_const (P.eval a)
  exact ⟨hPderiv, sub_self _, fun t ↦ ⟨hhasDeriv t, (hhasDeriv t).deriv⟩, fun t ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ (hPderiv ▸ P.hasDerivAt τ : HasDerivAt (fun s ↦ P.eval s) (f₀.eval τ) τ))
      (f₀.continuous.intervalIntegrable a t)).symm⟩

/-- On `twoIntervalGrid (-1) (-1/10) (1/10) 1 m`, every node is nonzero and `Real.sign` takes `-1`
on the first `m` nodes and `+1` on the remaining `m` nodes. -/
theorem twoIntervalGrid_sign_apply (m : ℕ) (i : Fin (2 * m)) :
    let x := twoIntervalGrid (-1) (-1 / 10) (1 / 10) 1 m
    x i ≠ 0 ∧ Real.sign (x i) = if (i : ℕ) < m then -1 else 1 := by
  dsimp only; let x := twoIntervalGrid (-1) (-1 / 10) (1 / 10) 1 m
  by_cases hi : (i : ℕ) < m
  · have hmem := equidistantGrid_mem_Icc (a := (-1 : ℝ)) (b := -1 / 10) (by norm_num) m
      ⟨(i : ℕ), hi⟩
    have hneg : x i < 0 := by
      rw [show x i = equidistantGrid (-1) (-1 / 10) m ⟨(i : ℕ), hi⟩ from
        twoIntervalGrid_of_lt _ _ _ _ hi]; linarith [hmem.2]
    exact ⟨hneg.ne, by rw [ite_eq_left hi, Real.sign_of_neg hneg]⟩
  · have hge : m ≤ (i : ℕ) := Nat.le_of_not_lt hi
    have hmem := equidistantGrid_mem_Icc (a := (1 / 10 : ℝ)) (b := 1) (by norm_num) m
      ⟨(i : ℕ) - m, by omega⟩
    have hpos : 0 < x i := by
      rw [show x i = equidistantGrid (1 / 10) 1 m ⟨(i : ℕ) - m, by omega⟩ from
        twoIntervalGrid_of_ge _ _ _ _ hge]; linarith [hmem.1]
    exact ⟨hpos.ne', by rw [ite_eq_right hi, Real.sign_of_pos hpos]⟩

/-- **Example 7 (Two-interval indefinite integral of `Real.sign` via `polyfitAih`)**. -/
theorem twoInterval_sign_polyfitAih_leastSquares {m n : ℕ} (hm : 2 ≤ m) (hn : n ≤ 2 * m)
    (a : ℝ) :
    let x := twoIntervalGrid (-1) (-1 / 10) (1 / 10) 1 m
    let f : Fin (2 * m) → ℝ := fun i ↦ Real.sign (x i)
    let P : ℝ[X] := ∑ k : Fin (n + 1),
      Polynomial.C (polyfitAihCoeff x n 1 f k) * arnoldiBasisPoly (confluentArnoldiH x n 1) k
    let g_approx : ℝ → ℝ := fun t ↦ P.eval t - P.eval a
    Function.Injective (arnoldiDerivSubmatrix x n 1).mulVec ∧
      Matrix.IsLeastSquaresSol (arnoldiDerivSubmatrix x n 1) (WithLp.toLp 2 f)
        (WithLp.toLp 2 ((arnoldiDerivSubmatrix x n 1).pinv *ᵥ f)) ∧
      P.derivative ∈ Polynomial.degreeLT ℝ n ∧
      (∃! q : ℝ[X], q ∈ Polynomial.degreeLT ℝ n ∧ ∀ r ∈ Polynomial.degreeLT ℝ n,
        ∑ i : Fin (2 * m), (q.eval (x i) - Real.sign (x i)) ^ 2 ≤
          ∑ i : Fin (2 * m), (r.eval (x i) - Real.sign (x i)) ^ 2) ∧
      (∀ r ∈ Polynomial.degreeLT ℝ n,
        ∑ i : Fin (2 * m), (P.derivative.eval (x i) - (if (i : ℕ) < m then -1 else 1)) ^ 2 ≤
          ∑ i : Fin (2 * m), (r.eval (x i) - (if (i : ℕ) < m then -1 else 1)) ^ 2) ∧
      g_approx a = 0 ∧ (∀ t : ℝ, g_approx t = ∫ τ in a..t, P.derivative.eval τ) := by
  dsimp only; let x := twoIntervalGrid (-1) (-1 / 10) (1 / 10) 1 m
  let f : Fin (2 * m) → ℝ := fun i ↦ Real.sign (x i)
  let P : ℝ[X] := ∑ k : Fin (n + 1),
    Polynomial.C (polyfitAihCoeff x n 1 f k) * arnoldiBasisPoly (confluentArnoldiH x n 1) k
  have hmono := strictMono_twoIntervalGrid (a₁ := (-1 : ℝ)) (b₁ := -1 / 10) (a₂ := 1 / 10)
    (b₂ := 1) (m := m) (by norm_num) (by norm_num) (by norm_num) hm
  have hcard_img : (Finset.univ.image x).card = 2 * m := by
    rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_fin]
  have hcard_basis : n + 1 ≤ (1 + 1) * (Finset.univ.image x).card := by rw [hcard_img]; omega
  have hcard_deriv : n ≤ (Finset.univ.image x).card := by rw [hcard_img]; omega
  obtain ⟨hP_mem, hP_min⟩ := polyfitAih_derivative_minimizes_residual hcard_basis f
  obtain ⟨⟨q₀, hq₀, hq₀_uniq⟩, _⟩ := existsUnique_min_residual_polyfitAih hcard_basis hcard_deriv f
  have hnorm_eq (q : ℝ[X]) : (∑ i : Fin (2 * m), ‖q.eval (x i) - f i‖ ^ 2) =
      ∑ i : Fin (2 * m), (q.eval (x i) - Real.sign (x i)) ^ 2 := by
    simp [Real.norm_eq_abs, sq_abs, f]
  have hsign (i : Fin (2 * m)) : Real.sign (x i) = if (i : ℕ) < m then -1 else 1 :=
    (twoIntervalGrid_sign_apply m i).2
  refine ⟨mulVec_arnoldiDerivSubmatrix_injective hcard_basis hcard_deriv,
    isLeastSquaresSol_polyfitAihCoeff (n := n) (ℓ_basis := 1) x f, hP_mem,
    ⟨q₀, ⟨hq₀.1, fun r hr ↦ by simpa only [hnorm_eq] using hq₀.2 r hr⟩,
      fun q ⟨hq, hminq⟩ ↦ hq₀_uniq q ⟨hq, fun r hr ↦ by simpa only [hnorm_eq] using hminq r hr⟩⟩,
    fun r hr ↦ by
      have h := hP_min r hr; simp only [hnorm_eq, hsign] at h; exact h,
    sub_self _, fun t ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ P.hasDerivAt τ)
      (P.derivative.continuous.intervalIntegrable a t)).symm⟩

/-- Two-interval specialization of `polyfitAih_ftc_recovery`. -/
theorem twoInterval_ftc_recovery {m n : ℕ} (hm : 2 ≤ m) (hn : n ≤ 2 * m)
    {f₀ : ℝ[X]} (hf₀ : f₀ ∈ Polynomial.degreeLT ℝ n) (a : ℝ) :
    let x := twoIntervalGrid (-1) (-1 / 10) (1 / 10) 1 m
    let f : Fin (2 * m) → ℝ := fun i ↦ f₀.eval (x i)
    let P : ℝ[X] := ∑ k : Fin (n + 1),
      Polynomial.C (polyfitAihCoeff x n 1 f k) * arnoldiBasisPoly (confluentArnoldiH x n 1) k
    let g_approx : ℝ → ℝ := fun t ↦ P.eval t - P.eval a
    P.derivative = f₀ ∧ g_approx a = 0 ∧
      (∀ t : ℝ, HasDerivAt g_approx (f₀.eval t) t ∧ deriv g_approx t = f₀.eval t) ∧
      (∀ t : ℝ, g_approx t = ∫ τ in a..t, f₀.eval τ) := by
  have hmono := strictMono_twoIntervalGrid (a₁ := (-1 : ℝ)) (b₁ := -1 / 10)
    (a₂ := 1 / 10) (b₂ := 1) (by norm_num) (by norm_num) (by norm_num) hm
  have hcard_img : (Finset.univ.image (twoIntervalGrid (-1) (-1 / 10) (1 / 10) 1 m)).card =
      2 * m := by rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_fin]
  exact polyfitAih_ftc_recovery (ℓ_basis := 1) (by rw [hcard_img]; omega)
    (by rw [hcard_img]; omega) hf₀ a

end IndefiniteIntegral

end Papers.arxiv_2207_01852
