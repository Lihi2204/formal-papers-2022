module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fruzsina J. Agocs, Alex H. Barnett, "An
   Adaptive Spectral Method for Oscillatory Second-Order Linear ODEs with Frequency-Independent
   Cost", arXiv:2212.06924, https://arxiv.org/abs/2212.06924, DOI:
   https://doi.org/10.1137/23m1546609. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BarycentricLagrange
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Spectral Method, Chebyshev Differentiation, and Adaptive Stepsize Selection (`arXiv:2212.06924`)

This module formalizes the Chebyshev–Lobatto spectral discretization, Riccati defect correction on
a Chebyshev grid, Clenshaw–Curtis definite quadrature over `[tᵢ, tᵢ + h]`, direct spectral
collocation (including the `(n + 3) × (n + 1)` stacked system), adaptive stepsize and step-type
selection rules, and oscillatory condition number from Fruzsina J. Agocs and Alex H. Barnett,
*An Adaptive Spectral Method for Oscillatory Second-Order Linear ODEs with Frequency-Independent
Cost* (`arXiv:2212.06924`).

## Main declarations

* `Papers.arxiv_2212_06924.scaledChebNode`: Chebyshev–Lobatto nodes scaled to $[t_i, t_i + h]$,
  together with endpoint evaluations, interval containment, strict anti-monotonicity, and
  injectivity.
* `Papers.arxiv_2212_06924.chebDiffMatrix`, `Papers.arxiv_2212_06924.scaledChebDiffMatrix`:
  Trefethen's $(n + 1) \times (n + 1)$ Chebyshev differentiation matrix $\tilde{D}_n$ and scaled
  matrix $D_n = (2/h) \tilde{D}_n$, proved equal to derivatives of Lagrange basis polynomials,
  having zero row sums, and exact on polynomials of degree at most $n$ (over $\mathbb{R}$ and
  $\mathbb{C}$).
* `Papers.arxiv_2212_06924.discreteRiccatiResidual`,
  `Papers.arxiv_2212_06924.discreteRiccatiIter`: discretized Riccati residual and defect
  correction iteration on the Chebyshev grid, with exact zero-residual and fixed-point invariance
  for constant frequency $\omega$ and zero damping $\gamma = 0$.
* `Papers.arxiv_2212_06924.scaledClenshawCurtisQuadrature`,
  `Papers.arxiv_2212_06924.scaledClenshawCurtisQuadrature_eval`: Clenshaw–Curtis definite
  quadrature rescaled to $[t_i, t_i + h]$ and proved exact on polynomials of degree at most $n$.
* `Papers.arxiv_2212_06924.spectralCollocationMatrix`,
  `Papers.arxiv_2212_06924.stackedCollocationMatrix`: direct spectral collocation operator
  $F_n = D_n^2 + 2\,\mathrm{diag}(\gamma) D_n + \mathrm{diag}(\omega^2)$ and stacked
  $(n + 3) \times (n + 1)$ IVP collocation system with polynomial exactness and endpoint
  initial-condition/upper-end readout identities.
* `Papers.arxiv_2212_06924.hOscIni`, `Papers.arxiv_2212_06924.hSloIni`,
  `Papers.arxiv_2212_06924.halfChebNode`, `Papers.arxiv_2212_06924.scaledChebInterpolant`,
  `Papers.arxiv_2212_06924.halfNodeInterpError`, `Papers.arxiv_2212_06924.refineOscStep`,
  `Papers.arxiv_2212_06924.refineSloStep`, `Papers.arxiv_2212_06924.StepType`,
  `Papers.arxiv_2212_06924.chooseAsymptoticStep`, `Papers.arxiv_2212_06924.chooseStepType`:
  initial stepsize estimates, half-node Chebyshev interpolation error, stepsize refinement rules,
  and the adaptive step-type selection characterization.
* `Papers.arxiv_2212_06924.conditionNumber`, `Papers.arxiv_2212_06924.minAchievableError`:
  oscillatory phase condition number $\kappa(t)$ and finite-precision accuracy floor, verified on
  the linear-phase model $z(t) = i\omega_0 t$.

## Source correspondence

`main-expanded.tex`:
* Sections 2.2–2.3: `scaledChebNode`, `chebDiffMatrix`, `scaledChebDiffMatrix`,
  `chebDiffMatrix_eq_eval_derivative_basis`, `chebDiffMatrix_mulVec_eval`,
  `scaledChebDiffMatrix_mulVec_eval`, `discreteRiccatiResidual`, `discreteRiccatiIter`,
  `scaledClenshawCurtisQuadrature`, `scaledClenshawCurtisQuadrature_eval`, and
  constant-$\omega$ zero-residual theorems (`discreteRiccatiResidual_const_zero`,
  `discreteRiccatiIter_const_eq_zero_iter`).
* Section 2.5: `spectralCollocationMatrix`, `spectralCollocationMatrix_mulVec_eval`,
  `scaledChebNode_endpoints_eval`, `stackedCollocationMatrix`,
  `stackedCollocationMatrix_mulVec_eval`.
* Section 2.6: `hOscIni`, `hSloIni`, `halfChebNode`, `scaledChebInterpolant`,
  `halfNodeInterpError`, `refineOscStep`, `refineSloStep`, `StepType`, `chooseAsymptoticStep`,
  `chooseStepType`, and `chooseStepType_eq_oscillatory_iff`.
* Section 4: `conditionNumber`, `minAchievableError`, and `conditionNumber_linearPhase_one`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2212_06924

/-! ### Chebyshev–Lobatto nodes and Trefethen differentiation matrix -/

section ChebyshevDifferentiation

/-- Chebyshev–Lobatto nodes scaled to $[t_i, t_i + h]$:
$\tau_l = t_i + \frac{h}{2}[1 + \cos(l\pi / n)]$ for $l = 0, \dots, n$. -/
noncomputable def scaledChebNode (tᵢ h : ℝ) (n : ℕ) (l : Fin (n + 1)) : ℝ :=
  tᵢ + (h / 2) * (1 + Polynomial.Chebyshev.clenshawCurtisNode n l)

/-- Definitional unfolding of `scaledChebNode`. -/
theorem scaledChebNode_def (tᵢ h : ℝ) (n : ℕ) (l : Fin (n + 1)) :
    scaledChebNode tᵢ h n l =
      tᵢ + (h / 2) * (1 + Polynomial.Chebyshev.clenshawCurtisNode n l) := by
  rfl

/-- Affine-map expression for `scaledChebNode` in terms of `clenshawCurtisNode`. -/
theorem scaledChebNode_eq_affine (tᵢ h : ℝ) (n : ℕ) (l : Fin (n + 1)) :
    scaledChebNode tᵢ h n l =
      (tᵢ + h / 2) + (h / 2) * Polynomial.Chebyshev.clenshawCurtisNode n l := by
  rw [scaledChebNode_def]
  ring

/-- The zeroth scaled Chebyshev–Lobatto node is the right endpoint `tᵢ + h`. -/
@[simp, grind =]
theorem scaledChebNode_zero (tᵢ h : ℝ) (n : ℕ) :
    scaledChebNode tᵢ h n 0 = tᵢ + h := by
  rw [scaledChebNode_def, Polynomial.Chebyshev.clenshawCurtisNode_zero]
  ring

/-- For `1 ≤ n`, the final scaled Chebyshev–Lobatto node (`l = n`) is the left endpoint `tᵢ`. -/
@[simp, grind =]
theorem scaledChebNode_last (tᵢ h : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    scaledChebNode tᵢ h n ⟨n, Nat.lt_succ_self n⟩ = tᵢ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  rw [scaledChebNode_def, Polynomial.Chebyshev.clenshawCurtisNode_eq_cos]
  have hang : ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) : ℝ) * Real.pi / n = Real.pi := by
    dsimp only
    field_simp [hn0]
  rw [hang, Real.cos_pi]
  ring

/-- For `0 ≤ h`, every scaled Chebyshev–Lobatto node lies in `[tᵢ, tᵢ + h]`. -/
theorem scaledChebNode_mem_Icc (tᵢ : ℝ) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) (l : Fin (n + 1)) :
    scaledChebNode tᵢ h n l ∈ Set.Icc tᵢ (tᵢ + h) := by
  have hmem := Polynomial.Chebyshev.clenshawCurtisNode_mem_Icc n l
  rw [Set.mem_Icc] at hmem
  rw [scaledChebNode_def, Set.mem_Icc]
  constructor <;> nlinarith

/-- For `0 < h`, the scaled Chebyshev–Lobatto nodes are strictly decreasing in index `l`. -/
theorem strictAnti_scaledChebNode (tᵢ : ℝ) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    StrictAnti (scaledChebNode tᵢ h n) := by
  intro i j hij
  rw [scaledChebNode_def, scaledChebNode_def]
  have hlt := Polynomial.Chebyshev.strictAnti_clenshawCurtisNode n hij
  nlinarith

/-- For `h ≠ 0`, the scaled Chebyshev–Lobatto nodes are pairwise distinct. -/
theorem injective_scaledChebNode (tᵢ : ℝ) {h : ℝ} (hh : h ≠ 0) (n : ℕ) :
    Function.Injective (scaledChebNode tᵢ h n) := by
  intro i j hij
  rw [scaledChebNode_def, scaledChebNode_def] at hij
  have hhalf : h / 2 ≠ 0 := div_ne_zero hh two_ne_zero
  have hnode : Polynomial.Chebyshev.clenshawCurtisNode n i =
      Polynomial.Chebyshev.clenshawCurtisNode n j := by
    have h1 : (h / 2) * (1 + Polynomial.Chebyshev.clenshawCurtisNode n i) =
        (h / 2) * (1 + Polynomial.Chebyshev.clenshawCurtisNode n j) := by linarith
    have h2 : 1 + Polynomial.Chebyshev.clenshawCurtisNode n i =
        1 + Polynomial.Chebyshev.clenshawCurtisNode n j := mul_left_cancel₀ hhalf h1
    linarith
  exact Polynomial.Chebyshev.injective_clenshawCurtisNode n hnode

/-- Endpoint-doubled Chebyshev differentiation weights: `c 0 = c n = 2`, and `c i = 1` for
`0 < i < n`. -/
def chebDiffWeight (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  if (i : ℕ) = 0 ∨ (i : ℕ) = n then 2 else 1

/-- Definitional unfolding of `chebDiffWeight`. -/
theorem chebDiffWeight_def (n : ℕ) (i : Fin (n + 1)) :
    chebDiffWeight n i = if (i : ℕ) = 0 ∨ (i : ℕ) = n then 2 else 1 := by
  rfl

/-- `chebDiffWeight n i` is strictly positive. -/
theorem chebDiffWeight_pos (n : ℕ) (i : Fin (n + 1)) : 0 < chebDiffWeight n i := by
  rw [chebDiffWeight_def]
  split_ifs <;> norm_num

/-- `chebDiffWeight n i` is nonzero. -/
theorem chebDiffWeight_ne_zero (n : ℕ) (i : Fin (n + 1)) : chebDiffWeight n i ≠ 0 :=
  (chebDiffWeight_pos n i).ne'

private lemma clenshawCurtisBarycentricWeight_eq_div_chebDiffWeight (n : ℕ) (i : Fin (n + 1)) :
    Polynomial.Chebyshev.clenshawCurtisBarycentricWeight n i =
      (-1 : ℝ) ^ (i : ℕ) / chebDiffWeight n i := by
  rw [Polynomial.Chebyshev.clenshawCurtisBarycentricWeight_def, chebDiffWeight_def]
  split_ifs <;> ring

/-- Trefethen's standard `(n + 1) × (n + 1)` Chebyshev differentiation matrix $\tilde{D}_n$ on the
Chebyshev–Lobatto nodes `clenshawCurtisNode n`: off-diagonal entries are
`(c i / c j) * (-1) ^ (i + j) / (x_i - x_j)` and diagonal entries equal the negated sum of the
off-diagonal entries in the same row. -/
noncomputable def chebDiffMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      -∑ k ∈ Finset.univ.erase i,
        (chebDiffWeight n i / chebDiffWeight n k) * (-1 : ℝ) ^ ((i : ℕ) + (k : ℕ)) /
          (Polynomial.Chebyshev.clenshawCurtisNode n i -
            Polynomial.Chebyshev.clenshawCurtisNode n k)
    else
      (chebDiffWeight n i / chebDiffWeight n j) * (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) /
        (Polynomial.Chebyshev.clenshawCurtisNode n i -
          Polynomial.Chebyshev.clenshawCurtisNode n j)

/-- Definitional unfolding of `chebDiffMatrix`. -/
theorem chebDiffMatrix_def (n : ℕ) :
    chebDiffMatrix n = Matrix.of fun i j ↦
      if i = j then
        -∑ k ∈ Finset.univ.erase i,
          (chebDiffWeight n i / chebDiffWeight n k) * (-1 : ℝ) ^ ((i : ℕ) + (k : ℕ)) /
            (Polynomial.Chebyshev.clenshawCurtisNode n i -
              Polynomial.Chebyshev.clenshawCurtisNode n k)
      else
        (chebDiffWeight n i / chebDiffWeight n j) * (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) /
          (Polynomial.Chebyshev.clenshawCurtisNode n i -
            Polynomial.Chebyshev.clenshawCurtisNode n j) := by
  rfl

/-- Off-diagonal entry formula for `chebDiffMatrix`. -/
theorem chebDiffMatrix_apply_of_ne (n : ℕ) {i j : Fin (n + 1)} (hij : i ≠ j) :
    chebDiffMatrix n i j =
      (chebDiffWeight n i / chebDiffWeight n j) * (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) /
        (Polynomial.Chebyshev.clenshawCurtisNode n i -
          Polynomial.Chebyshev.clenshawCurtisNode n j) := by
  rw [chebDiffMatrix_def, Matrix.of_apply, ite_eq_right hij]

/-- Diagonal entries of `chebDiffMatrix` equal the negated sum of the off-diagonal entries in
that row. -/
theorem chebDiffMatrix_apply_diag (n : ℕ) (i : Fin (n + 1)) :
    chebDiffMatrix n i i = -∑ k ∈ Finset.univ.erase i, chebDiffMatrix n i k := by
  rw [chebDiffMatrix_def, Matrix.of_apply, ite_eq_left rfl]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hik : i ≠ k := (Finset.mem_erase.mp hk).1.symm
  exact (chebDiffMatrix_apply_of_ne n hik).symm

/-- Every row of `chebDiffMatrix n` sums to `0`. -/
theorem sum_chebDiffMatrix_row (n : ℕ) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), chebDiffMatrix n i j = 0 := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ chebDiffMatrix n i j) (Finset.mem_univ i),
    chebDiffMatrix_apply_diag, neg_add_cancel]

/-- `chebDiffMatrix n` annihilates every real constant vector. -/
@[simp]
theorem chebDiffMatrix_mulVec_const (n : ℕ) (c : ℝ) :
    chebDiffMatrix n *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  calc ∑ j : Fin (n + 1), chebDiffMatrix n i j * c
      = (∑ j : Fin (n + 1), chebDiffMatrix n i j) * c := (Finset.sum_mul _ _ _).symm
    _ = 0 * c := by rw [sum_chebDiffMatrix_row]
    _ = 0 := zero_mul c

/-- Complex lift of `chebDiffMatrix n` annihilates every complex constant vector. -/
@[simp]
theorem chebDiffMatrix_map_ofReal_mulVec_const (n : ℕ) (c : ℂ) :
    (chebDiffMatrix n).map Complex.ofReal *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
  calc ∑ j : Fin (n + 1), (chebDiffMatrix n i j : ℂ) * c
      = ((∑ j : Fin (n + 1), chebDiffMatrix n i j : ℝ) : ℂ) * c := by
          rw [← Finset.sum_mul]
          push_cast
          rfl
    _ = ((0 : ℝ) : ℂ) * c := by rw [sum_chebDiffMatrix_row]
    _ = 0 := by simp

private lemma eval_derivative_basis_clenshawCurtisNode_of_ne {n : ℕ} (hn : 1 ≤ n)
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    (Lagrange.basis Finset.univ (Polynomial.Chebyshev.clenshawCurtisNode n) j).derivative.eval
        (Polynomial.Chebyshev.clenshawCurtisNode n i) =
      chebDiffMatrix n i j := by
  let x := Polynomial.Chebyshev.clenshawCurtisNode n
  let w := Lagrange.barycentricWeight Finset.univ x
  let P := Lagrange.nodalPoly Finset.univ x
  let ℓ := Lagrange.basis Finset.univ x
  have hpoly : (Polynomial.X - Polynomial.C (x j)) * ℓ j = Polynomial.C (w j) * P := by
    refine Polynomial.funext fun t ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Lagrange.mul_eval_basis_eq_barycentricWeight_mul_nodalPoly (Finset.mem_univ j) t
  let Q : ℝ[X] := ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (x k))
  have hP_split : P = (Polynomial.X - Polynomial.C (x i)) * Q := by
    dsimp only [P, Q]
    rw [Lagrange.nodalPoly_def]
    exact (Finset.mul_prod_erase Finset.univ (fun k ↦ Polynomial.X - Polynomial.C (x k))
      (Finset.mem_univ i)).symm
  have hP_deriv_val : P.derivative.eval (x i) = (w i)⁻¹ := by
    have hdP := congrArg Polynomial.derivative hP_split
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul] at hdP
    have hevP := congrArg (Polynomial.eval (x i)) hdP
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, add_zero] at hevP
    have hQ : Q.eval (x i) = ∏ k ∈ Finset.univ.erase i, (x i - x k) := by
      simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
    have hwi : w i = (∏ k ∈ Finset.univ.erase i, (x i - x k))⁻¹ :=
      Lagrange.barycentricWeight_def Finset.univ x i
    rw [hevP, hQ, hwi, inv_inv]
  have hd_poly := congrArg Polynomial.derivative hpoly
  rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul, Polynomial.derivative_C_mul] at hd_poly
  have hev := congrArg (Polynomial.eval (x i)) hd_poly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hev
  have hlj : (ℓ j).eval (x i) = 0 :=
    Lagrange.eval_basis_of_ne hij.symm (Finset.mem_univ i)
  rw [hlj, zero_add, hP_deriv_val] at hev
  have hw_ratio : w j * (w i)⁻¹ =
      (chebDiffWeight n i / chebDiffWeight n j) * (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) := by
    dsimp only [w]
    rw [Polynomial.Chebyshev.barycentricWeight_clenshawCurtisNode hn j,
      Polynomial.Chebyshev.barycentricWeight_clenshawCurtisNode hn i,
      clenshawCurtisBarycentricWeight_eq_div_chebDiffWeight n j,
      clenshawCurtisBarycentricWeight_eq_div_chebDiffWeight n i]
    have hscale : ((2 : ℝ) ^ (n - 1) / (n : ℝ)) ≠ 0 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      positivity
    have hci : chebDiffWeight n i ≠ 0 := chebDiffWeight_ne_zero n i
    have hcj : chebDiffWeight n j ≠ 0 := chebDiffWeight_ne_zero n j
    field_simp [hscale, hci, hcj]
    rw [← pow_add, show (i : ℕ) + ((i : ℕ) + (j : ℕ)) = 2 * (i : ℕ) + (j : ℕ) by omega,
      pow_add, pow_mul]
    norm_num
  have hdiff_ne : x i - x j ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hij (Polynomial.Chebyshev.injective_clenshawCurtisNode n h)
  rw [chebDiffMatrix_apply_of_ne n hij]
  apply mul_left_cancel₀ hdiff_ne
  rw [mul_div_cancel₀ _ hdiff_ne, hev, hw_ratio]

/-- Every entry `(i, j)` of `chebDiffMatrix n` equals the derivative of the `j`-th Lagrange
basis polynomial at the `i`-th Chebyshev–Lobatto node `clenshawCurtisNode n i`. -/
theorem chebDiffMatrix_eq_eval_derivative_basis {n : ℕ} (hn : 1 ≤ n) (i j : Fin (n + 1)) :
    chebDiffMatrix n i j =
      (Lagrange.basis Finset.univ (Polynomial.Chebyshev.clenshawCurtisNode n) j).derivative.eval
        (Polynomial.Chebyshev.clenshawCurtisNode n i) := by
  by_cases hij : i = j
  · subst hij
    rw [chebDiffMatrix_apply_diag]
    have hsum_basis : ∑ k : Fin (n + 1),
        Lagrange.basis Finset.univ (Polynomial.Chebyshev.clenshawCurtisNode n) k = 1 :=
      Lagrange.sum_basis (Polynomial.Chebyshev.injective_clenshawCurtisNode n).injOn
        Finset.univ_nonempty
    have hderiv := congrArg Polynomial.derivative hsum_basis
    rw [map_sum, Polynomial.derivative_one] at hderiv
    have hev := congrArg (Polynomial.eval (Polynomial.Chebyshev.clenshawCurtisNode n i)) hderiv
    rw [Polynomial.eval_finsetSum, Polynomial.eval_zero,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hev
    have hoff : ∑ k ∈ Finset.univ.erase i,
        (Lagrange.basis Finset.univ (Polynomial.Chebyshev.clenshawCurtisNode n) k).derivative.eval
          (Polynomial.Chebyshev.clenshawCurtisNode n i) =
        ∑ k ∈ Finset.univ.erase i, chebDiffMatrix n i k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hk).1.symm
      exact eval_derivative_basis_clenshawCurtisNode_of_ne hn hik
    rw [hoff] at hev
    linarith
  · exact (eval_derivative_basis_clenshawCurtisNode_of_ne hn hij).symm

/-- Scaled Chebyshev differentiation matrix $D_n = (2 / h) \tilde{D}_n$ on $[t_i, t_i + h]$. -/
noncomputable def scaledChebDiffMatrix (h : ℝ) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (2 / h) • chebDiffMatrix n

/-- Definitional unfolding of `scaledChebDiffMatrix`. -/
theorem scaledChebDiffMatrix_def (h : ℝ) (n : ℕ) :
    scaledChebDiffMatrix h n = (2 / h) • chebDiffMatrix n := by
  rfl

/-- Entrywise formula for `scaledChebDiffMatrix`. -/
@[simp, grind =]
theorem scaledChebDiffMatrix_apply (h : ℝ) (n : ℕ) (i j : Fin (n + 1)) :
    scaledChebDiffMatrix h n i j = (2 / h) * chebDiffMatrix n i j := by
  rfl

/-- Every row of `scaledChebDiffMatrix h n` sums to `0`. -/
theorem sum_scaledChebDiffMatrix_row (h : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), scaledChebDiffMatrix h n i j = 0 := by
  simp_rw [scaledChebDiffMatrix_apply, ← Finset.mul_sum, sum_chebDiffMatrix_row, mul_zero]

/-- `scaledChebDiffMatrix h n` annihilates every real constant vector. -/
@[simp]
theorem scaledChebDiffMatrix_mulVec_const (h : ℝ) (n : ℕ) (c : ℝ) :
    scaledChebDiffMatrix h n *ᵥ (fun _ ↦ c) = 0 := by
  rw [scaledChebDiffMatrix_def, Matrix.smul_mulVec, chebDiffMatrix_mulVec_const, smul_zero]

/-- Complex lift of `scaledChebDiffMatrix h n` annihilates every complex constant vector. -/
@[simp]
theorem scaledChebDiffMatrix_map_ofReal_mulVec_const (h : ℝ) (n : ℕ) (c : ℂ) :
    (scaledChebDiffMatrix h n).map Complex.ofReal *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, scaledChebDiffMatrix_apply, Pi.zero_apply]
  calc ∑ j : Fin (n + 1), ((2 / h * chebDiffMatrix n i j : ℝ) : ℂ) * c
      = ((∑ j : Fin (n + 1), 2 / h * chebDiffMatrix n i j : ℝ) : ℂ) * c := by
          rw [← Finset.sum_mul]
          push_cast
          rfl
    _ = ((0 : ℝ) : ℂ) * c := by
          rw [← Finset.mul_sum, sum_chebDiffMatrix_row, mul_zero]
    _ = 0 := by simp

/-- For `1 ≤ n` and `h ≠ 0`, `scaledChebDiffMatrix h n` equals the Lagrange nodal differentiation
matrix on the scaled nodes `scaledChebNode tᵢ h n`. -/
theorem scaledChebDiffMatrix_eq_eval_derivative_basis (tᵢ : ℝ) {h : ℝ} (hh : h ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) (i j : Fin (n + 1)) :
    scaledChebDiffMatrix h n i j =
      (Lagrange.basis Finset.univ (scaledChebNode tᵢ h n) j).derivative.eval
        (scaledChebNode tᵢ h n i) := by
  have hdt : h / 2 ≠ 0 := div_ne_zero hh two_ne_zero
  have hfun : scaledChebNode tᵢ h n =
      fun k ↦ (tᵢ + h / 2) + (h / 2) * Polynomial.Chebyshev.clenshawCurtisNode n k :=
    funext (scaledChebNode_eq_affine tᵢ h n)
  rw [hfun, Lagrange.eval_derivative_basis_affine hdt j
      (Polynomial.Chebyshev.clenshawCurtisNode n i),
    ← chebDiffMatrix_eq_eval_derivative_basis hn i j, scaledChebDiffMatrix_apply, inv_div]

/-- **Polynomial exactness of `chebDiffMatrix`**: for `1 ≤ n` and every `p : ℝ[X]` of degree at
most `n`, multiplying `chebDiffMatrix n` against the nodal values of `p` yields the exact values
of `p.derivative` at all Chebyshev–Lobatto nodes. -/
theorem chebDiffMatrix_mulVec_eval {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (i : Fin (n + 1)) :
    (chebDiffMatrix n *ᵥ (fun j ↦ p.eval (Polynomial.Chebyshev.clenshawCurtisNode n j))) i =
      p.derivative.eval (Polynomial.Chebyshev.clenshawCurtisNode n i) := by
  have hdeg : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  have hinterp : p = Lagrange.interpolate Finset.univ (Polynomial.Chebyshev.clenshawCurtisNode n)
      (fun j ↦ p.eval (Polynomial.Chebyshev.clenshawCurtisNode n j)) :=
    Lagrange.eq_interpolate (Polynomial.Chebyshev.injective_clenshawCurtisNode n).injOn hdeg
  have hd := congrArg Polynomial.derivative hinterp
  rw [Lagrange.interpolate_apply, map_sum] at hd
  have hev := congrArg (Polynomial.eval (Polynomial.Chebyshev.clenshawCurtisNode n i)) hd
  rw [Polynomial.eval_finsetSum] at hev
  rw [Matrix.mulVec, dotProduct, hev]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    chebDiffMatrix_eq_eval_derivative_basis hn i j, mul_comm]

/-- **Polynomial exactness of `scaledChebDiffMatrix`**: for `1 ≤ n`, `h ≠ 0`, and every
`p : ℝ[X]` of degree at most `n`, `scaledChebDiffMatrix h n` differentiates nodal values of `p`
exactly at every scaled Chebyshev–Lobatto node `scaledChebNode tᵢ h n i`. -/
theorem scaledChebDiffMatrix_mulVec_eval (tᵢ : ℝ) {h : ℝ} (hh : h ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ[X]} (hp : p.natDegree ≤ n) (i : Fin (n + 1)) :
    (scaledChebDiffMatrix h n *ᵥ (fun j ↦ p.eval (scaledChebNode tᵢ h n j))) i =
      p.derivative.eval (scaledChebNode tᵢ h n i) := by
  have hdeg : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  have hinterp : p = Lagrange.interpolate Finset.univ (scaledChebNode tᵢ h n)
      (fun j ↦ p.eval (scaledChebNode tᵢ h n j)) :=
    Lagrange.eq_interpolate (injective_scaledChebNode tᵢ hh n).injOn hdeg
  have hd := congrArg Polynomial.derivative hinterp
  rw [Lagrange.interpolate_apply, map_sum] at hd
  have hev := congrArg (Polynomial.eval (scaledChebNode tᵢ h n i)) hd
  rw [Polynomial.eval_finsetSum] at hev
  rw [Matrix.mulVec, dotProduct, hev]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    scaledChebDiffMatrix_eq_eval_derivative_basis tᵢ hh hn i j, mul_comm]

private lemma basis_map_ofRealHom {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    Lagrange.basis Finset.univ (fun k ↦ (x k : ℂ)) j =
      (Lagrange.basis Finset.univ x j).map Complex.ofRealHom := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.map_prod, Polynomial.map_mul,
    Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, map_inv₀, map_sub]
  rfl

/-- **Complex polynomial exactness of `chebDiffMatrix`**: for `1 ≤ n` and every `p : ℂ[X]` of
degree at most `n`, the complex lift `(chebDiffMatrix n).map Complex.ofReal` differentiates
nodal values of `p` at `clenshawCurtisNode n` exactly. -/
theorem chebDiffMatrix_map_ofReal_mulVec_eval {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.natDegree ≤ n) (i : Fin (n + 1)) :
    ((chebDiffMatrix n).map Complex.ofReal *ᵥ
        (fun j ↦ p.eval ((Polynomial.Chebyshev.clenshawCurtisNode n j : ℝ) : ℂ))) i =
      p.derivative.eval ((Polynomial.Chebyshev.clenshawCurtisNode n i : ℝ) : ℂ) := by
  let xℂ : Fin (n + 1) → ℂ := fun k ↦ (Polynomial.Chebyshev.clenshawCurtisNode n k : ℂ)
  have hxℂ : Function.Injective xℂ := fun a b hab ↦
    Polynomial.Chebyshev.injective_clenshawCurtisNode n (Complex.ofReal_injective hab)
  have hdeg : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  have hinterp : p = Lagrange.interpolate Finset.univ xℂ (fun j ↦ p.eval (xℂ j)) :=
    Lagrange.eq_interpolate hxℂ.injOn hdeg
  have hd := congrArg Polynomial.derivative hinterp
  rw [Lagrange.interpolate_apply, map_sum] at hd
  have hev := congrArg (Polynomial.eval (xℂ i)) hd
  rw [Polynomial.eval_finsetSum] at hev
  rw [Matrix.mulVec, dotProduct, hev]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbasis_eval : (Lagrange.basis Finset.univ xℂ j).derivative.eval (xℂ i) =
      (chebDiffMatrix n i j : ℂ) := by
    rw [basis_map_ofRealHom (Polynomial.Chebyshev.clenshawCurtisNode n) j,
      Polynomial.derivative_map, Polynomial.eval_map]
    change Polynomial.eval₂ Complex.ofRealHom
        (Complex.ofRealHom (Polynomial.Chebyshev.clenshawCurtisNode n i))
        (Lagrange.basis Finset.univ (Polynomial.Chebyshev.clenshawCurtisNode n) j).derivative =
      Complex.ofRealHom (chebDiffMatrix n i j)
    rw [Polynomial.eval₂_hom, chebDiffMatrix_eq_eval_derivative_basis hn i j]
  rw [Matrix.map_apply, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    hbasis_eval, mul_comm]

/-- **Complex polynomial exactness of `scaledChebDiffMatrix`**: for `1 ≤ n`, `h ≠ 0`, and every
`p : ℂ[X]` of degree at most `n`, `(scaledChebDiffMatrix h n).map Complex.ofReal` differentiates
nodal values of `p` at `scaledChebNode tᵢ h n` exactly. -/
theorem scaledChebDiffMatrix_map_ofReal_mulVec_eval (tᵢ : ℝ) {h : ℝ} (hh : h ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) {p : ℂ[X]} (hp : p.natDegree ≤ n) (i : Fin (n + 1)) :
    ((scaledChebDiffMatrix h n).map Complex.ofReal *ᵥ
        (fun j ↦ p.eval ((scaledChebNode tᵢ h n j : ℝ) : ℂ))) i =
      p.derivative.eval ((scaledChebNode tᵢ h n i : ℝ) : ℂ) := by
  let τℂ : Fin (n + 1) → ℂ := fun k ↦ (scaledChebNode tᵢ h n k : ℂ)
  have hτℂ : Function.Injective τℂ := fun a b hab ↦
    injective_scaledChebNode tᵢ hh n (Complex.ofReal_injective hab)
  have hdeg : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  have hinterp : p = Lagrange.interpolate Finset.univ τℂ (fun j ↦ p.eval (τℂ j)) :=
    Lagrange.eq_interpolate hτℂ.injOn hdeg
  have hd := congrArg Polynomial.derivative hinterp
  rw [Lagrange.interpolate_apply, map_sum] at hd
  have hev := congrArg (Polynomial.eval (τℂ i)) hd
  rw [Polynomial.eval_finsetSum] at hev
  rw [Matrix.mulVec, dotProduct, hev]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbasis_eval : (Lagrange.basis Finset.univ τℂ j).derivative.eval (τℂ i) =
      (scaledChebDiffMatrix h n i j : ℂ) := by
    rw [basis_map_ofRealHom (scaledChebNode tᵢ h n) j, Polynomial.derivative_map,
      Polynomial.eval_map]
    change Polynomial.eval₂ Complex.ofRealHom
        (Complex.ofRealHom (scaledChebNode tᵢ h n i))
        (Lagrange.basis Finset.univ (scaledChebNode tᵢ h n) j).derivative =
      Complex.ofRealHom (scaledChebDiffMatrix h n i j)
    rw [Polynomial.eval₂_hom, scaledChebDiffMatrix_eq_eval_derivative_basis tᵢ hh hn i j]
  rw [Matrix.map_apply, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    hbasis_eval, mul_comm]

end ChebyshevDifferentiation

/-! ### Discrete Riccati defect correction and constant-frequency exactness -/

section DiscreteRiccati

/-- Discretized Riccati residual at Chebyshev node `l` for differentiation matrix `D`:
$R_l = (D \mathbf{x})_l + x_l^2 + 2\gamma_l x_l + \omega_l^2$. -/
noncomputable def discreteRiccatiResidual {n : ℕ}
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (ω γ x : Fin (n + 1) → ℂ)
    (l : Fin (n + 1)) : ℂ :=
  (D.map Complex.ofReal *ᵥ x) l + (x l) ^ 2 + 2 * γ l * x l + (ω l) ^ 2

/-- Definitional unfolding of `discreteRiccatiResidual`. -/
theorem discreteRiccatiResidual_def {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (ω γ x : Fin (n + 1) → ℂ) (l : Fin (n + 1)) :
    discreteRiccatiResidual D ω γ x l =
      (D.map Complex.ofReal *ᵥ x) l + (x l) ^ 2 + 2 * γ l * x l + (ω l) ^ 2 := by
  rfl

/-- Discretized Riccati defect correction iteration on a Chebyshev grid:
$x_l^{(0)} = \mathrm{sign} \cdot i \omega_l$ and
$x_l^{(j+1)} = x_l^{(j)} - R_l^{(j)} / (2 (x_l^{(j)} + \gamma_l))$. -/
noncomputable def discreteRiccatiIter {n : ℕ}
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (ω γ : Fin (n + 1) → ℂ) (sign : ℂ) :
    ℕ → Fin (n + 1) → ℂ
  | 0, l => sign * Complex.I * ω l
  | j + 1, l =>
    let xj := discreteRiccatiIter D ω γ sign j
    xj l - discreteRiccatiResidual D ω γ xj l / (2 * (xj l + γ l))

/-- Base step of `discreteRiccatiIter`. -/
@[simp, grind =]
theorem discreteRiccatiIter_zero {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (ω γ : Fin (n + 1) → ℂ) (sign : ℂ) (l : Fin (n + 1)) :
    discreteRiccatiIter D ω γ sign 0 l = sign * Complex.I * ω l := by
  rfl

/-- Recursive step of `discreteRiccatiIter`. -/
@[simp, grind =]
theorem discreteRiccatiIter_succ {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (ω γ : Fin (n + 1) → ℂ) (sign : ℂ) (j : ℕ) (l : Fin (n + 1)) :
    discreteRiccatiIter D ω γ sign (j + 1) l =
      discreteRiccatiIter D ω γ sign j l -
        discreteRiccatiResidual D ω γ (discreteRiccatiIter D ω γ sign j) l /
          (2 * (discreteRiccatiIter D ω γ sign j l + γ l)) := by
  rfl

/-- **Constant-$\omega$ exact zero residual at iterate $0$**: if $D$ annihilates constant vectors
(row sums are zero), $\omega$ is constant, $\gamma = 0$, and $\mathrm{sign}^2 = 1$ (e.g.
$\mathrm{sign} = \pm 1$), then the discretized Riccati residual at iterate $0$ vanishes identically
at every node. -/
theorem discreteRiccatiResidual_const_zero {n : ℕ}
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hrow : ∀ l : Fin (n + 1), ∑ m : Fin (n + 1), D l m = 0)
    (ω₀ : ℂ) {sign : ℂ} (hsign : sign ^ 2 = 1) (l : Fin (n + 1)) :
    discreteRiccatiResidual D (fun _ ↦ ω₀) 0
        (discreteRiccatiIter D (fun _ ↦ ω₀) 0 sign 0) l = 0 := by
  rw [discreteRiccatiResidual_def]
  have hDx : (D.map Complex.ofReal *ᵥ
      discreteRiccatiIter D (fun _ ↦ ω₀) 0 sign 0) l = 0 := by
    have hconst : discreteRiccatiIter D (fun _ ↦ ω₀) 0 sign 0 =
        fun _ ↦ sign * Complex.I * ω₀ := by
      ext m
      exact discreteRiccatiIter_zero D (fun _ ↦ ω₀) 0 sign m
    rw [hconst, Matrix.mulVec, dotProduct]
    calc ∑ m : Fin (n + 1), (D l m : ℂ) * (sign * Complex.I * ω₀)
        = ((∑ m : Fin (n + 1), D l m : ℝ) : ℂ) * (sign * Complex.I * ω₀) := by
            rw [← Finset.sum_mul]
            push_cast
            rfl
      _ = ((0 : ℝ) : ℂ) * (sign * Complex.I * ω₀) := by rw [hrow l]
      _ = 0 := by simp
  rw [hDx, discreteRiccatiIter_zero]
  simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero, zero_add]
  calc (sign * Complex.I * ω₀) ^ 2 + ω₀ ^ 2
      = (sign ^ 2 * Complex.I ^ 2 + 1) * ω₀ ^ 2 := by ring
    _ = (1 * (-1) + 1) * ω₀ ^ 2 := by rw [hsign, Complex.I_sq]
    _ = 0 := by ring

/-- **Constant-$\omega$ stationarity of the discrete Riccati iteration**: under the same
hypotheses, every iterate $x^{(j)}$ equals $x^{(0)}$. -/
theorem discreteRiccatiIter_const_eq_zero_iter {n : ℕ}
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hrow : ∀ l : Fin (n + 1), ∑ m : Fin (n + 1), D l m = 0)
    (ω₀ : ℂ) {sign : ℂ} (hsign : sign ^ 2 = 1) (j : ℕ) :
    discreteRiccatiIter D (fun _ ↦ ω₀) 0 sign j =
      discreteRiccatiIter D (fun _ ↦ ω₀) 0 sign 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    ext l
    rw [discreteRiccatiIter_succ, ih, discreteRiccatiResidual_const_zero D hrow ω₀ hsign l,
      zero_div, sub_zero]

/-- **Constant-$\omega$ exact zero residual at all iterates $j$**: under the same hypotheses,
the discrete Riccati residual vanishes identically for every iteration $j$ and every node $l$. -/
theorem discreteRiccatiResidual_const_iter_zero {n : ℕ}
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hrow : ∀ l : Fin (n + 1), ∑ m : Fin (n + 1), D l m = 0)
    (ω₀ : ℂ) {sign : ℂ} (hsign : sign ^ 2 = 1) (j : ℕ) (l : Fin (n + 1)) :
    discreteRiccatiResidual D (fun _ ↦ ω₀) 0
        (discreteRiccatiIter D (fun _ ↦ ω₀) 0 sign j) l = 0 := by
  rw [discreteRiccatiIter_const_eq_zero_iter D hrow ω₀ hsign j]
  exact discreteRiccatiResidual_const_zero D hrow ω₀ hsign l

/-- Specialization of constant-$\omega$ exact zero residual to `scaledChebDiffMatrix h n` with
`sign = 1`. -/
theorem discreteRiccatiResidual_scaledChebDiffMatrix_const_zero (h : ℝ) (n : ℕ)
    (ω₀ : ℂ) (j : ℕ) (l : Fin (n + 1)) :
    discreteRiccatiResidual (scaledChebDiffMatrix h n) (fun _ ↦ ω₀) 0
        (discreteRiccatiIter (scaledChebDiffMatrix h n) (fun _ ↦ ω₀) 0 1 j) l = 0 :=
  discreteRiccatiResidual_const_iter_zero (scaledChebDiffMatrix h n)
    (sum_scaledChebDiffMatrix_row h n) ω₀ (one_pow 2) j l

end DiscreteRiccati

/-! ### Direct spectral collocation operator -/

section SpectralCollocation

/-- Direct spectral collocation matrix
$F_n = D_n^2 + 2\,\mathrm{diag}(\gamma) D_n + \mathrm{diag}(\omega^2)$
discretizing $u'' + 2\gamma u' + \omega^2 u = 0$. -/
noncomputable def spectralCollocationMatrix {n : ℕ}
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (γ ω : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  D ^ 2 + (2 : ℝ) • Matrix.diagonal γ * D + Matrix.diagonal (fun l ↦ (ω l) ^ 2)

/-- Definitional unfolding of `spectralCollocationMatrix`. -/
theorem spectralCollocationMatrix_def {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (γ ω : Fin (n + 1) → ℝ) :
    spectralCollocationMatrix D γ ω =
      D ^ 2 + (2 : ℝ) • Matrix.diagonal γ * D + Matrix.diagonal (fun l ↦ (ω l) ^ 2) := by
  rfl

/-- Componentwise expansion of `spectralCollocationMatrix D γ ω *ᵥ u`. -/
@[simp, grind =]
theorem spectralCollocationMatrix_mulVec_apply {n : ℕ}
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (γ ω u : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    (spectralCollocationMatrix D γ ω *ᵥ u) i =
      (D *ᵥ (D *ᵥ u)) i + 2 * γ i * (D *ᵥ u) i + (ω i) ^ 2 * u i := by
  rw [spectralCollocationMatrix_def, Matrix.add_mulVec, Matrix.add_mulVec, pow_two,
    Matrix.smul_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
  ring

/-- **Polynomial exactness of the direct spectral collocation matrix**: for `1 ≤ n`, `h ≠ 0`, and
any `p : ℝ[X]` with `p.natDegree ≤ n`, applying `spectralCollocationMatrix` built from
`scaledChebDiffMatrix h n` to the nodal values of `p` yields the exact differential operator
`p''(τ_i) + 2 γ(τ_i) p'(τ_i) + ω(τ_i)^2 p(τ_i)` at every scaled Chebyshev–Lobatto node `τ_i`. -/
theorem spectralCollocationMatrix_mulVec_eval (tᵢ : ℝ) {h : ℝ} (hh : h ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) (γ ω : ℝ → ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ n) (i : Fin (n + 1)) :
    (spectralCollocationMatrix (scaledChebDiffMatrix h n)
        (fun l ↦ γ (scaledChebNode tᵢ h n l))
        (fun l ↦ ω (scaledChebNode tᵢ h n l)) *ᵥ
        (fun l ↦ p.eval (scaledChebNode tᵢ h n l))) i =
      p.derivative.derivative.eval (scaledChebNode tᵢ h n i) +
        2 * γ (scaledChebNode tᵢ h n i) * p.derivative.eval (scaledChebNode tᵢ h n i) +
        (ω (scaledChebNode tᵢ h n i)) ^ 2 * p.eval (scaledChebNode tᵢ h n i) := by
  rw [spectralCollocationMatrix_mulVec_apply]
  have hD1 : scaledChebDiffMatrix h n *ᵥ (fun l ↦ p.eval (scaledChebNode tᵢ h n l)) =
      fun l ↦ p.derivative.eval (scaledChebNode tᵢ h n l) := by
    ext l
    exact scaledChebDiffMatrix_mulVec_eval tᵢ hh hn hp l
  have hp' : p.derivative.natDegree ≤ n :=
    (Polynomial.natDegree_derivative_le p).trans ((Nat.sub_le p.natDegree 1).trans hp)
  have hD2 : (scaledChebDiffMatrix h n *ᵥ
      (scaledChebDiffMatrix h n *ᵥ (fun l ↦ p.eval (scaledChebNode tᵢ h n l)))) i =
      p.derivative.derivative.eval (scaledChebNode tᵢ h n i) := by
    rw [hD1]
    exact scaledChebDiffMatrix_mulVec_eval tᵢ hh hn hp' i
  rw [hD2, hD1]

/-- **Endpoint initial-condition and upper-end readout identities** for `scaledChebNode` and
`scaledChebDiffMatrix`: for `1 ≤ n`, `h ≠ 0`, and `p.natDegree ≤ n`, index `⟨n, _⟩` recovers
`p(tᵢ)` and `p'(tᵢ)` while index `0` recovers `p(tᵢ + h)` and `p'(tᵢ + h)`. -/
theorem scaledChebNode_endpoints_eval (tᵢ : ℝ) {h : ℝ} (hh : h ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    (fun l ↦ p.eval (scaledChebNode tᵢ h n l)) ⟨n, Nat.lt_succ_self n⟩ = p.eval tᵢ ∧
      (scaledChebDiffMatrix h n *ᵥ
        (fun l ↦ p.eval (scaledChebNode tᵢ h n l))) ⟨n, Nat.lt_succ_self n⟩ =
          p.derivative.eval tᵢ ∧
      (fun l ↦ p.eval (scaledChebNode tᵢ h n l)) 0 = p.eval (tᵢ + h) ∧
      (scaledChebDiffMatrix h n *ᵥ (fun l ↦ p.eval (scaledChebNode tᵢ h n l))) 0 =
        p.derivative.eval (tᵢ + h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [scaledChebNode_last tᵢ h hn]
  · rw [scaledChebDiffMatrix_mulVec_eval tᵢ hh hn hp, scaledChebNode_last tᵢ h hn]
  · simp only [scaledChebNode_zero]
  · rw [scaledChebDiffMatrix_mulVec_eval tᵢ hh hn hp, scaledChebNode_zero]

/-- Scaled Clenshaw–Curtis quadrature of `f : C([-1, 1], ℝ)` over an interval of length `h`
obtained by rescaling `(h / 2) * clenshawCurtisQuadrature n`. -/
noncomputable def scaledClenshawCurtisQuadrature (h : ℝ) (n : ℕ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) : ℝ :=
  (h / 2) * Polynomial.Chebyshev.clenshawCurtisQuadrature n f

/-- Definitional unfolding of `scaledClenshawCurtisQuadrature`. -/
theorem scaledClenshawCurtisQuadrature_def (h : ℝ) (n : ℕ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    scaledClenshawCurtisQuadrature h n f =
      (h / 2) * Polynomial.Chebyshev.clenshawCurtisQuadrature n f := rfl

/-- Exactness of Clenshaw–Curtis definite quadrature over `[tᵢ, tᵢ + h]` on any polynomial
`p : ℝ[X]` of degree at most `n`: `(h / 2) * clenshawCurtisQuadrature n` of the affine pullback
`s ↦ p.eval (tᵢ + (h / 2) * (1 + s))` equals `∫ t in tᵢ..(tᵢ + h), p.eval t`. -/
theorem scaledClenshawCurtisQuadrature_eval (tᵢ : ℝ) {h : ℝ} (hh : h ≠ 0) (n : ℕ)
    {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    let q : ℝ[X] := p.comp (Polynomial.C (tᵢ + h / 2) + Polynomial.C (h / 2) * Polynomial.X)
    scaledClenshawCurtisQuadrature h n (q.toContinuousMapOn (Set.Icc (-1) 1)) =
      ∫ t in tᵢ..(tᵢ + h), p.eval t := by
  intro q
  have hdeg : q ∈ Polynomial.degreeLE ℝ n := by
    rw [Polynomial.mem_degreeLE]
    have hq_deg : q.natDegree ≤ p.natDegree := by
      refine Polynomial.natDegree_comp_le.trans ?_
      have hlin :
          (Polynomial.C (tᵢ + h / 2) + Polynomial.C (h / 2) * Polynomial.X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans ?_
        simp only [Polynomial.natDegree_C, zero_le, sup_of_le_right]
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      simpa [mul_one] using Nat.mul_le_mul_left p.natDegree hlin
    exact Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (hq_deg.trans hp))
  rw [scaledClenshawCurtisQuadrature_def,
    Polynomial.Chebyshev.clenshawCurtisQuadrature_toContinuousMapOn n hdeg]
  have hsm := intervalIntegral.integral_comp_mul_add (f := fun t ↦ p.eval t)
    (a := (-1 : ℝ)) (b := 1) (c := h / 2) (div_ne_zero hh two_ne_zero) (tᵢ + h / 2)
  have hev : ∀ x : ℝ, q.eval x = p.eval (h / 2 * x + (tᵢ + h / 2)) := by
    intro x
    simp only [q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    ring_nf
  simp_rw [hev]
  have hlin1 : h / 2 * (-1 : ℝ) + (tᵢ + h / 2) = tᵢ := by ring
  have hlin2 : h / 2 * (1 : ℝ) + (tᵢ + h / 2) = tᵢ + h := by ring
  rw [hsm, hlin1, hlin2, smul_eq_mul]
  field_simp [hh]

/-- Stacked overdetermined `(n + 3) × (n + 1)` direct spectral collocation linear system matrix
stacking `F_n`, the initial-derivative row `(D_n)_{n,:}`, and the initial-value row `(I)_{n,:}`. -/
noncomputable def stackedCollocationMatrix {n : ℕ}
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (γ ω : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1) ⊕ Fin 2) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ match i with
    | Sum.inl k => spectralCollocationMatrix D γ ω k j
    | Sum.inr 0 => D ⟨n, Nat.lt_succ_self n⟩ j
    | Sum.inr 1 => if j = ⟨n, Nat.lt_succ_self n⟩ then 1 else 0

/-- Definitional unfolding of `stackedCollocationMatrix`. -/
theorem stackedCollocationMatrix_def {n : ℕ}
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (γ ω : Fin (n + 1) → ℝ) :
    stackedCollocationMatrix D γ ω = Matrix.of fun i j ↦ match i with
      | Sum.inl k => spectralCollocationMatrix D γ ω k j
      | Sum.inr 0 => D ⟨n, Nat.lt_succ_self n⟩ j
      | Sum.inr 1 => if j = ⟨n, Nat.lt_succ_self n⟩ then 1 else 0 := rfl

/-- Exact action of the stacked `(n + 3) × (n + 1)` collocation matrix on polynomials of degree
at most `n`: the first `n + 1` rows recover the continuous ODE residual at all collocation nodes
while the bottom two rows recover `p'(tᵢ)` and `p(tᵢ)`. -/
theorem stackedCollocationMatrix_mulVec_eval (tᵢ : ℝ) {h : ℝ} (hh : h ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (γ ω : ℝ → ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    let u : Fin (n + 1) → ℝ := fun l ↦ p.eval (scaledChebNode tᵢ h n l)
    let S := stackedCollocationMatrix (scaledChebDiffMatrix h n)
      (fun l ↦ γ (scaledChebNode tᵢ h n l)) (fun l ↦ ω (scaledChebNode tᵢ h n l))
    (∀ k : Fin (n + 1), (S *ᵥ u) (Sum.inl k) =
        p.derivative.derivative.eval (scaledChebNode tᵢ h n k) +
          2 * γ (scaledChebNode tᵢ h n k) * p.derivative.eval (scaledChebNode tᵢ h n k) +
          (ω (scaledChebNode tᵢ h n k)) ^ 2 * p.eval (scaledChebNode tᵢ h n k)) ∧
      (S *ᵥ u) (Sum.inr 0) = p.derivative.eval tᵢ ∧
      (S *ᵥ u) (Sum.inr 1) = p.eval tᵢ := by
  intro u S
  refine ⟨fun k ↦ ?_, ?_, ?_⟩
  · simpa only [S, Matrix.mulVec, dotProduct, stackedCollocationMatrix_def, Matrix.of_apply] using
      spectralCollocationMatrix_mulVec_eval tᵢ hh hn γ ω hp k
  · simpa only [S, Matrix.mulVec, dotProduct, stackedCollocationMatrix_def, Matrix.of_apply] using
      (scaledChebNode_endpoints_eval tᵢ hh hn hp).2.1
  · simp only [S, Matrix.mulVec, dotProduct, stackedCollocationMatrix_def, Matrix.of_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (scaledChebNode_endpoints_eval tᵢ hh hn hp).1

end SpectralCollocation

/-! ### Adaptive stepsize selection and method switching -/

section AdaptiveSelection

/-- Initial stepsize proposal for an asymptotic (Riccati) step:
$h_{\mathrm{osc}}^{(0)} = \omega(t_i) / \omega'(t_i)$. -/
noncomputable def hOscIni (ω : ℝ → ℝ) (tᵢ : ℝ) : ℝ :=
  ω tᵢ / deriv ω tᵢ

/-- Definitional unfolding of `hOscIni`. -/
theorem hOscIni_def (ω : ℝ → ℝ) (tᵢ : ℝ) :
    hOscIni ω tᵢ = ω tᵢ / deriv ω tᵢ := by
  rfl

/-- Positivity of `hOscIni` when both `ω tᵢ` and `deriv ω tᵢ` are positive. -/
theorem hOscIni_pos {ω : ℝ → ℝ} {tᵢ : ℝ} (hω : 0 < ω tᵢ) (hω' : 0 < deriv ω tᵢ) :
    0 < hOscIni ω tᵢ :=
  div_pos hω hω'

/-- Initial stepsize proposal for a Chebyshev spectral step:
$h_{\mathrm{slo}}^{(0)} = \omega(t_i)^{-1}$. -/
noncomputable def hSloIni (ω : ℝ → ℝ) (tᵢ : ℝ) : ℝ :=
  (ω tᵢ)⁻¹

/-- Definitional unfolding of `hSloIni`. -/
theorem hSloIni_def (ω : ℝ → ℝ) (tᵢ : ℝ) :
    hSloIni ω tᵢ = (ω tᵢ)⁻¹ := by
  rfl

/-- Positivity of `hSloIni` when `ω tᵢ > 0`. -/
theorem hSloIni_pos {ω : ℝ → ℝ} {tᵢ : ℝ} (hω : 0 < ω tᵢ) : 0 < hSloIni ω tᵢ :=
  inv_pos.mpr hω

/-- The $n$ half-nodes lying halfway between the $n + 1$ Chebyshev–Lobatto nodes in angle:
$\tau_l^\star = t_i + \frac{h}{2}[1 + \cos(l\pi / n + \pi / (2n))]$ for $l = 0, \dots, n - 1$. -/
noncomputable def halfChebNode (tᵢ h : ℝ) (n : ℕ) (l : Fin n) : ℝ :=
  tᵢ + (h / 2) * (1 + Real.cos ((l : ℝ) * Real.pi / n + Real.pi / (2 * n)))

/-- Definitional unfolding of `halfChebNode`. -/
theorem halfChebNode_def (tᵢ h : ℝ) (n : ℕ) (l : Fin n) :
    halfChebNode tᵢ h n l =
      tᵢ + (h / 2) * (1 + Real.cos ((l : ℝ) * Real.pi / n + Real.pi / (2 * n))) := by
  rfl

/-- For `1 ≤ n` and `0 < h`, every half-node strictly interleaves between the adjacent
scaled Chebyshev–Lobatto nodes `l + 1` and `l`. -/
theorem halfChebNode_strictBetween (tᵢ : ℝ) {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n)
    (l : Fin n) :
    scaledChebNode tᵢ h n ⟨l + 1, Nat.succ_lt_succ l.isLt⟩ < halfChebNode tᵢ h n l ∧
      halfChebNode tᵢ h n l < scaledChebNode tᵢ h n ⟨l, Nat.lt_succ_of_lt l.isLt⟩ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpi : 0 < Real.pi := Real.pi_pos
  let θ₀ : ℝ := (l : ℝ) * Real.pi / n
  let θm : ℝ := (l : ℝ) * Real.pi / n + Real.pi / (2 * n)
  let θ₁ : ℝ := ((l + 1 : ℕ) : ℝ) * Real.pi / n
  have hθ₀_nonneg : 0 ≤ θ₀ := by dsimp [θ₀]; positivity
  have hθ₀_lt : θ₀ < θm := by dsimp [θ₀, θm]; linarith [show 0 < Real.pi / (2 * n) by positivity]
  have hθm_lt : θm < θ₁ := by
    dsimp [θm, θ₁]
    push_cast
    rw [add_mul, add_div, one_mul]
    have : Real.pi / (2 * (n : ℝ)) < Real.pi / n := by
      have h1 : Real.pi / (2 * (n : ℝ)) = (1 / 2 : ℝ) * (Real.pi / n) := by ring
      rw [h1]
      linarith [show 0 < Real.pi / n by positivity]
    linarith
  have hθ₁_le : θ₁ ≤ Real.pi := by
    dsimp [θ₁]
    rw [div_le_iff₀ hn_pos]
    have hl : ((l + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr l.isLt
    nlinarith
  have hcos1 : Real.cos θ₁ < Real.cos θm :=
    Real.strictAntiOn_cos ⟨hθ₀_nonneg.trans hθ₀_lt.le, hθm_lt.le.trans hθ₁_le⟩
      ⟨hθ₀_nonneg.trans (hθ₀_lt.trans hθm_lt).le, hθ₁_le⟩ hθm_lt
  have hcos2 : Real.cos θm < Real.cos θ₀ :=
    Real.strictAntiOn_cos ⟨hθ₀_nonneg, (hθ₀_lt.trans hθm_lt).le.trans hθ₁_le⟩
      ⟨hθ₀_nonneg.trans hθ₀_lt.le, hθm_lt.le.trans hθ₁_le⟩ hθ₀_lt
  rw [scaledChebNode_def, scaledChebNode_def, halfChebNode_def,
    Polynomial.Chebyshev.clenshawCurtisNode_eq_cos,
    Polynomial.Chebyshev.clenshawCurtisNode_eq_cos]
  change tᵢ + (h / 2) * (1 + Real.cos θ₁) < tᵢ + (h / 2) * (1 + Real.cos θm) ∧
    tᵢ + (h / 2) * (1 + Real.cos θm) < tᵢ + (h / 2) * (1 + Real.cos θ₀)
  constructor <;> nlinarith

/-- For `1 ≤ n` and `0 < h`, every half-node lies strictly inside the open interval
`(tᵢ, tᵢ + h)`. -/
theorem halfChebNode_mem_Ioo (tᵢ : ℝ) {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n) (l : Fin n) :
    halfChebNode tᵢ h n l ∈ Set.Ioo tᵢ (tᵢ + h) := by
  have hbet := halfChebNode_strictBetween tᵢ hh hn l
  have hleft : tᵢ ≤ scaledChebNode tᵢ h n ⟨l + 1, Nat.succ_lt_succ l.isLt⟩ :=
    (scaledChebNode_mem_Icc tᵢ hh.le n _).1
  have hright : scaledChebNode tᵢ h n ⟨l, Nat.lt_succ_of_lt l.isLt⟩ ≤ tᵢ + h :=
    (scaledChebNode_mem_Icc tᵢ hh.le n _).2
  exact ⟨lt_of_le_of_lt hleft hbet.1, lt_of_lt_of_le hbet.2 hright⟩

/-- Lagrange polynomial interpolant of `f : ℝ → ℝ` through the scaled Chebyshev–Lobatto nodes
`scaledChebNode tᵢ h n`. -/
noncomputable def scaledChebInterpolant (tᵢ h : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (scaledChebNode tᵢ h n)
    (fun j ↦ f (scaledChebNode tᵢ h n j))

/-- Definitional unfolding of `scaledChebInterpolant`. -/
theorem scaledChebInterpolant_def (tᵢ h : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    scaledChebInterpolant tᵢ h n f =
      Lagrange.interpolate Finset.univ (scaledChebNode tᵢ h n)
        (fun j ↦ f (scaledChebNode tᵢ h n j)) := by
  rfl

/-- Evaluation of `scaledChebInterpolant` coincides with second-form barycentric interpolation
using Salzer's Chebyshev–Lobatto weights `clenshawCurtisBarycentricWeight n`. -/
theorem barycentricInterpolate_scaledChebNode_eq (tᵢ : ℝ) {h : ℝ} (hh : h ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) (f : ℝ → ℝ) (t : ℝ) :
    Lagrange.barycentricInterpolate Finset.univ (scaledChebNode tᵢ h n)
        (Polynomial.Chebyshev.clenshawCurtisBarycentricWeight n)
        (fun j ↦ f (scaledChebNode tᵢ h n j)) t =
      (scaledChebInterpolant tᵢ h n f).eval t := by
  have hdt : h / 2 ≠ 0 := div_ne_zero hh two_ne_zero
  have hw_rel : ∀ j : Fin (n + 1),
      Lagrange.barycentricWeight Finset.univ (scaledChebNode tᵢ h n) j =
        ((h / 2)⁻¹ ^ n * ((2 : ℝ) ^ (n - 1) / (n : ℝ))) *
          Polynomial.Chebyshev.clenshawCurtisBarycentricWeight n j := by
    intro j
    rw [Lagrange.barycentricWeight_def]
    have hprod : ∏ k ∈ Finset.univ.erase j,
        (scaledChebNode tᵢ h n j - scaledChebNode tᵢ h n k) =
        (h / 2) ^ n * ∏ k ∈ Finset.univ.erase j,
          (Polynomial.Chebyshev.clenshawCurtisNode n j -
            Polynomial.Chebyshev.clenshawCurtisNode n k) := by
      have hterm : ∀ k ∈ Finset.univ.erase j,
          scaledChebNode tᵢ h n j - scaledChebNode tᵢ h n k =
            (h / 2) * (Polynomial.Chebyshev.clenshawCurtisNode n j -
              Polynomial.Chebyshev.clenshawCurtisNode n k) := fun k _ ↦ by
        rw [scaledChebNode_def, scaledChebNode_def]
        ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel]
    rw [hprod, mul_inv, ← inv_pow,
      ← Lagrange.barycentricWeight_def Finset.univ (Polynomial.Chebyshev.clenshawCurtisNode n) j,
      Polynomial.Chebyshev.barycentricWeight_clenshawCurtisNode hn j]
    ring
  have hc_ne : ((h / 2)⁻¹ ^ n * ((2 : ℝ) ^ (n - 1) / (n : ℝ))) ≠ 0 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 : (h / 2)⁻¹ ^ n ≠ 0 := pow_ne_zero n (inv_ne_zero hdt)
    have h2 : (2 : ℝ) ^ (n - 1) / (n : ℝ) ≠ 0 := by positivity
    exact mul_ne_zero h1 h2
  have hw_fun : Lagrange.barycentricWeight Finset.univ (scaledChebNode tᵢ h n) =
      fun j ↦ ((h / 2)⁻¹ ^ n * ((2 : ℝ) ^ (n - 1) / (n : ℝ))) *
        Polynomial.Chebyshev.clenshawCurtisBarycentricWeight n j :=
    funext hw_rel
  rw [← Lagrange.barycentricInterpolate_const_mul Finset.univ (scaledChebNode tᵢ h n)
      (Polynomial.Chebyshev.clenshawCurtisBarycentricWeight n)
      (fun j ↦ f (scaledChebNode tᵢ h n j)) hc_ne t,
    ← hw_fun, scaledChebInterpolant_def]
  exact Lagrange.barycentricInterpolate_eq_eval_interpolate Finset.univ_nonempty
    (injective_scaledChebNode tᵢ hh n).injOn (fun j ↦ f (scaledChebNode tᵢ h n j)) t

/-- Reproduction of polynomials of degree at most `n` by `scaledChebInterpolant`. -/
theorem scaledChebInterpolant_eq_self (tᵢ : ℝ) {h : ℝ} (hh : h ≠ 0) (n : ℕ) {p : ℝ[X]}
    (hp : p.natDegree ≤ n) :
    scaledChebInterpolant tᵢ h n (fun t ↦ p.eval t) = p := by
  have hdeg : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  rw [scaledChebInterpolant_def]
  exact (Lagrange.eq_interpolate (injective_scaledChebNode tᵢ hh n).injOn hdeg).symm

/-- Half-node relative Chebyshev interpolation error estimate $\Delta_n[f]$:
$\max_{0 \le l < n} |(f(\tau_l^\star) - f^\star(\tau_l^\star)) / f(\tau_l^\star)|$ for
`1 ≤ n`, and `0` for `n = 0`. Note that on the intended domain $f$ is nonvanishing at the
half-nodes. -/
noncomputable def halfNodeInterpError (tᵢ h : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  if hn : 1 ≤ n then
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun l : Fin n ↦
        |(f (halfChebNode tᵢ h n l) -
          (scaledChebInterpolant tᵢ h n f).eval (halfChebNode tᵢ h n l)) /
          f (halfChebNode tᵢ h n l)|)
  else 0

/-- Definitional unfolding of `halfNodeInterpError`. -/
theorem halfNodeInterpError_def (tᵢ h : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    halfNodeInterpError tᵢ h n f =
      if hn : 1 ≤ n then
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun l : Fin n ↦
            |(f (halfChebNode tᵢ h n l) -
              (scaledChebInterpolant tᵢ h n f).eval (halfChebNode tᵢ h n l)) /
              f (halfChebNode tᵢ h n l)|)
      else 0 := by
  rfl

/-- `halfNodeInterpError` is always nonnegative. -/
theorem halfNodeInterpError_nonneg (tᵢ h : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    0 ≤ halfNodeInterpError tᵢ h n f := by
  rw [halfNodeInterpError_def]
  split_ifs with hn
  · exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun l : Fin n ↦
        |(f (halfChebNode tᵢ h n l) -
          (scaledChebInterpolant tᵢ h n f).eval (halfChebNode tᵢ h n l)) /
          f (halfChebNode tᵢ h n l)|) (Finset.mem_univ ⟨0, hn⟩))
  · exact le_rfl

/-- Every half-node relative residual is bounded above by `halfNodeInterpError`. -/
theorem le_halfNodeInterpError (tᵢ h : ℝ) {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) (l : Fin n) :
    |(f (halfChebNode tᵢ h n l) -
      (scaledChebInterpolant tᵢ h n f).eval (halfChebNode tᵢ h n l)) /
      f (halfChebNode tᵢ h n l)| ≤ halfNodeInterpError tᵢ h n f := by
  rw [halfNodeInterpError_def, dite_eq_left hn]
  exact Finset.le_sup'
    (fun k : Fin n ↦
      |(f (halfChebNode tᵢ h n k) -
        (scaledChebInterpolant tᵢ h n f).eval (halfChebNode tᵢ h n k)) /
        f (halfChebNode tᵢ h n k)|)
    (Finset.mem_univ l)

/-- `halfNodeInterpError` vanishes identically for polynomials of degree at most `n`. -/
theorem halfNodeInterpError_eq_zero_of_poly (tᵢ : ℝ) {h : ℝ} (hh : h ≠ 0) (n : ℕ) {p : ℝ[X]}
    (hp : p.natDegree ≤ n) :
    halfNodeInterpError tᵢ h n (fun t ↦ p.eval t) = 0 := by
  refine le_antisymm ?_ (halfNodeInterpError_nonneg tᵢ h n (fun t ↦ p.eval t))
  rw [halfNodeInterpError_def]
  split_ifs with hn
  · refine Finset.sup'_le _ _ fun l _ ↦ ?_
    rw [scaledChebInterpolant_eq_self tᵢ hh n hp, sub_self, zero_div, abs_zero]
  · exact le_rfl

/-- Stepsize refinement operator for the asymptotic (oscillatory) step proposal:
leaves `h` unchanged if `delta ≤ epsH`, otherwise shrinks `h` to
`min (0.7 * h) (0.9 * h * (epsH / delta) ^ (1 / (n + 1)))`. -/
noncomputable def refineOscStep (h epsH delta : ℝ) (n : ℕ) : ℝ :=
  if delta ≤ epsH then h
  else min ((7 / 10 : ℝ) * h) ((9 / 10 : ℝ) * h * (epsH / delta) ^ ((1 : ℝ) / (n + 1 : ℝ)))

/-- Definitional unfolding of `refineOscStep`. -/
theorem refineOscStep_def (h epsH delta : ℝ) (n : ℕ) :
    refineOscStep h epsH delta n =
      if delta ≤ epsH then h
      else min ((7 / 10 : ℝ) * h)
        ((9 / 10 : ℝ) * h * (epsH / delta) ^ ((1 : ℝ) / (n + 1 : ℝ))) := by
  rfl

/-- Positivity of `refineOscStep` when `h` and `epsH` are positive. -/
theorem refineOscStep_pos {h epsH : ℝ} (hh : 0 < h) (heps : 0 < epsH) (delta : ℝ) (n : ℕ) :
    0 < refineOscStep h epsH delta n := by
  rw [refineOscStep_def]
  split_ifs with hle
  · exact hh
  · have hdelta : 0 < delta := lt_trans heps (lt_of_not_ge hle)
    have hpow : 0 < (epsH / delta) ^ ((1 : ℝ) / (n + 1 : ℝ)) :=
      Real.rpow_pos_of_pos (div_pos heps hdelta) _
    exact lt_min (by positivity) (by positivity)

/-- `refineOscStep` never exceeds `h` when `0 ≤ h`. -/
theorem refineOscStep_le {h : ℝ} (hh : 0 ≤ h) (epsH delta : ℝ) (n : ℕ) :
    refineOscStep h epsH delta n ≤ h := by
  rw [refineOscStep_def]
  split_ifs with hle
  · exact le_rfl
  · exact (min_le_left _ _).trans (by linarith)

/-- Stepsize refinement operator for the Chebyshev spectral step proposal: halves `h` when the
minimum inverse frequency `1 / ω` across the half-nodes `halfChebNode tᵢ h n` drops below
`sigma * h` (for `1 ≤ n`), and keeps `h` otherwise. -/
noncomputable def refineSloStep (ω : ℝ → ℝ) (tᵢ h : ℝ) (n : ℕ) (sigma : ℝ) : ℝ :=
  if hn : 1 ≤ n then
    if Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun j : Fin n ↦ (ω (halfChebNode tᵢ h n j))⁻¹) < sigma * h
    then h / 2 else h
  else h

/-- Definitional unfolding of `refineSloStep`. -/
theorem refineSloStep_def (ω : ℝ → ℝ) (tᵢ h : ℝ) (n : ℕ) (sigma : ℝ) :
    refineSloStep ω tᵢ h n sigma =
      if hn : 1 ≤ n then
        if Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            (fun j : Fin n ↦ (ω (halfChebNode tᵢ h n j))⁻¹) < sigma * h
        then h / 2 else h
      else h := by
  rfl

/-- Positivity of `refineSloStep` whenever `h > 0`. -/
theorem refineSloStep_pos (ω : ℝ → ℝ) (tᵢ : ℝ) {h : ℝ} (hh : 0 < h) (n : ℕ) (sigma : ℝ) :
    0 < refineSloStep ω tᵢ h n sigma := by
  rw [refineSloStep_def]
  split_ifs <;> positivity

/-- `refineSloStep` never exceeds `h` when `0 ≤ h`. -/
theorem refineSloStep_le (ω : ℝ → ℝ) (tᵢ : ℝ) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) (sigma : ℝ) :
    refineSloStep ω tᵢ h n sigma ≤ h := by
  rw [refineSloStep_def]
  split_ifs <;> linarith

/-- Equivalence characterizing when `refineSloStep` halves the stepsize (`1 ≤ n`, `h ≠ 0`). -/
theorem refineSloStep_eq_half_iff (ω : ℝ → ℝ) (tᵢ : ℝ) {h : ℝ} (hh : h ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (sigma : ℝ) :
    refineSloStep ω tᵢ h n sigma = h / 2 ↔
      ∃ j : Fin n, (ω (halfChebNode tᵢ h n j))⁻¹ < sigma * h := by
  rw [refineSloStep_def, dite_eq_left hn]
  have hlt_iff : Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun j : Fin n ↦ (ω (halfChebNode tᵢ h n j))⁻¹) < sigma * h ↔
      ∃ j : Fin n, (ω (halfChebNode tᵢ h n j))⁻¹ < sigma * h := by
    simpa [Finset.mem_univ] using
      Finset.inf'_lt_iff (⟨⟨0, hn⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty)
        (f := fun j : Fin n ↦ (ω (halfChebNode tᵢ h n j))⁻¹) (a := sigma * h)
  split_ifs with hlt
  · exact ⟨fun _ ↦ hlt_iff.mp hlt, fun _ ↦ rfl⟩
  · exact ⟨fun heq ↦ False.elim (hh (by linarith)), fun hlt' ↦ False.elim (hlt (hlt_iff.mpr hlt'))⟩

/-- Discrete return tag indicating which step type the adaptive solver selects. -/
inductive StepType : Type
  | oscillatory : StepType
  | spectral : StepType
  deriving DecidableEq, Repr

/-- Decision condition under which the adaptive algorithm selects an asymptotic Riccati step:
$h_{\mathrm{osc}} > 5 h_{\mathrm{slo}}$ and $\omega(t_i) h_{\mathrm{osc}} > 2\pi$. -/
def chooseAsymptoticStep (ω : ℝ → ℝ) (tᵢ hOsc hSlo : ℝ) : Prop :=
  hOsc > 5 * hSlo ∧ ω tᵢ * hOsc > 2 * Real.pi

/-- Definitional unfolding of `chooseAsymptoticStep`. -/
theorem chooseAsymptoticStep_def (ω : ℝ → ℝ) (tᵢ hOsc hSlo : ℝ) :
    chooseAsymptoticStep ω tᵢ hOsc hSlo ↔
      hOsc > 5 * hSlo ∧ ω tᵢ * hOsc > 2 * Real.pi := by
  rfl

/-- Adaptive step-type selection rule returning `StepType.oscillatory` when
`chooseAsymptoticStep ω tᵢ hOsc hSlo` holds and `StepType.spectral` otherwise. -/
noncomputable def chooseStepType (ω : ℝ → ℝ) (tᵢ hOsc hSlo : ℝ) : StepType := by
  classical
  exact if chooseAsymptoticStep ω tᵢ hOsc hSlo then StepType.oscillatory else StepType.spectral

/-- Definitional unfolding of `chooseStepType`. -/
theorem chooseStepType_def (ω : ℝ → ℝ) (tᵢ hOsc hSlo : ℝ) :
    chooseStepType ω tᵢ hOsc hSlo =
      by
        classical
        exact if chooseAsymptoticStep ω tᵢ hOsc hSlo then StepType.oscillatory
          else StepType.spectral := by
  rfl

/-- **Adaptive step-type characterization**: the algorithm attempts an asymptotic step of size
$h_{\mathrm{osc}}$ if and only if $h_{\mathrm{osc}} > 5 h_{\mathrm{slo}}$ and
$\omega(t_i) h_{\mathrm{osc}} > 2\pi$. -/
theorem chooseStepType_eq_oscillatory_iff (ω : ℝ → ℝ) (tᵢ hOsc hSlo : ℝ) :
    chooseStepType ω tᵢ hOsc hSlo = StepType.oscillatory ↔
      hOsc > 5 * hSlo ∧ ω tᵢ * hOsc > 2 * Real.pi := by
  classical
  rw [chooseStepType_def, ← chooseAsymptoticStep_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Complementary characterization for choosing a spectral collocation step. -/
theorem chooseStepType_eq_spectral_iff (ω : ℝ → ℝ) (tᵢ hOsc hSlo : ℝ) :
    chooseStepType ω tᵢ hOsc hSlo = StepType.spectral ↔
      ¬ (hOsc > 5 * hSlo ∧ ω tᵢ * hOsc > 2 * Real.pi) := by
  classical
  rw [chooseStepType_def, ← chooseAsymptoticStep_def]
  split_ifs with h
  · simp [h]
  · simp [h]

end AdaptiveSelection

/-! ### Oscillatory condition number and finite-precision error floor -/

section ConditionNumber

/-- Condition number of evaluating $u(t) = e^{z(t)}$ on an oscillatory region starting at $t_0$:
$\kappa(t) := \max\bigl( |t z'(t)|,\ \mathrm{Im}(z(t) - z(t_0)) \bigr)$. -/
noncomputable def conditionNumber (z : ℝ → ℂ) (t₀ t : ℝ) : ℝ :=
  max ‖(t : ℂ) * deriv z t‖ (z t - z t₀).im

/-- Definitional unfolding of `conditionNumber`. -/
theorem conditionNumber_def (z : ℝ → ℂ) (t₀ t : ℝ) :
    conditionNumber z t₀ t = max ‖(t : ℂ) * deriv z t‖ (z t - z t₀).im := by
  rfl

/-- `conditionNumber` is always nonnegative. -/
theorem conditionNumber_nonneg (z : ℝ → ℂ) (t₀ t : ℝ) : 0 ≤ conditionNumber z t₀ t :=
  le_max_of_le_left (norm_nonneg _)

/-- Best achievable finite-precision accuracy $\kappa(t) \cdot \varepsilon_{\mathrm{mach}}$. -/
noncomputable def minAchievableError (z : ℝ → ℂ) (t₀ t epsMach : ℝ) : ℝ :=
  conditionNumber z t₀ t * epsMach

/-- Definitional unfolding of `minAchievableError`. -/
theorem minAchievableError_def (z : ℝ → ℂ) (t₀ t epsMach : ℝ) :
    minAchievableError z t₀ t epsMach = conditionNumber z t₀ t * epsMach := by
  rfl

/-- `minAchievableError` is nonnegative when `0 ≤ epsMach`. -/
theorem minAchievableError_nonneg (z : ℝ → ℂ) (t₀ t : ℝ) {epsMach : ℝ} (heps : 0 ≤ epsMach) :
    0 ≤ minAchievableError z t₀ t epsMach :=
  mul_nonneg (conditionNumber_nonneg z t₀ t) heps

/-- Derivative of the linear phase function $z(t) = i\omega_0 t$. -/
private lemma deriv_linearPhase (ω₀ t : ℝ) :
    deriv (fun s : ℝ ↦ Complex.I * (ω₀ : ℂ) * (s : ℂ)) t = Complex.I * (ω₀ : ℂ) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Complex.I * (ω₀ : ℂ) * (s : ℂ))
      (Complex.I * (ω₀ : ℂ) * 1) t :=
    (hasDerivAt_id t).ofReal_comp.const_mul (Complex.I * (ω₀ : ℂ))
  simpa only [mul_one] using hd.deriv

/-- For $z(t) = i\omega_0 t$ with $0 \le \omega_0$ and $0 \le t$,
`conditionNumber z 0 t = t * ω₀`. -/
theorem conditionNumber_linearPhase {ω₀ : ℝ} (hω : 0 ≤ ω₀) {t : ℝ} (ht : 0 ≤ t) :
    conditionNumber (fun s : ℝ ↦ Complex.I * (ω₀ : ℂ) * (s : ℂ)) 0 t = t * ω₀ := by
  rw [conditionNumber_def, deriv_linearPhase]
  have hnorm : ‖(t : ℂ) * (Complex.I * (ω₀ : ℂ))‖ = t * ω₀ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, one_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht, abs_of_nonneg hω]
  have him : (Complex.I * (ω₀ : ℂ) * (t : ℂ) -
      Complex.I * (ω₀ : ℂ) * ((0 : ℝ) : ℂ)).im = t * ω₀ := by
    simp only [Complex.ofReal_zero, mul_zero, sub_zero, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hnorm, him, max_self]

/-- **Toy oscillatory condition number verification**: for $f_{\omega_0}(t) = e^{i\omega_0 t}$
with $z(t) = i\omega_0 t$ and $0 \le \omega_0$, evaluating at $t_0 = 0, t = 1$ gives
`conditionNumber z 0 1 = ω₀`. -/
theorem conditionNumber_linearPhase_one {ω₀ : ℝ} (hω : 0 ≤ ω₀) :
    conditionNumber (fun s : ℝ ↦ Complex.I * (ω₀ : ℂ) * (s : ℂ)) 0 1 = ω₀ := by
  simpa using conditionNumber_linearPhase hω zero_le_one

/-- Resulting finite-precision error floor $\omega_0 \varepsilon_{\mathrm{mach}}$ for the linear
phase toy model at $t = 1$. -/
theorem minAchievableError_linearPhase_one {ω₀ : ℝ} (hω : 0 ≤ ω₀) (epsMach : ℝ) :
    minAchievableError (fun s : ℝ ↦ Complex.I * (ω₀ : ℂ) * (s : ℂ)) 0 1 epsMach =
      ω₀ * epsMach := by
  rw [minAchievableError_def, conditionNumber_linearPhase_one hω]

end ConditionNumber

end Papers.arxiv_2212_06924

end
