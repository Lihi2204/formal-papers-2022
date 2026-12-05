module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzaneh Nasresfahani, M. R. Eslahchi,
   "Numerical convergence and stability analysis for a nonlinear mathematical model of prostate
   cancer", arXiv:2203.16453, https://arxiv.org/abs/2203.16453. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.NumericalAnalysis.Approximation.HpProjector
public import PaperLib.NumericalAnalysis.Quadrature.GaussLobattoLebesgue
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Shen–Legendre Spectral Basis, Projection Bridges, and Energy Identities

Develops the weighted $L^2$ inner product and norm on $(-1, 1)$, the Shen–Legendre Neumann
boundary-condition polynomial basis, paper-specific $L^2$-projection and Gauss–Lobatto
compatibility lemmas on `Approximation.legendreProjIcc` and `Quadrature.gaussLobattoInterp`,
and the polynomial integration-by-parts energy identities under standard Lean axioms.

## Main declarations

* Weighted $L^2$ space: `weightedInner`, `weightedNormSq`, `weightedNorm`,
  `weightedInner_eq_intervalIntegral`, `weightedInner_zero_zero`, `weightedNormSq_zero_zero`,
  `abs_weightedInner_zero_zero_le`, `weightedNormSq_zero_zero_eq_zero_of_poly`.
* Shen–Legendre Neumann basis: `deriv_legendre_eval_one`, `deriv_legendre_eval_neg_one`,
  `shenNeumannPoly`, `natDegree_shenNeumannPoly`, `linearIndependent_shenNeumannPoly`,
  `neumannPolySubspace`, `span_shenNeumannPoly_eq`.
* Projection and interpolation bridges: `legendreProjIcc_add`, `legendreProjIcc_smul`,
  `legendreProjIcc_const_one`, `weightedInner_legendreProjIcc_eq`,
  `gaussLobattoInterp_legendreProjIcc`.
* Energy identities: `weightedInner_neg_poly_deriv2_eq`, `exists_factor_X_add_one_deriv`,
  `weightedInner_sphericalDiv_deriv2_eq`, `weightedInner_advection_deriv2_eq`.

## Source correspondence

* `elsarticle-template.tex:260-265` (`\ref{basisbasis}`), `513-516` (`arXiv:2203.16453`):
  Shen–Legendre homogeneous Neumann polynomial basis and span characterization.
* `elsarticle-template.tex:270-278`: Jacobi-weighted $L^2(-1, 1)$ inner product and norm.
* `elsarticle-template.tex:280-289` (`\ref{pi}`, `\ref{gnstar}`): Legendre $L^2$ orthogonal
  projection (`Approximation.legendreProjIcc`) and Gauss–Lobatto interpolation operator
  (`Quadrature.gaussLobattoInterp`).
* `elsarticle-template.tex:331-345`: polynomial integration-by-parts energy identities.

## Formalization Notes

None. (At `elsarticle-template.tex:271`, the text writes $\alpha = \beta = 1$ where the formulas
use Legendre weight $\alpha = \beta = 0$, and line 273 omits the square inside the $L^2$
integrability condition; line 515 indexes $i = 1, \dots, N$ whereas `\ref{basisbasis}` at line 261
includes $b_0$. All formal definitions match the intended $w^{0,0}$ and $i \ge 0$ conventions.)
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped Polynomial Real

namespace Papers.arxiv_2203_16453

section Helpers

private lemma intervalIntegrable_poly_mul {p q : ℝ[X]} :
    IntervalIntegrable (fun x ↦ p.eval x * q.eval x) volume (-1) 1 :=
  (p.continuous.mul q.continuous).intervalIntegrable (-1) 1

end Helpers

/-! ### Weighted $L^2_{w^{\alpha,\beta}}(-1, 1)$ inner product and norm -/

section WeightedL2

/-- Weighted $L^2$ inner product on $(-1, 1)$ with Jacobi weight
$(1 + x)^\alpha (1 - x)^\beta$. -/
def weightedInner (α β : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∫ x, f x * g x ∂(Polynomial.jacobiMeasure β α)

/-- Definitional equality for `weightedInner`. -/
theorem weightedInner_def (α β : ℝ) :
    weightedInner α β = fun f g ↦ ∫ x, f x * g x ∂(Polynomial.jacobiMeasure β α) :=
  (rfl)

/-- Application lemma for `weightedInner`. -/
@[simp]
theorem weightedInner_apply (α β : ℝ) (f g : ℝ → ℝ) :
    weightedInner α β f g = ∫ x, f x * g x ∂(Polynomial.jacobiMeasure β α) :=
  (rfl)

/-- Weighted $L^2$ squared norm on $(-1, 1)$. -/
def weightedNormSq (α β : ℝ) (f : ℝ → ℝ) : ℝ :=
  weightedInner α β f f

/-- Definitional equality for `weightedNormSq`. -/
theorem weightedNormSq_def (α β : ℝ) :
    weightedNormSq α β = fun f ↦ weightedInner α β f f :=
  (rfl)

/-- Application lemma for `weightedNormSq`. -/
@[simp]
theorem weightedNormSq_apply (α β : ℝ) (f : ℝ → ℝ) :
    weightedNormSq α β f = weightedInner α β f f :=
  (rfl)

/-- Weighted $L^2$ norm on $(-1, 1)$. -/
def weightedNorm (α β : ℝ) (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (weightedNormSq α β f)

/-- Definitional equality for `weightedNorm`. -/
theorem weightedNorm_def (α β : ℝ) :
    weightedNorm α β = fun f ↦ Real.sqrt (weightedNormSq α β f) :=
  (rfl)

/-- Application lemma for `weightedNorm`. -/
@[simp]
theorem weightedNorm_apply (α β : ℝ) (f : ℝ → ℝ) :
    weightedNorm α β f = Real.sqrt (weightedNormSq α β f) :=
  (rfl)

/-- Interval-integral representation of `weightedInner` on $(-1, 1)$. -/
theorem weightedInner_eq_intervalIntegral (α β : ℝ) (f g : ℝ → ℝ) :
    weightedInner α β f g =
      ∫ x in (-1 : ℝ)..1, (1 + x) ^ α * (1 - x) ^ β * (f x * g x) := by
  rw [weightedInner_apply, Polynomial.integral_jacobiMeasure_eq_intervalIntegral]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x _ ↦ ?_)
  rw [Polynomial.jacobiWeight_def]; ring

/-- Unweighted $L^2(-1, 1)$ inner product when $\alpha = \beta = 0$. -/
theorem weightedInner_zero_zero (f g : ℝ → ℝ) :
    weightedInner 0 0 f g = ∫ x in (-1 : ℝ)..1, f x * g x := by
  rw [weightedInner_eq_intervalIntegral]; simp

/-- Unweighted $L^2(-1, 1)$ squared norm when $\alpha = \beta = 0$. -/
theorem weightedNormSq_zero_zero (f : ℝ → ℝ) :
    weightedNormSq 0 0 f = ∫ x in (-1 : ℝ)..1, (f x) ^ 2 := by
  rw [weightedNormSq_apply, weightedInner_zero_zero]; simp_rw [sq]

/-- Nonnegativity of `weightedNormSq`. -/
theorem weightedNormSq_nonneg (α β : ℝ) (f : ℝ → ℝ) : 0 ≤ weightedNormSq α β f := by
  rw [weightedNormSq_apply, weightedInner_apply]
  exact integral_nonneg fun x ↦ mul_self_nonneg (f x)

/-- Nonnegativity of `weightedNorm`. -/
theorem weightedNorm_nonneg (α β : ℝ) (f : ℝ → ℝ) : 0 ≤ weightedNorm α β f :=
  Real.sqrt_nonneg _

/-- Squaring `weightedNorm` recovers `weightedNormSq`. -/
theorem weightedNorm_sq (α β : ℝ) (f : ℝ → ℝ) :
    (weightedNorm α β f) ^ 2 = weightedNormSq α β f := by
  rw [weightedNorm_apply, Real.sq_sqrt (weightedNormSq_nonneg α β f)]

/-- Symmetry of the unweighted $L^2(-1, 1)$ inner product. -/
theorem weightedInner_zero_zero_symm (f g : ℝ → ℝ) :
    weightedInner 0 0 f g = weightedInner 0 0 g f := by
  simp only [weightedInner_zero_zero, mul_comm]

/-- Left additivity of the unweighted $L^2(-1, 1)$ inner product. -/
theorem weightedInner_zero_zero_add_left {f₁ f₂ g : ℝ → ℝ}
    (hf₁ : IntervalIntegrable (fun x ↦ f₁ x * g x) volume (-1) 1)
    (hf₂ : IntervalIntegrable (fun x ↦ f₂ x * g x) volume (-1) 1) :
    weightedInner 0 0 (fun x ↦ f₁ x + f₂ x) g =
      weightedInner 0 0 f₁ g + weightedInner 0 0 f₂ g := by
  simp only [weightedInner_zero_zero, add_mul]
  exact intervalIntegral.integral_add hf₁ hf₂

/-- Left homogeneity of the unweighted $L^2(-1, 1)$ inner product. -/
theorem weightedInner_zero_zero_smul_left (c : ℝ) (f g : ℝ → ℝ) :
    weightedInner 0 0 (fun x ↦ c * f x) g = c * weightedInner 0 0 f g := by
  simp only [weightedInner_zero_zero, mul_assoc]
  exact intervalIntegral.integral_const_mul c _

/-- Cauchy–Schwarz inequality for the unweighted $L^2(-1, 1)$ inner product. -/
theorem abs_weightedInner_zero_zero_le {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume (-1) 1)
    (hg : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume (-1) 1)
    (hfg : IntervalIntegrable (fun x ↦ f x * g x) volume (-1) 1) :
    |weightedInner 0 0 f g| ≤ weightedNorm 0 0 f * weightedNorm 0 0 g := by
  set A : ℝ := weightedNormSq 0 0 f
  set B : ℝ := weightedInner 0 0 f g
  set C : ℝ := weightedNormSq 0 0 g
  have hC : 0 ≤ C := weightedNormSq_nonneg 0 0 g
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := fun t ↦ by
    have hnn := weightedNormSq_nonneg 0 0 (fun x ↦ f x + t * g x)
    rw [weightedNormSq_zero_zero] at hnn
    have heq : (fun x ↦ (f x + t * g x) ^ 2) =
        fun x ↦ ((f x) ^ 2 + 2 * t * (f x * g x)) + t ^ 2 * (g x) ^ 2 := by
      ext x; ring
    rw [heq, intervalIntegral.integral_add (hf.add (hfg.const_mul (2 * t)))
        (hg.const_mul (t ^ 2)),
      intervalIntegral.integral_add hf (hfg.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    simpa only [A, B, C, weightedNormSq_zero_zero, weightedInner_zero_zero] using hnn
  have hsq : B ^ 2 ≤ A * C := by
    by_cases hC0 : C = 0
    · have hB0 : B = 0 := by
        by_contra hBne
        have hbad := hquad (-(A + 1) / (2 * B))
        rw [hC0, mul_zero, add_zero] at hbad
        have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hBne
        have hcalc : A + 2 * (-(A + 1) / (2 * B)) * B = -1 := by field_simp [h2B]; ring
        linarith
      rw [hB0, hC0]; norm_num
    · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      have hmin := hquad (-B / C)
      have hcalc : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = A - B ^ 2 / C := by
        field_simp [hCpos.ne']; ring
      rw [hcalc] at hmin
      exact (div_le_iff₀ hCpos).mp (sub_nonneg.mp hmin)
  have hrhs_sq : (weightedNorm 0 0 f * weightedNorm 0 0 g) ^ 2 = A * C := by
    rw [mul_pow, weightedNorm_sq, weightedNorm_sq]
  exact abs_le.mpr (abs_le_of_sq_le_sq' (hsq.trans_eq hrhs_sq.symm)
    (mul_nonneg (weightedNorm_nonneg 0 0 f) (weightedNorm_nonneg 0 0 g)))

/-- Definiteness of the unweighted $L^2(-1, 1)$ squared norm on polynomials. -/
theorem weightedNormSq_zero_zero_eq_zero_of_poly (q : ℝ[X]) :
    weightedNormSq 0 0 (fun x ↦ q.eval x) = 0 ↔ q = 0 := by
  constructor
  · intro h
    have hproj : Approximation.legendreProjIcc q.natDegree (fun x ↦ q.eval x) = q :=
      Approximation.legendreProjIcc_poly le_rfl
    have hsq : ∫ x in (-1 : ℝ)..1,
        ((Approximation.legendreProjIcc q.natDegree (fun t ↦ q.eval t)).eval x) ^ 2 = 0 := by
      simpa only [hproj, weightedNormSq_zero_zero] using h
    rw [Approximation.integral_legendreProjIcc_sq] at hsq
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      mul_nonneg (by positivity) (sq_nonneg _)).mp hsq
    have hc0 : ∀ m ∈ Finset.range (q.natDegree + 1),
        Approximation.legendreCoeffIcc (fun t ↦ q.eval t) m = 0 := fun m hm ↦
      sq_eq_zero_iff.mp ((mul_eq_zero.mp (hterm0 m hm)).resolve_left (by positivity))
    rw [← hproj, Approximation.legendreProjIcc_def]
    exact Finset.sum_eq_zero fun m hm ↦ by rw [hc0 m hm, map_zero, zero_mul]
  · rintro rfl; simp

end WeightedL2

/-! ### Shen–Legendre Neumann-BC basis -/

section ShenBasis

/-- Endpoint derivative `(legendre n).derivative.eval 1 = n * (n + 1) / 2`. -/
theorem deriv_legendre_eval_one (n : ℕ) :
    (Polynomial.legendre n).derivative.eval 1 = (n : ℝ) * (n + 1) / 2 := by
  have hode := congr_arg (Polynomial.eval (1 : ℝ)) (Polynomial.legendre_ode n)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero,
    Function.iterate_succ_apply', Function.iterate_zero, id_eq,
    Polynomial.legendre_eval_one] at hode
  linarith

/-- Endpoint derivative `(legendre n).derivative.eval (-1) = (-1) ^ (n + 1) * (n * (n + 1) / 2)`. -/
theorem deriv_legendre_eval_neg_one (n : ℕ) :
    (Polynomial.legendre n).derivative.eval (-1) =
      (-1 : ℝ) ^ (n + 1) * ((n : ℝ) * (n + 1) / 2) := by
  have hode := congr_arg (Polynomial.eval (-1 : ℝ)) (Polynomial.legendre_ode n)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero,
    Function.iterate_succ_apply', Function.iterate_zero, id_eq,
    Polynomial.legendre_eval_neg_one] at hode
  rw [pow_succ]; linarith

/-- Shen–Legendre Neumann-BC basis polynomial
$b_i = P_i - \frac{i(i + 1)}{(i + 2)(i + 3)} P_{i + 2}$. -/
def shenNeumannPoly (i : ℕ) : ℝ[X] :=
  Polynomial.legendre i -
    Polynomial.C (((i : ℝ) * (i + 1)) / (((i : ℝ) + 2) * ((i : ℝ) + 3))) *
      Polynomial.legendre (i + 2)

/-- Definitional equality for `shenNeumannPoly`. -/
theorem shenNeumannPoly_def (i : ℕ) :
    shenNeumannPoly i =
      Polynomial.legendre i -
        Polynomial.C (((i : ℝ) * (i + 1)) / (((i : ℝ) + 2) * ((i : ℝ) + 3))) *
          Polynomial.legendre (i + 2) :=
  (rfl)

/-- At index `0`, `shenNeumannPoly 0` is the constant polynomial `1`. -/
@[simp]
theorem shenNeumannPoly_zero : shenNeumannPoly 0 = 1 := by
  rw [shenNeumannPoly_def]; simp

/-- For `1 ≤ i`, `shenNeumannPoly i` has exact degree `i + 2`. -/
theorem natDegree_shenNeumannPoly {i : ℕ} (hi : 1 ≤ i) :
    (shenNeumannPoly i).natDegree = i + 2 := by
  rw [shenNeumannPoly_def]
  set c : ℝ := ((i : ℝ) * (i + 1)) / (((i : ℝ) + 2) * ((i : ℝ) + 3))
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have hc_pos : 0 < c := by positivity
  have hdegQ : (Polynomial.C c * Polynomial.legendre (i + 2)).natDegree = i + 2 := by
    rw [Polynomial.natDegree_C_mul hc_pos.ne', Polynomial.natDegree_legendre]
  have hdeg_lt : (Polynomial.legendre i).natDegree <
      (-(Polynomial.C c * Polynomial.legendre (i + 2))).natDegree := by
    rw [Polynomial.natDegree_neg, hdegQ, Polynomial.natDegree_legendre]; omega
  rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt hdeg_lt,
    Polynomial.natDegree_neg, hdegQ]

/-- Degree upper bound `(shenNeumannPoly i).natDegree ≤ i + 2` for all `i`. -/
theorem natDegree_shenNeumannPoly_le (i : ℕ) : (shenNeumannPoly i).natDegree ≤ i + 2 := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · exact (natDegree_shenNeumannPoly (Nat.pos_of_ne_zero hi0)).le

/-- Every Shen–Legendre basis polynomial `shenNeumannPoly i` is nonzero. -/
theorem shenNeumannPoly_ne_zero (i : ℕ) : shenNeumannPoly i ≠ 0 := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · intro h0
    have hdeg := natDegree_shenNeumannPoly (Nat.pos_of_ne_zero hi0)
    rw [h0, Polynomial.natDegree_zero] at hdeg; omega

/-- Right-endpoint homogeneous Neumann boundary condition `(shenNeumannPoly i)'(1) = 0`. -/
@[simp]
theorem deriv_eval_one_shenNeumannPoly (i : ℕ) :
    (shenNeumannPoly i).derivative.eval 1 = 0 := by
  rw [shenNeumannPoly_def, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    deriv_legendre_eval_one, deriv_legendre_eval_one]
  push_cast
  have hden : ((i : ℝ) + 2) * ((i : ℝ) + 3) ≠ 0 := by positivity
  field_simp [hden]; ring

/-- Left-endpoint homogeneous Neumann boundary condition `(shenNeumannPoly i)'(-1) = 0`. -/
@[simp]
theorem deriv_eval_neg_one_shenNeumannPoly (i : ℕ) :
    (shenNeumannPoly i).derivative.eval (-1) = 0 := by
  rw [shenNeumannPoly_def, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    deriv_legendre_eval_neg_one, deriv_legendre_eval_neg_one]
  have hpow : (-1 : ℝ) ^ (i + 2 + 1) = (-1 : ℝ) ^ (i + 1) := by
    rw [show i + 2 + 1 = (i + 1) + 2 by omega, pow_add]; norm_num
  rw [hpow]; push_cast
  have hden : ((i : ℝ) + 2) * ((i : ℝ) + 3) ≠ 0 := by positivity
  field_simp [hden]; ring

private lemma sum_C_mul_shenNeumann_eq_zero :
    ∀ (n : ℕ) (c : ℕ → ℝ),
      (∑ i ∈ Finset.range n, Polynomial.C (c i) * shenNeumannPoly i) = 0 →
      ∀ i < n, c i = 0 := by
  intro n
  induction n with
  | zero => intro c _ i hi; omega
  | succ n ih =>
    intro c hsum i hi
    rcases eq_or_ne n 0 with rfl | hn0
    · obtain rfl : i = 0 := by omega
      simpa using hsum
    · have hc_top : c n = 0 := by
        have hcoeff := congr_arg (fun p : ℝ[X] ↦ p.coeff (n + 2)) hsum
        rw [Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
          Polynomial.coeff_zero] at hcoeff
        have hlt : ∑ j ∈ Finset.range n,
            (Polynomial.C (c j) * shenNeumannPoly j).coeff (n + 2) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ Polynomial.coeff_eq_zero_of_natDegree_lt <|
            ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_shenNeumannPoly_le j)).trans_lt
              (by have := Finset.mem_range.mp hj; omega)
        rw [hlt, zero_add, Polynomial.coeff_C_mul] at hcoeff
        have hn_lc : (shenNeumannPoly n).coeff (n + 2) ≠ 0 := by
          rw [← natDegree_shenNeumannPoly (Nat.pos_of_ne_zero hn0)]
          exact Polynomial.leadingCoeff_ne_zero.mpr (shenNeumannPoly_ne_zero n)
        exact (mul_eq_zero.mp hcoeff).resolve_right hn_lc
      rw [Finset.sum_range_succ, hc_top, map_zero, zero_mul, add_zero] at hsum
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
      · exact ih c hsum i hilt
      · exact hc_top

/-- Linear independence of the finite Shen–Legendre family `{shenNeumannPoly i | i ≤ k}`. -/
theorem linearIndependent_shenNeumannPoly (k : ℕ) :
    LinearIndependent ℝ (fun i : Fin (k + 1) ↦ shenNeumannPoly i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  let c : ℕ → ℝ := fun j ↦ if hj : j < k + 1 then g ⟨j, hj⟩ else 0
  have hsum : ∑ j ∈ Finset.range (k + 1), Polynomial.C (c j) * shenNeumannPoly j = 0 := by
    have heq : (∑ j ∈ Finset.range (k + 1), Polynomial.C (c j) * shenNeumannPoly j) =
        ∑ j : Fin (k + 1), g j • shenNeumannPoly j := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ Polynomial.C (c j) * shenNeumannPoly j)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [c, j.isLt, ↓reduceDIte, Polynomial.smul_eq_C_mul]
    rw [heq, hg]
  have hzero := sum_C_mul_shenNeumann_eq_zero (k + 1) c hsum i.val i.isLt
  simpa only [c, i.isLt, ↓reduceDIte] using hzero

/-- Subspace of polynomials of degree at most `k + 2` satisfying homogeneous Neumann boundary
conditions at `-1` and `1`. -/
def neumannPolySubspace (k : ℕ) : Submodule ℝ ℝ[X] where
  carrier := {u : ℝ[X] | u.natDegree ≤ k + 2 ∧ u.derivative.eval (-1) = 0 ∧ u.derivative.eval 1 = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hud, hun, huo⟩ ⟨hvd, hvn, hvo⟩
    exact ⟨(Polynomial.natDegree_add_le u v).trans (max_le hud hvd),
      by simp [hun, hvn], by simp [huo, hvo]⟩
  smul_mem' := by
    rintro c u ⟨hud, hun, huo⟩
    exact ⟨(Polynomial.natDegree_smul_le c u).trans hud,
      by simp [Polynomial.smul_eq_C_mul, hun], by simp [Polynomial.smul_eq_C_mul, huo]⟩

/-- Membership characterization for `neumannPolySubspace`. -/
@[simp]
theorem mem_neumannPolySubspace_iff (k : ℕ) (u : ℝ[X]) :
    u ∈ neumannPolySubspace k ↔
      u.natDegree ≤ k + 2 ∧ u.derivative.eval (-1) = 0 ∧ u.derivative.eval 1 = 0 :=
  Iff.rfl

/-- Characterization of `neumannPolySubspace k` as the linear span of the Shen–Legendre basis
`{shenNeumannPoly 0, ..., shenNeumannPoly k}`. -/
theorem span_shenNeumannPoly_eq (k : ℕ) :
    Submodule.span ℝ (Set.range (fun i : Fin (k + 1) ↦ shenNeumannPoly i)) =
      neumannPolySubspace k := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_neumannPolySubspace_iff]
    exact ⟨(natDegree_shenNeumannPoly_le i.val).trans (by omega),
      deriv_eval_neg_one_shenNeumannPoly i.val, deriv_eval_one_shenNeumannPoly i.val⟩
  · intro u hu
    induction k generalizing u with
    | zero =>
      rw [mem_neumannPolySubspace_iff] at hu
      rcases hu with ⟨hdeg, hneg, hone⟩
      have hd_deg : u.derivative.natDegree ≤ 1 := by
        by_cases hu0 : u = 0
        · simp [hu0]
        · exact (Polynomial.natDegree_derivative_le u).trans (by omega)
      have hd_eq := Polynomial.eq_X_add_C_of_natDegree_le_one hd_deg
      have h1 := congr_arg (Polynomial.eval (1 : ℝ)) hd_eq
      have h2 := congr_arg (Polynomial.eval (-1 : ℝ)) hd_eq
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        mul_one, mul_neg_one] at h1 h2
      have hc1 : u.derivative.coeff 1 = 0 := by linarith
      have hc0 : u.derivative.coeff 0 = 0 := by linarith
      have hd0 : u.derivative = 0 := by rw [hd_eq, hc1, hc0]; simp
      have hu_const := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hd0)
      rw [hu_const, ← mul_one (Polynomial.C (u.coeff 0)), ← Polynomial.smul_eq_C_mul,
        ← shenNeumannPoly_zero]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    | succ k ih =>
      rw [mem_neumannPolySubspace_iff] at hu
      rcases hu with ⟨hdeg, hneg, hone⟩
      set b : ℝ[X] := shenNeumannPoly (k + 1)
      have hb_deg : b.natDegree = k + 3 := natDegree_shenNeumannPoly (by omega)
      have hb_coeff_ne : b.coeff (k + 3) ≠ 0 := by
        rw [← hb_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr (shenNeumannPoly_ne_zero (k + 1))
      set c : ℝ := u.coeff (k + 3) / b.coeff (k + 3)
      set v : ℝ[X] := u - c • b
      have hv_deg_le : v.natDegree ≤ k + 3 := (Polynomial.natDegree_sub_le _ _).trans
        (max_le hdeg ((Polynomial.natDegree_smul_le c b).trans hb_deg.le))
      have hv_coeff : v.coeff (k + 3) = 0 := by
        simp only [v, Polynomial.smul_eq_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, c,
          div_mul_cancel₀ _ hb_coeff_ne, sub_self]
      have hv_deg : v.natDegree ≤ k + 2 := by
        by_cases hv0 : v = 0
        · simp [hv0]
        · have hne : v.natDegree ≠ k + 3 := fun h ↦
            Polynomial.leadingCoeff_ne_zero.mpr hv0 (by rw [Polynomial.leadingCoeff, h, hv_coeff])
          omega
      have hv_mem : v ∈ neumannPolySubspace k := by
        rw [mem_neumannPolySubspace_iff]
        refine ⟨hv_deg, ?_, ?_⟩
        · simp [v, b, Polynomial.smul_eq_C_mul, hneg]
        · simp [v, b, Polynomial.smul_eq_C_mul, hone]
      have hsub : Set.range (fun i : Fin (k + 1) ↦ shenNeumannPoly i) ⊆
          Set.range (fun i : Fin (k + 2) ↦ shenNeumannPoly i) := by
        rintro _ ⟨i, rfl⟩
        exact ⟨i.castSucc, rfl⟩
      have hv_span := Submodule.span_mono hsub (ih hv_mem)
      have hb_span : c • b ∈
          Submodule.span ℝ (Set.range (fun i : Fin (k + 2) ↦ shenNeumannPoly i)) :=
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last (k + 1), rfl⟩)
      rw [show u = v + c • b by simp [v]]
      exact Submodule.add_mem _ hv_span hb_span

end ShenBasis

/-! ### Legendre $L^2$ projection and Gauss–Lobatto compatibility bridges -/

section ProjectionAndInterpolation

/-- Additivity of `Approximation.legendreProjIcc` for interval-integrable functions on `(-1, 1)`. -/
theorem legendreProjIcc_add (N : ℕ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) (hg : IntervalIntegrable g volume (-1) 1) :
    Approximation.legendreProjIcc N (fun x ↦ f x + g x) =
      Approximation.legendreProjIcc N f + Approximation.legendreProjIcc N g := by
  simp only [Approximation.legendreProjIcc_def, Approximation.legendreCoeffIcc_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfk := hf.mul_continuousOn (Polynomial.legendre k).continuous.continuousOn
  have hgk := hg.mul_continuousOn (Polynomial.legendre k).continuous.continuousOn
  have hadd : (fun x ↦ (f x + g x) * (Polynomial.legendre k).eval x) =
      fun x ↦ f x * (Polynomial.legendre k).eval x + g x * (Polynomial.legendre k).eval x := by
    ext x; ring
  rw [hadd, intervalIntegral.integral_add hfk hgk, mul_add, map_add, add_mul]

/-- Scalar homogeneity of `Approximation.legendreProjIcc`. -/
theorem legendreProjIcc_smul (N : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    Approximation.legendreProjIcc N (fun x ↦ c * f x) =
      Polynomial.C c * Approximation.legendreProjIcc N f := by
  simp only [Approximation.legendreProjIcc_def, Approximation.legendreCoeffIcc_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : (fun x ↦ c * f x * (Polynomial.legendre k).eval x) =
      fun x ↦ c * (f x * (Polynomial.legendre k).eval x) := by ext x; ring
  rw [hmul, intervalIntegral.integral_const_mul, ← mul_assoc (Polynomial.C c), ← Polynomial.C_mul]
  congr 2; ring

/-- The Legendre $L^2$ projection preserves the constant function `1`. -/
theorem legendreProjIcc_const_one (N : ℕ) :
    Approximation.legendreProjIcc N (fun _ ↦ 1) = 1 := by
  simpa only [Polynomial.eval_one] using
    Approximation.legendreProjIcc_poly (p := N) (q := 1) (by simp)

/-- Orthogonality property in `weightedInner 0 0` for `Approximation.legendreProjIcc`:
$(\Pi_N^{0,0} f, q)_{w^{0,0}} = (f, q)_{w^{0,0}}$ for `q.natDegree ≤ N`. -/
theorem weightedInner_legendreProjIcc_eq (N : ℕ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) {q : ℝ[X]} (hq : q.natDegree ≤ N) :
    weightedInner 0 0 (fun x ↦ (Approximation.legendreProjIcc N f).eval x)
        (fun x ↦ q.eval x) =
      weightedInner 0 0 f (fun x ↦ q.eval x) := by
  have h0 := Approximation.integral_sub_legendreProjIcc_mul_eval hf hq
  have hI1 : IntervalIntegrable (fun t ↦ f t * q.eval t) volume (-1) 1 :=
    hf.mul_continuousOn q.continuous.continuousOn
  have hI2 : IntervalIntegrable
      (fun t ↦ (Approximation.legendreProjIcc N f).eval t * q.eval t) volume (-1) 1 :=
    ((Approximation.legendreProjIcc N f).continuous.mul q.continuous).intervalIntegrable (-1) 1
  have hfun : (fun t ↦ (f t - (Approximation.legendreProjIcc N f).eval t) * q.eval t) =
      fun t ↦ f t * q.eval t - (Approximation.legendreProjIcc N f).eval t * q.eval t := by
    ext t; ring
  rw [hfun, intervalIntegral.integral_sub hI1 hI2] at h0
  rw [weightedInner_zero_zero, weightedInner_zero_zero]
  linarith

/-- Gauss–Lobatto–Legendre interpolation fixes `Approximation.legendreProjIcc N f`:
$I_N^{0,0}(\Pi_N^{0,0} f) = \Pi_N^{0,0} f$. -/
theorem gaussLobattoInterp_legendreProjIcc (N : ℕ) (f : ℝ → ℝ) :
    Quadrature.gaussLobattoInterp N (fun x ↦ (Approximation.legendreProjIcc N f).eval x) =
      Approximation.legendreProjIcc N f :=
  Quadrature.gaussLobattoInterp_poly (Approximation.natDegree_legendreProjIcc_le N f)

end ProjectionAndInterpolation

/-! ### Energy integration-by-parts identities -/

section EnergyIdentities

/-- Integration by parts for $(e, e'')_{w^{0,0}}$ under homogeneous Neumann boundary conditions:
$-(e, e'')_{w^{0,0}} = \|e'\|_{w^{0,0}}^2$. -/
theorem weightedInner_neg_poly_deriv2_eq {e : ℝ[X]}
    (he_neg : e.derivative.eval (-1) = 0) (he_one : e.derivative.eval 1 = 0) :
    -weightedInner 0 0 (fun x ↦ e.eval x) (fun x ↦ e.derivative.derivative.eval x) =
      weightedNormSq 0 0 (fun x ↦ e.derivative.eval x) := by
  let F : ℝ → ℝ := fun x ↦ e.eval x * e.derivative.eval x
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (e.derivative.eval x * e.derivative.eval x +
      e.eval x * e.derivative.derivative.eval x) x := fun x _ ↦
    (e.hasDerivAt x).mul (e.derivative.hasDerivAt x)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_poly_mul.add intervalIntegrable_poly_mul)
  have hbd : F 1 - F (-1) = 0 := by simp [F, he_one, he_neg]
  rw [hbd, intervalIntegral.integral_add intervalIntegrable_poly_mul intervalIntegrable_poly_mul]
    at hftc
  rw [weightedInner_zero_zero, weightedNormSq_zero_zero]; simp_rw [sq]; linarith

/-- Polynomial divisibility factorization $e' = (X + 1) q$ when $e'(-1) = 0$. -/
theorem exists_factor_X_add_one_deriv {e : ℝ[X]} (he_neg : e.derivative.eval (-1) = 0) :
    ∃ q : ℝ[X], e.derivative = (Polynomial.X + 1) * q := by
  have hdvd : Polynomial.X - Polynomial.C (-1 : ℝ) ∣ e.derivative :=
    Polynomial.dvd_iff_isRoot.mpr he_neg
  rwa [map_neg, map_one, sub_neg_eq_add] at hdvd

/-- Spherical divergence integration-by-parts identity: for $e' = (X + 1) q$ with $e'(1) = 0$,
$(e'' + 2q, e'')_{w^{0,0}} = \|e''\|_{w^{0,0}}^2 + \|q\|_{w^{0,0}}^2$. -/
theorem weightedInner_sphericalDiv_deriv2_eq {e q : ℝ[X]}
    (hq : e.derivative = (Polynomial.X + 1) * q) (he_one : e.derivative.eval 1 = 0) :
    weightedInner 0 0 (fun x ↦ (e.derivative.derivative + 2 * q).eval x)
        (fun x ↦ e.derivative.derivative.eval x) =
      weightedNormSq 0 0 (fun x ↦ e.derivative.derivative.eval x) +
        weightedNormSq 0 0 (fun x ↦ q.eval x) := by
  have hq_one : q.eval 1 = 0 := by
    have hev := congr_arg (Polynomial.eval (1 : ℝ)) hq
    simp only [he_one, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one] at hev
    linarith
  have he2 : e.derivative.derivative = q + (Polynomial.X + 1) * q.derivative := by
    rw [hq, Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_one, add_zero, one_mul]
  let F : ℝ → ℝ := fun x ↦ (x + 1) * (q.eval x) ^ 2
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F ((q.eval x) ^ 2 + 2 * q.eval x * ((x + 1) * q.derivative.eval x)) x :=
    fun x _ ↦ ((hasDerivAt_id x).add_const 1 |>.mul ((q.hasDerivAt x).pow 2)).congr_deriv
      (by dsimp only [Pi.pow_apply, id_eq]; ring)
  have hintF : IntervalIntegrable
      (fun x ↦ (q.eval x) ^ 2 + 2 * q.eval x * ((x + 1) * q.derivative.eval x)) volume (-1) 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ _).intervalIntegrable (-1) 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintF
  rw [show F 1 - F (-1) = 0 by simp [F, hq_one]] at hftc
  have hsplit :
      (fun x ↦ (e.derivative.derivative + 2 * q).eval x * e.derivative.derivative.eval x) =
      fun x ↦ ((e.derivative.derivative.eval x) ^ 2 + (q.eval x) ^ 2) +
        ((q.eval x) ^ 2 + 2 * q.eval x * ((x + 1) * q.derivative.eval x)) := by
    ext x
    have he2x : e.derivative.derivative.eval x = q.eval x + (x + 1) * q.derivative.eval x := by
      rw [he2]; simp [Polynomial.eval_add, Polynomial.eval_mul]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
    linear_combination 2 * q.eval x * he2x
  have hint_sq1 :
      IntervalIntegrable (fun x ↦ (e.derivative.derivative.eval x) ^ 2) volume (-1) 1 :=
    (e.derivative.derivative.continuous.pow 2).intervalIntegrable (-1) 1
  have hint_sq2 : IntervalIntegrable (fun x ↦ (q.eval x) ^ 2) volume (-1) 1 :=
    (q.continuous.pow 2).intervalIntegrable (-1) 1
  rw [weightedInner_zero_zero, weightedNormSq_zero_zero, weightedNormSq_zero_zero, hsplit,
    intervalIntegral.integral_add (hint_sq1.add hint_sq2) hintF, hftc, add_zero,
    intervalIntegral.integral_add hint_sq1 hint_sq2]

/-- Advection integration-by-parts identity: for $e'(1) = 0$,
$((x + 1) e', e'')_{w^{0,0}} = -\frac{1}{2} \|e'\|_{w^{0,0}}^2$. -/
theorem weightedInner_advection_deriv2_eq {e : ℝ[X]} (he_one : e.derivative.eval 1 = 0) :
    weightedInner 0 0 (fun x ↦ (x + 1) * e.derivative.eval x)
        (fun x ↦ e.derivative.derivative.eval x) =
      -(1 / 2) * weightedNormSq 0 0 (fun x ↦ e.derivative.eval x) := by
  let F : ℝ → ℝ := fun x ↦ (x + 1) * (e.derivative.eval x) ^ 2
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F ((e.derivative.eval x) ^ 2 +
      2 * ((x + 1) * e.derivative.eval x * e.derivative.derivative.eval x)) x := fun x _ ↦
    ((hasDerivAt_id x).add_const 1 |>.mul ((e.derivative.hasDerivAt x).pow 2)).congr_deriv
      (by dsimp only [Pi.pow_apply, id_eq]; ring)
  have hint1 : IntervalIntegrable (fun x ↦ (e.derivative.eval x) ^ 2) volume (-1) 1 :=
    (e.derivative.continuous.pow 2).intervalIntegrable (-1) 1
  have hint2 : IntervalIntegrable
      (fun x ↦ 2 * ((x + 1) * e.derivative.eval x * e.derivative.derivative.eval x))
      volume (-1) 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ _).intervalIntegrable (-1) 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  rw [show F 1 - F (-1) = 0 by simp [F, he_one],
    intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  rw [weightedInner_zero_zero, weightedNormSq_zero_zero]
  linarith

end EnergyIdentities

end Papers.arxiv_2203_16453
