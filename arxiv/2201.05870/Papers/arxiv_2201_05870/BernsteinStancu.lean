module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Meleşteu, Mihai N. Pascu, Nicolae R.
   Pascu, "Convex ordering of P\'{o}lya random variables and monotonicity of the error estimate
   of Bernstein-Stancu operators", arXiv:2201.05870, https://arxiv.org/abs/2201.05870. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Diana Meleşteu, Mihai N. Pascu, and
Nicolae R. Pascu, "Convex ordering of Pólya random variables and monotonicity of the error
estimate of Bernstein-Stancu operators", arXiv:2201.05870 (v1),
https://arxiv.org/abs/2201.05870. Original paper copyright (c) 2022 Diana Meleşteu,
Mihai N. Pascu, and Nicolae R. Pascu, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.ConstructiveApproximationCarleman.BernsteinOperator
public import PaperLib.Probability.Combinatorics.PolyaUrn.StepFactorialLaw

/-!
# Pólya, Bernstein–Stancu, and Pascu Operators, Jensen Nonnegativity, and Step Rigidity

This module formalizes the Pólya, Bernstein, Bernstein–Stancu, and Pascu approximation operators
from Section 2 and the Jensen nonnegativity and polynomial-ratio rigidity foundations from
Section 4 of Diana Meleşteu, Mihai N. Pascu, and Nicolae R. Pascu, *Convex ordering of Pólya
random variables and monotonicity of the error estimate of Bernstein-Stancu operators*
(`main.tex`, `arXiv:2201.05870v1`), proved in Lean with standard
axioms:

1. **General Pólya operator (`Papers.arxiv_2201_05870.polyaApproxOperator`)**: finite-sum
   definition $P_n^{a, b, c}(f) = \sum_{k=0}^{n} f(k / n)\, p_{n, k}^{a, b, c}$, Bochner expectation
   representation under `ProbabilityTheory.polyaStepLaw`, linearity, affine reproduction, and
   dependence on $f$ solely through $[0, 1]$ for $n \ge 1$.
2. **Bernstein–Stancu, Bernstein, and Pascu operators
   (`Papers.arxiv_2201_05870.bernsteinStancuOperator`, `Papers.arxiv_2201_05870.pascuStep`,
   `Papers.arxiv_2201_05870.pascuOperator`)**: specialization
   $P_n^c(f; x) = P_n^{x, 1 - x, c}(f)$,
   identities at $c = 0$ recovering `Polynomial.bernsteinOperator` and `bernsteinApproximation`,
   exact $n = 1$ linear interpolation $f(0)(1 - x) + f(1)x$, endpoint interpolation at $x = 0$ and
   $x = 1$, affine reproduction, and Pascu–Pascu–Tripşa's pointwise minimal admissible replacement
   step $c = -\min(x, 1 - x) / (n - 1)$.
3. **Jensen error nonnegativity**: for every $f$ convex on $[0, 1]$, $n \ge 1$, $x \in [0, 1]$,
   and admissible step $c$, $f(x) \le P_n^c(f; x)$ and $|P_n^c(f; x) - f(x)| = P_n^c(f; x) - f(x)$.
4. **Polynomial-ratio rigidity in the replacement step $c$**: if $c \mapsto P_n^c(f; x)$ is
   constant on a non-degenerate admissible interval $[c_1, c_2]$ ($c_1 < c_2$) for $n \ge 2$ and
   $x \in [0, 1]$, clearing the positive rising-factorial denominator $1^{[n, c]}$ yields a
   polynomial identity in $c$ whose constant and degree-$(n - 1)$ coefficients force
   $B_n(f)(x) = B_1(f)(x)$ without positivity or continuity assumptions on $f$.
5. **Quadratic witnesses and sharpness**: explicit evaluations for $f(t) = t^2$ at $n = 3$,
   $x = 1 / 2$ confirming strict separation $0 < |R_3(t^2)(1/2) - 1/4| < |B_3(t^2)(1/2) - 1/4|
   < |P_3^1(t^2)(1/2) - 1/4|$ and $B_3(t^2)(1/2) \ne B_1(t^2)(1/2)$, together with sharpness of
   the denominator positivity bound at $1 + (n - 1) c = 0$.

## Main declarations

- `Papers.arxiv_2201_05870.polyaApproxOperator`,
  `Papers.arxiv_2201_05870.polyaApproxOperator_eq_integral`,
  `Papers.arxiv_2201_05870.polyaApproxOperator_const`,
  `Papers.arxiv_2201_05870.polyaApproxOperator_id`,
  `Papers.arxiv_2201_05870.polyaApproxOperator_affine`,
  `Papers.arxiv_2201_05870.polyaApproxOperator_congr_Icc`: general Pólya approximation
  functional, expectation bridge, affine reproduction, and $[0, 1]$-congruence.
- `Papers.arxiv_2201_05870.bernsteinStancuOperator`,
  `Papers.arxiv_2201_05870.bernsteinStancuOperator_zero_eq_eval_bernsteinOperator`,
  `Papers.arxiv_2201_05870.bernsteinStancuOperator_zero_eq_bernsteinApproximation`,
  `Papers.arxiv_2201_05870.bernsteinStancuOperator_one`,
  `Papers.arxiv_2201_05870.eval_bernsteinOperator_one`,
  `Papers.arxiv_2201_05870.bernsteinStancuOperator_eval_zero`,
  `Papers.arxiv_2201_05870.bernsteinStancuOperator_eval_one`,
  `Papers.arxiv_2201_05870.bernsteinStancuOperator_affine`: Bernstein–Stancu operator, Bernstein
  bridges at $c = 0$, $n = 1$ linear interpolant, endpoint interpolation, and affine reproduction.
- `Papers.arxiv_2201_05870.pascuStep`, `Papers.arxiv_2201_05870.pascuOperator`,
  `Papers.arxiv_2201_05870.isPolyaStepAdmissible_unit_iff_pascuStep_le`,
  `Papers.arxiv_2201_05870.isPolyaStepAdmissible_pascuStep`,
  `Papers.arxiv_2201_05870.pascuStep_lt_zero`, `Papers.arxiv_2201_05870.pascuOperator_affine`:
  Pascu–Pascu–Tripşa minimal replacement parameter and operator $R_n$.
- `Papers.arxiv_2201_05870.le_bernsteinStancuOperator_of_convexOn`,
  `Papers.arxiv_2201_05870.abs_bernsteinStancuOperator_sub_eq`,
  `Papers.arxiv_2201_05870.le_pascuOperator_of_convexOn`: Jensen's inequality and signed-error
  identity for convex functions on $[0, 1]$.
- `Papers.arxiv_2201_05870.eval_bernsteinOperator_eq_one_of_bernsteinStancuOperator_const`:
  polynomial-ratio rigidity forcing $B_n(f)(x) = B_1(f)(x)$ whenever $c \mapsto P_n^c(f; x)$ is
  constant on a non-degenerate admissible interval $[c_1, c_2]$.
- `Papers.arxiv_2201_05870.convexOn_Icc_sq`, `Papers.arxiv_2201_05870.pascuStep_three_half`,
  `Papers.arxiv_2201_05870.pascuOperator_three_sq_half`,
  `Papers.arxiv_2201_05870.eval_bernsteinOperator_three_sq_half`,
  `Papers.arxiv_2201_05870.eval_bernsteinOperator_one_sq_half`,
  `Papers.arxiv_2201_05870.eval_bernsteinOperator_three_sq_half_ne_one`,
  `Papers.arxiv_2201_05870.bernsteinStancuOperator_three_one_sq_half`,
  `Papers.arxiv_2201_05870.strict_error_hierarchy_three_sq_half`,
  `Papers.arxiv_2201_05870.bernsteinStancuOperator_two_neg_one_const_zero_ne`: concrete quadratic
  and endpoint sharpness witnesses.

## Source correspondence

- `main.tex` (, eq. (2.5)): formalized as
  `Papers.arxiv_2201_05870.polyaApproxOperator` and
  `Papers.arxiv_2201_05870.polyaApproxOperator_eq_integral`.
- `main.tex` (, eq. (2.6)): formalized
  via `Papers.arxiv_2201_05870.bernsteinStancuOperator_zero_eq_eval_bernsteinOperator` and
  `Papers.arxiv_2201_05870.bernsteinStancuOperator_zero_eq_bernsteinApproximation`.
- `main.tex` (, eq. (2.7)):
  formalized as `Papers.arxiv_2201_05870.bernsteinStancuOperator`.
- `main.tex` (, eq. (2.8)): formalized as
  `Papers.arxiv_2201_05870.pascuStep`, `Papers.arxiv_2201_05870.pascuOperator`,
  `Papers.arxiv_2201_05870.isPolyaStepAdmissible_unit_iff_pascuStep_le`, and
  `Papers.arxiv_2201_05870.isPolyaStepAdmissible_pascuStep`.
- `main.tex` (Section 4, proof of
  , Jensen step, lines 631–637): formalized as
  `Papers.arxiv_2201_05870.le_bernsteinStancuOperator_of_convexOn` and
  `Papers.arxiv_2201_05870.abs_bernsteinStancuOperator_sub_eq`.
- `main.tex` (Section 4, proof of
  , –, lines 641–705):
  formalized as
  `Papers.arxiv_2201_05870.eval_bernsteinOperator_eq_one_of_bernsteinStancuOperator_const`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PaperLib PaperLib.ProbabilityTheory
open scoped BigOperators Polynomial

namespace Papers.arxiv_2201_05870

/-! ### General Pólya approximation operator -/

section PolyaApproxOperator

private lemma div_natCast_mem_Icc {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hkn)⟩

/-- The general Pólya approximation functional
$P_n^{a, b, c}(f) = \sum_{k=0}^{n} f(k / n)\, p_{n, k}^{a, b, c}$ associated to trial count
$n \in \mathbb{N}$ and real Pólya–Eggenberger urn parameters $(a, b, c) \in \mathbb{R}^3$. -/
noncomputable def polyaApproxOperator (n : ℕ) (a b c : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / n) * polyaStepProb n a b c k

/-- Function-level definitional unfolding of `Papers.arxiv_2201_05870.polyaApproxOperator`. -/
lemma polyaApproxOperator_def (n : ℕ) (a b c : ℝ) :
    polyaApproxOperator n a b c =
      fun f ↦ ∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / n) * polyaStepProb n a b c k := rfl

@[simp, grind =]
lemma polyaApproxOperator_apply (n : ℕ) (a b c : ℝ) (f : ℝ → ℝ) :
    polyaApproxOperator n a b c f =
      ∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / n) * polyaStepProb n a b c k := rfl

/-- Under `IsPolyaStepAdmissible n a b c`, `polyaApproxOperator n a b c f` equals the Bochner
expectation $\int f(y / n)\, \mathrm{d}\mu_{n, a, b, c}(y)$ with respect to
`polyaStepLaw n a b c`. -/
theorem polyaApproxOperator_eq_integral {n : ℕ} {a b c : ℝ}
    (h : IsPolyaStepAdmissible n a b c) (f : ℝ → ℝ) :
    polyaApproxOperator n a b c f = ∫ y, f (y / n) ∂(polyaStepLaw n a b c) := by
  rw [polyaApproxOperator_apply, integral_polyaStepLaw h (fun y ↦ f (y / n))]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Additivity of `Papers.arxiv_2201_05870.polyaApproxOperator` in the test function $f$. -/
theorem polyaApproxOperator_add (n : ℕ) (a b c : ℝ) (f g : ℝ → ℝ) :
    polyaApproxOperator n a b c (f + g) =
      polyaApproxOperator n a b c f + polyaApproxOperator n a b c g := by
  simp only [polyaApproxOperator_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `Papers.arxiv_2201_05870.polyaApproxOperator` in the test function
$f$. -/
theorem polyaApproxOperator_smul (n : ℕ) (a b c r : ℝ) (f : ℝ → ℝ) :
    polyaApproxOperator n a b c (r • f) = r * polyaApproxOperator n a b c f := by
  simp only [polyaApproxOperator_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Under `IsPolyaStepAdmissible n a b c`, `polyaApproxOperator` reproduces every constant
function $t \mapsto r$. -/
theorem polyaApproxOperator_const {n : ℕ} {a b c : ℝ}
    (h : IsPolyaStepAdmissible n a b c) (r : ℝ) :
    polyaApproxOperator n a b c (fun _ ↦ r) = r := by
  rw [polyaApproxOperator_apply, ← Finset.mul_sum, sum_polyaStepProb h, mul_one]

/-- For $n \ge 1$ and admissible parameters $(n, a, b, c)$, `polyaApproxOperator` maps the identity
function to the initial first-color proportion $\frac{a}{a + b}$. -/
theorem polyaApproxOperator_id {n : ℕ} (hn : 1 ≤ n) {a b c : ℝ}
    (h : IsPolyaStepAdmissible n a b c) :
    polyaApproxOperator n a b c id = a / (a + b) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [polyaApproxOperator_apply]
  have hsum : ∑ k ∈ Finset.range (n + 1), id ((k : ℝ) / n) * polyaStepProb n a b c k =
      (∑ k ∈ Finset.range (n + 1), (k : ℝ) * polyaStepProb n a b c k) / n := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [id_eq, div_mul_eq_mul_div]
  rw [hsum, sum_mul_polyaStepProb h, div_right_comm, mul_div_cancel_left₀ a hn_ne]

/-- For $n \ge 1$ and admissible parameters $(n, a, b, c)$, `polyaApproxOperator` evaluates any
affine function $t \mapsto \alpha t + \beta$ to $\alpha \frac{a}{a + b} + \beta$. -/
theorem polyaApproxOperator_affine {n : ℕ} (hn : 1 ≤ n) {a b c : ℝ}
    (h : IsPolyaStepAdmissible n a b c) (α β : ℝ) :
    polyaApproxOperator n a b c (fun t ↦ α * t + β) = α * (a / (a + b)) + β := by
  have hfun : (fun t : ℝ ↦ α * t + β) = α • id + fun _ ↦ β := by
    ext t
    simp [smul_eq_mul]
  rw [hfun, polyaApproxOperator_add, polyaApproxOperator_smul, polyaApproxOperator_id hn h,
    polyaApproxOperator_const h]

/-- For $n \ge 1$, `polyaApproxOperator n a b c f` depends on $f$ only through its values on
$[0, 1]$, since every sample node $k / n$ ($0 \le k \le n$) belongs to $[0, 1]$. -/
theorem polyaApproxOperator_congr_Icc {n : ℕ} (hn : 1 ≤ n) (a b c : ℝ) {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.Icc 0 1)) :
    polyaApproxOperator n a b c f = polyaApproxOperator n a b c g := by
  rw [polyaApproxOperator_apply, polyaApproxOperator_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hfg (div_natCast_mem_Icc hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))]

end PolyaApproxOperator

/-! ### Bernstein–Stancu, Bernstein, and Pascu operators -/

section BernsteinStancuAndPascu

/-- The Bernstein–Stancu (Pólya–Stancu) operator
$P_n^c(f; x) = P_n^{x, 1 - x, c}(f) = \sum_{k=0}^{n} f(k / n)\, p_{n, k}^{x, 1 - x, c}$ with trial
count $n \in \mathbb{N}$ and replacement step parameter $c \in \mathbb{R}$. -/
noncomputable def bernsteinStancuOperator (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  polyaApproxOperator n x (1 - x) c f

/-- Function-level definitional unfolding of
`Papers.arxiv_2201_05870.bernsteinStancuOperator`. -/
lemma bernsteinStancuOperator_def (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    bernsteinStancuOperator n c f = fun x ↦ polyaApproxOperator n x (1 - x) c f := rfl

@[simp, grind =]
lemma bernsteinStancuOperator_apply (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    bernsteinStancuOperator n c f x = polyaApproxOperator n x (1 - x) c f := rfl

/-- Under `IsPolyaStepAdmissible n x (1 - x) c`, `bernsteinStancuOperator n c f x` equals the
Bochner expectation $\int f(y / n)\, \mathrm{d}\mu_{n, x, 1 - x, c}(y)$. -/
theorem bernsteinStancuOperator_eq_integral {n : ℕ} {x c : ℝ}
    (h : IsPolyaStepAdmissible n x (1 - x) c) (f : ℝ → ℝ) :
    bernsteinStancuOperator n c f x = ∫ y, f (y / n) ∂(polyaStepLaw n x (1 - x) c) :=
  polyaApproxOperator_eq_integral h f

/-- Pointwise additivity of `Papers.arxiv_2201_05870.bernsteinStancuOperator` in $f$. -/
theorem bernsteinStancuOperator_add (n : ℕ) (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    bernsteinStancuOperator n c (f + g) x =
      bernsteinStancuOperator n c f x + bernsteinStancuOperator n c g x :=
  polyaApproxOperator_add n x (1 - x) c f g

/-- Pointwise scalar homogeneity of `Papers.arxiv_2201_05870.bernsteinStancuOperator` in $f$. -/
theorem bernsteinStancuOperator_smul (n : ℕ) (c r : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    bernsteinStancuOperator n c (r • f) x = r * bernsteinStancuOperator n c f x :=
  polyaApproxOperator_smul n x (1 - x) c r f

/-- For $n \ge 1$, `bernsteinStancuOperator n c f x` depends on $f$ only through its restriction to
$[0, 1]$. -/
theorem bernsteinStancuOperator_congr_Icc {n : ℕ} (hn : 1 ≤ n) (c : ℝ) {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.Icc 0 1)) (x : ℝ) :
    bernsteinStancuOperator n c f x = bernsteinStancuOperator n c g x :=
  polyaApproxOperator_congr_Icc hn x (1 - x) c hfg

/-- At zero replacement step $c = 0$, the Bernstein–Stancu operator coincides everywhere with
evaluation of the algebraic Bernstein polynomial `Polynomial.bernsteinOperator n f`.
Tagged `@[simp high]` so it simplifies before `bernsteinStancuOperator_apply` expands. -/
@[simp high]
theorem bernsteinStancuOperator_zero_eq_eval_bernsteinOperator (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    bernsteinStancuOperator n 0 f x = (Polynomial.bernsteinOperator n f).eval x := by
  rw [bernsteinStancuOperator_apply, polyaApproxOperator_apply, Polynomial.eval_bernsteinOperator,
    Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ f ((k : ℝ) / n) * (bernsteinPolynomial ℝ n k).eval x)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [polyaStepProb_zero_step_unit]

/-- For every continuous function $f \in C([0, 1], \mathbb{R})$ extended via `Set.IccExtend` to
$\mathbb{R}$ and every $x \in [0, 1]$, the $c = 0$ Bernstein–Stancu operator coincides with
`bernsteinApproximation n f x`. -/
theorem bernsteinStancuOperator_zero_eq_bernsteinApproximation (n : ℕ)
    (f : C(unitInterval, ℝ)) (x : unitInterval) :
    bernsteinStancuOperator n 0 (Set.IccExtend zero_le_one f) x =
      bernsteinApproximation n f x := by
  rw [bernsteinStancuOperator_zero_eq_eval_bernsteinOperator, Polynomial.eval_bernsteinOperator,
    bernsteinApproximation.apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : ((k : ℝ) / n) ∈ unitInterval := (bernstein.z k).2
  rw [Set.IccExtend_of_mem zero_le_one f hk, smul_eq_mul, mul_comm]
  rfl

/-- At degree index $n = 1$, the Bernstein–Stancu operator is independent of the replacement step
$c$ and equals the linear interpolant $f(0)(1 - x) + f(1)x$. -/
theorem bernsteinStancuOperator_one (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    bernsteinStancuOperator 1 c f x = f 0 * (1 - x) + f 1 * x := by
  rw [bernsteinStancuOperator_apply, polyaApproxOperator_apply, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, div_one, polyaStepProb_def,
    Nat.choose_zero_right, Nat.choose_self, tsub_zero, tsub_self, Polynomial.ascStepFactorial_zero,
    Polynomial.ascStepFactorial_one, add_sub_cancel, one_mul, mul_one]

/-- At degree index $n = 1$, the algebraic Bernstein polynomial `Polynomial.bernsteinOperator 1 f`
evaluates at $x$ to the linear interpolant $f(0)(1 - x) + f(1)x$. -/
theorem eval_bernsteinOperator_one (f : ℝ → ℝ) (x : ℝ) :
    (Polynomial.bernsteinOperator 1 f).eval x = f 0 * (1 - x) + f 1 * x := by
  rw [← bernsteinStancuOperator_zero_eq_eval_bernsteinOperator, bernsteinStancuOperator_one]

/-- At the left endpoint $x = 0$, whenever $1 + (n \ominus 1) c > 0$, the Bernstein–Stancu
operator interpolates $f(0)$. -/
theorem bernsteinStancuOperator_eval_zero (n : ℕ) {c : ℝ}
    (hc : 0 < 1 + ((n - 1 : ℕ) : ℝ) * c) (f : ℝ → ℝ) :
    bernsteinStancuOperator n c f 0 = f 0 := by
  rw [bernsteinStancuOperator_apply, sub_zero, polyaApproxOperator_apply]
  simp_rw [polyaStepProb_zero_left_of_pos zero_lt_one hc]
  rw [Finset.sum_range_succ']
  simp

/-- At the right endpoint $x = 1$, whenever $n \ge 1$ and $1 + (n - 1) c > 0$, the
Bernstein–Stancu operator interpolates $f(1)$. -/
theorem bernsteinStancuOperator_eval_one {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hc : 0 < 1 + ((n - 1 : ℕ) : ℝ) * c) (f : ℝ → ℝ) :
    bernsteinStancuOperator n c f 1 = f 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [bernsteinStancuOperator_apply, sub_self, polyaApproxOperator_apply]
  simp_rw [polyaStepProb_zero_right_of_pos zero_lt_one hc]
  rw [Finset.sum_range_succ]
  have hzero : ∑ k ∈ Finset.range n,
      f ((k : ℝ) / n) * (if k = n then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.mem_range.mp hk).ne]
  rw [hzero, zero_add, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_one, div_self hn_ne]

/-- For $x \in [0, 1]$ and step $c$ satisfying the endpoint admissibility bounds
$0 \le x + (n \ominus 1) c$ and $0 \le 1 - x + (n \ominus 1) c$, `bernsteinStancuOperator`
reproduces every constant function $t \mapsto r$. -/
theorem bernsteinStancuOperator_const (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {c : ℝ}
    (hc : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c) (r : ℝ) :
    bernsteinStancuOperator n c (fun _ ↦ r) x = r :=
  polyaApproxOperator_const ((isPolyaStepAdmissible_unit_iff hx).mpr hc) r

/-- For $n \ge 1$, $x \in [0, 1]$, and step $c$ satisfying the endpoint admissibility bounds
$0 \le x + (n - 1) c$ and $0 \le 1 - x + (n - 1) c$, `bernsteinStancuOperator` reproduces the
identity function at $x$. -/
theorem bernsteinStancuOperator_id {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) {c : ℝ}
    (hc : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c) :
    bernsteinStancuOperator n c id x = x := by
  rw [bernsteinStancuOperator_apply,
    polyaApproxOperator_id hn ((isPolyaStepAdmissible_unit_iff hx).mpr hc),
    add_sub_cancel, div_one]

/-- For $n \ge 1$, $x \in [0, 1]$, and step $c$ satisfying the endpoint admissibility bounds
$0 \le x + (n - 1) c$ and $0 \le 1 - x + (n - 1) c$, `bernsteinStancuOperator` reproduces every
affine function $t \mapsto \alpha t + \beta$ at $x$. -/
theorem bernsteinStancuOperator_affine {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) {c : ℝ}
    (hc : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c) (α β : ℝ) :
    bernsteinStancuOperator n c (fun t ↦ α * t + β) x = α * x + β := by
  rw [bernsteinStancuOperator_apply,
    polyaApproxOperator_affine hn ((isPolyaStepAdmissible_unit_iff hx).mpr hc),
    add_sub_cancel, div_one]

/-- The Pascu–Pascu–Tripşa pointwise minimal replacement step parameter
$c_n(x) = -\frac{\min(x, 1 - x)}{n - 1}$ for $n \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
noncomputable def pascuStep (n : ℕ) (x : ℝ) : ℝ :=
  -min x (1 - x) / ((n : ℝ) - 1)

/-- Function-level definitional unfolding of `Papers.arxiv_2201_05870.pascuStep`. -/
lemma pascuStep_def (n : ℕ) :
    pascuStep n = fun x ↦ -min x (1 - x) / ((n : ℝ) - 1) := rfl

@[simp, grind =]
lemma pascuStep_apply (n : ℕ) (x : ℝ) :
    pascuStep n x = -min x (1 - x) / ((n : ℝ) - 1) := rfl

/-- The Pascu–Pascu–Tripşa operator $R_n(f; x) = P_n^{-\min(x, 1 - x) / (n - 1)}(f; x)$ evaluated
at the pointwise minimal admissible replacement parameter `pascuStep n x`. -/
noncomputable def pascuOperator (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  bernsteinStancuOperator n (pascuStep n x) f x

/-- Function-level definitional unfolding of `Papers.arxiv_2201_05870.pascuOperator`. -/
lemma pascuOperator_def (n : ℕ) (f : ℝ → ℝ) :
    pascuOperator n f = fun x ↦ bernsteinStancuOperator n (pascuStep n x) f x := rfl

@[simp, grind =]
lemma pascuOperator_apply (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    pascuOperator n f x = bernsteinStancuOperator n (pascuStep n x) f x := rfl

/-- For $n \ge 2$ and $x \in [0, 1]$, `pascuStep n x` is the exact lower threshold of admissible
replacement parameters: `IsPolyaStepAdmissible n x (1 - x) c` holds if and only if
`pascuStep n x ≤ c`. -/
theorem isPolyaStepAdmissible_unit_iff_pascuStep_le {n : ℕ} (hn : 2 ≤ n) {x c : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IsPolyaStepAdmissible n x (1 - x) c ↔ pascuStep n x ≤ c :=
  isPolyaStepAdmissible_unit_iff_ge_neg_min_div hn hx

/-- For $n \ge 2$ and $x \in [0, 1]$, the minimal replacement parameter `pascuStep n x` satisfies
`IsPolyaStepAdmissible n x (1 - x) (pascuStep n x)`. -/
theorem isPolyaStepAdmissible_pascuStep {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IsPolyaStepAdmissible n x (1 - x) (pascuStep n x) :=
  (isPolyaStepAdmissible_unit_iff_pascuStep_le hn hx).mpr le_rfl

/-- On the open unit interval $x \in (0, 1)$ with $n \ge 2$, the Pascu replacement parameter
`pascuStep n x` is strictly negative. -/
theorem pascuStep_lt_zero {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    pascuStep n x < 0 := by
  rw [pascuStep_apply]
  have hmin : 0 < min x (1 - x) := lt_min hx0 (sub_pos.mpr hx1)
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hmin) (by linarith)

/-- For $n \ge 2$ and $x \in [0, 1]$, `pascuOperator` reproduces every affine function
$t \mapsto \alpha t + \beta$ at $x$. -/
theorem pascuOperator_affine {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (α β : ℝ) :
    pascuOperator n (fun t ↦ α * t + β) x = α * x + β := by
  have hadm := (isPolyaStepAdmissible_unit_iff hx).mp (isPolyaStepAdmissible_pascuStep hn hx)
  exact bernsteinStancuOperator_affine (by omega) hx hadm α β

end BernsteinStancuAndPascu

/-! ### Jensen's inequality for Bernstein–Stancu and Pascu operators -/

section JensenInequality

/-- **Jensen's inequality for the Bernstein–Stancu operator**: if $f : \mathbb{R} \to \mathbb{R}$
is convex on $[0, 1]$, $n \ge 1$, $x \in [0, 1]$, and $c$ satisfies the endpoint admissibility
bounds $0 \le x + (n - 1) c$ and $0 \le 1 - x + (n - 1) c$, then
$f(x) \le P_n^c(f; x)$. -/
theorem le_bernsteinStancuOperator_of_convexOn {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {c : ℝ}
    (hc : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c) :
    f x ≤ bernsteinStancuOperator n c f x := by
  have hadm : IsPolyaStepAdmissible n x (1 - x) c := (isPolyaStepAdmissible_unit_iff hx).mpr hc
  have hjensen := hf.map_sum_le
    (t := Finset.range (n + 1))
    (w := polyaStepProb n x (1 - x) c)
    (p := fun k : ℕ ↦ (k : ℝ) / n)
    (fun k _ ↦ polyaStepProb_nonneg hadm k)
    (sum_polyaStepProb hadm)
    (fun k hk ↦ div_natCast_mem_Icc hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hbary : ∑ k ∈ Finset.range (n + 1), polyaStepProb n x (1 - x) c k • ((k : ℝ) / n) = x := by
    conv_rhs => rw [← bernsteinStancuOperator_id hn hx hc]
    rw [bernsteinStancuOperator_apply, polyaApproxOperator_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hrhs : ∑ k ∈ Finset.range (n + 1),
      polyaStepProb n x (1 - x) c k • f ((k : ℝ) / n) =
      bernsteinStancuOperator n c f x := by
    rw [bernsteinStancuOperator_apply, polyaApproxOperator_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rwa [hbary, hrhs] at hjensen

/-- Under the hypotheses of `le_bernsteinStancuOperator_of_convexOn`, the absolute approximation
error $|P_n^c(f; x) - f(x)|$ equals the signed excess $P_n^c(f; x) - f(x)$. -/
theorem abs_bernsteinStancuOperator_sub_eq {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {c : ℝ}
    (hc : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c) :
    |bernsteinStancuOperator n c f x - f x| = bernsteinStancuOperator n c f x - f x :=
  abs_of_nonneg (sub_nonneg.mpr (le_bernsteinStancuOperator_of_convexOn hf hn hx hc))

/-- **Jensen's inequality for the Pascu operator**: if $f : \mathbb{R} \to \mathbb{R}$ is convex on
$[0, 1]$, $n \ge 2$, and $x \in [0, 1]$, then $f(x) \le R_n(f; x)$. -/
theorem le_pascuOperator_of_convexOn {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    f x ≤ pascuOperator n f x := by
  have hadm := (isPolyaStepAdmissible_unit_iff hx).mp (isPolyaStepAdmissible_pascuStep hn hx)
  exact le_bernsteinStancuOperator_of_convexOn hf (by omega) hx hadm

end JensenInequality

/-! ### Polynomial-ratio rigidity in the replacement parameter -/

section PolynomialRatioRigidity

private noncomputable def stancuNumeratorPoly (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    _root_.Polynomial.C (f ((k : ℝ) / n) * (n.choose k : ℝ)) *
      Polynomial.ascStepPoly x k * Polynomial.ascStepPoly (1 - x) (n - k)

private lemma bernsteinStancuOperator_eq_eval_div (n : ℕ) (f : ℝ → ℝ) (x c : ℝ) :
    bernsteinStancuOperator n c f x =
      (stancuNumeratorPoly n f x).eval c / (Polynomial.ascStepPoly 1 n).eval c := by
  rw [bernsteinStancuOperator_apply, polyaApproxOperator_apply, stancuNumeratorPoly,
    _root_.Polynomial.eval_finsetSum, Polynomial.eval_ascStepPoly, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [polyaStepProb_def, add_sub_cancel, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_mul,
    _root_.Polynomial.eval_C, Polynomial.eval_ascStepPoly, Polynomial.eval_ascStepPoly]
  ring

private lemma coeff_pred_stancuNumeratorPoly (f : ℝ → ℝ) {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    (stancuNumeratorPoly n f x).coeff (n - 1) =
      (f 0 * (1 - x) + f 1 * x) * ((n - 1).factorial : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let term : ℕ → ℝ[X] := fun k ↦
    _root_.Polynomial.C (f ((k : ℝ) / n) * (n.choose k : ℝ)) *
      Polynomial.ascStepPoly x k * Polynomial.ascStepPoly (1 - x) (n - k)
  change (∑ k ∈ Finset.range (n + 1), term k).coeff (n - 1) = _
  rw [_root_.Polynomial.finsetSum_coeff, Finset.sum_range_succ]
  have hn_split : n = (n - 1) + 1 := (Nat.sub_add_cancel hn1).symm
  have hhead : ∑ k ∈ Finset.range n, (term k).coeff (n - 1) =
      (term 0).coeff (n - 1) + ∑ j ∈ Finset.range (n - 1), (term (j + 1)).coeff (n - 1) := by
    rw [congrArg Finset.range hn_split, Finset.sum_range_succ', add_comm]
  have hmid : ∑ j ∈ Finset.range (n - 1), (term (j + 1)).coeff (n - 1) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < n - 1 := Finset.mem_range.mp hj
    dsimp only [term]
    rw [mul_assoc]
    refine _root_.Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    refine (_root_.Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
    refine (_root_.Polynomial.natDegree_mul_le).trans_lt ?_
    have hdeg1 := Polynomial.natDegree_ascStepPoly_le x (j + 1)
    have hdeg2 := Polynomial.natDegree_ascStepPoly_le (1 - x) (n - (j + 1))
    omega
  have ht0 : (term 0).coeff (n - 1) = f 0 * ((1 - x) * ((n - 1).factorial : ℝ)) := by
    dsimp only [term]
    simp only [Nat.cast_zero, zero_div, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Polynomial.ascStepPoly_zero, tsub_zero, _root_.Polynomial.coeff_C_mul]
    rw [Polynomial.coeff_pred_ascStepPoly (1 - x) hn1]
  have htn : (term n).coeff (n - 1) = f 1 * (x * ((n - 1).factorial : ℝ)) := by
    dsimp only [term]
    simp only [div_self hn_ne, Nat.choose_self, Nat.cast_one, mul_one, tsub_self,
      Polynomial.ascStepPoly_zero, _root_.Polynomial.coeff_C_mul]
    rw [Polynomial.coeff_pred_ascStepPoly x hn1]
  rw [hhead, hmid, add_zero, ht0, htn]
  ring

/-- **Polynomial-ratio rigidity of the Bernstein–Stancu operator in the replacement parameter**:
for any $f : \mathbb{R} \to \mathbb{R}$, $n \ge 2$, $x \in [0, 1]$, and admissible interval
$[c_1, c_2]$ with $-\min(x, 1 - x) / (n - 1) \le c_1 < c_2$, if $c \mapsto P_n^c(f; x)$ equals a
constant $C$ on $[c_1, c_2]$, then $B_n(f)(x) = B_1(f)(x)$. -/
theorem eval_bernsteinOperator_eq_one_of_bernsteinStancuOperator_const
    (f : ℝ → ℝ) {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {c₁ c₂ C : ℝ} (hc₁ : -min x (1 - x) / ((n : ℝ) - 1) ≤ c₁) (hc : c₁ < c₂)
    (hconst : ∀ c ∈ Set.Icc c₁ c₂, bernsteinStancuOperator n c f x = C) :
    (Polynomial.bernsteinOperator n f).eval x =
      (Polynomial.bernsteinOperator 1 f).eval x := by
  let Q : ℝ[X] := stancuNumeratorPoly n f x
  let D : ℝ[X] := Polynomial.ascStepPoly 1 n
  have hQD : Q = _root_.Polynomial.C C * D := by
    refine _root_.Polynomial.eq_of_infinite_eval_eq Q (_root_.Polynomial.C C * D) ?_
    refine (Set.Icc_infinite hc).mono fun c hc_mem ↦ ?_
    have hadm : IsPolyaStepAdmissible n x (1 - x) c :=
      (isPolyaStepAdmissible_unit_iff_ge_neg_min_div hn hx).mpr (hc₁.trans hc_mem.1)
    have hD_pos : 0 < D.eval c := by
      dsimp only [D]
      rw [Polynomial.eval_ascStepPoly]
      simpa only [add_sub_cancel] using ascStepFactorial_add_pos_of_admissible hadm
    have hdiv : Q.eval c / D.eval c = C := by
      rw [← bernsteinStancuOperator_eq_eval_div n f x c]
      exact hconst c hc_mem
    rw [Set.mem_ofPred_eq, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C]
    exact (div_eq_iff hD_pos.ne').mp hdiv
  have hBn : (Polynomial.bernsteinOperator n f).eval x = C := by
    rw [← bernsteinStancuOperator_zero_eq_eval_bernsteinOperator,
      bernsteinStancuOperator_eq_eval_div]
    change Q.eval 0 / D.eval 0 = C
    have hD0 : D.eval 0 = 1 := by
      dsimp only [D]
      simp
    rw [hQD, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C, hD0, mul_one, div_one]
  have hB1 : (Polynomial.bernsteinOperator 1 f).eval x = C := by
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff (n - 1)) hQD
    dsimp only [Q, D] at hcoeff
    rw [coeff_pred_stancuNumeratorPoly f hn x, _root_.Polynomial.coeff_C_mul,
      Polynomial.coeff_pred_ascStepPoly 1 (by omega : 1 ≤ n), one_mul] at hcoeff
    have hfac_ne : ((n - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
    rw [eval_bernsteinOperator_one]
    exact mul_right_cancel₀ hfac_ne hcoeff
  rw [hBn, hB1]

end PolynomialRatioRigidity

/-! ### Concrete quadratic witnesses and sharpness checks -/

section QuadraticWitnesses

/-- The quadratic function $t \mapsto t^2$ is convex on $[0, 1]$. -/
theorem convexOn_Icc_sq : ConvexOn ℝ (Set.Icc 0 1) (fun t : ℝ ↦ t ^ 2) :=
  (Even.convexOn_pow ⟨1, rfl⟩).subset (Set.subset_univ _) (convex_Icc 0 1)

/-- At $n = 3$ and $x = 1 / 2$, the Pascu minimal replacement step equals $-1 / 4$. -/
theorem pascuStep_three_half : pascuStep 3 (1 / 2) = -1 / 4 := by
  rw [pascuStep_apply]
  norm_num

/-- At $n = 3$ and $x = 1 / 2$, the Pascu operator on $t \mapsto t^2$ evaluates to $5 / 18$. -/
theorem pascuOperator_three_sq_half :
    pascuOperator 3 (fun t : ℝ ↦ t ^ 2) (1 / 2) = 5 / 18 := by
  rw [pascuOperator_apply, pascuStep_three_half, bernsteinStancuOperator_apply,
    polyaApproxOperator_apply]
  norm_num [Finset.sum_range_succ, polyaStepProb_def, Polynomial.ascStepFactorial_def,
    Finset.prod_range_succ]

/-- At $n = 3$ and $x = 1 / 2$, the Bernstein polynomial $B_3(t \mapsto t^2)$ evaluates to
$1 / 3$. -/
theorem eval_bernsteinOperator_three_sq_half :
    (Polynomial.bernsteinOperator 3 (fun t : ℝ ↦ t ^ 2)).eval (1 / 2) = 1 / 3 := by
  rw [Polynomial.bernsteinOperator_sq (by decide : (3 : ℕ) ≠ 0)]
  norm_num

/-- At $n = 1$ and $x = 1 / 2$, the linear Bernstein polynomial $B_1(t \mapsto t^2)$ evaluates to
$1 / 2$. -/
theorem eval_bernsteinOperator_one_sq_half :
    (Polynomial.bernsteinOperator 1 (fun t : ℝ ↦ t ^ 2)).eval (1 / 2) = 1 / 2 := by
  rw [eval_bernsteinOperator_one]
  norm_num

/-- Strict separation $B_3(t \mapsto t^2)(1 / 2) \ne B_1(t \mapsto t^2)(1 / 2)$ witnessing the
non-degeneracy hypothesis for strict error monotonicity at $n = 3$, $x = 1 / 2$. -/
theorem eval_bernsteinOperator_three_sq_half_ne_one :
    (Polynomial.bernsteinOperator 3 (fun t : ℝ ↦ t ^ 2)).eval (1 / 2) ≠
      (Polynomial.bernsteinOperator 1 (fun t : ℝ ↦ t ^ 2)).eval (1 / 2) := by
  rw [eval_bernsteinOperator_three_sq_half, eval_bernsteinOperator_one_sq_half]
  norm_num

/-- At $n = 3$, replacement parameter $c = 1$, and $x = 1 / 2$, the Bernstein–Stancu operator on
$t \mapsto t^2$ evaluates to $5 / 12$. -/
theorem bernsteinStancuOperator_three_one_sq_half :
    bernsteinStancuOperator 3 1 (fun t : ℝ ↦ t ^ 2) (1 / 2) = 5 / 12 := by
  rw [bernsteinStancuOperator_apply, polyaApproxOperator_apply]
  norm_num [Finset.sum_range_succ, polyaStepProb_def, Polynomial.ascStepFactorial_def,
    Finset.prod_range_succ]

/-- Concrete strict error-hierarchy witness at $n = 3$, $x = 1 / 2$ for the convex function
$f(t) = t^2$: the absolute approximation errors at $c = -1 / 4$ (`pascuOperator`), $c = 0$
(`bernsteinOperator`), and $c = 1$ (`bernsteinStancuOperator`) equal $1 / 36 < 1 / 12 < 1 / 6$. -/
theorem strict_error_hierarchy_three_sq_half :
    0 < |pascuOperator 3 (fun t : ℝ ↦ t ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2| ∧
      |pascuOperator 3 (fun t : ℝ ↦ t ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2| <
        |(Polynomial.bernsteinOperator 3 (fun t : ℝ ↦ t ^ 2)).eval (1 / 2) - (1 / 2 : ℝ) ^ 2| ∧
      |(Polynomial.bernsteinOperator 3 (fun t : ℝ ↦ t ^ 2)).eval (1 / 2) - (1 / 2 : ℝ) ^ 2| <
        |bernsteinStancuOperator 3 1 (fun t : ℝ ↦ t ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2| := by
  rw [pascuOperator_three_sq_half, eval_bernsteinOperator_three_sq_half,
    bernsteinStancuOperator_three_one_sq_half]
  norm_num

/-- Sharpness of the strict positivity hypothesis $0 < 1 + (n \ominus 1) c$ in
`bernsteinStancuOperator_eval_zero`: at $n = 2$ and $c = -1$, $1 + (2 - 1)(-1) = 0 \ge 0$, yet the
normalizing denominator $1^{[2, -1]}$ vanishes and `bernsteinStancuOperator 2 (-1) (fun _ ↦ 1) 0`
evaluates to $0 \ne 1$. -/
theorem bernsteinStancuOperator_two_neg_one_const_zero_ne :
    bernsteinStancuOperator 2 (-1) (fun _ ↦ 1) 0 ≠ 1 := by
  rw [bernsteinStancuOperator_apply, polyaApproxOperator_apply]
  norm_num [Finset.sum_range_succ, polyaStepProb_def, Polynomial.ascStepFactorial_def,
    Finset.prod_range_succ]

end QuadraticWitnesses

end Papers.arxiv_2201_05870
