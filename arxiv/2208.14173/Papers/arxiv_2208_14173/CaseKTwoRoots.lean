module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marilena Jianu, Leonard Daus, Vlad-Florin
   Dragoi, Valeriu Beiu, "Consecutive k-out-of-n:F Systems Have Unbounded Roots",
   arXiv:2208.14173 (v1), https://arxiv.org/abs/2208.14173. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2208_14173.CaseKTwo

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Explicit Roots, Root Closure, and Extremal Roots for Consecutive-$2$-out-of-$n$:$F$ Systems

This module formalizes the second half of Section 3 of Marilena Jianu, Leonard Dăuș, Vlad-Florin
Drăgoi, and Valeriu Beiu, *Consecutive $k$-out-of-$n$:$F$ Systems Have Unbounded Roots*
(`arXiv:2208.14173v1`), covering the closed-form root formulas for $P_n(z)$ and
$\mathrm{Rel}(2, n; p)$, root simplicity and reality, the density and closure theorem
$\overline{\mathcal{R}} = (-\infty, 0] \cup [4/3, \infty)$ (Theorem 3), and the extremal-modulus
root and denominator-minimization analysis (Remark 4).

## Main declarations

* `Papers.«arxiv-2208.14173».rootOfUnity`, `auxPolyTwoRoot`, `auxPolyTwoRoot_sub`,
  `one_div_fibonacciPolyRoot_sq`, `isRoot_auxPoly_two_one_div_sq_iff`,
  `isRoot_auxPoly_two_iff_ratio_pow_eq_one`, `eq_neg_div_one_add_sq_of_ratio`,
  `isRoot_auxPoly_two_complex_iff_neg_rootOfUnity_div`, `isRoot_auxPoly_two_complex_iff`,
  `isRoot_auxPoly_two_real_iff`, `closure_auxPolyTwoRootSet_eq`: closed-form roots
  $z_{n,j} = -1/(4\cos^2(j\pi/(n+2)))$ of $P_n(z)$, complete characterization and simplicity of all
  roots of $P_n(z)$, and density in $(-\infty, -1/4]$.
* `Papers.«arxiv-2208.14173».relPolyTwoRoot`, `counterexample_eq26_index_shift`,
  `isRoot_relPoly_two_complex_iff`, `isRoot_relPoly_two_real_iff`,
  `im_eq_zero_of_isRoot_relPoly_two`, `eval_derivative_relPoly_two_complex_ne_zero`,
  `rootMultiplicity_relPoly_two_complex_eq_one`, `rootMultiplicity_relPoly_two_real_eq_one`,
  `relPolyTwoRoot_injOn`, `relPolyTwoRootSet`, `closure_relPolyTwoRootSet_eq`,
  `closure_relPolyTwoComplexRootSet_eq`, `relPoly_two_roots_real_simple_and_closure`:
  closed-form nonzero roots $p_{n,j}$ of $\mathrm{Rel}(2, n; p)$ and the reality, simplicity, and
  closure theorem $\overline{\mathcal{R}} = (-\infty, 0] \cup [4/3, \infty)$.
* `Papers.«arxiv-2208.14173».denomDist`, `remark4Index`, `maxRootIndex`,
  `counterexample_remark4_n_eq_four`, `counterexample_remark4_n_eq_six`,
  `relPolyTwoRoot_mod_three_eq_one_gt`, `denomDist_remark4Index_le`,
  `abs_relPolyTwoRoot_le_maxRootIndex`: counterexamples and repaired extremal index theorems for
  minimizing $|\cos^2(j\pi/(n+2)) - 1/4|$ versus maximizing $|p_{n,j}|$.

## Source correspondence

* Section 3, equations `(22)`–`(25)` & `(28)` (`\label{eq120}`–`\label{eq123}`, `\label{eq24}`):
  `rootOfUnity`, `auxPolyTwoRoot`, `auxPolyTwoRoot_sub`, `auxPolyTwoRoot_eq_neg_rootOfUnity_div`,
  `one_div_fibonacciPolyRoot_sq`, `isRoot_auxPoly_two_one_div_sq_iff`,
  `isRoot_auxPoly_two_iff_ratio_pow_eq_one`, `eq_neg_div_one_add_sq_of_ratio`,
  `isRoot_auxPoly_two_complex_iff_neg_rootOfUnity_div`, `auxPolyTwoRoot_lt_neg_quarter`,
  `isRoot_auxPoly_two_complex_auxPolyTwoRoot`, `isRoot_auxPoly_two_real_auxPolyTwoRoot`,
  `auxPolyTwoRoot_lt_of_lt`, `isRoot_auxPoly_two_complex_iff`, `isRoot_auxPoly_two_real_iff`,
  `rootMultiplicity_auxPoly_two_complex_eq_one`, `closure_auxPolyTwoRootSet_eq`.
* Section 3, equation `(29)` & Theorem 3 (`\label{eq26}`, `\label{T3}`): `relPolyTwoRoot`,
  `counterexample_eq26_index_shift`, `relPolyTwoRoot_eq_one_div_one_add_auxPolyTwoRoot`,
  `isRoot_relPoly_two_complex_iff`, `isRoot_relPoly_two_real_iff`,
  `im_eq_zero_of_isRoot_relPoly_two`, `eval_derivative_relPoly_two_complex_ne_zero`,
  `rootMultiplicity_relPoly_two_complex_eq_one`, `rootMultiplicity_relPoly_two_real_eq_one`,
  `relPolyTwoRoot_injOn`, `relPolyTwoRootSet`, `closure_relPolyTwoRootSet_eq`,
  `closure_relPolyTwoComplexRootSet_eq`, `relPoly_two_roots_real_simple_and_closure`.
* Section 3, Remark 4 (lines 394–399): `denomDist`, `remark4Index`, `maxRootIndex`,
  `counterexample_remark4_n_eq_four`, `counterexample_remark4_n_eq_six`,
  `relPolyTwoRoot_mod_three_eq_one_gt`, `denomDist_remark4Index_le`,
  `abs_relPolyTwoRoot_le_maxRootIndex`.

## Formalization notes

* Equation `(29)` (`\label{eq26}`, line 372) writes $p_{n,j} = \frac{1}{1 + z_{n+1, j}}$ in the
  middle expression instead of $\frac{1}{1 + z_{n, j}}$; at $n = 2, j = 1$,
  $p_{2,1} = 2$ whereas $1 / (1 + z_{3,1}) < 2$ is not a root of $\mathrm{Rel}(2, 2; p)$
  (`counterexample_eq26_index_shift`, `relPolyTwoRoot_eq_one_div_one_add_auxPolyTwoRoot`).
* Remark 4 (lines 394–399) asserts that minimizing $|\cos^2(j\pi/(n+2)) - 1/4|$ produces the
  largest root $|p_{n,j}|$ at $j = \lfloor n/3 \rfloor + 1$ ($n \not\equiv 1 \pmod 3$) or
  $\lceil n/3 \rceil + 1$ ($n \equiv 1 \pmod 3$), which fails at $n = 4$, for all
  $n \equiv 1 \pmod 3$, and for $n \in \{3, 6, 9\}$ (`counterexample_remark4_n_eq_four`,
  `counterexample_remark4_n_eq_six`, `relPolyTwoRoot_mod_three_eq_one_gt`,
  `abs_relPolyTwoRoot_le_maxRootIndex`).
-/

public section

namespace Papers.arxiv_2208_14173

open Polynomial
open scoped Topology

/-! ## 4. Explicit Roots of $P_n(z)$ and $\mathrm{Rel}(2, n; p)$, and Root Set Closure -/

/-- The $n$-th roots of unity $\omega_{n,j} = \cos(2j\pi/n) + i \sin(2j\pi/n)$. -/
noncomputable def rootOfUnity (n j : ℕ) : ℂ :=
  Complex.cos (2 * (j : ℝ) * Real.pi / (n : ℝ)) +
    Complex.I * Complex.sin (2 * (j : ℝ) * Real.pi / (n : ℝ))

/-- Definitional unfolding of `rootOfUnity`. -/
theorem rootOfUnity_def (n j : ℕ) : rootOfUnity n j =
    Complex.cos (2 * (j : ℝ) * Real.pi / (n : ℝ)) +
      Complex.I * Complex.sin (2 * (j : ℝ) * Real.pi / (n : ℝ)) := by unfold rootOfUnity; rfl

/-- The $j$-th real root $z_{n,j} = -\frac{1}{4 \cos^2(j\pi/(n+2))}$ of $P_n(z)$ for $k = 2$. -/
noncomputable def auxPolyTwoRoot (n j : ℕ) : ℝ :=
  -1 / (4 * Real.cos ((j : ℝ) * Real.pi / ((n : ℝ) + 2)) ^ 2)

/-- Definitional unfolding of `auxPolyTwoRoot`. -/
theorem auxPolyTwoRoot_def (n j : ℕ) : auxPolyTwoRoot n j =
    -1 / (4 * Real.cos ((j : ℝ) * Real.pi / ((n : ℝ) + 2)) ^ 2) := by
  unfold auxPolyTwoRoot; rfl

private noncomputable def rootAngle (n j : ℕ) : ℝ := (j : ℝ) * Real.pi / ((n : ℝ) + 2)

private theorem rootAngle_pos (n : ℕ) {j : ℕ} (hj1 : 1 ≤ j) : 0 < rootAngle n j := by
  unfold rootAngle
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
  positivity

private theorem rootAngle_lt_pi_div_two {n j : ℕ} (hjn : j ≤ (n + 1) / 2) :
    rootAngle n j < Real.pi / 2 := by
  unfold rootAngle; rw [div_lt_div_iff₀ (by positivity) two_pos]
  have h2j : (2 * (j : ℝ)) < (n : ℝ) + 2 := by exact_mod_cast (by omega : 2 * j < n + 2)
  nlinarith [Real.pi_pos]

private theorem cos_rootAngle_pos {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ (n + 1) / 2) :
    0 < Real.cos (rootAngle n j) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [rootAngle_pos n hj1, Real.pi_pos],
    rootAngle_lt_pi_div_two hjn⟩

private theorem cos_rootAngle_lt_one {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ (n + 1) / 2) :
    Real.cos (rootAngle n j) < 1 := by
  rw [← Real.cos_zero]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
    (by linarith [rootAngle_lt_pi_div_two hjn, Real.pi_pos]) (rootAngle_pos n hj1)

private theorem cos_rootAngle_ne_zero {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n + 1)
    (h2j : 2 * j ≠ n + 2) : Real.cos (rootAngle n j) ≠ 0 := by
  rcases lt_or_gt_of_ne h2j with _ | _
  · exact ne_of_gt (cos_rootAngle_pos hj1 (by omega))
  · have hpi : rootAngle n j = Real.pi - rootAngle n (n + 2 - j) := by
      unfold rootAngle
      have hcast : ((n + 2 - j : ℕ) : ℝ) = (n : ℝ) + 2 - (j : ℝ) := by
        rw [Nat.cast_sub (by omega : j ≤ n + 2)]; push_cast; ring
      rw [hcast]; have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hn2]; ring
    rw [hpi, Real.cos_pi_sub, neg_ne_zero]
    exact ne_of_gt (cos_rootAngle_pos (by omega) (by omega))

/-- Symmetry of the root formula $z_{n, n + 2 - j} = z_{n, j}$ for $j \le n + 2$. -/
theorem auxPolyTwoRoot_sub {n j : ℕ} (hj : j ≤ n + 2) :
    auxPolyTwoRoot n (n + 2 - j) = auxPolyTwoRoot n j := by
  unfold auxPolyTwoRoot
  have hpi : (((n + 2 - j : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 2)) =
      Real.pi - (j : ℝ) * Real.pi / ((n : ℝ) + 2) := by
    have hcast : ((n + 2 - j : ℕ) : ℝ) = (n : ℝ) + 2 - (j : ℝ) := by
      rw [Nat.cast_sub hj]; push_cast; ring
    rw [hcast]; have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hn2]
  rw [hpi, Real.cos_pi_sub, neg_sq]

private theorem eval_map_ofReal (p : ℝ[X]) (x : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((Polynomial.eval x p : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial k a => simp

/-- For $1 \le j \le n + 1$ with $2j \ne n + 2$, the root $z_{n,j}$ satisfies
$z_{n,j} = -\frac{\omega_{n+2,j}}{(1 + \omega_{n+2,j})^2}$. -/
theorem auxPolyTwoRoot_eq_neg_rootOfUnity_div {n j : ℕ} (hj1 : 1 ≤ j)
    (hjn : j ≤ n + 1) (h2j : 2 * j ≠ n + 2) :
    ((auxPolyTwoRoot n j : ℝ) : ℂ) =
      -rootOfUnity (n + 2) j / (1 + rootOfUnity (n + 2) j) ^ 2 := by
  let θ := rootAngle n j
  let c : ℂ := (Real.cos θ : ℂ)
  let s : ℂ := (Real.sin θ : ℂ)
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (cos_rootAngle_ne_zero hj1 hjn h2j)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]; norm_cast; rw [add_comm]; exact Real.sin_sq_add_cos_sq θ
  have hω : rootOfUnity (n + 2) j = (2 * c ^ 2 - 1) + Complex.I * (2 * s * c) := by
    unfold rootOfUnity
    have harg : (2 * ((j : ℝ) : ℂ) * (Real.pi : ℂ) / (((n + 2 : ℕ) : ℝ) : ℂ)) =
        ((2 * θ : ℝ) : ℂ) := by dsimp [θ, rootAngle]; push_cast; ring
    rw [harg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_two_mul, Real.sin_two_mul]
    dsimp [c, s]; push_cast; ring
  have hω_sq : rootOfUnity (n + 2) j = (c + Complex.I * s) ^ 2 := by
    rw [hω]
    calc
      2 * c ^ 2 - 1 + Complex.I * (2 * s * c)
        = c ^ 2 - s ^ 2 + Complex.I * (2 * s * c) := by linear_combination hcs
      _ = (c + Complex.I * s) ^ 2 := by
        rw [add_sq, mul_pow, Complex.I_sq]; ring
  have hunit : (c + Complex.I * s) * (c - Complex.I * s) = 1 := by
    rw [← sq_sub_sq, mul_pow, Complex.I_sq]; linear_combination hcs
  have hω_ne : rootOfUnity (n + 2) j ≠ 0 := by
    rw [hω_sq]
    refine pow_ne_zero 2 fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) ?_
    rw [h, zero_mul] at hunit; exact hunit.symm
  have h1ω : (1 + rootOfUnity (n + 2) j) ^ 2 = 4 * c ^ 2 * rootOfUnity (n + 2) j := by
    rw [hω]
    calc
      (1 + (2 * c ^ 2 - 1 + Complex.I * (2 * s * c))) ^ 2
        = 4 * c ^ 2 * (c ^ 2 + Complex.I ^ 2 * s ^ 2 + Complex.I * (2 * s * c)) := by ring
      _ = 4 * c ^ 2 * (2 * c ^ 2 - 1 + Complex.I * (2 * s * c)) := by
        rw [Complex.I_sq]; linear_combination -4 * c ^ 2 * hcs
  have haux : ((auxPolyTwoRoot n j : ℝ) : ℂ) = -1 / (4 * c ^ 2) := by
    unfold auxPolyTwoRoot; dsimp [c, θ, rootAngle]; push_cast; rfl
  rw [haux, h1ω]; field_simp [hc0, hω_ne]

/-- Every root $z_{n,j}$ ($1 \le j \le \lfloor (n + 1)/2 \rfloor$) lies strictly below $-1/4$. -/
theorem auxPolyTwoRoot_lt_neg_quarter {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ (n + 1) / 2) :
    auxPolyTwoRoot n j < -1 / 4 := by
  unfold auxPolyTwoRoot
  have hc_pos : 0 < Real.cos (rootAngle n j) := cos_rootAngle_pos hj1 hjn
  have hc_lt : Real.cos (rootAngle n j) < 1 := cos_rootAngle_lt_one hj1 hjn
  change -1 / (4 * Real.cos (rootAngle n j) ^ 2) < -1 / 4
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith

/-- For $1 \le j \le n + 1$ with $2j \ne n + 2$, the Fibonacci polynomial root
$w_{n+2, j} = 2i \cos(j\pi/(n+2))$ is nonzero and satisfies $1 / w_{n+2, j}^2 = z_{n,j}$. -/
theorem one_div_fibonacciPolyRoot_sq {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n + 1)
    (h2j : 2 * j ≠ n + 2) :
    fibonacciPolyRoot (n + 2) j ≠ 0 ∧
      1 / fibonacciPolyRoot (n + 2) j ^ 2 = (auxPolyTwoRoot n j : ℂ) := by
  have hc_ne : Real.cos (rootAngle n j) ≠ 0 := cos_rootAngle_ne_zero hj1 hjn h2j
  have hw_eq : fibonacciPolyRoot (n + 2) j = 2 * Complex.I * (Real.cos (rootAngle n j) : ℂ) := by
    rw [fibonacciPolyRoot_def]; unfold rootAngle; congr 1; rw [Complex.ofReal_cos]; congr 1
    push_cast; ring
  have hw_ne : fibonacciPolyRoot (n + 2) j ≠ 0 := by
    rw [hw_eq]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hc_ne)
  refine ⟨hw_ne, ?_⟩
  rw [hw_eq]
  calc
    1 / (2 * Complex.I * (Real.cos (rootAngle n j) : ℂ)) ^ 2
      = 1 / (4 * Complex.I ^ 2 * (Real.cos (rootAngle n j) : ℂ) ^ 2) := by ring
    _ = -1 / (4 * (Real.cos (rootAngle n j) : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
    _ = (auxPolyTwoRoot n j : ℂ) := by unfold auxPolyTwoRoot rootAngle; push_cast; rfl

/-- Equivalence between roots of $P_n$ and nonzero roots of $F_{n+2}$: for $w \ne 0$, $1 / w^2$ is
a root of $P_n(z)$ if and only if $w$ is a root of $F_{n+2}(z)$. -/
theorem isRoot_auxPoly_two_one_div_sq_iff (n : ℕ) {w : ℂ} (hw : w ≠ 0) :
    (auxPoly ℂ 2 n).IsRoot (1 / w ^ 2) ↔ (Polynomial.fibonacciPoly ℂ (n + 2)).IsRoot w := by
  rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def,
    fibonacciPoly_add_two_eval_eq_pow_mul_auxPoly_two_eval n hw, mul_eq_zero,
    or_iff_right (pow_ne_zero (n + 1) hw)]

/-- For $1 \le j \le \lfloor (n + 1)/2 \rfloor$, $z_{n,j}$ is a root of $P_n(z)$ over
$\mathbb{C}$. -/
theorem isRoot_auxPoly_two_complex_auxPolyTwoRoot {n j : ℕ} (hj1 : 1 ≤ j)
    (hjn : j ≤ (n + 1) / 2) :
    (auxPoly ℂ 2 n).IsRoot (auxPolyTwoRoot n j) := by
  obtain ⟨hw_ne, hw_sq⟩ := one_div_fibonacciPolyRoot_sq (n := n) hj1 (by omega) (by omega)
  rw [← hw_sq, isRoot_auxPoly_two_one_div_sq_iff n hw_ne]
  exact isRoot_fibonacciPoly_fibonacciPolyRoot hj1 (by omega : j < n + 2)

/-- For $1 \le j \le \lfloor (n + 1)/2 \rfloor$, $z_{n,j}$ is a root of $P_n(z)$ over
$\mathbb{R}$. -/
theorem isRoot_auxPoly_two_real_auxPolyTwoRoot {n j : ℕ} (hj1 : 1 ≤ j)
    (hjn : j ≤ (n + 1) / 2) :
    (auxPoly ℝ 2 n).IsRoot (auxPolyTwoRoot n j) := by
  have h := isRoot_auxPoly_two_complex_auxPolyTwoRoot hj1 hjn
  rw [Polynomial.IsRoot.def, ← map_auxPoly (algebraMap ℝ ℂ) 2 n, eval_map_ofReal] at h
  exact Complex.ofReal_eq_zero.mp h

/-- Strict antitonicity of $j \mapsto z_{n,j}$ on $\{1, \dots, \lfloor (n + 1)/2 \rfloor\}$:
for $1 \le j_1 < j_2 \le \lfloor (n + 1)/2 \rfloor$, $z_{n,j_2} < z_{n,j_1}$. -/
theorem auxPolyTwoRoot_lt_of_lt {n j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hlt : j₁ < j₂)
    (hj₂ : j₂ ≤ (n + 1) / 2) :
    auxPolyTwoRoot n j₂ < auxPolyTwoRoot n j₁ := by
  have hθ : rootAngle n j₁ < rootAngle n j₂ := by
    unfold rootAngle; rw [div_lt_div_iff_of_pos_right (by positivity)]
    have hjlt : (j₁ : ℝ) < (j₂ : ℝ) := by exact_mod_cast hlt
    nlinarith [Real.pi_pos]
  have hc1_pos : 0 < Real.cos (rootAngle n j₁) := cos_rootAngle_pos hj₁ (by omega)
  have hc2_pos : 0 < Real.cos (rootAngle n j₂) := cos_rootAngle_pos (by omega) hj₂
  have hcos : Real.cos (rootAngle n j₂) < Real.cos (rootAngle n j₁) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt (rootAngle_pos n hj₁))
      (by linarith [rootAngle_lt_pi_div_two hj₂, Real.pi_pos]) hθ
  change -1 / (4 * Real.cos (rootAngle n j₂) ^ 2) < -1 / (4 * Real.cos (rootAngle n j₁) ^ 2)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- The map $j \mapsto z_{n,j}$ is injective on `Finset.Icc 1 ((n + 1) / 2)`. -/
theorem auxPolyTwoRoot_injOn (n : ℕ) :
    Set.InjOn (auxPolyTwoRoot n) (Finset.Icc 1 ((n + 1) / 2)) := by
  intro j₁ hj₁ j₂ hj₂ h
  simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact False.elim ((ne_of_gt (auxPolyTwoRoot_lt_of_lt hj₁.1 hlt hj₂.2)) h)
  · rfl
  · exact False.elim ((ne_of_lt (auxPolyTwoRoot_lt_of_lt hj₂.1 hgt hj₁.2)) h)

private theorem roots_toFinset_auxPoly_two_complex_eq (n : ℕ) :
    (auxPoly ℂ 2 n).roots.toFinset =
      (Finset.Icc 1 ((n + 1) / 2)).image (fun j ↦ (auxPolyTwoRoot n j : ℂ)) := by
  let S := (Finset.Icc 1 ((n + 1) / 2)).image (fun j ↦ (auxPolyTwoRoot n j : ℂ))
  have hinj : Set.InjOn (fun j ↦ (auxPolyTwoRoot n j : ℂ)) (Finset.Icc 1 ((n + 1) / 2)) :=
    fun i hi j hj h ↦ auxPolyTwoRoot_injOn n hi hj (Complex.ofReal_injective h)
  have hcardS : S.card = (n + 1) / 2 := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel]
  have hsub : S ⊆ (auxPoly ℂ 2 n).roots.toFinset := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (auxPoly_ne_zero ℂ (by omega) n)]
    exact isRoot_auxPoly_two_complex_auxPolyTwoRoot hj.1 hj.2
  have hle : (auxPoly ℂ 2 n).roots.toFinset.card ≤ S.card := by
    calc
      (auxPoly ℂ 2 n).roots.toFinset.card ≤ (auxPoly ℂ 2 n).roots.card :=
        Multiset.toFinset_card_le _
      _ ≤ (auxPoly ℂ 2 n).natDegree := Polynomial.card_roots' _
      _ = S.card := (natDegree_auxPoly_two ℂ n).trans hcardS.symm
  exact (Finset.eq_of_subset_of_card_le hsub hle).symm

/-- Complete characterization of the complex roots of $P_n(z)$ for $k = 2$:
$P_n(z) = 0$ if and only if $z = z_{n,j}$ for some $1 \le j \le \lfloor (n + 1)/2 \rfloor$. -/
theorem isRoot_auxPoly_two_complex_iff (n : ℕ) (z : ℂ) :
    (auxPoly ℂ 2 n).IsRoot z ↔
      ∃ j ∈ Finset.Icc 1 ((n + 1) / 2), z = (auxPolyTwoRoot n j : ℂ) := by
  rw [← Polynomial.mem_roots (auxPoly_ne_zero ℂ (by omega) n), ← Multiset.mem_toFinset,
    roots_toFinset_auxPoly_two_complex_eq, Finset.mem_image]
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, h.symm⟩, fun ⟨j, hj, h⟩ ↦ ⟨j, hj, h.symm⟩⟩

/-- Complete characterization of the real roots of $P_n(z)$ for $k = 2$:
$P_n(x) = 0$ if and only if $x = z_{n,j}$ for some $1 \le j \le \lfloor (n + 1)/2 \rfloor$. -/
theorem isRoot_auxPoly_two_real_iff (n : ℕ) (x : ℝ) :
    (auxPoly ℝ 2 n).IsRoot x ↔ ∃ j ∈ Finset.Icc 1 ((n + 1) / 2), x = auxPolyTwoRoot n j := by
  have hmap : (auxPoly ℝ 2 n).IsRoot x ↔ (auxPoly ℂ 2 n).IsRoot (x : ℂ) := by
    rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def, ← map_auxPoly (algebraMap ℝ ℂ) 2 n,
      eval_map_ofReal, Complex.ofReal_eq_zero]
  rw [hmap, isRoot_auxPoly_two_complex_iff]; simp [Complex.ofReal_inj]

/-- Every complex root of $P_n(z)$ is simple (has root multiplicity $1$). -/
theorem rootMultiplicity_auxPoly_two_complex_eq_one {n : ℕ} {z : ℂ}
    (hz : (auxPoly ℂ 2 n).IsRoot z) :
    (auxPoly ℂ 2 n).rootMultiplicity z = 1 := by
  have hne : auxPoly ℂ 2 n ≠ 0 := auxPoly_ne_zero ℂ (by omega) n
  have hmem : z ∈ (auxPoly ℂ 2 n).roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hz)
  have hinj : Set.InjOn (fun j ↦ (auxPolyTwoRoot n j : ℂ)) (Finset.Icc 1 ((n + 1) / 2)) :=
    fun i hi j hj h ↦ auxPolyTwoRoot_injOn n hi hj (Complex.ofReal_injective h)
  have hcard_toFinset : (auxPoly ℂ 2 n).roots.toFinset.card = (n + 1) / 2 := by
    rw [roots_toFinset_auxPoly_two_complex_eq, Finset.card_image_of_injOn hinj,
      Nat.card_Icc, Nat.add_sub_cancel]
  have hcard_le : (auxPoly ℂ 2 n).roots.card ≤ (auxPoly ℂ 2 n).roots.toFinset.card :=
    (Polynomial.card_roots' _).trans_eq ((natDegree_auxPoly_two ℂ n).trans hcard_toFinset.symm)
  have hsum : ∑ x ∈ (auxPoly ℂ 2 n).roots.toFinset, (auxPoly ℂ 2 n).roots.count x ≤
      ∑ x ∈ (auxPoly ℂ 2 n).roots.toFinset, 1 := by
    rwa [Multiset.toFinset_sum_count_eq, Finset.sum_const, smul_eq_mul, mul_one]
  have hle1 : ∀ x ∈ (auxPoly ℂ 2 n).roots.toFinset, 1 ≤ (auxPoly ℂ 2 n).roots.count x :=
    fun _ hx ↦ Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp hx)
  have hcount : (auxPoly ℂ 2 n).roots.count z = 1 :=
    ((Finset.sum_eq_sum_iff_of_le hle1).mp (le_antisymm (Finset.sum_le_sum hle1) hsum) z hmem).symm
  rwa [Polynomial.count_roots] at hcount

private theorem eval_derivative_auxPoly_two_complex_ne_zero {n : ℕ} {z : ℂ}
    (hz : (auxPoly ℂ 2 n).IsRoot z) :
    (Polynomial.derivative (auxPoly ℂ 2 n)).eval z ≠ 0 := by
  have hmult := rootMultiplicity_auxPoly_two_complex_eq_one hz
  have hnot : ¬ 1 < (auxPoly ℂ 2 n).rootMultiplicity z := by omega
  rw [Polynomial.one_lt_rootMultiplicity_iff_isRoot (auxPoly_ne_zero ℂ (by omega) n),
    not_and] at hnot
  exact hnot hz

/-- Characterization of roots of $P_n(z)$ via the characteristic ratio: over any
characteristic-zero field $F$, for $s^2 = 1 + 4z$ and $z \ne -1/4$, $P_n(z) = 0$ if and only if
$1 - s \ne 0$ and $((1 + s)/(1 - s))^{n+2} = 1$. -/
theorem isRoot_auxPoly_two_iff_ratio_pow_eq_one {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {z s : F} (hs : s ^ 2 = 1 + 4 * z) (hz : z ≠ -1 / 4) :
    (auxPoly F 2 n).IsRoot z ↔ 1 - s ≠ 0 ∧ ((1 + s) / (1 - s)) ^ (n + 2) = 1 := by
  have hs0 : s ≠ 0 := fun h ↦ hz (by
    have h0 : 1 + 4 * z = 0 := by rw [← hs, h]; ring
    linear_combination (1 / 4 : F) * h0)
  have h2pow : ((2 : F) ^ (n + 2)) ≠ 0 := pow_ne_zero (n + 2) two_ne_zero
  have hbinet : (auxPoly F 2 n).IsRoot z ↔ (1 + s) ^ (n + 2) = (1 - s) ^ (n + 2) := by
    rw [Polynomial.IsRoot.def, auxPoly_two_eval_eq_binet hs hs0 n, div_eq_zero_iff,
      or_iff_left hs0, sub_eq_zero, div_pow, div_pow, div_eq_iff h2pow, div_mul_cancel₀ _ h2pow]
  rw [hbinet]
  constructor
  · intro heq
    have hz0 : z ≠ 0 := by
      rintro rfl
      have hr : (auxPoly F 2 n).IsRoot (0 : F) := hbinet.mpr heq
      rw [Polynomial.IsRoot.def, eval_zero_auxPoly F (by omega : 1 ≤ 2) n] at hr
      exact one_ne_zero hr
    have h1s : 1 - s ≠ 0 := fun h ↦ hz0 (by
      have hs1 : s = 1 := (sub_eq_zero.mp h).symm
      have h14 : 1 = 1 + 4 * z := by rw [← hs, hs1, one_pow]
      linear_combination -(1 / 4 : F) * h14)
    refine ⟨h1s, ?_⟩
    rw [div_pow, heq, div_self (pow_ne_zero (n + 2) h1s)]
  · rintro ⟨h1s, hpow⟩
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero (n + 2) h1s)] at hpow
    exact hpow

/-- Solving $s^2 = 1 + 4z$ for $z$ in terms of the characteristic ratio $\omega = (1 + s)/(1 - s)$:
$1 + \omega \ne 0$ and $z = -\omega / (1 + \omega)^2$. -/
theorem eq_neg_div_one_add_sq_of_ratio {F : Type*} [Field F] [CharZero F] {z s : F}
    (hs : s ^ 2 = 1 + 4 * z) (h1s : 1 - s ≠ 0) :
    let ω : F := (1 + s) / (1 - s)
    1 + ω ≠ 0 ∧ z = -ω / (1 + ω) ^ 2 := by
  intro ω
  have h1ω : 1 + ω = 2 / (1 - s) := by dsimp [ω]; field_simp [h1s]; ring
  refine ⟨by rw [h1ω]; exact div_ne_zero two_ne_zero h1s, ?_⟩
  dsimp [ω] at h1ω ⊢
  rw [h1ω]; field_simp [h1s]; linear_combination -hs

/-- Root-of-unity formula for the roots of $P_n(z)$: $z \in \mathbb{C}$ is a root of $P_n(z)$ if
and only if $z = -\omega_{n+2, j} / (1 + \omega_{n+2, j})^2$ for some $1 \le j \le n$ with
$2j \ne n + 2$. -/
theorem isRoot_auxPoly_two_complex_iff_neg_rootOfUnity_div (n : ℕ) (z : ℂ) :
    (auxPoly ℂ 2 n).IsRoot z ↔
      ∃ j ∈ Finset.Icc 1 n, 2 * j ≠ n + 2 ∧
        z = -rootOfUnity (n + 2) j / (1 + rootOfUnity (n + 2) j) ^ 2 := by
  constructor
  · intro hz
    rcases (isRoot_auxPoly_two_complex_iff n z).mp hz with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    refine ⟨j, Finset.mem_Icc.mpr ⟨hj.1, by omega⟩, by omega,
      auxPolyTwoRoot_eq_neg_rootOfUnity_div hj.1 (by omega) (by omega)⟩
  · rintro ⟨j, hj, h2j, rfl⟩
    rw [Finset.mem_Icc] at hj
    rw [← auxPolyTwoRoot_eq_neg_rootOfUnity_div hj.1 (by omega) h2j]
    rcases le_or_gt j ((n + 1) / 2) with hle | hgt
    · exact isRoot_auxPoly_two_complex_auxPolyTwoRoot hj.1 hle
    · rw [← auxPolyTwoRoot_sub (by omega : j ≤ n + 2)]
      exact isRoot_auxPoly_two_complex_auxPolyTwoRoot (by omega) (by omega)

/-- The set of all roots
$\left\{z_{n,j} \mid n \ge 1,\; 1 \le j \le \lfloor (n+1)/2 \rfloor\right\}$
of the polynomials $P_n(z)$ for $n \ge 1$. -/
def auxPolyTwoRootSet : Set ℝ :=
  {x : ℝ | ∃ n ≥ 1, ∃ j ∈ Finset.Icc 1 ((n + 1) / 2), x = auxPolyTwoRoot n j}

/-- Membership characterization for `auxPolyTwoRootSet`. -/
@[simp, grind =] theorem mem_auxPolyTwoRootSet_iff {x : ℝ} :
    x ∈ auxPolyTwoRootSet ↔ ∃ n ≥ 1, ∃ j ∈ Finset.Icc 1 ((n + 1) / 2), x = auxPolyTwoRoot n j :=
  Iff.rfl

private theorem exists_seq_tendsto_auxPolyTwoRoot {y : ℝ} (hy : y < -1 / 4) :
    ∃ j : ℕ → ℕ, (∀ᶠ n in Filter.atTop, j n ∈ Finset.Icc 1 ((n + 1) / 2)) ∧
      Filter.Tendsto (fun n ↦ auxPolyTwoRoot n (j n)) Filter.atTop (nhds y) := by
  have hy_neg : y < 0 := by linarith
  have h4y_neg : 4 * y < 0 := by linarith
  have hquot_pos : 0 < -1 / (4 * y) := div_pos_of_neg_of_neg (by norm_num) h4y_neg
  have hquot_lt : -1 / (4 * y) < 1 := by rw [div_lt_one_of_neg h4y_neg]; linarith
  let c := Real.sqrt (-1 / (4 * y))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hquot_pos
  have hc_lt : c < 1 := (Real.sqrt_lt_sqrt hquot_pos.le hquot_lt).trans_eq Real.sqrt_one
  have hc_sq : c ^ 2 = -1 / (4 * y) := Real.sq_sqrt hquot_pos.le
  let θ := Real.arccos c
  have hcos_θ : Real.cos θ = c := Real.cos_arccos (by linarith) hc_lt.le
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr hc_lt
  have hθ_lt : θ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hc_pos
  let α := θ / Real.pi
  have hα_pos : 0 < α := div_pos hθ_pos Real.pi_pos
  have hα_lt : α < 1 / 2 := by dsimp [α]; rw [div_lt_div_iff₀ Real.pi_pos two_pos]; linarith
  let j : ℕ → ℕ := fun n ↦ ⌊α * ((n : ℝ) + 2)⌋₊
  refine ⟨j, Filter.eventually_atTop.mpr ⟨⌈1 / α⌉₊ + ⌈1 / (1 - 2 * α)⌉₊, fun n hn ↦ ?_⟩, ?_⟩
  · rw [Finset.mem_Icc]
    have h1 : 1 ≤ j n := by
      dsimp [j]; rw [Nat.one_le_floor_iff]
      have hge : (⌈1 / α⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : ⌈1 / α⌉₊ ≤ n)
      exact (div_le_iff₀' hα_pos).mp (le_trans (Nat.le_ceil (1 / α)) (by linarith))
    have h2 : j n ≤ (n + 1) / 2 := by
      suffices h2j : ((2 * j n : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by
        have := Nat.cast_le.mp h2j; omega
      have hfl : (j n : ℝ) ≤ α * ((n : ℝ) + 2) := Nat.floor_le (by positivity)
      have hge : (⌈1 / (1 - 2 * α)⌉₊ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : ⌈1 / (1 - 2 * α)⌉₊ ≤ n)
      have hmul : 1 ≤ (1 - 2 * α) * ((n : ℝ) + 2) :=
        (div_le_iff₀' (by linarith)).mp (le_trans (Nat.le_ceil (1 / (1 - 2 * α))) (by linarith))
      push_cast; linarith
    exact ⟨h1, h2⟩
  · have hdiv_tendsto :
        Filter.Tendsto (fun n : ℕ ↦ (j n : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds α) := by
      have hlow : ∀ n : ℕ, α - 1 / ((n : ℝ) + 2) ≤ (j n : ℝ) / ((n : ℝ) + 2) := fun n ↦ by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
        have hlt := Nat.lt_floor_add_one (α * ((n : ℝ) + 2))
        dsimp [j]; linarith
      have hhigh : ∀ n : ℕ, (j n : ℝ) / ((n : ℝ) + 2) ≤ α := fun n ↦
        (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))
      have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp
          (Filter.tendsto_add_atTop_nat 1)).congr fun n ↦ by dsimp [Function.comp]; push_cast; ring
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub hinv) tendsto_const_nhds hlow hhigh
    have hθ_t : Filter.Tendsto (fun n : ℕ ↦ (j n : ℝ) * Real.pi / ((n : ℝ) + 2))
        Filter.atTop (nhds θ) := by
      have h := hdiv_tendsto.mul_const Real.pi
      rw [div_mul_cancel₀ θ (ne_of_gt Real.pi_pos)] at h
      exact h.congr fun n ↦ by ring
    have hcos_t : Filter.Tendsto
        (fun n : ℕ ↦ 4 * Real.cos ((j n : ℝ) * Real.pi / ((n : ℝ) + 2)) ^ 2)
        Filter.atTop (nhds (4 * c ^ 2)) := by
      rw [← hcos_θ]
      exact tendsto_const_nhds.mul ((Real.continuous_cos.tendsto θ).comp hθ_t |>.pow 2)
    have hlim : (-1 : ℝ) / (4 * c ^ 2) = y := by rw [hc_sq]; field_simp [ne_of_lt hy_neg]
    rw [← hlim]
    exact tendsto_const_nhds.div hcos_t (by positivity)

/-- The set of all roots
$\left\{z_{n,j} \mid n \ge 1,\; 1 \le j \le \lfloor (n+1)/2 \rfloor\right\}$
of $P_n(z)$ is dense in $(-\infty, -1/4)$: its closure is $(-\infty, -1/4]$. -/
theorem closure_auxPolyTwoRootSet_eq :
    closure auxPolyTwoRootSet = Set.Iic (-1 / 4) := by
  refine Set.Subset.antisymm (closure_minimal ?_ isClosed_Iic) ?_
  · rintro x ⟨n, _, j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    exact le_of_lt (auxPolyTwoRoot_lt_neg_quarter hj.1 hj.2)
  · rw [← closure_Iio]
    refine closure_minimal (fun y hy ↦ ?_) isClosed_closure
    rcases exists_seq_tendsto_auxPolyTwoRoot hy with ⟨j, hj, ht⟩
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [hj, Filter.eventually_ge_atTop 1] with n hjn hn1
    exact ⟨n, hn1, j n, hjn, rfl⟩

/-- The $j$-th candidate nonzero root
$p_{n,j} = 1 + \frac{1}{4\cos^2(j\pi/(n+2)) - 1}$ of $\mathrm{Rel}(2, n; p)$. -/
noncomputable def relPolyTwoRoot (n j : ℕ) : ℝ :=
  1 + 1 / (4 * Real.cos ((j : ℝ) * Real.pi / ((n : ℝ) + 2)) ^ 2 - 1)

/-- Definitional unfolding of `relPolyTwoRoot`. -/
theorem relPolyTwoRoot_def (n j : ℕ) :
    relPolyTwoRoot n j = 1 + 1 / (4 * Real.cos ((j : ℝ) * Real.pi / ((n : ℝ) + 2)) ^ 2 - 1) := by
  unfold relPolyTwoRoot; rfl

/-- For $1 \le j \le \lfloor (n + 1)/2 \rfloor$, $z_{n,j} = -1$ if and only if $3j = n + 2$. -/
theorem auxPolyTwoRoot_eq_neg_one_iff {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ (n + 1) / 2) :
    auxPolyTwoRoot n j = -1 ↔ 3 * j = n + 2 := by
  unfold auxPolyTwoRoot
  change -1 / (4 * Real.cos (rootAngle n j) ^ 2) = -1 ↔ 3 * j = n + 2
  have hc_pos : 0 < Real.cos (rootAngle n j) := cos_rootAngle_pos hj1 hjn
  have hθ_pos : 0 < rootAngle n j := rootAngle_pos n hj1
  have hθ_lt : rootAngle n j < Real.pi / 2 := rootAngle_lt_pi_div_two hjn
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [div_eq_iff (by positivity)]
  constructor
  · intro h
    have hsq : Real.cos (rootAngle n j) ^ 2 = (1 / 2) ^ 2 := by linarith
    have hcos : Real.cos (rootAngle n j) = 1 / 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2 <;> linarith
    rw [← Real.cos_pi_div_three] at hcos
    have hinj : rootAngle n j = Real.pi / 3 :=
      Real.injOn_cos ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos
    unfold rootAngle at hinj
    have h' := (div_eq_div_iff hn2_ne (by norm_num)).mp hinj
    have hreal : (3 * j : ℝ) = (n + 2 : ℝ) :=
      mul_right_cancel₀ (ne_of_gt Real.pi_pos) (by linarith)
    exact_mod_cast hreal
  · intro h3j
    have hθ : rootAngle n j = Real.pi / 3 := by
      unfold rootAngle; rw [div_eq_div_iff hn2_ne (by norm_num)]
      have hreal : (3 * (j : ℝ)) = (n : ℝ) + 2 := by exact_mod_cast h3j
      linear_combination Real.pi * hreal
    rw [hθ, Real.cos_pi_div_three]; norm_num

/-- For $1 \le j \le \lfloor (n + 1)/2 \rfloor$ with $3j \ne n + 2$,
$p_{n,j} = \frac{1}{1 + z_{n,j}}$. -/
theorem relPolyTwoRoot_eq_one_div_one_add_auxPolyTwoRoot {n j : ℕ} (hj1 : 1 ≤ j)
    (hjn : j ≤ (n + 1) / 2) (h3j : 3 * j ≠ n + 2) :
    relPolyTwoRoot n j = 1 / (1 + auxPolyTwoRoot n j) := by
  have hne1 : auxPolyTwoRoot n j ≠ -1 := mt (auxPolyTwoRoot_eq_neg_one_iff hj1 hjn).mp h3j
  unfold relPolyTwoRoot auxPolyTwoRoot at hne1 ⊢
  set u := 4 * Real.cos ((j : ℝ) * Real.pi / ((n : ℝ) + 2)) ^ 2
  have hc_pos : 0 < Real.cos (rootAngle n j) := cos_rootAngle_pos hj1 hjn
  have hu_ne : u ≠ 0 :=
    ne_of_gt (by dsimp [u]; change 0 < 4 * Real.cos (rootAngle n j) ^ 2; positivity)
  have hu1_ne : u - 1 ≠ 0 := fun h ↦ hne1 (by rw [sub_eq_zero.mp h]; norm_num)
  have h1u : 1 + -1 / u = (u - 1) / u := by field_simp [hu_ne]; ring
  rw [h1u, one_div_div]; field_simp [hu1_ne]; ring

/-- Whenever $1 \le j \le \lfloor (n + 1)/2 \rfloor$ and $3j \ne n + 2$, $p_{n,j}$ lies in
$(-\infty, 0) \cup (4/3, \infty)$ (and in particular $p_{n,j} \ne 0$). -/
theorem relPolyTwoRoot_mem_Iio_union_Ioi {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ (n + 1) / 2)
    (h3j : 3 * j ≠ n + 2) :
    relPolyTwoRoot n j ∈ Set.Iio (0 : ℝ) ∪ Set.Ioi (4 / 3) := by
  rw [relPolyTwoRoot_eq_one_div_one_add_auxPolyTwoRoot hj1 hjn h3j]
  have hlt : auxPolyTwoRoot n j < -1 / 4 := auxPolyTwoRoot_lt_neg_quarter hj1 hjn
  rcases lt_or_gt_of_ne (mt (auxPolyTwoRoot_eq_neg_one_iff hj1 hjn).mp h3j) with hneg | hpos
  · left; exact div_neg_of_pos_of_neg one_pos (by linarith)
  · right; change 4 / 3 < 1 / (1 + auxPolyTwoRoot n j)
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith

/-- Whenever $1 \le j \le \lfloor (n + 1)/2 \rfloor$ and $3j \ne n + 2$, $p_{n,j} \ne 0$. -/
theorem relPolyTwoRoot_ne_zero {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ (n + 1) / 2)
    (h3j : 3 * j ≠ n + 2) :
    relPolyTwoRoot n j ≠ 0 := by
  rcases relPolyTwoRoot_mem_Iio_union_Ioi hj1 hjn h3j with hlt | hgt
  · exact ne_of_lt hlt
  · exact ne_of_gt (by linarith [show (4 / 3 : ℝ) < relPolyTwoRoot n j from hgt])

/-- Complete characterization of the nonzero complex roots of $\mathrm{Rel}(2, n; p)$: for any
$n \in \mathbb{N}$ and $p \in \mathbb{C}$ with $p \ne 0$, $\mathrm{Rel}(2, n; p) = 0$ if and only
if $p = p_{n,j}$ for some $1 \le j \le \lfloor (n + 1)/2 \rfloor$ with $3j \ne n + 2$. -/
theorem isRoot_relPoly_two_complex_iff (n : ℕ) {p : ℂ} (hp : p ≠ 0) :
    (relPoly ℂ 2 n).IsRoot p ↔
      ∃ j ∈ Finset.Icc 1 ((n + 1) / 2), 3 * j ≠ n + 2 ∧ p = (relPolyTwoRoot n j : ℂ) := by
  constructor
  · intro hroot
    rcases isRoot_auxPoly_of_isRoot_relPoly (by omega : 1 ≤ 2) hp hroot with ⟨hne1, haux⟩
    rcases (isRoot_auxPoly_two_complex_iff n _).mp haux with ⟨j, hj, hzj⟩
    rw [Finset.mem_Icc] at hj
    have h3j : 3 * j ≠ n + 2 := fun h3 ↦ hne1 (by
      rw [hzj, (auxPolyTwoRoot_eq_neg_one_iff hj.1 hj.2).mpr h3]; simp)
    refine ⟨j, Finset.mem_Icc.mpr hj, h3j, ?_⟩
    rw [relPolyTwoRoot_eq_one_div_one_add_auxPolyTwoRoot hj.1 hj.2 h3j]
    push_cast; rw [← hzj, show 1 + (1 - p) / p = 1 / p by field_simp [hp]; ring, one_div_one_div]
  · rintro ⟨j, hj, h3j, rfl⟩
    rw [Finset.mem_Icc] at hj
    have hne1 : (auxPolyTwoRoot n j : ℂ) ≠ -1 :=
      by exact_mod_cast (mt (auxPolyTwoRoot_eq_neg_one_iff hj.1 hj.2).mp h3j)
    have hrel := (isRoot_relPoly_of_isRoot_auxPoly (by omega : 1 ≤ 2) hne1
      (isRoot_auxPoly_two_complex_auxPolyTwoRoot hj.1 hj.2)).2
    rw [relPolyTwoRoot_eq_one_div_one_add_auxPolyTwoRoot hj.1 hj.2 h3j]
    push_cast; rwa [add_comm (1 : ℂ)]

/-- Complete characterization of the nonzero real roots of $\mathrm{Rel}(2, n; p)$: for any
$n \in \mathbb{N}$ and $p \in \mathbb{R}$ with $p \ne 0$, $\mathrm{Rel}(2, n; p) = 0$ if and only
if $p = p_{n,j}$ for some $1 \le j \le \lfloor (n + 1)/2 \rfloor$ with $3j \ne n + 2$. -/
theorem isRoot_relPoly_two_real_iff (n : ℕ) {p : ℝ} (hp : p ≠ 0) :
    (relPoly ℝ 2 n).IsRoot p ↔
      ∃ j ∈ Finset.Icc 1 ((n + 1) / 2), 3 * j ≠ n + 2 ∧ p = relPolyTwoRoot n j := by
  have hmap : (relPoly ℝ 2 n).IsRoot p ↔ (relPoly ℂ 2 n).IsRoot (p : ℂ) := by
    rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def, ← map_relPoly (algebraMap ℝ ℂ) 2 n,
      eval_map_ofReal, Complex.ofReal_eq_zero]
  rw [hmap, isRoot_relPoly_two_complex_iff n (Complex.ofReal_ne_zero.mpr hp)]
  simp [Complex.ofReal_inj]

/-- Every complex root of $\mathrm{Rel}(2, n; p)$ is real ($\mathrm{Im}(p) = 0$). -/
theorem im_eq_zero_of_isRoot_relPoly_two (n : ℕ) {p : ℂ} (h : (relPoly ℂ 2 n).IsRoot p) :
    p.im = 0 := by
  by_cases hp : p = 0
  · simp [hp]
  · rcases (isRoot_relPoly_two_complex_iff n hp).mp h with ⟨j, _, _, rfl⟩
    exact Complex.ofReal_im _

/-- The nonzero roots $p_{n,j}$ ($1 \le j \le \lfloor (n + 1)/2 \rfloor$, $3j \ne n + 2$) of
$\mathrm{Rel}(2, n; p)$ are pairwise distinct. -/
theorem relPolyTwoRoot_injOn (n : ℕ) :
    Set.InjOn (relPolyTwoRoot n)
      {j : ℕ | j ∈ Finset.Icc 1 ((n + 1) / 2) ∧ 3 * j ≠ n + 2} := by
  rintro j₁ ⟨hj₁, h3₁⟩ j₂ ⟨hj₂, h3₂⟩ heq
  rw [Finset.mem_Icc] at hj₁ hj₂
  rw [relPolyTwoRoot_eq_one_div_one_add_auxPolyTwoRoot hj₁.1 hj₁.2 h3₁,
    relPolyTwoRoot_eq_one_div_one_add_auxPolyTwoRoot hj₂.1 hj₂.2 h3₂, one_div, one_div] at heq
  have h1 : 1 + auxPolyTwoRoot n j₁ = 1 + auxPolyTwoRoot n j₂ := inv_inj.mp heq
  exact auxPolyTwoRoot_injOn n (Finset.mem_Icc.mpr hj₁) (Finset.mem_Icc.mpr hj₂) (by linarith)

/-- The set $\mathcal{R} = \{p \in \mathbb{R} \mid \exists n \ge 2,\; \mathrm{Rel}(2, n; p) = 0\}$
of all real roots of the reliability polynomials $\mathrm{Rel}(2, n; p)$ for $n \ge 2$. -/
def relPolyTwoRootSet : Set ℝ := {p : ℝ | ∃ n ≥ 2, (relPoly ℝ 2 n).IsRoot p}

/-- Membership characterization for `relPolyTwoRootSet`. -/
@[simp, grind =] theorem mem_relPolyTwoRootSet_iff {p : ℝ} :
    p ∈ relPolyTwoRootSet ↔ ∃ n ≥ 2, (relPoly ℝ 2 n).IsRoot p := Iff.rfl

/-- The closure of the set $\mathcal{R}$ of all roots of the reliability polynomials
$\mathrm{Rel}(2, n; p)$ ($n \ge 2$) is
$\overline{\mathcal{R}} = (-\infty, 0] \cup [4/3, \infty)$. -/
theorem closure_relPolyTwoRootSet_eq :
    closure relPolyTwoRootSet = Set.Iic (0 : ℝ) ∪ Set.Ici (4 / 3) := by
  refine Set.Subset.antisymm (closure_minimal ?_ (isClosed_Iic.union isClosed_Ici)) ?_
  · rintro p ⟨n, _, hroot⟩
    by_cases hp : p = 0
    · left; simp [hp]
    · rcases (isRoot_relPoly_two_real_iff n hp).mp hroot with ⟨j, hj, h3j, rfl⟩
      rw [Finset.mem_Icc] at hj
      rcases relPolyTwoRoot_mem_Iio_union_Ioi hj.1 hj.2 h3j with hlt | hgt
      · left; exact le_of_lt hlt
      · right; exact le_of_lt hgt
  · rw [show Set.Iic (0 : ℝ) ∪ Set.Ici (4 / 3) = closure (Set.Iio (0 : ℝ) ∪ Set.Ioi (4 / 3)) by
      rw [closure_union, closure_Iio, closure_Ioi]]
    refine closure_minimal (fun p hp ↦ ?_) isClosed_closure
    have hp0 : p ≠ 0 := by
      rcases hp with hlt | hgt
      · exact ne_of_lt hlt
      · exact ne_of_gt (by linarith [show (4 / 3 : ℝ) < p from hgt])
    let y := 1 / p - 1
    have hy_lt : y < -1 / 4 := by
      dsimp [y]
      rcases hp with hlt | hgt
      · linarith [one_div_neg.mpr hlt]
      · have hgt' : (4 / 3 : ℝ) < p := hgt
        have hinv : 1 / p < 3 / 4 := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
    have hy_ne : y ≠ -1 := fun h ↦ one_div_ne_zero hp0 (by dsimp [y] at h; linarith)
    rcases exists_seq_tendsto_auxPolyTwoRoot hy_lt with ⟨j, hj, ht⟩
    have hrel_t :
        Filter.Tendsto (fun n ↦ 1 / (1 + auxPolyTwoRoot n (j n))) Filter.atTop (nhds p) := by
      have hp_eq : 1 / (1 + y) = p := by dsimp [y]; rw [add_sub_cancel, one_div_one_div]
      rw [← hp_eq]
      refine tendsto_const_nhds.div (tendsto_const_nhds.add ht) ?_
      dsimp [y]; rw [add_sub_cancel]; exact one_div_ne_zero hp0
    refine mem_closure_of_tendsto hrel_t ?_
    filter_upwards [hj, ht.eventually_ne hy_ne, Filter.eventually_ge_atTop 2] with n hjn hne1 hn2
    have hjn' := Finset.mem_Icc.mp hjn
    have h3j : 3 * j n ≠ n + 2 := mt (auxPolyTwoRoot_eq_neg_one_iff hjn'.1 hjn'.2).mpr hne1
    rw [← relPolyTwoRoot_eq_one_div_one_add_auxPolyTwoRoot hjn'.1 hjn'.2 h3j]
    exact ⟨n, hn2, (isRoot_relPoly_two_real_iff n
      (relPolyTwoRoot_ne_zero hjn'.1 hjn'.2 h3j)).mpr ⟨j n, hjn, h3j, rfl⟩⟩

/-- The closure in $\mathbb{C}$ of the set of all complex roots of $\mathrm{Rel}(2, n; p)$ for
$n \ge 2$ is the real subset $(-\infty, 0] \cup [4/3, \infty) \subset \mathbb{C}$. -/
theorem closure_relPolyTwoComplexRootSet_eq :
    closure {p : ℂ | ∃ n ≥ 2, (relPoly ℂ 2 n).IsRoot p} =
      ((↑) : ℝ → ℂ) '' (Set.Iic (0 : ℝ) ∪ Set.Ici (4 / 3)) := by
  have hset : {p : ℂ | ∃ n ≥ 2, (relPoly ℂ 2 n).IsRoot p} =
      ((↑) : ℝ → ℂ) '' relPolyTwoRootSet := by
    ext p; constructor
    · rintro ⟨n, hn2, hroot⟩
      have hp_eq : (p.re : ℂ) = p := Complex.ext rfl (im_eq_zero_of_isRoot_relPoly_two n hroot).symm
      refine ⟨p.re, ⟨n, hn2, ?_⟩, hp_eq⟩
      rw [Polynomial.IsRoot.def] at hroot ⊢
      rw [← hp_eq, ← map_relPoly (algebraMap ℝ ℂ) 2 n, eval_map_ofReal] at hroot
      exact Complex.ofReal_eq_zero.mp hroot
    · rintro ⟨x, ⟨n, hn2, hroot⟩, rfl⟩
      refine ⟨n, hn2, ?_⟩
      rw [Polynomial.IsRoot.def] at hroot ⊢
      rw [← map_relPoly (algebraMap ℝ ℂ) 2 n, eval_map_ofReal, hroot, Complex.ofReal_zero]
  rw [hset, ← closure_relPolyTwoRootSet_eq]
  refine Set.Subset.antisymm ?_ (image_closure_subset_closure_image Complex.continuous_ofReal)
  intro z hz
  have hre : z.re ∈ closure relPolyTwoRootSet := by
    have hmem := image_closure_subset_closure_image Complex.continuous_re ⟨z, hz, rfl⟩
    rwa [show Complex.re '' (((↑) : ℝ → ℂ) '' relPolyTwoRootSet) = relPolyTwoRootSet by
      ext x; simp] at hmem
  have him : z.im = 0 := by
    have hmem := image_closure_subset_closure_image Complex.continuous_im ⟨z, hz, rfl⟩
    have himg : Complex.im '' (((↑) : ℝ → ℂ) '' relPolyTwoRootSet) ⊆ {0} := by
      rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩; simp
    exact Set.mem_singleton_iff.mp (closure_minimal himg isClosed_singleton hmem)
  exact ⟨z.re, hre, Complex.ext rfl him.symm⟩

/-- Counterexample to the index $z_{n+1, j}$ in the candidate root formula for
$\mathrm{Rel}(2, n; p)$: at $n = 2$ and $j = 1$, $p_{2,1} = 2$, whereas
$1 / (1 + z_{3,1}) < 2$ is not a root of $\mathrm{Rel}(2, 2; p)$. -/
theorem counterexample_eq26_index_shift :
    relPolyTwoRoot 2 1 = 2 ∧
      1 / (1 + auxPolyTwoRoot 3 1) < relPolyTwoRoot 2 1 ∧
      1 / (1 + auxPolyTwoRoot 3 1) ≠ relPolyTwoRoot 2 1 ∧
      ¬ (relPoly ℝ 2 2).IsRoot (1 / (1 + auxPolyTwoRoot 3 1)) := by
  have hr21 : relPolyTwoRoot 2 1 = 2 := by
    unfold relPolyTwoRoot
    have harg : ((1 : ℕ) : ℝ) * Real.pi / (((2 : ℕ) : ℝ) + 2) = Real.pi / 4 := by
      push_cast; ring
    have hsq : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [harg, hsq]; norm_num
  have hz21 : auxPolyTwoRoot 2 1 = -1 / 2 := by
    unfold auxPolyTwoRoot
    have harg : ((1 : ℕ) : ℝ) * Real.pi / (((2 : ℕ) : ℝ) + 2) = Real.pi / 4 := by
      push_cast; ring
    have hsq : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [harg, hsq]; norm_num
  have hθ3 : rootAngle 3 1 < rootAngle 2 1 := by
    unfold rootAngle; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast; nlinarith [Real.pi_pos]
  have hcos_pos3 : 0 < Real.cos (rootAngle 3 1) := cos_rootAngle_pos (by omega) (by omega)
  have hcos_pos2 : 0 < Real.cos (rootAngle 2 1) := cos_rootAngle_pos (by omega) (by omega)
  have hcos_lt : Real.cos (rootAngle 2 1) < Real.cos (rootAngle 3 1) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (rootAngle_pos 3 (by omega)).le
      (by linarith [rootAngle_lt_pi_div_two (n := 2) (j := 1) (by omega), Real.pi_pos]) hθ3
  have hz_gt : auxPolyTwoRoot 2 1 < auxPolyTwoRoot 3 1 := by
    change -1 / (4 * Real.cos (rootAngle 2 1) ^ 2) < -1 / (4 * Real.cos (rootAngle 3 1) ^ 2)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hp_pos : 0 < 1 / (1 + auxPolyTwoRoot 3 1) := one_div_pos.mpr (by linarith)
  have hp_lt : 1 / (1 + auxPolyTwoRoot 3 1) < relPolyTwoRoot 2 1 := by
    rw [relPolyTwoRoot_eq_one_div_one_add_auxPolyTwoRoot (by omega) (by omega) (by omega),
      div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hnot_root : ¬ (relPoly ℝ 2 2).IsRoot (1 / (1 + auxPolyTwoRoot 3 1)) := by
    intro hroot
    rcases (isRoot_relPoly_two_real_iff 2 hp_pos.ne').mp hroot with ⟨j, hj, -, heq⟩
    rw [Finset.mem_Icc] at hj
    have hj1 : j = 1 := by omega
    rw [hj1] at heq; linarith
  exact ⟨hr21, hp_lt, hp_lt.ne, hnot_root⟩

private theorem eval_derivative_relPoly_two_complex_eq (n : ℕ) {p : ℂ} (hp : p ≠ 0) :
    (Polynomial.derivative (relPoly ℂ 2 n)).eval p =
      (n : ℂ) * p ^ (n - 1) * (auxPoly ℂ 2 n).eval (1 / p - 1) +
        p ^ n * ((Polynomial.derivative (auxPoly ℂ 2 n)).eval (1 / p - 1) * -(p ^ 2)⁻¹) := by
  let f : ℂ → ℂ := fun q ↦ q ^ n * (auxPoly ℂ 2 n).eval (q⁻¹ - 1)
  have hd_aux : HasDerivAt (fun q : ℂ ↦ (auxPoly ℂ 2 n).eval (q⁻¹ - 1))
      ((Polynomial.derivative (auxPoly ℂ 2 n)).eval (p⁻¹ - 1) * -(p ^ 2)⁻¹) p := by
    change HasDerivAt ((fun y : ℂ ↦ (auxPoly ℂ 2 n).eval y) ∘ (fun q : ℂ ↦ q⁻¹ - 1)) _ p
    exact ((auxPoly ℂ 2 n).hasDerivAt (p⁻¹ - 1)).comp p ((hasDerivAt_inv hp).sub_const 1)
  have hd_f : HasDerivAt f
      ((n : ℂ) * p ^ (n - 1) * (auxPoly ℂ 2 n).eval (p⁻¹ - 1) +
        p ^ n * ((Polynomial.derivative (auxPoly ℂ 2 n)).eval (p⁻¹ - 1) * -(p ^ 2)⁻¹)) p :=
    (hasDerivAt_pow n p).mul hd_aux
  have hev : (fun q : ℂ ↦ (relPoly ℂ 2 n).eval q) =ᶠ[𝓝 p] f := by
    refine Filter.eventually_of_mem (isOpen_ne.mem_nhds hp) fun q hq ↦ ?_
    simpa [f, one_div] using relPoly_eval_eq_pow_mul_auxPoly_eval_inv_sub_one (by omega) n hq
  have hd_rel : HasDerivAt (fun q : ℂ ↦ (relPoly ℂ 2 n).eval q)
      ((n : ℂ) * p ^ (n - 1) * (auxPoly ℂ 2 n).eval (p⁻¹ - 1) +
        p ^ n * ((Polynomial.derivative (auxPoly ℂ 2 n)).eval (p⁻¹ - 1) * -(p ^ 2)⁻¹)) p :=
    hd_f.congr_of_eventuallyEq hev
  simpa [one_div] using ((relPoly ℂ 2 n).hasDerivAt p).unique hd_rel

/-- Every nonzero complex root of $\mathrm{Rel}(2, n; p)$ is a non-repeated root:
$\frac{d}{dp}\mathrm{Rel}(2, n; p) \ne 0$. -/
theorem eval_derivative_relPoly_two_complex_ne_zero {n : ℕ} {p : ℂ} (hp : p ≠ 0)
    (hroot : (relPoly ℂ 2 n).IsRoot p) :
    (Polynomial.derivative (relPoly ℂ 2 n)).eval p ≠ 0 := by
  have haux : (auxPoly ℂ 2 n).IsRoot (1 / p - 1) := by
    have h := (isRoot_auxPoly_of_isRoot_relPoly (by omega : 1 ≤ 2) hp hroot).2
    rwa [show (1 - p) / p = 1 / p - 1 by rw [sub_div, div_self hp]] at h
  have hderiv_aux := eval_derivative_auxPoly_two_complex_ne_zero haux
  rw [eval_derivative_relPoly_two_complex_eq n hp, Polynomial.IsRoot.def.mp haux, mul_zero,
    zero_add]
  exact mul_ne_zero (pow_ne_zero n hp)
    (mul_ne_zero hderiv_aux (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hp))))

/-- Every nonzero complex root of $\mathrm{Rel}(2, n; p)$ is simple (has root multiplicity $1$). -/
theorem rootMultiplicity_relPoly_two_complex_eq_one {n : ℕ} {p : ℂ} (hp : p ≠ 0)
    (hroot : (relPoly ℂ 2 n).IsRoot p) :
    (relPoly ℂ 2 n).rootMultiplicity p = 1 := by
  have hne : relPoly ℂ 2 n ≠ 0 := relPoly_ne_zero ℂ (by omega) n
  have hpos : 1 ≤ (relPoly ℂ 2 n).rootMultiplicity p :=
    (Polynomial.rootMultiplicity_pos hne).mpr hroot
  have hnot : ¬ 1 < (relPoly ℂ 2 n).rootMultiplicity p := by
    rw [Polynomial.one_lt_rootMultiplicity_iff_isRoot hne, not_and]
    exact fun _ ↦ eval_derivative_relPoly_two_complex_ne_zero hp hroot
  omega

/-- Every nonzero real root of $\mathrm{Rel}(2, n; p)$ is simple (has root multiplicity $1$). -/
theorem rootMultiplicity_relPoly_two_real_eq_one {n : ℕ} {p : ℝ} (hp : p ≠ 0)
    (hroot : (relPoly ℝ 2 n).IsRoot p) :
    (relPoly ℝ 2 n).rootMultiplicity p = 1 := by
  have hne : relPoly ℝ 2 n ≠ 0 := relPoly_ne_zero ℝ (by omega) n
  have hpos : 1 ≤ (relPoly ℝ 2 n).rootMultiplicity p :=
    (Polynomial.rootMultiplicity_pos hne).mpr hroot
  have hrootC : (relPoly ℂ 2 n).IsRoot (p : ℂ) := by
    rw [Polynomial.IsRoot.def, ← map_relPoly (algebraMap ℝ ℂ) 2 n, eval_map_ofReal,
      Polynomial.IsRoot.def.mp hroot, Complex.ofReal_zero]
  have hderivC := eval_derivative_relPoly_two_complex_ne_zero (Complex.ofReal_ne_zero.mpr hp) hrootC
  have hderivR : (Polynomial.derivative (relPoly ℝ 2 n)).eval p ≠ 0 := fun h0 ↦ hderivC <| by
    rw [← map_relPoly (algebraMap ℝ ℂ) 2 n, Polynomial.derivative_map, eval_map_ofReal, h0,
      Complex.ofReal_zero]
  have hnot : ¬ 1 < (relPoly ℝ 2 n).rootMultiplicity p := by
    rw [Polynomial.one_lt_rootMultiplicity_iff_isRoot hne, not_and]
    exact fun _ ↦ hderivR
  omega

/-- For $k = 2$ and every $n \ge 2$, every complex root of $\mathrm{Rel}(2, n; p)$ is real, every
nonzero root is simple, and the closure of the set $\mathcal{R}$ of all roots ($n \ge 2$) is
$(-\infty, 0] \cup [4/3, \infty)$. -/
theorem relPoly_two_roots_real_simple_and_closure :
    (∀ n ≥ 2, ∀ p : ℂ, (relPoly ℂ 2 n).IsRoot p → p.im = 0) ∧
      (∀ n ≥ 2, ∀ p : ℂ, p ≠ 0 → (relPoly ℂ 2 n).IsRoot p →
        (relPoly ℂ 2 n).rootMultiplicity p = 1) ∧
      (∀ n ≥ 2, ∀ p : ℝ, p ≠ 0 → (relPoly ℝ 2 n).IsRoot p →
        (relPoly ℝ 2 n).rootMultiplicity p = 1) ∧
      closure relPolyTwoRootSet = Set.Iic (0 : ℝ) ∪ Set.Ici (4 / 3) ∧
      closure {p : ℂ | ∃ n ≥ 2, (relPoly ℂ 2 n).IsRoot p} =
        ((↑) : ℝ → ℂ) '' (Set.Iic (0 : ℝ) ∪ Set.Ici (4 / 3)) :=
  ⟨fun n _ _ h ↦ im_eq_zero_of_isRoot_relPoly_two n h,
   fun _ _ _ hp h ↦ rootMultiplicity_relPoly_two_complex_eq_one hp h,
   fun _ _ _ hp h ↦ rootMultiplicity_relPoly_two_real_eq_one hp h,
   closure_relPolyTwoRootSet_eq, closure_relPolyTwoComplexRootSet_eq⟩

/-! ## 5. Extremal-Modulus Roots and Denominator Minimization (Remark 4) -/

/-- Distance $|\cos^2(j\pi/(n+2)) - 1/4|$ from $\cos^2(j\pi/(n+2))$ to $1/4$. -/
noncomputable def denomDist (n j : ℕ) : ℝ :=
  |Real.cos ((j : ℝ) * Real.pi / ((n : ℝ) + 2)) ^ 2 - 1 / 4|

/-- Definitional unfolding of `denomDist`. -/
theorem denomDist_def (n j : ℕ) : denomDist n j =
    |Real.cos ((j : ℝ) * Real.pi / ((n : ℝ) + 2)) ^ 2 - 1 / 4| := by unfold denomDist; rfl

/-- The denominator-minimizing index formula:
$j = \lceil n/3 \rceil + 1$ if $n \equiv 1 \pmod 3$, and $j = \lfloor n/3 \rfloor + 1$
otherwise. -/
def remark4Index (n : ℕ) : ℕ :=
  if n % 3 = 1 then (n + 2) / 3 + 1 else n / 3 + 1

/-- Definitional unfolding of `remark4Index`. -/
theorem remark4Index_def (n : ℕ) : remark4Index n =
    if n % 3 = 1 then (n + 2) / 3 + 1 else n / 3 + 1 := by unfold remark4Index; rfl

/-- The index $j \in \{1, \dots, \lfloor (n+1)/2 \rfloor\}$ ($3j \ne n + 2$) that maximizes
$|p_{n,j}|$ for $n \ge 2$: $j = \lfloor n/3 \rfloor$ when $n \equiv 1 \pmod 3$ or
$n \in \{3, 6, 9\}$, and $j = \lfloor n/3 \rfloor + 1$ otherwise. -/
def maxRootIndex (n : ℕ) : ℕ :=
  if n % 3 = 1 ∨ n = 3 ∨ n = 6 ∨ n = 9 then n / 3 else n / 3 + 1

/-- Definitional unfolding of `maxRootIndex`. -/
theorem maxRootIndex_def (n : ℕ) : maxRootIndex n =
    if n % 3 = 1 ∨ n = 3 ∨ n = 6 ∨ n = 9 then n / 3 else n / 3 + 1 := by
  unfold maxRootIndex; rfl

/-- Counterexample showing that `remark4Index 4 = 3` lies outside the valid root index range
`Finset.Icc 1 2 = {1, 2}`, while the unique nonzero root of $\mathrm{Rel}(2, 4; p)$ is
$p_{4,1} = 3/2$ at $j = 1 = \lfloor 4/3 \rfloor$. -/
theorem counterexample_remark4_n_eq_four :
    4 % 3 = 1 ∧ remark4Index 4 = 3 ∧ remark4Index 4 ∉ Finset.Icc 1 ((4 + 1) / 2) ∧
      relPolyTwoRoot 4 1 = 3 / 2 ∧
      ∀ p : ℝ, p ≠ 0 → ((relPoly ℝ 2 4).IsRoot p ↔ p = 3 / 2) := by
  have hr41 : relPolyTwoRoot 4 1 = 3 / 2 := by
    unfold relPolyTwoRoot
    have harg : ((1 : ℕ) : ℝ) * Real.pi / (((4 : ℕ) : ℝ) + 2) = Real.pi / 6 := by push_cast; ring
    rw [harg, Real.sq_cos_pi_div_six]; norm_num
  refine ⟨rfl, rfl, by decide, hr41, fun p hp ↦ ?_⟩
  rw [isRoot_relPoly_two_real_iff 4 hp]
  refine ⟨?_, fun h ↦ ⟨1, by decide, by decide, h.trans hr41.symm⟩⟩
  rintro ⟨j, hj, h3j, rfl⟩
  rw [Finset.mem_Icc] at hj
  have hj1 : j = 1 := by omega
  rw [hj1, hr41]

/-- Counterexample showing that at $n = 6$, $j = 3 = \mathrm{remark4Index}(6)$ minimizes
$|\cos^2(j\pi/8) - 1/4|$ (`denomDist 6 3 < denomDist 6 2`), whereas $j = 2 =
\mathrm{maxRootIndex}(6)$ maximizes $|p_{6,j}|$ ($|p_{6,3}| = \sqrt{2} < 2 = |p_{6,2}|$). -/
theorem counterexample_remark4_n_eq_six :
    6 % 3 = 0 ∧ remark4Index 6 = 3 ∧ maxRootIndex 6 = 2 ∧
      denomDist 6 3 < denomDist 6 2 ∧
      relPolyTwoRoot 6 2 = 2 ∧ relPolyTwoRoot 6 3 = -Real.sqrt 2 ∧
      |relPolyTwoRoot 6 3| < |relPolyTwoRoot 6 2| := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt_sq2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hgt_sq2 : Real.sqrt 2 < 2 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hcos2 : Real.cos (((2 : ℕ) : ℝ) * Real.pi / (((6 : ℕ) : ℝ) + 2)) ^ 2 = 1 / 2 := by
    have harg : ((2 : ℕ) : ℝ) * Real.pi / (((6 : ℕ) : ℝ) + 2) = Real.pi / 4 := by push_cast; ring
    rw [harg, Real.cos_pi_div_four]; linear_combination (1 / 4 : ℝ) * hsq2
  have hcos3 :
      Real.cos (((3 : ℕ) : ℝ) * Real.pi / (((6 : ℕ) : ℝ) + 2)) ^ 2 = (2 - Real.sqrt 2) / 4 := by
    have h2mul := Real.cos_two_mul (((3 : ℕ) : ℝ) * Real.pi / (((6 : ℕ) : ℝ) + 2))
    have harg : 2 * (((3 : ℕ) : ℝ) * Real.pi / (((6 : ℕ) : ℝ) + 2)) = Real.pi - Real.pi / 4 := by
      push_cast; ring
    rw [harg, Real.cos_pi_sub, Real.cos_pi_div_four] at h2mul; linarith
  have hd2 : denomDist 6 2 = 1 / 4 := by unfold denomDist; rw [hcos2]; norm_num
  have hd3 : denomDist 6 3 = (Real.sqrt 2 - 1) / 4 := by
    unfold denomDist; rw [hcos3, abs_of_neg (by linarith)]; ring
  have hr2 : relPolyTwoRoot 6 2 = 2 := by unfold relPolyTwoRoot; rw [hcos2]; norm_num
  have hr3 : relPolyTwoRoot 6 3 = -Real.sqrt 2 := by
    unfold relPolyTwoRoot; rw [hcos3]
    have h1 : 4 * ((2 - Real.sqrt 2) / 4) - 1 = 1 - Real.sqrt 2 := by ring
    have h2 : 1 / (1 - Real.sqrt 2) = -1 - Real.sqrt 2 := by
      rw [div_eq_iff (by linarith)]; linear_combination -hsq2
    rw [h1, h2]; ring
  refine ⟨rfl, rfl, rfl, by linarith, hr2, hr3, ?_⟩
  rw [hr2, hr3, abs_neg, abs_of_pos (by positivity), abs_of_pos (by norm_num)]
  exact hgt_sq2

private theorem four_mul_cos_pi_div_three_sub_sq_sub_one (t : ℝ) :
    4 * Real.cos (Real.pi / 3 - t) ^ 2 - 1 =
      2 * Real.sin t ^ 2 + 2 * Real.sqrt 3 * Real.cos t * Real.sin t := by
  rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  linear_combination (Real.sin t ^ 2) * h3 + hcs

private theorem four_mul_cos_pi_div_three_add_sq_sub_one (t : ℝ) :
    4 * Real.cos (Real.pi / 3 + t) ^ 2 - 1 =
      2 * Real.sin t ^ 2 - 2 * Real.sqrt 3 * Real.cos t * Real.sin t := by
  rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  linear_combination (Real.sin t ^ 2) * h3 + hcs

private theorem four_mul_cos_pi_div_three_sub_two_mul_sq_sub_one (t : ℝ) :
    4 * Real.cos (Real.pi / 3 - 2 * t) ^ 2 - 1 =
      8 * Real.sin t ^ 2 * (1 - Real.sin t ^ 2) +
        4 * Real.sqrt 3 * Real.cos t * Real.sin t * (1 - 2 * Real.sin t ^ 2) := by
  rw [four_mul_cos_pi_div_three_sub_sq_sub_one (2 * t), Real.sin_two_mul, Real.cos_two_mul]
  have hcs : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  linear_combination (8 * Real.sin t ^ 2 + 8 * Real.sqrt 3 * Real.cos t * Real.sin t) * hcs

private theorem four_mul_cos_pi_div_three_add_two_mul_sq_sub_one (t : ℝ) :
    4 * Real.cos (Real.pi / 3 + 2 * t) ^ 2 - 1 =
      8 * Real.sin t ^ 2 * (1 - Real.sin t ^ 2) -
        4 * Real.sqrt 3 * Real.cos t * Real.sin t * (1 - 2 * Real.sin t ^ 2) := by
  rw [four_mul_cos_pi_div_three_add_sq_sub_one (2 * t), Real.sin_two_mul, Real.cos_two_mul]
  have hcs : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  linear_combination (8 * Real.sin t ^ 2 - 8 * Real.sqrt 3 * Real.cos t * Real.sin t) * hcs

private theorem sqrt_three_bounds : (17 / 10 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 7 / 4 := by
  refine ⟨?_, ?_⟩
  · rw [show (17 / 10 : ℝ) = Real.sqrt ((17 / 10) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (7 / 4 : ℝ) = Real.sqrt ((7 / 4) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private theorem one_add_one_div_nonpos {B : ℝ} (h1 : -1 ≤ B) (h2 : B < 0) : 1 + 1 / B ≤ 0 := by
  rw [show 1 + 1 / B = (B + 1) / B by field_simp [ne_of_lt h2]]
  exact div_nonpos_of_nonneg_of_nonpos (by linarith) h2.le

private theorem one_add_one_div_neg {B : ℝ} (h1 : -1 < B) (h2 : B < 0) : 1 + 1 / B < 0 := by
  rw [show 1 + 1 / B = (B + 1) / B by field_simp [ne_of_lt h2]]
  exact div_neg_of_pos_of_neg (by linarith) h2

/-- For every $m \ge 1$ ($n = 3m + 1 \ge 4$, $n \equiv 1 \pmod 3$), the root $p_{3m+1,m}$ at
$j = m = \lfloor n/3 \rfloor$ has strictly larger absolute value than the root at the
denominator-minimizing index $j = m + 2 = \lceil n/3 \rceil + 1$. -/
theorem relPolyTwoRoot_mod_three_eq_one_gt {m : ℕ} (hm : 1 ≤ m) :
    |relPolyTwoRoot (3 * m + 1) (remark4Index (3 * m + 1))| <
      |relPolyTwoRoot (3 * m + 1) m| := by
  have hr4 : remark4Index (3 * m + 1) = m + 2 := by unfold remark4Index; split_ifs <;> omega
  rw [hr4]
  let δ : ℝ := Real.pi / (3 * ((m : ℝ) + 1))
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ Real.pi / 6 := by
    dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
  have harg_m : (m : ℝ) * Real.pi / (((3 * m + 1 : ℕ) : ℝ) + 2) = Real.pi / 3 - δ := by
    dsimp [δ]; push_cast; have hne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]; ring
  have harg_m2 : ((m + 2 : ℕ) : ℝ) * Real.pi / (((3 * m + 1 : ℕ) : ℝ) + 2) = Real.pi / 3 + δ := by
    dsimp [δ]; push_cast; have hne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]; ring
  let c := Real.cos δ
  let s := Real.sin δ
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])
  have hs_le : s ≤ 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.monotoneOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hδ_le
  have hc_ge : Real.sqrt 3 / 2 ≤ c := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hδ_pos.le (by linarith [Real.pi_pos]) hδ_le
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq δ
  have hc_pos : 0 < c := by linarith [sqrt_three_bounds.1]
  have h4c2 : 2 ≤ 4 * c ^ 2 - 1 := by nlinarith
  let A := 4 * Real.cos (Real.pi / 3 - δ) ^ 2 - 1
  let B := 4 * Real.cos (Real.pi / 3 + δ) ^ 2 - 1
  have hA_eq : A = 2 * s ^ 2 + 2 * Real.sqrt 3 * c * s :=
    four_mul_cos_pi_div_three_sub_sq_sub_one δ
  have hB_eq : B = 2 * s ^ 2 - 2 * Real.sqrt 3 * c * s :=
    four_mul_cos_pi_div_three_add_sq_sub_one δ
  have hA_pos : 0 < A := by rw [hA_eq]; positivity
  have hB_neg : B < 0 := by
    rw [hB_eq]; have : s < Real.sqrt 3 * c := by nlinarith [sqrt_three_bounds.1]
    nlinarith
  have hB_ge : -1 ≤ B := by dsimp [B]; nlinarith [sq_nonneg (Real.cos (Real.pi / 3 + δ))]
  have hrm : relPolyTwoRoot (3 * m + 1) m = 1 + 1 / A := by unfold relPolyTwoRoot; rw [harg_m]
  have hrm2 : relPolyTwoRoot (3 * m + 1) (m + 2) = 1 + 1 / B := by
    unfold relPolyTwoRoot; rw [harg_m2]
  rw [hrm, hrm2, abs_of_nonpos (one_add_one_div_nonpos hB_ge hB_neg), abs_of_pos (by positivity)]
  have hAB_add : A + B = 4 * s ^ 2 := by rw [hA_eq, hB_eq]; ring
  have hAB_mul : A * B = -(4 * s ^ 2 * (4 * c ^ 2 - 1)) := by
    rw [hA_eq, hB_eq]
    linear_combination (-4 * s ^ 2 * c ^ 2) * h3 + (4 * s ^ 2) * hcs
  have hsum : (1 + 1 / A) + (1 + 1 / B) = 2 - 1 / (4 * c ^ 2 - 1) := by
    have hA_ne : A ≠ 0 := ne_of_gt hA_pos
    have hB_ne : B ≠ 0 := ne_of_lt hB_neg
    have h1 : (1 + 1 / A) + (1 + 1 / B) = 2 + (A + B) / (A * B) := by
      field_simp [hA_ne, hB_ne]; ring
    have hs2_ne : 4 * s ^ 2 ≠ 0 := by positivity
    have hc2_ne : 4 * c ^ 2 - 1 ≠ 0 := by linarith
    rw [h1, hAB_add, hAB_mul]; field_simp [hs2_ne, hc2_ne]; ring
  have hinv_le : 1 / (4 * c ^ 2 - 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  linarith

private theorem cos_sq_gt_quarter_of_lt {n j : ℕ} (hj1 : 1 ≤ j) (h3j : 3 * j < n + 2) :
    1 / 4 < Real.cos (rootAngle n j) ^ 2 := by
  have hθ_pos : 0 < rootAngle n j := rootAngle_pos n hj1
  have hθ_lt : rootAngle n j < Real.pi / 3 := by
    unfold rootAngle; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hreal : (3 * (j : ℝ)) < (n : ℝ) + 2 := by exact_mod_cast h3j
    nlinarith [Real.pi_pos]
  have hcos : 1 / 2 < Real.cos (rootAngle n j) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hθ_pos.le (by linarith [Real.pi_pos]) hθ_lt
  nlinarith

private theorem cos_sq_lt_quarter_of_gt {n j : ℕ} (h3j : n + 2 < 3 * j)
    (hjn : j ≤ (n + 1) / 2) :
    Real.cos (rootAngle n j) ^ 2 < 1 / 4 := by
  have hθ_gt : Real.pi / 3 < rootAngle n j := by
    unfold rootAngle; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    have hreal : (n : ℝ) + 2 < 3 * (j : ℝ) := by exact_mod_cast h3j
    nlinarith [Real.pi_pos]
  have hc_pos : 0 < Real.cos (rootAngle n j) := cos_rootAngle_pos (by omega) hjn
  have hcos : Real.cos (rootAngle n j) < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [rootAngle_lt_pi_div_two hjn, Real.pi_pos]) hθ_gt
  nlinarith

private theorem left_side_mono {n j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hle : j₁ ≤ j₂)
    (h3j₂ : 3 * j₂ < n + 2) :
    denomDist n j₂ ≤ denomDist n j₁ ∧ |relPolyTwoRoot n j₁| ≤ |relPolyTwoRoot n j₂| := by
  have hθ_le : rootAngle n j₁ ≤ rootAngle n j₂ := by
    unfold rootAngle; rw [div_le_div_iff_of_pos_right (by positivity)]
    have : (j₁ : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hle
    nlinarith [Real.pi_pos]
  have hθ₂_lt : rootAngle n j₂ < Real.pi / 2 := rootAngle_lt_pi_div_two (by omega)
  have hcos_le : Real.cos (rootAngle n j₂) ≤ Real.cos (rootAngle n j₁) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (rootAngle_pos n hj₁).le (by linarith [Real.pi_pos]) hθ_le
  have hc₂_pos : 0 < Real.cos (rootAngle n j₂) := cos_rootAngle_pos (by omega) (by omega)
  have hsq_le : Real.cos (rootAngle n j₂) ^ 2 ≤ Real.cos (rootAngle n j₁) ^ 2 := by nlinarith
  have hsq₂_gt : 1 / 4 < Real.cos (rootAngle n j₂) ^ 2 := cos_sq_gt_quarter_of_lt (by omega) h3j₂
  refine ⟨?_, ?_⟩
  · unfold denomDist
    change |Real.cos (rootAngle n j₂) ^ 2 - 1 / 4| ≤ |Real.cos (rootAngle n j₁) ^ 2 - 1 / 4|
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  · unfold relPolyTwoRoot
    change |1 + 1 / (4 * Real.cos (rootAngle n j₁) ^ 2 - 1)| ≤
      |1 + 1 / (4 * Real.cos (rootAngle n j₂) ^ 2 - 1)|
    have h1 : 0 < 4 * Real.cos (rootAngle n j₁) ^ 2 - 1 := by linarith
    have h2 : 0 < 4 * Real.cos (rootAngle n j₂) ^ 2 - 1 := by linarith
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have hdiv : 1 / (4 * Real.cos (rootAngle n j₁) ^ 2 - 1) ≤
        1 / (4 * Real.cos (rootAngle n j₂) ^ 2 - 1) := by
      rw [div_le_div_iff₀ h1 h2]; linarith
    linarith

private theorem right_side_mono {n j₁ j₂ : ℕ} (h3j₁ : n + 2 < 3 * j₁) (hle : j₁ ≤ j₂)
    (hjn : j₂ ≤ (n + 1) / 2) :
    denomDist n j₁ ≤ denomDist n j₂ ∧ |relPolyTwoRoot n j₂| ≤ |relPolyTwoRoot n j₁| := by
  have hθ_le : rootAngle n j₁ ≤ rootAngle n j₂ := by
    unfold rootAngle; rw [div_le_div_iff_of_pos_right (by positivity)]
    have : (j₁ : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hle
    nlinarith [Real.pi_pos]
  have hθ₂_lt : rootAngle n j₂ < Real.pi / 2 := rootAngle_lt_pi_div_two hjn
  have hcos_le : Real.cos (rootAngle n j₂) ≤ Real.cos (rootAngle n j₁) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (rootAngle_pos n (by omega)).le
      (by linarith [Real.pi_pos]) hθ_le
  have hc₂_pos : 0 < Real.cos (rootAngle n j₂) := cos_rootAngle_pos (by omega) hjn
  have hsq₂_pos : 0 < Real.cos (rootAngle n j₂) ^ 2 := by positivity
  have hsq_le : Real.cos (rootAngle n j₂) ^ 2 ≤ Real.cos (rootAngle n j₁) ^ 2 := by nlinarith
  have hsq₁_lt : Real.cos (rootAngle n j₁) ^ 2 < 1 / 4 := cos_sq_lt_quarter_of_gt h3j₁ (by omega)
  refine ⟨?_, ?_⟩
  · unfold denomDist
    change |Real.cos (rootAngle n j₁) ^ 2 - 1 / 4| ≤ |Real.cos (rootAngle n j₂) ^ 2 - 1 / 4|
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  · unfold relPolyTwoRoot
    change |1 + 1 / (4 * Real.cos (rootAngle n j₂) ^ 2 - 1)| ≤
      |1 + 1 / (4 * Real.cos (rootAngle n j₁) ^ 2 - 1)|
    set u₁ := 4 * Real.cos (rootAngle n j₁) ^ 2 - 1
    set u₂ := 4 * Real.cos (rootAngle n j₂) ^ 2 - 1
    have h1 : u₁ < 0 := by dsimp [u₁]; linarith
    have h2 : u₂ < 0 := by dsimp [u₂]; linarith
    rw [abs_of_neg (one_add_one_div_neg (by dsimp [u₂]; linarith) h2),
      abs_of_neg (one_add_one_div_neg (by dsimp [u₁]; linarith) h1)]
    have hdiff : 1 / u₂ - 1 / u₁ = (u₁ - u₂) / (u₁ * u₂) := by
      field_simp [ne_of_lt h1, ne_of_lt h2]
    have hpos : 0 ≤ (u₁ - u₂) / (u₁ * u₂) :=
      div_nonneg (by dsimp [u₁, u₂]; linarith) (mul_pos_of_neg_of_neg h1 h2).le
    linarith

private theorem boundary_compare_mod_three_eq_one {m : ℕ} (hm : 1 ≤ m) :
    denomDist (3 * m + 1) (m + 2) < denomDist (3 * m + 1) m := by
  let δ : ℝ := Real.pi / (3 * ((m : ℝ) + 1))
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ Real.pi / 6 := by
    dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
  have harg_m : (m : ℝ) * Real.pi / (((3 * m + 1 : ℕ) : ℝ) + 2) = Real.pi / 3 - δ := by
    dsimp [δ]; push_cast; have hne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]; ring
  have harg_m2 : ((m + 2 : ℕ) : ℝ) * Real.pi / (((3 * m + 1 : ℕ) : ℝ) + 2) = Real.pi / 3 + δ := by
    dsimp [δ]; push_cast; have hne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]; ring
  have hs_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])
  have hs_le : Real.sin δ ≤ 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.monotoneOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hδ_le
  have hc_ge : Real.sqrt 3 / 2 ≤ Real.cos δ := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hδ_pos.le (by linarith [Real.pi_pos]) hδ_le
  have hA := four_mul_cos_pi_div_three_sub_sq_sub_one δ
  have hB := four_mul_cos_pi_div_three_add_sq_sub_one δ
  have hA_pos : 0 < 4 * Real.cos (Real.pi / 3 - δ) ^ 2 - 1 := by
    rw [hA]; have : 0 < Real.cos δ := by linarith [sqrt_three_bounds.1]
    positivity
  have hB_neg : 4 * Real.cos (Real.pi / 3 + δ) ^ 2 - 1 < 0 := by
    rw [hB]
    have : Real.sin δ < Real.sqrt 3 * Real.cos δ := by nlinarith [sqrt_three_bounds.1]
    nlinarith
  unfold denomDist
  rw [harg_m, harg_m2, abs_of_neg (by linarith), abs_of_pos (by linarith)]
  have hsum : (4 * Real.cos (Real.pi / 3 - δ) ^ 2 - 1) +
      (4 * Real.cos (Real.pi / 3 + δ) ^ 2 - 1) = 4 * Real.sin δ ^ 2 := by
    rw [hA, hB]; ring
  have hs2 : 0 < 4 * Real.sin δ ^ 2 := by positivity
  linarith

private theorem boundary_compare_mod_three_eq_two {m : ℕ} (hm : 1 ≤ m) :
    denomDist (3 * m + 2) (m + 1) < denomDist (3 * m + 2) (m + 2) ∧
      |relPolyTwoRoot (3 * m + 2) (m + 2)| < |relPolyTwoRoot (3 * m + 2) (m + 1)| := by
  let δ : ℝ := Real.pi / (3 * ((3 * m + 4 : ℕ) : ℝ))
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt : δ < 1 / 5 := by
    dsimp [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; push_cast
    nlinarith [Real.pi_lt_four]
  have harg1 : ((m + 1 : ℕ) : ℝ) * Real.pi / (((3 * m + 2 : ℕ) : ℝ) + 2) = Real.pi / 3 - δ := by
    dsimp [δ]; push_cast; have hne : (3 : ℝ) * (m : ℝ) + 4 ≠ 0 := by positivity
    field_simp [hne]; ring
  have harg2 :
      ((m + 2 : ℕ) : ℝ) * Real.pi / (((3 * m + 2 : ℕ) : ℝ) + 2) = Real.pi / 3 + 2 * δ := by
    dsimp [δ]; push_cast; have hne : (3 : ℝ) * (m : ℝ) + 4 ≠ 0 := by positivity
    field_simp [hne]; ring
  let c := Real.cos δ
  let s := Real.sin δ
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_gt_three])
  have hs_lt : s < 1 / 5 := lt_trans (Real.sin_lt hδ_pos) hδ_lt
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq δ
  have hc_pos : 0 < c :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hc_gt : 4 / 5 < c := by nlinarith
  let A := 4 * Real.cos (Real.pi / 3 - δ) ^ 2 - 1
  let B := 4 * Real.cos (Real.pi / 3 + 2 * δ) ^ 2 - 1
  have hA_eq : A = 2 * s ^ 2 + 2 * Real.sqrt 3 * c * s :=
    four_mul_cos_pi_div_three_sub_sq_sub_one δ
  have hB_eq : B = 8 * s ^ 2 * (1 - s ^ 2) - 4 * Real.sqrt 3 * c * s * (1 - 2 * s ^ 2) :=
    four_mul_cos_pi_div_three_add_two_mul_sq_sub_one δ
  have hAB : A + B = 2 * s * (s * (5 - 4 * s ^ 2) - Real.sqrt 3 * c * (1 - 4 * s ^ 2)) := by
    rw [hA_eq, hB_eq]; ring
  have hA_pos : 0 < A := by rw [hA_eq]; positivity
  have hAB_neg : A + B < 0 := by
    rw [hAB]
    have h14s : 21 / 25 < 1 - 4 * s ^ 2 := by nlinarith
    have h3c : 17 / 10 * (4 / 5) < Real.sqrt 3 * c := by nlinarith [sqrt_three_bounds.1]
    have h54s : s * (5 - 4 * s ^ 2) < 1 := by
      have : 0 < s ^ 2 := by positivity
      nlinarith
    have hinner : s * (5 - 4 * s ^ 2) - Real.sqrt 3 * c * (1 - 4 * s ^ 2) < 0 := by nlinarith
    nlinarith
  have hB_neg : B < 0 := by linarith
  have hB_gt : -1 < B := by
    dsimp [B]
    have hc2_pos : 0 < Real.cos (Real.pi / 3 + 2 * δ) := by
      rw [← harg2]; exact cos_rootAngle_pos (by omega) (by omega)
    nlinarith
  refine ⟨?_, ?_⟩
  · unfold denomDist
    rw [harg1, harg2,
      abs_of_pos (show 0 < Real.cos (Real.pi / 3 - δ) ^ 2 - 1 / 4 by linarith),
      abs_of_neg (show Real.cos (Real.pi / 3 + 2 * δ) ^ 2 - 1 / 4 < 0 by linarith)]
    linarith
  · unfold relPolyTwoRoot
    rw [harg1, harg2]
    change |1 + 1 / B| < |1 + 1 / A|
    rw [abs_of_neg (one_add_one_div_neg hB_gt hB_neg), abs_of_pos (by positivity)]
    have hdiv : 1 / (-B) < 1 / A := by
      rw [div_lt_div_iff₀ (by linarith) hA_pos]; linarith
    have hinvB : -(1 + 1 / B) = 1 / (-B) - 1 := by
      have hB_ne : B ≠ 0 := ne_of_lt hB_neg
      field_simp [hB_ne]; ring
    linarith

private theorem poly_sign_small {c s : ℝ} (hs1 : 47 / 500 < s) (hs2 : s < 21 / 100)
    (hc1 : 0 < c) (hc2 : c ≤ 1) :
    Real.sqrt 3 * c * (1 - 12 * s ^ 2) - s * (19 - 84 * s ^ 2 + 64 * s ^ 4) < 0 := by
  have h12 : 0 < 1 - 12 * s ^ 2 := by nlinarith
  have hleft : Real.sqrt 3 * c * (1 - 12 * s ^ 2) < (7 / 4) * (1 - 12 * s ^ 2) := by
    have : Real.sqrt 3 * c < 7 / 4 := by nlinarith [sqrt_three_bounds.2]
    nlinarith
  have h21 : 0 < 21 * s ^ 2 * (1 - 4 * s) := by
    have : 0 < 1 - 4 * s := by linarith
    positivity
  have h64 : 0 < 64 * s ^ 5 := by positivity
  linarith

private theorem poly_sign_large {c s : ℝ} (hs1 : 0 < s) (hs2 : s < 3 / 40)
    (hc : 39 / 40 < c) :
    0 < Real.sqrt 3 * c * (1 - 12 * s ^ 2) - s * (19 - 84 * s ^ 2 + 64 * s ^ 4) := by
  have h12 : 373 / 400 < 1 - 12 * s ^ 2 := by nlinarith
  have h3c : (17 / 10) * (39 / 40) < Real.sqrt 3 * c := by nlinarith [sqrt_three_bounds.1]
  have hleft : (17 / 10) * (39 / 40) * (373 / 400) < Real.sqrt 3 * c * (1 - 12 * s ^ 2) := by
    nlinarith
  have h84 : 0 < 4 * s ^ 3 * (21 - 16 * s ^ 2) := by
    have : 0 < 21 - 16 * s ^ 2 := by nlinarith
    positivity
  linarith

private theorem sin_gt_47_div_500 {δ : ℝ} (h1 : 3.1415 / 33 < δ) (h2 : δ < 21 / 100) :
    47 / 500 < Real.sin δ := by
  have hpos : 0 < δ := by linarith
  have hcube : δ - δ ^ 3 / 6 < Real.sin δ := Real.sin_gt_sub_cube hpos
  by_cases h10 : δ < 1 / 10
  · have hsq : δ ^ 2 < (1 / 10) ^ 2 := by nlinarith
    have hcb : δ ^ 3 < (1 / 10) ^ 3 := by nlinarith
    linarith
  · have hsq : δ ^ 2 < (21 / 100) ^ 2 := by nlinarith
    have hcb : δ ^ 3 < (21 / 100) ^ 3 := by nlinarith
    linarith

private theorem boundary_compare_mod_three_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    denomDist (3 * m) (m + 1) < denomDist (3 * m) m ∧
      (m ≤ 3 → |relPolyTwoRoot (3 * m) (m + 1)| < |relPolyTwoRoot (3 * m) m|) ∧
      (4 ≤ m → |relPolyTwoRoot (3 * m) m| < |relPolyTwoRoot (3 * m) (m + 1)|) := by
  let δ : ℝ := Real.pi / (3 * ((3 * m + 2 : ℕ) : ℝ))
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt : δ < 21 / 100 := by
    dsimp [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; push_cast
    nlinarith [Real.pi_lt_d2]
  have harg1 : (m : ℝ) * Real.pi / (((3 * m : ℕ) : ℝ) + 2) = Real.pi / 3 - 2 * δ := by
    dsimp [δ]; push_cast; have hne : (3 : ℝ) * (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hne]; ring
  have harg2 : ((m + 1 : ℕ) : ℝ) * Real.pi / (((3 * m : ℕ) : ℝ) + 2) = Real.pi / 3 + δ := by
    dsimp [δ]; push_cast; have hne : (3 : ℝ) * (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hne]; ring
  let c := Real.cos δ
  let s := Real.sin δ
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_gt_three])
  have hs_lt : s < 21 / 100 := lt_trans (Real.sin_lt hδ_pos) hδ_lt
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq δ
  have hc_pos : 0 < c :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hc_le : c ≤ 1 := Real.cos_le_one δ
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let A := 4 * Real.cos (Real.pi / 3 - 2 * δ) ^ 2 - 1
  let B := 4 * Real.cos (Real.pi / 3 + δ) ^ 2 - 1
  have hA_eq : A = 8 * s ^ 2 * (1 - s ^ 2) + 4 * Real.sqrt 3 * c * s * (1 - 2 * s ^ 2) :=
    four_mul_cos_pi_div_three_sub_two_mul_sq_sub_one δ
  have hB_eq : B = 2 * s ^ 2 - 2 * Real.sqrt 3 * c * s :=
    four_mul_cos_pi_div_three_add_sq_sub_one δ
  have hAB : A + B = 2 * s * (s * (5 - 4 * s ^ 2) + Real.sqrt 3 * c * (1 - 4 * s ^ 2)) := by
    rw [hA_eq, hB_eq]; ring
  have hAB_pos : 0 < A + B := by
    rw [hAB]
    have : 0 < 1 - 4 * s ^ 2 := by nlinarith
    have : 0 < 5 - 4 * s ^ 2 := by nlinarith
    have : 0 < Real.sqrt 3 := by linarith [sqrt_three_bounds.1]
    positivity
  have hB_neg : B < 0 := by
    rw [hB_eq]
    have hc_gt : 9 / 10 < c := by nlinarith
    have : s < Real.sqrt 3 * c := by nlinarith [sqrt_three_bounds.1]
    nlinarith
  have hB_ge : -1 ≤ B := by dsimp [B]; nlinarith [sq_nonneg (Real.cos (Real.pi / 3 + δ))]
  have hA_pos : 0 < A := by linarith
  have h3c2 : (Real.sqrt 3 * c) ^ 2 = 3 * (1 - s ^ 2) := by
    linear_combination c ^ 2 * h3 + 3 * hcs
  have hpoly :
      A + B + 2 * A * B =
        2 * s * (Real.sqrt 3 * c * (1 - 12 * s ^ 2) - s * (19 - 84 * s ^ 2 + 64 * s ^ 4)) := by
    rw [hA_eq, hB_eq]
    linear_combination (-16 * s ^ 2 * (1 - 2 * s ^ 2)) * h3c2
  have hdiff :
      |relPolyTwoRoot (3 * m) (m + 1)| - |relPolyTwoRoot (3 * m) m| =
        (A + B + 2 * A * B) / (-A * B) := by
    unfold relPolyTwoRoot
    rw [harg1, harg2]
    change |1 + 1 / B| - |1 + 1 / A| = (A + B + 2 * A * B) / (-A * B)
    rw [abs_of_nonpos (one_add_one_div_nonpos hB_ge hB_neg), abs_of_pos (by positivity)]
    have hA_ne : A ≠ 0 := ne_of_gt hA_pos
    have hB_ne : B ≠ 0 := ne_of_lt hB_neg
    field_simp [hA_ne, hB_ne]; ring
  have hAB_denom_pos : 0 < -A * B := mul_pos_of_neg_of_neg (by linarith) hB_neg
  refine ⟨?_, ?_, ?_⟩
  · unfold denomDist
    rw [harg1, harg2,
      abs_of_neg (show Real.cos (Real.pi / 3 + δ) ^ 2 - 1 / 4 < 0 by linarith),
      abs_of_pos (show 0 < Real.cos (Real.pi / 3 - 2 * δ) ^ 2 - 1 / 4 by linarith)]
    linarith
  · intro hm3
    have hm_le : (m : ℝ) ≤ 3 := by exact_mod_cast hm3
    have hδ_gt : 3.1415 / 33 < δ := by
      dsimp [δ]; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; push_cast
      nlinarith [Real.pi_gt_d4]
    have hs_gt : 47 / 500 < s := sin_gt_47_div_500 hδ_gt hδ_lt
    have hnum_neg : A + B + 2 * A * B < 0 := by
      rw [hpoly]
      exact mul_neg_of_pos_of_neg (by positivity) (poly_sign_small hs_gt hs_lt hc_pos hc_le)
    have hquot_neg : (A + B + 2 * A * B) / (-A * B) < 0 :=
      div_neg_of_neg_of_pos hnum_neg hAB_denom_pos
    linarith
  · intro hm4
    have hm_ge : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    have hδ_lt4 : δ < 3 / 40 := by
      dsimp [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; push_cast
      nlinarith [Real.pi_lt_d2]
    have hs_lt4 : s < 3 / 40 := lt_trans (Real.sin_lt hδ_pos) hδ_lt4
    have hc_gt4 : 39 / 40 < c := by nlinarith
    have hnum_pos : 0 < A + B + 2 * A * B := by
      rw [hpoly]
      exact mul_pos (by positivity) (poly_sign_large hs_pos hs_lt4 hc_gt4)
    have hquot_pos : 0 < (A + B + 2 * A * B) / (-A * B) :=
      div_pos hnum_pos hAB_denom_pos
    linarith

/-- For every $n \ge 2$ with $n \ne 4$, the index `remark4Index n` lies in
`Finset.Icc 1 ((n + 1) / 2)`, satisfies `3 * remark4Index n ≠ n + 2`, and minimizes
`denomDist n j` over all $j \in \{1, \dots, \lfloor (n+1)/2 \rfloor\}$ with $3j \ne n + 2$. -/
theorem denomDist_remark4Index_le {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≠ 4) :
    remark4Index n ∈ Finset.Icc 1 ((n + 1) / 2) ∧ 3 * remark4Index n ≠ n + 2 ∧
      ∀ j ∈ Finset.Icc 1 ((n + 1) / 2), 3 * j ≠ n + 2 →
        denomDist n (remark4Index n) ≤ denomDist n j := by
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
    have hm : 1 ≤ m := by omega
    have hr : remark4Index (3 * m) = m + 1 := by unfold remark4Index; split_ifs <;> omega
    rw [hr]
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, fun j hj h3j ↦ ?_⟩
    rw [Finset.mem_Icc] at hj
    rcases lt_or_gt_of_ne h3j with hlt | hgt
    · exact le_trans (le_of_lt (boundary_compare_mod_three_eq_zero hm).1)
        (left_side_mono hj.1 (by omega) (by omega)).1
    · exact (right_side_mono (by omega) (by omega) hj.2).1
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 1 := ⟨n / 3, by omega⟩
    have hm : 2 ≤ m := by omega
    have hr : remark4Index (3 * m + 1) = m + 2 := by unfold remark4Index; split_ifs; omega
    rw [hr]
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, fun j hj h3j ↦ ?_⟩
    rw [Finset.mem_Icc] at hj
    rcases lt_or_gt_of_ne h3j with hlt | hgt
    · exact le_trans (le_of_lt (boundary_compare_mod_three_eq_one (by omega)))
        (left_side_mono hj.1 (by omega) (by omega)).1
    · exact (right_side_mono (by omega) (by omega) hj.2).1
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 2 := ⟨n / 3, by omega⟩
    have hr : remark4Index (3 * m + 2) = m + 1 := by unfold remark4Index; split_ifs <;> omega
    rw [hr]
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, fun j hj h3j ↦ ?_⟩
    rw [Finset.mem_Icc] at hj
    rcases lt_or_gt_of_ne h3j with hlt | hgt
    · exact (left_side_mono hj.1 (by omega) (by omega)).1
    · have hm : 1 ≤ m := by omega
      exact le_trans (le_of_lt (boundary_compare_mod_three_eq_two hm).1)
        (right_side_mono (by omega) (by omega) hj.2).1

/-- Repaired extremal-modulus root theorem for $\mathrm{Rel}(2, n; p)$: for every $n \ge 2$,
`maxRootIndex n` lies in `Finset.Icc 1 ((n + 1) / 2)`, satisfies `3 * maxRootIndex n ≠ n + 2`,
and maximizes $|p_{n,j}|$ over all $j \in \{1, \dots, \lfloor (n+1)/2 \rfloor\}$ with
$3j \ne n + 2$. -/
theorem abs_relPolyTwoRoot_le_maxRootIndex {n : ℕ} (hn2 : 2 ≤ n) :
    maxRootIndex n ∈ Finset.Icc 1 ((n + 1) / 2) ∧ 3 * maxRootIndex n ≠ n + 2 ∧
      ∀ j ∈ Finset.Icc 1 ((n + 1) / 2), 3 * j ≠ n + 2 →
        |relPolyTwoRoot n j| ≤ |relPolyTwoRoot n (maxRootIndex n)| := by
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
    have hm1 : 1 ≤ m := by omega
    by_cases hm3 : m ≤ 3
    · have hmax : maxRootIndex (3 * m) = m := by unfold maxRootIndex; split_ifs <;> omega
      rw [hmax]
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, fun j hj h3j ↦ ?_⟩
      rw [Finset.mem_Icc] at hj
      rcases lt_or_gt_of_ne h3j with hlt | hgt
      · exact (left_side_mono hj.1 (by omega) (by omega)).2
      · exact le_trans (right_side_mono (by omega) (by omega) hj.2).2
          (le_of_lt ((boundary_compare_mod_three_eq_zero hm1).2.1 hm3))
    · have hm4 : 4 ≤ m := by omega
      have hmax : maxRootIndex (3 * m) = m + 1 := by unfold maxRootIndex; split_ifs <;> omega
      rw [hmax]
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, fun j hj h3j ↦ ?_⟩
      rw [Finset.mem_Icc] at hj
      rcases lt_or_gt_of_ne h3j with hlt | hgt
      · exact le_trans (left_side_mono hj.1 (by omega) (by omega)).2
          (le_of_lt ((boundary_compare_mod_three_eq_zero hm1).2.2 hm4))
      · exact (right_side_mono (by omega) (by omega) hj.2).2
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 1 := ⟨n / 3, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hmax : maxRootIndex (3 * m + 1) = m := by unfold maxRootIndex; split_ifs <;> omega
    rw [hmax]
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, fun j hj h3j ↦ ?_⟩
    rw [Finset.mem_Icc] at hj
    rcases lt_or_gt_of_ne h3j with hlt | hgt
    · exact (left_side_mono hj.1 (by omega) (by omega)).2
    · have hr4 : remark4Index (3 * m + 1) = m + 2 := by unfold remark4Index; split_ifs; omega
      have hgt_m : |relPolyTwoRoot (3 * m + 1) (m + 2)| < |relPolyTwoRoot (3 * m + 1) m| := by
        rw [← hr4]; exact relPolyTwoRoot_mod_three_eq_one_gt hm1
      exact le_trans (right_side_mono (by omega) (by omega) hj.2).2 (le_of_lt hgt_m)
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 2 := ⟨n / 3, by omega⟩
    have hmax : maxRootIndex (3 * m + 2) = m + 1 := by unfold maxRootIndex; split_ifs <;> omega
    rw [hmax]
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, fun j hj h3j ↦ ?_⟩
    rw [Finset.mem_Icc] at hj
    rcases lt_or_gt_of_ne h3j with hlt | hgt
    · exact (left_side_mono hj.1 (by omega) (by omega)).2
    · have hm1 : 1 ≤ m := by omega
      exact le_trans (right_side_mono (by omega) (by omega) hj.2).2
        (le_of_lt (boundary_compare_mod_three_eq_two hm1).2)

end Papers.arxiv_2208_14173
