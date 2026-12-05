module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dariusz Chruściński, Gen Kimura, Hiromichi
   Ohno, Tanmay Singal, "Bounding the Frobenius norm of a q-deformed commutator",
   arXiv:2202.11520, https://arxiv.org/abs/2202.11520, DOI:
   https://doi.org/10.1016/j.laa.2022.03.021. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2202_11520.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Papers.arxiv_2202_11520.GeneralBounds
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Non-Normal Counterexamples for the Frobenius Norm of a $q$-Deformed Commutator

Formalization of the non-normal counterexamples and parametric optimization in Section 2 of
Chruściński, Kimura, Ohno, and Singal, *Bounding the Frobenius norm of a
$q$-deformed commutator* (`arXiv:2202.11520`, `arxiv.tex`):

1. **Concrete $q = 2$ counterexample**: the $2 \times 2$ non-normal pair
   $(A, B) = \left(\begin{pmatrix} 2 & 8 \\ 0 & -1 \end{pmatrix},
   \begin{pmatrix} 2 & 0 \\ -8 & -1 \end{pmatrix}\right)$ satisfying $\|A\|_F^2 = \|B\|_F^2 = 69$
   and $\|[A, B]_2\|_F^2 = 23953 > 23805 = (1 + 2^2) \|A\|_F^2 \|B\|_F^2$.
2. **Parametric $2 \times 2$ family and ratio analysis**: the family $(A(q, t), B(q, t))$ with
   rational ratio $f_q(t)$, its limit $1 + q^2$ as $t \to \infty$, explicit derivative on
   $(-(q^2 + 1), \infty)$, global maximizer $t_{\max}(q)$ on $[0, \infty)$ for $q > 0$, $q \ne 1$,
   closed-form maximum value $\frac{1 - h(q) x(q)}{1 - x(q)} (1 + q^2) > 1 + q^2$, strict decrease
   on $[t_{\max}(q), \infty)$, and $f_q(t) > 1 + q^2$ for all $t \ge t_{\max}(q)$.
3. **Block-diagonal lifting to dimension $|\iota| \ge 2$**: existence of nonzero non-normal pairs
   $(A, B) \in M_\iota(\mathbb{C})^2$ strictly violating $(1 + q^2) \|A\|_F^2 \|B\|_F^2$ and strict
   lower bound $c(|\iota|) > 1 + q^2$ whenever $|\iota| \ge 2$, $q > 0$, and $q \ne 1$.

## Main declarations

- `counterexampleTwoA`, `counterexampleTwoB`, `not_isStarNormal_counterexampleTwoA`,
  `not_isStarNormal_counterexampleTwoB`, `frobenius_norm_sq_qCommutator_two_counterexampleTwo`,
  `one_add_two_sq_mul_lt_frobenius_norm_sq_qCommutator_two_counterexampleTwo`.
- `nonNormalFamilyA`, `nonNormalFamilyB`, `nonNormalRatio`, `tendsto_nonNormalRatio_atTop`,
  `nonNormalTMax`, `nonNormalX`, `nonNormalH`, `hasDerivAt_nonNormalRatio`,
  `hasDerivAt_nonNormalRatio_of_nonneg`, `nonNormalRatio_tMax`, `nonNormalRatio_le_tMax`,
  `nonNormalX_mem_Ioo`, `nonNormalH_mem_Ioo`, `one_lt_one_sub_nonNormalH_mul_div`,
  `one_add_sq_lt_nonNormalRatio_tMax`, `deriv_nonNormalRatio_neg`,
  `strictAntiOn_nonNormalRatio_Ici`, `one_add_sq_lt_nonNormalRatio_of_tMax_le`.
- `nonNormalRatio_tMax_le_qCommutatorOptimalBound`,
  `exists_ne_zero_one_add_sq_lt_frobenius_norm_sq_qCommutator`,
  `one_add_sq_lt_qCommutatorOptimalBound`.

## Source correspondence

- Concrete $q = 2$ non-normal counterexample (ll. 194, 293–303):
  `counterexampleTwoA`, `counterexampleTwoB`, `not_isStarNormal_counterexampleTwoA`,
  `not_isStarNormal_counterexampleTwoB`, `frobenius_norm_sq_qCommutator_two_counterexampleTwo`,
  `one_add_two_sq_mul_lt_frobenius_norm_sq_qCommutator_two_counterexampleTwo`.
- Parametric $2 \times 2$ non-normal family &  (ll. 303–335):
  `nonNormalFamilyA`, `nonNormalFamilyB`, `nonNormalRatio`, `tendsto_nonNormalRatio_atTop`,
  `nonNormalTMax`, `nonNormalX`, `nonNormalH`, `hasDerivAt_nonNormalRatio`,
  `hasDerivAt_nonNormalRatio_of_nonneg`, `nonNormalRatio_tMax`, `nonNormalRatio_le_tMax`,
  `nonNormalX_mem_Ioo`, `nonNormalH_mem_Ioo`, `one_lt_one_sub_nonNormalH_mul_div`,
  `one_add_sq_lt_nonNormalRatio_tMax`, `deriv_nonNormalRatio_neg`,
  `strictAntiOn_nonNormalRatio_Ici`, `one_add_sq_lt_nonNormalRatio_of_tMax_le`.
- Block-diagonal lifting & strict lower bounds for $|\iota| \ge 2$ (ll. 155–157, 194, 330–335):
  `nonNormalRatio_tMax_le_qCommutatorOptimalBound`,
  `exists_ne_zero_one_add_sq_lt_frobenius_norm_sq_qCommutator`,
  `one_add_sq_lt_qCommutatorOptimalBound`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_11520

open Matrix
open scoped ComplexConjugate Matrix

/-! ### 1. Concrete Non-Normal Counterexample at $q = 2$ and Parametric $2 \times 2$ Family -/

section CounterexampleTwo
open scoped Matrix.Norms.Frobenius

/-- Concrete $2 \times 2$ non-normal counterexample matrix
$A = \begin{pmatrix} 2 & 8 \\ 0 & -1 \end{pmatrix}$ at $q = 2$. -/
def counterexampleTwoA : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 8], ![0, -1]]

theorem counterexampleTwoA_def : counterexampleTwoA = Matrix.of ![![2, 8], ![0, -1]] := by rfl

/-- Concrete $2 \times 2$ non-normal counterexample matrix
$B = \begin{pmatrix} 2 & 0 \\ -8 & -1 \end{pmatrix}$ at $q = 2$. -/
def counterexampleTwoB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 0], ![-8, -1]]

theorem counterexampleTwoB_def : counterexampleTwoB = Matrix.of ![![2, 0], ![-8, -1]] := by rfl

/-- `counterexampleTwoA` is not normal. -/
theorem not_isStarNormal_counterexampleTwoA : ¬ IsStarNormal counterexampleTwoA := by
  intro h; have h00 := congr_fun₂ h.star_comm_self.eq 0 0
  simp only [star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    conjTranspose_apply, counterexampleTwoA_def, of_apply, cons_val_zero, cons_val_one] at h00
  norm_num at h00

/-- `counterexampleTwoB` is not normal. -/
theorem not_isStarNormal_counterexampleTwoB : ¬ IsStarNormal counterexampleTwoB := by
  intro h; have h00 := congr_fun₂ h.star_comm_self.eq 0 0
  simp only [star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    conjTranspose_apply, counterexampleTwoB_def, of_apply, cons_val_zero, cons_val_one] at h00
  norm_num at h00

/-- The squared Frobenius norm of `counterexampleTwoA` equals $69$. -/
@[simp] theorem frobenius_norm_sq_counterexampleTwoA : ‖counterexampleTwoA‖ ^ 2 = 69 := by
  rw [frobenius_norm_sq_eq_sum_normSq, counterexampleTwoA_def]
  simp only [Fin.sum_univ_two, Fin.isValue, of_apply, cons_val_zero, cons_val_one]; norm_num

/-- The squared Frobenius norm of `counterexampleTwoB` equals $69$. -/
@[simp] theorem frobenius_norm_sq_counterexampleTwoB : ‖counterexampleTwoB‖ ^ 2 = 69 := by
  rw [frobenius_norm_sq_eq_sum_normSq, counterexampleTwoB_def]
  simp only [Fin.sum_univ_two, Fin.isValue, of_apply, cons_val_zero, cons_val_one]; norm_num

/-- The squared Frobenius norm of `qCommutator 2 counterexampleTwoA counterexampleTwoB` equals
$23953$. -/
theorem frobenius_norm_sq_qCommutator_two_counterexampleTwo :
    ‖qCommutator 2 counterexampleTwoA counterexampleTwoB‖ ^ 2 = 23953 := by
  rw [frobenius_norm_sq_eq_sum_normSq]
  simp only [Fin.sum_univ_two, Fin.isValue, qCommutator_apply, Matrix.mul_apply,
    counterexampleTwoA_def, counterexampleTwoB_def, of_apply, cons_val_zero, cons_val_one]
  norm_num

/-- At $q = 2$, the normal bound product $(1 + 2^2) \|A\|_F^2 \|B\|_F^2$ on
`(counterexampleTwoA, counterexampleTwoB)` equals $23805$. -/
theorem one_add_two_sq_mul_frobenius_norm_sq_counterexampleTwo :
    (1 + (2 : ℝ) ^ 2) * ‖counterexampleTwoA‖ ^ 2 * ‖counterexampleTwoB‖ ^ 2 = 23805 := by
  rw [frobenius_norm_sq_counterexampleTwoA, frobenius_norm_sq_counterexampleTwoB]; norm_num

/-- At $q = 2$, `(counterexampleTwoA, counterexampleTwoB)` strictly violates the normal bound
$(1 + q^2) \|A\|_F^2 \|B\|_F^2$ ($23805 < 23953$). -/
theorem one_add_two_sq_mul_lt_frobenius_norm_sq_qCommutator_two_counterexampleTwo :
    (1 + (2 : ℝ) ^ 2) * ‖counterexampleTwoA‖ ^ 2 * ‖counterexampleTwoB‖ ^ 2 <
      ‖qCommutator 2 counterexampleTwoA counterexampleTwoB‖ ^ 2 := by
  rw [one_add_two_sq_mul_frobenius_norm_sq_counterexampleTwo,
    frobenius_norm_sq_qCommutator_two_counterexampleTwo]; norm_num

end CounterexampleTwo

section ParametricNonNormalFamily
open scoped Matrix.Norms.Frobenius

/-- Parametric $2 \times 2$ upper-triangular family
$A(q, t) = \begin{pmatrix} q & \sqrt{t} \\ 0 & -1 \end{pmatrix}$. -/
def nonNormalFamilyA (q t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(q : ℂ), (√t : ℂ)], ![0, -1]]

theorem nonNormalFamilyA_def (q t : ℝ) :
    nonNormalFamilyA q t = Matrix.of ![![(q : ℂ), (√t : ℂ)], ![0, -1]] := by rfl

/-- Parametric $2 \times 2$ lower-triangular family
$B(q, t) = \begin{pmatrix} q & 0 \\ -\sqrt{t} & -1 \end{pmatrix}$. -/
def nonNormalFamilyB (q t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(q : ℂ), 0], ![-(√t : ℂ), -1]]

theorem nonNormalFamilyB_def (q t : ℝ) :
    nonNormalFamilyB q t = Matrix.of ![![(q : ℂ), 0], ![-(√t : ℂ), -1]] := by rfl

/-- `nonNormalFamilyA q t` is nonzero for all $q, t \in \mathbb{R}$. -/
theorem nonNormalFamilyA_ne_zero (q t : ℝ) : nonNormalFamilyA q t ≠ 0 := by
  intro h; have h11 := congr_fun₂ h 1 1; simp [nonNormalFamilyA_def] at h11

/-- `nonNormalFamilyB q t` is nonzero for all $q, t \in \mathbb{R}$. -/
theorem nonNormalFamilyB_ne_zero (q t : ℝ) : nonNormalFamilyB q t ≠ 0 := by
  intro h; have h11 := congr_fun₂ h 1 1; simp [nonNormalFamilyB_def] at h11

/-- For $t > 0$, `nonNormalFamilyA q t` is not normal. -/
theorem not_isStarNormal_nonNormalFamilyA (q : ℝ) {t : ℝ} (ht : 0 < t) :
    ¬ IsStarNormal (nonNormalFamilyA q t) := by
  intro h
  have h00 := congr_arg Complex.re (congr_fun₂ h.star_comm_self.eq 0 0)
  simp only [star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    conjTranspose_apply, nonNormalFamilyA_def, of_apply, cons_val_zero, cons_val_one,
    Complex.star_def, Complex.conj_ofReal, Complex.add_re,
    ← Complex.ofReal_mul, Complex.ofReal_re, mul_zero, add_zero] at h00
  have hsq : √t * √t = t := Real.mul_self_sqrt ht.le
  linarith

/-- For $t > 0$, `nonNormalFamilyB q t` is not normal. -/
theorem not_isStarNormal_nonNormalFamilyB (q : ℝ) {t : ℝ} (ht : 0 < t) :
    ¬ IsStarNormal (nonNormalFamilyB q t) := by
  intro h
  have h00 := congr_arg Complex.re (congr_fun₂ h.star_comm_self.eq 0 0)
  simp only [star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    conjTranspose_apply, nonNormalFamilyB_def, of_apply, cons_val_zero, cons_val_one,
    Complex.star_def, map_neg, Complex.conj_ofReal, Complex.add_re,
    ← Complex.ofReal_mul, Complex.ofReal_re, zero_mul, add_zero, neg_mul_neg] at h00
  have hsq : √t * √t = t := Real.mul_self_sqrt ht.le
  linarith

/-- Unconditional entrywise formula for $[A(q, t), B(q, t)]_q$ in terms of $\sqrt{t}^2$ for all
$q, t \in \mathbb{R}$. -/
theorem qCommutator_nonNormalFamily_all (q t : ℝ) :
    qCommutator q (nonNormalFamilyA q t) (nonNormalFamilyB q t) =
      Matrix.of ![![((q ^ 2 * (1 - q) - √t ^ 2 : ℝ) : ℂ), (-((1 + q ^ 2) * √t : ℝ) : ℂ)],
        ![(((1 + q ^ 2) * √t : ℝ) : ℂ), ((q * √t ^ 2 + 1 - q : ℝ) : ℂ)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, qCommutator_apply, Matrix.mul_apply,
        Fin.sum_univ_two, nonNormalFamilyA_def, nonNormalFamilyB_def, of_apply, cons_val_zero,
        cons_val_one]
      push_cast
      ring

/-- For $t \ge 0$, $[A(q, t), B(q, t)]_q = \begin{pmatrix} q^2(1 - q) - t & -(1 + q^2)\sqrt{t} \\
(1 + q^2)\sqrt{t} & q t + 1 - q \end{pmatrix}$. -/
theorem qCommutator_nonNormalFamily (q : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    qCommutator q (nonNormalFamilyA q t) (nonNormalFamilyB q t) =
      Matrix.of ![![((q ^ 2 * (1 - q) - t : ℝ) : ℂ), (-((1 + q ^ 2) * √t : ℝ) : ℂ)],
        ![(((1 + q ^ 2) * √t : ℝ) : ℂ), ((q * t + 1 - q : ℝ) : ℂ)]] := by
  rw [qCommutator_nonNormalFamily_all, Real.sq_sqrt ht]

/-- For $t \ge 0$, $\|A(q, t)\|_F^2 = t + q^2 + 1$. -/
theorem frobenius_norm_sq_nonNormalFamilyA (q : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖nonNormalFamilyA q t‖ ^ 2 = t + q ^ 2 + 1 := by
  rw [frobenius_norm_sq_eq_sum_normSq, nonNormalFamilyA_def]
  simp only [Fin.sum_univ_two, Fin.isValue, of_apply, cons_val_zero, cons_val_one,
    Complex.normSq_neg, Complex.normSq_one, Complex.normSq_ofReal, map_zero]
  have hsq : √t * √t = t := Real.mul_self_sqrt ht
  rw [hsq]
  ring

/-- For $t \ge 0$, $\|B(q, t)\|_F^2 = t + q^2 + 1$. -/
theorem frobenius_norm_sq_nonNormalFamilyB (q : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖nonNormalFamilyB q t‖ ^ 2 = t + q ^ 2 + 1 := by
  rw [frobenius_norm_sq_eq_sum_normSq, nonNormalFamilyB_def]
  simp only [Fin.sum_univ_two, Fin.isValue, of_apply, cons_val_zero, cons_val_one,
    Complex.normSq_neg, Complex.normSq_one, Complex.normSq_ofReal, map_zero]
  have hsq : √t * √t = t := Real.mul_self_sqrt ht
  rw [hsq]
  ring

/-- For $t \ge 0$, $\|[A(q, t), B(q, t)]_q\|_F^2 =
t^2 (1 + q^2) + 2 t (1 + q)(1 + q^3) + (1 - q)^2 (1 + q^4)$. -/
theorem frobenius_norm_sq_qCommutator_nonNormalFamily (q : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖qCommutator q (nonNormalFamilyA q t) (nonNormalFamilyB q t)‖ ^ 2 =
      t ^ 2 * (1 + q ^ 2) + 2 * t * (1 + q) * (1 + q ^ 3) + (1 - q) ^ 2 * (1 + q ^ 4) := by
  rw [qCommutator_nonNormalFamily q ht, frobenius_norm_sq_eq_sum_normSq]
  simp only [Fin.sum_univ_two, Fin.isValue, of_apply, cons_val_zero, cons_val_one,
    Complex.normSq_neg, Complex.normSq_ofReal]
  have hsq : √t * √t = t := Real.mul_self_sqrt ht
  calc
    (q ^ 2 * (1 - q) - t) * (q ^ 2 * (1 - q) - t) +
        (1 + q ^ 2) * √t * ((1 + q ^ 2) * √t) +
        ((1 + q ^ 2) * √t * ((1 + q ^ 2) * √t) +
          (q * t + 1 - q) * (q * t + 1 - q))
      = (q ^ 2 * (1 - q) - t) ^ 2 + 2 * (1 + q ^ 2) ^ 2 * (√t * √t) + (q * t + 1 - q) ^ 2 := by
        ring
    _ = t ^ 2 * (1 + q ^ 2) + 2 * t * (1 + q) * (1 + q ^ 3) + (1 - q) ^ 2 * (1 + q ^ 4) := by
        rw [hsq]; ring

end ParametricNonNormalFamily

/-! ### 2. Ratio Function $f_q(t)$, Global Maximizer, and Monotonicity -/

section NonNormalRatioAnalysis
open scoped Matrix.Norms.Frobenius

/-- Rational ratio function
$f_q(t) = \frac{t^2 (1 + q^2) + 2 t (1 + q)(1 + q^3) + (1 - q)^2 (1 + q^4)}{(t + q^2 + 1)^2}$. -/
def nonNormalRatio (q t : ℝ) : ℝ :=
  (t ^ 2 * (1 + q ^ 2) + 2 * t * (1 + q) * (1 + q ^ 3) + (1 - q) ^ 2 * (1 + q ^ 4)) /
    (t + q ^ 2 + 1) ^ 2

theorem nonNormalRatio_def (q t : ℝ) :
    nonNormalRatio q t =
      (t ^ 2 * (1 + q ^ 2) + 2 * t * (1 + q) * (1 + q ^ 3) + (1 - q) ^ 2 * (1 + q ^ 4)) /
        (t + q ^ 2 + 1) ^ 2 := by rfl

/-- For $t \ge 0$, the Frobenius $q$-commutator ratio of $(A(q, t), B(q, t))$ equals
`nonNormalRatio q t`. -/
theorem frobenius_norm_sq_qCommutator_div_eq_nonNormalRatio (q : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖qCommutator q (nonNormalFamilyA q t) (nonNormalFamilyB q t)‖ ^ 2 /
        (‖nonNormalFamilyA q t‖ ^ 2 * ‖nonNormalFamilyB q t‖ ^ 2) =
      nonNormalRatio q t := by
  rw [frobenius_norm_sq_qCommutator_nonNormalFamily q ht, frobenius_norm_sq_nonNormalFamilyA q ht,
    frobenius_norm_sq_nonNormalFamilyB q ht, nonNormalRatio_def, sq (t + q ^ 2 + 1)]

/-- As $t \to \infty$, `nonNormalRatio q t` converges to $1 + q^2$. -/
theorem tendsto_nonNormalRatio_atTop (q : ℝ) :
    Filter.Tendsto (nonNormalRatio q) Filter.atTop (nhds (1 + q ^ 2)) := by
  let b₁ : ℝ := 2 * (1 + q) * (1 + q ^ 3) - 2 * (1 + q ^ 2) ^ 2
  let b₀ : ℝ := (1 + q ^ 2) ^ 3 - 2 * (1 + q) * (1 + q ^ 3) * (1 + q ^ 2) +
    (1 - q) ^ 2 * (1 + q ^ 4)
  let g : ℝ → ℝ := fun t ↦
    (1 + q ^ 2) + b₁ * (t + q ^ 2 + 1)⁻¹ + b₀ * ((t + q ^ 2 + 1)⁻¹ * (t + q ^ 2 + 1)⁻¹)
  have heq : g =ᶠ[Filter.atTop] nonNormalRatio q := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    have hpos : t + q ^ 2 + 1 ≠ 0 := by positivity
    simp only [g, nonNormalRatio_def, b₁, b₀]
    field_simp [hpos]
    ring
  refine Filter.Tendsto.congr' heq ?_
  have hu : Filter.Tendsto (fun t : ℝ ↦ (t + (q ^ 2 + 1))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right Filter.atTop (q ^ 2 + 1)
      Filter.tendsto_id)
  have hu' : Filter.Tendsto (fun t : ℝ ↦ (t + q ^ 2 + 1)⁻¹) Filter.atTop (nhds 0) := by
    simpa only [add_assoc] using hu
  have hlim : Filter.Tendsto g Filter.atTop
      (nhds ((1 + q ^ 2) + b₁ * 0 + b₀ * (0 * 0))) :=
    (tendsto_const_nhds.add (hu'.const_mul b₁)).add ((hu'.mul hu').const_mul b₀)
  simpa using hlim

/-- Rational expression $t_{\max}(q) = \frac{3 q^4 + 2 q^2 + 3}{(1 - q)^2}$, giving the unique
positive critical point of `nonNormalRatio q` when $q \ne 1$. -/
def nonNormalTMax (q : ℝ) : ℝ := (3 * q ^ 4 + 2 * q ^ 2 + 3) / (1 - q) ^ 2

theorem nonNormalTMax_def (q : ℝ) :
    nonNormalTMax q = (3 * q ^ 4 + 2 * q ^ 2 + 3) / (1 - q) ^ 2 := by rfl

/-- Auxiliary rational quantity $x(q) = \frac{q (1 - q)^2}{2 (1 + q^4)}$. -/
def nonNormalX (q : ℝ) : ℝ := q * (1 - q) ^ 2 / (2 * (1 + q ^ 4))

theorem nonNormalX_def (q : ℝ) : nonNormalX q = q * (1 - q) ^ 2 / (2 * (1 + q ^ 4)) := by rfl

/-- Auxiliary rational quantity $h(q) = \frac{(1 + q)^2}{2 (1 + q^2)}$. -/
def nonNormalH (q : ℝ) : ℝ := (1 + q) ^ 2 / (2 * (1 + q ^ 2))

theorem nonNormalH_def (q : ℝ) : nonNormalH q = (1 + q) ^ 2 / (2 * (1 + q ^ 2)) := by rfl

/-- For $q \ne 1$, `nonNormalTMax q` is strictly positive. -/
theorem nonNormalTMax_pos {q : ℝ} (hq1 : q ≠ 1) : 0 < nonNormalTMax q := by
  rw [nonNormalTMax_def]; have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm; positivity

/-- Explicit derivative of `nonNormalRatio q` at any $t > -(q^2 + 1)$ for $q \ne 1$:
$f_q'(t) = \frac{-2 q (1 - q)^2 (t + q^2 + 1)(t - t_{\max}(q))}{((t + q^2 + 1)^2)^2}$. -/
theorem hasDerivAt_nonNormalRatio {q : ℝ} (hq1 : q ≠ 1) {t : ℝ} (ht : -(q ^ 2 + 1) < t) :
    HasDerivAt (nonNormalRatio q)
      ((-2 * q * (1 - q) ^ 2 * (t + q ^ 2 + 1) * (t - nonNormalTMax q)) /
        ((t + q ^ 2 + 1) ^ 2) ^ 2) t := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hden : (t + q ^ 2 + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have hnum : HasDerivAt
      (fun s : ℝ ↦ s ^ 2 * (1 + q ^ 2) + 2 * s * (1 + q) * (1 + q ^ 3) + (1 - q) ^ 2 * (1 + q ^ 4))
      (2 * t * (1 + q ^ 2) + 2 * (1 + q) * (1 + q ^ 3)) t := by
    have hs2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * (1 + q ^ 2)) (2 * t * (1 + q ^ 2)) t := by
      simpa [Nat.cast_ofNat, pow_one] using (hasDerivAt_pow 2 t).mul_const (1 + q ^ 2)
    have hs1 : HasDerivAt (fun s : ℝ ↦ 2 * s * (1 + q) * (1 + q ^ 3))
        (2 * (1 + q) * (1 + q ^ 3)) t := by
      have hlin : (fun s : ℝ ↦ 2 * s * (1 + q) * (1 + q ^ 3)) =
          fun s : ℝ ↦ s * (2 * (1 + q) * (1 + q ^ 3)) := by ext s; ring
      rw [hlin]
      simpa using (hasDerivAt_id t).mul_const (2 * (1 + q) * (1 + q ^ 3))
    have hc := hasDerivAt_const t ((1 - q) ^ 2 * (1 + q ^ 4))
    simpa [add_zero] using (hs2.fun_add hs1).fun_add hc
  have hdenom : HasDerivAt (fun s : ℝ ↦ (s + q ^ 2 + 1) ^ 2) (2 * (t + q ^ 2 + 1)) t := by
    have hshift : HasDerivAt (fun s : ℝ ↦ s + q ^ 2 + 1) 1 t := by
      simpa [add_zero] using ((hasDerivAt_id t).add_const (q ^ 2)).add_const 1
    simpa [Nat.cast_ofNat, pow_one, mul_one] using hshift.fun_pow 2
  have hquot := hnum.fun_div hdenom hden
  have hmatch :
      ((2 * t * (1 + q ^ 2) + 2 * (1 + q) * (1 + q ^ 3)) * (t + q ^ 2 + 1) ^ 2 -
          (t ^ 2 * (1 + q ^ 2) + 2 * t * (1 + q) * (1 + q ^ 3) + (1 - q) ^ 2 * (1 + q ^ 4)) *
            (2 * (t + q ^ 2 + 1))) /
        ((t + q ^ 2 + 1) ^ 2) ^ 2 =
      (-2 * q * (1 - q) ^ 2 * (t + q ^ 2 + 1) * (t - nonNormalTMax q)) /
        ((t + q ^ 2 + 1) ^ 2) ^ 2 := by
    rw [nonNormalTMax_def]
    field_simp [hden, h1q]
    ring
  have hfun : nonNormalRatio q = fun s : ℝ ↦
      (s ^ 2 * (1 + q ^ 2) + 2 * s * (1 + q) * (1 + q ^ 3) + (1 - q) ^ 2 * (1 + q ^ 4)) /
        (s + q ^ 2 + 1) ^ 2 := by
    ext s
    rw [nonNormalRatio_def]
  rw [hfun, ← hmatch]
  exact hquot

/-- Specialization of `hasDerivAt_nonNormalRatio` to $t \ge 0$. -/
theorem hasDerivAt_nonNormalRatio_of_nonneg {q : ℝ} (hq1 : q ≠ 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (nonNormalRatio q)
      ((-2 * q * (1 - q) ^ 2 * (t + q ^ 2 + 1) * (t - nonNormalTMax q)) /
        ((t + q ^ 2 + 1) ^ 2) ^ 2) t :=
  hasDerivAt_nonNormalRatio hq1 (by nlinarith)

/-- Exact closed-form evaluation of `nonNormalRatio q` at `nonNormalTMax q` for $q \ne 1$:
$f_q(t_{\max}(q)) = \frac{1 - h(q) x(q)}{1 - x(q)} (1 + q^2)$. -/
theorem nonNormalRatio_tMax {q : ℝ} (hq1 : q ≠ 1) :
    nonNormalRatio q (nonNormalTMax q) =
      (1 - nonNormalH q * nonNormalX q) / (1 - nonNormalX q) * (1 + q ^ 2) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hden_x : 2 * (1 + q ^ 4) - q * (1 - q) ^ 2 ≠ 0 := by
    have hpos : 0 < 2 * (1 + q ^ 4) - q * (1 - q) ^ 2 := by
      nlinarith [sq_nonneg (q ^ 2 - q / 2), sq_nonneg (q - 1 / 2), sq_nonneg (q ^ 2)]
    exact hpos.ne'
  have hden_t : nonNormalTMax q + q ^ 2 + 1 ≠ 0 := by
    linarith [nonNormalTMax_pos hq1, sq_nonneg q]
  rw [nonNormalRatio_def, nonNormalTMax_def, nonNormalH_def, nonNormalX_def]
  have h2q2 : 2 * (1 + q ^ 2) ≠ 0 := by positivity
  have h2q4 : 2 * (1 + q ^ 4) ≠ 0 := by positivity
  have hsum : (3 * q ^ 4 + 2 * q ^ 2 + 3) / (1 - q) ^ 2 + q ^ 2 + 1 ≠ 0 := hden_t
  field_simp [h1q, h2q2, h2q4, hsum, hden_x]
  ring

private lemma nonNormalRatio_tMax_sub_eq {q : ℝ} (hq1 : q ≠ 1) {t : ℝ}
    (ht : t + q ^ 2 + 1 ≠ 0) :
    nonNormalRatio q (nonNormalTMax q) - nonNormalRatio q t =
      q * (1 - q) ^ 2 * (t - nonNormalTMax q) ^ 2 /
        ((nonNormalTMax q + q ^ 2 + 1) * (t + q ^ 2 + 1) ^ 2) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hmax : nonNormalTMax q + q ^ 2 + 1 ≠ 0 := by
    linarith [nonNormalTMax_pos hq1, sq_nonneg q]
  rw [nonNormalRatio_def, nonNormalRatio_def, nonNormalTMax_def]
  have hmax' : (3 * q ^ 4 + 2 * q ^ 2 + 3) / (1 - q) ^ 2 + q ^ 2 + 1 ≠ 0 := hmax
  field_simp [h1q, ht, hmax']
  ring

/-- Global maximization of `nonNormalRatio q` on $[0, \infty)$ for $q > 0$, $q \ne 1$:
$f_q(t) \le f_q(t_{\max}(q))$ for all $t \ge 0$. -/
theorem nonNormalRatio_le_tMax {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {t : ℝ} (ht : 0 ≤ t) :
    nonNormalRatio q t ≤ nonNormalRatio q (nonNormalTMax q) := by
  have ht_pos : 0 < t + q ^ 2 + 1 := by positivity
  have hmax_pos : 0 < nonNormalTMax q + q ^ 2 + 1 := by
    linarith [nonNormalTMax_pos hq1, sq_nonneg q]
  have hdiff := nonNormalRatio_tMax_sub_eq hq1 ht_pos.ne'
  have hnonneg : 0 ≤ q * (1 - q) ^ 2 * (t - nonNormalTMax q) ^ 2 /
      ((nonNormalTMax q + q ^ 2 + 1) * (t + q ^ 2 + 1) ^ 2) := by positivity
  linarith

/-- For $q > 0$ and $q \ne 1$, $0 < x(q) < 1$. -/
theorem nonNormalX_mem_Ioo {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    0 < nonNormalX q ∧ nonNormalX q < 1 := by
  rw [nonNormalX_def]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hden : 0 < 2 * (1 + q ^ 4) := by positivity
  refine ⟨by positivity, (div_lt_one hden).mpr ?_⟩
  nlinarith [sq_nonneg (q ^ 2 - q / 2), sq_nonneg (q - 1 / 2), sq_nonneg (q ^ 2)]

/-- For $q > 0$ and $q \ne 1$, $0 < h(q) < 1$. -/
theorem nonNormalH_mem_Ioo {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    0 < nonNormalH q ∧ nonNormalH q < 1 := by
  rw [nonNormalH_def]
  have h1q : 0 < (1 - q) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hq1.symm)
  have hden : 0 < 2 * (1 + q ^ 2) := by positivity
  refine ⟨by positivity, (div_lt_one hden).mpr ?_⟩
  linarith

/-- For $q > 0$ and $q \ne 1$, $\frac{1 - h(q) x(q)}{1 - x(q)} > 1$. -/
theorem one_lt_one_sub_nonNormalH_mul_div {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    1 < (1 - nonNormalH q * nonNormalX q) / (1 - nonNormalX q) := by
  obtain ⟨hx0, hx1⟩ := nonNormalX_mem_Ioo hq hq1
  obtain ⟨_, hh1⟩ := nonNormalH_mem_Ioo hq hq1
  rw [one_lt_div (sub_pos.mpr hx1)]
  nlinarith

/-- For $q > 0$ and $q \ne 1$, the maximum value $f_q(t_{\max}(q))$ strictly exceeds $1 + q^2$. -/
theorem one_add_sq_lt_nonNormalRatio_tMax {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    1 + q ^ 2 < nonNormalRatio q (nonNormalTMax q) := by
  rw [nonNormalRatio_tMax hq1]
  have h1 : 1 < (1 - nonNormalH q * nonNormalX q) / (1 - nonNormalX q) :=
    one_lt_one_sub_nonNormalH_mul_div hq hq1
  have hq2 : 0 < 1 + q ^ 2 := by positivity
  nlinarith

/-- For $q > 0$, $q \ne 1$, and $t > t_{\max}(q)$, `deriv (nonNormalRatio q) t < 0`. -/
theorem deriv_nonNormalRatio_neg {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {t : ℝ}
    (ht : nonNormalTMax q < t) : deriv (nonNormalRatio q) t < 0 := by
  have ht0 : 0 < t := (nonNormalTMax_pos hq1).trans ht
  rw [(hasDerivAt_nonNormalRatio_of_nonneg hq1 ht0.le).deriv]
  have h1q : 0 < (1 - q) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hq1.symm)
  have ht_sum : 0 < t + q ^ 2 + 1 := by positivity
  have ht_sub : 0 < t - nonNormalTMax q := sub_pos.mpr ht
  have hnum : -2 * q * (1 - q) ^ 2 * (t + q ^ 2 + 1) * (t - nonNormalTMax q) < 0 := by
    nlinarith [mul_pos (mul_pos hq h1q) (mul_pos ht_sum ht_sub)]
  exact div_neg_of_neg_of_pos hnum (by positivity)

/-- For $q > 0$ and $q \ne 1$, `nonNormalRatio q` is strictly decreasing on
$[t_{\max}(q), \infty)$. -/
theorem strictAntiOn_nonNormalRatio_Ici {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    StrictAntiOn (nonNormalRatio q) (Set.Ici (nonNormalTMax q)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) ?_ ?_
  · intro t ht
    have ht0 : 0 ≤ t := (nonNormalTMax_pos hq1).le.trans ht
    exact (hasDerivAt_nonNormalRatio_of_nonneg hq1 ht0).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact deriv_nonNormalRatio_neg hq hq1 ht

/-- For $q > 0$, $q \ne 1$, and all $t \ge t_{\max}(q)$, $f_q(t) > 1 + q^2$. -/
theorem one_add_sq_lt_nonNormalRatio_of_tMax_le {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {t : ℝ}
    (ht : nonNormalTMax q ≤ t) : 1 + q ^ 2 < nonNormalRatio q t := by
  by_contra hle
  push Not at hle
  have hanti := strictAntiOn_nonNormalRatio_Ici hq hq1
  have hlt1 : nonNormalRatio q (t + 1) < nonNormalRatio q t :=
    hanti ht (ht.trans (by linarith)) (by linarith)
  have hev : ∀ᶠ u in Filter.atTop, nonNormalRatio q u ≤ nonNormalRatio q (t + 1) := by
    filter_upwards [Filter.eventually_ge_atTop (t + 1)] with u hu
    exact hanti.antitoneOn (ht.trans (by linarith)) (ht.trans (by linarith)) hu
  have hlim : 1 + q ^ 2 ≤ nonNormalRatio q (t + 1) :=
    le_of_tendsto (tendsto_nonNormalRatio_atTop q) hev
  linarith

end NonNormalRatioAnalysis

/-! ### 3. Block-Diagonal Embedding and Strict Lower Bounds for $|\iota| \ge 2$ -/

section ArbitraryDimensionLifting
open scoped Matrix.Norms.Frobenius

private def liftFromFinTwo (m : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ :=
  fromBlocks M 0 0 0

private lemma liftFromFinTwo_ne_zero (m : ℕ) {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ≠ 0) :
    liftFromFinTwo m M ≠ 0 := by
  intro h0
  apply hM
  ext i j
  simpa [liftFromFinTwo] using congr_fun₂ h0 (Sum.inl i) (Sum.inl j)

private lemma frobenius_norm_sq_liftFromFinTwo (m : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖liftFromFinTwo m M‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_normSq, frobenius_norm_sq_eq_sum_normSq, Fintype.sum_sum_type]
  simp [liftFromFinTwo, Fintype.sum_sum_type]

private lemma qCommutator_liftFromFinTwo (m : ℕ) (q : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    qCommutator q (liftFromFinTwo m A) (liftFromFinTwo m B) =
      liftFromFinTwo m (qCommutator q A B) := by
  rw [qCommutator_def, qCommutator_def, sub_eq_add_neg, sub_eq_add_neg]
  simp [liftFromFinTwo, fromBlocks_multiply, fromBlocks_smul, fromBlocks_neg, fromBlocks_add]

/-- For any finite index type with $|\iota| \ge 2$ and any $q \ne 1$, the optimal Frobenius
$q$-commutator constant is bounded below by $f_q(t_{\max}(q))$. -/
theorem nonNormalRatio_tMax_le_qCommutatorOptimalBound {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {q : ℝ} (hq1 : q ≠ 1) :
    nonNormalRatio q (nonNormalTMax q) ≤ qCommutatorOptimalBound ι q := by
  let m : ℕ := Fintype.card ι - 2
  let e : Fin 2 ⊕ Fin m ≃ ι :=
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hcard))).trans (Fintype.equivFin ι).symm
  rw [← qCommutatorOptimalBound_congr_equiv e q]
  let t : ℝ := nonNormalTMax q
  have ht : 0 ≤ t := (nonNormalTMax_pos hq1).le
  let A' := liftFromFinTwo m (nonNormalFamilyA q t)
  let B' := liftFromFinTwo m (nonNormalFamilyB q t)
  have hA' : A' ≠ 0 := liftFromFinTwo_ne_zero m (nonNormalFamilyA_ne_zero q t)
  have hB' : B' ≠ 0 := liftFromFinTwo_ne_zero m (nonNormalFamilyB_ne_zero q t)
  have hle := le_qCommutatorOptimalBound_of_ne_zero q hA' hB'
  rwa [qCommutator_liftFromFinTwo, frobenius_norm_sq_liftFromFinTwo,
    frobenius_norm_sq_liftFromFinTwo, frobenius_norm_sq_liftFromFinTwo,
    frobenius_norm_sq_qCommutator_div_eq_nonNormalRatio q ht] at hle

/-- Whenever $|\iota| \ge 2$, $q > 0$, and $q \ne 1$, there exist nonzero non-normal matrices
$A, B \in M_\iota(\mathbb{C})$ strictly violating
$\|[A, B]_q\|_F^2 \le (1 + q^2) \|A\|_F^2 \|B\|_F^2$. -/
theorem exists_ne_zero_one_add_sq_lt_frobenius_norm_sq_qCommutator {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    ∃ A B : Matrix ι ι ℂ, A ≠ 0 ∧ B ≠ 0 ∧ ¬ IsStarNormal A ∧ ¬ IsStarNormal B ∧
      (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 < ‖qCommutator q A B‖ ^ 2 := by
  let m : ℕ := Fintype.card ι - 2
  let e : Fin 2 ⊕ Fin m ≃ ι :=
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hcard))).trans (Fintype.equivFin ι).symm
  let t : ℝ := nonNormalTMax q
  have ht : 0 ≤ t := (nonNormalTMax_pos hq1).le
  let A₀ := liftFromFinTwo m (nonNormalFamilyA q t)
  let B₀ := liftFromFinTwo m (nonNormalFamilyB q t)
  let A : Matrix ι ι ℂ := reindex e e A₀
  let B : Matrix ι ι ℂ := reindex e e B₀
  have hA : A ≠ 0 := by
    intro h0
    refine liftFromFinTwo_ne_zero m (nonNormalFamilyA_ne_zero q t) ?_
    ext x y
    simpa [A] using congr_fun₂ h0 (e x) (e y)
  have hB : B ≠ 0 := by
    intro h0
    refine liftFromFinTwo_ne_zero m (nonNormalFamilyB_ne_zero q t) ?_
    ext x y
    simpa [B] using congr_fun₂ h0 (e x) (e y)
  have hlt : (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 < ‖qCommutator q A B‖ ^ 2 := by
    have hcomm : ‖qCommutator q A B‖ ^ 2 =
        ‖qCommutator q (nonNormalFamilyA q t) (nonNormalFamilyB q t)‖ ^ 2 := by
      rw [← qCommutator_reindex, frobenius_norm_reindex, qCommutator_liftFromFinTwo,
        frobenius_norm_sq_liftFromFinTwo]
    have hnormA : ‖A‖ ^ 2 = ‖nonNormalFamilyA q t‖ ^ 2 := by
      rw [frobenius_norm_reindex, frobenius_norm_sq_liftFromFinTwo]
    have hnormB : ‖B‖ ^ 2 = ‖nonNormalFamilyB q t‖ ^ 2 := by
      rw [frobenius_norm_reindex, frobenius_norm_sq_liftFromFinTwo]
    rw [hcomm, hnormA, hnormB]
    have hden_pos : 0 < ‖nonNormalFamilyA q t‖ ^ 2 * ‖nonNormalFamilyB q t‖ ^ 2 :=
      mul_pos (pow_pos (norm_pos_iff.mpr (nonNormalFamilyA_ne_zero q t)) 2)
        (pow_pos (norm_pos_iff.mpr (nonNormalFamilyB_ne_zero q t)) 2)
    have hratio : 1 + q ^ 2 <
        ‖qCommutator q (nonNormalFamilyA q t) (nonNormalFamilyB q t)‖ ^ 2 /
          (‖nonNormalFamilyA q t‖ ^ 2 * ‖nonNormalFamilyB q t‖ ^ 2) := by
      rw [frobenius_norm_sq_qCommutator_div_eq_nonNormalRatio q ht]
      exact one_add_sq_lt_nonNormalRatio_tMax hq hq1
    linarith [(lt_div_iff₀ hden_pos).mp hratio]
  exact ⟨A, B, hA, hB,
    fun hAn ↦ (not_le_of_gt hlt)
      (frobenius_norm_sq_qCommutator_le_of_isStarNormal_or hq (Or.inl hAn)),
    fun hBn ↦ (not_le_of_gt hlt)
      (frobenius_norm_sq_qCommutator_le_of_isStarNormal_or hq (Or.inr hBn)),
    hlt⟩

/-- Whenever $|\iota| \ge 2$, $q > 0$, and $q \ne 1$, the optimal Frobenius $q$-commutator bound
strictly exceeds $1 + q^2$. -/
theorem one_add_sq_lt_qCommutatorOptimalBound {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    1 + q ^ 2 < qCommutatorOptimalBound ι q :=
  (one_add_sq_lt_nonNormalRatio_tMax hq hq1).trans_le
    (nonNormalRatio_tMax_le_qCommutatorOptimalBound hcard hq1)

end ArbitraryDimensionLifting

end Papers.arxiv_2202_11520
