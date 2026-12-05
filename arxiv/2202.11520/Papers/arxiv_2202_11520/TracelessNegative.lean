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

public import Papers.arxiv_2202_11520.TracelessDimTwo

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Negative-$q$ Traceless Diagonal Counterexamples and Conjecture 2

Formalization of the negative-$q$ traceless diagonal family $A = B = \mathrm{diag}[n - 1, -1,
\dots, -1]$, the root interval $[q_{\min}(n), q_{\max}(n)]$, and Conjecture 2 in Section 1
(ll. 198–206) and Section 3 (, ll. 459–515) of Chruściński, Kimura, Ohno, and
Singal, *Bounding the Frobenius norm of a $q$-deformed commutator* (`arXiv:2202.11520`,
`arxiv.tex`).

## Main declarations

- `tracelessDiagCounterexample`, `tracelessNegFactor`, `tracelessDiscFactor`, `tracelessQMin`,
  `tracelessQMax`, `frobenius_norm_sq_tracelessDiagCounterexample`,
  `frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_self`,
  `frobenius_norm_sq_qCommutator_div_tracelessDiagCounterexample_self`.
- `one_half_lt_tracelessNegFactor`, `tracelessQMin_lt_tracelessQMax`,
  `tracelessQMin_mul_tracelessQMax`, `tracelessQMax_lt_zero`,
  `tracelessQMin_tracelessQMax_quadratic`, `one_add_sq_le_tracelessNegFactor_mul_iff_mem_Icc`,
  `max_tracelessNegFactor_eq_of_mem_Icc`, `one_add_sq_lt_tracelessNegFactor_mul_iff_mem_Ioo`,
  `frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_gt_of_mem_Ioo`,
  `tracelessNegFactor_mul_eq_one_add_sq_at_tracelessQMin`,
  `tracelessNegFactor_mul_eq_one_add_sq_at_tracelessQMax`,
  `frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_eq_at_tracelessQMin`,
  `frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_eq_at_tracelessQMax`,
  `tracelessDiagCounterexample_four_endpoint_counterexample`.
- `NegTracelessQCommutatorConjectureAt`, `NegTracelessQCommutatorConjecture`,
  `negTracelessQCommutatorConjectureAt_two`, `negTracelessQCommutatorConjectureAt_three_iff`,
  `exists_trace_eq_zero_ne_zero_frobenius_norm_sq_eq_max`.

## Source correspondence

- ,  traceless diagonal family & $g(n)$ (ll. 202, 461–488,
  511): `tracelessDiagCounterexample`, `tracelessNegFactor`, `trace_tracelessDiagCounterexample`,
  `frobenius_norm_sq_tracelessDiagCounterexample`,
  `frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_self`,
  `tracelessDiagCounterexample_ne_zero`,
  `frobenius_norm_sq_qCommutator_div_tracelessDiagCounterexample_self`,
  `tracelessNegFactor_two`, `tracelessNegFactor_three`, `one_half_lt_tracelessNegFactor`.
-  roots $q_{\min}(n), q_{\max}(n)$ & violation interval (ll. 489–500,
  512–514): `tracelessDiscFactor`, `tracelessQMin`, `tracelessQMax`,
  `tracelessQMin_lt_tracelessQMax`, `tracelessQMin_mul_tracelessQMax`, `tracelessQMax_lt_zero`,
  `tracelessQMin_tracelessQMax_quadratic`, `one_add_sq_le_tracelessNegFactor_mul_iff_mem_Icc`,
  `max_tracelessNegFactor_eq_of_mem_Icc`, `one_add_sq_lt_tracelessNegFactor_mul_iff_mem_Ioo`,
  `frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_gt_of_mem_Ioo`,
  `tracelessNegFactor_mul_eq_one_add_sq_at_tracelessQMin`,
  `tracelessNegFactor_mul_eq_one_add_sq_at_tracelessQMax`,
  `frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_eq_at_tracelessQMin`,
  `frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_eq_at_tracelessQMax`,
  `tracelessDiagCounterexample_four_endpoint_counterexample`.
- ,  negative-$q$ conjecture & sharpness (ll. 198–206,
  503–515, 539): `NegTracelessQCommutatorConjectureAt`, `NegTracelessQCommutatorConjecture`,
  `negTracelessQCommutatorConjectureAt_two`, `negTracelessQCommutatorConjectureAt_three_iff`,
  `exists_trace_eq_zero_ne_zero_frobenius_norm_sq_eq_max`.

## Formalization Notes

- On `l. 499` (`arXiv:2202.11520`), $q_{\min}(n)$ and $q_{\max}(n)$ (Eqs. (25a)–(25b),
  ) are the roots of $g(n)(1 - q)^2 = 1 + q^2$, so for
  $A = B = \mathrm{diag}[n - 1, -1, \dots, -1]$ ($n \ge 4$), inequality (7) holds with equality
  at both endpoints $q = q_{\min}(n)$ and
  $q = q_{\max}(n)$
  (`frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_eq_at_tracelessQMin`,
  `frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_eq_at_tracelessQMax`,
  `tracelessDiagCounterexample_four_endpoint_counterexample`) and is strictly violated on the open
  interval $(q_{\min}(n), q_{\max}(n))$
  (`frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_gt_of_mem_Ioo`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_11520

open Matrix
open scoped ComplexConjugate InnerProductSpace Matrix

/-! ### 1. Negative-$q$ Traceless Diagonal Family and Violation Interval -/

section NegTracelessDiagonalFamily
open scoped Matrix.Norms.Frobenius

private lemma sum_fin_ite_val_zero {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : 1 ≤ n)
    (a b : α) : (∑ i : Fin n, if i.val = 0 then a else b) = a + (n - 1) • b := by
  let i₀ : Fin n := ⟨0, hn⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have herase : ∀ i ∈ Finset.univ.erase i₀, (if i.val = 0 then a else b) = b := fun i hi ↦ by
    simp [show i.val ≠ 0 from fun h0 ↦ Finset.ne_of_mem_erase hi (Fin.ext h0)]
  rw [Finset.sum_congr rfl herase, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]; simp [i₀]

/-- Traceless $n \times n$ complex diagonal matrix $\mathrm{diag}[n - 1, -1, \dots, -1]$. -/
def tracelessDiagCounterexample (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun i : Fin n ↦ if i.val = 0 then ((n : ℂ) - 1) else -1
theorem tracelessDiagCounterexample_def (n : ℕ) :
    tracelessDiagCounterexample n =
      diagonal fun i : Fin n ↦ if i.val = 0 then ((n : ℂ) - 1) else -1 := by rfl
@[simp, grind =] theorem tracelessDiagCounterexample_apply (n : ℕ) (i j : Fin n) :
    tracelessDiagCounterexample n i j =
      if i = j then (if i.val = 0 then ((n : ℂ) - 1) else -1) else 0 := by
  simp [tracelessDiagCounterexample_def, diagonal_apply]

/-- Rational expression $g(n) = \frac{n^2 - 3n + 3}{n(n - 1)}$ giving the normalized
self-$q$-commutator factor of `tracelessDiagCounterexample n` for $n \ge 2$. -/
def tracelessNegFactor (n : ℕ) : ℝ :=
  ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3) / ((n : ℝ) * ((n : ℝ) - 1))
theorem tracelessNegFactor_def (n : ℕ) :
    tracelessNegFactor n = ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3) / ((n : ℝ) * ((n : ℝ) - 1)) := by rfl

/-- Radical expression $k(n) = \sqrt{\frac{(n - 2)(n - 3)}{n(n - 1)}}$ entering `tracelessQMin` and
`tracelessQMax`. -/
def tracelessDiscFactor (n : ℕ) : ℝ :=
  √(((n : ℝ) - 2) * ((n : ℝ) - 3) / ((n : ℝ) * ((n : ℝ) - 1)))
theorem tracelessDiscFactor_def (n : ℕ) :
    tracelessDiscFactor n = √(((n : ℝ) - 2) * ((n : ℝ) - 3) / ((n : ℝ) * ((n : ℝ) - 1))) := by
  rfl

/-- Algebraic expression $q_{\min}(n)$ giving, for $n \ge 4$, the lower real root of
$1 + q^2 = g(n)(1 - q)^2$. -/
def tracelessQMin (n : ℕ) : ℝ :=
  (-(n : ℝ) ^ 2 * (tracelessDiscFactor n + 1) + (n : ℝ) * (tracelessDiscFactor n + 3) - 3) /
    (2 * (n : ℝ) - 3)
theorem tracelessQMin_def (n : ℕ) :
    tracelessQMin n =
      (-(n : ℝ) ^ 2 * (tracelessDiscFactor n + 1) + (n : ℝ) * (tracelessDiscFactor n + 3) - 3) /
        (2 * (n : ℝ) - 3) := by rfl

/-- Algebraic expression $q_{\max}(n)$ giving, for $n \ge 4$, the upper real root of
$1 + q^2 = g(n)(1 - q)^2$. -/
def tracelessQMax (n : ℕ) : ℝ :=
  ((n : ℝ) ^ 2 * (tracelessDiscFactor n - 1) - (n : ℝ) * (tracelessDiscFactor n - 3) - 3) /
    (2 * (n : ℝ) - 3)
theorem tracelessQMax_def (n : ℕ) :
    tracelessQMax n =
      ((n : ℝ) ^ 2 * (tracelessDiscFactor n - 1) - (n : ℝ) * (tracelessDiscFactor n - 3) - 3) /
        (2 * (n : ℝ) - 3) := by rfl

/-- `tracelessDiagCounterexample n` has trace `0` for every `n : ℕ`. -/
@[simp, grind =] theorem trace_tracelessDiagCounterexample (n : ℕ) :
    (tracelessDiagCounterexample n).trace = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tracelessDiagCounterexample_def]
  · rw [tracelessDiagCounterexample_def, trace_diagonal, sum_fin_ite_val_zero hn, nsmul_eq_mul,
      Nat.cast_sub hn]; simp

/-- For `1 ≤ n`, `‖tracelessDiagCounterexample n‖_F ^ 2 = n * (n - 1)`. -/
theorem frobenius_norm_sq_tracelessDiagCounterexample {n : ℕ} (hn : 1 ≤ n) :
    ‖tracelessDiagCounterexample n‖ ^ 2 = (n : ℝ) * ((n : ℝ) - 1) := by
  rw [tracelessDiagCounterexample_def, frobenius_norm_diagonal, EuclideanSpace.norm_sq_eq]
  have hcongr : (∑ i : Fin n, ‖(if i.val = 0 then ((n : ℂ) - 1) else -1)‖ ^ 2) =
      ∑ i : Fin n, if i.val = 0 then ((n : ℝ) - 1) ^ 2 else 1 :=
    Finset.sum_congr rfl fun i _ ↦ by
      split_ifs
      · rw [show ((n : ℂ) - 1) = ((((n : ℝ) - 1 : ℝ) : ℂ)) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · simp
  change (∑ i : Fin n, ‖(if i.val = 0 then ((n : ℂ) - 1) else -1)‖ ^ 2) = _
  rw [hcongr, sum_fin_ite_val_zero hn, nsmul_eq_mul, Nat.cast_sub hn]; ring

/-- For `1 ≤ n` and `q : ℝ`, the squared Frobenius norm of the self-$q$-commutator of
`tracelessDiagCounterexample n` equals `(1 - q) ^ 2 * n * (n - 1) * (n ^ 2 - 3 * n + 3)`. -/
theorem frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_self {n : ℕ} (hn : 1 ≤ n)
    (q : ℝ) :
    ‖qCommutator q (tracelessDiagCounterexample n) (tracelessDiagCounterexample n)‖ ^ 2 =
      (1 - q) ^ 2 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3) := by
  rw [qCommutator_self, norm_smul, mul_pow,
    show (1 - (q : ℂ)) = (((1 - q : ℝ) : ℂ)) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, tracelessDiagCounterexample_def,
    diagonal_mul_diagonal, frobenius_norm_diagonal, EuclideanSpace.norm_sq_eq]
  have hcongr : (∑ i : Fin n, ‖(if i.val = 0 then ((n : ℂ) - 1) else -1) *
        (if i.val = 0 then ((n : ℂ) - 1) else -1)‖ ^ 2) =
      ∑ i : Fin n, if i.val = 0 then ((n : ℝ) - 1) ^ 4 else 1 :=
    Finset.sum_congr rfl fun i _ ↦ by
      split_ifs
      · simp only [norm_mul, show ((n : ℂ) - 1) = ((((n : ℝ) - 1 : ℝ) : ℂ)) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs]
        calc (|(n : ℝ) - 1| * |(n : ℝ) - 1|) ^ 2 = (|(n : ℝ) - 1| ^ 2) ^ 2 := by ring
          _ = ((n : ℝ) - 1) ^ 4 := by rw [sq_abs]; ring
      · simp
  change (1 - q) ^ 2 * (∑ i : Fin n, ‖(if i.val = 0 then ((n : ℂ) - 1) else -1) *
    (if i.val = 0 then ((n : ℂ) - 1) else -1)‖ ^ 2) = _
  rw [hcongr, sum_fin_ite_val_zero hn, nsmul_eq_mul, Nat.cast_sub hn]; ring

/-- For `2 ≤ n`, `tracelessDiagCounterexample n` is nonzero. -/
theorem tracelessDiagCounterexample_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    tracelessDiagCounterexample n ≠ 0 := fun h0 ↦ by
  have hsq := frobenius_norm_sq_tracelessDiagCounterexample (by omega : 1 ≤ n)
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  have hn_real : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; nlinarith

/-- For `2 ≤ n` and `q : ℝ`, the normalized Frobenius $q$-commutator ratio of
`tracelessDiagCounterexample n` with itself equals `tracelessNegFactor n * (1 - q) ^ 2`. -/
theorem frobenius_norm_sq_qCommutator_div_tracelessDiagCounterexample_self
    {n : ℕ} (hn : 2 ≤ n) (q : ℝ) :
    ‖qCommutator q (tracelessDiagCounterexample n) (tracelessDiagCounterexample n)‖ ^ 2 /
        (‖tracelessDiagCounterexample n‖ ^ 2 * ‖tracelessDiagCounterexample n‖ ^ 2) =
      tracelessNegFactor n * (1 - q) ^ 2 := by
  have hn_real : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  rw [frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_self (by omega),
    frobenius_norm_sq_tracelessDiagCounterexample (by omega), tracelessNegFactor_def]
  field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]

private lemma frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_eq_mul
    {n : ℕ} (hn : 2 ≤ n) (q : ℝ) :
    ‖qCommutator q (tracelessDiagCounterexample n) (tracelessDiagCounterexample n)‖ ^ 2 =
      tracelessNegFactor n * (1 - q) ^ 2 * ‖tracelessDiagCounterexample n‖ ^ 2 *
        ‖tracelessDiagCounterexample n‖ ^ 2 := by
  have hpos : 0 < ‖tracelessDiagCounterexample n‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (tracelessDiagCounterexample_ne_zero hn)) 2
  have hdiv := frobenius_norm_sq_qCommutator_div_tracelessDiagCounterexample_self hn q
  rw [div_eq_iff (mul_pos hpos hpos).ne'] at hdiv; linarith

/-- At `n = 2`, `tracelessNegFactor 2 = 1 / 2`. -/
@[simp] theorem tracelessNegFactor_two : tracelessNegFactor 2 = 1 / 2 := by
  norm_num [tracelessNegFactor_def]
/-- At `n = 3`, `tracelessNegFactor 3 = 1 / 2`. -/
@[simp] theorem tracelessNegFactor_three : tracelessNegFactor 3 = 1 / 2 := by
  norm_num [tracelessNegFactor_def]

private lemma half_mul_one_sub_sq_le_one_add_sq (q : ℝ) : (1 - q) ^ 2 / 2 ≤ 1 + q ^ 2 := by
  nlinarith [sq_nonneg (1 + q)]

/-- For every `4 ≤ n`, `1 / 2 < tracelessNegFactor n`. -/
theorem one_half_lt_tracelessNegFactor {n : ℕ} (hn : 4 ≤ n) : 1 / 2 < tracelessNegFactor n := by
  have hn_real : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  rw [tracelessNegFactor_def, lt_div_iff₀ (by nlinarith)]; nlinarith [sq_nonneg ((n : ℝ) - 4)]

private lemma tracelessDiscFactor_pos {n : ℕ} (hn : 4 ≤ n) : 0 < tracelessDiscFactor n := by
  have hn_real : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  rw [tracelessDiscFactor_def]; exact Real.sqrt_pos.mpr (div_pos (by nlinarith) (by nlinarith))

private lemma sq_tracelessDiscFactor {n : ℕ} (hn : 4 ≤ n) :
    tracelessDiscFactor n ^ 2 =
      ((n : ℝ) - 2) * ((n : ℝ) - 3) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hn_real : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  rw [tracelessDiscFactor_def]; exact Real.sq_sqrt (div_nonneg (by nlinarith) (by nlinarith))

/-- For `4 ≤ n`, the roots satisfy `tracelessQMin n < tracelessQMax n`. -/
theorem tracelessQMin_lt_tracelessQMax {n : ℕ} (hn : 4 ≤ n) :
    tracelessQMin n < tracelessQMax n := by
  have hn_real : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have h2n3 : 0 < 2 * (n : ℝ) - 3 := by linarith
  have hnum : 0 < 2 * (n : ℝ) * ((n : ℝ) - 1) * tracelessDiscFactor n :=
    mul_pos (by nlinarith) (tracelessDiscFactor_pos hn)
  have hdiff : tracelessQMax n - tracelessQMin n =
      2 * (n : ℝ) * ((n : ℝ) - 1) * tracelessDiscFactor n / (2 * (n : ℝ) - 3) := by
    rw [tracelessQMin_def, tracelessQMax_def]; field_simp [h2n3.ne']; ring
  linarith [div_pos hnum h2n3]

/-- Reciprocal-root identity `tracelessQMin n * tracelessQMax n = 1` for `4 ≤ n`. -/
theorem tracelessQMin_mul_tracelessQMax {n : ℕ} (hn : 4 ≤ n) :
    tracelessQMin n * tracelessQMax n = 1 := by
  have hn_real : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have h2n3 : 2 * (n : ℝ) - 3 ≠ 0 := by linarith
  have hk_sq : (n : ℝ) * ((n : ℝ) - 1) * tracelessDiscFactor n ^ 2 =
      ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
    rw [sq_tracelessDiscFactor hn]
    field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]
  have hnum : (-(n : ℝ) ^ 2 * (tracelessDiscFactor n + 1) +
        (n : ℝ) * (tracelessDiscFactor n + 3) - 3) *
      ((n : ℝ) ^ 2 * (tracelessDiscFactor n - 1) -
        (n : ℝ) * (tracelessDiscFactor n - 3) - 3) = (2 * (n : ℝ) - 3) ^ 2 := by
    linear_combination -(n : ℝ) * ((n : ℝ) - 1) * hk_sq
  rw [tracelessQMin_def, tracelessQMax_def, div_mul_div_comm, hnum, sq,
    div_self (mul_ne_zero h2n3 h2n3)]

/-- For `4 ≤ n`, the upper root satisfies `tracelessQMax n < 0`. -/
theorem tracelessQMax_lt_zero {n : ℕ} (hn : 4 ≤ n) : tracelessQMax n < 0 := by
  have hn_real : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have h2n3 : 0 < 2 * (n : ℝ) - 3 := by linarith
  have hsum : tracelessQMin n + tracelessQMax n =
      -2 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3) / (2 * (n : ℝ) - 3) := by
    rw [tracelessQMin_def, tracelessQMax_def]; field_simp [h2n3.ne']; ring
  have hsum_neg : tracelessQMin n + tracelessQMax n < 0 :=
    hsum ▸ div_neg_of_neg_of_pos (by nlinarith [sq_nonneg ((n : ℝ) - 2)]) h2n3
  have hprod := tracelessQMin_mul_tracelessQMax hn
  by_contra hge; push Not at hge
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : tracelessQMin n ≤ 0) hge]

/-- For `4 ≤ n`, `n * (n - 1) * ((1 + q ^ 2) - tracelessNegFactor n * (1 - q) ^ 2)` factors as
`(2 * n - 3) * (q - tracelessQMin n) * (q - tracelessQMax n)`. -/
theorem tracelessQMin_tracelessQMax_quadratic {n : ℕ} (hn : 4 ≤ n) (q : ℝ) :
    (n : ℝ) * ((n : ℝ) - 1) * ((1 + q ^ 2) - tracelessNegFactor n * (1 - q) ^ 2) =
      (2 * (n : ℝ) - 3) * (q - tracelessQMin n) * (q - tracelessQMax n) := by
  have hn_real : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have h2n3 : 2 * (n : ℝ) - 3 ≠ 0 := by linarith
  have hsum : (2 * (n : ℝ) - 3) * (tracelessQMin n + tracelessQMax n) =
      -2 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3) := by
    rw [tracelessQMin_def, tracelessQMax_def]; field_simp [h2n3]; ring
  have hlhs : (n : ℝ) * ((n : ℝ) - 1) * ((1 + q ^ 2) - tracelessNegFactor n * (1 - q) ^ 2) =
      (2 * (n : ℝ) - 3) * q ^ 2 + 2 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3) * q +
        (2 * (n : ℝ) - 3) := by
    rw [tracelessNegFactor_def]
    field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]; ring
  rw [hlhs]; linear_combination q * hsum - (2 * (n : ℝ) - 3) * tracelessQMin_mul_tracelessQMax hn

private lemma pos_mul_sign_iff {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a * x = b * y) :
    (x ≤ 0 ↔ y ≤ 0) ∧ (x < 0 ↔ y < 0) := by
  refine ⟨⟨fun hx ↦ ?_, fun hy ↦ ?_⟩, ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩⟩
  · by_contra hy
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le hx, mul_pos hb (by linarith : 0 < y)]
  · by_contra hx
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hb.le hy, mul_pos ha (by linarith : 0 < x)]
  · by_contra hy
    nlinarith [mul_neg_of_pos_of_neg ha hx, mul_nonneg hb.le (by linarith : 0 ≤ y)]
  · by_contra hx
    nlinarith [mul_neg_of_pos_of_neg hb hy, mul_nonneg ha.le (by linarith : 0 ≤ x)]

/-- For `4 ≤ n`, `1 + q ^ 2 ≤ tracelessNegFactor n * (1 - q) ^ 2` iff
`q ∈ Set.Icc (tracelessQMin n) (tracelessQMax n)`. -/
theorem one_add_sq_le_tracelessNegFactor_mul_iff_mem_Icc {n : ℕ} (hn : 4 ≤ n) {q : ℝ} :
    1 + q ^ 2 ≤ tracelessNegFactor n * (1 - q) ^ 2 ↔
      q ∈ Set.Icc (tracelessQMin n) (tracelessQMax n) := by
  have hn_real : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hlt := tracelessQMin_lt_tracelessQMax hn
  have hquad : (n : ℝ) * ((n : ℝ) - 1) * ((1 + q ^ 2) - tracelessNegFactor n * (1 - q) ^ 2) =
      (2 * (n : ℝ) - 3) * ((q - tracelessQMin n) * (q - tracelessQMax n)) := by
    rw [← mul_assoc]; exact tracelessQMin_tracelessQMax_quadratic hn q
  rw [Set.mem_Icc, ← sub_nonpos, (pos_mul_sign_iff (by nlinarith) (by linarith) hquad).1]
  exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by nlinarith⟩

/-- For `4 ≤ n` and `q ∈ Set.Icc (tracelessQMin n) (tracelessQMax n)`,
`max (tracelessNegFactor n * (1 - q) ^ 2) (1 + q ^ 2) = tracelessNegFactor n * (1 - q) ^ 2`. -/
theorem max_tracelessNegFactor_eq_of_mem_Icc {n : ℕ} (hn : 4 ≤ n) {q : ℝ}
    (hq : q ∈ Set.Icc (tracelessQMin n) (tracelessQMax n)) :
    max (tracelessNegFactor n * (1 - q) ^ 2) (1 + q ^ 2) =
      tracelessNegFactor n * (1 - q) ^ 2 :=
  max_eq_left ((one_add_sq_le_tracelessNegFactor_mul_iff_mem_Icc hn).mpr hq)

/-- For `4 ≤ n`, `1 + q ^ 2 < tracelessNegFactor n * (1 - q) ^ 2` iff
`q ∈ Set.Ioo (tracelessQMin n) (tracelessQMax n)`. -/
theorem one_add_sq_lt_tracelessNegFactor_mul_iff_mem_Ioo {n : ℕ} (hn : 4 ≤ n) {q : ℝ} :
    1 + q ^ 2 < tracelessNegFactor n * (1 - q) ^ 2 ↔
      q ∈ Set.Ioo (tracelessQMin n) (tracelessQMax n) := by
  have hn_real : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hlt := tracelessQMin_lt_tracelessQMax hn
  have hquad : (n : ℝ) * ((n : ℝ) - 1) * ((1 + q ^ 2) - tracelessNegFactor n * (1 - q) ^ 2) =
      (2 * (n : ℝ) - 3) * ((q - tracelessQMin n) * (q - tracelessQMax n)) := by
    rw [← mul_assoc]; exact tracelessQMin_tracelessQMax_quadratic hn q
  rw [Set.mem_Ioo, ← sub_neg, (pos_mul_sign_iff (by nlinarith) (by linarith) hquad).2]
  exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by nlinarith⟩

/-- For `4 ≤ n` and `q ∈ Set.Ioo (tracelessQMin n) (tracelessQMax n)`,
`tracelessDiagCounterexample n` strictly exceeds the `(1 + q ^ 2)` Frobenius $q$-commutator bound.
-/
theorem frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_gt_of_mem_Ioo
    {n : ℕ} (hn : 4 ≤ n) {q : ℝ} (hq : q ∈ Set.Ioo (tracelessQMin n) (tracelessQMax n)) :
    (1 + q ^ 2) * ‖tracelessDiagCounterexample n‖ ^ 2 * ‖tracelessDiagCounterexample n‖ ^ 2 <
      ‖qCommutator q (tracelessDiagCounterexample n) (tracelessDiagCounterexample n)‖ ^ 2 := by
  have hn2 : 2 ≤ n := by omega
  have hpos : 0 < ‖tracelessDiagCounterexample n‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (tracelessDiagCounterexample_ne_zero hn2)) 2
  rw [frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_eq_mul hn2 q]
  nlinarith [(one_add_sq_lt_tracelessNegFactor_mul_iff_mem_Ioo hn).mpr hq, mul_pos hpos hpos]

private lemma tracelessNegFactor_mul_eq_of_sub_eq_zero {n : ℕ} (hn : 4 ≤ n) {q : ℝ}
    (hq : (q - tracelessQMin n) * (q - tracelessQMax n) = 0) :
    tracelessNegFactor n * (1 - q) ^ 2 = 1 + q ^ 2 := by
  have hn_real : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hnn1 : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hquad : (n : ℝ) * ((n : ℝ) - 1) *
      ((1 + q ^ 2) - tracelessNegFactor n * (1 - q) ^ 2) = 0 := by
    rw [tracelessQMin_tracelessQMax_quadratic hn q,
      show (2 * (n : ℝ) - 3) * (q - tracelessQMin n) * (q - tracelessQMax n) =
        (2 * (n : ℝ) - 3) * ((q - tracelessQMin n) * (q - tracelessQMax n)) by ring, hq, mul_zero]
  linarith [(mul_eq_zero.mp hquad).resolve_left hnn1.ne']

/-- For `4 ≤ n`, `tracelessNegFactor n * (1 - tracelessQMin n) ^ 2 = 1 + tracelessQMin n ^ 2`. -/
theorem tracelessNegFactor_mul_eq_one_add_sq_at_tracelessQMin {n : ℕ} (hn : 4 ≤ n) :
    tracelessNegFactor n * (1 - tracelessQMin n) ^ 2 = 1 + tracelessQMin n ^ 2 :=
  tracelessNegFactor_mul_eq_of_sub_eq_zero hn (by simp)

/-- For `4 ≤ n`, `tracelessNegFactor n * (1 - tracelessQMax n) ^ 2 = 1 + tracelessQMax n ^ 2`. -/
theorem tracelessNegFactor_mul_eq_one_add_sq_at_tracelessQMax {n : ℕ} (hn : 4 ≤ n) :
    tracelessNegFactor n * (1 - tracelessQMax n) ^ 2 = 1 + tracelessQMax n ^ 2 :=
  tracelessNegFactor_mul_eq_of_sub_eq_zero hn (by simp)

/-- For `4 ≤ n`, at `q = tracelessQMin n`, `tracelessDiagCounterexample n` satisfies the
`(1 + q ^ 2)` Frobenius $q$-commutator bound with equality. -/
theorem frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_eq_at_tracelessQMin
    {n : ℕ} (hn : 4 ≤ n) :
    ‖qCommutator (tracelessQMin n) (tracelessDiagCounterexample n)
        (tracelessDiagCounterexample n)‖ ^ 2 =
      (1 + tracelessQMin n ^ 2) * ‖tracelessDiagCounterexample n‖ ^ 2 *
        ‖tracelessDiagCounterexample n‖ ^ 2 := by
  rw [frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_eq_mul (by omega),
    tracelessNegFactor_mul_eq_one_add_sq_at_tracelessQMin hn]

/-- For `4 ≤ n`, at `q = tracelessQMax n`, `tracelessDiagCounterexample n` satisfies the
`(1 + q ^ 2)` Frobenius $q$-commutator bound with equality. -/
theorem frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_eq_at_tracelessQMax
    {n : ℕ} (hn : 4 ≤ n) :
    ‖qCommutator (tracelessQMax n) (tracelessDiagCounterexample n)
        (tracelessDiagCounterexample n)‖ ^ 2 =
      (1 + tracelessQMax n ^ 2) * ‖tracelessDiagCounterexample n‖ ^ 2 *
        ‖tracelessDiagCounterexample n‖ ^ 2 := by
  rw [frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_eq_mul (by omega),
    tracelessNegFactor_mul_eq_one_add_sq_at_tracelessQMax hn]

/-- Concrete $4 \times 4$ instance showing that `tracelessDiagCounterexample 4` is nonzero and
traceless, `tracelessQMin 4 < tracelessQMax 4 < 0`, and at both endpoints `tracelessQMin 4` and
`tracelessQMax 4` the squared Frobenius norm of the self-$q$-commutator equals
`(1 + q ^ 2) * ‖tracelessDiagCounterexample 4‖_F ^ 2 * ‖tracelessDiagCounterexample 4‖_F ^ 2`. -/
theorem tracelessDiagCounterexample_four_endpoint_counterexample :
    tracelessDiagCounterexample 4 ≠ 0 ∧
      (tracelessDiagCounterexample 4).trace = 0 ∧
      tracelessQMin 4 < tracelessQMax 4 ∧
      tracelessQMax 4 < 0 ∧
      ‖qCommutator (tracelessQMin 4) (tracelessDiagCounterexample 4)
          (tracelessDiagCounterexample 4)‖ ^ 2 =
        (1 + tracelessQMin 4 ^ 2) * ‖tracelessDiagCounterexample 4‖ ^ 2 *
          ‖tracelessDiagCounterexample 4‖ ^ 2 ∧
      ‖qCommutator (tracelessQMax 4) (tracelessDiagCounterexample 4)
          (tracelessDiagCounterexample 4)‖ ^ 2 =
        (1 + tracelessQMax 4 ^ 2) * ‖tracelessDiagCounterexample 4‖ ^ 2 *
          ‖tracelessDiagCounterexample 4‖ ^ 2 :=
  ⟨tracelessDiagCounterexample_ne_zero (by omega), trace_tracelessDiagCounterexample 4,
    tracelessQMin_lt_tracelessQMax le_rfl, tracelessQMax_lt_zero le_rfl,
    frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_eq_at_tracelessQMin le_rfl,
    frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_eq_at_tracelessQMax le_rfl⟩

end NegTracelessDiagonalFamily

/-! ### 2. Negative-$q$ Traceless Conjecture and Sharpness -/

section NegTracelessConjectureTwo
open scoped Matrix.Norms.Frobenius

/-- Predicate asserting that for all `A, B : Matrix (Fin n) (Fin n) ℂ` with `A.trace = 0` or
`B.trace = 0`, `‖qCommutator q A B‖_F ^ 2 ≤
max (tracelessNegFactor n * (1 - q) ^ 2) (1 + q ^ 2) * ‖A‖_F ^ 2 * ‖B‖_F ^ 2`. -/
def NegTracelessQCommutatorConjectureAt (n : ℕ) (q : ℝ) : Prop :=
  ∀ A B : Matrix (Fin n) (Fin n) ℂ, A.trace = 0 ∨ B.trace = 0 →
    ‖qCommutator q A B‖ ^ 2 ≤
      max (tracelessNegFactor n * (1 - q) ^ 2) (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2
theorem negTracelessQCommutatorConjectureAt_def (n : ℕ) (q : ℝ) :
    NegTracelessQCommutatorConjectureAt n q =
      (∀ A B : Matrix (Fin n) (Fin n) ℂ, A.trace = 0 ∨ B.trace = 0 →
        ‖qCommutator q A B‖ ^ 2 ≤
          max (tracelessNegFactor n * (1 - q) ^ 2) (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2) := by rfl
@[simp, grind =] theorem negTracelessQCommutatorConjectureAt_iff {n : ℕ} {q : ℝ} :
    NegTracelessQCommutatorConjectureAt n q ↔
      ∀ A B : Matrix (Fin n) (Fin n) ℂ, A.trace = 0 ∨ B.trace = 0 →
        ‖qCommutator q A B‖ ^ 2 ≤
          max (tracelessNegFactor n * (1 - q) ^ 2) (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by rfl

/-- Predicate asserting `NegTracelessQCommutatorConjectureAt n q` for all `2 ≤ n` and `q ≤ 0`. -/
def NegTracelessQCommutatorConjecture : Prop :=
  ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃q : ℝ⦄, q ≤ 0 → NegTracelessQCommutatorConjectureAt n q
theorem negTracelessQCommutatorConjecture_def :
    NegTracelessQCommutatorConjecture =
      (∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃q : ℝ⦄, q ≤ 0 → NegTracelessQCommutatorConjectureAt n q) := by rfl
@[simp, grind =] theorem negTracelessQCommutatorConjecture_iff :
    NegTracelessQCommutatorConjecture ↔
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃q : ℝ⦄, q ≤ 0 → NegTracelessQCommutatorConjectureAt n q := by rfl

/-- `NegTracelessQCommutatorConjectureAt 2 q` holds unconditionally for every `q : ℝ`. -/
theorem negTracelessQCommutatorConjectureAt_two (q : ℝ) :
    NegTracelessQCommutatorConjectureAt 2 q := fun _ _ htr ↦ by
  have hmax : max (tracelessNegFactor 2 * (1 - q) ^ 2) (1 + q ^ 2) = 1 + q ^ 2 := by
    rw [tracelessNegFactor_two, show (1 / 2 : ℝ) * (1 - q) ^ 2 = (1 - q) ^ 2 / 2 by ring]
    exact max_eq_right (half_mul_one_sub_sq_le_one_add_sq q)
  rw [hmax]
  exact frobenius_norm_sq_qCommutator_le_of_card_le_two_of_trace_eq_zero_or (by simp) q htr

/-- At `n = 3`, `NegTracelessQCommutatorConjectureAt 3 q` is equivalent to
`PosTracelessQCommutatorConjectureFor (Fin 3) q` for every `q : ℝ`. -/
theorem negTracelessQCommutatorConjectureAt_three_iff (q : ℝ) :
    NegTracelessQCommutatorConjectureAt 3 q ↔ PosTracelessQCommutatorConjectureFor (Fin 3) q := by
  have hmax : max (tracelessNegFactor 3 * (1 - q) ^ 2) (1 + q ^ 2) = 1 + q ^ 2 := by
    rw [tracelessNegFactor_three, show (1 / 2 : ℝ) * (1 - q) ^ 2 = (1 - q) ^ 2 / 2 by ring]
    exact max_eq_right (half_mul_one_sub_sq_le_one_add_sq q)
  rw [negTracelessQCommutatorConjectureAt_def, posTracelessQCommutatorConjectureFor_def, hmax]

/-- For every `2 ≤ n` and `q : ℝ`, there exist nonzero $n \times n$ complex matrices `A, B` with
`A.trace = 0` attaining `max (tracelessNegFactor n * (1 - q) ^ 2) (1 + q ^ 2) * ‖A‖_F ^ 2 *
‖B‖_F ^ 2`. -/
theorem exists_trace_eq_zero_ne_zero_frobenius_norm_sq_eq_max {n : ℕ} (hn : 2 ≤ n) (q : ℝ) :
    ∃ A B : Matrix (Fin n) (Fin n) ℂ, A ≠ 0 ∧ B ≠ 0 ∧ A.trace = 0 ∧
      ‖qCommutator q A B‖ ^ 2 =
        max (tracelessNegFactor n * (1 - q) ^ 2) (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  rcases le_total (tracelessNegFactor n * (1 - q) ^ 2) (1 + q ^ 2) with hle | hge
  · rw [max_eq_right hle]
    exact exists_trace_eq_zero_ne_zero_frobenius_norm_sq_qCommutator_eq_of_two_le_card
      (by simpa using hn) q
  · rw [max_eq_left hge]
    exact ⟨tracelessDiagCounterexample n, tracelessDiagCounterexample n,
      tracelessDiagCounterexample_ne_zero hn, tracelessDiagCounterexample_ne_zero hn,
      trace_tracelessDiagCounterexample n,
      frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_eq_mul hn q⟩

end NegTracelessConjectureTwo

end Papers.arxiv_2202_11520
