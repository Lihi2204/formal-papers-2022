module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Imai, "Differential and Integral
   Calculus of Sequence", arXiv:2203.13676 (v4), https://arxiv.org/abs/2203.13676. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13676.Defs
public import Papers.arxiv_2203_13676.Exponential
public import Papers.arxiv_2203_13676.GeneralExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.EReal.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperbolic and Trigonometric Sequences (`HyperbolicTrig`)

Formalization of Euler's identity from the Introduction (, Fig. `Euler`),
Section 6, and Section 7 of Yusuke Imai,
*Differential and Integral Calculus of Sequence* (`arXiv:2203.13676v4`).

## Main declarations

* `euler_intro`, `euler_intro_two_pi`, `euler_intro_mul_self`, `euler_intro_pow_two`,
  `euler_intro_pow_neg_two`: classical Euler identities (`main.tex:276-289,1585-1616`).
* `seqCosh`, `seqSinh`, `rightDiff_seqCosh`, `rightDiff_seqSinh`, `seqCosh_sq_sub_seqSinh_sq`,
  `seqCosh_two_mul`, `seqSinh_two_mul`: sequence hyperbolic functions (`main.tex:1343-1400`).
* `seqCoshNat`, `seqSinhNat`, `rightDiff_seqCoshNat`, `rightDiff_seqSinhNat`,
  `seqCoshNat_sq_sub_seqSinhNat_sq`, `seqCoshNat_two_mul`, `seqSinhNat_two_mul`: natural
  hyperbolic sequences and Fig. `seq_coshx_sinhx`(c) (`main.tex:1412-1439`).
* `seqCosR`, `seqSinR`, `seqTanR`, `seqTanR_EReal`, `seqCosR_eq_re_seqGenExpR`,
  `seqSinR_eq_im_seqGenExpR`: right trigonometric sequences, right differentials, addition theorems,
  and `EReal`-valued tangent (`main.tex:1462-1534`).
* `seqCosL`, `seqSinL`, `seqTanL`, `seqTanL_EReal`, `seqTanL_eq_seqTanR`,
  `seqCosL_eq_re_seqGenExpL`, `seqSinL_eq_im_seqGenExpL`: left trigonometric sequences, left
  differentials, addition theorems, and tangent equality (`main.tex:1541-1581`).
* `seq_euler_identity`: sequence Euler identities on `seqGenExpR Complex.I` and
  `seqGenExpL Complex.I`.
* `seqCosPer`, `seqSinPer`, `seqCosPer_eq_cos`, `seqSinPer_eq_sin`, `seqCosPer_add_eight`,
  `seqSinPer_add_eight`, `seqCosPer_sq_add_seqSinPer_sq`: 8-periodic trigonometric sequences and
  identification with $\cos(n\pi/4)$ and $\sin(n\pi/4)$ (`main.tex:1627-1645`).

## Formalization Notes

* Appendix `main.tex:2203` misprints $a_0[\sinh x] = 1$ in the summary table, whereas
  `main.tex:1348` gives $a_0[\sinh x] = 0$ (`seqSinh_zero_ne_one`).
* Minor prose typos in `main.tex`: line 1425 writes $\cos/\sin$ for $\cosh/\sinh$; line 1572
  writes $\{a_n[\sinh x]\}_L$ for $\{a_n[\sin x]\}_L$; line 1627 writes $\{a_n[\sin x]\}_L$ in
  parentheses for $\{a_n[\sin x]\}_R$.
-/

namespace Papers.arxiv_2203_13676

public section

/-! ### Introduction: Euler's Identity -/

/-- Euler's identity: $e^{i\pi} + 1 = 0$. -/
theorem euler_intro : Complex.exp (Complex.I * Real.pi) + 1 = 0 := by
  rw [mul_comm, Complex.exp_pi_mul_I]
  norm_num

/-- Rewritten Euler identity $e^{i\pi} + 1^2 = 0$. -/
theorem euler_intro_pow_two : Complex.exp (Complex.I * Real.pi) + (1 : ℂ) ^ (2 : ℤ) = 0 := by
  simpa using euler_intro

/-- Rewritten Euler identity $e^{i\pi} + 1^{-2} = 0$. -/
theorem euler_intro_pow_neg_two :
    Complex.exp (Complex.I * Real.pi) + (1 : ℂ) ^ (-2 : ℤ) = 0 := by
  simpa using euler_intro

/-- Multiplicative form of Euler's identity (Fig. `Euler`(c)): $e^{i\pi} \cdot e^{i\pi} = 1$. -/
theorem euler_intro_mul_self :
    Complex.exp (Complex.I * Real.pi) * Complex.exp (Complex.I * Real.pi) = 1 := by
  rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  norm_num

/-- Full-turn Euler identity (Fig. `Euler`(b)): $e^{2i\pi} = 1$. -/
theorem euler_intro_two_pi : Complex.exp (2 * Complex.I * Real.pi) = 1 := by
  have h : (2 * Complex.I * Real.pi : ℂ) = Complex.I * Real.pi + Complex.I * Real.pi := by ring
  rw [h, Complex.exp_add]
  exact euler_intro_mul_self

/-! ### Section 6: Hyperbolic Functions -/

/-- Sequence version of the hyperbolic cosine function:
$\{a_n[\cosh x]\} = \frac{1}{2}(\{a_n[e^x]\}_R + \{a_n[e^{-x}]\}_L)$. -/
def seqCosh {R : Type*} [DivisionRing R] (n : ℕ) : R :=
  ((2 : R)⁻¹ • (seqExpR (R := R) + seqExpNegL (R := R))) n

/-- Definitional unfolding of `seqCosh`. -/
lemma seqCosh_def {R : Type*} [DivisionRing R] :
    seqCosh (R := R) = (2 : R)⁻¹ • (seqExpR (R := R) + seqExpNegL (R := R)) := by rfl

/-- Evaluation of `seqCosh` at index `n`. -/
@[simp]
lemma seqCosh_apply {R : Type*} [DivisionRing R] (n : ℕ) :
    seqCosh (R := R) n = (2 : R)⁻¹ * ((2 : R) ^ n + (2 : R)⁻¹ ^ n) := by simp [seqCosh]

/-- Sequence version of the hyperbolic sine function:
$\{a_n[\sinh x]\} = \frac{1}{2}(\{a_n[e^x]\}_R - \{a_n[e^{-x}]\}_L)$. -/
def seqSinh {R : Type*} [DivisionRing R] (n : ℕ) : R :=
  ((2 : R)⁻¹ • (seqExpR (R := R) - seqExpNegL (R := R))) n

/-- Definitional unfolding of `seqSinh`. -/
lemma seqSinh_def {R : Type*} [DivisionRing R] :
    seqSinh (R := R) = (2 : R)⁻¹ • (seqExpR (R := R) - seqExpNegL (R := R)) := by rfl

/-- Evaluation of `seqSinh` at index `n`. -/
@[simp]
lemma seqSinh_apply {R : Type*} [DivisionRing R] (n : ℕ) :
    seqSinh (R := R) n = (2 : R)⁻¹ * ((2 : R) ^ n - (2 : R)⁻¹ ^ n) := by simp [seqSinh]

/-- Right differential of `seqCosh`:
$\mathcal{D}_R \{a_n[\cosh x]\} = \{a_n[\sinh x]\} + \{2^{-(n+2)}\}$. -/
theorem rightDiff_seqCosh {R : Type*} [Field R] (h2 : (2 : R) ≠ 0) :
    rightDiff (seqCosh (R := R)) = fun n ↦ seqSinh (R := R) n + (2 : R)⁻¹ ^ (n + 2) := by
  ext n
  rw [rightDiff_apply, seqCosh_apply, seqCosh_apply, seqSinh_apply]
  simp only [inv_pow, pow_succ]
  field_simp [h2]; ring

/-- Closed-form right differential of `seqCosh`:
$\mathcal{D}_R \{a_n[\cosh x]\} = \{(2^{2n+1} - 1) / 2^{n+2}\}$. -/
theorem rightDiff_seqCosh_eq_div {R : Type*} [Field R] (h2 : (2 : R) ≠ 0) :
    rightDiff (seqCosh (R := R)) =
      fun n ↦ ((2 : R) ^ (2 * n + 1) - 1) / (2 : R) ^ (n + 2) := by
  ext n
  rw [rightDiff_seqCosh h2]
  dsimp only
  rw [seqSinh_apply]
  simp only [inv_pow, pow_succ, pow_add, two_mul]
  field_simp [h2]; ring

/-- Right differential of `seqSinh`:
$\mathcal{D}_R \{a_n[\sinh x]\} = \{a_n[\cosh x]\} - \{2^{-(n+2)}\}$. -/
theorem rightDiff_seqSinh {R : Type*} [Field R] (h2 : (2 : R) ≠ 0) :
    rightDiff (seqSinh (R := R)) = fun n ↦ seqCosh (R := R) n - (2 : R)⁻¹ ^ (n + 2) := by
  ext n
  rw [rightDiff_apply, seqSinh_apply, seqSinh_apply, seqCosh_apply]
  simp only [inv_pow, pow_succ]
  field_simp [h2]; ring

/-- Closed-form right differential of `seqSinh`:
$\mathcal{D}_R \{a_n[\sinh x]\} = \{(2^{2n+1} + 1) / 2^{n+2}\}$. -/
theorem rightDiff_seqSinh_eq_div {R : Type*} [Field R] (h2 : (2 : R) ≠ 0) :
    rightDiff (seqSinh (R := R)) =
      fun n ↦ ((2 : R) ^ (2 * n + 1) + 1) / (2 : R) ^ (n + 2) := by
  ext n
  rw [rightDiff_seqSinh h2]
  dsimp only
  rw [seqCosh_apply]
  simp only [inv_pow, pow_succ, pow_add, two_mul]
  field_simp [h2]; ring

/-- Hyperbolic Pythagorean identity $\{a_n[\cosh x]\}^2 - \{a_n[\sinh x]\}^2 = \{1\}$. -/
theorem seqCosh_sq_sub_seqSinh_sq {R : Type*} [Field R] (h2 : (2 : R) ≠ 0) :
    seqCosh (R := R) ^ 2 - seqSinh (R := R) ^ 2 = seqOne (R := R) := by
  ext n
  rw [Pi.sub_apply, Pi.pow_apply, Pi.pow_apply, seqCosh_apply, seqSinh_apply, seqOne_apply]
  simp only [inv_pow]
  field_simp [h2]; ring

/-- Addition theorem for sequence hyperbolic cosine:
$\{a_n[\cosh x]\}^2 + \{a_n[\sinh x]\}^2 = \{a_{2n}[\cosh x]\}$. -/
theorem seqCosh_two_mul {R : Type*} [Field R] (h2 : (2 : R) ≠ 0) (n : ℕ) :
    (seqCosh (R := R) n) ^ 2 + (seqSinh (R := R) n) ^ 2 = seqCosh (R := R) (2 * n) := by
  rw [seqCosh_apply, seqSinh_apply, seqCosh_apply, show 2 * n = n + n by omega, pow_add, pow_add]
  simp only [inv_pow]
  field_simp [h2]; ring

/-- Addition theorem for sequence hyperbolic sine:
$2 \{a_n[\cosh x]\} \{a_n[\sinh x]\} = \{a_{2n}[\sinh x]\}$. -/
theorem seqSinh_two_mul {R : Type*} [Field R] (h2 : (2 : R) ≠ 0) (n : ℕ) :
    2 * seqCosh (R := R) n * seqSinh (R := R) n = seqSinh (R := R) (2 * n) := by
  rw [seqCosh_apply, seqSinh_apply, seqSinh_apply, show 2 * n = n + n by omega, pow_add, pow_add]
  simp only [inv_pow]
  field_simp [h2]; ring

/-- Initial sample values of `{a_n[\cosh x]}` and `{a_n[\sinh x]}`. -/
theorem seqCosh_seqSinh_values :
    (List.ofFn fun i : Fin 4 ↦ seqCosh (R := ℝ) i.1) = [1, 5 / 4, 17 / 8, 65 / 16] ∧
    (List.ofFn fun i : Fin 4 ↦ seqSinh (R := ℝ) i.1) = [0, 3 / 4, 15 / 8, 63 / 16] := by
  constructor <;> simp [seqCosh_apply, seqSinh_apply] <;> norm_num

/-- Initial sample values of `rightDiff seqCosh` and `rightDiff seqSinh`. -/
theorem rightDiff_seqCosh_seqSinh_values :
    (List.ofFn fun i : Fin 3 ↦ rightDiff (seqCosh (R := ℝ)) i.1) = [1 / 4, 7 / 8, 31 / 16] ∧
    (List.ofFn fun i : Fin 3 ↦ rightDiff (seqSinh (R := ℝ)) i.1) = [3 / 4, 9 / 8, 33 / 16] := by
  constructor <;> simp [rightDiff_apply, seqCosh_apply, seqSinh_apply] <;> norm_num

/-- Disproof of the Appendix misprint at `main.tex:2203`, which prints $a_0[\sinh x] = 1$
instead of the true value $a_0[\sinh x] = 0$ from `main.tex:1348`. -/
theorem seqSinh_zero_ne_one : seqSinh (R := ℝ) 0 ≠ 1 := by
  rw [seqSinh_apply]; norm_num

/-- Natural sequence version of the hyperbolic cosine function:
$\{a_n[\cosh x]\}^{\mathrm{nat}} =
\frac{1}{2}(\{a_n[e^x]\}_R + \{a_n[e^{-x}]\}^{\mathrm{nat}})$. -/
def seqCoshNat {R : Type*} [DivisionRing R] (n : ℕ) : R :=
  ((2 : R)⁻¹ • (seqExpR (R := R) + seqExpNegNat (R := R))) n

/-- Definitional unfolding of `seqCoshNat`. -/
lemma seqCoshNat_def {R : Type*} [DivisionRing R] :
    seqCoshNat (R := R) = (2 : R)⁻¹ • (seqExpR (R := R) + seqExpNegNat (R := R)) := by rfl

/-- Evaluation of `seqCoshNat` at index `n`. -/
@[simp]
lemma seqCoshNat_apply {R : Type*} [DivisionRing R] (n : ℕ) :
    seqCoshNat (R := R) n = (2 : R)⁻¹ * ((2 : R) ^ n + if n = 0 then 1 else 0) := by
  simp [seqCoshNat]

/-- Natural sequence version of the hyperbolic sine function:
$\{a_n[\sinh x]\}^{\mathrm{nat}} =
\frac{1}{2}(\{a_n[e^x]\}_R - \{a_n[e^{-x}]\}^{\mathrm{nat}})$. -/
def seqSinhNat {R : Type*} [DivisionRing R] (n : ℕ) : R :=
  ((2 : R)⁻¹ • (seqExpR (R := R) - seqExpNegNat (R := R))) n

/-- Definitional unfolding of `seqSinhNat`. -/
lemma seqSinhNat_def {R : Type*} [DivisionRing R] :
    seqSinhNat (R := R) = (2 : R)⁻¹ • (seqExpR (R := R) - seqExpNegNat (R := R)) := by rfl

/-- Evaluation of `seqSinhNat` at index `n`. -/
@[simp]
lemma seqSinhNat_apply {R : Type*} [DivisionRing R] (n : ℕ) :
    seqSinhNat (R := R) n = (2 : R)⁻¹ * ((2 : R) ^ n - if n = 0 then 1 else 0) := by
  simp [seqSinhNat]

/-- Right differential of `seqCoshNat`:
$\mathcal{D}_R \{a_n[\cosh x]\}^{\mathrm{nat}} = \{a_n[\sinh x]\}^{\mathrm{nat}}$. -/
theorem rightDiff_seqCoshNat {R : Type*} [DivisionRing R] :
    rightDiff (seqCoshNat (R := R)) = seqSinhNat (R := R) := by
  ext n
  rw [rightDiff_apply, seqCoshNat_apply, seqCoshNat_apply, seqSinhNat_apply]
  cases n with
  | zero => simp [pow_one, one_add_one_eq_two]
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero, sub_zero]
    rw [pow_succ', two_mul, mul_add, add_sub_cancel_right]

/-- Right differential of `seqSinhNat`:
$\mathcal{D}_R \{a_n[\sinh x]\}^{\mathrm{nat}} = \{a_n[\cosh x]\}^{\mathrm{nat}}$. -/
theorem rightDiff_seqSinhNat {R : Type*} [DivisionRing R] :
    rightDiff (seqSinhNat (R := R)) = seqCoshNat (R := R) := by
  ext n
  rw [rightDiff_apply, seqSinhNat_apply, seqSinhNat_apply, seqCoshNat_apply]
  cases n with
  | zero => simp [pow_one, one_add_one_eq_two]
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero, add_zero]
    rw [pow_succ', two_mul, mul_add, add_sub_cancel_right]

/-- Natural hyperbolic identity:
$(\{a_n[\cosh x]\}^{\mathrm{nat}})^2 - (\{a_n[\sinh x]\}^{\mathrm{nat}})^2 =
\{a_n[e^{-x}]\}^{\mathrm{nat}}$. -/
theorem seqCoshNat_sq_sub_seqSinhNat_sq {R : Type*} [Field R] (h2 : (2 : R) ≠ 0) :
    seqCoshNat (R := R) ^ 2 - seqSinhNat (R := R) ^ 2 = seqExpNegNat (R := R) := by
  ext n
  rw [Pi.sub_apply, Pi.pow_apply, Pi.pow_apply, seqCoshNat_apply, seqSinhNat_apply,
    seqExpNegNat_apply]
  cases n with
  | zero => simp only [↓reduceIte, pow_zero]; field_simp [h2]; ring
  | succ n => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero,
      sub_zero, sub_self]

/-- Addition theorem for natural sequence hyperbolic cosine:
$(\{a_n[\cosh x]\}^{\mathrm{nat}})^2 + (\{a_n[\sinh x]\}^{\mathrm{nat}})^2 =
\{a_{2n}[\cosh x]\}^{\mathrm{nat}}$. -/
theorem seqCoshNat_two_mul {R : Type*} [Field R] (h2 : (2 : R) ≠ 0) (n : ℕ) :
    (seqCoshNat (R := R) n) ^ 2 + (seqSinhNat (R := R) n) ^ 2 = seqCoshNat (R := R) (2 * n) := by
  rw [seqCoshNat_apply, seqSinhNat_apply, seqCoshNat_apply]
  cases n with
  | zero => simp only [mul_zero, ↓reduceIte, pow_zero]; field_simp [h2]; ring
  | succ n =>
    have hmul : 2 * (n + 1) ≠ 0 := by omega
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero, sub_zero, hmul]
    rw [two_mul, pow_add]; field_simp [h2]; ring

/-- Addition theorem for natural sequence hyperbolic sine:
$2 \{a_n[\cosh x]\}^{\mathrm{nat}} \{a_n[\sinh x]\}^{\mathrm{nat}} =
\{a_{2n}[\sinh x]\}^{\mathrm{nat}}$. -/
theorem seqSinhNat_two_mul {R : Type*} [Field R] (h2 : (2 : R) ≠ 0) (n : ℕ) :
    2 * seqCoshNat (R := R) n * seqSinhNat (R := R) n = seqSinhNat (R := R) (2 * n) := by
  rw [seqCoshNat_apply, seqSinhNat_apply, seqSinhNat_apply]
  cases n with
  | zero => simp only [mul_zero, ↓reduceIte, pow_zero, sub_self]
  | succ n =>
    have hmul : 2 * (n + 1) ≠ 0 := by omega
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero, sub_zero, hmul]
    rw [two_mul, pow_add]; field_simp [h2]; ring

/-- Initial sample values of `{a_n[\cosh x]}^{\mathrm{nat}}` and
`{a_n[\sinh x]}^{\mathrm{nat}}`. -/
theorem seqCoshNat_seqSinhNat_values :
    (List.ofFn fun i : Fin 5 ↦ seqCoshNat (R := ℝ) i.1) = [1, 1, 2, 4, 8] ∧
    (List.ofFn fun i : Fin 5 ↦ seqSinhNat (R := ℝ) i.1) = [0, 1, 2, 4, 8] := by
  constructor <;> simp [seqCoshNat_apply, seqSinhNat_apply] <;> norm_num

/-- Identity from Fig. `seq_coshx_sinhx`(c):
$\{a_n[\cosh x]\} - \{a_n[\cosh x]\}^{\mathrm{nat}} =
\{a_n[\sinh x]\}^{\mathrm{nat}} - \{a_n[\sinh x]\}$. -/
theorem seqCosh_sub_seqCoshNat {R : Type*} [Field R] :
    seqCosh (R := R) - seqCoshNat (R := R) = seqSinhNat (R := R) - seqSinh (R := R) := by
  ext n
  rw [Pi.sub_apply, Pi.sub_apply, seqCosh_apply, seqCoshNat_apply, seqSinhNat_apply,
    seqSinh_apply]
  ring

/-! ### Section 7: Trigonometric Functions and Sequence Euler Identity -/

/-- Right sequence cosine: $\{a_n[\cos x]\}_R = \{\mathrm{Re}(1 + i)^n\}$. -/
noncomputable def seqCosR (n : ℕ) : ℝ := ((1 + Complex.I) ^ n).re

/-- Definitional unfolding of `seqCosR`. -/
lemma seqCosR_def : seqCosR = fun n : ℕ ↦ ((1 + Complex.I) ^ n).re := by rfl

/-- Evaluation of `seqCosR` at index `n`. -/
@[simp]
lemma seqCosR_apply (n : ℕ) : seqCosR n = ((1 + Complex.I) ^ n).re := by rfl

/-- Right sequence sine: $\{a_n[\sin x]\}_R = \{\mathrm{Im}(1 + i)^n\}$. -/
noncomputable def seqSinR (n : ℕ) : ℝ := ((1 + Complex.I) ^ n).im

/-- Definitional unfolding of `seqSinR`. -/
lemma seqSinR_def : seqSinR = fun n : ℕ ↦ ((1 + Complex.I) ^ n).im := by rfl

/-- Evaluation of `seqSinR` at index `n`. -/
@[simp]
lemma seqSinR_apply (n : ℕ) : seqSinR n = ((1 + Complex.I) ^ n).im := by rfl

/-- Link between `seqCosR` and the real part of `seqGenExpR Complex.I`. -/
theorem seqCosR_eq_re_seqGenExpR (n : ℕ) :
    seqCosR n = (seqGenExpR Complex.I n).re := by
  rw [seqCosR_apply, seqGenExpR_apply]

/-- Link between `seqSinR` and the imaginary part of `seqGenExpR Complex.I`. -/
theorem seqSinR_eq_im_seqGenExpR (n : ℕ) :
    seqSinR n = (seqGenExpR Complex.I n).im := by
  rw [seqSinR_apply, seqGenExpR_apply]

private lemma one_add_I_pow_four : (1 + Complex.I) ^ 4 = (-4 : ℂ) := by
  ring_nf; simp [Complex.I_sq]; ring

private lemma one_sub_I_inv : (1 - Complex.I)⁻¹ = (2 : ℂ)⁻¹ * (1 + Complex.I) := by
  apply inv_eq_of_mul_eq_one_right
  calc (1 - Complex.I) * ((2 : ℂ)⁻¹ * (1 + Complex.I))
      = (2 : ℂ)⁻¹ * (1 - Complex.I ^ 2) := by ring
    _ = 1 := by rw [Complex.I_sq]; norm_num

private lemma one_add_I_pow_mul_I (n : ℕ) :
    (1 + Complex.I) ^ (n + 1) - (1 + Complex.I) ^ n = (1 + Complex.I) ^ n * Complex.I := by
  rw [pow_succ]; ring

/-- Right differential of `seqCosR`: $\mathcal{D}_R \{a_n[\cos x]\}_R = -\{a_n[\sin x]\}_R$. -/
theorem rightDiff_seqCosR : rightDiff seqCosR = -seqSinR := by
  ext n
  rw [rightDiff_apply, Pi.neg_apply, seqCosR_apply, seqCosR_apply, seqSinR_apply,
    ← Complex.sub_re, one_add_I_pow_mul_I, Complex.mul_I_re]

/-- Right differential of `seqSinR`: $\mathcal{D}_R \{a_n[\sin x]\}_R = \{a_n[\cos x]\}_R$. -/
theorem rightDiff_seqSinR : rightDiff seqSinR = seqCosR := by
  ext n
  rw [rightDiff_apply, seqSinR_apply, seqSinR_apply, seqCosR_apply,
    ← Complex.sub_im, one_add_I_pow_mul_I, Complex.mul_I_im]

/-- Spiral norm identity: $\{a_n[\cos x]\}_R^2 + \{a_n[\sin x]\}_R^2 = 2^n$. -/
theorem seqCosR_sq_add_seqSinR_sq (n : ℕ) : seqCosR n ^ 2 + seqSinR n ^ 2 = (2 : ℝ) ^ n := by
  rw [seqCosR_apply, seqSinR_apply]
  have hnorm : ((1 + Complex.I) ^ n).re ^ 2 + ((1 + Complex.I) ^ n).im ^ 2 =
      Complex.normSq ((1 + Complex.I) ^ n) := by rw [Complex.normSq_apply, sq, sq]
  rw [hnorm, map_pow, Complex.normSq_apply]; norm_num

/-- Double-angle identity for `seqCosR`:
$\{a_n[\cos x]\}_R^2 - \{a_n[\sin x]\}_R^2 = \{a_{2n}[\cos x]\}_R$. -/
theorem seqCosR_two_mul (n : ℕ) : seqCosR n ^ 2 - seqSinR n ^ 2 = seqCosR (2 * n) := by
  rw [seqCosR_apply, seqSinR_apply, seqCosR_apply, show 2 * n = n + n by omega, pow_add,
    Complex.mul_re, sq, sq]

/-- Double-angle identity for `seqSinR`:
$2 \{a_n[\cos x]\}_R \{a_n[\sin x]\}_R = \{a_{2n}[\sin x]\}_R$. -/
theorem seqSinR_two_mul (n : ℕ) : 2 * seqCosR n * seqSinR n = seqSinR (2 * n) := by
  rw [seqCosR_apply, seqSinR_apply, seqSinR_apply, show 2 * n = n + n by omega, pow_add,
    Complex.mul_im]; ring

/-- Quarter-period scaling of `seqCosR`: $a_{n+4}[\cos x]_R = -4 \, a_n[\cos x]_R$. -/
theorem seqCosR_add_four (n : ℕ) : seqCosR (n + 4) = -4 * seqCosR n := by
  rw [seqCosR_apply, seqCosR_apply, pow_add, one_add_I_pow_four]; simp [Complex.mul_re]; ring

/-- Quarter-period scaling of `seqSinR`: $a_{n+4}[\sin x]_R = -4 \, a_n[\sin x]_R$. -/
theorem seqSinR_add_four (n : ℕ) : seqSinR (n + 4) = -4 * seqSinR n := by
  rw [seqSinR_apply, seqSinR_apply, pow_add, one_add_I_pow_four]; simp [Complex.mul_im]; ring

/-- Full-period scaling of `seqCosR`: $a_{n+8}[\cos x]_R = 16 \, a_n[\cos x]_R$. -/
theorem seqCosR_add_eight (n : ℕ) : seqCosR (n + 8) = 16 * seqCosR n := by
  rw [show n + 8 = (n + 4) + 4 by omega, seqCosR_add_four, seqCosR_add_four]; ring

/-- Full-period scaling of `seqSinR`: $a_{n+8}[\sin x]_R = 16 \, a_n[\sin x]_R$. -/
theorem seqSinR_add_eight (n : ℕ) : seqSinR (n + 8) = 16 * seqSinR n := by
  rw [show n + 8 = (n + 4) + 4 by omega, seqSinR_add_four, seqSinR_add_four]; ring

private lemma seqCosR_four_mul_add (q r : ℕ) :
    seqCosR (4 * q + r) = (-4 : ℝ) ^ q * seqCosR r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 4 * (q + 1) + r = (4 * q + r) + 4 by omega, seqCosR_add_four, ih, pow_succ']; ring

private lemma seqSinR_four_mul_add (q r : ℕ) :
    seqSinR (4 * q + r) = (-4 : ℝ) ^ q * seqSinR r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 4 * (q + 1) + r = (4 * q + r) + 4 by omega, seqSinR_add_four, ih, pow_succ']; ring

private lemma seqCosR_eval (n : ℕ) :
    seqCosR n = (-4 : ℝ) ^ (n / 4) *
      if n % 4 = 0 then 1 else if n % 4 = 1 then 1 else if n % 4 = 2 then 0 else -2 := by
  have hdecomp : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  conv_lhs => rw [hdecomp, seqCosR_four_mul_add]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  rcases hmod : n % 4 with _ | _ | _ | _ | k
  · simp [seqCosR_apply]
  · simp [seqCosR_apply]
  · simp [seqCosR_apply, pow_succ, Complex.add_re, Complex.add_im, Complex.mul_re]
  · simp [seqCosR_apply, pow_succ, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im]; ring
  · omega

private lemma seqSinR_eval (n : ℕ) :
    seqSinR n = (-4 : ℝ) ^ (n / 4) *
      if n % 4 = 0 then 0 else if n % 4 = 1 then 1 else 2 := by
  have hdecomp : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  conv_lhs => rw [hdecomp, seqSinR_four_mul_add]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  rcases hmod : n % 4 with _ | _ | _ | _ | k
  · simp [seqSinR_apply]
  · simp [seqSinR_apply]
  · simp [seqSinR_apply, pow_succ, Complex.add_re, Complex.add_im, Complex.mul_im]; ring
  · simp [seqSinR_apply, pow_succ, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im]; ring
  · omega

/-- Initial sample values of `{a_n[\cos x]}_R` and `{a_n[\sin x]}_R` (`main.tex:1464,1467`). -/
theorem seqCosR_seqSinR_values :
    (List.ofFn fun i : Fin 10 ↦ seqCosR i.1) = [1, 1, 0, -2, -4, -4, 0, 8, 16, 16] ∧
    (List.ofFn fun i : Fin 10 ↦ seqSinR i.1) = [0, 1, 2, 2, 0, -4, -8, -8, 0, 16] := by
  constructor <;>
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.zero_add,
      Nat.reduceAdd, seqCosR_eval, seqSinR_eval] <;>
    norm_num

/-- Double-angle sample values for `seqCosR` and `seqSinR` (`main.tex:1529,1532`). -/
theorem seqCosR_seqSinR_two_mul_values :
    (List.ofFn fun i : Fin 6 ↦ seqCosR (2 * i.1)) = [1, 0, -4, 0, 16, 0] ∧
    (List.ofFn fun i : Fin 6 ↦ seqSinR (2 * i.1)) = [0, 2, 0, -8, 0, 32] := by
  constructor <;>
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.zero_add,
      Nat.reduceAdd, Nat.mul_zero, seqCosR_eval, seqSinR_eval] <;>
    norm_num

/-- Exact vanishing characterization of `seqCosR`:
$a_n[\cos x]_R = 0 \iff n \equiv 2 \pmod{4}$. -/
theorem seqCosR_eq_zero_iff (n : ℕ) : seqCosR n = 0 ↔ n % 4 = 2 := by
  rw [seqCosR_eval]
  have hpow : (-4 : ℝ) ^ (n / 4) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_eq_zero, or_iff_right hpow]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  rcases hmod : n % 4 with _ | _ | _ | _ | k
  · norm_num
  · norm_num
  · simp
  · norm_num
  · omega

/-- Real-valued right sequence tangent
$\{a_n[\tan x]\}_R = \{a_n[\sin x]\}_R / \{a_n[\cos x]\}_R$. -/
noncomputable def seqTanR (n : ℕ) : ℝ := seqSinR n / seqCosR n

/-- Definitional unfolding of `seqTanR`. -/
lemma seqTanR_def : seqTanR = fun n : ℕ ↦ seqSinR n / seqCosR n := by rfl

/-- Evaluation of `seqTanR` at index `n`. -/
@[simp]
lemma seqTanR_apply (n : ℕ) : seqTanR n = seqSinR n / seqCosR n := by rfl

/-- Periodicity of the real-valued `seqTanR` away from the poles $n \equiv 2 \pmod{4}$:
$a_{n+4}[\tan x]_R = a_n[\tan x]_R$. -/
theorem seqTanR_add_four {n : ℕ} (hn : n % 4 ≠ 2) : seqTanR (n + 4) = seqTanR n := by
  have hcos : seqCosR n ≠ 0 := mt (seqCosR_eq_zero_iff n).mp hn
  have hcos4 : (-4 : ℝ) * seqCosR n ≠ 0 := mul_ne_zero (by norm_num) hcos
  rw [seqTanR_apply, seqTanR_apply, seqSinR_add_four, seqCosR_add_four]
  field_simp [hcos, hcos4]

/-- Exact values of `seqTanR` away from the poles $n \equiv 2 \pmod{4}$. -/
theorem seqTanR_eq_of_mod_four_ne_two {n : ℕ} (hn : n % 4 ≠ 2) :
    seqTanR n = if n % 4 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  rw [seqTanR_apply, seqSinR_eval, seqCosR_eval]
  have hpow : (-4 : ℝ) ^ (n / 4) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_div_mul_left _ _ hpow]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  rcases hmod : n % 4 with _ | _ | _ | _ | k
  · simp
  · simp
  · exact absurd hmod hn
  · norm_num
  · omega

/-- Extended-real right sequence tangent $\{a_n[\tan x]\}_R \in [-\infty, \infty]$,
implementing the paper's convention $m/0 = \infty$ and $-m/0 = -\infty$
(`main.tex:1512-1514`). -/
noncomputable def seqTanR_EReal (n : ℕ) : EReal :=
  if seqCosR n = 0 then (if 0 ≤ seqSinR n then ⊤ else ⊥)
  else ((seqSinR n / seqCosR n : ℝ) : EReal)

/-- Definitional unfolding of `seqTanR_EReal`. -/
lemma seqTanR_EReal_def :
    seqTanR_EReal = fun n : ℕ ↦
      if seqCosR n = 0 then (if 0 ≤ seqSinR n then ⊤ else ⊥)
      else ((seqSinR n / seqCosR n : ℝ) : EReal) := by rfl

/-- Evaluation of `seqTanR_EReal` at index `n`. -/
@[simp]
lemma seqTanR_EReal_apply (n : ℕ) :
    seqTanR_EReal n =
      if seqCosR n = 0 then (if 0 ≤ seqSinR n then ⊤ else ⊥)
      else ((seqSinR n / seqCosR n : ℝ) : EReal) := by rfl

/-- Agreement between `seqTanR_EReal` and `(seqTanR n : EReal)` away from poles
$n \equiv 2 \pmod{4}$. -/
theorem seqTanR_EReal_eq_coe {n : ℕ} (hn : n % 4 ≠ 2) :
    seqTanR_EReal n = (seqTanR n : EReal) := by
  have hne : seqCosR n ≠ 0 := mt (seqCosR_eq_zero_iff n).mp hn
  rw [seqTanR_EReal_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), seqTanR_apply]

/-- Period-8 invariance of `seqTanR_EReal`: $a_{n+8}[\tan x]_R = a_n[\tan x]_R$ including signs
at the infinite poles. -/
theorem seqTanR_EReal_add_eight (n : ℕ) : seqTanR_EReal (n + 8) = seqTanR_EReal n := by
  simp only [seqTanR_EReal_apply, seqCosR_add_eight, seqSinR_add_eight]
  have h16 : (16 : ℝ) ≠ 0 := by norm_num
  have h16pos : (0 : ℝ) < 16 := by norm_num
  simp only [mul_eq_zero, or_iff_right h16, mul_nonneg_iff_of_pos_left h16pos,
    mul_div_mul_left _ _ h16]

/-- First 10 values of `seqTanR_EReal` (`main.tex:1512`):
`0, 1, ⊤, -1, 0, 1, ⊥, -1, 0, 1`. -/
theorem seqTanR_EReal_values :
    (List.ofFn fun i : Fin 10 ↦ seqTanR_EReal i.1) = [0, 1, ⊤, -1, 0, 1, ⊥, -1, 0, 1] := by
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.zero_add,
    Nat.reduceAdd, seqTanR_EReal_apply, seqCosR_eval, seqSinR_eval]
  norm_num

/-- Left sequence cosine: $\{a_n[\cos x]\}_L = \{\mathrm{Re}(1 - i)^{-n}\}$. -/
noncomputable def seqCosL (n : ℕ) : ℝ := ((1 - Complex.I)⁻¹ ^ n).re

/-- Definitional unfolding of `seqCosL`. -/
lemma seqCosL_def : seqCosL = fun n : ℕ ↦ ((1 - Complex.I)⁻¹ ^ n).re := by rfl

/-- Evaluation of `seqCosL` at index `n`. -/
@[simp]
lemma seqCosL_apply (n : ℕ) : seqCosL n = ((1 - Complex.I)⁻¹ ^ n).re := by rfl

/-- Left sequence sine: $\{a_n[\sin x]\}_L = \{\mathrm{Im}(1 - i)^{-n}\}$. -/
noncomputable def seqSinL (n : ℕ) : ℝ := ((1 - Complex.I)⁻¹ ^ n).im

/-- Definitional unfolding of `seqSinL`. -/
lemma seqSinL_def : seqSinL = fun n : ℕ ↦ ((1 - Complex.I)⁻¹ ^ n).im := by rfl

/-- Evaluation of `seqSinL` at index `n`. -/
@[simp]
lemma seqSinL_apply (n : ℕ) : seqSinL n = ((1 - Complex.I)⁻¹ ^ n).im := by rfl

/-- Link between `seqCosL` and the real part of `seqGenExpL Complex.I`. -/
theorem seqCosL_eq_re_seqGenExpL (n : ℕ) :
    seqCosL n = (seqGenExpL Complex.I n).re := by
  rw [seqCosL_apply, seqGenExpL_apply]

/-- Link between `seqSinL` and the imaginary part of `seqGenExpL Complex.I`. -/
theorem seqSinL_eq_im_seqGenExpL (n : ℕ) :
    seqSinL n = (seqGenExpL Complex.I n).im := by
  rw [seqSinL_apply, seqGenExpL_apply]

/-- Direct scaling bridge $\{a_n[\cos x]\}_L = 2^{-n} \{a_n[\cos x]\}_R$. -/
theorem seqCosL_eq_two_inv_pow_mul_seqCosR (n : ℕ) :
    seqCosL n = (2 : ℝ)⁻¹ ^ n * seqCosR n := by
  rw [seqCosL_apply, seqCosR_apply, one_sub_I_inv, mul_pow, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

/-- Direct scaling bridge $\{a_n[\sin x]\}_L = 2^{-n} \{a_n[\sin x]\}_R$. -/
theorem seqSinL_eq_two_inv_pow_mul_seqSinR (n : ℕ) :
    seqSinL n = (2 : ℝ)⁻¹ ^ n * seqSinR n := by
  rw [seqSinL_apply, seqSinR_apply, one_sub_I_inv, mul_pow, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.im_ofReal_mul]

private lemma one_sub_I_inv_pow_sub (n : ℕ) :
    (1 - Complex.I)⁻¹ ^ (n + 1) - (1 - Complex.I)⁻¹ ^ n =
      (1 - Complex.I)⁻¹ ^ (n + 1) * Complex.I := by
  have h : (1 - Complex.I)⁻¹ - 1 = (1 - Complex.I)⁻¹ * Complex.I := by
    rw [one_sub_I_inv]; ring_nf; simp [Complex.I_sq]; ring
  calc (1 - Complex.I)⁻¹ ^ (n + 1) - (1 - Complex.I)⁻¹ ^ n
      = (1 - Complex.I)⁻¹ ^ n * ((1 - Complex.I)⁻¹ - 1) := by rw [pow_succ]; ring
    _ = (1 - Complex.I)⁻¹ ^ (n + 1) * Complex.I := by rw [h, pow_succ]; ring

/-- Left differential of `seqCosL` with boundary $a_{-1}[\cos x]_L = 1$:
$\mathcal{D}_L \{a_n[\cos x]\}_L = -\{a_n[\sin x]\}_L$. -/
theorem leftDiff_seqCosL : leftDiff (1 : ℝ) seqCosL = -seqSinL := by
  ext n
  cases n with
  | zero => simp [leftDiff_zero, seqCosL_apply, seqSinL_apply]
  | succ n =>
    rw [leftDiff_succ, Pi.neg_apply, seqCosL_apply, seqCosL_apply, seqSinL_apply,
      ← Complex.sub_re, one_sub_I_inv_pow_sub, Complex.mul_I_re]

/-- Left differential of `seqSinL` with boundary $a_{-1}[\sin x]_L = -1$:
$\mathcal{D}_L \{a_n[\sin x]\}_L = \{a_n[\cos x]\}_L$. -/
theorem leftDiff_seqSinL : leftDiff (-1 : ℝ) seqSinL = seqCosL := by
  ext n
  cases n with
  | zero => simp [leftDiff_zero, seqCosL_apply, seqSinL_apply]
  | succ n =>
    rw [leftDiff_succ, seqSinL_apply, seqSinL_apply, seqCosL_apply,
      ← Complex.sub_im, one_sub_I_inv_pow_sub, Complex.mul_I_im]

/-- Convergent spiral norm identity: $\{a_n[\cos x]\}_L^2 + \{a_n[\sin x]\}_L^2 = 2^{-n}$. -/
theorem seqCosL_sq_add_seqSinL_sq (n : ℕ) : seqCosL n ^ 2 + seqSinL n ^ 2 = (2 : ℝ)⁻¹ ^ n := by
  rw [seqCosL_eq_two_inv_pow_mul_seqCosR, seqSinL_eq_two_inv_pow_mul_seqSinR]
  have hsq : ((2 : ℝ)⁻¹ ^ n * seqCosR n) ^ 2 + ((2 : ℝ)⁻¹ ^ n * seqSinR n) ^ 2 =
      ((2 : ℝ)⁻¹ ^ n) ^ 2 * (seqCosR n ^ 2 + seqSinR n ^ 2) := by ring
  rw [hsq, seqCosR_sq_add_seqSinR_sq]
  calc ((2 : ℝ)⁻¹ ^ n) ^ 2 * (2 : ℝ) ^ n
      = (2 : ℝ)⁻¹ ^ n * ((2 : ℝ)⁻¹ * 2) ^ n := by rw [sq, mul_assoc, ← mul_pow]
    _ = (2 : ℝ)⁻¹ ^ n := by norm_num

/-- Double-angle identity for `seqCosL`:
$\{a_n[\cos x]\}_L^2 - \{a_n[\sin x]\}_L^2 = \{a_{2n}[\cos x]\}_L$. -/
theorem seqCosL_two_mul (n : ℕ) : seqCosL n ^ 2 - seqSinL n ^ 2 = seqCosL (2 * n) := by
  rw [seqCosL_apply, seqSinL_apply, seqCosL_apply, show 2 * n = n + n by omega, pow_add,
    Complex.mul_re, sq, sq]

/-- Double-angle identity for `seqSinL`:
$2 \{a_n[\cos x]\}_L \{a_n[\sin x]\}_L = \{a_{2n}[\sin x]\}_L$. -/
theorem seqSinL_two_mul (n : ℕ) : 2 * seqCosL n * seqSinL n = seqSinL (2 * n) := by
  rw [seqCosL_apply, seqSinL_apply, seqSinL_apply, show 2 * n = n + n by omega, pow_add,
    Complex.mul_im]; ring

/-- Initial sample values of `{a_n[\cos x]}_L` and `{a_n[\sin x]}_L` (`main.tex:1543,1545`). -/
theorem seqCosL_seqSinL_values :
    (List.ofFn fun i : Fin 10 ↦ seqCosL i.1) =
      [1, 1 / 2, 0, -1 / 4, -1 / 4, -1 / 8, 0, 1 / 16, 1 / 16, 1 / 32] ∧
    (List.ofFn fun i : Fin 10 ↦ seqSinL i.1) =
      [0, 1 / 2, 1 / 2, 1 / 4, 0, -1 / 8, -1 / 8, -1 / 16, 0, 1 / 32] := by
  constructor <;>
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.zero_add,
      Nat.reduceAdd, seqCosL_eq_two_inv_pow_mul_seqCosR, seqSinL_eq_two_inv_pow_mul_seqSinR,
      seqCosR_eval, seqSinR_eval] <;>
    norm_num

/-- Real-valued left sequence tangent
$\{a_n[\tan x]\}_L = \{a_n[\sin x]\}_L / \{a_n[\cos x]\}_L$. -/
noncomputable def seqTanL (n : ℕ) : ℝ := seqSinL n / seqCosL n

/-- Definitional unfolding of `seqTanL`. -/
lemma seqTanL_def : seqTanL = fun n : ℕ ↦ seqSinL n / seqCosL n := by rfl

/-- Evaluation of `seqTanL` at index `n`. -/
@[simp]
lemma seqTanL_apply (n : ℕ) : seqTanL n = seqSinL n / seqCosL n := by rfl

/-- Extended-real left sequence tangent $\{a_n[\tan x]\}_L \in [-\infty, \infty]$. -/
noncomputable def seqTanL_EReal (n : ℕ) : EReal :=
  if seqCosL n = 0 then (if 0 ≤ seqSinL n then ⊤ else ⊥)
  else ((seqSinL n / seqCosL n : ℝ) : EReal)

/-- Definitional unfolding of `seqTanL_EReal`. -/
lemma seqTanL_EReal_def :
    seqTanL_EReal = fun n : ℕ ↦
      if seqCosL n = 0 then (if 0 ≤ seqSinL n then ⊤ else ⊥)
      else ((seqSinL n / seqCosL n : ℝ) : EReal) := by rfl

/-- Evaluation of `seqTanL_EReal` at index `n`. -/
@[simp]
lemma seqTanL_EReal_apply (n : ℕ) :
    seqTanL_EReal n =
      if seqCosL n = 0 then (if 0 ≤ seqSinL n then ⊤ else ⊥)
      else ((seqSinL n / seqCosL n : ℝ) : EReal) := by rfl

/-- Equality of left and right real-valued sequence tangents away from the poles
$n \equiv 2 \pmod{4}$ (`main.tex:1568`): $a_n[\tan x]_L = a_n[\tan x]_R$. -/
theorem seqTanL_eq_seqTanR {n : ℕ} (hn : n % 4 ≠ 2) : seqTanL n = seqTanR n := by
  have hcosR : seqCosR n ≠ 0 := mt (seqCosR_eq_zero_iff n).mp hn
  have hpow : (2 : ℝ)⁻¹ ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hcosL : (2 : ℝ)⁻¹ ^ n * seqCosR n ≠ 0 := mul_ne_zero hpow hcosR
  rw [seqTanL_apply, seqTanR_apply, seqSinL_eq_two_inv_pow_mul_seqSinR,
    seqCosL_eq_two_inv_pow_mul_seqCosR]
  field_simp [hcosR, hcosL]

/-- Equality of left and right extended-real sequence tangents everywhere, including `±∞` poles
(`main.tex:1568`). -/
theorem seqTanL_EReal_eq_seqTanR_EReal : seqTanL_EReal = seqTanR_EReal := by
  ext n
  rw [seqTanL_EReal_apply, seqTanR_EReal_apply, seqSinL_eq_two_inv_pow_mul_seqSinR,
    seqCosL_eq_two_inv_pow_mul_seqCosR]
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  have hne : (2 : ℝ)⁻¹ ^ n ≠ 0 := hpos.ne'
  simp only [mul_eq_zero, hne, false_or, mul_nonneg_iff_of_pos_left hpos,
    mul_div_mul_left _ _ hne]

/-- Agreement between `seqTanL_EReal` and `(seqTanL n : EReal)` away from poles
$n \equiv 2 \pmod{4}$. -/
theorem seqTanL_EReal_eq_coe {n : ℕ} (hn : n % 4 ≠ 2) :
    seqTanL_EReal n = (seqTanL n : EReal) := by
  rw [seqTanL_EReal_eq_seqTanR_EReal, seqTanL_eq_seqTanR hn, seqTanR_EReal_eq_coe hn]

/-- Sequence versions of Euler's identity: $a_4[e^{ix}]_R + 2^2 = 0$, $a_4[e^{ix}]_L + 2^{-2} =
0$, and
$a_4[e^{ix}]_L \cdot a_4[e^{ix}]_R = 1$. -/
theorem seq_euler_identity :
    seqGenExpR Complex.I 4 + (2 : ℂ) ^ 2 = 0 ∧
    seqGenExpL Complex.I 4 + (2 : ℂ)⁻¹ ^ 2 = 0 ∧
    seqGenExpL Complex.I 4 * seqGenExpR Complex.I 4 = 1 := by
  have hR : seqGenExpR Complex.I 4 = (-4 : ℂ) := by
    rw [seqGenExpR_apply]; exact one_add_I_pow_four
  have hL : seqGenExpL Complex.I 4 = (-4 : ℂ)⁻¹ := by
    rw [seqGenExpL_apply, one_sub_I_inv, mul_pow, one_add_I_pow_four]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hR]; norm_num
  · rw [hL]; norm_num
  · rw [hL, hR]; norm_num

/-- Periodic sequence cosine (`main.tex:1629`):
$a_n[\cos x]^{\mathrm{per}} =
\mathrm{sgn}(a_n[\cos x]_R)\sqrt{a_n[\cos x]_R a_n[\cos x]_L}$. -/
noncomputable def seqCosPer (n : ℕ) : ℝ :=
  Real.sign (seqCosR n) * Real.sqrt (seqCosR n * seqCosL n)

/-- Definitional unfolding of `seqCosPer`. -/
lemma seqCosPer_def :
    seqCosPer = fun n : ℕ ↦ Real.sign (seqCosR n) * Real.sqrt (seqCosR n * seqCosL n) := by rfl

/-- Evaluation of `seqCosPer` at index `n`. -/
@[simp]
lemma seqCosPer_apply (n : ℕ) :
    seqCosPer n = Real.sign (seqCosR n) * Real.sqrt (seqCosR n * seqCosL n) := by rfl

/-- Periodic sequence sine (`main.tex:1633`):
$a_n[\sin x]^{\mathrm{per}} =
\mathrm{sgn}(a_n[\sin x]_R)\sqrt{a_n[\sin x]_R a_n[\sin x]_L}$. -/
noncomputable def seqSinPer (n : ℕ) : ℝ :=
  Real.sign (seqSinR n) * Real.sqrt (seqSinR n * seqSinL n)

/-- Definitional unfolding of `seqSinPer`. -/
lemma seqSinPer_def :
    seqSinPer = fun n : ℕ ↦ Real.sign (seqSinR n) * Real.sqrt (seqSinR n * seqSinL n) := by rfl

/-- Evaluation of `seqSinPer` at index `n`. -/
@[simp]
lemma seqSinPer_apply (n : ℕ) :
    seqSinPer n = Real.sign (seqSinR n) * Real.sqrt (seqSinR n * seqSinL n) := by rfl

private lemma sign_mul_abs_self (x : ℝ) : Real.sign x * |x| = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring

private lemma sign_mul_sqrt_mul_two_inv_pow (x : ℝ) (n : ℕ) :
    Real.sign x * Real.sqrt (x * ((2 : ℝ)⁻¹ ^ n * x)) = (Real.sqrt 2)⁻¹ ^ n * x := by
  have h2 : (2 : ℝ)⁻¹ = ((Real.sqrt 2)⁻¹) ^ 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hprod : x * ((2 : ℝ)⁻¹ ^ n * x) = (x * (Real.sqrt 2)⁻¹ ^ n) ^ 2 := by
    calc x * ((2 : ℝ)⁻¹ ^ n * x) = x ^ 2 * (((Real.sqrt 2)⁻¹) ^ 2) ^ n := by rw [h2]; ring
      _ = x ^ 2 * ((Real.sqrt 2)⁻¹ ^ n) ^ 2 := by rw [pow_right_comm]
      _ = (x * (Real.sqrt 2)⁻¹ ^ n) ^ 2 := (mul_pow _ _ 2).symm
  have hnn : 0 ≤ (Real.sqrt 2)⁻¹ ^ n := by positivity
  rw [hprod, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg hnn, ← mul_assoc,
    sign_mul_abs_self, mul_comm]

private lemma exp_pi_div_four_mul_I :
    Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) = ((Real.sqrt 2 : ℂ)⁻¹) * (1 + Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have hinv : (Real.sqrt 2 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    rw [div_eq_iff (by norm_num), eq_inv_mul_iff_mul_eq₀ (by positivity),
      Real.mul_self_sqrt (by norm_num)]
  rw [hinv, Complex.ofReal_inv]; ring

private lemma seqCosPer_eq_scaled_seqCosR (n : ℕ) :
    seqCosPer n = (Real.sqrt 2)⁻¹ ^ n * seqCosR n := by
  rw [seqCosPer_apply, seqCosL_eq_two_inv_pow_mul_seqCosR]
  exact sign_mul_sqrt_mul_two_inv_pow (seqCosR n) n

private lemma seqSinPer_eq_scaled_seqSinR (n : ℕ) :
    seqSinPer n = (Real.sqrt 2)⁻¹ ^ n * seqSinR n := by
  rw [seqSinPer_apply, seqSinL_eq_two_inv_pow_mul_seqSinR]
  exact sign_mul_sqrt_mul_two_inv_pow (seqSinR n) n

private lemma exp_nat_mul_pi_div_four (n : ℕ) :
    Complex.exp (((n : ℝ) * Real.pi / 4 : ℝ) * Complex.I) =
      (((Real.sqrt 2 : ℂ)⁻¹) ^ n) * (1 + Complex.I) ^ n := by
  have harg : (((n : ℝ) * Real.pi / 4 : ℝ) : ℂ) * Complex.I =
      (n : ℂ) * ((Real.pi / 4 : ℝ) * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_nat_mul, exp_pi_div_four_mul_I, mul_pow]

/-- Exact trigonometric evaluation of `seqCosPer`:
$a_n[\cos x]^{\mathrm{per}} = \cos(n\pi/4)$ for all $n \in \mathbb{N}$. -/
theorem seqCosPer_eq_cos (n : ℕ) : seqCosPer n = Real.cos ((n : ℝ) * Real.pi / 4) := by
  rw [seqCosPer_eq_scaled_seqCosR, seqCosR_apply]
  have hre := congrArg Complex.re (exp_nat_mul_pi_div_four n)
  rw [Complex.exp_ofReal_mul_I_re, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul] at hre
  exact hre.symm

/-- Exact trigonometric evaluation of `seqSinPer`:
$a_n[\sin x]^{\mathrm{per}} = \sin(n\pi/4)$ for all $n \in \mathbb{N}$. -/
theorem seqSinPer_eq_sin (n : ℕ) : seqSinPer n = Real.sin ((n : ℝ) * Real.pi / 4) := by
  rw [seqSinPer_eq_scaled_seqSinR, seqSinR_apply]
  have him := congrArg Complex.im (exp_nat_mul_pi_div_four n)
  rw [Complex.exp_ofReal_mul_I_im, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    Complex.im_ofReal_mul] at him
  exact him.symm

/-- Period-8 recurrence for `seqCosPer`:
$a_{n+8}[\cos x]^{\mathrm{per}} = a_n[\cos x]^{\mathrm{per}}$. -/
theorem seqCosPer_add_eight (n : ℕ) : seqCosPer (n + 8) = seqCosPer n := by
  rw [seqCosPer_eq_cos, seqCosPer_eq_cos]
  have harg : ((n + 8 : ℕ) : ℝ) * Real.pi / 4 = (n : ℝ) * Real.pi / 4 + 2 * Real.pi := by
    push_cast; ring
  rw [harg, Real.cos_add_two_pi]

/-- Period-8 recurrence for `seqSinPer`:
$a_{n+8}[\sin x]^{\mathrm{per}} = a_n[\sin x]^{\mathrm{per}}$. -/
theorem seqSinPer_add_eight (n : ℕ) : seqSinPer (n + 8) = seqSinPer n := by
  rw [seqSinPer_eq_sin, seqSinPer_eq_sin]
  have harg : ((n + 8 : ℕ) : ℝ) * Real.pi / 4 = (n : ℝ) * Real.pi / 4 + 2 * Real.pi := by
    push_cast; ring
  rw [harg, Real.sin_add_two_pi]

/-- Unit-circle Pythagorean identity (Fig. `seq_cosx_sinx_per`(b)):
$(a_n[\cos x]^{\mathrm{per}})^2 + (a_n[\sin x]^{\mathrm{per}})^2 = 1$. -/
theorem seqCosPer_sq_add_seqSinPer_sq (n : ℕ) : seqCosPer n ^ 2 + seqSinPer n ^ 2 = 1 := by
  rw [seqCosPer_eq_cos, seqSinPer_eq_sin, Real.cos_sq_add_sin_sq]

/-- First 8 exact values of `seqCosPer` and `seqSinPer` (`main.tex:1631,1635`). -/
theorem seqCosPer_seqSinPer_values :
    (List.ofFn fun i : Fin 8 ↦ seqCosPer i.1) =
      [1, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2),
        -1, -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2] ∧
    (List.ofFn fun i : Fin 8 ↦ seqSinPer i.1) =
      [0, 1 / Real.sqrt 2, 1, 1 / Real.sqrt 2,
        0, -(1 / Real.sqrt 2), -1, -(1 / Real.sqrt 2)] := by
  have hinv : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    rw [div_eq_div_iff (by positivity) (by positivity), Real.mul_self_sqrt (by norm_num), one_mul]
  constructor <;>
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.zero_add,
      Nat.reduceAdd, seqCosPer_eq_cos, seqSinPer_eq_sin]
  · simp [show (2 : ℝ) * Real.pi / 4 = Real.pi / 2 by ring,
      show (3 : ℝ) * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      show (4 : ℝ) * Real.pi / 4 = Real.pi by ring,
      show (5 : ℝ) * Real.pi / 4 = Real.pi / 4 + Real.pi by ring,
      show (6 : ℝ) * Real.pi / 4 = Real.pi / 2 + Real.pi by ring,
      show (7 : ℝ) * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_add_pi, Real.cos_two_pi_sub, Real.cos_pi_div_four, hinv]
  · simp [show (2 : ℝ) * Real.pi / 4 = Real.pi / 2 by ring,
      show (3 : ℝ) * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      show (4 : ℝ) * Real.pi / 4 = Real.pi by ring,
      show (5 : ℝ) * Real.pi / 4 = Real.pi / 4 + Real.pi by ring,
      show (6 : ℝ) * Real.pi / 4 = Real.pi / 2 + Real.pi by ring,
      show (7 : ℝ) * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring,
      Real.sin_pi_sub, Real.sin_add_pi, Real.sin_two_pi_sub, Real.sin_pi_div_four, hinv]

end

end Papers.arxiv_2203_13676
