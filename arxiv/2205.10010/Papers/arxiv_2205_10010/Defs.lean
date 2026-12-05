module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some identities
   on degenerate hyperharmonic numbers", arXiv:2205.10010, https://arxiv.org/abs/2205.10010.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.CompositionalEgf
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.UmbralCalculus.DegenerateLog

/-!
# Degenerate Logarithms and Compositional Inversion with Degenerate Exponentials

Bridge lemmas for the canonical formal degenerate logarithm power series `PowerSeries.compDegLog`
(from `PaperLib.Combinatorics.UmbralCalculus.DegenerateLog`), together with real degenerate
logarithms (`degenerateLog` and `degenerateLogOneAdd`) and their mutual compositional inversion
with degenerate exponentials for Section 1 of Taekyun Kim and Dae San Kim, *Some identities on
degenerate hyperharmonic numbers* (`arXiv:2205.10010`).

## Main declarations

- `Papers.arxiv_2205_10010.coeff_compDegLog_succ_eq_descPochhammer`,
  `Papers.arxiv_2205_10010.coeff_compDegLog_succ_eq_choose`,
  `Papers.arxiv_2205_10010.derivative_compDegLog_eq_oneAddPow`,
  `Papers.arxiv_2205_10010.C_mul_compDegLog_eq_oneAddPow_sub_one`,
  `Papers.arxiv_2205_10010.coeff_compDegLog_eq_degenerateDescFactorial`,
  `Papers.arxiv_2205_10010.subst_degExp_sub_one_compDegLog`,
  `Papers.arxiv_2205_10010.subst_compDegLog_degExp_sub_one`: coefficient, derivative, scalar,
  and mutual compositional-inversion identities for the canonical formal degenerate logarithm
  `PowerSeries.compDegLog` and `PowerSeries.degExp`.
- `Papers.arxiv_2205_10010.degenerateLog`, `Papers.arxiv_2205_10010.degenerateLogOneAdd`,
  `Papers.arxiv_2205_10010.degenerateLog_degenerateExp`,
  `Papers.arxiv_2205_10010.degenerateExp_degenerateLog`: real degenerate logarithm and shifted
  form $\log_\lambda(1 + t)$, together with mutual inversion with `Real.degenerateExp`.

## Source correspondence

- `main.tex`, Section 1 (Equations `(1)`--`(3)`).

## Formalization Notes

None for Section 1.
-/

@[expose] public section

namespace Papers.arxiv_2205_10010

open Finset PowerSeries
open scoped PowerSeries
open PaperLib

/-! ### Bridge lemmas for `PowerSeries.compDegLog` and `PowerSeries.degExp` -/

section Helpers

private lemma descPochhammer_eval_succ_left {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    (descPochhammer R (k + 1)).eval a = a * (descPochhammer R k).eval (a - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, ih, descPochhammer_succ_right,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Nat.cast_succ]
    ring

private lemma prod_Ico_sub_eq_descPochhammer_eval {R : Type*} [CommRing R] (lam : R) (k : ℕ) :
    ∏ j ∈ Finset.Ico 1 (k + 1), (lam - (j : R)) = (descPochhammer R k).eval (lam - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih,
      descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast]
    push_cast
    ring

end Helpers

section FormalDegLog

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Descending-Pochhammer coefficient formula for `PowerSeries.compDegLog`:
$[X^{k+1}]\log_\lambda(1 + X) = \frac{1}{(k + 1)!} (\lambda - 1)^{\underline{k}}$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem coeff_compDegLog_succ_eq_descPochhammer (lam : R) (k : ℕ) :
    coeff (k + 1) (PowerSeries.compDegLog lam) =
      algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) *
        (descPochhammer R k).eval (lam - 1) := by
  rw [PowerSeries.coeff_compDegLog_succ, Algebra.smul_def, one_div,
    prod_Ico_sub_eq_descPochhammer_eval]

/-- In any binomial ring $R$ with an `Algebra ℚ R` structure,
$[X^{k+1}]\log_\lambda(1 + X) = \frac{1}{k + 1} \binom{\lambda - 1}{k}$. -/
theorem coeff_compDegLog_succ_eq_choose [BinomialRing R] (lam : R) (k : ℕ) :
    coeff (k + 1) (PowerSeries.compDegLog lam) =
      algebraMap ℚ R (1 / ((k : ℚ) + 1)) * Ring.choose (lam - 1) k := by
  rw [coeff_compDegLog_succ_eq_descPochhammer]
  have hdesc : (descPochhammer R k).eval (lam - 1) =
      (k.factorial : R) * Ring.choose (lam - 1) k := by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
    induction k with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_right, descPochhammer_succ_right,
        Polynomial.smeval_mul, Polynomial.eval_mul, ih, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast]; simp
  rw [hdesc, ← mul_assoc]
  congr 1
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  rw [← map_natCast (algebraMap ℚ R) k.factorial, ← map_mul]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  field_simp

/-- Formal derivative identity
$\frac{\mathrm{d}}{\mathrm{d}X}\log_\lambda(1 + X) = (1 + X)^{\lambda - 1}$ in
$R\llbracket X \rrbracket$. -/
theorem derivative_compDegLog_eq_oneAddPow (lam : R) :
    d⁄dX (PowerSeries.compDegLog lam) = oneAddPow (lam - 1) (X : R⟦X⟧) := by
  ext n
  rw [coeff_derivative, coeff_compDegLog_succ_eq_descPochhammer, coeff_oneAddPow_X]
  have h1 : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
  have hq : algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) * algebraMap ℚ R ((n : ℚ) + 1) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) := by
    rw [← map_mul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  calc
    algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
        (descPochhammer R n).eval (lam - 1) * ((n : R) + 1)
        = (algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) * algebraMap ℚ R ((n : ℚ) + 1)) *
            (descPochhammer R n).eval (lam - 1) := by rw [h1]; ring
    _ = algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          (descPochhammer R n).eval (lam - 1) := by rw [hq]

/-- Scalar identity $\lambda \cdot \log_\lambda(1 + X) = (1 + X)^\lambda - 1$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem C_mul_compDegLog_eq_oneAddPow_sub_one (lam : R) :
    C lam * PowerSeries.compDegLog lam = oneAddPow lam (X : R⟦X⟧) - 1 := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    rw [coeff_C_mul, coeff_compDegLog_succ_eq_descPochhammer, map_sub, coeff_oneAddPow_X,
      coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k), sub_zero,
      descPochhammer_eval_succ_left]
    ring

/-- Coefficient formula in terms of degenerate falling factorials (Equation `(3)` of
`arXiv:2205.10010`): for nonzero $\lambda$ in a characteristic-$0$ field $F$,
$[X^{k+1}]\log_\lambda(1 + X) = \frac{\lambda^k (1)_{k+1, 1/\lambda}}{(k + 1)!}$. -/
theorem coeff_compDegLog_eq_degenerateDescFactorial {F : Type*} [Field F] [CharZero F]
    {lam : F} (hlam : lam ≠ 0) (k : ℕ) :
    coeff (k + 1) (PowerSeries.compDegLog lam) =
      lam ^ k * degenerateDescFactorial lam⁻¹ 1 (k + 1) / ((k + 1).factorial : F) := by
  rw [PowerSeries.coeff_compDegLog_succ_eq_inv hlam k, Algebra.smul_def, map_inv₀, map_natCast,
    div_eq_inv_mul]

/-- Compositional inversion $e_\lambda(\log_\lambda(1 + X)) - 1 = X$ over any commutative
$\mathbb{Q}$-algebra $R$ (including at $\lambda = 0$). -/
theorem subst_degExp_sub_one_compDegLog (lam : R) :
    (degExp lam (1 : R) - 1).subst (PowerSeries.compDegLog lam) = (X : R⟦X⟧) := by
  have hsub := PowerSeries.hasSubst_compDegLog lam
  rw [← coe_substAlgHom hsub, map_sub, map_one, coe_substAlgHom,
    PowerSeries.subst_degExp_compDegLog, add_sub_cancel_left]

/-- Compositional inversion $\log_\lambda(e_\lambda(X)) = X$ over any commutative
$\mathbb{Q}$-algebra $R$ (including at $\lambda = 0$). -/
theorem subst_compDegLog_degExp_sub_one (lam : R) :
    (PowerSeries.compDegLog lam).subst (degExp lam (1 : R) - 1) = (X : R⟦X⟧) :=
  PowerSeries.subst_compDegLog_degExp_sub_one lam

end FormalDegLog

/-! ### Real degenerate logarithm and compositional inversion with `Real.degenerateExp` -/

section RealDegLog

/-- The real degenerate logarithm function
$\log_\lambda(t) = \frac{1}{\lambda}(t^\lambda - 1)$ for $\lambda \ne 0$, extended continuously at
$\lambda = 0$ by $\log_0(t) = \log t$. -/
noncomputable def degenerateLog (lam t : ℝ) : ℝ :=
  if lam = 0 then Real.log t else (t ^ lam - 1) / lam

/-- Unfolding identity for `degenerateLog`. -/
theorem degenerateLog_def (lam t : ℝ) :
    degenerateLog lam t = if lam = 0 then Real.log t else (t ^ lam - 1) / lam := rfl

@[simp, grind =]
theorem degenerateLog_zero_left (t : ℝ) : degenerateLog 0 t = Real.log t := by
  simp [degenerateLog_def]

/-- Evaluation formula $\log_\lambda(t) = \frac{t^\lambda - 1}{\lambda}$ for $\lambda \ne 0$. -/
theorem degenerateLog_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    degenerateLog lam t = (t ^ lam - 1) / lam := by
  simp [degenerateLog_def, hlam]

@[simp, grind =]
theorem degenerateLog_one (lam : ℝ) : degenerateLog lam 1 = 0 := by
  by_cases h : lam = 0 <;> simp [degenerateLog_def, h]

/-- The shifted real degenerate logarithm $\log_\lambda(1 + t)$. -/
noncomputable def degenerateLogOneAdd (lam t : ℝ) : ℝ :=
  degenerateLog lam (1 + t)

/-- Unfolding identity for `degenerateLogOneAdd`. -/
theorem degenerateLogOneAdd_def (lam t : ℝ) :
    degenerateLogOneAdd lam t = degenerateLog lam (1 + t) := rfl

@[simp, grind =]
theorem degenerateLogOneAdd_zero_left (t : ℝ) :
    degenerateLogOneAdd 0 t = Real.log (1 + t) := by
  simp [degenerateLogOneAdd_def]

@[simp, grind =]
theorem degenerateLogOneAdd_zero_right (lam : ℝ) : degenerateLogOneAdd lam 0 = 0 := by
  simp [degenerateLogOneAdd_def]

/-- Compositional inverse law $\log_\lambda(e_\lambda(t)) = t$ whenever $1 + \lambda t > 0$. -/
theorem degenerateLog_degenerateExp {lam t : ℝ} (hpos : 0 < 1 + lam * t) :
    degenerateLog lam (Real.degenerateExp lam 1 t) = t := by
  by_cases hlam : lam = 0
  · subst hlam; simp [Real.degenerateExp_zero_left, degenerateLog_zero_left]
  · rw [Real.degenerateExp_of_ne_zero hlam, degenerateLog_of_ne_zero hlam,
      ← Real.rpow_mul hpos.le, one_div_mul_cancel hlam, Real.rpow_one]
    field_simp [hlam]; ring

/-- Compositional inverse law $e_\lambda(\log_\lambda(t)) = t$ whenever $t > 0$. -/
theorem degenerateExp_degenerateLog {lam t : ℝ} (ht : 0 < t) :
    Real.degenerateExp lam 1 (degenerateLog lam t) = t := by
  by_cases hlam : lam = 0
  · subst hlam; simp [Real.degenerateExp_zero_left, degenerateLog_zero_left, Real.exp_log ht]
  · rw [degenerateLog_of_ne_zero hlam, Real.degenerateExp_of_ne_zero hlam]
    have hbase : 1 + lam * ((t ^ lam - 1) / lam) = t ^ lam := by
      field_simp [hlam]; ring
    rw [hbase, ← Real.rpow_mul ht.le, mul_one_div_cancel hlam, Real.rpow_one]

end RealDegLog

end Papers.arxiv_2205_10010
