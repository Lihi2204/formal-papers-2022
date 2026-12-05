module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, "A new Approach
   to fully degenerate Bernoulli numbers and polynomials", arXiv:2203.03855,
   https://arxiv.org/abs/2203.03855. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Shifted Differential Operators and Doubly Indexed Degenerate Sequences

Formalization under standard Lean axioms of the formal power-series differential operator
calculus, smooth real-function operator expansion, and doubly indexed degenerate recurrence
sequences from Section 2 of Taekyun Kim and Dae San Kim, *"A new Approach to fully degenerate
Bernoulli numbers and polynomials"* (`arXiv:2203.03855v1`).

Given a commutative ring $R$ and parameter $\lambda \in R$, we construct the linear operators
$(X - 1)\frac{d}{dX}$, $r + (X - 1)\frac{d}{dX}$, and $(X - 1)^m \left(\frac{d}{dX}\right)^m$ in
the noncommutative endomorphism algebra $\mathrm{End}_R(R\llbracket X \rrbracket)$, evaluate the
degenerate falling Pochhammer polynomials $(T)_{n, \lambda}$ on endomorphisms via polynomial
evaluation, establish the Chu--Vandermonde operator shift identity and the normal-ordered Stirling
expansion, and prove the parallel smooth calculus formula on $C^\infty(\mathbb{R}, \mathbb{R})$.
We then formalize the doubly indexed sequences $a_\lambda(n, m)$, $b_\lambda(n, m)$, and
$a_\lambda^{(r)}(n, m)$ together with their ordinary generating series $g_n(t, \lambda)$,
$g_n^*(t, \lambda)$, and $g_n^{(r)}(t, \lambda)$ and derive the closed-form evaluation of
$a_\lambda(n, 0)$ in terms of degenerate Stirling numbers of the second kind and the initial row.

## Main declarations

- `Papers.arxiv_2203_03855.shiftDerivOp`, `Papers.arxiv_2203_03855.shiftDerivAddOp`,
  `Papers.arxiv_2203_03855.mulShiftIterDerivOp`, `Papers.arxiv_2203_03855.opDegDescFactorial`:
  formal differential operators $(X - 1)\frac{d}{dX}$, $r + (X - 1)\frac{d}{dX}$,
  $(X - 1)^m \left(\frac{d}{dX}\right)^m$, and operator degenerate falling factorials
  $(T)_{n, \lambda}$ on $R\llbracket X \rrbracket$.
- `Papers.arxiv_2203_03855.commute_shiftDerivOp_sub`,
  `Papers.arxiv_2203_03855.commute_shiftDerivAddOp_sub`,
  `Papers.arxiv_2203_03855.degenerateDescPochhammer_comp_C_add_X`,
  `Papers.arxiv_2203_03855.opDegDescFactorial_add_scalar`: pairwise commutation of linear shift
  factors and polynomial/operator Chu--Vandermonde identities.
- `Papers.arxiv_2203_03855.aeval_shiftDerivOp_descPochhammer`,
  `Papers.arxiv_2203_03855.opDegDescFactorial_shiftDerivOp`,
  `Papers.arxiv_2203_03855.opDegDescFactorial_shiftDerivOp_real`,
  `Papers.arxiv_2203_03855.realShiftDerivDegDesc`,
  `Papers.arxiv_2203_03855.realShiftDerivDegDesc_eq_sum_iteratedDeriv`: normal-ordered expansion
  of $\left((t - 1)\frac{d}{dt}\right)_{k, \lambda}$ on formal power series and smooth functions
  $\mathbb{R} \to \mathbb{R}$.
- `Papers.arxiv_2203_03855.seqA`, `Papers.arxiv_2203_03855.genFunA`,
  `Papers.arxiv_2203_03855.seqB`, `Papers.arxiv_2203_03855.genFunB`,
  `Papers.arxiv_2203_03855.seqAR`, `Papers.arxiv_2203_03855.genFunAR`: doubly indexed
  degenerate sequences and their ordinary generating series.
- `Papers.arxiv_2203_03855.genFunA_eq_opDegDescFactorial`,
  `Papers.arxiv_2203_03855.genFunA_eq_sum_degenerateStirlingSecond`,
  `Papers.arxiv_2203_03855.seqA_zero_right`, `Papers.arxiv_2203_03855.degSeq_zero_of_recA`,
  `Papers.arxiv_2203_03855.genFunB_eq_opDegDescFactorial`,
  `Papers.arxiv_2203_03855.genFunB_eq_sum_choose`,
  `Papers.arxiv_2203_03855.genFunAR_eq_opDegDescFactorial`,
  `Papers.arxiv_2203_03855.genFunAR_eq_sum_choose`: generating-series operator identities and
  initial-row closed formula for $a_\lambda(n, 0)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2203.03855v1`, Section 2):

- `\eqref{12}`--`\eqref{13}`: `seqA`, `seqA_zero`, `seqA_succ`, `eq_seqA_of_rec`, `genFunA`,
  `genFunA_def`, `coeff_genFunA`, `constantCoeff_genFunA`.
- `\eqref{14}`--`\eqref{16}` and commutation remark (lines 182--187): `shiftDerivOp`,
  `opDegDescFactorial`, `commute_shiftDerivOp_sub`, `commute_shiftDerivAddOp_sub`, `genFunA_succ`,
  `genFunA_succ_succ`, `genFunA_eq_opDegDescFactorial`.
- Lemma 1 (`\eqref{17}`--`\eqref{18}`): `mulShiftIterDerivOp`, `constantCoeff_iter_derivative`,
  `constantCoeff_mulShiftIterDerivOp`, `aeval_shiftDerivOp_descPochhammer`,
  `opDegDescFactorial_shiftDerivOp`, `opDegDescFactorial_shiftDerivOp_real`,
  `realShiftDerivDegDesc`, `realShiftDerivDegDesc_eq_sum_iteratedDeriv`.
- `\eqref{19}`--`\eqref{20}` and Theorem 2: `genFunA_eq_sum_degenerateStirlingSecond`,
  `seqA_zero_right`, `degSeq_zero_of_recA_ring`, `degSeq_zero_of_recA`.
- `\eqref{22}`--`\eqref{26}`: `seqB`, `eq_seqB_of_rec`, `genFunB`, `shiftDerivAddOp`,
  `opDegDescFactorial_add_scalar`, `genFunB_succ`, `genFunB_eq_opDegDescFactorial`,
  `genFunB_eq_sum_choose`, `genFunB_eq_sum_choose_mulShiftIterDerivOp`.
- `\eqref{29}`--`\eqref{31}` (first two lines): `seqAR`, `eq_seqAR_of_rec`, `genFunAR`,
  `seqAR_zero_eq_seqA`, `genFunAR_zero_eq_genFunA`, `seqAR_one_eq_seqB`,
  `genFunAR_one_eq_genFunB`, `genFunAR_succ`, `genFunAR_eq_opDegDescFactorial`,
  `genFunAR_eq_sum_choose`, `genFunAR_eq_sum_choose_mulShiftIterDerivOp`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Polynomial
open scoped ContDiff PowerSeries

namespace Papers.arxiv_2203_03855

/-! ### Formal differential operators on univariate power series -/

section FormalOperators

/-- The formal linear differential operator $(X - 1)\frac{d}{dX}$ on $R\llbracket X \rrbracket$
over a commutative ring $R$. -/
noncomputable def shiftDerivOp (R : Type*) [CommRing R] : Module.End R R⟦X⟧ :=
  (LinearMap.mulLeft R (PowerSeries.X - 1)).comp (PowerSeries.derivative (R := R)).toLinearMap

/-- Unfolding identity for `shiftDerivOp`. -/
theorem shiftDerivOp_def (R : Type*) [CommRing R] :
    shiftDerivOp R =
      (LinearMap.mulLeft R (PowerSeries.X - 1)).comp
        (PowerSeries.derivative (R := R)).toLinearMap :=
  rfl

/-- Pointwise evaluation of `shiftDerivOp` on a formal power series
$f \in R\llbracket X \rrbracket$. -/
@[simp, grind =]
theorem shiftDerivOp_apply {R : Type*} [CommRing R] (f : R⟦X⟧) :
    shiftDerivOp R f = (PowerSeries.X - 1) * PowerSeries.derivative f :=
  rfl

/-- The shifted formal linear differential operator $r + (X - 1)\frac{d}{dX}$ on
$R\llbracket X \rrbracket$ over a commutative ring $R$. -/
noncomputable def shiftDerivAddOp (R : Type*) [CommRing R] (r : R) : Module.End R R⟦X⟧ :=
  algebraMap R (Module.End R R⟦X⟧) r + shiftDerivOp R

/-- Unfolding identity for `shiftDerivAddOp`. -/
theorem shiftDerivAddOp_def (R : Type*) [CommRing R] (r : R) :
    shiftDerivAddOp R r = algebraMap R (Module.End R R⟦X⟧) r + shiftDerivOp R :=
  rfl

/-- Pointwise evaluation of `shiftDerivAddOp` on a formal power series
$f \in R\llbracket X \rrbracket$. -/
@[simp, grind =]
theorem shiftDerivAddOp_apply {R : Type*} [CommRing R] (r : R) (f : R⟦X⟧) :
    shiftDerivAddOp R r f = r • f + (PowerSeries.X - 1) * PowerSeries.derivative f :=
  rfl

/-- At shift $r = 0$, `shiftDerivAddOp` reduces to `shiftDerivOp`. -/
@[simp, grind =]
theorem shiftDerivAddOp_zero (R : Type*) [CommRing R] :
    shiftDerivAddOp R 0 = shiftDerivOp R := by
  simp [shiftDerivAddOp_def]

/-- The $m$-th normal-ordered formal differential operator
$(X - 1)^m \left(\frac{d}{dX}\right)^m$ on $R\llbracket X \rrbracket$. -/
noncomputable def mulShiftIterDerivOp (R : Type*) [CommRing R] (m : ℕ) : Module.End R R⟦X⟧ :=
  (LinearMap.mulLeft R ((PowerSeries.X - 1) ^ m)).comp
    ((PowerSeries.derivative (R := R)).toLinearMap ^ m)

/-- Unfolding identity for `mulShiftIterDerivOp`. -/
theorem mulShiftIterDerivOp_def (R : Type*) [CommRing R] (m : ℕ) :
    mulShiftIterDerivOp R m =
      (LinearMap.mulLeft R ((PowerSeries.X - 1) ^ m)).comp
        ((PowerSeries.derivative (R := R)).toLinearMap ^ m) :=
  rfl

/-- Pointwise evaluation of `mulShiftIterDerivOp` on a formal power series. -/
theorem mulShiftIterDerivOp_apply {R : Type*} [CommRing R] (m : ℕ) (f : R⟦X⟧) :
    mulShiftIterDerivOp R m f =
      (PowerSeries.X - 1) ^ m * (((PowerSeries.derivative (R := R)).toLinearMap ^ m) f) :=
  rfl

/-- Order-$0$ evaluation `mulShiftIterDerivOp R 0 = 1`. -/
@[simp, grind =]
theorem mulShiftIterDerivOp_zero (R : Type*) [CommRing R] :
    mulShiftIterDerivOp R 0 = 1 := by
  ext f
  simp [mulShiftIterDerivOp_def]

/-- Successor evaluation of `mulShiftIterDerivOp` separating the outer derivative step. -/
theorem mulShiftIterDerivOp_succ_apply {R : Type*} [CommRing R] (m : ℕ) (f : R⟦X⟧) :
    mulShiftIterDerivOp R (m + 1) f =
      (PowerSeries.X - 1) ^ (m + 1) *
        PowerSeries.derivative (((PowerSeries.derivative (R := R)).toLinearMap ^ m) f) := by
  rw [mulShiftIterDerivOp_apply, pow_succ' (PowerSeries.derivative (R := R)).toLinearMap m,
    mul_apply_eq_comp]
  rfl

/-- Coefficient action of $(X - 1)\frac{d}{dX}$ on $f \in R\llbracket X \rrbracket$:
$\left[X^m\right]\left((X - 1) f'(X)\right) = m\left[X^m\right]f - (m + 1)\left[X^{m+1}\right]f$. -/
theorem coeff_shiftDerivOp {R : Type*} [CommRing R] (f : R⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m (shiftDerivOp R f) =
      (m : R) * PowerSeries.coeff m f - ((m + 1 : ℕ) : R) * PowerSeries.coeff (m + 1) f := by
  rw [shiftDerivOp_apply, sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative]
  cases m with
  | zero =>
    simp [PowerSeries.coeff_zero_X_mul]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- Coefficient action of $r + (X - 1)\frac{d}{dX}$ on $f \in R\llbracket X \rrbracket$. -/
theorem coeff_shiftDerivAddOp {R : Type*} [CommRing R] (r : R) (f : R⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m (shiftDerivAddOp R r f) =
      ((m : R) + r) * PowerSeries.coeff m f -
        ((m + 1 : ℕ) : R) * PowerSeries.coeff (m + 1) f := by
  rw [shiftDerivAddOp_def, LinearMap.add_apply, map_add, Module.algebraMap_end_apply,
    PowerSeries.coeff_smul, smul_eq_mul, coeff_shiftDerivOp]
  ring

private lemma iter_derivative_toLinearMap_apply {R : Type*} [CommRing R] (m : ℕ) (f : R⟦X⟧) :
    (((PowerSeries.derivative (R := R)).toLinearMap ^ m) f) =
      (PowerSeries.derivative (R := R))^[m] f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply', ih]
    rfl

/-- The constant term of the $m$-th formal derivative of $f \in R\llbracket X \rrbracket$ equals
$m!$ times the $m$-th coefficient of $f$. -/
theorem constantCoeff_iter_derivative {R : Type*} [CommRing R] (m : ℕ) (f : R⟦X⟧) :
    PowerSeries.constantCoeff (((PowerSeries.derivative (R := R)).toLinearMap ^ m) f) =
      (m.factorial : R) * PowerSeries.coeff m f := by
  rw [iter_derivative_toLinearMap_apply, PowerSeries.constantCoeff_iterate_derivative]

/-- Evaluating $(X - 1)^m \left(\frac{d}{dX}\right)^m f$ at $X = 0$ yields
$(-1)^m m! \left[X^m\right] f$. -/
theorem constantCoeff_mulShiftIterDerivOp {R : Type*} [CommRing R] (m : ℕ) (f : R⟦X⟧) :
    PowerSeries.constantCoeff (mulShiftIterDerivOp R m f) =
      (-1 : R) ^ m * (m.factorial : R) * PowerSeries.coeff m f := by
  rw [mulShiftIterDerivOp_apply, map_mul, map_pow, map_sub, PowerSeries.constantCoeff_X,
    map_one, zero_sub, constantCoeff_iter_derivative, mul_assoc]

/-- The operator degenerate falling factorial $(T)_{n, \lambda}$ of an $R$-linear endomorphism
$T \in \mathrm{End}_R(R\llbracket X \rrbracket)$, defined by evaluating the degenerate falling
Pochhammer polynomial $(X)_{n, \lambda} \in R[X]$ at $T$. -/
noncomputable def opDegDescFactorial {R : Type*} [CommRing R] (lam : R)
    (T : Module.End R R⟦X⟧) (n : ℕ) : Module.End R R⟦X⟧ :=
  Polynomial.aeval T (degenerateDescPochhammer R lam n)

/-- Unfolding identity for `opDegDescFactorial`. -/
theorem opDegDescFactorial_def {R : Type*} [CommRing R] (lam : R)
    (T : Module.End R R⟦X⟧) (n : ℕ) :
    opDegDescFactorial lam T n = Polynomial.aeval T (degenerateDescPochhammer R lam n) :=
  rfl

/-- Order-$0$ evaluation $(T)_{0, \lambda} = 1$. -/
@[simp, grind =]
theorem opDegDescFactorial_zero {R : Type*} [CommRing R] (lam : R) (T : Module.End R R⟦X⟧) :
    opDegDescFactorial lam T 0 = 1 := by
  simp [opDegDescFactorial_def]

/-- Order-$1$ evaluation $(T)_{1, \lambda} = T$. -/
@[simp, grind =]
theorem opDegDescFactorial_one {R : Type*} [CommRing R] (lam : R) (T : Module.End R R⟦X⟧) :
    opDegDescFactorial lam T 1 = T := by
  simp [opDegDescFactorial_def]

/-- Right-factor successor recurrence $(T)_{n + 1, \lambda} = (T)_{n, \lambda}(T - n\lambda)$. -/
theorem opDegDescFactorial_succ_right {R : Type*} [CommRing R] (lam : R)
    (T : Module.End R R⟦X⟧) (n : ℕ) :
    opDegDescFactorial lam T (n + 1) =
      opDegDescFactorial lam T n * (T - algebraMap R (Module.End R R⟦X⟧) ((n : R) * lam)) := by
  rw [opDegDescFactorial_def, degenerateDescPochhammer_succ, map_mul, map_sub, Polynomial.aeval_X,
    Polynomial.aeval_C, ← opDegDescFactorial_def]

/-- Left-factor successor recurrence $(T)_{n + 1, \lambda} = (T - n\lambda)(T)_{n, \lambda}$. -/
theorem opDegDescFactorial_succ_left {R : Type*} [CommRing R] (lam : R)
    (T : Module.End R R⟦X⟧) (n : ℕ) :
    opDegDescFactorial lam T (n + 1) =
      (T - algebraMap R (Module.End R R⟦X⟧) ((n : R) * lam)) * opDegDescFactorial lam T n := by
  rw [opDegDescFactorial_def, degenerateDescPochhammer_succ, mul_comm, map_mul, map_sub,
    Polynomial.aeval_X, Polynomial.aeval_C, ← opDegDescFactorial_def]

private lemma commute_sub_algebraMap {R : Type*} [CommRing R] (T : Module.End R R⟦X⟧)
    (a b : R) :
    Commute (T - algebraMap R (Module.End R R⟦X⟧) a)
      (T - algebraMap R (Module.End R R⟦X⟧) b) := by
  have ha : T - algebraMap R (Module.End R R⟦X⟧) a = Polynomial.aeval T (X - C a) := by simp
  have hb : T - algebraMap R (Module.End R R⟦X⟧) b = Polynomial.aeval T (X - C b) := by simp
  rw [ha, hb, Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]

/-- Linear shift factors $(X - 1)\frac{d}{dX} - i\lambda$ and $(X - 1)\frac{d}{dX} - j\lambda$
commute in $\mathrm{End}_R(R\llbracket X \rrbracket)$ for all $i, j \in \mathbb{N}$. -/
theorem commute_shiftDerivOp_sub {R : Type*} [CommRing R] (lam : R) (i j : ℕ) :
    Commute (shiftDerivOp R - algebraMap R (Module.End R R⟦X⟧) ((i : R) * lam))
      (shiftDerivOp R - algebraMap R (Module.End R R⟦X⟧) ((j : R) * lam)) :=
  commute_sub_algebraMap (shiftDerivOp R) ((i : R) * lam) ((j : R) * lam)

/-- Linear shift factors $r + (X - 1)\frac{d}{dX} - i\lambda$ and
$r + (X - 1)\frac{d}{dX} - j\lambda$ commute in $\mathrm{End}_R(R\llbracket X \rrbracket)$ for all
$i, j \in \mathbb{N}$. -/
theorem commute_shiftDerivAddOp_sub {R : Type*} [CommRing R] (lam r : R) (i j : ℕ) :
    Commute (shiftDerivAddOp R r - algebraMap R (Module.End R R⟦X⟧) ((i : R) * lam))
      (shiftDerivAddOp R r - algebraMap R (Module.End R R⟦X⟧) ((j : R) * lam)) :=
  commute_sub_algebraMap (shiftDerivAddOp R r) ((i : R) * lam) ((j : R) * lam)

/-- Polynomial Chu--Vandermonde shift identity
$(X + r)_{n, \lambda} = \sum_{k=0}^{n} \binom{n}{k} (r)_{n - k, \lambda} (X)_{k, \lambda}$
in $R[X]$ over any commutative ring $R$. -/
theorem degenerateDescPochhammer_comp_C_add_X {R : Type*} [CommRing R] (lam r : R) (n : ℕ) :
    (degenerateDescPochhammer R lam n).comp (Polynomial.C r + Polynomial.X) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k : R) * degenerateDescFactorial lam r (n - k)) *
          degenerateDescPochhammer R lam k := by
  have hcomp : (degenerateDescPochhammer R lam n).comp (C r + X) =
      degenerateDescFactorial (C lam) ((X : R[X]) + C r) n := by
    have h := aeval_degenerateDescPochhammer lam ((X : R[X]) + C r) n
    rw [Polynomial.aeval_def, Polynomial.algebraMap_eq] at h
    rw [add_comm (C r) X]
    exact h
  have hx : ∀ k, degenerateDescFactorial (C lam) (X : R[X]) k =
      degenerateDescPochhammer R lam k := fun k ↦ by
    have h := aeval_degenerateDescPochhammer lam (X : R[X]) k
    rw [Polynomial.aeval_X_left_apply, Polynomial.algebraMap_eq] at h
    exact h.symm
  rw [hcomp, degenerateDescFactorial_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hx, ← RingHom.map_degenerateDescFactorial C lam r (n - k), map_mul, map_natCast]
  ring

/-- Operator Chu--Vandermonde shift identity
$(r + T)_{n, \lambda} = \sum_{k=0}^{n} \binom{n}{k} (r)_{n - k, \lambda} (T)_{k, \lambda}$
in $\mathrm{End}_R(R\llbracket X \rrbracket)$ over any commutative ring $R$. -/
theorem opDegDescFactorial_add_scalar {R : Type*} [CommRing R] (lam r : R)
    (T : Module.End R R⟦X⟧) (n : ℕ) :
    opDegDescFactorial lam (algebraMap R (Module.End R R⟦X⟧) r + T) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) •
          (degenerateDescFactorial lam r (n - k) • opDegDescFactorial lam T k) := by
  have h := congrArg (Polynomial.aeval T) (degenerateDescPochhammer_comp_C_add_X lam r n)
  rw [Polynomial.aeval_comp, map_add, Polynomial.aeval_C, Polynomial.aeval_X,
    ← opDegDescFactorial_def, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [map_mul, Polynomial.aeval_C, ← opDegDescFactorial_def, ← Algebra.smul_def, mul_smul]

end FormalOperators

/-! ### Normal-ordered Stirling expansion on power series and smooth real functions -/

section NormalOrdering

private lemma mul_natCast_pow_pred {A : Type*} [CommSemiring A] (u : A) (m : ℕ) :
    u * ((m : A) * u ^ (m - 1)) = (m : A) * u ^ m := by
  cases m with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel, ← mul_assoc, mul_comm u, mul_assoc, ← pow_succ']

/-- Evaluating the classical falling Pochhammer polynomial $X^{\underline{m}}$ at
$(X - 1)\frac{d}{dX}$ yields the normal-ordered operator $(X - 1)^m \left(\frac{d}{dX}\right)^m$
on $R\llbracket X \rrbracket$. -/
theorem aeval_shiftDerivOp_descPochhammer {R : Type*} [CommRing R] (m : ℕ) :
    Polynomial.aeval (shiftDerivOp R) (descPochhammer R m) = mulShiftIterDerivOp R m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, mul_comm, map_mul, map_sub, Polynomial.aeval_X,
      ← Polynomial.C_eq_natCast, Polynomial.aeval_C, ih]
    apply LinearMap.ext
    intro f
    rw [mul_apply_eq_comp, LinearMap.sub_apply, shiftDerivOp_apply, mulShiftIterDerivOp_apply,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_pow,
      map_sub, PowerSeries.derivative_X, PowerSeries.derivative_one, sub_zero, mul_one,
      Module.algebraMap_end_apply, Algebra.smul_def, map_natCast,
      mulShiftIterDerivOp_succ_apply]
    have hpow := mul_natCast_pow_pred (PowerSeries.X - 1 : R⟦X⟧) m
    calc
      (PowerSeries.X - 1) *
            ((PowerSeries.X - 1) ^ m *
                PowerSeries.derivative (((PowerSeries.derivative (R := R)).toLinearMap ^ m) f) +
              (((PowerSeries.derivative (R := R)).toLinearMap ^ m) f) *
                ((m : R⟦X⟧) * (PowerSeries.X - 1) ^ (m - 1))) -
          (m : R⟦X⟧) *
            ((PowerSeries.X - 1) ^ m * (((PowerSeries.derivative (R := R)).toLinearMap ^ m) f))
        = (PowerSeries.X - 1) ^ (m + 1) *
              PowerSeries.derivative (((PowerSeries.derivative (R := R)).toLinearMap ^ m) f) +
            (((PowerSeries.derivative (R := R)).toLinearMap ^ m) f) *
              ((PowerSeries.X - 1) * ((m : R⟦X⟧) * (PowerSeries.X - 1) ^ (m - 1))) -
            (m : R⟦X⟧) *
              ((PowerSeries.X - 1) ^ m *
                (((PowerSeries.derivative (R := R)).toLinearMap ^ m) f)) := by
          rw [pow_succ']
          ring
      _ = (PowerSeries.X - 1) ^ (m + 1) *
            PowerSeries.derivative (((PowerSeries.derivative (R := R)).toLinearMap ^ m) f) := by
          rw [hpow]
          ring

/-- Normal-ordered degenerate Stirling expansion of the formal differential operator
$\left((X - 1)\frac{d}{dX}\right)_{k, \lambda} =
\sum_{m=0}^{k} S_{2, \lambda}(k, m) (X - 1)^m \left(\frac{d}{dX}\right)^m$
in $\mathrm{End}_R(R\llbracket X \rrbracket)$ over any commutative ring $R$. -/
theorem opDegDescFactorial_shiftDerivOp {R : Type*} [CommRing R] (lam : R) (k : ℕ) :
    opDegDescFactorial lam (shiftDerivOp R) k =
      ∑ m ∈ Finset.range (k + 1),
        degenerateStirlingSecond lam k m • mulShiftIterDerivOp R m := by
  rw [opDegDescFactorial_def, degenerateDescPochhammer_eq_sum_degenerateStirlingSecond, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, aeval_shiftDerivOp_descPochhammer, ← Algebra.smul_def]

/-- Specialization of `opDegDescFactorial_shiftDerivOp` to formal power series over $\mathbb{R}$. -/
theorem opDegDescFactorial_shiftDerivOp_real (lam : ℝ) (k : ℕ) :
    opDegDescFactorial lam (shiftDerivOp ℝ) k =
      ∑ m ∈ Finset.range (k + 1),
        degenerateStirlingSecond lam k m • mulShiftIterDerivOp ℝ m :=
  opDegDescFactorial_shiftDerivOp lam k

/-- Recursive action of the degenerate falling-factorial differential operator
$\left((t - 1)\frac{d}{dt}\right)_{k, \lambda}$ on real functions
$f : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def realShiftDerivDegDesc (lam : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | k + 1, f => fun t ↦
      (t - 1) * deriv (realShiftDerivDegDesc lam k f) t -
        (k : ℝ) * lam * realShiftDerivDegDesc lam k f t

/-- Order-$0$ evaluation of `realShiftDerivDegDesc`. -/
@[simp, grind =]
theorem realShiftDerivDegDesc_zero (lam : ℝ) (f : ℝ → ℝ) :
    realShiftDerivDegDesc lam 0 f = f :=
  rfl

/-- Successor recurrence of `realShiftDerivDegDesc`. -/
theorem realShiftDerivDegDesc_succ (lam : ℝ) (k : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    realShiftDerivDegDesc lam (k + 1) f t =
      (t - 1) * deriv (realShiftDerivDegDesc lam k f) t -
        (k : ℝ) * lam * realShiftDerivDegDesc lam k f t :=
  rfl

private lemma hasDerivAt_sub_one_pow (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s - 1) ^ m) ((m : ℝ) * (t - 1) ^ (m - 1)) t := by
  simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).fun_pow m

/-- Smooth calculus normal-ordered expansion
$\left((t - 1)\frac{d}{dt}\right)_{k, \lambda} f(t) =
\sum_{m=0}^{k} S_{2, \lambda}(k, m) (t - 1)^m f^{(m)}(t)$
for every $C^\infty$ function $f : \mathbb{R} \to \mathbb{R}$. -/
theorem realShiftDerivDegDesc_eq_sum_iteratedDeriv (lam : ℝ) (k : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    realShiftDerivDegDesc lam k f t =
      ∑ m ∈ Finset.range (k + 1),
        degenerateStirlingSecond lam k m * (t - 1) ^ m * iteratedDeriv m f t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hfun : realShiftDerivDegDesc lam k f = fun s ↦
        ∑ m ∈ Finset.range (k + 1),
          degenerateStirlingSecond lam k m * (s - 1) ^ m * iteratedDeriv m f s :=
      funext ih
    have hderiv_term : ∀ m ∈ Finset.range (k + 1),
        HasDerivAt
          (fun s ↦ degenerateStirlingSecond lam k m * (s - 1) ^ m * iteratedDeriv m f s)
          (degenerateStirlingSecond lam k m *
            (((m : ℝ) * (t - 1) ^ (m - 1)) * iteratedDeriv m f t +
              (t - 1) ^ m * iteratedDeriv (m + 1) f t)) t := by
      intro m _
      have hm_lt : (m : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m)
      have hdm : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f t) t := by
        rw [iteratedDeriv_succ]
        exact (hf.differentiable_iteratedDeriv m hm_lt).differentiableAt.hasDerivAt
      simpa [mul_assoc] using ((hasDerivAt_sub_one_pow m t).mul hdm).const_mul
        (degenerateStirlingSecond lam k m)
    have hderiv : deriv (realShiftDerivDegDesc lam k f) t =
        ∑ m ∈ Finset.range (k + 1),
          degenerateStirlingSecond lam k m *
            (((m : ℝ) * (t - 1) ^ (m - 1)) * iteratedDeriv m f t +
              (t - 1) ^ m * iteratedDeriv (m + 1) f t) := by
      rw [hfun]
      exact (HasDerivAt.fun_sum hderiv_term).deriv
    rw [realShiftDerivDegDesc_succ, hderiv, ih t, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    have hterm : ∀ m ∈ Finset.range (k + 1),
        (t - 1) * (degenerateStirlingSecond lam k m *
            (((m : ℝ) * (t - 1) ^ (m - 1)) * iteratedDeriv m f t +
              (t - 1) ^ m * iteratedDeriv (m + 1) f t)) -
          (k : ℝ) * lam *
            (degenerateStirlingSecond lam k m * (t - 1) ^ m * iteratedDeriv m f t) =
        ((m : ℝ) - (k : ℝ) * lam) * degenerateStirlingSecond lam k m *
            (t - 1) ^ m * iteratedDeriv m f t +
          degenerateStirlingSecond lam k m *
            (t - 1) ^ (m + 1) * iteratedDeriv (m + 1) f t := by
      intro m _
      have hp := mul_natCast_pow_pred (t - 1) m
      calc
        (t - 1) * (degenerateStirlingSecond lam k m *
              (((m : ℝ) * (t - 1) ^ (m - 1)) * iteratedDeriv m f t +
                (t - 1) ^ m * iteratedDeriv (m + 1) f t)) -
            (k : ℝ) * lam *
              (degenerateStirlingSecond lam k m * (t - 1) ^ m * iteratedDeriv m f t)
          = degenerateStirlingSecond lam k m *
                ((t - 1) * ((m : ℝ) * (t - 1) ^ (m - 1))) * iteratedDeriv m f t +
              degenerateStirlingSecond lam k m *
                ((t - 1) * (t - 1) ^ m) * iteratedDeriv (m + 1) f t -
              (k : ℝ) * lam *
                (degenerateStirlingSecond lam k m * (t - 1) ^ m * iteratedDeriv m f t) := by
            ring
        _ = ((m : ℝ) - (k : ℝ) * lam) * degenerateStirlingSecond lam k m *
              (t - 1) ^ m * iteratedDeriv m f t +
            degenerateStirlingSecond lam k m *
              (t - 1) ^ (m + 1) * iteratedDeriv (m + 1) f t := by
            rw [hp, ← pow_succ']
            ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hshift :
        ∑ m ∈ Finset.range (k + 1),
            ((m : ℝ) - (k : ℝ) * lam) * degenerateStirlingSecond lam k m *
              (t - 1) ^ m * iteratedDeriv m f t =
          ∑ j ∈ Finset.range (k + 1),
            ((j + 1 : ℝ) - (k : ℝ) * lam) * degenerateStirlingSecond lam k (j + 1) *
              (t - 1) ^ (j + 1) * iteratedDeriv (j + 1) f t := by
      have htop : (((k + 1 : ℕ) : ℝ) - (k : ℝ) * lam) * degenerateStirlingSecond lam k (k + 1) *
          (t - 1) ^ (k + 1) * iteratedDeriv (k + 1) f t = 0 := by
        simp [degenerateStirlingSecond_eq_zero_of_lt lam k.lt_succ_self]
      have hbot : (((0 : ℕ) : ℝ) - (k : ℝ) * lam) * degenerateStirlingSecond lam k 0 *
          (t - 1) ^ 0 * iteratedDeriv 0 f t = 0 := by
        cases k <;> simp
      rw [← add_zero (∑ m ∈ Finset.range (k + 1), _), ← htop,
        ← Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ' _ (k + 1), hbot, add_zero]
      push_cast
      rfl
    rw [hshift, ← Finset.sum_add_distrib, Finset.sum_range_succ' _ (k + 1)]
    simp only [degenerateStirlingSecond_succ_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [degenerateStirlingSecond_succ_succ]
    ring

end NormalOrdering

/-! ### Doubly indexed degenerate sequences and generating series -/

section DoublyIndexedSequences

variable {R : Type*} [CommRing R]

/-- The doubly indexed degenerate sequence $a_\lambda(n, m)$ generated from initial row `a0` by
$a_\lambda(n + 1, m) = m\, a_\lambda(n, m) - (m + 1)\, a_\lambda(n, m + 1) -
n\lambda\, a_\lambda(n, m)$. -/
def seqA (lam : R) (a0 : ℕ → R) : ℕ → ℕ → R
  | 0, m => a0 m
  | n + 1, m =>
      (m : R) * seqA lam a0 n m - ((m + 1 : ℕ) : R) * seqA lam a0 n (m + 1) -
        (n : R) * lam * seqA lam a0 n m

/-- Initial-row evaluation $a_\lambda(0, m) = a_0(m)$ of `seqA`. -/
@[simp, grind =]
theorem seqA_zero (lam : R) (a0 : ℕ → R) (m : ℕ) :
    seqA lam a0 0 m = a0 m :=
  rfl

/-- Successor recurrence of `seqA`. -/
theorem seqA_succ (lam : R) (a0 : ℕ → R) (n m : ℕ) :
    seqA lam a0 (n + 1) m =
      (m : R) * seqA lam a0 n m - ((m + 1 : ℕ) : R) * seqA lam a0 n (m + 1) -
        (n : R) * lam * seqA lam a0 n m :=
  rfl

/-- The $n$-th ordinary generating series
$g_n(X, \lambda) = \sum_{m=0}^{\infty} a_\lambda(n, m) X^m$ of `seqA`. -/
def genFunA (lam : R) (a0 : ℕ → R) (n : ℕ) : R⟦X⟧ :=
  PowerSeries.mk (seqA lam a0 n)

/-- Unfolding identity for `genFunA`. -/
theorem genFunA_def (lam : R) (a0 : ℕ → R) (n : ℕ) :
    genFunA lam a0 n = PowerSeries.mk (seqA lam a0 n) :=
  rfl

/-- Coefficient extraction $\left[X^m\right] g_n(X, \lambda) = a_\lambda(n, m)$. -/
@[simp, grind =]
theorem coeff_genFunA (lam : R) (a0 : ℕ → R) (n m : ℕ) :
    PowerSeries.coeff m (genFunA lam a0 n) = seqA lam a0 n m :=
  PowerSeries.coeff_mk m (seqA lam a0 n)

/-- Constant-term extraction $g_n(0, \lambda) = a_\lambda(n, 0)$. -/
@[simp, grind =]
theorem constantCoeff_genFunA (lam : R) (a0 : ℕ → R) (n : ℕ) :
    PowerSeries.constantCoeff (genFunA lam a0 n) = seqA lam a0 n 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_genFunA]

/-- The shifted doubly indexed degenerate sequence $b_\lambda(n, m)$ generated from initial row `b0`
by $b_\lambda(n + 1, m) = (m + 1)\, b_\lambda(n, m) - (m + 1)\, b_\lambda(n, m + 1) -
n\lambda\, b_\lambda(n, m)$. -/
def seqB (lam : R) (b0 : ℕ → R) : ℕ → ℕ → R
  | 0, m => b0 m
  | n + 1, m =>
      ((m + 1 : ℕ) : R) * seqB lam b0 n m - ((m + 1 : ℕ) : R) * seqB lam b0 n (m + 1) -
        (n : R) * lam * seqB lam b0 n m

/-- Initial-row evaluation $b_\lambda(0, m) = b_0(m)$ of `seqB`. -/
@[simp, grind =]
theorem seqB_zero (lam : R) (b0 : ℕ → R) (m : ℕ) :
    seqB lam b0 0 m = b0 m :=
  rfl

/-- Successor recurrence of `seqB`. -/
theorem seqB_succ (lam : R) (b0 : ℕ → R) (n m : ℕ) :
    seqB lam b0 (n + 1) m =
      ((m + 1 : ℕ) : R) * seqB lam b0 n m - ((m + 1 : ℕ) : R) * seqB lam b0 n (m + 1) -
        (n : R) * lam * seqB lam b0 n m :=
  rfl

/-- The $n$-th ordinary generating series
$g_n^*(X, \lambda) = \sum_{m=0}^{\infty} b_\lambda(n, m) X^m$ of `seqB`. -/
def genFunB (lam : R) (b0 : ℕ → R) (n : ℕ) : R⟦X⟧ :=
  PowerSeries.mk (seqB lam b0 n)

/-- Unfolding identity for `genFunB`. -/
theorem genFunB_def (lam : R) (b0 : ℕ → R) (n : ℕ) :
    genFunB lam b0 n = PowerSeries.mk (seqB lam b0 n) :=
  rfl

/-- Coefficient extraction $\left[X^m\right] g_n^*(X, \lambda) = b_\lambda(n, m)$. -/
@[simp, grind =]
theorem coeff_genFunB (lam : R) (b0 : ℕ → R) (n m : ℕ) :
    PowerSeries.coeff m (genFunB lam b0 n) = seqB lam b0 n m :=
  PowerSeries.coeff_mk m (seqB lam b0 n)

/-- Constant-term extraction $g_n^*(0, \lambda) = b_\lambda(n, 0)$. -/
@[simp, grind =]
theorem constantCoeff_genFunB (lam : R) (b0 : ℕ → R) (n : ℕ) :
    PowerSeries.constantCoeff (genFunB lam b0 n) = seqB lam b0 n 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_genFunB]

/-- The $r$-shifted doubly indexed degenerate sequence $a_\lambda^{(r)}(n, m)$ generated from
initial row `a0` by $a_\lambda^{(r)}(n + 1, m) = (m + r)\, a_\lambda^{(r)}(n, m) -
(m + 1)\, a_\lambda^{(r)}(n, m + 1) - n\lambda\, a_\lambda^{(r)}(n, m)$. -/
def seqAR (lam : R) (r : ℕ) (a0 : ℕ → R) : ℕ → ℕ → R
  | 0, m => a0 m
  | n + 1, m =>
      ((m + r : ℕ) : R) * seqAR lam r a0 n m -
        ((m + 1 : ℕ) : R) * seqAR lam r a0 n (m + 1) -
        (n : R) * lam * seqAR lam r a0 n m

/-- Initial-row evaluation $a_\lambda^{(r)}(0, m) = a_0(m)$ of `seqAR`. -/
@[simp, grind =]
theorem seqAR_zero (lam : R) (r : ℕ) (a0 : ℕ → R) (m : ℕ) :
    seqAR lam r a0 0 m = a0 m :=
  rfl

/-- Successor recurrence of `seqAR`. -/
theorem seqAR_succ (lam : R) (r : ℕ) (a0 : ℕ → R) (n m : ℕ) :
    seqAR lam r a0 (n + 1) m =
      ((m + r : ℕ) : R) * seqAR lam r a0 n m -
        ((m + 1 : ℕ) : R) * seqAR lam r a0 n (m + 1) -
        (n : R) * lam * seqAR lam r a0 n m :=
  rfl

/-- The $n$-th ordinary generating series
$g_n^{(r)}(X, \lambda) = \sum_{m=0}^{\infty} a_\lambda^{(r)}(n, m) X^m$ of `seqAR`. -/
def genFunAR (lam : R) (r : ℕ) (a0 : ℕ → R) (n : ℕ) : R⟦X⟧ :=
  PowerSeries.mk (seqAR lam r a0 n)

/-- Unfolding identity for `genFunAR`. -/
theorem genFunAR_def (lam : R) (r : ℕ) (a0 : ℕ → R) (n : ℕ) :
    genFunAR lam r a0 n = PowerSeries.mk (seqAR lam r a0 n) :=
  rfl

/-- Coefficient extraction $\left[X^m\right] g_n^{(r)}(X, \lambda) = a_\lambda^{(r)}(n, m)$. -/
@[simp, grind =]
theorem coeff_genFunAR (lam : R) (r : ℕ) (a0 : ℕ → R) (n m : ℕ) :
    PowerSeries.coeff m (genFunAR lam r a0 n) = seqAR lam r a0 n m :=
  PowerSeries.coeff_mk m (seqAR lam r a0 n)

/-- Constant-term extraction $g_n^{(r)}(0, \lambda) = a_\lambda^{(r)}(n, 0)$. -/
@[simp, grind =]
theorem constantCoeff_genFunAR (lam : R) (r : ℕ) (a0 : ℕ → R) (n : ℕ) :
    PowerSeries.constantCoeff (genFunAR lam r a0 n) = seqAR lam r a0 n 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_genFunAR]

/-- At shift $r = 0$, $a_\lambda^{(0)}(n, m)$ agrees with $a_\lambda(n, m)$. -/
@[simp, grind =]
theorem seqAR_zero_eq_seqA (lam : R) (a0 : ℕ → R) (n m : ℕ) :
    seqAR lam 0 a0 n m = seqA lam a0 n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => simp [seqAR_succ, seqA_succ, ih]

/-- At shift $r = 0$, $g_n^{(0)}(X, \lambda)$ agrees with $g_n(X, \lambda)$. -/
@[simp, grind =]
theorem genFunAR_zero_eq_genFunA (lam : R) (a0 : ℕ → R) (n : ℕ) :
    genFunAR lam 0 a0 n = genFunA lam a0 n := by
  ext m
  simp

/-- At shift $r = 1$, $a_\lambda^{(1)}(n, m)$ agrees with $b_\lambda(n, m)$. -/
@[simp, grind =]
theorem seqAR_one_eq_seqB (lam : R) (b0 : ℕ → R) (n m : ℕ) :
    seqAR lam 1 b0 n m = seqB lam b0 n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => simp [seqAR_succ, seqB_succ, ih]

/-- At shift $r = 1$, $g_n^{(1)}(X, \lambda)$ agrees with $g_n^*(X, \lambda)$. -/
@[simp, grind =]
theorem genFunAR_one_eq_genFunB (lam : R) (b0 : ℕ → R) (n : ℕ) :
    genFunAR lam 1 b0 n = genFunB lam b0 n := by
  ext m
  simp

/-- Any doubly indexed sequence satisfying the $a_\lambda$ recurrence for $n \ge 1$ coincides with
`seqA lam (a 0)`. -/
theorem eq_seqA_of_rec (lam : R) (a : ℕ → ℕ → R)
    (hrec : ∀ n ≥ 1, ∀ m,
      a n m = (m : R) * a (n - 1) m - ((m + 1 : ℕ) : R) * a (n - 1) (m + 1) -
        ((n - 1 : ℕ) : R) * lam * a (n - 1) m)
    (n m : ℕ) :
    a n m = seqA lam (a 0) n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [hrec (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) m, Nat.add_sub_cancel, ih m, ih (m + 1),
      seqA_succ]

/-- Any doubly indexed sequence satisfying the $b_\lambda$ recurrence for $n \ge 1$ coincides with
`seqB lam (b 0)`. -/
theorem eq_seqB_of_rec (lam : R) (b : ℕ → ℕ → R)
    (hrec : ∀ n ≥ 1, ∀ m,
      b n m = ((m + 1 : ℕ) : R) * b (n - 1) m - ((m + 1 : ℕ) : R) * b (n - 1) (m + 1) -
        ((n - 1 : ℕ) : R) * lam * b (n - 1) m)
    (n m : ℕ) :
    b n m = seqB lam (b 0) n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [hrec (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) m, Nat.add_sub_cancel, ih m, ih (m + 1),
      seqB_succ]

/-- Any doubly indexed sequence satisfying the $a_\lambda^{(r)}$ recurrence for $n \ge 1$ coincides
with `seqAR lam r (a 0)`. -/
theorem eq_seqAR_of_rec (lam : R) (r : ℕ) (a : ℕ → ℕ → R)
    (hrec : ∀ n ≥ 1, ∀ m,
      a n m = ((m + r : ℕ) : R) * a (n - 1) m - ((m + 1 : ℕ) : R) * a (n - 1) (m + 1) -
        ((n - 1 : ℕ) : R) * lam * a (n - 1) m)
    (n m : ℕ) :
    a n m = seqAR lam r (a 0) n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [hrec (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) m, Nat.add_sub_cancel, ih m, ih (m + 1),
      seqAR_succ]

/-- One-step differential operator recurrence
$g_{n + 1}(X, \lambda) = \left((X - 1)\frac{d}{dX} - n\lambda\right) g_n(X, \lambda)$. -/
theorem genFunA_succ (lam : R) (a0 : ℕ → R) (n : ℕ) :
    genFunA lam a0 (n + 1) =
      (shiftDerivOp R - algebraMap R (Module.End R R⟦X⟧) ((n : R) * lam)) (genFunA lam a0 n) := by
  ext m
  rw [coeff_genFunA, seqA_succ, LinearMap.sub_apply, map_sub, coeff_shiftDerivOp,
    Module.algebraMap_end_apply, PowerSeries.coeff_smul, smul_eq_mul, coeff_genFunA, coeff_genFunA]

/-- Two-step iterated differential operator recurrence
$g_{n + 2}(X, \lambda) = \left((X - 1)\frac{d}{dX} - (n + 1)\lambda\right)
\left((X - 1)\frac{d}{dX} - n\lambda\right) g_n(X, \lambda)$. -/
theorem genFunA_succ_succ (lam : R) (a0 : ℕ → R) (n : ℕ) :
    genFunA lam a0 (n + 2) =
      ((shiftDerivOp R - algebraMap R (Module.End R R⟦X⟧) (((n + 1 : ℕ) : R) * lam)) *
        (shiftDerivOp R - algebraMap R (Module.End R R⟦X⟧) ((n : R) * lam)))
        (genFunA lam a0 n) := by
  rw [genFunA_succ, genFunA_succ, mul_apply_eq_comp]

/-- Iterated operator formula
$g_n(X, \lambda) = \left((X - 1)\frac{d}{dX}\right)_{n, \lambda} g_0(X, \lambda)$. -/
theorem genFunA_eq_opDegDescFactorial (lam : R) (a0 : ℕ → R) (n : ℕ) :
    genFunA lam a0 n = opDegDescFactorial lam (shiftDerivOp R) n (genFunA lam a0 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genFunA_succ, ih, opDegDescFactorial_succ_left, mul_apply_eq_comp]

/-- Degenerate Stirling operator expansion
$g_n(X, \lambda) = \sum_{k=0}^{n} S_{2, \lambda}(n, k) (X - 1)^k \left(\frac{d}{dX}\right)^k
g_0(X, \lambda)$ in $R\llbracket X \rrbracket$. -/
theorem genFunA_eq_sum_degenerateStirlingSecond (lam : R) (a0 : ℕ → R) (n : ℕ) :
    genFunA lam a0 n =
      ∑ k ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n k • mulShiftIterDerivOp R k (genFunA lam a0 0) := by
  rw [genFunA_eq_opDegDescFactorial, opDegDescFactorial_shiftDerivOp, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

/-- Closed-form expression
$a_\lambda(n, 0) = \sum_{k=0}^{n} S_{2, \lambda}(n, k) (-1)^k k!\, a_\lambda(0, k)$
for the column-$0$ entries of `seqA` over any commutative ring $R$. -/
theorem seqA_zero_right (lam : R) (a0 : ℕ → R) (n : ℕ) :
    seqA lam a0 n 0 =
      ∑ k ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n k * (-1 : R) ^ k * (k.factorial : R) * a0 k := by
  have h := congrArg PowerSeries.constantCoeff (genFunA_eq_sum_degenerateStirlingSecond lam a0 n)
  rw [constantCoeff_genFunA, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [PowerSeries.constantCoeff_smul, smul_eq_mul, constantCoeff_mulShiftIterDerivOp,
    coeff_genFunA, seqA_zero]
  ring

/-- Relational closed-form evaluation of $a(n, 0)$ over any commutative ring $R$ for a doubly
indexed sequence satisfying the $a_\lambda$ recurrence. -/
theorem degSeq_zero_of_recA_ring (lam : R) (a : ℕ → ℕ → R)
    (hrec : ∀ n ≥ 1, ∀ m,
      a n m = (m : R) * a (n - 1) m - ((m + 1 : ℕ) : R) * a (n - 1) (m + 1) -
        ((n - 1 : ℕ) : R) * lam * a (n - 1) m)
    (n : ℕ) :
    a n 0 =
      ∑ k ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n k * (-1 : R) ^ k * (k.factorial : R) * a 0 k := by
  rw [eq_seqA_of_rec lam a hrec n 0, seqA_zero_right]

/-- Relational closed-form evaluation
$a_\lambda(n, 0) = \sum_{k=0}^{n} S_{2, \lambda}(n, k) (-1)^k k!\, a_\lambda(0, k)$
for any real doubly indexed sequence satisfying the $a_\lambda$ recurrence for $n \ge 1$. -/
theorem degSeq_zero_of_recA (lam : ℝ) (a : ℕ → ℕ → ℝ)
    (hrec : ∀ n ≥ 1, ∀ m,
      a n m = (m : ℝ) * a (n - 1) m - ((m + 1 : ℕ) : ℝ) * a (n - 1) (m + 1) -
        ((n - 1 : ℕ) : ℝ) * lam * a (n - 1) m)
    (n : ℕ) :
    a n 0 =
      ∑ k ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n k * (-1 : ℝ) ^ k * (k.factorial : ℝ) * a 0 k :=
  degSeq_zero_of_recA_ring lam a hrec n

/-- One-step differential operator recurrence
$g_{n + 1}^*(X, \lambda) = \left(1 + (X - 1)\frac{d}{dX} - n\lambda\right) g_n^*(X, \lambda)$. -/
theorem genFunB_succ (lam : R) (b0 : ℕ → R) (n : ℕ) :
    genFunB lam b0 (n + 1) =
      (shiftDerivAddOp R 1 - algebraMap R (Module.End R R⟦X⟧) ((n : R) * lam))
        (genFunB lam b0 n) := by
  ext m
  rw [coeff_genFunB, seqB_succ, LinearMap.sub_apply, map_sub, coeff_shiftDerivAddOp,
    Module.algebraMap_end_apply, PowerSeries.coeff_smul, smul_eq_mul, coeff_genFunB, coeff_genFunB,
    Nat.cast_add, Nat.cast_one]

/-- Iterated operator formula
$g_n^*(X, \lambda) = \left(1 + (X - 1)\frac{d}{dX}\right)_{n, \lambda} g_0^*(X, \lambda)$. -/
theorem genFunB_eq_opDegDescFactorial (lam : R) (b0 : ℕ → R) (n : ℕ) :
    genFunB lam b0 n = opDegDescFactorial lam (shiftDerivAddOp R 1) n (genFunB lam b0 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genFunB_succ, ih, opDegDescFactorial_succ_left, mul_apply_eq_comp]

/-- Binomial operator expansion
$g_n^*(X, \lambda) = \sum_{k=0}^{n} \binom{n}{k} (1)_{n - k, \lambda}
\left((X - 1)\frac{d}{dX}\right)_{k, \lambda} g_0^*(X, \lambda)$. -/
theorem genFunB_eq_sum_choose (lam : R) (b0 : ℕ → R) (n : ℕ) :
    genFunB lam b0 n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) •
          (degenerateDescFactorial lam (1 : R) (n - k) •
            opDegDescFactorial lam (shiftDerivOp R) k (genFunB lam b0 0)) := by
  rw [genFunB_eq_opDegDescFactorial, shiftDerivAddOp_def, opDegDescFactorial_add_scalar,
    LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

/-- Expanded binomial-Stirling operator identity
$g_n^*(X, \lambda) = \sum_{k=0}^{n} \binom{n}{k} (1)_{n - k, \lambda}
\sum_{m=0}^{k} S_{2, \lambda}(k, m) (X - 1)^m \left(\frac{d}{dX}\right)^m g_0^*(X, \lambda)$. -/
theorem genFunB_eq_sum_choose_mulShiftIterDerivOp (lam : R) (b0 : ℕ → R) (n : ℕ) :
    genFunB lam b0 n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) •
          (degenerateDescFactorial lam (1 : R) (n - k) •
            ∑ m ∈ Finset.range (k + 1),
              degenerateStirlingSecond lam k m •
                mulShiftIterDerivOp R m (genFunB lam b0 0)) := by
  rw [genFunB_eq_sum_choose]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [opDegDescFactorial_shiftDerivOp, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

/-- One-step differential operator recurrence
$g_{n + 1}^{(r)}(X, \lambda) =
\left(r + (X - 1)\frac{d}{dX} - n\lambda\right) g_n^{(r)}(X, \lambda)$. -/
theorem genFunAR_succ (lam : R) (r : ℕ) (a0 : ℕ → R) (n : ℕ) :
    genFunAR lam r a0 (n + 1) =
      (shiftDerivAddOp R (r : R) - algebraMap R (Module.End R R⟦X⟧) ((n : R) * lam))
        (genFunAR lam r a0 n) := by
  ext m
  rw [coeff_genFunAR, seqAR_succ, LinearMap.sub_apply, map_sub, coeff_shiftDerivAddOp,
    Module.algebraMap_end_apply, PowerSeries.coeff_smul, smul_eq_mul, coeff_genFunAR,
    coeff_genFunAR, Nat.cast_add]

/-- Iterated operator formula
$g_n^{(r)}(X, \lambda) =
\left(r + (X - 1)\frac{d}{dX}\right)_{n, \lambda} g_0^{(r)}(X, \lambda)$. -/
theorem genFunAR_eq_opDegDescFactorial (lam : R) (r : ℕ) (a0 : ℕ → R) (n : ℕ) :
    genFunAR lam r a0 n =
      opDegDescFactorial lam (shiftDerivAddOp R (r : R)) n (genFunAR lam r a0 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genFunAR_succ, ih, opDegDescFactorial_succ_left, mul_apply_eq_comp]

/-- Binomial operator expansion
$g_n^{(r)}(X, \lambda) = \sum_{k=0}^{n} \binom{n}{k} (r)_{n - k, \lambda}
\left((X - 1)\frac{d}{dX}\right)_{k, \lambda} g_0^{(r)}(X, \lambda)$. -/
theorem genFunAR_eq_sum_choose (lam : R) (r : ℕ) (a0 : ℕ → R) (n : ℕ) :
    genFunAR lam r a0 n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) •
          (degenerateDescFactorial lam (r : R) (n - k) •
            opDegDescFactorial lam (shiftDerivOp R) k (genFunAR lam r a0 0)) := by
  rw [genFunAR_eq_opDegDescFactorial, shiftDerivAddOp_def, opDegDescFactorial_add_scalar,
    LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

/-- Expanded binomial-Stirling operator identity
$g_n^{(r)}(X, \lambda) = \sum_{k=0}^{n} \binom{n}{k} (r)_{n - k, \lambda}
\sum_{m=0}^{k} S_{2, \lambda}(k, m) (X - 1)^m \left(\frac{d}{dX}\right)^m g_0^{(r)}(X, \lambda)$. -/
theorem genFunAR_eq_sum_choose_mulShiftIterDerivOp (lam : R) (r : ℕ) (a0 : ℕ → R) (n : ℕ) :
    genFunAR lam r a0 n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) •
          (degenerateDescFactorial lam (r : R) (n - k) •
            ∑ m ∈ Finset.range (k + 1),
              degenerateStirlingSecond lam k m •
                mulShiftIterDerivOp R m (genFunAR lam r a0 0)) := by
  rw [genFunAR_eq_sum_choose]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [opDegDescFactorial_shiftDerivOp, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

end DoublyIndexedSequences

/-! ### Non-vacuity benchmark evaluations -/

section NonVacuity

/-- Concrete non-vacuity benchmark on the reciprocal initial sequence $a_0(m) = \frac{1}{m + 1}$
over $\mathbb{Q}$, verifying $a_\lambda(1, 0) = -\frac{1}{2}$ and
$a_\lambda(2, 0) = \frac{1}{6} + \frac{\lambda}{2}$, and on the smooth cubic polynomial
$f(t) = t^3$ over $\mathbb{R}$, verifying non-degenerate action of `realShiftDerivDegDesc`. -/
theorem exists_differentialOperators_benchmark (lam : ℚ) :
    seqA lam (fun m : ℕ ↦ (1 : ℚ) / (m + 1)) 1 0 = -1 / 2 ∧
      seqA lam (fun m : ℕ ↦ (1 : ℚ) / (m + 1)) 2 0 = 1 / 6 + lam / 2 ∧
      realShiftDerivDegDesc (1 / 2) 2 (fun t : ℝ ↦ t ^ 3) 2 = 18 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [seqA]
    norm_num
  · simp [seqA]
    ring
  · have hf : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ 3) := contDiff_id.pow 3
    rw [realShiftDerivDegDesc_eq_sum_iteratedDeriv (1 / 2) 2 hf 2]
    simp [Finset.sum_range_succ, degenerateStirlingSecond_succ_succ]
    norm_num

end NonVacuity

end Papers.arxiv_2203_03855
