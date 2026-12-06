module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Tamás Erdélyi, "On the oscillation of the modulus of the Rudin-Shapiro polynomials around the
   middle of their ranges", arXiv:2210.04385v3, https://arxiv.org/abs/2210.04385. Original paper
   copyright (c) 2022 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Computability.AutomaticSequence.RudinShapiro
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Topology.Algebra.Polynomial

/-!
# Rudin–Shapiro Polynomials and Trigonometric Identities (`arXiv:2210.04385v3`)

Formalization of the Rudin–Shapiro polynomials $P_k, Q_k \in \mathbb{C}[X]$ and their unit-circle
identities from Tamás Erdélyi's paper *On the oscillation of the modulus of the Rudin-Shapiro
polynomials around the middle of their ranges* (`arXiv:2210.04385v3`), including:

1. **Polynomial definitions and basic properties**: `rudinShapiroP`, `rudinShapiroQ`, evaluation,
   base and recursive identities, coefficient formulas in `{-1, 1}`, exact degree `2 ^ k - 1`,
   nonvanishing, and the squared-modulus functions `rudinShapiroModSqP` and `rudinShapiroModSqQ` on
   the unit circle along with continuity.
2. **Parallelogram norm identity**: `‖P_k(z)‖ ^ 2 + ‖Q_k(z)‖ ^ 2 = 2 ^ (k + 1)` for `‖z‖ = 1`,
   `rudinShapiroModSqP k t + rudinShapiroModSqQ k t = 2 ^ (k + 1)`, and the envelope bounds
   `|R_k(t) - 2 ^ k| ≤ 2 ^ k`.
3. **Reciprocal symmetry and unit-circle modulus equality**: the base `k = 0` identity and the
   signed `k ≥ 1` identity `Q_k(-z) = (-1) ^ (k - 1) * z ^ (2 ^ k - 1) * P_k(z⁻¹)`, yielding
   `‖Q_k(-z)‖ = ‖P_k(z)‖` for `‖z‖ = 1`, the half-period shift `R_k^Q(t) = R_k^P(t + π)`, and the
   antisymmetry `R_k^Q(t) - 2 ^ k = -(R_k^P(t) - 2 ^ k)`.
4. **Dyadic root-of-unity evaluations**: at $z_j = \exp(2 \pi i j / 2 ^ k)$ for $k \ge 2$,
   $P_k(z_j) = 2 P_{k-2}(z_j)$ for even $j$ and
   $P_k(z_j) = (-1)^{(j-1)/2} (2i) Q_{k-2}(z_j)$ for odd $j$.
5. **Trigonometric polynomial representation**: for `1 ≤ k`, both `R_k^P(t) - 2 ^ k` and
   `R_k^Q(t) - 2 ^ k` take the form `± 2 cos ((2 ^ k - 1) t) + ∑_{|j| < 2 ^ k - 1} a_j e^{i j t}`.

## Main declarations

- `Papers.«arxiv-2210.04385».rudinShapiroP`, `Papers.«arxiv-2210.04385».rudinShapiroP_def`,
  `Papers.«arxiv-2210.04385».rudinShapiroQ`, `Papers.«arxiv-2210.04385».rudinShapiroQ_def`,
  `Papers.«arxiv-2210.04385».eval_rudinShapiroP`, `Papers.«arxiv-2210.04385».eval_rudinShapiroQ`,
  `Papers.«arxiv-2210.04385».rudinShapiroP_zero`, `Papers.«arxiv-2210.04385».rudinShapiroQ_zero`,
  `Papers.«arxiv-2210.04385».rudinShapiroP_succ`, `Papers.«arxiv-2210.04385».rudinShapiroQ_succ`:
  the complex Rudin–Shapiro polynomials and their recurrences.
- `Papers.«arxiv-2210.04385».coeff_rudinShapiroP`,
  `Papers.«arxiv-2210.04385».coeff_rudinShapiroQ`,
  `Papers.«arxiv-2210.04385».coeff_rudinShapiroP_mem_pm_one`,
  `Papers.«arxiv-2210.04385».coeff_rudinShapiroQ_mem_pm_one`,
  `Papers.«arxiv-2210.04385».natDegree_rudinShapiroP`,
  `Papers.«arxiv-2210.04385».natDegree_rudinShapiroQ`,
  `Papers.«arxiv-2210.04385».rudinShapiroP_ne_zero`,
  `Papers.«arxiv-2210.04385».rudinShapiroQ_ne_zero`: coefficients, degrees, and nonvanishing.
- `Papers.«arxiv-2210.04385».rudinShapiroModSqP`,
  `Papers.«arxiv-2210.04385».rudinShapiroModSqP_def`,
  `Papers.«arxiv-2210.04385».rudinShapiroModSqQ`,
  `Papers.«arxiv-2210.04385».rudinShapiroModSqQ_def`,
  `Papers.«arxiv-2210.04385».continuous_rudinShapiroModSqP`,
  `Papers.«arxiv-2210.04385».continuous_rudinShapiroModSqQ`:
  squared-modulus functions on the unit circle and continuity.
- `Papers.«arxiv-2210.04385».norm_sq_rudinShapiroP_add_norm_sq_rudinShapiroQ`,
  `Papers.«arxiv-2210.04385».rudinShapiroModSqP_add_rudinShapiroModSqQ`,
  `Papers.«arxiv-2210.04385».abs_rudinShapiroModSqP_sub_le`,
  `Papers.«arxiv-2210.04385».abs_rudinShapiroModSqQ_sub_le`:
  unit-circle parallelogram norm identity and resulting oscillation bounds.
- `Papers.«arxiv-2210.04385».rudinShapiroQ_eval_neg_zero`,
  `Papers.«arxiv-2210.04385».rudinShapiroQ_eval_neg`,
  `Papers.«arxiv-2210.04385».norm_rudinShapiroQ_eval_neg`,
  `Papers.«arxiv-2210.04385».rudinShapiroModSqQ_eq_shift_rudinShapiroModSqP`,
  `Papers.«arxiv-2210.04385».rudinShapiroModSqQ_sub_eq_neg`: reciprocal identity and unit-circle
  modulus symmetry.
- `Papers.«arxiv-2210.04385».rudinShapiroP_eval_dyadic_even`,
  `Papers.«arxiv-2210.04385».rudinShapiroP_eval_dyadic_odd`,
  `Papers.«arxiv-2210.04385».rudinShapiroP_eval_dyadic_of_even`,
  `Papers.«arxiv-2210.04385».rudinShapiroP_eval_dyadic_of_odd`: dyadic root-of-unity evaluations
  (`2 ≤ k`).
- `Papers.«arxiv-2210.04385».exists_trigPoly_rudinShapiroModSqP_sub`,
  `Papers.«arxiv-2210.04385».exists_trigPoly_rudinShapiroModSqQ_sub`: trigonometric expansion of
  `R_k - 2 ^ k`.

## Source correspondence

- `RS25.tex`:
  - Section 1 (`P_k`, `Q_k`, coefficients in `{-1, 1}`, degree `2 ^ k - 1`):
    `rudinShapiroP`, `rudinShapiroQ`, `rudinShapiroP_zero`, `rudinShapiroQ_zero`,
    `rudinShapiroP_succ`, `rudinShapiroQ_succ`, `coeff_rudinShapiroP_mem_pm_one`,
    `coeff_rudinShapiroQ_mem_pm_one`, `natDegree_rudinShapiroP`, `natDegree_rudinShapiroQ`.
  - Section 1 (Equation (1.1)):
    `norm_sq_rudinShapiroP_add_norm_sq_rudinShapiroQ`,
    `rudinShapiroModSqP_add_rudinShapiroModSqQ`,
    `abs_rudinShapiroModSqP_sub_le`, `abs_rudinShapiroModSqQ_sub_le`.
  - Section 1 (Equation (1.2)):
    `rudinShapiroQ_eval_neg_zero`, `rudinShapiroQ_eval_neg`, `norm_rudinShapiroQ_eval_neg`,
    `rudinShapiroModSqQ_eq_shift_rudinShapiroModSqP`, `rudinShapiroModSqQ_sub_eq_neg`.
  - Section 3 (Lemma 3.1):
    `rudinShapiroP_eval_dyadic_even`, `rudinShapiroP_eval_dyadic_odd`,
    `rudinShapiroP_eval_dyadic_of_even`, `rudinShapiroP_eval_dyadic_of_odd`.
  - Section 3 (trigonometric form (3.1) of `R_k - n`):
    `exists_trigPoly_rudinShapiroModSqP_sub`, `exists_trigPoly_rudinShapiroModSqQ_sub`.
-/

public section

namespace Papers.arxiv_2210_04385

open scoped Polynomial

/-! ### Rudin–Shapiro polynomials, coefficients, degrees, and circle moduli -/

/-- The `k`-th **Rudin–Shapiro polynomial** `P_k ∈ ℂ[X]` of degree `2 ^ k - 1`. -/
noncomputable def rudinShapiroP (k : ℕ) : ℂ[X] :=
  TauCeti.rudinShapiroPolyP k Polynomial.X

/-- The `k`-th companion **Rudin–Shapiro polynomial** `Q_k ∈ ℂ[X]` of degree `2 ^ k - 1`. -/
noncomputable def rudinShapiroQ (k : ℕ) : ℂ[X] :=
  TauCeti.rudinShapiroPolyQ k Polynomial.X

/-- Unfolding formula for `rudinShapiroP`. -/
theorem rudinShapiroP_def (k : ℕ) :
    rudinShapiroP k = TauCeti.rudinShapiroPolyP k Polynomial.X := by rfl

/-- Unfolding formula for `rudinShapiroQ`. -/
theorem rudinShapiroQ_def (k : ℕ) :
    rudinShapiroQ k = TauCeti.rudinShapiroPolyQ k Polynomial.X := by rfl

/-- Evaluation of `rudinShapiroP k` at `z : ℂ` agrees with `TauCeti.rudinShapiroPolyP k z`. -/
@[simp, grind =]
theorem eval_rudinShapiroP (k : ℕ) (z : ℂ) :
    (rudinShapiroP k).eval z = TauCeti.rudinShapiroPolyP k z := by
  rw [rudinShapiroP_def, TauCeti.rudinShapiroPolyP_def, TauCeti.rudinShapiroPolyP_def,
    ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- Evaluation of `rudinShapiroQ k` at `z : ℂ` agrees with `TauCeti.rudinShapiroPolyQ k z`. -/
@[simp, grind =]
theorem eval_rudinShapiroQ (k : ℕ) (z : ℂ) :
    (rudinShapiroQ k).eval z = TauCeti.rudinShapiroPolyQ k z := by
  rw [rudinShapiroQ_def, TauCeti.rudinShapiroPolyQ_def, TauCeti.rudinShapiroPolyQ_def,
    ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- Base case `P_0 = 1`. -/
@[simp, grind =]
theorem rudinShapiroP_zero : rudinShapiroP 0 = 1 := by
  rw [rudinShapiroP_def, TauCeti.rudinShapiroPolyP_zero]

/-- Base case `Q_0 = 1`. -/
@[simp, grind =]
theorem rudinShapiroQ_zero : rudinShapiroQ 0 = 1 := by
  rw [rudinShapiroQ_def, TauCeti.rudinShapiroPolyQ_zero]

/-- Coupled recurrence `P_{k+1} = P_k + X ^ (2 ^ k) * Q_k`. -/
@[simp, grind =]
theorem rudinShapiroP_succ (k : ℕ) :
    rudinShapiroP (k + 1) = rudinShapiroP k + Polynomial.X ^ (2 ^ k) * rudinShapiroQ k := by
  rw [rudinShapiroP_def, rudinShapiroP_def, rudinShapiroQ_def, TauCeti.rudinShapiroPolyP_succ]

/-- Coupled recurrence `Q_{k+1} = P_k - X ^ (2 ^ k) * Q_k`. -/
@[simp, grind =]
theorem rudinShapiroQ_succ (k : ℕ) :
    rudinShapiroQ (k + 1) = rudinShapiroP k - Polynomial.X ^ (2 ^ k) * rudinShapiroQ k := by
  rw [rudinShapiroQ_def, rudinShapiroP_def, rudinShapiroQ_def, TauCeti.rudinShapiroPolyQ_succ]

/-- Coefficient formula for `rudinShapiroP k`: `ε_RS(n)` for `n < 2 ^ k` and `0` otherwise. -/
theorem coeff_rudinShapiroP (k n : ℕ) :
    (rudinShapiroP k).coeff n =
      if n < 2 ^ k then (TauCeti.rudinShapiroSign n : ℂ) else 0 := by
  rw [rudinShapiroP_def, TauCeti.rudinShapiroPolyP_def, Polynomial.finsetSum_coeff]
  have hterm :
      ∀ j ∈ Finset.range (2 ^ k),
        ((TauCeti.rudinShapiroSign j : ℂ[X]) * Polynomial.X ^ j).coeff n =
          if n = j then (TauCeti.rudinShapiroSign j : ℂ) else 0 := by
    intro j _
    rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  simp

/-- Coefficient formula for `rudinShapiroQ k`: `ε_RS(2 ^ k + n)` for `n < 2 ^ k` and `0`
otherwise. -/
theorem coeff_rudinShapiroQ (k n : ℕ) :
    (rudinShapiroQ k).coeff n =
      if n < 2 ^ k then (TauCeti.rudinShapiroSign (2 ^ k + n) : ℂ) else 0 := by
  rw [rudinShapiroQ_def, TauCeti.rudinShapiroPolyQ_def, Polynomial.finsetSum_coeff]
  have hterm :
      ∀ j ∈ Finset.range (2 ^ k),
        ((TauCeti.rudinShapiroSign (2 ^ k + j) : ℂ[X]) * Polynomial.X ^ j).coeff n =
          if n = j then (TauCeti.rudinShapiroSign (2 ^ k + j) : ℂ) else 0 := by
    intro j _
    rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  simp

private lemma intCast_rudinShapiroSign_mem_pm_one (m : ℕ) :
    (TauCeti.rudinShapiroSign m : ℂ) ∈ ({-1, 1} : Set ℂ) := by
  rw [TauCeti.rudinShapiroSign_def]
  cases TauCeti.rudinShapiro m <;> simp

/-- Every coefficient of `rudinShapiroP k` of degree `< 2 ^ k` lies in `{-1, 1}`. -/
theorem coeff_rudinShapiroP_mem_pm_one {k n : ℕ} (hn : n < 2 ^ k) :
    (rudinShapiroP k).coeff n ∈ ({-1, 1} : Set ℂ) := by
  rw [coeff_rudinShapiroP]
  simp only [hn, ↓reduceIte]
  exact intCast_rudinShapiroSign_mem_pm_one n

/-- Every coefficient of `rudinShapiroQ k` of degree `< 2 ^ k` lies in `{-1, 1}`. -/
theorem coeff_rudinShapiroQ_mem_pm_one {k n : ℕ} (hn : n < 2 ^ k) :
    (rudinShapiroQ k).coeff n ∈ ({-1, 1} : Set ℂ) := by
  rw [coeff_rudinShapiroQ]
  simp only [hn, ↓reduceIte]
  exact intCast_rudinShapiroSign_mem_pm_one (2 ^ k + n)

private lemma natDegree_eq_two_pow_sub_one_of_coeff {p : ℂ[X]} (k : ℕ)
    (hcoeff : ∀ n, 2 ^ k ≤ n → p.coeff n = 0)
    (hne : p.coeff (2 ^ k - 1) ≠ 0) :
    p.natDegree = 2 ^ k - 1 := by
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hne)
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  exact hcoeff n (by omega)

/-- The polynomial `rudinShapiroP k` has exact degree `2 ^ k - 1`. -/
theorem natDegree_rudinShapiroP (k : ℕ) : (rudinShapiroP k).natDegree = 2 ^ k - 1 := by
  refine natDegree_eq_two_pow_sub_one_of_coeff k ?_ ?_
  · intro n hn
    rw [coeff_rudinShapiroP]
    simp [not_lt.mpr hn]
  · have hlt : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt (Nat.two_pow_pos k) zero_lt_one
    have hmem := coeff_rudinShapiroP_mem_pm_one hlt
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h <;> simp [h]

/-- The polynomial `rudinShapiroQ k` has exact degree `2 ^ k - 1`. -/
theorem natDegree_rudinShapiroQ (k : ℕ) : (rudinShapiroQ k).natDegree = 2 ^ k - 1 := by
  refine natDegree_eq_two_pow_sub_one_of_coeff k ?_ ?_
  · intro n hn
    rw [coeff_rudinShapiroQ]
    simp [not_lt.mpr hn]
  · have hlt : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt (Nat.two_pow_pos k) zero_lt_one
    have hmem := coeff_rudinShapiroQ_mem_pm_one hlt
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h <;> simp [h]

/-- The polynomial `rudinShapiroP k` is nonzero for every `k : ℕ`. -/
theorem rudinShapiroP_ne_zero (k : ℕ) : rudinShapiroP k ≠ 0 := by
  intro h0
  have hmem := coeff_rudinShapiroP_mem_pm_one (k := k) (n := 0) (Nat.two_pow_pos k)
  rw [h0, Polynomial.coeff_zero] at hmem
  norm_num at hmem

/-- The polynomial `rudinShapiroQ k` is nonzero for every `k : ℕ`. -/
theorem rudinShapiroQ_ne_zero (k : ℕ) : rudinShapiroQ k ≠ 0 := by
  intro h0
  have hmem := coeff_rudinShapiroQ_mem_pm_one (k := k) (n := 0) (Nat.two_pow_pos k)
  rw [h0, Polynomial.coeff_zero] at hmem
  norm_num at hmem

/-- The squared modulus `R_k^P(t) := ‖P_k(e^{it})‖ ^ 2` on the unit circle. -/
noncomputable def rudinShapiroModSqP (k : ℕ) (t : ℝ) : ℝ :=
  ‖(rudinShapiroP k).eval (Complex.exp (t * Complex.I))‖ ^ 2

/-- The squared modulus `R_k^Q(t) := ‖Q_k(e^{it})‖ ^ 2` on the unit circle. -/
noncomputable def rudinShapiroModSqQ (k : ℕ) (t : ℝ) : ℝ :=
  ‖(rudinShapiroQ k).eval (Complex.exp (t * Complex.I))‖ ^ 2

/-- Unfolding formula for `rudinShapiroModSqP`. -/
theorem rudinShapiroModSqP_def (k : ℕ) (t : ℝ) :
    rudinShapiroModSqP k t = ‖(rudinShapiroP k).eval (Complex.exp (t * Complex.I))‖ ^ 2 := by rfl

/-- Unfolding formula for `rudinShapiroModSqQ`. -/
theorem rudinShapiroModSqQ_def (k : ℕ) (t : ℝ) :
    rudinShapiroModSqQ k t = ‖(rudinShapiroQ k).eval (Complex.exp (t * Complex.I))‖ ^ 2 := by rfl

/-- Continuity of `rudinShapiroModSqP k` on `ℝ`. -/
theorem continuous_rudinShapiroModSqP (k : ℕ) : Continuous (rudinShapiroModSqP k) := by
  rw [show rudinShapiroModSqP k = fun t : ℝ ↦
      ‖(rudinShapiroP k).eval (Complex.exp (t * Complex.I))‖ ^ 2 from
    funext (rudinShapiroModSqP_def k)]
  fun_prop

/-- Continuity of `rudinShapiroModSqQ k` on `ℝ`. -/
theorem continuous_rudinShapiroModSqQ (k : ℕ) : Continuous (rudinShapiroModSqQ k) := by
  rw [show rudinShapiroModSqQ k = fun t : ℝ ↦
      ‖(rudinShapiroQ k).eval (Complex.exp (t * Complex.I))‖ ^ 2 from
    funext (rudinShapiroModSqQ_def k)]
  fun_prop

/-! ### Parallelogram norm identity and unit-circle bounds -/

private lemma star_eval_rudinShapiroP (k : ℕ) (z : ℂ) :
    star ((rudinShapiroP k).eval z) = (rudinShapiroP k).eval (star z) := by
  rw [eval_rudinShapiroP, eval_rudinShapiroP, TauCeti.rudinShapiroPolyP_def,
    TauCeti.rudinShapiroPolyP_def]
  simp [star_sum]

private lemma star_eval_rudinShapiroQ (k : ℕ) (z : ℂ) :
    star ((rudinShapiroQ k).eval z) = (rudinShapiroQ k).eval (star z) := by
  rw [eval_rudinShapiroQ, eval_rudinShapiroQ, TauCeti.rudinShapiroPolyQ_def,
    TauCeti.rudinShapiroPolyQ_def]
  simp [star_sum]

/-- Circle norm parallelogram identity: for every `z : ℂ` with `‖z‖ = 1`,
`‖P_k(z)‖ ^ 2 + ‖Q_k(z)‖ ^ 2 = 2 ^ (k + 1)`. -/
theorem norm_sq_rudinShapiroP_add_norm_sq_rudinShapiroQ {k : ℕ} {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(rudinShapiroP k).eval z‖ ^ 2 + ‖(rudinShapiroQ k).eval z‖ ^ 2 = 2 ^ (k + 1) := by
  have hz_mul : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hnorm := TauCeti.rudinShapiroPolyP_mul_add_rudinShapiroPolyQ_mul_of_mul_eq_one k hz_mul
  rw [← eval_rudinShapiroP, ← eval_rudinShapiroQ, ← eval_rudinShapiroP, ← eval_rudinShapiroQ,
    ← star_eval_rudinShapiroP, ← star_eval_rudinShapiroQ, Complex.star_def, Complex.mul_conj,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hnorm
  exact_mod_cast hnorm

/-- Angular circle identity: `R_k^P(t) + R_k^Q(t) = 2 ^ (k + 1)` for all `k : ℕ` and
`t : ℝ`. -/
theorem rudinShapiroModSqP_add_rudinShapiroModSqQ (k : ℕ) (t : ℝ) :
    rudinShapiroModSqP k t + rudinShapiroModSqQ k t = 2 ^ (k + 1) := by
  rw [rudinShapiroModSqP_def, rudinShapiroModSqQ_def]
  exact norm_sq_rudinShapiroP_add_norm_sq_rudinShapiroQ (Complex.norm_exp_ofReal_mul_I t)

/-- Oscillation envelope `|R_k^P(t) - 2 ^ k| ≤ 2 ^ k` for all `t : ℝ`. -/
theorem abs_rudinShapiroModSqP_sub_le (k : ℕ) (t : ℝ) :
    |rudinShapiroModSqP k t - (2 ^ k : ℝ)| ≤ (2 ^ k : ℝ) := by
  have hsum := rudinShapiroModSqP_add_rudinShapiroModSqQ k t
  have hp : 0 ≤ rudinShapiroModSqP k t := sq_nonneg _
  have hq : 0 ≤ rudinShapiroModSqQ k t := sq_nonneg _
  rw [pow_succ', two_mul] at hsum
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Oscillation envelope `|R_k^Q(t) - 2 ^ k| ≤ 2 ^ k` for all `t : ℝ`. -/
theorem abs_rudinShapiroModSqQ_sub_le (k : ℕ) (t : ℝ) :
    |rudinShapiroModSqQ k t - (2 ^ k : ℝ)| ≤ (2 ^ k : ℝ) := by
  have hsum := rudinShapiroModSqP_add_rudinShapiroModSqQ k t
  have hp : 0 ≤ rudinShapiroModSqP k t := sq_nonneg _
  have hq : 0 ≤ rudinShapiroModSqQ k t := sq_nonneg _
  rw [pow_succ', two_mul] at hsum
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Reciprocal symmetry and modulus equality on the unit circle -/

/-- Base `k = 0` reciprocal identity: `Q_0(-z) = z ^ (2 ^ 0 - 1) * P_0(z⁻¹)`. -/
theorem rudinShapiroQ_eval_neg_zero (z : ℂ) :
    (rudinShapiroQ 0).eval (-z) = z ^ (2 ^ 0 - 1) * (rudinShapiroP 0).eval z⁻¹ := by
  simp

private lemma rudinShapiroPQ_eval_neg_succ (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (rudinShapiroP (m + 1)).eval (-z) =
        (-1 : ℂ) ^ (m + 1) * (z ^ (2 ^ (m + 1) - 1) * (rudinShapiroQ (m + 1)).eval z⁻¹) ∧
      (rudinShapiroQ (m + 1)).eval (-z) =
        (-1 : ℂ) ^ m * (z ^ (2 ^ (m + 1) - 1) * (rudinShapiroP (m + 1)).eval z⁻¹) := by
  induction m with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Nat.reduceSub, one_mul]
    rw [rudinShapiroP_succ, rudinShapiroQ_succ, rudinShapiroP_zero, rudinShapiroQ_zero]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_X, pow_zero, pow_one]
    constructor
    · simp only [mul_one]; rw [mul_sub, mul_one, mul_inv_cancel₀ hz]; ring
    · simp only [mul_one]; rw [mul_add, mul_one, mul_inv_cancel₀ hz]; ring
  | succ m ih =>
    obtain ⟨ihP, ihQ⟩ := ih
    have heven : Even (2 ^ (m + 1)) := even_two.pow_of_ne_zero (Nat.succ_ne_zero m)
    have hnegpow : (-z) ^ (2 ^ (m + 1)) = z ^ (2 ^ (m + 1)) := heven.neg_pow z
    have hexp : 2 ^ (m + 2) - 1 = 2 ^ (m + 1) + (2 ^ (m + 1) - 1) := by
      have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      rw [pow_succ', two_mul]
      omega
    have hzpow : z ^ (2 ^ (m + 2) - 1) * (z⁻¹) ^ (2 ^ (m + 1)) = z ^ (2 ^ (m + 1) - 1) := by
      rw [hexp, pow_add, mul_assoc, mul_comm (z ^ (2 ^ (m + 1) - 1)), ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hz, one_pow, one_mul]
    have hzpow2 : z ^ (2 ^ (m + 1)) * z ^ (2 ^ (m + 1) - 1) = z ^ (2 ^ (m + 2) - 1) := by
      rw [← pow_add, ← hexp]
    have hneg_sq : (-1 : ℂ) ^ (m + 2) = (-1 : ℂ) ^ m := by
      rw [pow_succ', pow_succ']
      ring
    have hP_eval :
        (rudinShapiroP (m + 2)).eval (-z) =
          (rudinShapiroP (m + 1)).eval (-z) +
            (-z) ^ (2 ^ (m + 1)) * (rudinShapiroQ (m + 1)).eval (-z) := by
      rw [rudinShapiroP_succ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X]
    have hQ_eval :
        (rudinShapiroQ (m + 2)).eval (-z) =
          (rudinShapiroP (m + 1)).eval (-z) -
            (-z) ^ (2 ^ (m + 1)) * (rudinShapiroQ (m + 1)).eval (-z) := by
      rw [rudinShapiroQ_succ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X]
    have hP_inv :
        (rudinShapiroP (m + 2)).eval z⁻¹ =
          (rudinShapiroP (m + 1)).eval z⁻¹ +
            (z⁻¹) ^ (2 ^ (m + 1)) * (rudinShapiroQ (m + 1)).eval z⁻¹ := by
      rw [rudinShapiroP_succ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X]
    have hQ_inv :
        (rudinShapiroQ (m + 2)).eval z⁻¹ =
          (rudinShapiroP (m + 1)).eval z⁻¹ -
            (z⁻¹) ^ (2 ^ (m + 1)) * (rudinShapiroQ (m + 1)).eval z⁻¹ := by
      rw [rudinShapiroQ_succ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X]
    constructor
    · calc
        (rudinShapiroP (m + 2)).eval (-z)
          = (-1 : ℂ) ^ (m + 1) * (z ^ (2 ^ (m + 1) - 1) * (rudinShapiroQ (m + 1)).eval z⁻¹) +
              (-1 : ℂ) ^ m *
                (z ^ (2 ^ (m + 1)) * z ^ (2 ^ (m + 1) - 1) * (rudinShapiroP (m + 1)).eval z⁻¹) := by
            rw [hP_eval, hnegpow, ihP, ihQ]
            ring
        _ = (-1 : ℂ) ^ (m + 2) *
              (z ^ (2 ^ (m + 2) - 1) * (rudinShapiroP (m + 1)).eval z⁻¹ -
                z ^ (2 ^ (m + 2) - 1) * (z⁻¹) ^ (2 ^ (m + 1)) *
                  (rudinShapiroQ (m + 1)).eval z⁻¹) := by
            rw [hzpow2, hzpow, ← hneg_sq, pow_succ' (-1 : ℂ) (m + 1)]
            ring
        _ = (-1 : ℂ) ^ (m + 2) * (z ^ (2 ^ (m + 2) - 1) * (rudinShapiroQ (m + 2)).eval z⁻¹) := by
            rw [hQ_inv]
            ring
    · calc
        (rudinShapiroQ (m + 2)).eval (-z)
          = (-1 : ℂ) ^ (m + 1) * (z ^ (2 ^ (m + 1) - 1) * (rudinShapiroQ (m + 1)).eval z⁻¹) -
              (-1 : ℂ) ^ m *
                (z ^ (2 ^ (m + 1)) * z ^ (2 ^ (m + 1) - 1) * (rudinShapiroP (m + 1)).eval z⁻¹) := by
            rw [hQ_eval, hnegpow, ihP, ihQ]
            ring
        _ = (-1 : ℂ) ^ (m + 1) *
              (z ^ (2 ^ (m + 2) - 1) * (rudinShapiroP (m + 1)).eval z⁻¹ +
                z ^ (2 ^ (m + 2) - 1) * (z⁻¹) ^ (2 ^ (m + 1)) *
                  (rudinShapiroQ (m + 1)).eval z⁻¹) := by
            rw [hzpow2, hzpow, pow_succ' (-1 : ℂ) m]
            ring
        _ = (-1 : ℂ) ^ (m + 1) * (z ^ (2 ^ (m + 2) - 1) * (rudinShapiroP (m + 2)).eval z⁻¹) := by
            rw [hP_inv]
            ring

/-- Reciprocal identity for `1 ≤ k` and `z ≠ 0`:
`Q_k(-z) = (-1) ^ (k - 1) * (z ^ (2 ^ k - 1) * P_k(z⁻¹))`. -/
theorem rudinShapiroQ_eval_neg {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ≠ 0) :
    (rudinShapiroQ k).eval (-z) =
      (-1 : ℂ) ^ (k - 1) * (z ^ (2 ^ k - 1) * (rudinShapiroP k).eval z⁻¹) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using (rudinShapiroPQ_eval_neg_succ m hz).2

/-- Unit-circle norm symmetry: for every `z : ℂ` with `‖z‖ = 1`, `‖Q_k(-z)‖ = ‖P_k(z)‖`. -/
theorem norm_rudinShapiroQ_eval_neg {k : ℕ} {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(rudinShapiroQ k).eval (-z)‖ = ‖(rudinShapiroP k).eval z‖ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hzne : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hz
      norm_num at hz
    have hinv : z⁻¹ = star z := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      norm_num
    rw [rudinShapiroQ_eval_neg hk hzne, hinv, ← star_eval_rudinShapiroP]
    simp [hz]

/-- Half-period shift identity `R_k^Q(t) = R_k^P(t + π)` for all `k : ℕ` and `t : ℝ`. -/
theorem rudinShapiroModSqQ_eq_shift_rudinShapiroModSqP (k : ℕ) (t : ℝ) :
    rudinShapiroModSqQ k t = rudinShapiroModSqP k (t + Real.pi) := by
  rw [rudinShapiroModSqQ_def, rudinShapiroModSqP_def]
  have hshift : Complex.exp (((t + Real.pi : ℝ) : ℂ) * Complex.I) =
      -Complex.exp ((t : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [hshift]
  have hnorm : ‖-Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := by
    rw [norm_neg, Complex.norm_exp_ofReal_mul_I]
  have heq := norm_rudinShapiroQ_eval_neg (k := k) hnorm
  rw [neg_neg] at heq
  rw [heq]

/-- Antisymmetry around `2 ^ k`: `R_k^Q(t) - 2 ^ k = -(R_k^P(t) - 2 ^ k)` for all `k : ℕ`
and `t : ℝ`. -/
theorem rudinShapiroModSqQ_sub_eq_neg (k : ℕ) (t : ℝ) :
    rudinShapiroModSqQ k t - (2 ^ k : ℝ) = -(rudinShapiroModSqP k t - (2 ^ k : ℝ)) := by
  have hsum := rudinShapiroModSqP_add_rudinShapiroModSqQ k t
  rw [pow_succ', two_mul] at hsum
  linarith

/-! ### Dyadic root-of-unity evaluations (`2 ≤ k`) -/

private lemma rudinShapiroP_add_two (m : ℕ) (z : ℂ) :
    (rudinShapiroP (m + 2)).eval z =
      (1 + z ^ (2 ^ (m + 1))) * (rudinShapiroP m).eval z +
        z ^ (2 ^ m) * (1 - z ^ (2 ^ (m + 1))) * (rudinShapiroQ m).eval z := by
  rw [rudinShapiroP_succ, rudinShapiroP_succ, rudinShapiroQ_succ]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X]
  ring

/-- Dyadic root-of-unity evaluation at an even index (`2 ≤ k`): at `z_{2u} = exp(2πi(2u)/2^k)`,
`P_k(z_{2u}) = 2 P_{k-2}(z_{2u})`. -/
theorem rudinShapiroP_eval_dyadic_even {k : ℕ} (hk : 2 ≤ k) (u : ℤ) :
    (rudinShapiroP k).eval
        (Complex.exp (((2 * Real.pi * ((2 * u : ℤ) : ℝ) / (2 ^ k : ℕ) : ℝ) : ℂ) * Complex.I)) =
      2 * (rudinShapiroP (k - 2)).eval
        (Complex.exp (((2 * Real.pi * ((2 * u : ℤ) : ℝ) / (2 ^ k : ℕ) : ℝ) : ℂ) * Complex.I)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  set z : ℂ := Complex.exp
    (((2 * Real.pi * ((2 * u : ℤ) : ℝ) / (2 ^ (m + 2) : ℕ) : ℝ) : ℂ) * Complex.I)
  have hpow : z ^ (2 ^ (m + 1)) = 1 := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    have hmul :
        ((2 ^ (m + 1) : ℕ) : ℂ) *
            (((2 * Real.pi * ((2 * u : ℤ) : ℝ) / (2 ^ (m + 2) : ℕ) : ℝ) : ℂ) * Complex.I) =
          (u : ℂ) * (2 * Real.pi * Complex.I) := by
      have hcast : ((2 ^ (m + 2) : ℕ) : ℝ) = 2 * ((2 ^ (m + 1) : ℕ) : ℝ) := by
        push_cast [pow_succ']
        ring
      rw [hcast]
      push_cast
      have h2mC : (2 : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
      calc
        (2 : ℂ) ^ (m + 1) * (2 * Real.pi * (2 * u) / (2 * 2 ^ (m + 1)) * Complex.I)
          = (2 * Real.pi * (2 * u) * (2 : ℂ) ^ (m + 1)) / (2 * (2 : ℂ) ^ (m + 1)) * Complex.I := by
            ring
        _ = (2 * Real.pi * u) * (2 * (2 : ℂ) ^ (m + 1)) / (2 * (2 : ℂ) ^ (m + 1)) * Complex.I := by
            ring
        _ = 2 * Real.pi * u * Complex.I := by
            rw [mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero h2mC)]
        _ = (u : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  rw [rudinShapiroP_add_two, hpow]
  ring

/-- Dyadic root-of-unity evaluation at an odd index (`2 ≤ k`): at `z_{2u+1} = exp(2πi(2u+1)/2^k)`,
`P_k(z_{2u+1}) = (-1)^u * (2i) * Q_{k-2}(z_{2u+1})`. -/
theorem rudinShapiroP_eval_dyadic_odd {k : ℕ} (hk : 2 ≤ k) (u : ℤ) :
    (rudinShapiroP k).eval
        (Complex.exp
          (((2 * Real.pi * ((2 * u + 1 : ℤ) : ℝ) / (2 ^ k : ℕ) : ℝ) : ℂ) * Complex.I)) =
      (-1 : ℂ) ^ u * (2 * Complex.I) * (rudinShapiroQ (k - 2)).eval
        (Complex.exp
          (((2 * Real.pi * ((2 * u + 1 : ℤ) : ℝ) / (2 ^ k : ℕ) : ℝ) : ℂ) * Complex.I)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  set z : ℂ := Complex.exp
    (((2 * Real.pi * ((2 * u + 1 : ℤ) : ℝ) / (2 ^ (m + 2) : ℕ) : ℝ) : ℂ) * Complex.I)
  have hpow1 : z ^ (2 ^ m) = (-1 : ℂ) ^ u * Complex.I := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    have hmul :
        ((2 ^ m : ℕ) : ℂ) *
            (((2 * Real.pi * ((2 * u + 1 : ℤ) : ℝ) / (2 ^ (m + 2) : ℕ) : ℝ) : ℂ) * Complex.I) =
          (u : ℂ) * (Real.pi * Complex.I) + (Real.pi : ℂ) / 2 * Complex.I := by
      have hcast : ((2 ^ (m + 2) : ℕ) : ℝ) = 4 * ((2 ^ m : ℕ) : ℝ) := by
        push_cast [pow_succ']
        ring
      rw [hcast]
      push_cast
      have h2mC : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
      calc
        (2 : ℂ) ^ m * (2 * Real.pi * (2 * u + 1) / (4 * 2 ^ m) * Complex.I)
          = (2 * Real.pi * (2 * u + 1) * (2 : ℂ) ^ m) / (4 * (2 : ℂ) ^ m) * Complex.I := by ring
        _ = ((2 * u + 1) * Real.pi / 2) * (4 * (2 : ℂ) ^ m) / (4 * (2 : ℂ) ^ m) * Complex.I := by
            ring
        _ = ((2 * u + 1) * Real.pi / 2) * Complex.I := by
            rw [mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) h2mC)]
        _ = (u : ℂ) * (Real.pi * Complex.I) + (Real.pi : ℂ) / 2 * Complex.I := by ring
    rw [hmul, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I,
      Complex.exp_pi_div_two_mul_I]
  have hpow2 : z ^ (2 ^ (m + 1)) = -1 := by
    rw [pow_succ, pow_mul, hpow1, mul_pow, Complex.I_sq]
    have hzpow : ((-1 : ℂ) ^ u) ^ 2 = 1 := by
      rw [sq, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
      norm_num
    rw [hzpow, one_mul]
  rw [rudinShapiroP_add_two, hpow1, hpow2]
  ring

/-- Dyadic root-of-unity evaluation for `Even j` (`2 ≤ k`): at `z_j = exp(2πi j / 2^k)`,
`P_k(z_j) = 2 P_{k-2}(z_j)`. -/
theorem rudinShapiroP_eval_dyadic_of_even {k : ℕ} (hk : 2 ≤ k) {j : ℤ} (hj : Even j) :
    (rudinShapiroP k).eval
        (Complex.exp (((2 * Real.pi * (j : ℝ) / (2 ^ k : ℕ) : ℝ) : ℂ) * Complex.I)) =
      2 * (rudinShapiroP (k - 2)).eval
        (Complex.exp (((2 * Real.pi * (j : ℝ) / (2 ^ k : ℕ) : ℝ) : ℂ) * Complex.I)) := by
  obtain ⟨u, rfl⟩ := hj
  rw [show u + u = 2 * u by ring]
  exact rudinShapiroP_eval_dyadic_even hk u

/-- Dyadic root-of-unity evaluation for `Odd j` (`2 ≤ k`): at `z_j = exp(2πi j / 2^k)`,
`P_k(z_j) = (-1)^((j - 1) / 2) * (2i) * Q_{k-2}(z_j)`. -/
theorem rudinShapiroP_eval_dyadic_of_odd {k : ℕ} (hk : 2 ≤ k) {j : ℤ} (hj : Odd j) :
    (rudinShapiroP k).eval
        (Complex.exp (((2 * Real.pi * (j : ℝ) / (2 ^ k : ℕ) : ℝ) : ℂ) * Complex.I)) =
      (-1 : ℂ) ^ ((j - 1) / 2) * (2 * Complex.I) * (rudinShapiroQ (k - 2)).eval
        (Complex.exp (((2 * Real.pi * (j : ℝ) / (2 ^ k : ℕ) : ℝ) : ℂ) * Complex.I)) := by
  obtain ⟨u, rfl⟩ := hj
  have hdiv : (2 * u + 1 - 1) / 2 = u := by omega
  rw [hdiv]
  exact rudinShapiroP_eval_dyadic_odd hk u

/-! ### Trigonometric expansion of `R_k(t) - 2 ^ k` -/

private lemma two_mul_cos_ofReal (θ : ℝ) :
    (2 : ℂ) * (Real.cos θ : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) := by
  rw [Complex.ofReal_cos, Complex.cos]
  ring

private lemma littlewood_modSq_sub_eq_offDiag_sum (n : ℕ) (c : ℕ → ℤ)
    (hc : ∀ r, c r = 1 ∨ c r = -1) (t : ℝ) :
    ((‖∑ r ∈ Finset.range n, (c r : ℂ) *
        (Complex.exp (t * Complex.I)) ^ r‖ ^ 2 - (n : ℝ) : ℝ) : ℂ) =
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 ≠ p.2),
        (c p.1 : ℂ) * (c p.2 : ℂ) *
          Complex.exp ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) * t * Complex.I) := by
  have hc_sq : ∀ r, ((c r : ℂ) * (c r : ℂ)) = 1 := fun r ↦ by
    rcases hc r with h | h <;> simp [h]
  let S : Finset (ℕ × ℕ) := (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 ≠ p.2)
  let g : ℕ × ℕ → ℤ := fun p ↦ (p.1 : ℤ) - (p.2 : ℤ)
  let z : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  have hz_star : star z = Complex.exp (-(t : ℂ) * Complex.I) := by
    dsimp [z]
    rw [← Complex.exp_conj]
    simp [Complex.conj_I, neg_mul]
  have hsum_norm :
      ((‖∑ r ∈ Finset.range n, (c r : ℂ) * z ^ r‖ ^ 2 : ℝ) : ℂ) =
        (∑ r ∈ Finset.range n, (c r : ℂ) * Complex.exp ((r : ℂ) * t * Complex.I)) *
          (∑ s ∈ Finset.range n, (c s : ℂ) * Complex.exp (-(s : ℂ) * t * Complex.I)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp [z]
      rw [← Complex.exp_nat_mul, mul_assoc]
    · rw [map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_mul, map_intCast, map_pow, ← Complex.star_def, hz_star, ← Complex.exp_nat_mul]
      congr 2
      ring
  have hprod :
      (∑ r ∈ Finset.range n, (c r : ℂ) * Complex.exp ((r : ℂ) * t * Complex.I)) *
          (∑ s ∈ Finset.range n, (c s : ℂ) * Complex.exp (-(s : ℂ) * t * Complex.I)) =
        ∑ p ∈ Finset.range n ×ˢ Finset.range n,
          (c p.1 : ℂ) * (c p.2 : ℂ) * Complex.exp ((g p : ℂ) * t * Complex.I) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hexp : Complex.exp ((p.1 : ℂ) * t * Complex.I) *
          Complex.exp (-(p.2 : ℂ) * t * Complex.I) =
        Complex.exp ((g p : ℂ) * t * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [g]
      push_cast
      ring
    calc
      (c p.1 : ℂ) * Complex.exp ((p.1 : ℂ) * t * Complex.I) *
          ((c p.2 : ℂ) * Complex.exp (-(p.2 : ℂ) * t * Complex.I))
        = (c p.1 : ℂ) * (c p.2 : ℂ) *
            (Complex.exp ((p.1 : ℂ) * t * Complex.I) *
              Complex.exp (-(p.2 : ℂ) * t * Complex.I)) := by
          ring
      _ = (c p.1 : ℂ) * (c p.2 : ℂ) * Complex.exp ((g p : ℂ) * t * Complex.I) := by
          rw [hexp]
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.range n ×ˢ Finset.range n)
    (fun p ↦ p.1 ≠ p.2)
    (fun p ↦ (c p.1 : ℂ) * (c p.2 : ℂ) * Complex.exp ((g p : ℂ) * t * Complex.I))
  have hdiag :
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ ¬ p.1 ≠ p.2),
          (c p.1 : ℂ) * (c p.2 : ℂ) * Complex.exp ((g p : ℂ) * t * Complex.I) = (n : ℂ) := by
    rw [Finset.sum_filter, Finset.sum_product]
    have hdiag_inner : ∀ r ∈ Finset.range n,
        (∑ s ∈ Finset.range n,
          if ¬ r ≠ s then
            (c r : ℂ) * (c s : ℂ) * Complex.exp ((g (r, s) : ℂ) * t * Complex.I)
          else 0) = 1 := by
      intro r hr
      simp only [not_not, Finset.sum_ite_eq]
      simp only [hr, ↓reduceIte, g, sub_self, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
      exact hc_sq r
    rw [Finset.sum_congr rfl hdiag_inner]
    simp
  calc
    ((‖∑ r ∈ Finset.range n, (c r : ℂ) * (Complex.exp (t * Complex.I)) ^ r‖ ^ 2 -
        (n : ℝ) : ℝ) : ℂ)
      = ((‖∑ r ∈ Finset.range n, (c r : ℂ) * z ^ r‖ ^ 2 : ℝ) : ℂ) - (n : ℂ) := by
        push_cast; rfl
    _ = ∑ p ∈ S, (c p.1 : ℂ) * (c p.2 : ℂ) * Complex.exp ((g p : ℂ) * t * Complex.I) := by
        rw [hsum_norm, hprod, ← hpart, hdiag]
        ring

private lemma exists_trigPoly_littlewood_modSq_sub {n : ℕ} (hn : 2 ≤ n) (c : ℕ → ℤ)
    (hc : ∀ r, c r = 1 ∨ c r = -1) :
    ∃ (σ : ℝ) (a : ℤ → ℂ), (σ = 1 ∨ σ = -1) ∧
      (fun t : ℝ ↦
        ((‖∑ r ∈ Finset.range n, (c r : ℂ) *
            (Complex.exp (t * Complex.I)) ^ r‖ ^ 2 - (n : ℝ) : ℝ) : ℂ)) =
        fun t ↦ (σ : ℂ) * (2 * Real.cos (((n - 1 : ℕ) : ℝ) * t)) +
          ∑ j ∈ Finset.Icc (-(n - 1 : ℤ) + 1) ((n - 1 : ℤ) - 1),
            a j * Complex.exp ((j : ℂ) * t * Complex.I) := by
  let m : ℕ := n - 1
  have hm1 : 1 ≤ m := by omega
  have hmn : m + 1 = n := by omega
  let S : Finset (ℕ × ℕ) :=
    (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 ≠ p.2)
  let g : ℕ × ℕ → ℤ := fun p ↦ (p.1 : ℤ) - (p.2 : ℤ)
  let σ : ℝ := ((c 0 * c m : ℤ) : ℝ)
  have hσ : σ = 1 ∨ σ = -1 := by
    dsimp [σ]
    rcases hc 0 with h0 | h0 <;> rcases hc m with hm | hm <;> simp [h0, hm]
  let a : ℤ → ℂ := fun j ↦
    ∑ p ∈ S with g p = j, (c p.1 : ℂ) * (c p.2 : ℂ)
  refine ⟨σ, a, hσ, funext fun t ↦ ?_⟩
  have hmaps : ∀ p ∈ S, g p ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_Icc, g]
    omega
  have hfiber :
      ∑ p ∈ S, (c p.1 : ℂ) * (c p.2 : ℂ) * Complex.exp ((g p : ℂ) * t * Complex.I) =
        ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), a j * Complex.exp ((j : ℂ) * t * Complex.I) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2]
  have hIcc_split :
      Finset.Icc (-(m : ℤ)) (m : ℤ) =
        insert (m : ℤ) (insert (-(m : ℤ)) (Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1))) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hm_not_mem : (m : ℤ) ∉ insert (-(m : ℤ)) (Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnegm_not_mem : -(m : ℤ) ∉ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have ham : a (m : ℤ) = (σ : ℂ) := by
    have hfilt : S.filter (fun p ↦ g p = (m : ℤ)) = {(m, 0)} := by
      ext ⟨r, s⟩
      simp only [S, g, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_singleton, Prod.mk.injEq]
      omega
    dsimp [a, σ]
    rw [hfilt, Finset.sum_singleton]
    push_cast
    ring
  have hanegm : a (-(m : ℤ)) = (σ : ℂ) := by
    have hfilt : S.filter (fun p ↦ g p = -(m : ℤ)) = {(0, m)} := by
      ext ⟨r, s⟩
      simp only [S, g, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_singleton, Prod.mk.injEq]
      omega
    dsimp [a, σ]
    rw [hfilt, Finset.sum_singleton]
    push_cast
    rfl
  have hcos_eq :
      a (m : ℤ) * Complex.exp (((m : ℤ) : ℂ) * t * Complex.I) +
          a (-(m : ℤ)) * Complex.exp (((-(m : ℤ) : ℤ) : ℂ) * t * Complex.I) =
        (σ : ℂ) * (2 * Real.cos (((n - 1 : ℕ) : ℝ) * t)) := by
    rw [ham, hanegm, two_mul_cos_ofReal]
    have hm_coe : ((((n - 1 : ℕ) : ℝ) * t : ℝ) : ℂ) = ((m : ℤ) : ℂ) * (t : ℂ) := by
      dsimp [m]
      rw [Complex.ofReal_mul, Complex.ofReal_natCast, Int.cast_natCast]
    rw [hm_coe, Int.cast_neg]
    simp only [neg_mul]
    ring
  have hgoal_Icc :
      Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1) =
        Finset.Icc (-(n - 1 : ℤ) + 1) ((n - 1 : ℤ) - 1) := by
    congr 1 <;> omega
  calc
    ((‖∑ r ∈ Finset.range n, (c r : ℂ) * (Complex.exp (t * Complex.I)) ^ r‖ ^ 2 -
        (n : ℝ) : ℝ) : ℂ)
      = ∑ p ∈ S, (c p.1 : ℂ) * (c p.2 : ℂ) * Complex.exp ((g p : ℂ) * t * Complex.I) :=
        littlewood_modSq_sub_eq_offDiag_sum n c hc t
    _ = ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), a j * Complex.exp ((j : ℂ) * t * Complex.I) := hfiber
    _ = a (m : ℤ) * Complex.exp (((m : ℤ) : ℂ) * t * Complex.I) +
          a (-(m : ℤ)) * Complex.exp (((-(m : ℤ) : ℤ) : ℂ) * t * Complex.I) +
          ∑ j ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1),
            a j * Complex.exp ((j : ℂ) * t * Complex.I) := by
        rw [hIcc_split, Finset.sum_insert hm_not_mem, Finset.sum_insert hnegm_not_mem, add_assoc]
    _ = (σ : ℂ) * (2 * Real.cos (((n - 1 : ℕ) : ℝ) * t)) +
          ∑ j ∈ Finset.Icc (-(n - 1 : ℤ) + 1) ((n - 1 : ℤ) - 1),
            a j * Complex.exp ((j : ℂ) * t * Complex.I) := by
        rw [hcos_eq, hgoal_Icc]

/-- Extremal cosine trigonometric polynomial expansion of `R_k^P(t) - 2 ^ k` for `1 ≤ k`. -/
theorem exists_trigPoly_rudinShapiroModSqP_sub {k : ℕ} (hk : 1 ≤ k) :
    ∃ (σ : ℝ) (a : ℤ → ℂ), (σ = 1 ∨ σ = -1) ∧
      (fun t : ℝ ↦ (rudinShapiroModSqP k t - (2 ^ k : ℝ) : ℂ)) =
        fun t ↦ (σ : ℂ) * (2 * Real.cos (((2 ^ k - 1 : ℕ) : ℝ) * t)) +
          ∑ j ∈ Finset.Icc (-(2 ^ k - 1 : ℤ) + 1) ((2 ^ k - 1 : ℤ) - 1),
            a j * Complex.exp ((j : ℂ) * t * Complex.I) := by
  have hn : 2 ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hc : ∀ r, TauCeti.rudinShapiroSign r = 1 ∨ TauCeti.rudinShapiroSign r = -1 := fun r ↦ by
    rw [TauCeti.rudinShapiroSign_def]
    cases TauCeti.rudinShapiro r <;> simp
  obtain ⟨σ, a, hσ, heq⟩ :=
    exists_trigPoly_littlewood_modSq_sub hn TauCeti.rudinShapiroSign hc
  refine ⟨σ, a, hσ, ?_⟩
  have hfun :
      (fun t : ℝ ↦ (rudinShapiroModSqP k t - (2 ^ k : ℝ) : ℂ)) =
        fun t : ℝ ↦
          ((‖∑ r ∈ Finset.range (2 ^ k), (TauCeti.rudinShapiroSign r : ℂ) *
              (Complex.exp (t * Complex.I)) ^ r‖ ^ 2 - ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ) := by
    ext t
    rw [rudinShapiroModSqP_def, eval_rudinShapiroP, TauCeti.rudinShapiroPolyP_def]
    norm_num
  rw [hfun, heq]
  ext t
  norm_num

/-- Extremal cosine trigonometric polynomial expansion of `R_k^Q(t) - 2 ^ k` for `1 ≤ k`. -/
theorem exists_trigPoly_rudinShapiroModSqQ_sub {k : ℕ} (hk : 1 ≤ k) :
    ∃ (σ : ℝ) (a : ℤ → ℂ), (σ = 1 ∨ σ = -1) ∧
      (fun t : ℝ ↦ (rudinShapiroModSqQ k t - (2 ^ k : ℝ) : ℂ)) =
        fun t ↦ (σ : ℂ) * (2 * Real.cos (((2 ^ k - 1 : ℕ) : ℝ) * t)) +
          ∑ j ∈ Finset.Icc (-(2 ^ k - 1 : ℤ) + 1) ((2 ^ k - 1 : ℤ) - 1),
            a j * Complex.exp ((j : ℂ) * t * Complex.I) := by
  obtain ⟨σ, a, hσ, heq⟩ := exists_trigPoly_rudinShapiroModSqP_sub hk
  refine ⟨-σ, (fun j ↦ -a j), ?_, ?_⟩
  · rcases hσ with rfl | rfl <;> simp
  · ext t
    have hsub : (rudinShapiroModSqQ k t : ℂ) - ((2 ^ k : ℝ) : ℂ) =
        -((rudinShapiroModSqP k t : ℂ) - ((2 ^ k : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, rudinShapiroModSqQ_sub_eq_neg,
        Complex.ofReal_neg]
    have ht := congrFun heq t
    rw [hsub, ht]
    push_cast
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring

end Papers.arxiv_2210_04385
