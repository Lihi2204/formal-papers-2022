module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam W. Marcus, "Finite Free Point
   Processes", arXiv:2205.00495 (v1), https://arxiv.org/abs/2205.00495. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2205_00495.Preliminaries

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration

/-!
# Characteristic Polynomials, Power-Series Differential Operators, and Additive Convolution

This module formalizes the characteristic-polynomial differential calculus and the finite free
additive convolution theorem under $\mathcal{SPM}_n$-conjugation invariance from Section 2
("Hermitian eigenvalues") of Adam W. Marcus, *Finite Free Point Processes* (`arXiv:2205.00495v1`),
under standard Lean axioms:

1. **Characteristic polynomials and formal power-series differential calculus**:
   additive and subtractive characteristic polynomials `detAddCharPoly` ($\det[x I_n + A]$) and
   `detSubCharPoly` ($\det[x I_n - A]$), principal-minor and Leibniz coefficient expansions, the
   formal differential operator `powerSeriesDerivApply` ($P(\partial)\{p\}$), multiplicativity
   $(PQ)(\partial)\{p\} = P(\partial)\{Q(\partial)\{p\}\}$, the right-inverse series
   `polyToDerivSeries`, the heat/Hermite operator `expNegThetaDerivSq` ($e^{-\theta\partial^2}$)
   with its semigroup law, and the Hermite polynomial bridge
   $e^{-\frac{1}{2}\partial^2}\{x^n\} = He_n(x)$.
2. **Additive convolution under $\mathcal{SPM}_n$-conjugation invariance**:
   both the deterministic $\mathcal{SPM}_n$-conjugation averaging identity
   `avg_spmConj_detAddCharPoly` and the probabilistic convolution theorem
   `expect_detAddCharPoly_add_of_isSPMConjInvariant` (together with its subtractive counterpart
   `expect_detSubCharPoly_add_of_isSPMConjInvariant`).

## Main declarations

- `Papers.arxiv_2205_00495.detAddCharPoly`, `Papers.arxiv_2205_00495.detSubCharPoly`,
  `Papers.arxiv_2205_00495.coeff_detAddCharPoly_eq_sum_minors`,
  `Papers.arxiv_2205_00495.coeff_detAddCharPoly_eq_perm_sum`
- `Papers.arxiv_2205_00495.powerSeriesDerivApply`,
  `Papers.arxiv_2205_00495.powerSeriesDerivApply_mul`,
  `Papers.arxiv_2205_00495.polyToDerivSeries`,
  `Papers.arxiv_2205_00495.expNegThetaDerivSq`,
  `Papers.arxiv_2205_00495.expNegThetaDerivSq_add`,
  `Papers.arxiv_2205_00495.powerSeriesDerivApply_expNegThetaDerivSq_half_X_pow`
- `Papers.arxiv_2205_00495.avg_spmConj_detAddCharPoly`,
  `Papers.arxiv_2205_00495.expect_detAddCharPoly_add_of_isSPMConjInvariant`,
  `Papers.arxiv_2205_00495.expect_detSubCharPoly_add_of_isSPMConjInvariant`

## Source correspondence

Corresponds to `main.super.tex` (`arXiv:2205.00495v1`),
Section 2:
- `\label{thm:additive_conv}`: `avg_spmConj_detAddCharPoly`,
  `expect_detAddCharPoly_add_of_isSPMConjInvariant`,
  `expect_detSubCharPoly_add_of_isSPMConjInvariant`.
- `\label{lem:hermite}` (power-series operator and Hermite polynomial representation):
  `expNegThetaDerivSq`, `expNegThetaDerivSq_add`,
  `powerSeriesDerivApply_expNegThetaDerivSq_half_X_pow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_00495

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Nat Polynomial

/-! ### 1. Characteristic Polynomials and Power-Series Differential Calculus -/

section CharPolyAndDerivOper

/-- The additive characteristic polynomial $\det[x I_n + A] \in \mathbb{R}[x]$ of an
$n \times n$ real matrix $A$. -/
noncomputable def detAddCharPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ[X] :=
  (Matrix.scalar (Fin n) Polynomial.X + A.map Polynomial.C).det

/-- Definitional unfolding of `detAddCharPoly`. -/
theorem detAddCharPoly_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    detAddCharPoly A = (Matrix.scalar (Fin n) Polynomial.X + A.map Polynomial.C).det := rfl

/-- The subtractive characteristic polynomial $\det[x I_n - A] \in \mathbb{R}[x]$ of an
$n \times n$ real matrix $A$. -/
noncomputable def detSubCharPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ[X] :=
  (Matrix.scalar (Fin n) Polynomial.X - A.map Polynomial.C).det

/-- Definitional unfolding of `detSubCharPoly`. -/
theorem detSubCharPoly_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    detSubCharPoly A = (Matrix.scalar (Fin n) Polynomial.X - A.map Polynomial.C).det := rfl

/-- `detSubCharPoly A` coincides with Mathlib's `Matrix.charpoly A`. -/
theorem detSubCharPoly_eq_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    detSubCharPoly A = A.charpoly := by
  rw [detSubCharPoly_def, Matrix.charpoly]; rfl

/-- `detSubCharPoly A` equals `detAddCharPoly (-A)`. -/
theorem detSubCharPoly_eq_detAddCharPoly_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    detSubCharPoly A = detAddCharPoly (-A) := by
  rw [detSubCharPoly_def, detAddCharPoly_def, Matrix.map_neg _ (map_neg Polynomial.C),
    sub_eq_add_neg]

/-- `detAddCharPoly A` equals `detSubCharPoly (-A)`. -/
theorem detAddCharPoly_eq_detSubCharPoly_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    detAddCharPoly A = detSubCharPoly (-A) := by
  rw [detSubCharPoly_eq_detAddCharPoly_neg, neg_neg]

/-- The degree of `detAddCharPoly A` is equal to `n`. -/
theorem natDegree_detAddCharPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (detAddCharPoly A).natDegree = n := by
  rw [detAddCharPoly_eq_detSubCharPoly_neg, detSubCharPoly_eq_charpoly,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- The degree of `detAddCharPoly A` is at most `n`. -/
theorem natDegree_detAddCharPoly_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (detAddCharPoly A).natDegree ≤ n := (natDegree_detAddCharPoly A).le

/-- The degree of `detSubCharPoly A` is equal to `n`. -/
theorem natDegree_detSubCharPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (detSubCharPoly A).natDegree = n := by
  rw [detSubCharPoly_eq_charpoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- The degree of `detSubCharPoly A` is at most `n`. -/
theorem natDegree_detSubCharPoly_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (detSubCharPoly A).natDegree ≤ n := (natDegree_detSubCharPoly A).le

/-- Evaluation of `detAddCharPoly A` at `x : ℝ` equals $\det(x I_n + A)$. -/
theorem eval_detAddCharPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    (detAddCharPoly A).eval x = (x • (1 : Matrix (Fin n) (Fin n) ℝ) + A).det := by
  rw [detAddCharPoly_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j; by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply]

/-- Evaluation of `detSubCharPoly A` at `x : ℝ` equals $\det(x I_n - A)$. -/
theorem eval_detSubCharPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    (detSubCharPoly A).eval x = (x • (1 : Matrix (Fin n) (Fin n) ℝ) - A).det := by
  rw [detSubCharPoly_eq_detAddCharPoly_neg, eval_detAddCharPoly, sub_eq_add_neg]

/-- Principal minor expansion of `detAddCharPoly A`: for `r ≤ n`, the coefficient of $x^{n - r}$
in $\det[x I_n + A]$ equals the sum of all $r \times r$ principal minors of $A$. -/
theorem coeff_detAddCharPoly_eq_sum_minors {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {r : ℕ}
    (hr : r ≤ n) :
    (detAddCharPoly A).coeff (n - r) =
      ∑ s ∈ Finset.univ.powersetCard r,
        (A.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det := by
  rw [detAddCharPoly_eq_detSubCharPoly_neg, detSubCharPoly_eq_charpoly]
  have hchar := Matrix.charpoly_coeff_eq_sum_minors (-A) r (by simpa using hr)
  rw [Fintype.card_fin] at hchar; rw [hchar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hcard : Fintype.card s = r := by simpa using (Finset.mem_powersetCard.mp hs).2
  rw [show (-A).submatrix (Subtype.val : s → Fin n) Subtype.val =
      -(A.submatrix Subtype.val Subtype.val) from rfl,
    Matrix.det_neg, hcard, ← mul_assoc, ← pow_add, ← two_mul,
    (even_two_mul r).neg_one_pow, one_mul]

/-- Leibniz permutation expansion of the degree-`d` coefficient of `detAddCharPoly A` for
`d ≤ n`. -/
theorem coeff_detAddCharPoly_eq_perm_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {d : ℕ} (hd : d ≤ n) :
    (detAddCharPoly A).coeff d =
      ∑ s ∈ Finset.univ.powersetCard (n - d),
        ∑ π : Equiv.Perm s, (Equiv.Perm.sign π : ℝ) * ∏ i : s, A (π i).1 i.1 := by
  have hc := coeff_detAddCharPoly_eq_sum_minors A (r := n - d) (Nat.sub_le n d)
  rw [Nat.sub_sub_self hd] at hc; rw [hc]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [Matrix.det_apply']; rfl

/-- Formal power-series differential operator $P(\partial)\{p\}$ acting on univariate real
polynomials by $P(\partial)\{p\} = \sum_{k=0}^{\deg p} [y^k]P(y) \, p^{(k)}$. -/
noncomputable def powerSeriesDerivApply (P : PowerSeries ℝ) (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), (PowerSeries.coeff k P) • (Polynomial.derivative^[k] p)

/-- Definitional unfolding of `powerSeriesDerivApply`. -/
theorem powerSeriesDerivApply_def (P : PowerSeries ℝ) (p : ℝ[X]) :
    powerSeriesDerivApply P p =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        (PowerSeries.coeff k P) • (Polynomial.derivative^[k] p) := rfl

/-- The sum defining `powerSeriesDerivApply P p` can be extended to any upper bound
`N ≥ p.natDegree`. -/
theorem powerSeriesDerivApply_eq_sum_of_natDegree_le {P : PowerSeries ℝ} {p : ℝ[X]} {N : ℕ}
    (hN : p.natDegree ≤ N) :
    powerSeriesDerivApply P p =
      ∑ k ∈ Finset.range (N + 1), (PowerSeries.coeff k P) • (Polynomial.derivative^[k] p) := by
  rw [powerSeriesDerivApply_def]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun k hk hkn ↦ ?_
  rw [Finset.mem_range] at hk hkn
  rw [Polynomial.iterate_derivative_eq_zero (by omega), smul_zero]

/-- Degree bound for `powerSeriesDerivApply`: $\deg(P(\partial)\{p\}) \le \deg p$. -/
theorem natDegree_powerSeriesDerivApply_le (P : PowerSeries ℝ) (p : ℝ[X]) :
    (powerSeriesDerivApply P p).natDegree ≤ p.natDegree := by
  rw [powerSeriesDerivApply_def]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ ↦ ?_)
  exact (Polynomial.natDegree_smul_le _ _).trans
    ((Polynomial.natDegree_iterate_derivative p k).trans (Nat.sub_le _ _))

/-- Action of the identity power series `1`: $1(\partial)\{p\} = p$. -/
@[simp]
theorem powerSeriesDerivApply_one (p : ℝ[X]) : powerSeriesDerivApply 1 p = p := by
  rw [powerSeriesDerivApply_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [PowerSeries.coeff_one, hk]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

/-- Action of the zero power series `0`: $0(\partial)\{p\} = 0$. -/
@[simp]
theorem powerSeriesDerivApply_zero (p : ℝ[X]) : powerSeriesDerivApply 0 p = 0 := by
  simp [powerSeriesDerivApply_def]

/-- Additivity of `powerSeriesDerivApply` in the power-series argument. -/
theorem powerSeriesDerivApply_add (P Q : PowerSeries ℝ) (p : ℝ[X]) :
    powerSeriesDerivApply (P + Q) p = powerSeriesDerivApply P p + powerSeriesDerivApply Q p := by
  simp_rw [powerSeriesDerivApply_def, map_add, add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `powerSeriesDerivApply` in the power-series argument. -/
theorem powerSeriesDerivApply_smul (c : ℝ) (P : PowerSeries ℝ) (p : ℝ[X]) :
    powerSeriesDerivApply (c • P) p = c • powerSeriesDerivApply P p := by
  simp_rw [powerSeriesDerivApply_def, map_smul, smul_assoc, ← Finset.smul_sum]

private theorem iterate_derivative_add (k : ℕ) (p q : ℝ[X]) :
    Polynomial.derivative^[k] (p + q) =
      Polynomial.derivative^[k] p + Polynomial.derivative^[k] q := by
  induction k with | zero => simp | succ k ih => simp [Function.iterate_succ_apply', ih]

private theorem iterate_derivative_sub (k : ℕ) (p q : ℝ[X]) :
    Polynomial.derivative^[k] (p - q) =
      Polynomial.derivative^[k] p - Polynomial.derivative^[k] q := by
  induction k with | zero => simp | succ k ih => simp [Function.iterate_succ_apply', ih]

/-- Additivity of `powerSeriesDerivApply` in the polynomial argument. -/
theorem powerSeriesDerivApply_map_add (P : PowerSeries ℝ) (p q : ℝ[X]) :
    powerSeriesDerivApply P (p + q) = powerSeriesDerivApply P p + powerSeriesDerivApply P q := by
  rw [powerSeriesDerivApply_eq_sum_of_natDegree_le (Polynomial.natDegree_add_le p q),
    powerSeriesDerivApply_eq_sum_of_natDegree_le (le_max_left p.natDegree q.natDegree),
    powerSeriesDerivApply_eq_sum_of_natDegree_le (le_max_right p.natDegree q.natDegree)]
  simp_rw [iterate_derivative_add, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `powerSeriesDerivApply` in the polynomial argument. -/
theorem powerSeriesDerivApply_map_smul (P : PowerSeries ℝ) (c : ℝ) (p : ℝ[X]) :
    powerSeriesDerivApply P (c • p) = c • powerSeriesDerivApply P p := by
  rw [powerSeriesDerivApply_eq_sum_of_natDegree_le (Polynomial.natDegree_smul_le c p),
    powerSeriesDerivApply_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.iterate_derivative_smul, smul_comm]

/-- Subtractivity of `powerSeriesDerivApply` in the polynomial argument. -/
theorem powerSeriesDerivApply_map_sub (P : PowerSeries ℝ) (p q : ℝ[X]) :
    powerSeriesDerivApply P (p - q) = powerSeriesDerivApply P p - powerSeriesDerivApply P q := by
  rw [powerSeriesDerivApply_eq_sum_of_natDegree_le (Polynomial.natDegree_sub_le p q),
    powerSeriesDerivApply_eq_sum_of_natDegree_le (le_max_left p.natDegree q.natDegree),
    powerSeriesDerivApply_eq_sum_of_natDegree_le (le_max_right p.natDegree q.natDegree)]
  simp_rw [iterate_derivative_sub, smul_sub, Finset.sum_sub_distrib]

/-- Commutation of `Polynomial.derivative` with `powerSeriesDerivApply`. -/
theorem derivative_powerSeriesDerivApply (P : PowerSeries ℝ) (p : ℝ[X]) :
    Polynomial.derivative (powerSeriesDerivApply P p) =
      powerSeriesDerivApply P (Polynomial.derivative p) := by
  rw [powerSeriesDerivApply_eq_sum_of_natDegree_le
      ((Polynomial.natDegree_derivative_le p).trans (Nat.sub_le _ _)),
    powerSeriesDerivApply_def, Polynomial.derivative_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Polynomial.derivative_smul, ← Function.iterate_succ_apply' Polynomial.derivative k p,
      ← Function.iterate_succ_apply Polynomial.derivative k p]

/-- Multiplicativity of formal power-series differential operators:
$(PQ)(\partial)\{p\} = P(\partial)\{Q(\partial)\{p\}\}$. -/
theorem powerSeriesDerivApply_mul (P Q : PowerSeries ℝ) (p : ℝ[X]) :
    powerSeriesDerivApply (P * Q) p = powerSeriesDerivApply P (powerSeriesDerivApply Q p) := by
  let N := p.natDegree
  rw [powerSeriesDerivApply_def,
    powerSeriesDerivApply_eq_sum_of_natDegree_le (natDegree_powerSeriesDerivApply_le Q p)]
  let F : ℕ × ℕ → ℝ[X] := fun a ↦
    (PowerSeries.coeff a.1 P * PowerSeries.coeff a.2 Q) • (Polynomial.derivative^[a.1 + a.2] p)
  have hLHS : (∑ k ∈ Finset.range (N + 1),
      (PowerSeries.coeff k (P * Q)) • (Polynomial.derivative^[k] p)) =
      ∑ a ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun a : ℕ × ℕ ↦ a.1 + a.2 < N + 1), F a := by
    have hmap : ∀ a ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun a : ℕ × ℕ ↦ a.1 + a.2 < N + 1), a.1 + a.2 ∈ Finset.range (N + 1) :=
      fun _ ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
    rw [← Finset.sum_fiberwise_of_maps_to hmap F]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.sum_smul]
    have hfilt : ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun a : ℕ × ℕ ↦ a.1 + a.2 < N + 1)).filter (fun a ↦ a.1 + a.2 = k) =
        Finset.antidiagonal k := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_antidiagonal]
      rw [Finset.mem_range] at hk
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨⟨by omega, by omega⟩, by omega⟩, h⟩⟩
    rw [hfilt]
    exact Finset.sum_congr rfl fun a ha ↦ by dsimp only [F]; rw [Finset.mem_antidiagonal.mp ha]
  have hRHS : (∑ i ∈ Finset.range (N + 1),
      (PowerSeries.coeff i P) • (Polynomial.derivative^[i] (powerSeriesDerivApply Q p))) =
      ∑ a ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), F a := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [powerSeriesDerivApply_def, Polynomial.iterate_derivative_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [F]
      rw [Polynomial.iterate_derivative_smul, smul_smul, Function.iterate_add_apply]
  rw [hLHS, hRHS]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha_not ↦ ?_
  simp only [Finset.mem_filter, not_and, not_lt] at ha_not
  have hlt : N < a.1 + a.2 := by
    by_contra hle; exact absurd (Nat.lt_succ_iff.mpr (not_lt.mp hle)) (not_lt.mpr (ha_not ‹_›))
  simp [F, Polynomial.iterate_derivative_eq_zero hlt]

private theorem iterate_derivative_X_pow (n k : ℕ) :
    Polynomial.derivative^[k] (Polynomial.X ^ n : ℝ[X]) =
      (n.descFactorial k : ℝ) • Polynomial.X ^ (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_smul, Polynomial.derivative_X_pow,
      ← Polynomial.smul_eq_C_mul, smul_smul, ← Nat.cast_mul, mul_comm (n.descFactorial k),
      ← Nat.descFactorial_succ, Nat.sub_sub]

private theorem descFactorial_mul_factorial {n k : ℕ} (hk : k ≤ n) :
    n.descFactorial k * (n - k)! = n ! := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm k ! _,
    Nat.choose_mul_factorial_mul_factorial hk]

/-- Explicit coefficient formula for `powerSeriesDerivApply P (Polynomial.X ^ n)`. -/
theorem coeff_powerSeriesDerivApply_X_pow (P : PowerSeries ℝ) (n m : ℕ) :
    (powerSeriesDerivApply P (Polynomial.X ^ n)).coeff m =
      if m ≤ n then PowerSeries.coeff (n - m) P * (n ! : ℝ) / (m ! : ℝ) else 0 := by
  rw [powerSeriesDerivApply_eq_sum_of_natDegree_le (Polynomial.natDegree_X_pow_le n)]
  simp_rw [iterate_derivative_X_pow, smul_smul, Polynomial.finsetSum_coeff,
    AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, smul_eq_mul]
  split_ifs with hmn
  · have huniq : ∀ k ∈ Finset.range (n + 1), k ≠ n - m →
        PowerSeries.coeff k P * (n.descFactorial k : ℝ) *
          (if m = n - k then (1 : ℝ) else 0) = 0 := fun k hk hne ↦ by
      rw [Finset.mem_range] at hk; rw [ite_eq_right (fun hm ↦ hne (by omega)), mul_zero]
    rw [Finset.sum_eq_single (n - m) huniq (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
      ite_eq_left (by omega), mul_one]
    have hfac : (n.descFactorial (n - m) : ℝ) * (m ! : ℝ) = (n ! : ℝ) := by
      have hnat := congrArg (Nat.cast (R := ℝ)) (descFactorial_mul_factorial (by omega : n - m ≤ n))
      rw [Nat.sub_sub_self hmn] at hnat; simpa [Nat.cast_mul] using hnat
    rw [eq_div_iff (Nat.cast_ne_zero.mpr m.factorial_ne_zero), mul_assoc, hfac]
  · exact Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right (fun hm ↦ hmn (by omega)), mul_zero]

/-- Explicit right-inverse power series to the differential action on $x^n$: for a polynomial
$p$ of degree at most $n$, `polyToDerivSeries n p` satisfies $(P(\partial))\{x^n\} = p(x)$. -/
noncomputable def polyToDerivSeries (n : ℕ) (p : ℝ[X]) : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ if k ≤ n then ((n - k)! : ℝ) / (n ! : ℝ) * p.coeff (n - k) else 0

/-- Definitional unfolding of `polyToDerivSeries`. -/
theorem polyToDerivSeries_def (n : ℕ) (p : ℝ[X]) :
    polyToDerivSeries n p =
      PowerSeries.mk fun k ↦
        if k ≤ n then ((n - k)! : ℝ) / (n ! : ℝ) * p.coeff (n - k) else 0 := rfl

/-- Coefficient formula for `polyToDerivSeries`. -/
@[simp]
theorem coeff_polyToDerivSeries (n k : ℕ) (p : ℝ[X]) :
    PowerSeries.coeff k (polyToDerivSeries n p) =
      if k ≤ n then ((n - k)! : ℝ) / (n ! : ℝ) * p.coeff (n - k) else 0 :=
  PowerSeries.coeff_mk k _

/-- For every polynomial $p$ of degree at most $n$, `polyToDerivSeries n p` realizes $p$ under
`powerSeriesDerivApply · (X ^ n)`. -/
theorem powerSeriesDerivApply_polyToDerivSeries {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    powerSeriesDerivApply (polyToDerivSeries n p) (Polynomial.X ^ n) = p := by
  ext m; rw [coeff_powerSeriesDerivApply_X_pow]
  split_ifs with hmn
  · rw [coeff_polyToDerivSeries, ite_eq_left (Nat.sub_le n m), Nat.sub_sub_self hmn]
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp [hm_ne, hn_ne]
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (Nat.lt_of_not_ge hmn))).symm

/-- Uniqueness of the truncated coefficients of $P$ solving $P(\partial)\{x^n\} = p$. -/
theorem coeff_eq_of_powerSeriesDerivApply_X_pow {n : ℕ} {P : PowerSeries ℝ} {p : ℝ[X]}
    (hP : powerSeriesDerivApply P (Polynomial.X ^ n) = p) {k : ℕ} (hk : k ≤ n) :
    PowerSeries.coeff k P = ((n - k)! : ℝ) / (n ! : ℝ) * p.coeff (n - k) := by
  have hc := congrArg (fun q : ℝ[X] ↦ q.coeff (n - k)) hP
  rw [coeff_powerSeriesDerivApply_X_pow, ite_eq_left (Nat.sub_le n k), Nat.sub_sub_self hk] at hc
  have hnk_ne : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← hc]; field_simp [hnk_ne, hn_ne]

/-- The formal heat/Hermite power series $e^{-\theta \partial^2} =
\sum_{i=0}^\infty \frac{(-\theta)^i}{i!} y^{2i}$. -/
noncomputable def expNegThetaDerivSq (θ : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun m ↦ if Even m then (-θ) ^ (m / 2) / ((m / 2)! : ℝ) else 0

/-- Definitional unfolding of `expNegThetaDerivSq`. -/
theorem expNegThetaDerivSq_def (θ : ℝ) :
    expNegThetaDerivSq θ =
      PowerSeries.mk fun m ↦ if Even m then (-θ) ^ (m / 2) / ((m / 2)! : ℝ) else 0 := rfl

/-- Even-indexed coefficients of `expNegThetaDerivSq θ`. -/
@[simp]
theorem coeff_expNegThetaDerivSq_two_mul (θ : ℝ) (i : ℕ) :
    PowerSeries.coeff (2 * i) (expNegThetaDerivSq θ) = (-θ) ^ i / (i ! : ℝ) := by
  rw [expNegThetaDerivSq_def, PowerSeries.coeff_mk, ite_eq_left (even_two_mul i),
    Nat.mul_div_right i two_pos]

/-- Odd-indexed coefficients of `expNegThetaDerivSq θ` vanish. -/
@[simp]
theorem coeff_expNegThetaDerivSq_two_mul_add_one (θ : ℝ) (i : ℕ) :
    PowerSeries.coeff (2 * i + 1) (expNegThetaDerivSq θ) = 0 := by
  rw [expNegThetaDerivSq_def, PowerSeries.coeff_mk,
    ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one i))]

/-- At $\theta = 0$, `expNegThetaDerivSq 0` equals the identity power series `1`. -/
@[simp]
theorem expNegThetaDerivSq_zero : expNegThetaDerivSq 0 = 1 := by
  ext m
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hodd
  · rw [← two_mul, coeff_expNegThetaDerivSq_two_mul, PowerSeries.coeff_one]; cases k <;> simp
  · rw [expNegThetaDerivSq_def, PowerSeries.coeff_mk,
      ite_eq_right (Nat.not_even_iff_odd.mpr hodd), PowerSeries.coeff_one,
      ite_eq_right (fun hm ↦ by subst hm; exact Nat.not_odd_zero hodd)]

/-- Semigroup law for the heat/Hermite power series:
$e^{-(\theta_1 + \theta_2)\partial^2} = e^{-\theta_1 \partial^2} e^{-\theta_2 \partial^2}$. -/
theorem expNegThetaDerivSq_add (θ₁ θ₂ : ℝ) :
    expNegThetaDerivSq (θ₁ + θ₂) = expNegThetaDerivSq θ₁ * expNegThetaDerivSq θ₂ := by
  ext m; rw [PowerSeries.coeff_mul]
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hodd
  · rw [← two_mul, coeff_expNegThetaDerivSq_two_mul]
    have hsplit : (∑ p ∈ Finset.antidiagonal (2 * k),
        PowerSeries.coeff p.1 (expNegThetaDerivSq θ₁) *
          PowerSeries.coeff p.2 (expNegThetaDerivSq θ₂)) =
        ∑ p ∈ (Finset.antidiagonal (2 * k)).filter (fun p : ℕ × ℕ ↦ Even p.1),
          PowerSeries.coeff p.1 (expNegThetaDerivSq θ₁) *
            PowerSeries.coeff p.2 (expNegThetaDerivSq θ₂) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hnot ↦ ?_
      obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp (fun hev ↦ hnot (Finset.mem_filter.mpr ⟨‹_›, hev⟩))
      rw [hj, coeff_expNegThetaDerivSq_two_mul_add_one, zero_mul]
    rw [hsplit]
    have hbij : (∑ p ∈ (Finset.antidiagonal (2 * k)).filter (fun p : ℕ × ℕ ↦ Even p.1),
        PowerSeries.coeff p.1 (expNegThetaDerivSq θ₁) *
          PowerSeries.coeff p.2 (expNegThetaDerivSq θ₂)) =
        ∑ i ∈ Finset.range (k + 1),
          ((-θ₁) ^ i / (i ! : ℝ)) * ((-θ₂) ^ (k - i) / ((k - i)! : ℝ)) := by
      refine Finset.sum_bij (fun p _ ↦ p.1 / 2) ?_ ?_ ?_ ?_
      · intro p hp; rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
        exact Finset.mem_range.mpr (by omega)
      · intro p₁ hp₁ p₂ hp₂ _; rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp₁ hp₂
        obtain ⟨a₁, _⟩ := hp₁.2; obtain ⟨a₂, _⟩ := hp₂.2; ext <;> omega
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨(2 * i, 2 * (k - i)), Finset.mem_filter.mpr
          ⟨Finset.mem_antidiagonal.mpr (by omega), even_two_mul i⟩, Nat.mul_div_right i two_pos⟩
      · intro p hp; rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp; obtain ⟨a, _⟩ := hp.2
        have hp1 : p.1 = 2 * a := by omega
        have hp2 : p.2 = 2 * (k - a) := by omega
        rw [hp1, hp2, Nat.mul_div_right a two_pos, coeff_expNegThetaDerivSq_two_mul,
          coeff_expNegThetaDerivSq_two_mul]
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [hbij, div_eq_iff hk_ne, Finset.sum_mul, show -(θ₁ + θ₂) = -θ₁ + -θ₂ by ring, add_pow]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi_ne : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
    have hki_ne : ((k - i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - i).factorial_ne_zero
    have hch := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_factorial_mul_factorial hik)
    push_cast at hch
    symm
    calc ((-θ₁) ^ i / (i ! : ℝ)) * ((-θ₂) ^ (k - i) / ((k - i)! : ℝ)) * (k ! : ℝ)
        = (-θ₁) ^ i * (-θ₂) ^ (k - i) * ((k ! : ℝ) / ((i ! : ℝ) * ((k - i)! : ℝ))) := by ring
      _ = (-θ₁) ^ i * (-θ₂) ^ (k - i) * (k.choose i : ℝ) := by
          congr 1; rw [div_eq_iff (mul_ne_zero hi_ne hki_ne)]; linarith
  · rw [expNegThetaDerivSq_def, PowerSeries.coeff_mk,
      ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
    symm; refine Finset.sum_eq_zero fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
    rcases Nat.even_or_odd p.1 with ⟨a, _⟩ | ⟨a, ha⟩
    · obtain ⟨b, _⟩ := hodd
      rw [show p.2 = 2 * (b - a) + 1 by omega, coeff_expNegThetaDerivSq_two_mul_add_one, mul_zero]
    · rw [ha, coeff_expNegThetaDerivSq_two_mul_add_one, zero_mul]

/-- Explicit finite sum expansion of `powerSeriesDerivApply (expNegThetaDerivSq θ) p`:
$e^{-\theta \partial^2}\{p\} = \sum_{i=0}^{\lfloor \deg p / 2 \rfloor} \frac{(-\theta)^i}{i!}
p^{(2i)}$. -/
theorem powerSeriesDerivApply_expNegThetaDerivSq (θ : ℝ) (p : ℝ[X]) :
    powerSeriesDerivApply (expNegThetaDerivSq θ) p =
      ∑ i ∈ Finset.range (p.natDegree / 2 + 1),
        ((-θ) ^ i / (i ! : ℝ)) • (Polynomial.derivative^[2 * i] p) := by
  rw [powerSeriesDerivApply_def]
  have hsplit : (∑ k ∈ Finset.range (p.natDegree + 1),
      (PowerSeries.coeff k (expNegThetaDerivSq θ)) • (Polynomial.derivative^[k] p)) =
      ∑ k ∈ (Finset.range (p.natDegree + 1)).filter Even,
        (PowerSeries.coeff k (expNegThetaDerivSq θ)) • (Polynomial.derivative^[k] p) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hnot ↦ ?_
    obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp fun hev ↦ hnot (Finset.mem_filter.mpr ⟨‹_›, hev⟩)
    rw [hj, coeff_expNegThetaDerivSq_two_mul_add_one, zero_smul]
  rw [hsplit]
  refine Finset.sum_bij (fun k _ ↦ k / 2) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk
    exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ _; rw [Finset.mem_filter] at hk₁ hk₂
    obtain ⟨_, _⟩ := hk₁.2; obtain ⟨_, _⟩ := hk₂.2; omega
  · intro i hi; rw [Finset.mem_range] at hi
    exact ⟨2 * i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), even_two_mul i⟩,
      Nat.mul_div_right i two_pos⟩
  · intro k hk; rw [Finset.mem_filter] at hk; obtain ⟨a, _⟩ := hk.2
    have hk2 : k = 2 * a := by omega
    rw [hk2, Nat.mul_div_right a two_pos, coeff_expNegThetaDerivSq_two_mul]

private theorem two_mul_factorial_eq_doubleFactorial (m : ℕ) :
    (2 * m)! = 2 ^ m * m ! * (2 * m - 1)‼ := by
  cases m with
  | zero => simp
  | succ m =>
    have h1 := Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, Nat.doubleFactorial_two_mul] at h1
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    exact h1

/-- Hermite polynomial bridge: $e^{-\frac{1}{2}\partial^2}\{x^n\} = He_n(x)$ in $\mathbb{R}[x]$,
where `Polynomial.hermite` is the probabilists' Hermite polynomial. -/
theorem powerSeriesDerivApply_expNegThetaDerivSq_half_X_pow (n : ℕ) :
    powerSeriesDerivApply (expNegThetaDerivSq (1 / 2)) (Polynomial.X ^ n) =
      (Polynomial.hermite n).map (Int.castRingHom ℝ) := by
  ext k
  rw [coeff_powerSeriesDerivApply_X_pow, Polynomial.coeff_map, Int.coe_castRingHom,
    Polynomial.coeff_hermite]
  by_cases hkn : k ≤ n <;> by_cases hev : Even (n + k)
  · rw [ite_eq_left hkn, ite_eq_left hev]
    obtain ⟨m, _⟩ := (Nat.even_sub hkn).mpr (Nat.even_add.mp hev)
    have hn_k : n - k = 2 * m := by omega
    rw [hn_k, coeff_expNegThetaDerivSq_two_mul, Nat.mul_div_right m two_pos]
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have h2m_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * m ≤ n)
    rw [show n - 2 * m = k by omega, ← hn_k, Nat.choose_symm hkn, hn_k,
      two_mul_factorial_eq_doubleFactorial] at hch
    have hreal := congrArg (Nat.cast (R := ℝ)) hch
    push_cast at hreal
    rw [show (-(1 / 2 : ℝ)) ^ m = (-1 : ℝ) ^ m * (2 ^ m)⁻¹ by
      rw [neg_eq_neg_one_mul, mul_pow, one_div, inv_pow]]
    push_cast
    field_simp [hm_ne, hk_ne, h2m_ne]
    rw [← hreal]; ring
  · rw [ite_eq_left hkn, ite_eq_right hev]
    rw [Nat.even_add, ← Nat.even_sub hkn] at hev
    obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hev
    rw [hj, coeff_expNegThetaDerivSq_two_mul_add_one]
    simp
  · rw [ite_eq_right hkn, ite_eq_left hev, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]
    simp
  · simp [hkn, hev]

end CharPolyAndDerivOper

/-! ### 2. Additive Convolution via $\mathcal{SPM}_n$-Conjugation -/

section AdditiveConvolution

private theorem signedPermMatrix_conj_apply {n : ℕ} (g : SignedPerm n)
    (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (signedPermMatrix g * B * (signedPermMatrix g)ᵀ) i j =
      rademacherSign (g.sign (g.perm.symm i)) *
        rademacherSign (g.sign (g.perm.symm j)) * B (g.perm.symm i) (g.perm.symm j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (g.perm.symm j)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (g.perm.symm i)]
    · simp only [Matrix.transpose_apply, signedPermMatrix_apply, Equiv.apply_symm_apply,
        ↓reduceIte, mul_one, rademacherSign_apply]; ring
    · intro k _ hk
      have hki : g.perm k ≠ i := fun h0 ↦ hk (by rw [← h0, Equiv.symm_apply_apply])
      simp [signedPermMatrix_apply, hki]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · intro l _ hl
    have hlj : g.perm l ≠ j := fun h0 ↦ hl (by rw [← h0, Equiv.symm_apply_apply])
    simp [Matrix.transpose_apply, signedPermMatrix_apply, hlj]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private def signedPermCoordEquiv (n : ℕ) :
    SignedPerm n ≃ Equiv.Perm (Fin n) × (Fin n → Bool) where
  toFun g := (g.perm.symm, fun r ↦ g.sign (g.perm.symm r))
  invFun p := ⟨p.1.symm, fun k ↦ p.2 (p.1.symm k)⟩
  left_inv g := SignedPerm.ext (by simp) (funext fun k ↦ by simp)
  right_inv p := Prod.ext (by simp) (funext fun r ↦ by simp)

private theorem sum_rademacherSign_prod_compl {n : ℕ} (u : Finset (Fin n))
    (π : Equiv.Perm (Fin n)) :
    (∑ s : Fin n → Bool, ∏ i ∈ uᶜ, rademacherSign (s i) * rademacherSign (s (π i))) =
      if ∀ i ∈ uᶜ, π i ∈ uᶜ then (2 : ℝ) ^ n else 0 := by
  split_ifs with hπ
  · have himg : uᶜ.image π = uᶜ := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr hπ) (by rw [Finset.card_image_of_injective _ π.injective])
    have hprod_eq : ∀ s : Fin n → Bool,
        (∏ i ∈ uᶜ, rademacherSign (s i) * rademacherSign (s (π i))) = 1 := fun s ↦ by
      rw [Finset.prod_mul_distrib]
      have h2 : (∏ i ∈ uᶜ, rademacherSign (s (π i))) = ∏ j ∈ uᶜ, rademacherSign (s j) := by
        nth_rw 2 [← himg]
        exact (Finset.prod_image (f := fun j ↦ rademacherSign (s j))
          (fun _ _ _ _ h ↦ π.injective h)).symm
      rw [h2, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ ↦ by cases s i <;> simp
    simp_rw [hprod_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · push Not at hπ; obtain ⟨i₀, hi₀, hk₀⟩ := hπ
    refine Finset.sum_involution (fun s _ ↦ Function.update s (π i₀) (!(s (π i₀))))
      (fun s _ ↦ ?_) (fun s _ _ h ↦ ?_) (fun _ _ ↦ Finset.mem_univ _) (fun s _ ↦ ?_)
    · have hleft : (∏ i ∈ uᶜ, rademacherSign (Function.update s (π i₀) (!(s (π i₀))) i)) =
          ∏ i ∈ uᶜ, rademacherSign (s i) := Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (by rintro rfl; exact hk₀ hi)]
      have hright : (∏ i ∈ uᶜ, rademacherSign (Function.update s (π i₀) (!(s (π i₀))) (π i))) =
          -∏ i ∈ uᶜ, rademacherSign (s (π i)) := by
        rw [← Finset.mul_prod_erase uᶜ _ hi₀, ← Finset.mul_prod_erase uᶜ _ hi₀]
        have hhead : rademacherSign (Function.update s (π i₀) (!(s (π i₀))) (π i₀)) =
            -rademacherSign (s (π i₀)) := by
          rw [Function.update_self]; cases s (π i₀) <;> simp
        have htail : (∏ i ∈ uᶜ.erase i₀,
            rademacherSign (Function.update s (π i₀) (!(s (π i₀))) (π i))) =
            ∏ i ∈ uᶜ.erase i₀, rademacherSign (s (π i)) := Finset.prod_congr rfl fun i hi ↦
          by rw [Function.update_of_ne fun heq ↦ (Finset.mem_erase.mp hi).1 (π.injective heq)]
        rw [hhead, htail, neg_mul]
      simp_rw [Finset.prod_mul_distrib, hleft, hright, mul_neg]; ring
    · have hk := congr_fun h (π i₀); rw [Function.update_self] at hk
      cases hsb : s (π i₀) <;> simp [hsb] at hk
    · ext r; by_cases hr : r = π i₀ <;> simp [hr, Function.update_of_ne]

private theorem exists_perm_image_eq_of_card_eq {n : ℕ} {s t : Finset (Fin n)}
    (hst : s.card = t.card) : ∃ τ : Equiv.Perm (Fin n), s.image τ = t := by
  classical
  let e₁ : s ≃ t := Finset.equivOfCardEq hst
  have hc : sᶜ.card = tᶜ.card := by simp [Finset.card_compl, hst]
  let e₂ : {x : Fin n // x ∉ s} ≃ {x : Fin n // x ∉ t} :=
    (Equiv.subtypeEquivRight (fun _ ↦ Finset.mem_compl.symm)).trans
      ((Finset.equivOfCardEq hc).trans (Equiv.subtypeEquivRight (fun _ ↦ Finset.mem_compl)))
  let τ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ s)).symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ t)))
  have hτ_mem : ∀ x (hx : x ∈ s), τ x = (e₁ ⟨x, hx⟩).1 := fun x hx ↦ by
    have hsymm : (Equiv.sumCompl (· ∈ s)).symm x = Sum.inl ⟨x, hx⟩ := by
      rw [Equiv.symm_apply_eq, Equiv.sumCompl_apply_inl]
    dsimp [τ]
    rw [hsymm]; simp
  refine ⟨τ, Finset.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; rw [hτ_mem x hx]; exact (e₁ ⟨x, hx⟩).2
  · refine Finset.mem_image.mpr ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
    rw [hτ_mem _ (e₁.symm ⟨y, hy⟩).2]; simp

private theorem sum_perm_det_submatrix_compl {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (u : Finset (Fin n)) :
    (∑ σ : Equiv.Perm (Fin n),
        (B.submatrix (fun i : ↥uᶜ ↦ σ i.1) (fun i : ↥uᶜ ↦ σ i.1)).det) =
      ((n ! : ℝ) / (n.choose u.card : ℝ)) * (detAddCharPoly B).coeff u.card := by
  classical
  let r := uᶜ.card
  have hr : r ≤ n := (Finset.card_le_univ _).trans_eq (Finset.card_fin n)
  let S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun σ ↦ uᶜ.image σ = uᶜ)
  have hτ : ∀ v ∈ Finset.univ.powersetCard r, ∃ τ : Equiv.Perm (Fin n), uᶜ.image τ = v :=
    fun v hv ↦ exists_perm_image_eq_of_card_eq (Finset.mem_powersetCard.mp hv).2.symm
  let τfn : Finset (Fin n) → Equiv.Perm (Fin n) := fun v ↦
    if hv : v ∈ Finset.univ.powersetCard r then (hτ v hv).choose else 1
  have hτfn : ∀ v ∈ Finset.univ.powersetCard r, uᶜ.image (τfn v) = v := fun v hv ↦ by
    dsimp only [τfn]; rw [dite_eq_left hv]; exact (hτ v hv).choose_spec
  have hfiber : ∀ f : Finset (Fin n) → ℝ, (∑ σ : Equiv.Perm (Fin n), f (uᶜ.image σ)) =
      (S.card : ℝ) * ∑ v ∈ Finset.univ.powersetCard r, f v := fun f ↦ by
    have hbij : (∑ σ : Equiv.Perm (Fin n), f (uᶜ.image σ)) =
        ∑ p ∈ Finset.univ.powersetCard r ×ˢ S, f p.1 := by
      refine (Finset.sum_bij (fun p _ ↦ τfn p.1 * p.2) (fun _ _ ↦ Finset.mem_univ _)
        ?_ ?_ ?_).symm
      · intro p₁ hp₁ p₂ hp₂ heq; rw [Finset.mem_product] at hp₁ hp₂
        have himg : ∀ p ∈ Finset.univ.powersetCard r ×ˢ S, uᶜ.image (τfn p.1 * p.2) = p.1 :=
          fun p hp ↦ by
            rw [Finset.mem_product] at hp
            rw [Equiv.Perm.coe_mul, ← Finset.image_image, (Finset.mem_filter.mp hp.2).2,
              hτfn p.1 hp.1]
        have hp1 : p₁.1 = p₂.1 := by
          rw [← himg p₁ (Finset.mem_product.mpr hp₁), ← himg p₂ (Finset.mem_product.mpr hp₂), heq]
        exact Prod.ext hp1 (by rw [hp1] at heq; exact mul_left_cancel heq)
      · intro σ _
        have hv : uᶜ.image σ ∈ Finset.univ.powersetCard r := Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, Finset.card_image_of_injective _ σ.injective⟩
        let τ₀ := τfn (uᶜ.image σ)
        refine ⟨(uᶜ.image σ, τ₀⁻¹ * σ), Finset.mem_product.mpr
          ⟨hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, mul_inv_cancel_left _ _⟩
        rw [Equiv.Perm.coe_mul, ← Finset.image_image, ← hτfn (uᶜ.image σ) hv, Finset.image_image]
        ext x; simp [τ₀]
      · intro p hp; rw [Finset.mem_product] at hp
        rw [Equiv.Perm.coe_mul, ← Finset.image_image, (Finset.mem_filter.mp hp.2).2,
          hτfn p.1 hp.1]
    rw [hbij, Finset.sum_product, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hS_card : (n ! : ℝ) = (S.card : ℝ) * (n.choose r : ℝ) := by
    simpa [Finset.card_powersetCard, Fintype.card_perm, Fintype.card_fin] using
      hfiber (fun _ ↦ (1 : ℝ))
  have hdet_eq : ∀ σ : Equiv.Perm (Fin n),
      (B.submatrix (fun i : ↥uᶜ ↦ σ i.1) (fun i : ↥uᶜ ↦ σ i.1)).det =
        (B.submatrix (Subtype.val : ↥(uᶜ.image σ) → Fin n)
          (Subtype.val : ↥(uᶜ.image σ) → Fin n)).det := fun σ ↦ by
    let e : ↥uᶜ ≃ ↥(uᶜ.image σ) :=
      { toFun := fun i ↦ ⟨σ i.1, Finset.mem_image_of_mem _ i.2⟩
        invFun := fun j ↦ ⟨σ.symm j.1, by
          obtain ⟨x, hx, hxj⟩ := Finset.mem_image.mp j.2
          rw [← hxj, Equiv.symm_apply_apply]; exact hx⟩
        left_inv := fun i ↦ Subtype.ext (Equiv.symm_apply_apply _ _)
        right_inv := fun j ↦ Subtype.ext (Equiv.apply_symm_apply _ _) }
    rw [← Matrix.det_submatrix_equiv_self e (B.submatrix Subtype.val Subtype.val)]; rfl
  simp_rw [hdet_eq]
  rw [hfiber (fun v ↦ (B.submatrix (Subtype.val : v → Fin n) (Subtype.val : v → Fin n)).det)]
  have hnr : n - r = u.card := by
    have hu : u.card + uᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
    omega
  have hcoeff := coeff_detAddCharPoly_eq_sum_minors B hr
  rw [hnr] at hcoeff
  rw [← hcoeff, show (n.choose u.card : ℝ) = (n.choose r : ℝ) by rw [← hnr, Nat.choose_symm hr],
    hS_card]
  field_simp [(Nat.cast_pos.mpr (Nat.choose_pos hr)).ne']

private theorem sum_perm_filter_mem_compl {n : ℕ} {R : Type*} [CommRing R] (u : Finset (Fin n))
    (F G : Fin n → Fin n → R) :
    (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ ∀ i ∈ uᶜ, π i ∈ uᶜ),
        (Equiv.Perm.sign π : R) * (∏ i ∈ u, F i (π i)) * (∏ i ∈ uᶜ, G i (π i))) =
      ((Matrix.of F).submatrix (Subtype.val : ↥u → Fin n) (Subtype.val : ↥u → Fin n)).det *
        ((Matrix.of G).submatrix (Subtype.val : ↥uᶜ → Fin n) (Subtype.val : ↥uᶜ → Fin n)).det := by
  classical
  let e : ↥u ⊕ ↥uᶜ ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl ↥u) (Equiv.subtypeEquivRight (by simp))).trans
      (Equiv.sumCompl (· ∈ u))
  have he_inl : ∀ i : ↥u, e (Sum.inl i) = i.1 := fun i ↦ by simp [e, Equiv.sumCompl_apply_inl]
  have he_inr : ∀ i : ↥uᶜ, e (Sum.inr i) = i.1 := fun i ↦ by simp [e, Equiv.sumCompl_apply_inr]
  have he_symm_inl : ∀ {x} (hx : x ∈ u), e.symm x = Sum.inl ⟨x, hx⟩ :=
    fun hx ↦ by rw [Equiv.symm_apply_eq, he_inl]
  have he_symm_inr : ∀ {x} (hx : x ∈ uᶜ), e.symm x = Sum.inr ⟨x, hx⟩ :=
    fun hx ↦ by rw [Equiv.symm_apply_eq, he_inr]
  have hbij :
      (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ ∀ i ∈ uᶜ, π i ∈ uᶜ),
        (Equiv.Perm.sign π : R) * (∏ i ∈ u, F i (π i)) * (∏ i ∈ uᶜ, G i (π i))) =
        ∑ p : Equiv.Perm ↥u × Equiv.Perm ↥uᶜ,
          ((Equiv.Perm.sign p.1 : R) * ∏ i : ↥u, F i.1 (p.1 i).1) *
            ((Equiv.Perm.sign p.2 : R) * ∏ i : ↥uᶜ, G i.1 (p.2 i).1) := by
    refine (Finset.sum_bij (fun p _ ↦ e.permCongr (Equiv.Perm.sumCongr p.1 p.2))
      ?_ ?_ ?_ ?_).symm
    · intro p _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
      rw [Equiv.permCongr_apply, he_symm_inr hi, Equiv.Perm.sumCongr_apply, Sum.map_inr, he_inr]
      exact (p.2 ⟨i, hi⟩).2
    · intro p₁ _ p₂ _ heq
      have h1 := Equiv.Perm.ext_iff.mp heq
      refine Prod.ext (Equiv.Perm.ext fun i ↦ Subtype.ext ?_)
        (Equiv.Perm.ext fun i ↦ Subtype.ext ?_)
      · simpa [Equiv.permCongr_apply, he_symm_inl i.2, Equiv.Perm.sumCongr_apply, he_inl] using
          h1 i.1
      · simpa [Equiv.permCongr_apply, he_symm_inr i.2, Equiv.Perm.sumCongr_apply, he_inr] using
          h1 i.1
    · intro π hπ
      have hmem : ∀ i ∈ uᶜ, π i ∈ uᶜ := (Finset.mem_filter.mp hπ).2
      have himg : uᶜ.image π = uᶜ := Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr hmem) (by rw [Finset.card_image_of_injective _ π.injective])
      have hiff_c : ∀ x, π x ∈ uᶜ ↔ x ∈ uᶜ := fun x ↦ ⟨fun hx ↦ by
        rw [← himg, Finset.mem_image] at hx; obtain ⟨j, hj, hji⟩ := hx
        exact (π.injective hji) ▸ hj, hmem x⟩
      have hiff_u : ∀ x, π x ∈ u ↔ x ∈ u := fun x ↦ by simpa using (hiff_c x).not
      refine ⟨(π.subtypePerm hiff_u, π.subtypePerm hiff_c), Finset.mem_univ _, Equiv.Perm.ext
        fun x ↦ ?_⟩
      by_cases hx : x ∈ u
      · rw [Equiv.permCongr_apply, he_symm_inl hx, Equiv.Perm.sumCongr_apply, Sum.map_inl,
          he_inl]; rfl
      · rw [Equiv.permCongr_apply, he_symm_inr (Finset.mem_compl.mpr hx),
          Equiv.Perm.sumCongr_apply, Sum.map_inr, he_inr]; rfl
    · intro p _
      rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Units.val_mul, Int.cast_mul]
      have hu1 : (∏ i ∈ u, F i (e.permCongr (Equiv.Perm.sumCongr p.1 p.2) i)) =
          ∏ i : ↥u, F i.1 (p.1 i).1 := by
        rw [← Finset.prod_coe_sort u]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [Equiv.permCongr_apply, he_symm_inl i.2, Equiv.Perm.sumCongr_apply, Sum.map_inl,
            he_inl]
      have hu2 : (∏ i ∈ uᶜ, G i (e.permCongr (Equiv.Perm.sumCongr p.1 p.2) i)) =
          ∏ i : ↥uᶜ, G i.1 (p.2 i).1 := by
        rw [← Finset.prod_coe_sort uᶜ]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [Equiv.permCongr_apply, he_symm_inr i.2, Equiv.Perm.sumCongr_apply, Sum.map_inr,
            he_inr]
      rw [hu1, hu2]; ring
  rw [hbij, Fintype.sum_prod_type]
  dsimp only
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  congr 1
  · rw [← Matrix.det_transpose, Matrix.det_apply']; rfl
  · rw [← Matrix.det_transpose, Matrix.det_apply']; rfl

private theorem avg_spmConj_detAddCharPoly_eq_sum_minors {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    ((Fintype.card (SignedPerm n) : ℝ)⁻¹) •
      ∑ g : SignedPerm n,
        detAddCharPoly (A + signedPermMatrix g * B * (signedPermMatrix g)ᵀ) =
      ∑ u : Finset (Fin n),
        ((n.choose u.card : ℝ)⁻¹ * (detAddCharPoly B).coeff u.card) •
          ((Matrix.scalar (Fin n) Polynomial.X + A.map Polynomial.C).submatrix
            (Subtype.val : u → Fin n) (Subtype.val : u → Fin n)).det := by
  classical
  let M : Matrix (Fin n) (Fin n) ℝ[X] := Matrix.scalar (Fin n) Polynomial.X + A.map Polynomial.C
  let Cmat : Equiv.Perm (Fin n) → (Fin n → Bool) → Matrix (Fin n) (Fin n) ℝ[X] :=
    fun σ s ↦ Matrix.of fun i j ↦
      Polynomial.C (rademacherSign (s i) * rademacherSign (s j) * B (σ i) (σ j))
  have hsum_g : (∑ g : SignedPerm n,
      detAddCharPoly (A + signedPermMatrix g * B * (signedPermMatrix g)ᵀ)) =
      ∑ σ : Equiv.Perm (Fin n), ∑ s : Fin n → Bool, (M + Cmat σ s).det := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (signedPermCoordEquiv n) _ _ fun g ↦ ?_
    rw [detAddCharPoly_def]; congr 1; ext i j
    simp only [M, Cmat, Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, signedPermCoordEquiv,
      Equiv.coe_fn_mk, signedPermMatrix_conj_apply, map_add, add_assoc]
  have hsum_s : ∀ σ : Equiv.Perm (Fin n), (∑ s : Fin n → Bool, (M + Cmat σ s).det) =
      ((2 ^ n : ℝ)) • ∑ u : Finset (Fin n),
        ((B.submatrix (fun i : ↥uᶜ ↦ σ i.1) (fun i : ↥uᶜ ↦ σ i.1)).det) •
          (M.submatrix (Subtype.val : u → Fin n) (Subtype.val : u → Fin n)).det := fun σ ↦ by
    have hexp : ∀ s : Fin n → Bool, (M + Cmat σ s).det =
        ∑ u : Finset (Fin n), ∑ π : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign π : ℝ[X]) * (∏ i ∈ u, M i (π i)) *
            (∏ i ∈ uᶜ, Polynomial.C (B (σ i) (σ (π i))))) *
            Polynomial.C (∏ i ∈ uᶜ, rademacherSign (s i) * rademacherSign (s (π i))) := fun s ↦ by
      let Mf : Fin n → Fin n → ℝ[X] := fun i j ↦ M i j
      let Cf : Fin n → Fin n → ℝ[X] := fun i j ↦ Cmat σ s i j
      have hdet_eq : (M + Cmat σ s).det = Matrix.detRowAlternating (Mf + Cf) := rfl
      rw [hdet_eq, Matrix.detRowAlternating.map_add_univ]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      change (Matrix.of (u.piecewise Mf Cf)).det = _
      rw [← Matrix.det_transpose, Matrix.det_apply']
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      rw [← Finset.prod_mul_prod_compl u (fun i ↦ u.piecewise Mf Cf i (π i))]
      have hL : (∏ i ∈ u, u.piecewise Mf Cf i (π i)) = ∏ i ∈ u, M i (π i) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [Finset.piecewise, hi, Mf]
      have hR : (∏ i ∈ uᶜ, u.piecewise Mf Cf i (π i)) =
          (∏ i ∈ uᶜ, Polynomial.C (B (σ i) (σ (π i)))) *
            Polynomial.C (∏ i ∈ uᶜ, rademacherSign (s i) * rademacherSign (s (π i))) := by
        rw [map_prod, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i hi ↦ by
          simp only [Finset.piecewise, ite_eq_right (Finset.mem_compl.mp hi), Cf, Cmat,
            Matrix.of_apply, ← map_mul]
          congr 1; ring
      rw [hL, hR]; ring
    simp_rw [hexp]; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm).trans ?_
    have hinner : ∀ u : Finset (Fin n), ∀ π : Equiv.Perm (Fin n),
        (∑ s : Fin n → Bool,
          ((Equiv.Perm.sign π : ℝ[X]) * (∏ i ∈ u, M i (π i)) *
            (∏ i ∈ uᶜ, Polynomial.C (B (σ i) (σ (π i))))) *
            Polynomial.C (∏ i ∈ uᶜ, rademacherSign (s i) * rademacherSign (s (π i)))) =
        if ∀ i ∈ uᶜ, π i ∈ uᶜ then
          ((2 : ℝ) ^ n) • ((Equiv.Perm.sign π : ℝ[X]) * (∏ i ∈ u, M i (π i)) *
            (∏ i ∈ uᶜ, Polynomial.C (B (σ i) (σ (π i)))))
        else 0 := fun u π ↦ by
      rw [← Finset.mul_sum, ← map_sum, sum_rademacherSign_prod_compl]
      split_ifs <;> simp [Polynomial.smul_eq_C_mul, mul_comm]
    simp_rw [hinner]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.smul_sum]
    congr 1
    rw [sum_perm_filter_mem_compl u M (fun i j ↦ Polynomial.C (B (σ i) (σ j)))]
    have hdetB : ((Matrix.of fun i j : Fin n ↦ Polynomial.C (B (σ i) (σ j))).submatrix
        (Subtype.val : ↥uᶜ → Fin n) (Subtype.val : ↥uᶜ → Fin n)).det =
        Polynomial.C ((B.submatrix (fun i : ↥uᶜ ↦ σ i.1) (fun i : ↥uᶜ ↦ σ i.1)).det) := by
      rw [RingHom.map_det]; rfl
    rw [hdetB, Polynomial.smul_eq_C_mul, mul_comm]; rfl
  rw [hsum_g]; simp_rw [hsum_s]
  rw [← Finset.smul_sum, smul_smul, Finset.sum_comm, Finset.smul_sum]
  have hcard_sp : (Fintype.card (SignedPerm n) : ℝ) = (2 : ℝ) ^ n * (n ! : ℝ) := by
    rw [SignedPerm.card_eq]; push_cast; rfl
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_smul, sum_perm_det_submatrix_compl B u, smul_smul, hcard_sp]
  congr 1
  have h2_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [h2_ne, hn_ne]

private theorem coeff_submatrix_detAddCharPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u : Finset (Fin n)) {j : ℕ} (hj : j ≤ u.card) :
    ((Matrix.scalar (Fin n) Polynomial.X + A.map Polynomial.C).submatrix
        (Subtype.val : u → Fin n) (Subtype.val : u → Fin n)).det.coeff (u.card - j) =
      ∑ w ∈ (Finset.univ.powersetCard j).filter (· ⊆ u),
        (A.submatrix (Subtype.val : w → Fin n) (Subtype.val : w → Fin n)).det := by
  classical
  let Au : Matrix u u ℝ := A.submatrix Subtype.val Subtype.val
  have hsub : (Matrix.scalar (Fin n) Polynomial.X + A.map Polynomial.C).submatrix
      (Subtype.val : u → Fin n) (Subtype.val : u → Fin n) = Matrix.charmatrix (-Au) := by
    ext i i'; by_cases hii' : i = i' <;>
      simp [Au, hii', Matrix.charmatrix, Matrix.scalar_apply]
  rw [hsub]; change ((-Au).charpoly).coeff (u.card - j) = _
  have hchar := Matrix.charpoly_coeff_eq_sum_minors (-Au) j (by simpa using hj)
  rw [Fintype.card_coe] at hchar; rw [hchar, Finset.mul_sum]
  refine Finset.sum_bij (fun s _ ↦ s.map (Function.Embedding.subtype _)) ?_ ?_ ?_ ?_
  · intro s hs; refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hs).2]⟩, ?_⟩
    intro x hx; obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact y.2
  · intro s₁ _ s₂ _ heq; ext y
    have hy : y.1 ∈ s₁.map (Function.Embedding.subtype _) ↔
        y.1 ∈ s₂.map (Function.Embedding.subtype _) := by rw [heq]
    simpa [Finset.mem_map] using hy
  · intro w hw; rw [Finset.mem_filter, Finset.mem_powersetCard] at hw
    let s : Finset u := Finset.univ.filter (fun y : u ↦ y.1 ∈ w)
    have hmap : s.map (Function.Embedding.subtype _) = w := by
      ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right, s]
      exact ⟨fun ⟨_, hxw⟩ ↦ hxw, fun hxw ↦ ⟨hw.2 hxw, hxw⟩⟩
    exact ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [← Finset.card_map (Function.Embedding.subtype _), hmap, hw.1.2]⟩, hmap⟩
  · intro s hs
    have hsc : Fintype.card s = j := by simpa using (Finset.mem_powersetCard.mp hs).2
    rw [show (-Au).submatrix (Subtype.val : s → u) Subtype.val =
        -(Au.submatrix Subtype.val Subtype.val) from rfl,
      Matrix.det_neg, hsc, ← mul_assoc, ← pow_add, ← two_mul,
      (even_two_mul j).neg_one_pow, one_mul]
    let e : ↥s ≃ ↥(s.map (Function.Embedding.subtype _)) :=
      { toFun := fun x ↦ ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦
          have hyu : y.1 ∈ u := by obtain ⟨z, _, hzy⟩ := Finset.mem_map.mp y.2; exact hzy ▸ z.2
          ⟨⟨y.1, hyu⟩, by
            obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp y.2
            have hyz : (⟨y.1, hyu⟩ : ↥u) = z := Subtype.ext hzy.symm
            rwa [hyz]⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [← Matrix.det_submatrix_equiv_self e (A.submatrix Subtype.val Subtype.val)]; rfl

private theorem card_powersetCard_filter_superset {n j k : ℕ} {w : Finset (Fin n)}
    (hw : w.card = j) (hjk : j ≤ k) :
    ((Finset.univ.powersetCard k).filter (fun u ↦ w ⊆ u)).card = (n - j).choose (k - j) := by
  have hbij : ((Finset.univ.powersetCard k).filter (fun u ↦ w ⊆ u)).card =
      (wᶜ.powersetCard (k - j)).card := by
    refine Finset.card_nbij' (fun u ↦ u \ w) (fun t ↦ w ∪ t) ?_ ?_ ?_ ?_
    · intro u hu; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hu
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨fun _ hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2,
        by rw [Finset.card_sdiff_of_subset hu.2, hu.1.2, hw]⟩
    · intro t ht; rw [Finset.mem_coe, Finset.mem_powersetCard] at ht
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
      have hdisj : Disjoint w t :=
        Finset.disjoint_left.mpr fun x hxw hxt ↦ Finset.mem_compl.mp (ht.1 hxt) hxw
      exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hw, ht.2]; omega⟩,
        Finset.subset_union_left⟩
    · intro u hu; rw [Finset.mem_coe, Finset.mem_filter] at hu
      exact Finset.union_sdiff_of_subset hu.2
    · intro t ht; rw [Finset.mem_coe, Finset.mem_powersetCard] at ht
      exact Finset.union_sdiff_cancel_left
        (Finset.disjoint_left.mpr fun x hxw hxt ↦ Finset.mem_compl.mp (ht.1 hxt) hxw)
  rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hw]

private theorem coeff_avg_spmConj_detAddCharPoly {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (d : ℕ) :
    (((Fintype.card (SignedPerm n) : ℝ)⁻¹) •
      ∑ g : SignedPerm n,
        detAddCharPoly (A + signedPermMatrix g * B * (signedPermMatrix g)ᵀ)).coeff d =
      ∑ k ∈ Finset.Icc d n,
        ((n.choose k : ℝ)⁻¹ * ((n - (k - d)).choose d : ℝ)) *
          (detAddCharPoly A).coeff (n - (k - d)) * (detAddCharPoly B).coeff k := by
  rw [avg_spmConj_detAddCharPoly_eq_sum_minors A B, Polynomial.finsetSum_coeff]
  have hgroup : (∑ u : Finset (Fin n),
      (((n.choose u.card : ℝ)⁻¹ * (detAddCharPoly B).coeff u.card) •
        ((Matrix.scalar (Fin n) Polynomial.X + A.map Polynomial.C).submatrix
          (Subtype.val : u → Fin n) (Subtype.val : u → Fin n)).det).coeff d) =
      ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ)⁻¹ * (detAddCharPoly B).coeff k) *
        ∑ u ∈ Finset.univ.powersetCard k,
          (((Matrix.scalar (Fin n) Polynomial.X + A.map Polynomial.C).submatrix
            (Subtype.val : u → Fin n) (Subtype.val : u → Fin n)).det).coeff d := by
    have hmap : ∀ u ∈ (Finset.univ : Finset (Finset (Fin n))),
        u.card ∈ Finset.range (n + 1) := fun u _ ↦
      Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_le_univ u).trans_eq (Finset.card_fin n)))
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
    have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun u ↦ u.card = k) =
        Finset.univ.powersetCard k := by ext u; simp [Finset.mem_powersetCard]
    rw [hfilt]; exact Finset.sum_congr rfl fun u hu ↦ by
      rw [(Finset.mem_powersetCard.mp hu).2, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  rw [hgroup]
  have hzero : ∀ k ∈ Finset.range (n + 1), k ∉ Finset.Icc d n →
      ((n.choose k : ℝ)⁻¹ * (detAddCharPoly B).coeff k) *
        (∑ u ∈ Finset.univ.powersetCard k,
          (((Matrix.scalar (Fin n) Polynomial.X + A.map Polynomial.C).submatrix
            (Subtype.val : u → Fin n) (Subtype.val : u → Fin n)).det).coeff d) = 0 := by
    intro k hk hnot; rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
    have hkd : k < d := by rcases hnot with h | h <;> omega
    have hsum0 : (∑ u ∈ Finset.univ.powersetCard k,
        (((Matrix.scalar (Fin n) Polynomial.X + A.map Polynomial.C).submatrix
          (Subtype.val : u → Fin n) (Subtype.val : u → Fin n)).det).coeff d) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      let Au : Matrix u u ℝ := A.submatrix Subtype.val Subtype.val
      have hsub : (Matrix.scalar (Fin n) Polynomial.X + A.map Polynomial.C).submatrix
          (Subtype.val : u → Fin n) (Subtype.val : u → Fin n) = Matrix.charmatrix (-Au) := by
        ext i i'; by_cases hii' : i = i' <;>
          simp [Au, hii', Matrix.charmatrix, Matrix.scalar_apply]
      rw [hsub]; change (-Au).charpoly.natDegree < d
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_coe, (Finset.mem_powersetCard.mp hu).2]
      exact hkd
    rw [hsum0, mul_zero]
  rw [← Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)) hzero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
  have hinner : (∑ u ∈ Finset.univ.powersetCard k,
      (((Matrix.scalar (Fin n) Polynomial.X + A.map Polynomial.C).submatrix
        (Subtype.val : u → Fin n) (Subtype.val : u → Fin n)).det).coeff d) =
      ((n - (k - d)).choose d : ℝ) * (detAddCharPoly A).coeff (n - (k - d)) := by
    have hcoeff_u : ∀ u ∈ Finset.univ.powersetCard k,
        (((Matrix.scalar (Fin n) Polynomial.X + A.map Polynomial.C).submatrix
          (Subtype.val : u → Fin n) (Subtype.val : u → Fin n)).det).coeff d =
        ∑ w ∈ (Finset.univ.powersetCard (k - d)).filter (· ⊆ u),
          (A.submatrix (Subtype.val : w → Fin n) (Subtype.val : w → Fin n)).det := fun u hu ↦ by
      have huc : u.card = k := (Finset.mem_powersetCard.mp hu).2
      have hsub := coeff_submatrix_detAddCharPoly A u (by omega : k - d ≤ u.card)
      rwa [show u.card - (k - d) = d by omega] at hsub
    rw [Finset.sum_congr rfl hcoeff_u]; simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, coeff_detAddCharPoly_eq_sum_minors A (by omega : k - d ≤ n),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hcard_sup := card_powersetCard_filter_superset
      (Finset.mem_powersetCard.mp hw).2 (by omega : k - d ≤ k)
    rw [← Finset.sum_filter, Finset.sum_const, hcard_sup, nsmul_eq_mul,
      show k - (k - d) = d by omega]
  rw [hinner]; ring

private theorem coeff_conv_eq_coeff_powerSeriesDerivApply_mul {n d : ℕ} (hd : d ≤ n)
    (P Q : PowerSeries ℝ) :
    (∑ k ∈ Finset.Icc d n,
      ((n.choose k : ℝ)⁻¹ * ((n - (k - d)).choose d : ℝ)) *
        (powerSeriesDerivApply P (Polynomial.X ^ n)).coeff (n - (k - d)) *
        (powerSeriesDerivApply Q (Polynomial.X ^ n)).coeff k) =
      (powerSeriesDerivApply (P * Q) (Polynomial.X ^ n)).coeff d := by
  rw [coeff_powerSeriesDerivApply_X_pow, ite_eq_left hd, PowerSeries.coeff_mul]
  have hterm : ∀ k ∈ Finset.Icc d n,
      ((n.choose k : ℝ)⁻¹ * ((n - (k - d)).choose d : ℝ)) *
        (powerSeriesDerivApply P (Polynomial.X ^ n)).coeff (n - (k - d)) *
        (powerSeriesDerivApply Q (Polynomial.X ^ n)).coeff k =
      PowerSeries.coeff (k - d) P * PowerSeries.coeff (n - k) Q * (n ! : ℝ) / (d ! : ℝ) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    rw [coeff_powerSeriesDerivApply_X_pow, ite_eq_left (Nat.sub_le n (k - d)),
      coeff_powerSeriesDerivApply_X_pow, ite_eq_left hk.2, show n - (n - (k - d)) = k - d by omega]
    have hnk_real := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_factorial_mul_factorial hk.2)
    have hnd_cho := Nat.choose_mul_factorial_mul_factorial (by omega : d ≤ n - (k - d))
    rw [show n - (k - d) - d = n - k by omega] at hnd_cho
    have hnd_real := congrArg (Nat.cast (R := ℝ)) hnd_cho
    push_cast at hnk_real hnd_real
    have hd_ne : (d ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hnk_ne : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
    have hnd_ne : ((n - (k - d))! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - (k - d)).factorial_ne_zero
    have hch1 : (n.choose k : ℝ) = (n ! : ℝ) / ((k ! : ℝ) * ((n - k)! : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero hk_ne hnk_ne)]; linarith
    have hch2 : ((n - (k - d)).choose d : ℝ) =
        ((n - (k - d))! : ℝ) / ((d ! : ℝ) * ((n - k)! : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero hd_ne hnk_ne)]; linarith
    rw [hch1, hch2]; field_simp [hd_ne, hk_ne, hn_ne, hnk_ne, hnd_ne]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.sum_mul]; congr 2
  refine Finset.sum_bij (fun k _ ↦ ((k - d, n - k) : ℕ × ℕ)) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk; exact Finset.mem_antidiagonal.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂
    have h1 := congrArg Prod.fst heq; dsimp only at h1; omega
  · intro p hp; rw [Finset.mem_antidiagonal] at hp
    refine ⟨d + p.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩; ext <;> dsimp only <;> omega
  · intro _ _; rfl

/-- Deterministic $\mathcal{SPM}_n$-conjugation averaging theorem: for any $n \times n$ real
matrices $A, B$ with $\det[x I_n + A] = P(\partial)\{x^n\}$ and $\det[x I_n + B] =
Q(\partial)\{x^n\}$, averaging $\det[x I_n + A + Q_g B Q_g^{\mathsf{T}}]$ uniformly over
$g \in \mathcal{SPM}_n$ produces $(PQ)(\partial)\{x^n\}$. -/
theorem avg_spmConj_detAddCharPoly {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (P Q : PowerSeries ℝ)
    (hAP : detAddCharPoly A = powerSeriesDerivApply P (Polynomial.X ^ n))
    (hBQ : detAddCharPoly B = powerSeriesDerivApply Q (Polynomial.X ^ n)) :
    ((Fintype.card (SignedPerm n) : ℝ)⁻¹) •
      ∑ g : SignedPerm n,
        detAddCharPoly (A + signedPermMatrix g * B * (signedPermMatrix g)ᵀ) =
      powerSeriesDerivApply (P * Q) (Polynomial.X ^ n) := by
  ext d
  by_cases hd : d ≤ n
  · rw [coeff_avg_spmConj_detAddCharPoly A B d, hAP, hBQ,
      coeff_conv_eq_coeff_powerSeriesDerivApply_mul hd P Q]
  · have hdn : n < d := Nat.lt_of_not_ge hd
    have hL : (((Fintype.card (SignedPerm n) : ℝ)⁻¹) • ∑ g : SignedPerm n,
        detAddCharPoly (A + signedPermMatrix g * B * (signedPermMatrix g)ᵀ)).coeff d = 0 := by
      rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.finsetSum_coeff, smul_eq_mul]
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_detAddCharPoly_le _) hdn)]
    have hR : (powerSeriesDerivApply (P * Q) (Polynomial.X ^ n)).coeff d = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt ((natDegree_powerSeriesDerivApply_le _ _).trans
          (Polynomial.natDegree_X_pow_le n)) hdn)
    rw [hL, hR]

private theorem holderTriple_div_nat {m a : ℕ} (ha : 1 ≤ a) :
    ENNReal.HolderTriple ((m : ℝ≥0∞) / (a : ℝ≥0∞)) (m : ℝ≥0∞)
      ((m : ℝ≥0∞) / ((a + 1 : ℕ) : ℝ≥0∞)) := by
  refine ⟨?_⟩
  have ha0 : (a : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha_top : (a : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top a
  have ha1_0 : ((a + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha1_top : ((a + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top (a + 1)
  rw [ENNReal.inv_div (.inl ha_top) (.inl ha0), ENNReal.inv_div (.inl ha1_top) (.inl ha1_0),
    ← one_div]
  simp only [div_eq_mul_inv, Nat.cast_add, Nat.cast_one]; ring

private theorem integrable_finset_prod_of_memLp {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {s : Finset ι} {f : ι → Ω → ℝ} {m : ℕ}
    (hm : s.card ≤ m) (hf : ∀ i ∈ s, MemLp (f i) (m : ℝ≥0∞) μ) :
    Integrable (fun ω ↦ ∏ i ∈ s, f i ω) μ := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hmem : ∀ (t : Finset ι), t.Nonempty → t.card ≤ m →
        (∀ i ∈ t, MemLp (f i) (m : ℝ≥0∞) μ) →
        MemLp (fun ω ↦ ∏ i ∈ t, f i ω) ((m : ℝ≥0∞) / (t.card : ℝ≥0∞)) μ := by
      intro t; induction t using Finset.induction_on with
      | empty => intro h; exact absurd h Finset.not_nonempty_empty
      | insert a t hat ih =>
        intro _ hcm hft; rcases t.eq_empty_or_nonempty with rfl | ht
        · simpa using hft a (Finset.mem_singleton_self a)
        · have hcard_ins : (insert a t).card = t.card + 1 := Finset.card_insert_of_notMem hat
          have hmul := MemLp.fun_mul
            (ih ht (by omega) fun i hi ↦ hft i (Finset.mem_insert_of_mem hi))
            (hft a (Finset.mem_insert_self a t)) (hpqr := holderTriple_div_nat ht.card_pos)
          have hcongr : (fun ω ↦ ∏ i ∈ insert a t, f i ω) =
              fun ω ↦ (∏ i ∈ t, f i ω) * f a ω := by
            ext ω; rw [Finset.prod_insert hat, mul_comm]
          rw [hcongr, hcard_ins]
          exact hmul
    rw [← memLp_one_iff_integrable]
    refine (hmem s hs hm hf).mono_exponent ?_
    have hs_pos : (s.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
    have hs_top : (s.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top s.card
    rw [ENNReal.le_div_iff_mul_le (.inl hs_pos) (.inl hs_top), one_mul]
    exact Nat.cast_le.mpr hm

private theorem integrable_coeff_detAddCharPoly {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, MemLp (fun ω ↦ A ω i j) (n : ℝ≥0∞) μ) (d : ℕ) :
    Integrable (fun ω ↦ (detAddCharPoly (A ω)).coeff d) μ := by
  by_cases hd : d ≤ n
  · simp_rw [coeff_detAddCharPoly_eq_perm_sum _ hd]
    refine integrable_finsetSum _ fun s hs ↦ integrable_finsetSum _ fun π _ ↦
      Integrable.const_mul (integrable_finset_prod_of_memLp
        (by rw [Finset.card_univ, Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2]
            exact Nat.sub_le n d)
        fun i _ ↦ hA (π i).1 i.1) _
  · have hzero : (fun ω ↦ (detAddCharPoly (A ω)).coeff d) = 0 := funext fun ω ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_detAddCharPoly_le (A ω)) (Nat.lt_of_not_ge hd))
    rw [hzero]; exact integrable_zero Ω ℝ μ

private theorem measurable_coeff_detAddCharPoly {n : ℕ} (d : ℕ) :
    Measurable fun A : Matrix (Fin n) (Fin n) ℝ ↦ (detAddCharPoly A).coeff d := by
  by_cases hd : d ≤ n
  · simp_rw [coeff_detAddCharPoly_eq_perm_sum _ hd]
    exact Finset.measurable_sum _ fun s _ ↦ Finset.measurable_sum _ fun π _ ↦
      measurable_const.mul (Finset.measurable_prod _ fun i _ ↦ Matrix.measurable_apply)
  · have hzero : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (detAddCharPoly A).coeff d) = 0 :=
      funext fun A ↦ Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_detAddCharPoly_le A) (Nat.lt_of_not_ge hd))
    rw [hzero]; exact measurable_const

private theorem measurable_conj_signedPerm {n : ℕ} (g : SignedPerm n) :
    Measurable fun M : Matrix (Fin n) (Fin n) ℝ ↦
      signedPermMatrix g * M * (signedPermMatrix g)ᵀ := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_; simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ ↦
    (Finset.measurable_sum _ fun l _ ↦ measurable_const.mul Matrix.measurable_apply).mul
      measurable_const

/-- Finite free additive convolution for independent random matrices: if $A, B$ are independent
$n \times n$ random matrices with $B$ $\mathcal{SPM}_n$-conjugation-invariant, entries in
$L^n(\mu)$, $\mathbb{E}[\det(x I_n + A)] = P(\partial)\{x^n\}$, and $\mathbb{E}[\det(x I_n + B)]
= Q(\partial)\{x^n\}$, then $\mathbb{E}[\det(x I_n + A + B)] = (PQ)(\partial)\{x^n\}$. -/
theorem expect_detAddCharPoly_add_of_isSPMConjInvariant {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A B : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hAB : IndepFun A B μ) (hB_inv : IsSPMConjInvariant μ B)
    (hA_lp : ∀ i j, MemLp (fun ω ↦ A ω i j) (n : ℝ≥0∞) μ)
    (hB_lp : ∀ i j, MemLp (fun ω ↦ B ω i j) (n : ℝ≥0∞) μ)
    {P Q : PowerSeries ℝ}
    (hAP : expectPoly μ (fun ω ↦ detAddCharPoly (A ω)) =
      powerSeriesDerivApply P (Polynomial.X ^ n))
    (hBQ : expectPoly μ (fun ω ↦ detAddCharPoly (B ω)) =
      powerSeriesDerivApply Q (Polynomial.X ^ n)) :
    expectPoly μ (fun ω ↦ detAddCharPoly (A ω + B ω)) =
      powerSeriesDerivApply (P * Q) (Polynomial.X ^ n) := by
  have hA_ae : AEMeasurable A μ := (Matrix.measurable_of (Fin n) (Fin n) ℝ).comp_aemeasurable
    (.of_eval fun i ↦ .of_eval fun j ↦ (hA_lp i j).aemeasurable)
  have hAB_conj : ∀ g : SignedPerm n, IdentDistrib (fun ω ↦ A ω + B ω)
      (fun ω ↦ A ω + signedPermMatrix g * B ω * (signedPermMatrix g)ᵀ) μ μ := fun g ↦
    ((IdentDistrib.refl hA_ae).prodMk (hB_inv (signedPermMatrix g) ⟨g, rfl⟩)
      hAB (hAB.comp measurable_id (measurable_conj_signedPerm g))).comp
      (Measurable.of_eval_matrix _ fun _ _ ↦
        (Matrix.measurable_apply.comp measurable_fst).add
          (Matrix.measurable_apply.comp measurable_snd))
  have hdeg_AB : ∀ ω d, n < d → (detAddCharPoly (A ω + B ω)).coeff d = 0 :=
    fun ω d hd ↦ Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_detAddCharPoly_le _) hd)
  have hdeg_A : ∀ ω d, n < d → (detAddCharPoly (A ω)).coeff d = 0 :=
    fun ω d hd ↦ Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_detAddCharPoly_le _) hd)
  have hdeg_B : ∀ ω d, n < d → (detAddCharPoly (B ω)).coeff d = 0 :=
    fun ω d hd ↦ Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_detAddCharPoly_le _) hd)
  ext d
  by_cases hd : d ≤ n
  · rw [coeff_expectPoly_of_forall_coeff_eq_zero μ hdeg_AB d]
    have hint_g : ∀ g : SignedPerm n, Integrable
        (fun ω ↦ (detAddCharPoly
          (A ω + signedPermMatrix g * B ω * (signedPermMatrix g)ᵀ)).coeff d) μ := fun g ↦ by
      refine integrable_coeff_detAddCharPoly (fun i j ↦ (hA_lp i j).add ?_) d
      simp_rw [signedPermMatrix_conj_apply]
      exact (hB_lp (g.perm.symm i) (g.perm.symm j)).const_mul _
    have hcard_pos : (0 : ℝ) < Fintype.card (SignedPerm n) := by
      rw [SignedPerm.card_eq]; positivity
    have havg : (∫ ω, (detAddCharPoly (A ω + B ω)).coeff d ∂μ) =
        ∫ ω, (((Fintype.card (SignedPerm n) : ℝ)⁻¹) •
          ∑ g : SignedPerm n, detAddCharPoly
            (A ω + signedPermMatrix g * B ω * (signedPermMatrix g)ᵀ)).coeff d ∂μ := by
      calc (∫ ω, (detAddCharPoly (A ω + B ω)).coeff d ∂μ)
          = (Fintype.card (SignedPerm n) : ℝ)⁻¹ * ∑ _g : SignedPerm n,
              ∫ ω, (detAddCharPoly (A ω + B ω)).coeff d ∂μ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hcard_pos.ne', one_mul]
        _ = (Fintype.card (SignedPerm n) : ℝ)⁻¹ * ∑ g : SignedPerm n,
              ∫ ω, (detAddCharPoly
                (A ω + signedPermMatrix g * B ω * (signedPermMatrix g)ᵀ)).coeff d ∂μ := by
            congr 1; exact Finset.sum_congr rfl fun g _ ↦
              ((hAB_conj g).comp (measurable_coeff_detAddCharPoly d)).integral_eq
        _ = (Fintype.card (SignedPerm n) : ℝ)⁻¹ * ∫ ω, ∑ g : SignedPerm n,
              (detAddCharPoly
                (A ω + signedPermMatrix g * B ω * (signedPermMatrix g)ᵀ)).coeff d ∂μ := by
            congr 1; exact (integral_finsetSum _ fun g _ ↦ hint_g g).symm
        _ = _ := by
            rw [← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
            dsimp only
            rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.finsetSum_coeff, smul_eq_mul]
    rw [havg]; simp_rw [coeff_avg_spmConj_detAddCharPoly _ _ d]
    have hint_A := integrable_coeff_detAddCharPoly hA_lp
    have hint_B := integrable_coeff_detAddCharPoly hB_lp
    have hind_coeff : ∀ r k, IndepFun (fun ω ↦ (detAddCharPoly (A ω)).coeff r)
        (fun ω ↦ (detAddCharPoly (B ω)).coeff k) μ :=
      fun r k ↦ hAB.comp (measurable_coeff_detAddCharPoly r) (measurable_coeff_detAddCharPoly k)
    rw [integral_finsetSum _ fun k _ ↦ by
      simp_rw [mul_assoc]
      exact (((hind_coeff (n - (k - d)) k).integrable_mul
        (hint_A (n - (k - d))) (hint_B k)).const_mul _).const_mul _]
    have hterm : ∀ k ∈ Finset.Icc d n,
        (∫ ω, ((n.choose k : ℝ)⁻¹ * ((n - (k - d)).choose d : ℝ)) *
            (detAddCharPoly (A ω)).coeff (n - (k - d)) *
            (detAddCharPoly (B ω)).coeff k ∂μ) =
          ((n.choose k : ℝ)⁻¹ * ((n - (k - d)).choose d : ℝ)) *
            (powerSeriesDerivApply P (Polynomial.X ^ n)).coeff (n - (k - d)) *
            (powerSeriesDerivApply Q (Polynomial.X ^ n)).coeff k := fun k _ ↦ by
      simp_rw [mul_assoc, integral_const_mul]
      rw [(hind_coeff (n - (k - d)) k).integral_fun_mul_eq_mul_integral
        (hint_A (n - (k - d))).aestronglyMeasurable (hint_B k).aestronglyMeasurable,
        ← coeff_expectPoly_of_forall_coeff_eq_zero μ hdeg_A,
        ← coeff_expectPoly_of_forall_coeff_eq_zero μ hdeg_B, hAP, hBQ]
    rw [Finset.sum_congr rfl hterm, coeff_conv_eq_coeff_powerSeriesDerivApply_mul hd P Q]
  · have hdn : n < d := Nat.lt_of_not_ge hd
    rw [coeff_expectPoly_of_forall_coeff_eq_zero μ hdeg_AB d]
    have h0 : (fun ω ↦ (detAddCharPoly (A ω + B ω)).coeff d) = fun _ ↦ 0 :=
      funext fun ω ↦ hdeg_AB ω d hdn
    rw [h0, integral_zero]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt ((natDegree_powerSeriesDerivApply_le _ _).trans
        (Polynomial.natDegree_X_pow_le n)) hdn)).symm

/-- Subtractive variant of finite free additive convolution: under the same independence,
$\mathcal{SPM}_n$-conjugation-invariance, and $L^n$ moment assumptions,
$\mathbb{E}[\det(x I_n - A)] = P(\partial)\{x^n\}$ and
$\mathbb{E}[\det(x I_n - B)] = Q(\partial)\{x^n\}$ imply
$\mathbb{E}[\det(x I_n - (A + B))] = (PQ)(\partial)\{x^n\}$. -/
theorem expect_detSubCharPoly_add_of_isSPMConjInvariant {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A B : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hAB : IndepFun A B μ) (hB_inv : IsSPMConjInvariant μ B)
    (hA_lp : ∀ i j, MemLp (fun ω ↦ A ω i j) (n : ℝ≥0∞) μ)
    (hB_lp : ∀ i j, MemLp (fun ω ↦ B ω i j) (n : ℝ≥0∞) μ)
    {P Q : PowerSeries ℝ}
    (hAP : expectPoly μ (fun ω ↦ detSubCharPoly (A ω)) =
      powerSeriesDerivApply P (Polynomial.X ^ n))
    (hBQ : expectPoly μ (fun ω ↦ detSubCharPoly (B ω)) =
      powerSeriesDerivApply Q (Polynomial.X ^ n)) :
    expectPoly μ (fun ω ↦ detSubCharPoly (A ω + B ω)) =
      powerSeriesDerivApply (P * Q) (Polynomial.X ^ n) := by
  have hneg_meas : Measurable fun M : Matrix (Fin n) (Fin n) ℝ ↦ -M :=
    Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply.neg
  have hrew : (fun ω ↦ detSubCharPoly (A ω + B ω)) = fun ω ↦ detAddCharPoly (-A ω + -B ω) := by
    ext ω d; rw [detSubCharPoly_eq_detAddCharPoly_neg, neg_add]
  have hAP' : expectPoly μ (fun ω ↦ detAddCharPoly (-A ω)) =
      powerSeriesDerivApply P (Polynomial.X ^ n) := by
    simpa only [detSubCharPoly_eq_detAddCharPoly_neg] using hAP
  have hBQ' : expectPoly μ (fun ω ↦ detAddCharPoly (-B ω)) =
      powerSeriesDerivApply Q (Polynomial.X ^ n) := by
    simpa only [detSubCharPoly_eq_detAddCharPoly_neg] using hBQ
  rw [hrew]
  exact expect_detAddCharPoly_add_of_isSPMConjInvariant (hAB.comp hneg_meas hneg_meas) hB_inv.neg
    (fun i j ↦ (hA_lp i j).neg) (fun i j ↦ (hB_lp i j).neg) hAP' hBQ'

end AdditiveConvolution

end Papers.arxiv_2205_00495
