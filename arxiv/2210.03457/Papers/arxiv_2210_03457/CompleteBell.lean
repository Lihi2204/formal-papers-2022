module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Agarwal, Subhash Chand Bhoria,
   Pramod Eyyunni, Bibekananda Maji, "Bressoud-Subbarao type weighted partition identities for a
   generalized divisor function", arXiv:2210.03457, https://arxiv.org/abs/2210.03457. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Complete Exponential Bell Polynomials and Formal Exponential Generating Functions

This module specializes the general complete exponential Bell polynomials and exponential
composition identity from `PaperLib.Combinatorics.Enumerative.ExponentialBell` to the
$0$-indexed multivariate polynomial presentation $Y_m(X_0, \dots, X_{m-1}) \in
\mathbb{Q}[X_0, \dots, X_{m-1}]$ used in  and  of
Agarwal, Bhoria, Eyyunni, and Maji (`arXiv:2210.03457v1`).

## Main declarations

- `Papers.arxiv_2210_03457.bellMultiplicityTuples`,
  `Papers.arxiv_2210_03457.bellMultiplicityTuples_def`,
  `Papers.arxiv_2210_03457.mem_bellMultiplicityTuples`: multiplicity tuples
  $(k_0, \dots, k_{m-1})$ with $\sum_{i=0}^{m-1} (i + 1) k_i = m$.
- `Papers.arxiv_2210_03457.completeBellMvPoly`,
  `Papers.arxiv_2210_03457.completeBellMvPoly_def`,
  `Papers.arxiv_2210_03457.completeBellMvPoly_eq_sum_bellMultiplicityTuples`,
  `Papers.arxiv_2210_03457.completeBellMvPoly_zero`,
  `Papers.arxiv_2210_03457.completeBellMvPoly_one`,
  `Papers.arxiv_2210_03457.completeBellMvPoly_two`,
  `Papers.arxiv_2210_03457.completeBellMvPoly_three`,
  `Papers.arxiv_2210_03457.completeBellMvPoly_four`: multivariate complete exponential Bell
  polynomials over $\mathbb{Q}$, multinomial expansion, and low-order evaluations.
- `Papers.arxiv_2210_03457.aeval_completeBellMvPoly_eq`,
  `Papers.arxiv_2210_03457.aeval_completeBellMvPoly_succ`,
  `Papers.arxiv_2210_03457.exp_subst_egf_eq_completeBellMvPoly`: evaluation bridge to
  `Combinatorics.completeBellPoly`, binomial recurrence, and formal exponential generating function
  identity over any commutative $\mathbb{Q}$-algebra.

## Source correspondence

Source file: `main.tex` (`arXiv:2210.03457v1`):

-  and :
  `Papers.arxiv_2210_03457.bellMultiplicityTuples`,
  `Papers.arxiv_2210_03457.completeBellMvPoly`,
  `Papers.arxiv_2210_03457.completeBellMvPoly_eq_sum_bellMultiplicityTuples`,
  `Papers.arxiv_2210_03457.aeval_completeBellMvPoly_succ`, and
  `Papers.arxiv_2210_03457.exp_subst_egf_eq_completeBellMvPoly`.

## Formalization Notes

Statement discrepancies and formalization notes:

- In , the displayed formula for $Y_m(u_1, \dots, u_m)$ writes $n!$ in the
  numerator where $m!$ is intended (compare , which writes $m!$).
  `Papers.arxiv_2210_03457.completeBellMvPoly` uses `(m.factorial : ℚ)`.
-/

public section

namespace Papers.arxiv_2210_03457

open scoped Finset PowerSeries

/-! ### Multiplicity tuples -/

/-- Multiplicity tuples `k : Fin m → ℕ` satisfying $\sum_{i=0}^{m-1} (i + 1) k_i = m$, indexing
the monomials of the $m$-th complete exponential Bell polynomial. -/
def bellMultiplicityTuples (m : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (m + 1)).filter fun k ↦
    ∑ i : Fin m, (i.val + 1) * k i = m

/-- Definitional unfolding of `bellMultiplicityTuples`. -/
theorem bellMultiplicityTuples_def (m : ℕ) :
    bellMultiplicityTuples m =
      (Fintype.piFinset fun _ : Fin m ↦ Finset.range (m + 1)).filter fun k ↦
        ∑ i : Fin m, (i.val + 1) * k i = m := by
  rfl

/-- Membership characterization of `bellMultiplicityTuples`: `k` belongs to
`bellMultiplicityTuples m` if and only if $\sum_{i=0}^{m-1} (i + 1) k_i = m$. -/
@[simp, grind =]
theorem mem_bellMultiplicityTuples {m : ℕ} {k : Fin m → ℕ} :
    k ∈ bellMultiplicityTuples m ↔ ∑ i : Fin m, (i.val + 1) * k i = m := by
  rw [bellMultiplicityTuples_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hle := Finset.single_le_sum (f := fun j : Fin m ↦ (j.val + 1) * k j)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hk_le : k i ≤ (i.val + 1) * k i := Nat.le_mul_of_pos_left (k i) (by omega : 0 < i.val + 1)
  omega

/-! ### Multivariate complete exponential Bell polynomials -/

/-- The $m$-th complete exponential Bell polynomial $Y_m(X_0, \dots, X_{m-1}) \in
\mathbb{Q}[X_0, \dots, X_{m-1}]$, obtained by specializing `Combinatorics.completeBellPoly m` to
the indeterminates $X_0, \dots, X_{m-1}$. -/
noncomputable def completeBellMvPoly (m : ℕ) : MvPolynomial (Fin m) ℚ :=
  Combinatorics.completeBellPoly m fun j ↦
    if hj : 1 ≤ j ∧ j ≤ m then MvPolynomial.X ⟨j - 1, by omega⟩ else 0

/-- Definitional unfolding of `completeBellMvPoly`. -/
theorem completeBellMvPoly_def (m : ℕ) :
    completeBellMvPoly m =
      Combinatorics.completeBellPoly m fun j ↦
        if hj : 1 ≤ j ∧ j ≤ m then MvPolynomial.X ⟨j - 1, by omega⟩ else 0 := by
  rfl

/-- Multinomial-tuple expansion of `completeBellMvPoly m` over `bellMultiplicityTuples m`. -/
theorem completeBellMvPoly_eq_sum_bellMultiplicityTuples (m : ℕ) :
    completeBellMvPoly m =
      ∑ k ∈ bellMultiplicityTuples m,
        MvPolynomial.C ((m.factorial : ℚ) / ∏ i : Fin m, ((k i).factorial : ℚ)) *
          ∏ i : Fin m,
            (MvPolynomial.C (1 / ((i.val + 1).factorial : ℚ)) * MvPolynomial.X i) ^ k i := by
  rw [completeBellMvPoly_def, Combinatorics.completeBellPoly_eq_sum_fin, bellMultiplicityTuples_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : algebraMap ℚ (MvPolynomial (Fin m) ℚ) = MvPolynomial.C := rfl
  rw [hc]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
  have hi : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ m := ⟨Nat.succ_pos _, i.isLt⟩
  simp [hi, one_div]

/-- Zeroth complete exponential Bell polynomial: $Y_0 = 1$. -/
@[simp, grind =]
theorem completeBellMvPoly_zero : completeBellMvPoly 0 = 1 := by
  rw [completeBellMvPoly_def, Combinatorics.completeBellPoly_zero]

/-- First complete exponential Bell polynomial: $Y_1(X_0) = X_0$. -/
theorem completeBellMvPoly_one : completeBellMvPoly 1 = MvPolynomial.X 0 := by
  rw [completeBellMvPoly_def, Combinatorics.completeBellPoly_one]
  simp

/-- Second complete exponential Bell polynomial: $Y_2(X_0, X_1) = X_1 + X_0^2$. -/
theorem completeBellMvPoly_two :
    completeBellMvPoly 2 = MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2 := by
  rw [completeBellMvPoly_def, Combinatorics.completeBellPoly_two]
  simp

/-- Third complete exponential Bell polynomial:
$Y_3(X_0, X_1, X_2) = X_2 + 3 X_0 X_1 + X_0^3$. -/
theorem completeBellMvPoly_three :
    completeBellMvPoly 3 =
      MvPolynomial.X 2 + 3 * MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 3 := by
  rw [completeBellMvPoly_def, Combinatorics.completeBellPoly_three]
  simp

/-- Fourth complete exponential Bell polynomial:
$Y_4(X_0, X_1, X_2, X_3) = X_3 + 3 X_1^2 + 4 X_0 X_2 + 6 X_0^2 X_1 + X_0^4$. -/
theorem completeBellMvPoly_four :
    completeBellMvPoly 4 =
      MvPolynomial.X 3 + 3 * MvPolynomial.X 1 ^ 2 + 4 * MvPolynomial.X 0 * MvPolynomial.X 2 +
        6 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 4 := by
  rw [completeBellMvPoly_def, Combinatorics.completeBellPoly_succ_eq_sum_choose 3,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Combinatorics.completeBellPoly_three, Combinatorics.completeBellPoly_two,
    Combinatorics.completeBellPoly_one, Combinatorics.completeBellPoly_zero]
  simp [show (3 : ℕ).choose 0 = 1 by decide, show (3 : ℕ).choose 1 = 3 by decide]
  ring

/-! ### Algebra evaluation, binomial recurrence, and formal exponential generating identity -/

/-- Evaluating `completeBellMvPoly m` at `(u 1, ..., u m)` recovers
`Combinatorics.completeBellPoly m u` over any commutative `ℚ`-algebra `A`. -/
theorem aeval_completeBellMvPoly_eq {A : Type*} [CommRing A] [Algebra ℚ A]
    (m : ℕ) (u : ℕ → A) :
    MvPolynomial.aeval (fun i : Fin m ↦ u (i.val + 1)) (completeBellMvPoly m) =
      Combinatorics.completeBellPoly m u := by
  rw [completeBellMvPoly_def, ← AlgHom.coe_toRingHom, Combinatorics.map_completeBellPoly]
  refine Combinatorics.completeBellPoly_congr fun j hj1 hjm ↦ ?_
  have hj : 1 ≤ j ∧ j ≤ m := ⟨hj1, hjm⟩
  simp [hj, Nat.sub_add_cancel hj1]

/-- Binomial recurrence for complete exponential Bell polynomials over any commutative
`ℚ`-algebra `A`:
$$Y_{m+1}(u_0, \dots, u_m) = \sum_{j=0}^m \binom{m}{j} u_j Y_{m-j}(u_0, \dots, u_{m-j-1}).$$ -/
theorem aeval_completeBellMvPoly_succ {A : Type*} [CommRing A] [Algebra ℚ A] (m : ℕ)
    (u : Fin (m + 1) → A) :
    MvPolynomial.aeval u (completeBellMvPoly (m + 1)) =
      ∑ j : Fin (m + 1),
        (m.choose j.val : A) * u j *
          MvPolynomial.aeval (fun i : Fin (m - j.val) ↦ u ⟨i.val, by omega⟩)
            (completeBellMvPoly (m - j.val)) := by
  let v : ℕ → A := fun k ↦ if hk : 1 ≤ k ∧ k ≤ m + 1 then u ⟨k - 1, by omega⟩ else 0
  have hu_eq : u = fun i : Fin (m + 1) ↦ v (i.val + 1) := by
    ext i
    have hi : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ m + 1 := ⟨Nat.succ_pos _, i.isLt⟩
    simp [v, hi]
  have hu_sub : ∀ j : Fin (m + 1),
      (fun i : Fin (m - j.val) ↦ u ⟨i.val, by omega⟩) =
        fun i : Fin (m - j.val) ↦ v (i.val + 1) := fun j ↦ by
    ext i
    have hi : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ m + 1 := ⟨Nat.succ_pos _, by omega⟩
    simp [v, hi]
  calc
    MvPolynomial.aeval u (completeBellMvPoly (m + 1))
      = Combinatorics.completeBellPoly (m + 1) v := by
          conv_lhs => rw [hu_eq]
          exact aeval_completeBellMvPoly_eq (m + 1) v
    _ = ∑ j ∈ Finset.range (m + 1),
          (m.choose j : A) * v (j + 1) * Combinatorics.completeBellPoly (m - j) v :=
          Combinatorics.completeBellPoly_succ_eq_sum_choose m v
    _ = ∑ j : Fin (m + 1),
          (m.choose j.val : A) * v (j.val + 1) *
            Combinatorics.completeBellPoly (m - j.val) v :=
          (Fin.sum_univ_eq_sum_range
            (fun j ↦ (m.choose j : A) * v (j + 1) *
              Combinatorics.completeBellPoly (m - j) v) (m + 1)).symm
    _ = ∑ j : Fin (m + 1),
          (m.choose j.val : A) * u j *
            MvPolynomial.aeval (fun i : Fin (m - j.val) ↦ u ⟨i.val, by omega⟩)
              (completeBellMvPoly (m - j.val)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj_eq : v (j.val + 1) = u j := (congrFun hu_eq j).symm
          rw [hj_eq, hu_sub j, aeval_completeBellMvPoly_eq (m - j.val) v]

/-- Formal exponential generating function identity for complete exponential Bell polynomials over
any commutative `ℚ`-algebra `A`:
$$\exp\left(\sum_{m \ge 1} \frac{u_m}{m!} X^m\right)
  = 1 + \sum_{m \ge 1} \frac{Y_m(u_1, \dots, u_m)}{m!} X^m.$$ -/
theorem exp_subst_egf_eq_completeBellMvPoly {A : Type*} [CommRing A] [Algebra ℚ A] (u : ℕ → A) :
    (PowerSeries.exp A).subst
        (PowerSeries.mk fun m ↦
          if m = 0 then 0 else algebraMap ℚ A (1 / (m.factorial : ℚ)) * u m) =
      1 + PowerSeries.mk fun m ↦
        if m = 0 then 0
        else algebraMap ℚ A (1 / (m.factorial : ℚ)) *
          MvPolynomial.aeval (fun i : Fin m ↦ u (i.val + 1)) (completeBellMvPoly m) := by
  have hgen :
      (PowerSeries.mk fun m ↦
          if m = 0 then 0 else algebraMap ℚ A (1 / (m.factorial : ℚ)) * u m) =
        PowerSeries.expGenSeries u := by
    ext m
    simp [PowerSeries.expGenSeries_def, one_div]
  rw [hgen, PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries]
  ext m
  cases m with
  | zero => simp
  | succ m => simp [one_div, aeval_completeBellMvPoly_eq]

end Papers.arxiv_2210_03457
