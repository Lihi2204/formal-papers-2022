module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, "Gosper's algorithm
   and Bell numbers", arXiv:2210.13520 (v1), https://arxiv.org/abs/2210.13520v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13520.GosperSummability
public import Papers.arxiv_2210_13520.ExponentialGenerating

/-!
# Summability Characterizations via Bell Numbers and Exponential Generating Functions

This module formalizes the three main hypergeometric summability characterizations in Section 2
of Robert Dougherty-Bliss, "Gosper's algorithm and Bell numbers"
(`arXiv:2210.13520v1`), together with their sequence-indexed forms, real and complex analytic
versions, factorial specializations, and a rational non-vacuity witness:

1. **Factorial-Bell summability characterization (Proposition 1)**:
   - Explicit recursive polynomial witness `bellGosperPoly K d` solving
     `gosperOpInvPoch 1 1 (bellGosperPoly K d) = X ^ d - C (Nat.bell d : K)`
     (`gosperOpInvPoch_one_one_bellGosperPoly`).
   - Necessary and sufficient condition `gosperSummable_pow_sub_bell_div_factorial_iff` and its
     sequence-indexed equivalence `gosperSummable_pow_sub_seq_div_factorial_iff`:
     `((k : K) ^ d - β) / (k ! : K)` is Gosper summable if and only if `β = (Nat.bell d : K)`,
     along with `gosperSummable_pow_add_bell_div_factorial_iff` and
     `isGosperSummable_pow_sub_bell_div_factorial`.
2. **Rising-factorial denominator summability characterization (Proposition 2)**:
   - Explicit recursive polynomial witnesses `invPochGosperPoly a z d` and constant-term sequence
     `invPochConstCoeff a z d` satisfying
     `gosperOpInvPoch a z (invPochGosperPoly a z d) = X ^ d + C (invPochConstCoeff a z d)`
     (`gosperOpInvPoch_invPochGosperPoly`) and
     `invPochConstCoeff a z d = -(d.factorial : K) * PowerSeries.coeff d (egfF a z)`
     (`invPochConstCoeff_eq_neg_factorial_mul_coeff_egfF`).
   - Full algebraic equivalence `gosperSummable_pow_sub_mul_pow_div_ascPochhammer_iff`,
     sequence-indexed equivalence `gosperSummable_pow_sub_seq_mul_pow_div_ascPochhammer_iff`, and
     real/complex derivative forms `gosperSummable_real_invPoch_iff_iteratedDeriv`,
     `gosperSummable_complex_invPoch_iff_iteratedDeriv`.
3. **Rising-factorial numerator summability characterization (Proposition 3)**:
   - Monomial action `gosperOpPoch_X_pow` and recursive witnesses `pochGosperPoly a z d`,
     `pochConstCoeff a z d` satisfying
     `gosperOpPoch a z (pochGosperPoly a z d) = X ^ d + C (pochConstCoeff a z d)`
     (`gosperOpPoch_pochGosperPoly`) and
     `pochConstCoeff a z d = -(d.factorial : K) * PowerSeries.coeff d (egfG a z)`
     (`pochConstCoeff_eq_neg_factorial_mul_coeff_egfG`).
   - Full algebraic equivalence `gosperSummable_pow_sub_mul_pow_mul_ascPochhammer_iff`,
     sequence-indexed equivalence `gosperSummable_pow_sub_seq_mul_pow_mul_ascPochhammer_iff`,
     real/complex derivative forms `gosperSummable_real_poch_iff_iteratedDeriv`,
     `gosperSummable_complex_poch_iff_iteratedDeriv`, and factorial/Bell specializations.
4. **Non-vacuity and separation witness**:
   - `exists_summability_witness` instantiating Propositions 1, 2, and 3 over `ℚ` at
     `a = 2⁻¹`, `z = 2`, and `d = 2`.

## Main declarations

- `bellGosperPoly`, `bellGosperPoly_def`, `bellGosperPoly_zero`, `bellGosperPoly_succ`,
  `gosperOpInvPoch_one_one_bellGosperPoly`, `gosperSummable_pow_sub_bell_div_factorial_iff`,
  `gosperSummable_pow_add_bell_div_factorial_iff`, `isGosperSummable_pow_sub_bell_div_factorial`,
  `gosperSummable_pow_sub_seq_div_factorial_iff`
- `invPochGosperPoly`, `invPochGosperPoly_def`, `invPochGosperPoly_zero`,
  `invPochGosperPoly_succ`, `invPochConstCoeff`, `invPochConstCoeff_def`,
  `invPochConstCoeff_zero`, `invPochConstCoeff_succ`, `gosperOpInvPoch_invPochGosperPoly`,
  `invPochConstCoeff_eq_neg_factorial_mul_coeff_egfF`,
  `gosperSummable_pow_sub_mul_pow_div_ascPochhammer_iff`,
  `isGosperSummable_pow_sub_mul_pow_div_ascPochhammer`,
  `gosperSummable_pow_sub_seq_mul_pow_div_ascPochhammer_iff`,
  `gosperSummable_real_invPoch_iff_iteratedDeriv`,
  `gosperSummable_complex_invPoch_iff_iteratedDeriv`,
  `gosperSummable_pow_sub_mul_pow_div_factorial_iff`
- `pochGosperPoly`, `pochGosperPoly_def`, `pochGosperPoly_zero`, `pochGosperPoly_succ`,
  `pochConstCoeff`, `pochConstCoeff_def`, `pochConstCoeff_zero`, `pochConstCoeff_succ`,
  `gosperOpPoch_X_pow`, `gosperOpPoch_pochGosperPoly`,
  `pochConstCoeff_eq_neg_factorial_mul_coeff_egfG`,
  `gosperSummable_pow_sub_mul_pow_mul_ascPochhammer_iff`,
  `isGosperSummable_pow_sub_mul_pow_mul_ascPochhammer`,
  `gosperSummable_pow_sub_seq_mul_pow_mul_ascPochhammer_iff`,
  `gosperSummable_real_poch_iff_iteratedDeriv`,
  `gosperSummable_complex_poch_iff_iteratedDeriv`,
  `gosperSummable_pow_sub_mul_pow_mul_factorial_iff`,
  `gosperSummable_alternating_bell_mul_factorial_iff`
- `exists_summability_witness`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.13520v1`):
- Section 2:
  - Proposition 1: `bellGosperPoly`, `gosperOpInvPoch_one_one_bellGosperPoly`,
    `gosperSummable_pow_sub_bell_div_factorial_iff`,
    `gosperSummable_pow_add_bell_div_factorial_iff`,
    `isGosperSummable_pow_sub_bell_div_factorial`,
    `gosperSummable_pow_sub_seq_div_factorial_iff`.
  - Proposition 2: `invPochGosperPoly`, `invPochConstCoeff`,
    `gosperOpInvPoch_invPochGosperPoly`, `invPochConstCoeff_eq_neg_factorial_mul_coeff_egfF`,
    `gosperSummable_pow_sub_mul_pow_div_ascPochhammer_iff`,
    `gosperSummable_pow_sub_seq_mul_pow_div_ascPochhammer_iff`,
    `gosperSummable_real_invPoch_iff_iteratedDeriv`,
    `gosperSummable_complex_invPoch_iff_iteratedDeriv`.
  - Proposition 3: `pochGosperPoly`, `pochConstCoeff`, `gosperOpPoch_X_pow`,
    `gosperOpPoch_pochGosperPoly`, `pochConstCoeff_eq_neg_factorial_mul_coeff_egfG`,
    `gosperSummable_pow_sub_mul_pow_mul_ascPochhammer_iff`,
    `gosperSummable_pow_sub_seq_mul_pow_mul_ascPochhammer_iff`,
    `gosperSummable_real_poch_iff_iteratedDeriv`,
    `gosperSummable_complex_poch_iff_iteratedDeriv`.
  - Rational non-vacuity witness: `exists_summability_witness`.
- Section 4: `gosperSummable_pow_sub_mul_pow_div_factorial_iff`,
  `gosperSummable_pow_sub_mul_pow_mul_factorial_iff`,
  `gosperSummable_alternating_bell_mul_factorial_iff`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_13520

open Finset
open scoped Nat Polynomial PowerSeries

/-! ### Polynomial binomial and linearity helpers -/

section Helpers

private lemma polynomial_X_add_one_pow {K : Type*} [CommRing K] (d : ℕ) :
    (Polynomial.X + 1 : K[X]) ^ d =
      ∑ j ∈ Finset.range (d + 1), Polynomial.C (d.choose j : K) * Polynomial.X ^ j := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

private lemma gosperOpInvPoch_neg_X_pow {K : Type*} [Field K] (a z : K) (d : ℕ) :
    gosperOpInvPoch a z (-Polynomial.X ^ d) =
      Polynomial.X ^ (d + 1) - Polynomial.C (1 - a) * Polynomial.X ^ d -
        Polynomial.C z * ∑ j ∈ Finset.range (d + 1),
          Polynomial.C (d.choose j : K) * Polynomial.X ^ j := by
  rw [gosperOpInvPoch_apply, Polynomial.neg_comp, Polynomial.pow_comp, Polynomial.X_comp,
    polynomial_X_add_one_pow]
  have hca : Polynomial.C (1 - a) = (1 : K[X]) - Polynomial.C a := by rw [map_sub, map_one]
  have hca' : Polynomial.C (a - 1) = Polynomial.C a - (1 : K[X]) := by rw [map_sub, map_one]
  rw [hca, hca', pow_succ']
  ring

private lemma gosperOp_sum_C_mul {K : Type*} [Field K] (L : K[X] → K[X])
    (h0 : L 0 = 0) (hadd : ∀ u v : K[X], L (u + v) = L u + L v)
    (hC : ∀ r : K, ∀ u : K[X], L (Polynomial.C r * u) = Polynomial.C r * L u)
    {ι : Type*} (s : Finset ι) (w : ι → K) (f : ι → K[X]) :
    L (∑ j ∈ s, Polynomial.C (w j) * f j) = ∑ j ∈ s, Polynomial.C (w j) * L (f j) := by
  classical
  induction s using Finset.induction with
  | empty => simp [h0]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, hC, ih]

private lemma one_ne_neg_natCast {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    (1 : K) ≠ -(m : K) := by
  intro hm
  have h0 : ((m + 1 : ℕ) : K) = 0 := by
    rw [Nat.cast_add, Nat.cast_one, hm, add_neg_cancel]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m) h0

end Helpers

/-! ### 1. Factorial-Bell summability characterization -/

section FactorialBellSummability

/-- Recursive polynomial witness `x_d` for the factorial-Bell Gosper equation, defined by
`x_0 = 0` and `x_{d+1} = -X^d + ∑ j ∈ Finset.range (d + 1), C (d.choose j : K) * x_j`. -/
noncomputable def bellGosperPoly (K : Type*) [CommRing K] (d : ℕ) : K[X] :=
  match d with
  | 0 => 0
  | m + 1 => -Polynomial.X ^ m + ∑ j ∈ (Finset.range (m + 1)).attach,
      Polynomial.C (m.choose j.1 : K) * bellGosperPoly K j.1
termination_by d
decreasing_by exact Finset.mem_range.mp j.2

/-- Base value `bellGosperPoly K 0 = 0`. -/
@[simp, grind =]
theorem bellGosperPoly_zero (K : Type*) [CommRing K] : bellGosperPoly K 0 = 0 := by
  rw [bellGosperPoly]

/-- Recurrence step for `bellGosperPoly K (d + 1)`. -/
@[simp, grind =]
theorem bellGosperPoly_succ (K : Type*) [CommRing K] (d : ℕ) :
    bellGosperPoly K (d + 1) =
      -Polynomial.X ^ d + ∑ j ∈ Finset.range (d + 1),
        Polynomial.C (d.choose j : K) * bellGosperPoly K j := by
  rw [bellGosperPoly, Finset.sum_attach (Finset.range (d + 1)) fun j ↦
    Polynomial.C (d.choose j : K) * bellGosperPoly K j]

/-- Definitional characterization of `bellGosperPoly`. -/
theorem bellGosperPoly_def (K : Type*) [CommRing K] (d : ℕ) :
    bellGosperPoly K d =
      match d with
      | 0 => 0
      | m + 1 => -Polynomial.X ^ m + ∑ j ∈ Finset.range (m + 1),
          Polynomial.C (m.choose j : K) * bellGosperPoly K j := by
  cases d with
  | zero => exact bellGosperPoly_zero K
  | succ m => exact bellGosperPoly_succ K m

/-- The polynomial `bellGosperPoly K d` solves `gosperOpInvPoch 1 1 x = X ^ d - C (Nat.bell d)`
for every `d : ℕ`. -/
theorem gosperOpInvPoch_one_one_bellGosperPoly {K : Type*} [Field K] (d : ℕ) :
    gosperOpInvPoch (1 : K) 1 (bellGosperPoly K d) =
      Polynomial.X ^ d - Polynomial.C (Nat.bell d : K) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero =>
      simp
    | succ d =>
      rw [bellGosperPoly_succ, gosperOpInvPoch_add, gosperOpInvPoch_neg_X_pow]
      simp only [sub_self, map_zero, zero_mul, sub_zero, map_one, one_mul]
      rw [gosperOp_sum_C_mul (gosperOpInvPoch (1 : K) 1) (gosperOpInvPoch_zero 1 1)
        (gosperOpInvPoch_add 1 1) (gosperOpInvPoch_C_mul 1 1)]
      have hbell : (Nat.bell (d + 1) : K) =
          ∑ j ∈ Finset.range (d + 1), (d.choose j : K) * (Nat.bell j : K) := by
        have hnat := congrArg (Nat.cast (R := K)) (bell_succ_eq_sum_choose d)
        simpa [Nat.cast_sum, Nat.cast_mul] using hnat
      have hsum : ∑ j ∈ Finset.range (d + 1),
          Polynomial.C (d.choose j : K) * gosperOpInvPoch (1 : K) 1 (bellGosperPoly K j) =
          (∑ j ∈ Finset.range (d + 1), Polynomial.C (d.choose j : K) * Polynomial.X ^ j) -
            Polynomial.C (Nat.bell (d + 1) : K) := by
        rw [hbell, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [ih j (Finset.mem_range.mp hj), mul_sub, map_mul]
      rw [hsum]
      ring

/-- Characterization of Gosper summability for `((k : K) ^ d - β) / (k ! : K)`: over any
characteristic-zero field `K`, the sequence `k ↦ ((k : K) ^ d - β) / (k ! : K)` is Gosper
summable if and only if `β = (Nat.bell d : K)`. -/
theorem gosperSummable_pow_sub_bell_div_factorial_iff {K : Type*} [Field K] [CharZero K]
    (d : ℕ) (β : K) :
    IsGosperSummable (fun k : ℕ ↦ ((k : K) ^ d - β) / (k ! : K)) ↔ β = (Nat.bell d : K) := by
  rw [isGosperSummable_div_factorial_iff]
  have hop : ∀ x : K[X],
      x.comp (Polynomial.X + 1) - Polynomial.X * x = gosperOpInvPoch (1 : K) 1 x := by
    intro x
    rw [gosperOpInvPoch_apply]
    simp
  simp_rw [hop]
  constructor
  · rintro ⟨x, hx⟩
    exact unique_const_gosperOpInvPoch (one_ne_zero (α := K)) d ⟨x, hx⟩
      ⟨bellGosperPoly K d, gosperOpInvPoch_one_one_bellGosperPoly d⟩
  · rintro rfl
    exact ⟨bellGosperPoly K d, gosperOpInvPoch_one_one_bellGosperPoly d⟩

/-- Additive constant form of the factorial-Bell summability characterization: over any
characteristic-zero field `K`, `k ↦ ((k : K) ^ d + c) / (k ! : K)` is Gosper summable if and
only if `c = -(Nat.bell d : K)`. -/
theorem gosperSummable_pow_add_bell_div_factorial_iff {K : Type*} [Field K] [CharZero K]
    (d : ℕ) (c : K) :
    IsGosperSummable (fun k : ℕ ↦ ((k : K) ^ d + c) / (k ! : K)) ↔ c = -(Nat.bell d : K) := by
  have hfun : (fun k : ℕ ↦ ((k : K) ^ d + c) / (k ! : K)) =
      fun k : ℕ ↦ ((k : K) ^ d - (-c)) / (k ! : K) := by
    ext k
    rw [sub_neg_eq_add]
  rw [hfun, gosperSummable_pow_sub_bell_div_factorial_iff d (-c), neg_eq_iff_eq_neg]

/-- For every `d : ℕ`, the sequence `k ↦ ((k : K) ^ d - (Nat.bell d : K)) / (k ! : K)` is Gosper
summable over any characteristic-zero field `K`. -/
theorem isGosperSummable_pow_sub_bell_div_factorial {K : Type*} [Field K] [CharZero K]
    (d : ℕ) :
    IsGosperSummable (fun k : ℕ ↦ ((k : K) ^ d - (Nat.bell d : K)) / (k ! : K)) :=
  (gosperSummable_pow_sub_bell_div_factorial_iff d (Nat.bell d : K)).mpr rfl

/-- Sequence-indexed characterization of Gosper summability for `((k : K) ^ d - b d) / (k ! : K)`:
over any characteristic-zero field `K`, the sequence `k ↦ ((k : K) ^ d - b d) / (k ! : K)` is
Gosper summable for every `d : ℕ` if and only if `b d = (Nat.bell d : K)` for every `d : ℕ`. -/
theorem gosperSummable_pow_sub_seq_div_factorial_iff {K : Type*} [Field K] [CharZero K]
    (b : ℕ → K) :
    (∀ d : ℕ, IsGosperSummable (fun k : ℕ ↦ ((k : K) ^ d - b d) / (k ! : K))) ↔
      ∀ d : ℕ, b d = (Nat.bell d : K) :=
  forall_congr' fun d ↦ gosperSummable_pow_sub_bell_div_factorial_iff d (b d)

end FactorialBellSummability

/-! ### 2. Rising-factorial denominator summability characterization -/

section InvPochSummability

/-- Recursive polynomial witness `x_d` for the rising-factorial denominator operator
`gosperOpInvPoch a z`, defined by `x_0 = 0` and
`x_{d+1} = -X^d + C (1 - a) * x_d + C z * ∑ j ∈ Finset.range (d + 1), C (d.choose j : K) * x_j`. -/
noncomputable def invPochGosperPoly {K : Type*} [CommRing K] (a z : K) (d : ℕ) : K[X] :=
  match d with
  | 0 => 0
  | m + 1 => -Polynomial.X ^ m + Polynomial.C (1 - a) * invPochGosperPoly a z m +
      Polynomial.C z * ∑ j ∈ (Finset.range (m + 1)).attach,
        Polynomial.C (m.choose j.1 : K) * invPochGosperPoly a z j.1
termination_by d
decreasing_by
  · exact Nat.lt_succ_self m
  · exact Finset.mem_range.mp j.2

/-- Base value `invPochGosperPoly a z 0 = 0`. -/
@[simp, grind =]
theorem invPochGosperPoly_zero {K : Type*} [CommRing K] (a z : K) :
    invPochGosperPoly a z 0 = 0 := by
  rw [invPochGosperPoly]

/-- Recurrence step for `invPochGosperPoly a z (d + 1)`. -/
@[simp, grind =]
theorem invPochGosperPoly_succ {K : Type*} [CommRing K] (a z : K) (d : ℕ) :
    invPochGosperPoly a z (d + 1) =
      -Polynomial.X ^ d + Polynomial.C (1 - a) * invPochGosperPoly a z d +
        Polynomial.C z * ∑ j ∈ Finset.range (d + 1),
          Polynomial.C (d.choose j : K) * invPochGosperPoly a z j := by
  rw [invPochGosperPoly, Finset.sum_attach (Finset.range (d + 1)) fun j ↦
    Polynomial.C (d.choose j : K) * invPochGosperPoly a z j]

/-- Definitional characterization of `invPochGosperPoly`. -/
theorem invPochGosperPoly_def {K : Type*} [CommRing K] (a z : K) (d : ℕ) :
    invPochGosperPoly a z d =
      match d with
      | 0 => 0
      | m + 1 => -Polynomial.X ^ m + Polynomial.C (1 - a) * invPochGosperPoly a z m +
          Polynomial.C z * ∑ j ∈ Finset.range (m + 1),
            Polynomial.C (m.choose j : K) * invPochGosperPoly a z j := by
  cases d with
  | zero => exact invPochGosperPoly_zero a z
  | succ m => exact invPochGosperPoly_succ a z m

/-- Recursive negated constant term `c(d)` associated with `z ^ k / a^{\overline{k}}`, defined
by `c(0) = -1` and
`c(d + 1) = (1 - a) * c(d) + z * ∑ j ∈ Finset.range (d + 1), (d.choose j : K) * c(j)`. -/
noncomputable def invPochConstCoeff {K : Type*} [CommRing K] (a z : K) (d : ℕ) : K :=
  match d with
  | 0 => -1
  | m + 1 => (1 - a) * invPochConstCoeff a z m +
      z * ∑ j ∈ (Finset.range (m + 1)).attach,
        (m.choose j.1 : K) * invPochConstCoeff a z j.1
termination_by d
decreasing_by
  · exact Nat.lt_succ_self m
  · exact Finset.mem_range.mp j.2

/-- Base value `invPochConstCoeff a z 0 = -1`. -/
@[simp, grind =]
theorem invPochConstCoeff_zero {K : Type*} [CommRing K] (a z : K) :
    invPochConstCoeff a z 0 = -1 := by
  rw [invPochConstCoeff]

/-- Recurrence step for `invPochConstCoeff a z (d + 1)`. -/
@[simp, grind =]
theorem invPochConstCoeff_succ {K : Type*} [CommRing K] (a z : K) (d : ℕ) :
    invPochConstCoeff a z (d + 1) =
      (1 - a) * invPochConstCoeff a z d +
        z * ∑ j ∈ Finset.range (d + 1),
          (d.choose j : K) * invPochConstCoeff a z j := by
  rw [invPochConstCoeff, Finset.sum_attach (Finset.range (d + 1)) fun j ↦
    (d.choose j : K) * invPochConstCoeff a z j]

/-- Definitional characterization of `invPochConstCoeff`. -/
theorem invPochConstCoeff_def {K : Type*} [CommRing K] (a z : K) (d : ℕ) :
    invPochConstCoeff a z d =
      match d with
      | 0 => -1
      | m + 1 => (1 - a) * invPochConstCoeff a z m +
          z * ∑ j ∈ Finset.range (m + 1),
            (m.choose j : K) * invPochConstCoeff a z j := by
  cases d with
  | zero => exact invPochConstCoeff_zero a z
  | succ m => exact invPochConstCoeff_succ a z m

/-- For every `d : ℕ`, `gosperOpInvPoch a z (invPochGosperPoly a z d) =
X ^ d + C (invPochConstCoeff a z d)`. -/
theorem gosperOpInvPoch_invPochGosperPoly {K : Type*} [Field K] (a z : K) (d : ℕ) :
    gosperOpInvPoch a z (invPochGosperPoly a z d) =
      Polynomial.X ^ d + Polynomial.C (invPochConstCoeff a z d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero =>
      simp
    | succ d =>
      rw [invPochGosperPoly_succ, invPochConstCoeff_succ, gosperOpInvPoch_add,
        gosperOpInvPoch_add, gosperOpInvPoch_neg_X_pow, gosperOpInvPoch_C_mul,
        ih d (Nat.lt_succ_self d), gosperOpInvPoch_C_mul,
        gosperOp_sum_C_mul (gosperOpInvPoch a z) (gosperOpInvPoch_zero a z)
          (gosperOpInvPoch_add a z) (gosperOpInvPoch_C_mul a z)]
      have hsum : ∑ j ∈ Finset.range (d + 1),
          Polynomial.C (d.choose j : K) * gosperOpInvPoch a z (invPochGosperPoly a z j) =
          (∑ j ∈ Finset.range (d + 1), Polynomial.C (d.choose j : K) * Polynomial.X ^ j) +
            Polynomial.C (∑ j ∈ Finset.range (d + 1),
              (d.choose j : K) * invPochConstCoeff a z j) := by
        rw [map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [ih j (Finset.mem_range.mp hj), mul_add, map_mul]
      rw [hsum]
      simp only [map_add, map_mul]
      ring

/-- Over any commutative `ℚ`-algebra `K`, `invPochConstCoeff a z d` equals
`-(d.factorial : K) * PowerSeries.coeff d (egfF a z)`. -/
theorem invPochConstCoeff_eq_neg_factorial_mul_coeff_egfF
    {K : Type*} [CommRing K] [Algebra ℚ K] (a z : K) (d : ℕ) :
    invPochConstCoeff a z d = -(d.factorial : K) * PowerSeries.coeff d (egfF a z) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero =>
      simp
    | succ d =>
      have hsum : ∑ j ∈ Finset.range (d + 1), (d.choose j : K) * invPochConstCoeff a z j =
          -∑ j ∈ Finset.range (d + 1),
            (d.choose j : K) * ((j.factorial : K) * PowerSeries.coeff j (egfF a z)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [ih j (Finset.mem_range.mp hj)]
        ring
      rw [invPochConstCoeff_succ, ih d (Nat.lt_succ_self d), hsum]
      have hrec := factorial_mul_coeff_egfF_succ a z d
      calc
        (1 - a) * (-(d.factorial : K) * PowerSeries.coeff d (egfF a z)) +
            z * -∑ j ∈ Finset.range (d + 1),
              (d.choose j : K) * ((j.factorial : K) * PowerSeries.coeff j (egfF a z))
          = -((1 - a) * ((d.factorial : K) * PowerSeries.coeff d (egfF a z)) +
              z * ∑ j ∈ Finset.range (d + 1),
                (d.choose j : K) * ((j.factorial : K) * PowerSeries.coeff j (egfF a z))) := by
              ring
        _ = -(((d + 1).factorial : K) * PowerSeries.coeff (d + 1) (egfF a z)) := by
              rw [← hrec]
        _ = -((d + 1).factorial : K) * PowerSeries.coeff (d + 1) (egfF a z) := by ring

/-- Characterization of Gosper summability for `((k : K) ^ d - β) * z ^ k / a^{\overline{k}}`:
for `z ≠ 0` and `a` not a nonpositive integer over a characteristic-zero field `K`, the term is
Gosper summable if and only if `β = (d.factorial : K) * PowerSeries.coeff d (egfF a z)`. -/
theorem gosperSummable_pow_sub_mul_pow_div_ascPochhammer_iff
    {K : Type*} [Field K] [CharZero K] {a z β : K}
    (hz : z ≠ 0) (ha : ∀ m : ℕ, a ≠ -(m : K)) (d : ℕ) :
    IsGosperSummable (fun k : ℕ ↦ ((k : K) ^ d - β) * z ^ k / (ascPochhammer K k).eval a) ↔
      β = (d.factorial : K) * PowerSeries.coeff d (egfF a z) := by
  rw [gosperSummable_invPoch_iff_exists_poly hz ha d]
  have hwit : gosperOpInvPoch a z (invPochGosperPoly a z d) =
      Polynomial.X ^ d -
        Polynomial.C ((d.factorial : K) * PowerSeries.coeff d (egfF a z)) := by
    rw [gosperOpInvPoch_invPochGosperPoly, invPochConstCoeff_eq_neg_factorial_mul_coeff_egfF,
      neg_mul, map_neg, ← sub_eq_add_neg]
  constructor
  · rintro ⟨x, hx⟩
    exact unique_const_gosperOpInvPoch hz d ⟨x, hx⟩ ⟨invPochGosperPoly a z d, hwit⟩
  · rintro rfl
    exact ⟨invPochGosperPoly a z d, hwit⟩

/-- For `z ≠ 0` and `a` not a nonpositive integer over a characteristic-zero field `K`, the term
`((k : K) ^ d - (d.factorial : K) * PowerSeries.coeff d (egfF a z)) * z ^ k / a^{\overline{k}}`
is Gosper summable. -/
theorem isGosperSummable_pow_sub_mul_pow_div_ascPochhammer
    {K : Type*} [Field K] [CharZero K] {a z : K}
    (hz : z ≠ 0) (ha : ∀ m : ℕ, a ≠ -(m : K)) (d : ℕ) :
    IsGosperSummable
      (fun k : ℕ ↦
        ((k : K) ^ d - (d.factorial : K) * PowerSeries.coeff d (egfF a z)) * z ^ k /
          (ascPochhammer K k).eval a) :=
  (gosperSummable_pow_sub_mul_pow_div_ascPochhammer_iff hz ha d).mpr rfl

/-- Sequence-indexed characterization of Gosper summability for
`((k : K) ^ d - c d) * z ^ k / a^{\overline{k}}`: for `z ≠ 0` and `a` not a nonpositive
integer over a characteristic-zero field `K`, the sequence is Gosper summable for every `d : ℕ` if
and only if `c d = (d.factorial : K) * PowerSeries.coeff d (egfF a z)` for every `d : ℕ`. -/
theorem gosperSummable_pow_sub_seq_mul_pow_div_ascPochhammer_iff
    {K : Type*} [Field K] [CharZero K] {a z : K}
    (hz : z ≠ 0) (ha : ∀ m : ℕ, a ≠ -(m : K)) (c : ℕ → K) :
    (∀ d : ℕ, IsGosperSummable
      (fun k : ℕ ↦ ((k : K) ^ d - c d) * z ^ k / (ascPochhammer K k).eval a)) ↔
      ∀ d : ℕ, c d = (d.factorial : K) * PowerSeries.coeff d (egfF a z) :=
  forall_congr' fun d ↦ gosperSummable_pow_sub_mul_pow_div_ascPochhammer_iff hz ha d

/-- Real analytic characterization of Gosper summability for
`((k : ℝ) ^ d - β) * z ^ k / a^{\overline{k}}`: for `z ≠ 0` and `a` not a nonpositive integer,
the sequence is Gosper summable if and only if `β` equals the `d`-th derivative at `0` of
`x ↦ Real.exp (-z - (a - 1) * x + z * Real.exp x)`. -/
theorem gosperSummable_real_invPoch_iff_iteratedDeriv
    {a z β : ℝ} (hz : z ≠ 0) (ha : ∀ m : ℕ, a ≠ -(m : ℝ)) (d : ℕ) :
    IsGosperSummable (fun k : ℕ ↦ ((k : ℝ) ^ d - β) * z ^ k / (ascPochhammer ℝ k).eval a) ↔
      β = iteratedDeriv d (fun x : ℝ ↦ Real.exp (-z - (a - 1) * x + z * Real.exp x)) 0 := by
  rw [gosperSummable_pow_sub_mul_pow_div_ascPochhammer_iff hz ha d, iteratedDeriv_real_egfF_eq]

/-- Complex analytic characterization of Gosper summability for
`((k : ℂ) ^ d - β) * z ^ k / a^{\overline{k}}`: for `z ≠ 0` and `a` not a nonpositive integer,
the sequence is Gosper summable if and only if `β` equals the `d`-th complex derivative at `0` of
`x ↦ Complex.exp (-z - (a - 1) * x + z * Complex.exp x)`. -/
theorem gosperSummable_complex_invPoch_iff_iteratedDeriv
    {a z β : ℂ} (hz : z ≠ 0) (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) (d : ℕ) :
    IsGosperSummable (fun k : ℕ ↦ ((k : ℂ) ^ d - β) * z ^ k / (ascPochhammer ℂ k).eval a) ↔
      β = iteratedDeriv d (fun x : ℂ ↦ Complex.exp (-z - (a - 1) * x + z * Complex.exp x)) 0 := by
  rw [gosperSummable_pow_sub_mul_pow_div_ascPochhammer_iff hz ha d,
    iteratedDeriv_complex_egfF_eq]

/-- Specialization of the rising-factorial denominator summability characterization to `a = 1`:
for `z ≠ 0` over a characteristic-zero field `K`, `((k : K) ^ d - β) * z ^ k / (k ! : K)` is
Gosper summable if and only if `β = (d.factorial : K) * PowerSeries.coeff d (egfF 1 z)`. -/
theorem gosperSummable_pow_sub_mul_pow_div_factorial_iff
    {K : Type*} [Field K] [CharZero K] {z β : K} (hz : z ≠ 0) (d : ℕ) :
    IsGosperSummable (fun k : ℕ ↦ ((k : K) ^ d - β) * z ^ k / (k ! : K)) ↔
      β = (d.factorial : K) * PowerSeries.coeff d (egfF 1 z) := by
  have hiff := gosperSummable_pow_sub_mul_pow_div_ascPochhammer_iff (K := K) (a := 1)
    (z := z) (β := β) hz (one_ne_neg_natCast (K := K)) d
  simpa using hiff

end InvPochSummability

/-! ### 3. Rising-factorial numerator summability characterization -/

section PochSummability

/-- Recursive polynomial witness `y_d` for the rising-factorial numerator operator
`gosperOpPoch a z`, defined by `y_0 = 0` and
`y_{d+1} = C z⁻¹ * (X^d + y_d - C z * ∑ j ∈ range (d + 1), C (a * C(d, j) + C(d, j - 1)) * y_j)`.
-/
noncomputable def pochGosperPoly {K : Type*} [Field K] (a z : K) (d : ℕ) : K[X] :=
  match d with
  | 0 => 0
  | m + 1 => Polynomial.C z⁻¹ * (Polynomial.X ^ m + pochGosperPoly a z m -
      Polynomial.C z * ∑ j ∈ (Finset.range (m + 1)).attach,
        Polynomial.C
          (a * (m.choose j.1 : K) + (if j.1 = 0 then 0 else (m.choose (j.1 - 1) : K))) *
          pochGosperPoly a z j.1)
termination_by d
decreasing_by
  · exact Nat.lt_succ_self m
  · exact Finset.mem_range.mp j.2

/-- Base value `pochGosperPoly a z 0 = 0`. -/
@[simp, grind =]
theorem pochGosperPoly_zero {K : Type*} [Field K] (a z : K) :
    pochGosperPoly a z 0 = 0 := by
  rw [pochGosperPoly]

/-- Recurrence step for `pochGosperPoly a z (d + 1)`. -/
@[simp, grind =]
theorem pochGosperPoly_succ {K : Type*} [Field K] (a z : K) (d : ℕ) :
    pochGosperPoly a z (d + 1) =
      Polynomial.C z⁻¹ * (Polynomial.X ^ d + pochGosperPoly a z d -
        Polynomial.C z * ∑ j ∈ Finset.range (d + 1),
          Polynomial.C (a * (d.choose j : K) + (if j = 0 then 0 else (d.choose (j - 1) : K))) *
            pochGosperPoly a z j) := by
  rw [pochGosperPoly, Finset.sum_attach (Finset.range (d + 1)) fun j ↦
    Polynomial.C (a * (d.choose j : K) + (if j = 0 then 0 else (d.choose (j - 1) : K))) *
      pochGosperPoly a z j]

/-- Definitional characterization of `pochGosperPoly`. -/
theorem pochGosperPoly_def {K : Type*} [Field K] (a z : K) (d : ℕ) :
    pochGosperPoly a z d =
      match d with
      | 0 => 0
      | m + 1 => Polynomial.C z⁻¹ * (Polynomial.X ^ m + pochGosperPoly a z m -
          Polynomial.C z * ∑ j ∈ Finset.range (m + 1),
            Polynomial.C (a * (m.choose j : K) + (if j = 0 then 0 else (m.choose (j - 1) : K))) *
              pochGosperPoly a z j) := by
  cases d with
  | zero => exact pochGosperPoly_zero a z
  | succ m => exact pochGosperPoly_succ a z m

/-- Recursive negated constant term `e(d)` associated with `z ^ k * a^{\overline{k}}`, defined
by `e(0) = -1` and
`e(d + 1) = z⁻¹ * (e(d) - z * ∑ j ∈ range (d + 1), (a * C(d, j) + C(d, j - 1)) * e(j))`. -/
noncomputable def pochConstCoeff {K : Type*} [Field K] (a z : K) (d : ℕ) : K :=
  match d with
  | 0 => -1
  | m + 1 => z⁻¹ * (pochConstCoeff a z m -
      z * ∑ j ∈ (Finset.range (m + 1)).attach,
        (a * (m.choose j.1 : K) + (if j.1 = 0 then 0 else (m.choose (j.1 - 1) : K))) *
          pochConstCoeff a z j.1)
termination_by d
decreasing_by
  · exact Nat.lt_succ_self m
  · exact Finset.mem_range.mp j.2

/-- Base value `pochConstCoeff a z 0 = -1`. -/
@[simp, grind =]
theorem pochConstCoeff_zero {K : Type*} [Field K] (a z : K) :
    pochConstCoeff a z 0 = -1 := by
  rw [pochConstCoeff]

/-- Recurrence step for `pochConstCoeff a z (d + 1)`. -/
@[simp, grind =]
theorem pochConstCoeff_succ {K : Type*} [Field K] (a z : K) (d : ℕ) :
    pochConstCoeff a z (d + 1) =
      z⁻¹ * (pochConstCoeff a z d -
        z * ∑ j ∈ Finset.range (d + 1),
          (a * (d.choose j : K) + (if j = 0 then 0 else (d.choose (j - 1) : K))) *
            pochConstCoeff a z j) := by
  rw [pochConstCoeff, Finset.sum_attach (Finset.range (d + 1)) fun j ↦
    (a * (d.choose j : K) + (if j = 0 then 0 else (d.choose (j - 1) : K))) *
      pochConstCoeff a z j]

/-- Definitional characterization of `pochConstCoeff`. -/
theorem pochConstCoeff_def {K : Type*} [Field K] (a z : K) (d : ℕ) :
    pochConstCoeff a z d =
      match d with
      | 0 => -1
      | m + 1 => z⁻¹ * (pochConstCoeff a z m -
          z * ∑ j ∈ Finset.range (m + 1),
            (a * (m.choose j : K) + (if j = 0 then 0 else (m.choose (j - 1) : K))) *
              pochConstCoeff a z j) := by
  cases d with
  | zero => exact pochConstCoeff_zero a z
  | succ m => exact pochConstCoeff_succ a z m

/-- Action of `gosperOpPoch a z` on the monomial `Polynomial.X ^ d`:
`gosperOpPoch a z (X ^ d) = C z * X ^ (d + 1) - X ^ d +
C z * ∑ j ∈ Finset.range (d + 1), C (a * C(d, j) + C(d, j - 1)) * X ^ j`. -/
theorem gosperOpPoch_X_pow {K : Type*} [Field K] (a z : K) (d : ℕ) :
    gosperOpPoch a z (Polynomial.X ^ d) =
      Polynomial.C z * Polynomial.X ^ (d + 1) - Polynomial.X ^ d +
        Polynomial.C z * ∑ j ∈ Finset.range (d + 1),
          Polynomial.C (a * (d.choose j : K) + (if j = 0 then 0 else (d.choose (j - 1) : K))) *
            Polynomial.X ^ j := by
  rw [gosperOpPoch_apply, Polynomial.pow_comp, Polynomial.X_comp, polynomial_X_add_one_pow]
  have hshift : ∑ j ∈ Finset.range (d + 1),
      Polynomial.C (if j = 0 then (0 : K) else (d.choose (j - 1) : K)) * Polynomial.X ^ j =
      ∑ j ∈ Finset.range d, Polynomial.C (d.choose j : K) * Polynomial.X ^ (j + 1) := by
    rw [Finset.sum_range_succ']
    simp
  have hsucc : ∑ j ∈ Finset.range (d + 1),
      Polynomial.C (d.choose j : K) * Polynomial.X ^ (j + 1) =
      Polynomial.X ^ (d + 1) +
        ∑ j ∈ Finset.range d, Polynomial.C (d.choose j : K) * Polynomial.X ^ (j + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, map_one, one_mul, add_comm]
  have hsum : ∑ j ∈ Finset.range (d + 1),
      Polynomial.C (a * (d.choose j : K) + (if j = 0 then 0 else (d.choose (j - 1) : K))) *
        Polynomial.X ^ j =
      (∑ j ∈ Finset.range (d + 1),
        Polynomial.C a * (Polynomial.C (d.choose j : K) * Polynomial.X ^ j)) +
        ∑ j ∈ Finset.range (d + 1),
          Polynomial.C (if j = 0 then (0 : K) else (d.choose (j - 1) : K)) *
            Polynomial.X ^ j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_add, map_mul]
    ring
  rw [hsum, hshift, ← Finset.mul_sum]
  have hmulX : Polynomial.X *
      ∑ j ∈ Finset.range (d + 1), Polynomial.C (d.choose j : K) * Polynomial.X ^ j =
      Polynomial.X ^ (d + 1) +
        ∑ j ∈ Finset.range d, Polynomial.C (d.choose j : K) * Polynomial.X ^ (j + 1) := by
    rw [Finset.mul_sum, ← hsucc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]
    ring
  calc
    Polynomial.C z * (Polynomial.X + Polynomial.C a) *
        ∑ j ∈ Finset.range (d + 1), Polynomial.C (d.choose j : K) * Polynomial.X ^ j -
        Polynomial.X ^ d
      = Polynomial.C z * (Polynomial.X *
          (∑ j ∈ Finset.range (d + 1), Polynomial.C (d.choose j : K) * Polynomial.X ^ j) +
          Polynomial.C a *
            ∑ j ∈ Finset.range (d + 1), Polynomial.C (d.choose j : K) * Polynomial.X ^ j) -
          Polynomial.X ^ d := by ring
    _ = Polynomial.C z * Polynomial.X ^ (d + 1) - Polynomial.X ^ d +
          Polynomial.C z * (Polynomial.C a *
            (∑ j ∈ Finset.range (d + 1), Polynomial.C (d.choose j : K) * Polynomial.X ^ j) +
            ∑ j ∈ Finset.range d, Polynomial.C (d.choose j : K) * Polynomial.X ^ (j + 1)) := by
        rw [hmulX]
        ring

/-- For `z ≠ 0` and every `d : ℕ`, `gosperOpPoch a z (pochGosperPoly a z d) =
X ^ d + C (pochConstCoeff a z d)`. -/
theorem gosperOpPoch_pochGosperPoly {K : Type*} [Field K] {a z : K} (hz : z ≠ 0) (d : ℕ) :
    gosperOpPoch a z (pochGosperPoly a z d) =
      Polynomial.X ^ d + Polynomial.C (pochConstCoeff a z d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero =>
      simp
    | succ d =>
      rw [pochGosperPoly_succ, pochConstCoeff_succ, gosperOpPoch_C_mul, gosperOpPoch_sub,
        gosperOpPoch_add, gosperOpPoch_X_pow, ih d (Nat.lt_succ_self d), gosperOpPoch_C_mul,
        gosperOp_sum_C_mul (gosperOpPoch a z) (gosperOpPoch_zero a z)
          (gosperOpPoch_add a z) (gosperOpPoch_C_mul a z)]
      have hsum : ∑ j ∈ Finset.range (d + 1),
          Polynomial.C (a * (d.choose j : K) + (if j = 0 then 0 else (d.choose (j - 1) : K))) *
            gosperOpPoch a z (pochGosperPoly a z j) =
          (∑ j ∈ Finset.range (d + 1),
            Polynomial.C (a * (d.choose j : K) + (if j = 0 then 0 else (d.choose (j - 1) : K))) *
              Polynomial.X ^ j) +
            Polynomial.C (∑ j ∈ Finset.range (d + 1),
              (a * (d.choose j : K) + (if j = 0 then 0 else (d.choose (j - 1) : K))) *
                pochConstCoeff a z j) := by
        rw [map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [ih j (Finset.mem_range.mp hj), mul_add, map_mul]
      rw [hsum]
      have hcz : Polynomial.C z⁻¹ * Polynomial.C z = (1 : K[X]) := by
        rw [← map_mul, inv_mul_cancel₀ hz, map_one]
      simp only [map_mul, map_sub]
      calc
        Polynomial.C z⁻¹ *
            (Polynomial.C z * Polynomial.X ^ (d + 1) - Polynomial.X ^ d +
              Polynomial.C z * ∑ j ∈ Finset.range (d + 1),
                Polynomial.C (a * (d.choose j : K) +
                  (if j = 0 then 0 else (d.choose (j - 1) : K))) * Polynomial.X ^ j +
              (Polynomial.X ^ d + Polynomial.C (pochConstCoeff a z d)) -
              Polynomial.C z *
                ((∑ j ∈ Finset.range (d + 1),
                  Polynomial.C (a * (d.choose j : K) +
                    (if j = 0 then 0 else (d.choose (j - 1) : K))) * Polynomial.X ^ j) +
                  Polynomial.C (∑ j ∈ Finset.range (d + 1),
                    (a * (d.choose j : K) + (if j = 0 then 0 else (d.choose (j - 1) : K))) *
                      pochConstCoeff a z j)))
          = (Polynomial.C z⁻¹ * Polynomial.C z) * Polynomial.X ^ (d + 1) +
              Polynomial.C z⁻¹ * (Polynomial.C (pochConstCoeff a z d) -
                Polynomial.C z *
                  Polynomial.C (∑ j ∈ Finset.range (d + 1),
                    (a * (d.choose j : K) + (if j = 0 then 0 else (d.choose (j - 1) : K))) *
                      pochConstCoeff a z j)) := by ring
        _ = Polynomial.X ^ (d + 1) +
              Polynomial.C z⁻¹ * (Polynomial.C (pochConstCoeff a z d) -
                Polynomial.C z *
                  Polynomial.C (∑ j ∈ Finset.range (d + 1),
                    (a * (d.choose j : K) + (if j = 0 then 0 else (d.choose (j - 1) : K))) *
                      pochConstCoeff a z j)) := by
            rw [hcz, one_mul]

/-- For `z ≠ 0` over a characteristic-zero field `K`, `pochConstCoeff a z d` equals
`-(d.factorial : K) * PowerSeries.coeff d (egfG a z)`. -/
theorem pochConstCoeff_eq_neg_factorial_mul_coeff_egfG
    {K : Type*} [Field K] [CharZero K] {a z : K} (hz : z ≠ 0) (d : ℕ) :
    pochConstCoeff a z d = -(d.factorial : K) * PowerSeries.coeff d (egfG a z) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero =>
      simp
    | succ d =>
      rw [pochConstCoeff_succ, ih d (Nat.lt_succ_self d)]
      have hrec := factorial_mul_coeff_egfG_rec (a := a) hz d
      dsimp only at hrec
      have hsum : ∑ j ∈ Finset.range (d + 1),
          (a * (d.choose j : K) + (if j = 0 then 0 else (d.choose (j - 1) : K))) *
            pochConstCoeff a z j =
          -∑ j ∈ Finset.range (d + 1),
            (a * (d.choose j : K) + (if j = 0 then 0 else (d.choose (j - 1) : K))) *
              ((j.factorial : K) * PowerSeries.coeff j (egfG a z)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [ih j (Finset.mem_range.mp hj)]
        ring
      rw [hsum]
      calc
        z⁻¹ * (-(d.factorial : K) * PowerSeries.coeff d (egfG a z) -
            z * -∑ j ∈ Finset.range (d + 1),
              (a * (d.choose j : K) + (if j = 0 then 0 else (d.choose (j - 1) : K))) *
                ((j.factorial : K) * PowerSeries.coeff j (egfG a z)))
          = z⁻¹ * (-(((d.factorial : K) * PowerSeries.coeff d (egfG a z)) -
              z * ∑ j ∈ Finset.range (d + 1),
                (a * (d.choose j : K) + (if j = 0 then 0 else (d.choose (j - 1) : K))) *
                  ((j.factorial : K) * PowerSeries.coeff j (egfG a z)))) := by ring
        _ = z⁻¹ * -(z * (((d + 1).factorial : K) * PowerSeries.coeff (d + 1) (egfG a z))) := by
            rw [← hrec]
        _ = -(z⁻¹ * z) * (((d + 1).factorial : K) * PowerSeries.coeff (d + 1) (egfG a z)) := by
            ring
        _ = -((d + 1).factorial : K) * PowerSeries.coeff (d + 1) (egfG a z) := by
            rw [inv_mul_cancel₀ hz]
            ring

/-- Characterization of Gosper summability for `((k : K) ^ d - β) * z ^ k * a^{\overline{k}}`:
for `z ≠ 0` and `a` not a nonpositive integer over a characteristic-zero field `K`, the term is
Gosper summable if and only if `β = (d.factorial : K) * PowerSeries.coeff d (egfG a z)`. -/
theorem gosperSummable_pow_sub_mul_pow_mul_ascPochhammer_iff
    {K : Type*} [Field K] [CharZero K] {a z β : K}
    (hz : z ≠ 0) (ha : ∀ m : ℕ, a ≠ -(m : K)) (d : ℕ) :
    IsGosperSummable (fun k : ℕ ↦ ((k : K) ^ d - β) * z ^ k * (ascPochhammer K k).eval a) ↔
      β = (d.factorial : K) * PowerSeries.coeff d (egfG a z) := by
  rw [gosperSummable_poch_iff_exists_poly hz ha d]
  have hwit : gosperOpPoch a z (pochGosperPoly a z d) =
      Polynomial.X ^ d -
        Polynomial.C ((d.factorial : K) * PowerSeries.coeff d (egfG a z)) := by
    rw [gosperOpPoch_pochGosperPoly hz d, pochConstCoeff_eq_neg_factorial_mul_coeff_egfG hz d,
      neg_mul, map_neg, ← sub_eq_add_neg]
  constructor
  · rintro ⟨x, hx⟩
    exact unique_const_gosperOpPoch hz d ⟨x, hx⟩ ⟨pochGosperPoly a z d, hwit⟩
  · rintro rfl
    exact ⟨pochGosperPoly a z d, hwit⟩

/-- For `z ≠ 0` and `a` not a nonpositive integer over a characteristic-zero field `K`, the term
`((k : K) ^ d - (d.factorial : K) * PowerSeries.coeff d (egfG a z)) * z ^ k * a^{\overline{k}}`
is Gosper summable. -/
theorem isGosperSummable_pow_sub_mul_pow_mul_ascPochhammer
    {K : Type*} [Field K] [CharZero K] {a z : K}
    (hz : z ≠ 0) (ha : ∀ m : ℕ, a ≠ -(m : K)) (d : ℕ) :
    IsGosperSummable
      (fun k : ℕ ↦
        ((k : K) ^ d - (d.factorial : K) * PowerSeries.coeff d (egfG a z)) * z ^ k *
          (ascPochhammer K k).eval a) :=
  (gosperSummable_pow_sub_mul_pow_mul_ascPochhammer_iff hz ha d).mpr rfl

/-- Sequence-indexed characterization of Gosper summability for
`((k : K) ^ d - c d) * z ^ k * a^{\overline{k}}`: for `z ≠ 0` and `a` not a nonpositive
integer over a characteristic-zero field `K`, the sequence is Gosper summable for every `d : ℕ` if
and only if `c d = (d.factorial : K) * PowerSeries.coeff d (egfG a z)` for every `d : ℕ`. -/
theorem gosperSummable_pow_sub_seq_mul_pow_mul_ascPochhammer_iff
    {K : Type*} [Field K] [CharZero K] {a z : K}
    (hz : z ≠ 0) (ha : ∀ m : ℕ, a ≠ -(m : K)) (c : ℕ → K) :
    (∀ d : ℕ, IsGosperSummable
      (fun k : ℕ ↦ ((k : K) ^ d - c d) * z ^ k * (ascPochhammer K k).eval a)) ↔
      ∀ d : ℕ, c d = (d.factorial : K) * PowerSeries.coeff d (egfG a z) :=
  forall_congr' fun d ↦ gosperSummable_pow_sub_mul_pow_mul_ascPochhammer_iff hz ha d

/-- Real analytic characterization of Gosper summability for
`((k : ℝ) ^ d - β) * z ^ k * a^{\overline{k}}`: for `z ≠ 0` and `a` not a nonpositive integer,
the sequence is Gosper summable if and only if `β` equals the `d`-th derivative at `0` of
`x ↦ Real.exp (z⁻¹ - a * x - z⁻¹ * Real.exp (-x))`. -/
theorem gosperSummable_real_poch_iff_iteratedDeriv
    {a z β : ℝ} (hz : z ≠ 0) (ha : ∀ m : ℕ, a ≠ -(m : ℝ)) (d : ℕ) :
    IsGosperSummable (fun k : ℕ ↦ ((k : ℝ) ^ d - β) * z ^ k * (ascPochhammer ℝ k).eval a) ↔
      β = iteratedDeriv d (fun x : ℝ ↦ Real.exp (z⁻¹ - a * x - z⁻¹ * Real.exp (-x))) 0 := by
  rw [gosperSummable_pow_sub_mul_pow_mul_ascPochhammer_iff hz ha d,
    iteratedDeriv_real_egfG_eq a z hz d]

/-- Complex analytic characterization of Gosper summability for
`((k : ℂ) ^ d - β) * z ^ k * a^{\overline{k}}`: for `z ≠ 0` and `a` not a nonpositive integer,
the sequence is Gosper summable if and only if `β` equals the `d`-th complex derivative at `0` of
`x ↦ Complex.exp (z⁻¹ - a * x - z⁻¹ * Complex.exp (-x))`. -/
theorem gosperSummable_complex_poch_iff_iteratedDeriv
    {a z β : ℂ} (hz : z ≠ 0) (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) (d : ℕ) :
    IsGosperSummable (fun k : ℕ ↦ ((k : ℂ) ^ d - β) * z ^ k * (ascPochhammer ℂ k).eval a) ↔
      β = iteratedDeriv d (fun x : ℂ ↦ Complex.exp (z⁻¹ - a * x - z⁻¹ * Complex.exp (-x))) 0 := by
  rw [gosperSummable_pow_sub_mul_pow_mul_ascPochhammer_iff hz ha d,
    iteratedDeriv_complex_egfG_eq a z hz d]

/-- Specialization of the rising-factorial numerator summability characterization to `a = 1`:
for `z ≠ 0` over a characteristic-zero field `K`, `((k : K) ^ d - β) * z ^ k * (k ! : K)` is
Gosper summable if and only if `β = (d.factorial : K) * PowerSeries.coeff d (egfG 1 z)`. -/
theorem gosperSummable_pow_sub_mul_pow_mul_factorial_iff
    {K : Type*} [Field K] [CharZero K] {z β : K} (hz : z ≠ 0) (d : ℕ) :
    IsGosperSummable (fun k : ℕ ↦ ((k : K) ^ d - β) * z ^ k * (k ! : K)) ↔
      β = (d.factorial : K) * PowerSeries.coeff d (egfG 1 z) := by
  have hiff := gosperSummable_pow_sub_mul_pow_mul_ascPochhammer_iff (K := K) (a := 1)
    (z := z) (β := β) hz (one_ne_neg_natCast (K := K)) d
  simpa using hiff

/-- Bell-number specialization at `a = 1, z = -1`: over any characteristic-zero field `K`,
`((k : K) ^ d - β) * (-1 : K) ^ k * (k ! : K)` is Gosper summable if and only if
`β = (-1 : K) ^ d * (Nat.bell (d + 1) : K)`. -/
theorem gosperSummable_alternating_bell_mul_factorial_iff
    {K : Type*} [Field K] [CharZero K] (d : ℕ) (β : K) :
    IsGosperSummable (fun k : ℕ ↦ ((k : K) ^ d - β) * (-1 : K) ^ k * (k ! : K)) ↔
      β = (-1 : K) ^ d * (Nat.bell (d + 1) : K) := by
  rw [gosperSummable_pow_sub_mul_pow_mul_factorial_iff (K := K) (neg_ne_zero.mpr one_ne_zero) d,
    factorial_mul_coeff_egfG_one_neg_one]

end PochSummability

/-! ### 4. Non-vacuity and separation witness -/

section Witnesses

/-- Unconditional non-degenerate joint witness instantiating Propositions 1, 2, and 3 over `ℚ`
at `a = 2⁻¹`, `z = 2`, and `d = 2`, together with separation witnesses at `0`. -/
theorem exists_summability_witness :
    Nontrivial ℚ ∧
      Nat.bell 2 = 2 ∧
      IsGosperSummable (fun k : ℕ ↦ ((k : ℚ) ^ 2 - 2) / (k ! : ℚ)) ∧
      ¬ IsGosperSummable (fun k : ℕ ↦ ((k : ℚ) ^ 2 - 0) / (k ! : ℚ)) ∧
      ((2 : ℕ).factorial : ℚ) * PowerSeries.coeff 2 (egfF (2⁻¹ : ℚ) 2) = 33 / 4 ∧
      IsGosperSummable
        (fun k : ℕ ↦ ((k : ℚ) ^ 2 - 33 / 4) * (2 : ℚ) ^ k / (ascPochhammer ℚ k).eval 2⁻¹) ∧
      ¬ IsGosperSummable
        (fun k : ℕ ↦ ((k : ℚ) ^ 2 - 0) * (2 : ℚ) ^ k / (ascPochhammer ℚ k).eval 2⁻¹) ∧
      ((2 : ℕ).factorial : ℚ) * PowerSeries.coeff 2 (egfG (2⁻¹ : ℚ) 2) = -1 / 2 ∧
      IsGosperSummable
        (fun k : ℕ ↦ ((k : ℚ) ^ 2 - (-1 / 2)) * (2 : ℚ) ^ k * (ascPochhammer ℚ k).eval 2⁻¹) ∧
      ¬ IsGosperSummable
        (fun k : ℕ ↦ ((k : ℚ) ^ 2 - 0) * (2 : ℚ) ^ k * (ascPochhammer ℚ k).eval 2⁻¹) := by
  have hz : (2 : ℚ) ≠ 0 := by norm_num
  have ha : ∀ m : ℕ, (2⁻¹ : ℚ) ≠ -(m : ℚ) := fun m hm ↦ by
    have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
    linarith
  have hbell2 : Nat.bell 2 = 2 := by simp
  have hF2 : ((2 : ℕ).factorial : ℚ) * PowerSeries.coeff 2 (egfF (2⁻¹ : ℚ) 2) = 33 / 4 := by
    rw [← neg_neg (((2 : ℕ).factorial : ℚ) * _), ← neg_mul,
      ← invPochConstCoeff_eq_neg_factorial_mul_coeff_egfF]
    simp [Finset.sum_range_succ]
    norm_num
  have hG2 : ((2 : ℕ).factorial : ℚ) * PowerSeries.coeff 2 (egfG (2⁻¹ : ℚ) 2) = -1 / 2 := by
    rw [← neg_neg (((2 : ℕ).factorial : ℚ) * _), ← neg_mul,
      ← pochConstCoeff_eq_neg_factorial_mul_coeff_egfG hz]
    simp [Finset.sum_range_succ]
    norm_num
  refine ⟨inferInstance, hbell2, ?_, ?_, hF2, ?_, ?_, hG2, ?_, ?_⟩
  · rw [gosperSummable_pow_sub_bell_div_factorial_iff, hbell2]
    norm_num
  · rw [gosperSummable_pow_sub_bell_div_factorial_iff, hbell2]
    norm_num
  · rw [gosperSummable_pow_sub_mul_pow_div_ascPochhammer_iff hz ha 2, hF2]
  · rw [gosperSummable_pow_sub_mul_pow_div_ascPochhammer_iff hz ha 2, hF2]
    norm_num
  · rw [gosperSummable_pow_sub_mul_pow_mul_ascPochhammer_iff hz ha 2, hG2]
  · rw [gosperSummable_pow_sub_mul_pow_mul_ascPochhammer_iff hz ha 2, hG2]
    norm_num

end Witnesses

end Papers.arxiv_2210_13520
