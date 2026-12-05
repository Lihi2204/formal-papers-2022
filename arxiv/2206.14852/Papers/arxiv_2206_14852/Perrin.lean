module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, "The Meta-C-finite
   Ansatz", arXiv:2206.14852 (v1), https://arxiv.org/abs/2206.14852. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_14852.UniformRecurrences

import PaperLib.Algebra.LinearRecurrence.Closure
import Mathlib.Algebra.Field.ZMod
import Papers.arxiv_2206_14852.Preliminaries

/-!
# Shift-Operator Telescoping Sums and Perrin Meta-Recurrences

This module formalizes the shift-operator telescoping summation method of Section 3
(`\label{sec:uniform_sums}`) — including the Fibonacci operator-telescoping derivation of
`\eqref{fib-sum}` — together with order-three uniform recurrence lemmas and the Perrin sequence
meta-recurrence, prime divisibility, and partial-sum identities from Sections 2 and 3 of Robert
Dougherty-Bliss, *"The Meta-C-finite Ansatz"* (`arXiv:2206.14852v1`). Everything is proved under
standard Lean axioms.

## Main declarations

* `eval_one_mul_eq_neg_sub_of_mem_annihilatorIdeal`,
  `eval_one_mul_sum_range_of_mem_annihilatorIdeal`, `telescoping_sum_of_mem_annihilatorIdeal`:
  shift-operator difference and telescoping partial-sum identities via division by `X - 1`.
* `X_sq_sub_X_sub_one_eq_X_sub_one_mul_X_sub_one`, `X_sq_sub_X_sub_one_divByMonic_X_sub_one`,
  `fib_eq_sub_via_telescoping`, `sum_range_succ_fib_via_telescoping`: operator factorization
  `X ^ 2 - X - 1 = (X - 1) * X - 1` and telescoping derivation of `\eqref{fib-sum}`.
* `isSolution_orderThree_iff`, `charPoly_orderThree`, `eq_of_isSolution_orderThree`,
  `uniformRecCoeff_one_orderThree_init`, `two_mul_uniformRecCoeff_two_of_order_three`,
  `uniformRecCoeff_three_of_order_three`, `eq_uniformRecCoeff_two_of_check_six`,
  `uniformRec_orderThree_add`: reusable third-order uniform recurrence and 6-term check lemmas.
* `perrin`, `perrinPaper`, `perrinCoeff`, `perrinRec`, `uniformRecCoeff_perrinRec_one`,
  `uniformRecCoeff_perrinRec_two`, `uniformRecCoeff_perrinRec_three`, `perrin_mul_add_three`,
  `perrin_mul_recurrence`, `perrinPaper_mul_recurrence`, `prime_dvd_perrin`: Perrin sequences
  (OEIS A001608, A078712), uniform recurrences, and prime divisibility `p ∣ P(p)`.
* `perrin_add_perrinCoeff_pos`, `perrin_add_perrinCoeff_ne_zero`, `sum_range_perrin_mul`,
  `sum_range_perrin`, `perrinPaper_counterexamples`, `perrin_prop2_unrepaired_counterexamples`:
  denominator positivity, repaired uniform Perrin partial sums, `m = 1` specialization, and
  statement-discrepancy witnesses.

## Source correspondence

Anchored to `main.tex`:
* Section 2 (`\label{sec:uniform_recurrences}`), Perrin example & `\eqref{perrin-rec}`:
  `perrin`, `perrinPaper`, `perrinCoeff`, `perrinRec`, `prime_dvd_perrin`, `perrin_mul_recurrence`,
  `perrinPaper_mul_recurrence`.
* Section 3 (`\label{sec:uniform_sums}`), Fibonacci telescoping (`\eqref{fib-sum}`), general
  shift-operator telescoping, and Proposition 2:
  `X_sq_sub_X_sub_one_eq_X_sub_one_mul_X_sub_one`, `fib_eq_sub_via_telescoping`,
  `sum_range_succ_fib_via_telescoping`, `telescoping_sum_of_mem_annihilatorIdeal`,
  `perrin_add_perrinCoeff_ne_zero`, `sum_range_perrin_mul`, `sum_range_perrin`.
-/

public section

namespace Papers.arxiv_2206_14852

open Finset Polynomial LinearRecurrence

/-! ### Shift-Operator Telescoping Identities and Fibonacci Summation -/

section TelescopingCommRing

variable {R : Type*} [CommRing R]

private lemma X_sub_one_mul_divByMonic_add_eval_one (p : R[X]) :
    (Polynomial.X - 1) * (p /ₘ (Polynomial.X - 1)) + Polynomial.C (p.eval 1) = p := by
  have hdiv := modByMonic_add_div p (Polynomial.X - Polynomial.C (1 : R))
  rw [modByMonic_X_sub_C_eq_C_eval, C_1] at hdiv
  simpa only [add_comm] using hdiv

/-- **Division-free operator difference identity.** Over any commutative ring `R`, if `p : R[X]`
belongs to `annihilatorIdeal a` and `B = aeval (LinearMap.funLeft R R Nat.succ) (p /ₘ (X - 1)) a`,
then `p.eval 1 * a n = -(B (n + 1) - B n)` for every `n : ℕ`. -/
theorem eval_one_mul_eq_neg_sub_of_mem_annihilatorIdeal {p : R[X]} {a : ℕ → R}
    (hp : p ∈ annihilatorIdeal a) (n : ℕ) :
    p.eval 1 * a n =
      -(aeval (LinearMap.funLeft R R Nat.succ) (p /ₘ (Polynomial.X - 1)) a (n + 1) -
        aeval (LinearMap.funLeft R R Nat.succ) (p /ₘ (Polynomial.X - 1)) a n) := by
  set S := LinearMap.funLeft R R Nat.succ
  set B : ℕ → R := aeval S (p /ₘ (Polynomial.X - 1)) a
  have hann : aeval S p a = 0 := mem_annihilatorIdeal_iff.mp hp
  rw [← X_sub_one_mul_divByMonic_add_eval_one p] at hann
  have hn := congrFun hann n
  simp only [map_add, map_mul, map_sub, map_one, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.sub_apply,
    LinearMap.smul_apply, one_apply_eq_self, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply] at hn
  change (B (n + 1) - B n) + p.eval 1 * a n = 0 at hn
  exact eq_neg_of_add_eq_zero_right hn

/-- **Division-free operator partial-sum identity.** Over any commutative ring `R`, if `p : R[X]`
belongs to `annihilatorIdeal a` and `B = aeval (LinearMap.funLeft R R Nat.succ) (p /ₘ (X - 1)) a`,
then `p.eval 1 * (∑ k ∈ Finset.range n, a k) = B 0 - B n` for every `n : ℕ`. -/
theorem eval_one_mul_sum_range_of_mem_annihilatorIdeal {p : R[X]} {a : ℕ → R}
    (hp : p ∈ annihilatorIdeal a) (n : ℕ) :
    p.eval 1 * (∑ k ∈ Finset.range n, a k) =
      aeval (LinearMap.funLeft R R Nat.succ) (p /ₘ (Polynomial.X - 1)) a 0 -
        aeval (LinearMap.funLeft R R Nat.succ) (p /ₘ (Polynomial.X - 1)) a n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, eval_one_mul_eq_neg_sub_of_mem_annihilatorIdeal hp k]
    ring

/-- Polynomial operator factorization `(X ^ 2 - X - 1 : R[X]) = (X - 1) * X - 1` of the Fibonacci
characteristic polynomial modulo `X - 1`. -/
theorem X_sq_sub_X_sub_one_eq_X_sub_one_mul_X_sub_one :
    (Polynomial.X ^ 2 - Polynomial.X - 1 : R[X]) = (Polynomial.X - 1) * Polynomial.X - 1 := by
  ring

/-- Monic quotient `(X ^ 2 - X - 1 : R[X]) /ₘ (X - 1) = X` of the Fibonacci characteristic
polynomial by `X - 1`. -/
theorem X_sq_sub_X_sub_one_divByMonic_X_sub_one :
    (Polynomial.X ^ 2 - Polynomial.X - 1 : R[X]) /ₘ (Polynomial.X - 1) = Polynomial.X := by
  have hmon : (Polynomial.X - 1 : R[X]).Monic := by simpa using monic_X_sub_C (1 : R)
  have h1 := X_sub_one_mul_divByMonic_add_eval_one (Polynomial.X ^ 2 - Polynomial.X - 1 : R[X])
  have hev : (Polynomial.X ^ 2 - Polynomial.X - 1 : R[X]).eval 1 = -1 := by simp
  rw [hev, map_neg, map_one] at h1
  have h2 : (Polynomial.X - 1 : R[X]) *
      ((Polynomial.X ^ 2 - Polynomial.X - 1) /ₘ (Polynomial.X - 1) - Polynomial.X) = 0 := by
    linear_combination h1 + X_sq_sub_X_sub_one_eq_X_sub_one_mul_X_sub_one (R := R)
  exact sub_eq_zero.mp (hmon.mul_right_eq_zero_iff.mp h2)

end TelescopingCommRing

section TelescopingField

variable {K : Type*} [Field K]

/-- **Operator telescoping summation identity over a field.** If `p : K[X]` annihilates `a : ℕ → K`
and `p.eval 1 ≠ 0`, then setting
`b n = -(aeval (LinearMap.funLeft K K Nat.succ) (p /ₘ (X - 1)) a n) / p.eval 1` yields both
`a n = b (n + 1) - b n` and `∑ k ∈ Finset.range n, a k = b n - b 0` for all `n : ℕ`. -/
theorem telescoping_sum_of_mem_annihilatorIdeal {p : K[X]} {a : ℕ → K}
    (hp : p ∈ annihilatorIdeal a) (hp1 : p.eval 1 ≠ 0) :
    let b : ℕ → K := fun n ↦
      -(aeval (LinearMap.funLeft K K Nat.succ) (p /ₘ (Polynomial.X - 1)) a n) / p.eval 1
    (∀ n : ℕ, a n = b (n + 1) - b n) ∧
      (∀ n : ℕ, ∑ k ∈ Finset.range n, a k = b n - b 0) := by
  dsimp only
  set B : ℕ → K := aeval (LinearMap.funLeft K K Nat.succ) (p /ₘ (Polynomial.X - 1)) a
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · have hstep := eval_one_mul_eq_neg_sub_of_mem_annihilatorIdeal hp n
    change p.eval 1 * a n = -(B (n + 1) - B n) at hstep
    rw [← sub_div, show -B (n + 1) - -B n = -(B (n + 1) - B n) by ring, ← hstep,
      mul_div_cancel_left₀ _ hp1]
  · have hsum := eval_one_mul_sum_range_of_mem_annihilatorIdeal hp n
    change p.eval 1 * (∑ k ∈ Finset.range n, a k) = B 0 - B n at hsum
    rw [← sub_div, show -B n - -B 0 = B 0 - B n by ring, ← hsum,
      mul_div_cancel_left₀ _ hp1]

/-- Forward-difference identity `(Nat.fib n : ℚ) = Nat.fib (n + 2) - Nat.fib (n + 1)` obtained by
applying shift-operator telescoping to the Fibonacci annihilator `X ^ 2 - X - 1`. -/
theorem fib_eq_sub_via_telescoping (n : ℕ) :
    (Nat.fib n : ℚ) = Nat.fib (n + 2) - Nat.fib (n + 1) := by
  have hp1_eq : (Polynomial.X ^ 2 - Polynomial.X - 1 : ℚ[X]).eval 1 = -1 := by simp
  obtain ⟨hdiff, _⟩ := telescoping_sum_of_mem_annihilatorIdeal
    (X_sq_sub_X_sub_one_mem_annihilatorIdeal_fib (R := ℚ)) (by rw [hp1_eq]; norm_num)
  rw [hdiff n, X_sq_sub_X_sub_one_divByMonic_X_sub_one, hp1_eq]; simp [LinearMap.funLeft_apply]

/-- **Fibonacci partial-sum identity via shift-operator telescoping.** Dividing the Fibonacci
annihilator `X ^ 2 - X - 1` by `X - 1` evaluates `∑ k ∈ Finset.range (n + 1), (Nat.fib k : ℚ)` as
`Nat.fib (n + 2) - 1`. -/
theorem sum_range_succ_fib_via_telescoping (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.fib k : ℚ) = Nat.fib (n + 2) - 1 := by
  have hp1_eq : (Polynomial.X ^ 2 - Polynomial.X - 1 : ℚ[X]).eval 1 = -1 := by simp
  obtain ⟨_, hsum⟩ := telescoping_sum_of_mem_annihilatorIdeal
    (X_sq_sub_X_sub_one_mem_annihilatorIdeal_fib (R := ℚ)) (by rw [hp1_eq]; norm_num)
  rw [hsum (n + 1), X_sq_sub_X_sub_one_divByMonic_X_sub_one, hp1_eq]
  simp [LinearMap.funLeft_apply]

end TelescopingField

/-! ### Order-Three Linear Recurrence Lemmas -/

section OrderThreeHelpers

/-- Explicit three-term recurrence characterization of `(⟨3, ![c₀, c₁, c₂]⟩ : LinearRecurrence R)`.
-/
theorem isSolution_orderThree_iff {R : Type*} [CommRing R] (c₀ c₁ c₂ : R) (u : ℕ → R) :
    (⟨3, ![c₀, c₁, c₂]⟩ : LinearRecurrence R).IsSolution u ↔
      ∀ n : ℕ, u (n + 3) = c₂ * u (n + 2) + c₁ * u (n + 1) + c₀ * u n := by
  constructor <;> intro h n
  · have hn := h n
    change u (n + 3) = ∑ i : Fin 3, ![c₀, c₁, c₂] i * u (n + i) at hn
    rw [Fin.sum_univ_three] at hn
    simp only [Fin.val_zero, add_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hn
    linear_combination hn
  · change u (n + 3) = ∑ i : Fin 3, ![c₀, c₁, c₂] i * u (n + i)
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, add_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination h n

/-- Characteristic polynomial `X ^ 3 - C c₂ * X ^ 2 - C c₁ * X - C c₀` of `⟨3, ![c₀, c₁, c₂]⟩`. -/
theorem charPoly_orderThree {R : Type*} [CommRing R] (c₀ c₁ c₂ : R) :
    (⟨3, ![c₀, c₁, c₂]⟩ : LinearRecurrence R).charPoly =
      Polynomial.X ^ 3 - Polynomial.C c₂ * Polynomial.X ^ 2 -
        Polynomial.C c₁ * Polynomial.X - Polynomial.C c₀ := by
  change Polynomial.monomial 3 1 - ∑ i : Fin 3, Polynomial.monomial (i : ℕ) (![c₀, c₁, c₂] i) = _
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ← C_mul_X_pow_eq_monomial, map_one, one_mul, pow_zero, mul_one, pow_one]
  ring

/-- Two solutions of a third-order linear recurrence coincide whenever they agree at `0, 1, 2`. -/
theorem eq_of_isSolution_orderThree {R : Type*} [CommRing R] {E : LinearRecurrence R}
    (hd : E.order = 3) {u v : ℕ → R} (hu : E.IsSolution u) (hv : E.IsSolution v)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  rw [E.eq_iff_eqOn_range_order u v hu hv]; intro n hn
  rw [hd, Finset.mem_coe, Finset.mem_range] at hn; interval_cases n <;> assumption

private lemma exists_charPoly_map_eq_prod_three {K : Type*} [Field K] {E : LinearRecurrence K}
    (hd : E.order = 3) :
    ∃ r : Fin 3 → AlgebraicClosure K,
      E.charPoly.map (algebraMap K (AlgebraicClosure K)) =
        ∏ j : Fin 3, (Polynomial.X - Polynomial.C (r j)) := by
  let L := AlgebraicClosure K
  set P : L[X] := E.charPoly.map (algebraMap K L)
  have hP_monic : P.Monic := E.charPoly_monic.map (algebraMap K L)
  have hP_deg : P.natDegree = 3 := by
    rw [E.charPoly_monic.natDegree_map,
      natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order, hd]
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hcard : Multiset.card P.roots = 3 := by rw [← hsplit.natDegree_eq_card_roots, hP_deg]
  obtain ⟨l, hl⟩ := Quotient.exists_rep P.roots
  have hl' : (l : Multiset L) = P.roots := hl
  have hlen : l.length = 3 := by simpa only [← hl', Multiset.coe_card] using hcard
  have hprod_P : P = (l.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    have hp := hsplit.eq_prod_roots_of_monic hP_monic
    rwa [← hl', Multiset.map_coe, Multiset.prod_coe] at hp
  match l, hlen, hprod_P with
  | [r₀, r₁, r₂], _, hprod_P =>
    exact ⟨![r₀, r₁, r₂], by rw [hprod_P, Fin.prod_univ_three]; simp [mul_assoc]⟩

private lemma coeff_two_and_one_prod_fin_three {R : Type*} [CommRing R] (r : Fin 3 → R) :
    (∏ j : Fin 3, (Polynomial.X - Polynomial.C (r j))).coeff 2 = -(r 0 + r 1 + r 2) ∧
      (∏ j : Fin 3, (Polynomial.X - Polynomial.C (r j))).coeff 1 =
        r 0 * r 1 + r 0 * r 2 + r 1 * r 2 := by
  have hexp : (∏ j : Fin 3, (Polynomial.X - Polynomial.C (r j))) =
      Polynomial.X ^ 3 - Polynomial.C (r 0 + r 1 + r 2) * Polynomial.X ^ 2 +
        Polynomial.C (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) * Polynomial.X -
        Polynomial.C (r 0 * r 1 * r 2) := by
    rw [Fin.prod_univ_three]; simp only [map_add, map_mul]; ring
  rw [hexp]; constructor <;>
    · simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num

private lemma algClosure_uniformRecCoeff_order_three {E : LinearRecurrence ℤ} (hd : E.order = 3) :
    ∃ r : Fin 3 → AlgebraicClosure ℚ,
      E.charPoly.map ((algebraMap ℚ (AlgebraicClosure ℚ)).comp (Int.castRingHom ℚ)) =
          ∏ j : Fin 3, (Polynomial.X - Polynomial.C (r j)) ∧
        (∀ m : ℕ, algebraMap ℚ (AlgebraicClosure ℚ) ((uniformRecCoeff E 1 m : ℤ) : ℚ) =
          r 0 ^ m + r 1 ^ m + r 2 ^ m) ∧
        (∀ m : ℕ, algebraMap ℚ (AlgebraicClosure ℚ) ((uniformRecCoeff E 2 m : ℤ) : ℚ) =
          -(r 0 ^ m * r 1 ^ m + r 0 ^ m * r 2 ^ m + r 1 ^ m * r 2 ^ m)) := by
  let EQ : LinearRecurrence ℚ := E.map (Int.castRingHom ℚ)
  have hdQ : EQ.order = 3 := by simp [EQ, hd]
  obtain ⟨r, hchar⟩ := exists_charPoly_map_eq_prod_three hdQ
  refine ⟨r, by simpa only [EQ, charPoly_map, Polynomial.map_map] using hchar, fun m ↦ ?_,
    fun m ↦ ?_⟩
  · have hc := congrArg (fun Q ↦ Q.coeff 2) (map_charPoly_decimate_eq_prod m r hchar)
    rw [coeff_map, charPoly_decimate, (coeff_two_and_one_prod_fin_three _).1] at hc
    have hu : ((uniformRecCoeff E 1 m : ℤ) : ℚ) = uniformRecCoeff EQ 1 m :=
      (uniformRecCoeff_map (Int.castRingHom ℚ) E 1 m).symm
    rw [hu, uniformRecCoeff_def, show EQ.order - 1 = 2 by omega, map_neg, hc, neg_neg]
  · have hc := congrArg (fun Q ↦ Q.coeff 1) (map_charPoly_decimate_eq_prod m r hchar)
    rw [coeff_map, charPoly_decimate, (coeff_two_and_one_prod_fin_three _).2] at hc
    have hu : ((uniformRecCoeff E 2 m : ℤ) : ℚ) = uniformRecCoeff EQ 2 m :=
      (uniformRecCoeff_map (Int.castRingHom ℚ) E 2 m).symm
    rw [hu, uniformRecCoeff_def, show EQ.order - 2 = 1 by omega, map_neg, hc]

/-- Initial values at `m = 0, 1, 2` of `uniformRecCoeff ⟨3, ![c₀, c₁, c₂]⟩ 1` over `ℤ`. -/
theorem uniformRecCoeff_one_orderThree_init (c₀ c₁ c₂ : ℤ) :
    let E : LinearRecurrence ℤ := ⟨3, ![c₀, c₁, c₂]⟩
    uniformRecCoeff E 1 0 = 3 ∧ uniformRecCoeff E 1 1 = c₂ ∧
      uniformRecCoeff E 1 2 = c₂ ^ 2 + 2 * c₁ := by
  dsimp only; set E : LinearRecurrence ℤ := ⟨3, ![c₀, c₁, c₂]⟩
  obtain ⟨r, hchar, hc₁, _⟩ := algClosure_uniformRecCoeff_order_three (E := E) rfl
  have hc2 : E.charPoly.coeff 2 = -c₂ := by
    simpa [E] using charPoly_coeff_of_lt (E := E) (Nat.lt_succ_self 2)
  have hc1 : E.charPoly.coeff 1 = -c₁ := by
    simpa [E] using charPoly_coeff_of_lt (E := E) (Nat.lt_trans Nat.one_lt_two (Nat.lt_succ_self 2))
  have hsum : r 0 + r 1 + r 2 = algebraMap ℚ (AlgebraicClosure ℚ) (c₂ : ℚ) := by
    have hc := congrArg (fun Q ↦ Q.coeff 2) hchar
    rw [coeff_map, hc2, map_neg, RingHom.comp_apply, Int.coe_castRingHom,
      (coeff_two_and_one_prod_fin_three r).1, neg_inj] at hc; exact hc.symm
  have hsym2 : r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = -algebraMap ℚ (AlgebraicClosure ℚ) (c₁ : ℚ) := by
    have hc := congrArg (fun Q ↦ Q.coeff 1) hchar
    rw [coeff_map, hc1, map_neg, RingHom.comp_apply, Int.coe_castRingHom,
      (coeff_two_and_one_prod_fin_three r).2] at hc; exact hc.symm
  have hinj {x y : ℤ}
      (h : algebraMap ℚ (AlgebraicClosure ℚ) (x : ℚ) =
        algebraMap ℚ (AlgebraicClosure ℚ) (y : ℚ)) : x = y :=
    Int.cast_injective ((algebraMap ℚ (AlgebraicClosure ℚ)).injective h)
  refine ⟨hinj (by rw [hc₁ 0]; simp; norm_num),
    hinj (by rw [hc₁ 1, pow_one, pow_one, pow_one]; exact hsum), hinj ?_⟩
  rw [hc₁ 2, Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_ofNat, map_add, map_pow, map_mul,
    map_ofNat, ← hsum]; linear_combination -2 * hsym2

/-- Newton-sum relation `2 * c₂(m) = c₁(2m) - c₁(m) ^ 2` for integer third-order recurrences. -/
theorem two_mul_uniformRecCoeff_two_of_order_three {E : LinearRecurrence ℤ}
    (hd : E.order = 3) (m : ℕ) :
    2 * uniformRecCoeff E 2 m = uniformRecCoeff E 1 (2 * m) - uniformRecCoeff E 1 m ^ 2 := by
  obtain ⟨r, _, hc₁, hc₂⟩ := algClosure_uniformRecCoeff_order_three hd
  apply Int.cast_injective (α := ℚ); apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
  rw [Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_pow,
    map_mul, map_ofNat, map_sub, map_pow, hc₂ m, hc₁ (2 * m), hc₁ m,
    mul_comm 2 m, pow_mul, pow_mul, pow_mul]; ring

/-- For any third-order linear recurrence with `charPoly.coeff 0 = -1`, `c₃(m) = 1`. -/
theorem uniformRecCoeff_three_of_order_three {R : Type*} [CommRing R]
    {E : LinearRecurrence R} (hd : E.order = 3) (hc₀ : E.charPoly.coeff 0 = -1) (m : ℕ) :
    uniformRecCoeff E 3 m = 1 := by
  have h := uniformRecCoeff_order_eq_neg_one_pow_mul_det E m
  rw [hd, hc₀] at h; norm_num at h; exact h

/-- Six-term finite-horizon uniqueness criterion identifying `uniformRecCoeff E 2` for an integer
third-order recurrence `E` with any solution `c` of a third-order recurrence `F` matching on
`m < 6`. -/
theorem eq_uniformRecCoeff_two_of_check_six {E F : LinearRecurrence ℤ}
    (hdE : E.order = 3) (hdF : F.order = 3) {c : ℕ → ℤ} (hc : F.IsSolution c)
    (hcheck : ∀ m < 6, uniformRecCoeff E 2 m = c m) :
    uniformRecCoeff E 2 = c := by
  ext m; apply Int.cast_injective (α := ℚ)
  let EQ : LinearRecurrence ℚ := E.map (Int.castRingHom ℚ)
  let FQ : LinearRecurrence ℚ := F.map (Int.castRingHom ℚ)
  have hdEQ : EQ.order = 3 := by simp [EQ, hdE]
  have hk : 2 ≤ EQ.order := by omega
  have hsol₁ := isSolution_minRecurrence (isCFinite_uniformRecCoeff EQ hk)
  have hord₁ : (minRecurrence (uniformRecCoeff EQ 2)).order ≤ 3 :=
    (minRecurrence_order_uniformRecCoeff_le EQ hk).trans (by rw [hdEQ]; decide)
  have hsol₂ : FQ.IsSolution (Int.castRingHom ℚ ∘ c) := hc.map (Int.castRingHom ℚ)
  have hord₂ : FQ.order = 3 := by simp [FQ, hdF]
  have heq : uniformRecCoeff EQ 2 = Int.castRingHom ℚ ∘ c := by
    rw [eq_iff_forall_lt_add_order hsol₁ hsol₂]; intro k hk_lt
    change uniformRecCoeff EQ 2 k = (c k : ℚ); rw [uniformRecCoeff_map]
    exact congrArg (Int.cast (R := ℚ)) (hcheck k (by omega))
  have hm := congrFun heq m; rwa [uniformRecCoeff_map] at hm

/-- Explicit four-term decimated recurrence for solutions of a third-order linear recurrence along
arithmetic multiples `(n + 3) * m`. -/
theorem uniformRec_orderThree_add {R : Type*} [CommRing R] {E : LinearRecurrence R}
    (hd : E.order = 3) {u : ℕ → R} (hu : E.IsSolution u) (m n : ℕ) :
    u ((n + 3) * m) =
      uniformRecCoeff E 1 m * u ((n + 2) * m) +
        uniformRecCoeff E 2 m * u ((n + 1) * m) +
        uniformRecCoeff E 3 m * u (n * m) := by
  have h := uniform_recurrence_of_isSolution_add hu m n
  rw [hd, show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide] at h
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton] at h
  rw [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
    show n + 3 - 3 = n by omega] at h
  simpa only [add_assoc] using h

end OrderThreeHelpers

/-! ### Perrin Numbers, Prime Divisibility, and Uniform Meta-Recurrence -/

/-- The standard Perrin sequence (OEIS A001608), defined by `perrin 0 = 3`, `perrin 1 = 0`,
`perrin 2 = 2`, and `perrin (n + 3) = perrin (n + 1) + perrin n`. -/
def perrin : ℕ → ℤ
  | 0 => 3 | 1 => 0 | 2 => 2 | n + 3 => perrin (n + 1) + perrin n

/-- Explicit pattern-matching characterization of `perrin`. -/
theorem perrin_def (n : ℕ) :
    perrin n = match n with | 0 => 3 | 1 => 0 | 2 => 2 | k + 3 => perrin (k + 1) + perrin k := by
  rcases n with _ | _ | _ | k <;> rfl

/-- Evaluation of `perrin` at `0`. -/
@[simp, grind =] theorem perrin_zero : perrin 0 = 3 := by rfl
/-- Evaluation of `perrin` at `1`. -/
@[simp, grind =] theorem perrin_one : perrin 1 = 0 := by rfl
/-- Evaluation of `perrin` at `2`. -/
@[simp, grind =] theorem perrin_two : perrin 2 = 2 := by rfl
/-- Three-step recurrence `perrin (n + 3) = perrin (n + 1) + perrin n`. -/
@[simp, grind =] theorem perrin_add_three (n : ℕ) :
    perrin (n + 3) = perrin (n + 1) + perrin n := by rfl

/-- The zero-initialized Perrin-recurrence variant with initial values `0, 0, 2` and recurrence
`perrinPaper (n + 3) = perrinPaper (n + 1) + perrinPaper n`. -/
def perrinPaper : ℕ → ℤ
  | 0 => 0 | 1 => 0 | 2 => 2 | n + 3 => perrinPaper (n + 1) + perrinPaper n

/-- Explicit pattern-matching characterization of `perrinPaper`. -/
theorem perrinPaper_def (n : ℕ) :
    perrinPaper n =
      match n with | 0 => 0 | 1 => 0 | 2 => 2 | k + 3 => perrinPaper (k + 1) + perrinPaper k := by
  rcases n with _ | _ | _ | k <;> rfl

/-- Evaluation of `perrinPaper` at `0`. -/
@[simp, grind =] theorem perrinPaper_zero : perrinPaper 0 = 0 := by rfl
/-- Evaluation of `perrinPaper` at `1`. -/
@[simp, grind =] theorem perrinPaper_one : perrinPaper 1 = 0 := by rfl
/-- Evaluation of `perrinPaper` at `2`. -/
@[simp, grind =] theorem perrinPaper_two : perrinPaper 2 = 2 := by rfl
/-- Three-step recurrence `perrinPaper (n + 3) = perrinPaper (n + 1) + perrinPaper n`. -/
@[simp, grind =] theorem perrinPaper_add_three (n : ℕ) :
    perrinPaper (n + 3) = perrinPaper (n + 1) + perrinPaper n := by rfl

/-- The companion Perrin meta-recurrence coefficient sequence (OEIS A078712), defined by
`perrinCoeff 0 = -3`, `perrinCoeff 1 = 1`, `perrinCoeff 2 = -1`, and
`perrinCoeff (m + 3) = -perrinCoeff (m + 2) + perrinCoeff m`. -/
def perrinCoeff : ℕ → ℤ
  | 0 => -3 | 1 => 1 | 2 => -1 | m + 3 => -perrinCoeff (m + 2) + perrinCoeff m

/-- Explicit pattern-matching characterization of `perrinCoeff`. -/
theorem perrinCoeff_def (m : ℕ) :
    perrinCoeff m =
      match m with | 0 => -3 | 1 => 1 | 2 => -1 | k + 3 => -perrinCoeff (k + 2) + perrinCoeff k :=
  by rcases m with _ | _ | _ | k <;> rfl

/-- Evaluation of `perrinCoeff` at `0`. -/
@[simp, grind =] theorem perrinCoeff_zero : perrinCoeff 0 = -3 := by rfl
/-- Evaluation of `perrinCoeff` at `1`. -/
@[simp, grind =] theorem perrinCoeff_one : perrinCoeff 1 = 1 := by rfl
/-- Evaluation of `perrinCoeff` at `2`. -/
@[simp, grind =] theorem perrinCoeff_two : perrinCoeff 2 = -1 := by rfl
/-- Three-step recurrence `perrinCoeff (m + 3) = -perrinCoeff (m + 2) + perrinCoeff m`. -/
@[simp, grind =] theorem perrinCoeff_add_three (m : ℕ) :
    perrinCoeff (m + 3) = -perrinCoeff (m + 2) + perrinCoeff m := by rfl

/-- The third-order Perrin linear recurrence `u(n + 3) = u(n + 1) + u(n)` over `ℤ`. -/
def perrinRec : LinearRecurrence ℤ := ⟨3, ![1, 1, 0]⟩
/-- Defining equation for `perrinRec`. -/
theorem perrinRec_def : perrinRec = ⟨3, ![1, 1, 0]⟩ := by rfl
/-- The Perrin linear recurrence has order `3`. -/
@[simp, grind =] theorem perrinRec_order : perrinRec.order = 3 := by rfl

/-- The characteristic polynomial of `perrinRec` is `X ^ 3 - X - 1`. -/
theorem charPoly_perrinRec : perrinRec.charPoly = Polynomial.X ^ 3 - Polynomial.X - 1 := by
  rw [perrinRec_def, charPoly_orderThree]
  simp only [map_zero, zero_mul, sub_zero, map_one, one_mul]

/-- The standard Perrin sequence `perrin` solves `perrinRec`. -/
theorem isSolution_perrin : perrinRec.IsSolution perrin := by
  rw [perrinRec_def, isSolution_orderThree_iff]; intro n; rw [perrin_add_three]; ring

/-- The zero-initialized sequence `perrinPaper` solves `perrinRec`. -/
theorem isSolution_perrinPaper : perrinRec.IsSolution perrinPaper := by
  rw [perrinRec_def, isSolution_orderThree_iff]; intro n; rw [perrinPaper_add_three]; ring

/-- The first uniform recurrence coefficient of `perrinRec` equals `perrin m` for every `m : ℕ`. -/
@[simp, grind =]
theorem uniformRecCoeff_perrinRec_one (m : ℕ) : uniformRecCoeff perrinRec 1 m = perrin m := by
  have hd : 0 < perrinRec.order := by rw [perrinRec_order]; decide
  obtain ⟨h0, h1, h2⟩ := uniformRecCoeff_one_orderThree_init 1 1 0
  rw [← perrinRec_def] at h0 h1 h2
  exact congrFun (eq_of_isSolution_orderThree perrinRec_order (isSolution_uniformRecCoeff_one hd)
    isSolution_perrin h0 h1 (by simpa using h2)) m

/-- The second uniform recurrence coefficient of `perrinRec` equals `perrinCoeff m` (OEIS A078712)
for every `m : ℕ`. -/
@[simp, grind =]
theorem uniformRecCoeff_perrinRec_two (m : ℕ) :
    uniformRecCoeff perrinRec 2 m = perrinCoeff m := by
  have hF_sol : (⟨3, ![1, 0, -1]⟩ : LinearRecurrence ℤ).IsSolution perrinCoeff := by
    rw [isSolution_orderThree_iff]; intro k; rw [perrinCoeff_add_three]; ring
  refine congrFun
    (eq_uniformRecCoeff_two_of_check_six perrinRec_order rfl hF_sol fun k hk ↦ ?_) m
  have hnewton := two_mul_uniformRecCoeff_two_of_order_three perrinRec_order k
  rw [uniformRecCoeff_perrinRec_one, uniformRecCoeff_perrinRec_one] at hnewton
  have hval : perrin (2 * k) - perrin k ^ 2 = 2 * perrinCoeff k := by interval_cases k <;> decide
  omega

/-- The third uniform recurrence coefficient of `perrinRec` is identically `1`. -/
@[simp, grind =]
theorem uniformRecCoeff_perrinRec_three (m : ℕ) : uniformRecCoeff perrinRec 3 m = 1 :=
  uniformRecCoeff_three_of_order_three perrinRec_order (by rw [charPoly_perrinRec]; simp) m

/-- Shifted uniform Perrin meta-recurrence: for all `m, n : ℕ`,
`perrin (m * (n + 3)) = perrin m * perrin (m * (n + 2)) + perrinCoeff m * perrin (m * (n + 1)) +
perrin (m * n)`. -/
theorem perrin_mul_add_three (m n : ℕ) :
    perrin (m * (n + 3)) =
      perrin m * perrin (m * (n + 2)) + perrinCoeff m * perrin (m * (n + 1)) +
        perrin (m * n) := by
  simpa only [uniformRecCoeff_perrinRec_one, uniformRecCoeff_perrinRec_two,
    uniformRecCoeff_perrinRec_three, one_mul, mul_comm _ m] using
    uniformRec_orderThree_add perrinRec_order isSolution_perrin m n

/-- **Uniform Perrin meta-recurrence.** For every stride `m : ℕ` and index `3 ≤ n`,
`perrin (m * n) = perrin m * perrin (m * (n - 1)) + perrinCoeff m * perrin (m * (n - 2)) +
perrin (m * (n - 3))`. -/
theorem perrin_mul_recurrence (m : ℕ) {n : ℕ} (hn : 3 ≤ n) :
    perrin (m * n) =
      perrin m * perrin (m * (n - 1)) + perrinCoeff m * perrin (m * (n - 2)) +
        perrin (m * (n - 3)) := by
  have h := perrin_mul_add_three m (n - 3)
  rwa [show n - 3 + 3 = n by omega, show n - 3 + 2 = n - 1 by omega,
    show n - 3 + 1 = n - 2 by omega] at h

/-- The zero-initialized sequence `perrinPaper` also satisfies the uniform recurrence driven by
`perrin m` and `perrinCoeff m` for every stride `m : ℕ` and `3 ≤ n`. -/
theorem perrinPaper_mul_recurrence (m : ℕ) {n : ℕ} (hn : 3 ≤ n) :
    perrinPaper (m * n) =
      perrin m * perrinPaper (m * (n - 1)) + perrinCoeff m * perrinPaper (m * (n - 2)) +
        perrinPaper (m * (n - 3)) := by
  have h := uniformRec_orderThree_add perrinRec_order isSolution_perrinPaper m (n - 3)
  rw [show n - 3 + 3 = n by omega, show n - 3 + 2 = n - 1 by omega,
    show n - 3 + 1 = n - 2 by omega] at h
  simpa only [uniformRecCoeff_perrinRec_one, uniformRecCoeff_perrinRec_two,
    uniformRecCoeff_perrinRec_three, one_mul, mul_comm _ m] using h

/-- **Prime divisibility for Perrin numbers.** Every prime `p` divides `perrin p`. -/
theorem prime_dvd_perrin {p : ℕ} (hp : Nat.Prime p) : (p : ℤ) ∣ perrin p := by
  have : Fact p.Prime := ⟨hp⟩
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have : CharP (AlgebraicClosure (ZMod p)) p :=
    (Algebra.charP_iff (ZMod p) (AlgebraicClosure (ZMod p)) p).mp (ZMod.charP p)
  let E : LinearRecurrence (ZMod p) := perrinRec.map (Int.castRingHom (ZMod p))
  have hd : E.order = 3 := by simp [E]
  have hsub1 : E.order - 1 = 2 := by omega
  obtain ⟨r, hchar⟩ := exists_charPoly_map_eq_prod_three hd
  have hcoeff2_zero : (E.charPoly.map ι).coeff 2 = 0 := by
    rw [coeff_map, charPoly_map, coeff_map, charPoly_perrinRec]
    simp only [coeff_sub, coeff_X_pow, coeff_X, coeff_one]; norm_num
  have hsum_zero : r 0 + r 1 + r 2 = 0 := by
    have hc := hchar ▸ hcoeff2_zero
    rwa [(coeff_two_and_one_prod_fin_three r).1, neg_eq_zero] at hc
  have hdec := map_charPoly_decimate_eq_prod p r hchar
  have hpow_sum : r 0 ^ p + r 1 ^ p + r 2 ^ p = 0 := by
    rw [← add_pow_char, ← add_pow_char, hsum_zero, zero_pow hp.ne_zero]
  have htraceL : ι (uniformRecCoeff E 1 p) = 0 := by
    have hc := congrArg (fun Q : (AlgebraicClosure (ZMod p))[X] ↦ Q.coeff 2) hdec
    rw [coeff_map, charPoly_decimate, (coeff_two_and_one_prod_fin_three _).1, hpow_sum,
      neg_zero] at hc
    rw [uniformRecCoeff_def, hsub1, map_neg, hc, neg_zero]
  have htraceK : uniformRecCoeff E 1 p = 0 := ι.injective (htraceL.trans (map_zero ι).symm)
  have hcast : ((perrin p : ℤ) : ZMod p) = 0 := by
    rw [← uniformRecCoeff_perrinRec_one p]
    exact (uniformRecCoeff_map (Int.castRingHom (ZMod p)) perrinRec 1 p).symm.trans htraceK
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (perrin p) p).mp hcast

/-! ### Perrin Denominator Nonvanishing, Repaired Partial Sum, and Counterexamples -/

private lemma perrin_nonneg : ∀ m : ℕ, 0 ≤ perrin m
  | 0 | 1 | 2 => by decide
  | m + 3 => by have h1 := perrin_nonneg (m + 1); have h0 := perrin_nonneg m; simp; omega

private lemma perrin_add_five (m : ℕ) :
    perrin (m + 5) = perrin (m + 2) + perrin (m + 1) + perrin m := by
  rw [show m + 5 = (m + 2) + 3 by omega, perrin_add_three, perrin_add_three]; ring

private lemma perrinCoeff_add_five (m : ℕ) :
    perrinCoeff (m + 5) = perrinCoeff m - perrinCoeff (m + 1) := by
  rw [show m + 5 = (m + 2) + 3 by omega, perrinCoeff_add_three,
    show m + 2 + 2 = (m + 1) + 3 by omega, perrinCoeff_add_three,
    show m + 1 + 2 = m + 3 by omega, perrinCoeff_add_three]; ring

private lemma perrin_pm_perrinCoeff_pos_of_five_le :
    ∀ m : ℕ, 5 ≤ m → 1 ≤ perrin m + perrinCoeff m ∧ 1 ≤ perrin m - perrinCoeff m := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm; by_cases hlt : m < 10
    · interval_cases m <;> decide
    · obtain ⟨hA0, hB0⟩ := ih (m - 5) (by omega) (by omega)
      obtain ⟨hA1, hB1⟩ := ih (m - 4) (by omega) (by omega)
      have hP2 := perrin_nonneg (m - 3)
      have hp5 := perrin_add_five (m - 5); have hc5 := perrinCoeff_add_five (m - 5)
      rw [show m - 5 + 5 = m by omega, show m - 5 + 2 = m - 3 by omega,
        show m - 5 + 1 = m - 4 by omega] at hp5
      rw [show m - 5 + 5 = m by omega, show m - 5 + 1 = m - 4 by omega] at hc5; omega

/-- For every positive stride `1 ≤ m`, `1 ≤ perrin m + perrinCoeff m`. -/
theorem perrin_add_perrinCoeff_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ perrin m + perrinCoeff m := by
  by_cases hlt : m < 5
  · interval_cases m <;> decide
  · exact (perrin_pm_perrinCoeff_pos_of_five_le m (by omega)).1

/-- For every positive stride `1 ≤ m`, `(perrin m : ℚ) + perrinCoeff m ≠ 0`. -/
theorem perrin_add_perrinCoeff_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    (perrin m : ℚ) + perrinCoeff m ≠ 0 := by
  have hpos : (1 : ℚ) ≤ (perrin m : ℚ) + perrinCoeff m := by
    exact_mod_cast perrin_add_perrinCoeff_pos hm
  linarith

/-- **Repaired uniform Perrin summation identity.** For every positive stride `1 ≤ m` and `n : ℕ`,
`∑ k ∈ Finset.range n, perrin (m * k) = ((perrin (m * n) - 3) * (1 - perrin m - perrinCoeff m) +
perrin (m * (n + 1)) * (1 - perrin m) + perrin (m * (n + 2)) - (perrin m * (1 - perrin m) +
perrin (2 * m))) / (perrin m + perrinCoeff m)`. -/
theorem sum_range_perrin_mul {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ k ∈ Finset.range n, (perrin (m * k) : ℚ) =
      (((perrin (m * n) : ℚ) - 3) * (1 - perrin m - perrinCoeff m) +
          perrin (m * (n + 1)) * (1 - perrin m) + perrin (m * (n + 2)) -
          (perrin m * (1 - perrin m) + perrin (2 * m))) /
        (perrin m + perrinCoeff m) := by
  let a : ℕ → ℚ := fun k ↦ (perrin (m * k) : ℚ)
  let p : ℚ[X] := Polynomial.X ^ 3 - Polynomial.C (perrin m : ℚ) * Polynomial.X ^ 2 -
    Polynomial.C (perrinCoeff m : ℚ) * Polynomial.X - 1
  let q₀ : ℚ[X] := Polynomial.X ^ 2 + Polynomial.C (1 - (perrin m : ℚ)) * Polynomial.X +
    Polynomial.C (1 - (perrin m : ℚ) - perrinCoeff m)
  have hp_mem : p ∈ annihilatorIdeal a := by
    rw [mem_annihilatorIdeal_iff]; ext k
    simp only [p, a, map_sub, map_pow, map_mul, map_one, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.sub_apply,
      LinearMap.smul_apply, one_apply_eq_self, funLeft_succ_pow_apply, LinearMap.funLeft_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hrec := congrArg (Int.cast (R := ℚ)) (perrin_mul_add_three m k)
    push_cast at hrec; rw [show Nat.succ k = k + 1 from rfl, hrec]; ring
  have hp1_eq : p.eval 1 = -((perrin m : ℚ) + perrinCoeff m) := by
    simp only [p, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one]; ring
  have hp1 : p.eval 1 ≠ 0 := hp1_eq ▸ neg_ne_zero.mpr (perrin_add_perrinCoeff_ne_zero hm)
  have hdiv_eq : p /ₘ (Polynomial.X - 1) = q₀ := by
    have hmon : (Polynomial.X - 1 : ℚ[X]).Monic := by simpa using monic_X_sub_C (1 : ℚ)
    apply mul_left_cancel₀ hmon.ne_zero
    have h1 := X_sub_one_mul_divByMonic_add_eval_one p
    have h2 : (Polynomial.X - 1) * q₀ + Polynomial.C (p.eval 1) = p := by
      rw [hp1_eq]; simp only [p, q₀, map_neg, map_add, map_sub, map_one]; ring
    exact add_right_cancel (h1.trans h2.symm)
  obtain ⟨_, hsum⟩ := telescoping_sum_of_mem_annihilatorIdeal hp_mem hp1
  rw [hsum n, hdiv_eq, hp1_eq]; dsimp only
  have hB (k : ℕ) : aeval (LinearMap.funLeft ℚ ℚ Nat.succ) q₀ a k =
      (perrin (m * (k + 2)) : ℚ) + (1 - perrin m) * perrin (m * (k + 1)) +
        (1 - perrin m - perrinCoeff m) * perrin (m * k) := by
    simp only [q₀, a, map_add, map_mul, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.add_apply,
      LinearMap.smul_apply, one_apply_eq_self, funLeft_succ_pow_apply, LinearMap.funLeft_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hB n, hB 0, show (perrin (m * 0) : ℚ) = 3 by simp, zero_add, zero_add, mul_one,
    mul_comm m 2]
  have hden := perrin_add_perrinCoeff_ne_zero hm
  field_simp [hden]; ring

/-- Unit-stride (`m = 1`) specialization of `sum_range_perrin_mul`, matching the `m = 1`
constant `P(1)(1 - P(1)) + P(2) = 2`. -/
theorem sum_range_perrin (n : ℕ) :
    ∑ k ∈ Finset.range n, (perrin k : ℚ) =
      (((perrin n : ℚ) - 3) * (1 - perrin 1 - perrinCoeff 1) +
          perrin (n + 1) * (1 - perrin 1) + perrin (n + 2) - 2) /
        (perrin 1 + perrinCoeff 1) := by
  have h := sum_range_perrin_mul (le_refl 1) n
  have hp2 : (perrin (2 * 1) : ℚ) = 2 := by decide
  have hp1 : (perrin 1 : ℚ) = 0 := by decide
  simp only [one_mul] at h; rw [h, hp1, hp2]; ring

/-- Counterexamples for the zero-initialized sequence `perrinPaper`: the prime `5` does not divide
`perrinPaper 5 = 2`, and substituting `perrinPaper` into all occurrences of `P` in the Perrin
meta-recurrence fails at `m = 3, n = 3`. -/
theorem perrinPaper_counterexamples :
    (Nat.Prime 5 ∧ ¬ ((5 : ℤ) ∣ perrinPaper 5)) ∧
      perrinPaper (3 * 3) ≠
        perrinPaper 3 * perrinPaper (3 * (3 - 1)) +
          perrinCoeff 3 * perrinPaper (3 * (3 - 2)) + perrinPaper (3 * (3 - 3)) :=
  ⟨⟨by decide, by decide⟩, by decide⟩

/-- Counterexamples on the standard Perrin sequence `perrin` (`P(0) = 3`) at positive `m, n ≥ 1`
refuting the `k`-independent partial sum (`m = 1, n = 2`), the unscaled `P(n)` numerator terms
(`m = 2, n = 1`), and the unscaled `- 2` constant (`m = 3, n = 1`). -/
theorem perrin_prop2_unrepaired_counterexamples :
    (∑ _k ∈ Finset.range 2, (perrin (1 * 2) : ℚ) ≠
        (((perrin 2 : ℚ) - 3) * (1 - perrin 1 - perrinCoeff 1) +
          perrin (2 + 1) * (1 - perrin 1) + perrin (2 + 2) - 2) / (perrin 1 + perrinCoeff 1)) ∧
      (∑ k ∈ Finset.range 1, (perrin (2 * k) : ℚ) ≠
        (((perrin 1 : ℚ) - 3) * (1 - perrin 2 - perrinCoeff 2) +
          perrin (1 + 1) * (1 - perrin 2) + perrin (1 + 2) - 2) / (perrin 2 + perrinCoeff 2)) ∧
      (∑ k ∈ Finset.range 1, (perrin (3 * k) : ℚ) ≠
        (((perrin (3 * 1) : ℚ) - 3) * (1 - perrin 3 - perrinCoeff 3) +
          perrin (3 * (1 + 1)) * (1 - perrin 3) + perrin (3 * (1 + 2)) - 2) /
          (perrin 3 + perrinCoeff 3)) := by
  have hp : perrin 0 = 3 ∧ perrin 1 = 0 ∧ perrin 2 = 2 ∧ perrin 3 = 3 ∧ perrin 4 = 2 ∧
      perrin 6 = 5 ∧ perrin 9 = 12 := by decide
  have hc : perrinCoeff 1 = 1 ∧ perrinCoeff 2 = -1 ∧ perrinCoeff 3 = -2 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hc.1]
  · rw [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hc.2.1]
  · rw [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [hp.1, hp.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2, hc.2.2]

end Papers.arxiv_2206_14852
