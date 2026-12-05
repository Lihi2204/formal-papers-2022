module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2211_04858.HypergeometricODE
public import Papers.arxiv_2211_04858.RecurrenceCoeffs
public import Papers.arxiv_2211_04858.TypeII

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Type II Multiple Orthogonal Polynomials: Hypergeometric Series, ODE, and Recurrence Relations

Formalizes Sections 3.2 and 3.3 of Walter Van Assche and Thomas Wolfs, *"Multiple orthogonal
polynomials associated with the exponential integral"* (`arXiv:2211.04858`):

1. **Hypergeometric `${}_2F_2$` representation & third-order ODE (`\eqref{II_2F2}`,
   `\eqref{II_diff_eq}`)**: derives the terminating `${}_2F_2$` evaluation and the third-order
   differential equation (in `diffOp2F2Pos`, explicit derivative, and polynomial forms).
2. **Connection formula & nearest-neighbor recurrence relations (`\label{NNRR_II_CF}`,
   `\eqref{NNRR_II_1}`–`\eqref{NNRR_II_2}`)**: proves the repaired connection formula with the
   missing `(n + m + 1)` numerator factor, exhibits a concrete counterexample to the literal
   formula under all standing assumptions, and proves both nearest-neighbor recurrence relations.

## Main declarations

* `typeIIPoly_eq_2F2`, `typeIIPoly_eq_hgSeries`, `typeIIPoly_diff_eq`, `typeIIPoly_poly_diff_eq`,
  `isTypeIIMOP_diff_eq`.
* `typeIIMonicPoly_connection`, `typeIIMonicPoly_connection_literal_counterexample`,
  `typeIIMonicPoly_nnrr_first`, `typeIIMonicPoly_nnrr_second`.

## Source correspondence

* `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
  - Section 3.2, Theorem `\eqref{II_2F2}` (lines 514–524): `typeIIPoly_eq_2F2`,
    `typeIIPoly_eq_hgSeries`.
  - Section 3.2, Proposition `\eqref{II_diff_eq}` (lines 531–543): `typeIIPoly_diff_eq`,
    `typeIIPoly_poly_diff_eq`, `isTypeIIMOP_diff_eq`.
  - Section 3.3, Lemma `\label{NNRR_II_CF}` & `\eqref{NNRR_II_1}`–`\eqref{NNRR_II_2}`
    (lines 550–566): `typeIIMonicPoly_connection`,
    `typeIIMonicPoly_connection_literal_counterexample`, `typeIIMonicPoly_nnrr_first`,
    `typeIIMonicPoly_nnrr_second`.

## Formalization notes

* In Section 3.3, Lemma `\label{NNRR_II_CF}` (line 557 of `MOP_ExpInt_Rev.tex`), the displayed
  connection formula omits the numerator factor `(n + m + 1)`. The repaired identity is proved in
  `typeIIMonicPoly_connection`, and the literal line 557 statement is refuted at
  `α = 0, ν = 0, n = 1, m = 0, x = 0` in `typeIIMonicPoly_connection_literal_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Finset Polynomial Set
open scoped Nat

/-! ### 1. Hypergeometric `${}_2F_2$` Representation and Third-Order ODE (Section 3.2) -/

section HypergeometricAndODE

private lemma ascPochhammer_eval_pos_of_pos {r : ℝ} (hr : 0 < r) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma iteratedDeriv_poly_eval (P : ℝ[X]) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ P.eval t) x = (Nat.iterate Polynomial.derivative k P).eval x := by
  induction k generalizing P x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hfun : iteratedDeriv k (fun s : ℝ ↦ P.eval s) =
        fun t : ℝ ↦ (Nat.iterate Polynomial.derivative k P).eval t := funext fun t ↦ ih P t
    rw [hfun, ((Nat.iterate Polynomial.derivative k P).hasDerivAt x).deriv]

/-- **Hypergeometric `${}_2F_2$` representation (`\eqref{II_2F2}`)**: for `-1 < α`, `-1 < α + ν`,
and all `x : ℝ`,
`P_{n,m}(x) = ((α+1)_{n+m} (α+ν+1)_m / (n+m)!) * {}_2F_2(-n-m, m+α+ν+1; α+1, α+ν+1; x)`. -/
theorem typeIIPoly_eq_2F2 {α ν : ℝ} {n m : ℕ}
    (hα : -1 < α) (hαν : -1 < α + ν) (x : ℝ) :
    (typeIIPoly α ν n m).eval x =
      (ascPochhammer ℝ (n + m)).eval (α + 1) * (ascPochhammer ℝ m).eval (α + ν + 1) /
        ((n + m)! : ℝ) *
        Hypergeometric.terminatingGeneralized (n + m)
          ![-((n + m : ℕ) : ℝ), (m : ℝ) + α + ν + 1] ![α + 1, α + ν + 1] x := by
  let Q : ℝ[X] := C ((ascPochhammer ℝ (n + m)).eval (α + 1) *
      (ascPochhammer ℝ m).eval (α + ν + 1) / ((n + m)! : ℝ)) *
    hgPoly (n + m) ![-((n + m : ℕ) : ℝ), (m : ℝ) + α + ν + 1] ![α + 1, α + ν + 1]
  suffices hpoly : typeIIPoly α ν n m = Q by
    rw [hpoly, eval_mul, eval_C, eval_hgPoly_eq_terminatingGeneralized]
  refine sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot (typeIIPoly α ν n m - Q)
    ((Set.Ioi_infinite (0 : ℝ)).mono fun t ht ↦ ?_))
  have ht : 0 < t := ht
  change (typeIIPoly α ν n m - Q).IsRoot t
  rw [IsRoot.def, eval_sub, sub_eq_zero, eval_typeIIPoly_eq_iteratedDeriv α ν n m ht]
  have hfun : (fun s : ℝ ↦ s ^ ((m : ℝ) + α + ν) * (genLaguerre ℝ α (n + m)).eval s) =
      fun s : ℝ ↦ ((ascPochhammer ℝ (n + m)).eval (α + 1) / ((n + m)! : ℝ)) *
        (s ^ ((m : ℝ) + α + ν) *
          Hypergeometric.terminatingGeneralized (n + m) ![-((n + m : ℕ) : ℝ)] ![α + 1] s) :=
    funext fun s ↦ by
      rw [genLaguerre_eq_1F1 α (n + m) (fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) s]
      push_cast; ring
  rw [hfun, iteratedDeriv_const_mul_field,
    iteratedDeriv_rpow_mul_terminatingGeneralized (n + m) ((m : ℝ) + α + ν) m
      ![-((n + m : ℕ) : ℝ)] ![α + 1]
      (fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) ht]
  have hrpow : t ^ (-(α + ν)) * t ^ ((m : ℝ) + α + ν - (m : ℝ)) = 1 := by
    rw [← Real.rpow_add ht, show -(α + ν) + ((m : ℝ) + α + ν - (m : ℝ)) = 0 by ring,
      Real.rpow_zero]
  have hcons_a : (Fin.cons ((m : ℝ) + α + ν + 1) ![-((n + m : ℕ) : ℝ)] : Fin 2 → ℝ) =
      ![-((n + m : ℕ) : ℝ), (m : ℝ) + α + ν + 1] ∘ Equiv.swap 0 1 := by
    funext i; fin_cases i <;> simp [Nat.cast_add]
  have hcons_b : (Fin.cons ((m : ℝ) + α + ν + 1 - (m : ℝ)) ![α + 1] : Fin 2 → ℝ) =
      ![α + 1, α + ν + 1] ∘ Equiv.swap 0 1 := by
    funext j; fin_cases j <;> simp; ring
  rw [show (m : ℝ) + α + ν - (m : ℝ) + 1 = α + ν + 1 by ring, hcons_a, hcons_b,
    Hypergeometric.terminatingGeneralized_comp_perm_upper,
    Hypergeometric.terminatingGeneralized_comp_perm_lower]
  rw [show Q.eval t = (ascPochhammer ℝ (n + m)).eval (α + 1) *
      (ascPochhammer ℝ m).eval (α + ν + 1) / ((n + m)! : ℝ) *
      Hypergeometric.terminatingGeneralized (n + m)
        ![-((n + m : ℕ) : ℝ), (m : ℝ) + α + ν + 1] ![α + 1, α + ν + 1] t by
      simp [Q, eval_hgPoly_eq_terminatingGeneralized]]
  linear_combination ((ascPochhammer ℝ (n + m)).eval (α + 1) / ((n + m)! : ℝ) *
    (ascPochhammer ℝ m).eval (α + ν + 1) *
    Hypergeometric.terminatingGeneralized (n + m)
      ![-((n + m : ℕ) : ℝ), (m : ℝ) + α + ν + 1] ![α + 1, α + ν + 1] t) * hrpow

/-- **Hypergeometric `hgSeries` representation** of `typeIIPoly α ν n m`:
for `-1 < α`, `-1 < α + ν`, and all `x : ℝ`,
`P_{n,m}(x) = ((α+1)_{n+m} (α+ν+1)_m / (n+m)!) * hgSeries ![-(n+m), m+α+ν+1] ![α+1, α+ν+1] x`. -/
theorem typeIIPoly_eq_hgSeries {α ν : ℝ} {n m : ℕ}
    (hα : -1 < α) (hαν : -1 < α + ν) (x : ℝ) :
    (typeIIPoly α ν n m).eval x =
      (ascPochhammer ℝ (n + m)).eval (α + 1) * (ascPochhammer ℝ m).eval (α + ν + 1) /
        ((n + m)! : ℝ) *
        hgSeries ![-((n + m : ℕ) : ℝ), (m : ℝ) + α + ν + 1] ![α + 1, α + ν + 1] x := by
  rw [typeIIPoly_eq_2F2 hα hαν x,
    hgSeries_eq_terminatingGeneralized (i₀ := 0) (m := n + m) ![α + 1, α + ν + 1] x rfl]

/-- **Third-order differential equation (`\eqref{II_diff_eq}`)** for `typeIIPoly α ν n m`:
when `-1 < α` and `-1 < α + ν`, `y = fun t ↦ (typeIIPoly α ν n m).eval t` satisfies both
`diffOp2F2Pos (-n-m) (m+α+ν+1) (α+1) (α+ν+1) y x = 0` and the explicit third-order ODE. -/
theorem typeIIPoly_diff_eq {α ν : ℝ} {n m : ℕ}
    (hα : -1 < α) (hαν : -1 < α + ν) (x : ℝ) :
    diffOp2F2Pos (-((n + m : ℕ) : ℝ)) ((m : ℝ) + α + ν + 1) (α + 1) (α + ν + 1)
        (fun t : ℝ ↦ (typeIIPoly α ν n m).eval t) x = 0 ∧
      x ^ 2 * iteratedDeriv 3 (fun t : ℝ ↦ (typeIIPoly α ν n m).eval t) x +
        x * (2 * α + ν + 3 - x) * iteratedDeriv 2 (fun t : ℝ ↦ (typeIIPoly α ν n m).eval t) x +
        ((α + 1) * (α + ν + 1) + x * ((n : ℝ) - α - ν - 2)) *
          deriv (fun t : ℝ ↦ (typeIIPoly α ν n m).eval t) x +
        ((n + m : ℕ) : ℝ) * ((m : ℝ) + α + ν + 1) * (typeIIPoly α ν n m).eval x = 0 := by
  let c : ℝ := (ascPochhammer ℝ (n + m)).eval (α + 1) *
      (ascPochhammer ℝ m).eval (α + ν + 1) / ((n + m)! : ℝ)
  let f : ℝ → ℝ := hgSeries ![-((n + m : ℕ) : ℝ), (m : ℝ) + α + ν + 1] ![α + 1, α + ν + 1]
  have hy : (fun t : ℝ ↦ (typeIIPoly α ν n m).eval t) = fun t ↦ c * f t :=
    funext fun t ↦ typeIIPoly_eq_hgSeries hα hαν t
  have hode_f := diffOp2F2Pos_hgSeries (-((n + m : ℕ) : ℝ)) ((m : ℝ) + α + ν + 1)
    (α + 1) (α + ν + 1) (fun k ↦ ⟨fun h ↦ by linarith [Nat.cast_nonneg (α := ℝ) k],
      fun h ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]⟩) x
  have hop : diffOp2F2Pos (-((n + m : ℕ) : ℝ)) ((m : ℝ) + α + ν + 1) (α + 1) (α + ν + 1)
      (fun t : ℝ ↦ (typeIIPoly α ν n m).eval t) x = 0 := by
    rw [hy, diffOp2F2Pos_def, deriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field]
    rw [diffOp2F2Pos_def] at hode_f; linear_combination c * hode_f
  refine ⟨hop, Eq.trans ?_ hop⟩
  rw [diffOp2F2Pos_def]; push_cast; ring

/-- Polynomial form in `ℝ[X]` of the third-order ODE (`\eqref{II_diff_eq}`) for
`typeIIPoly α ν n m`. -/
theorem typeIIPoly_poly_diff_eq {α ν : ℝ} {n m : ℕ}
    (hα : -1 < α) (hαν : -1 < α + ν) :
    X ^ 2 * (typeIIPoly α ν n m).derivative.derivative.derivative +
      X * (C (2 * α + ν + 3) - X) * (typeIIPoly α ν n m).derivative.derivative +
      (C ((α + 1) * (α + ν + 1)) + X * C ((n : ℝ) - α - ν - 2)) *
        (typeIIPoly α ν n m).derivative +
      C (((n + m : ℕ) : ℝ) * ((m : ℝ) + α + ν + 1)) * typeIIPoly α ν n m = 0 := by
  let P := typeIIPoly α ν n m
  refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Ioi_infinite (0 : ℝ)).mono fun x _ ↦ ?_)
  have hode := (typeIIPoly_diff_eq (n := n) (m := m) hα hαν x).2
  rw [← iteratedDeriv_one, iteratedDeriv_poly_eval P 1, iteratedDeriv_poly_eval P 2,
    iteratedDeriv_poly_eval P 3] at hode
  simp only [IsRoot.def, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C]
  exact hode

/-- Third-order differential equation (`\eqref{II_diff_eq}`) for any `P` satisfying
`IsTypeIIMOP α ν n m P` when `m ≤ n + 1`, `-1 < α`, `-1 < α + ν`, and `ν ∉ ℤ_{≤ -1}`. -/
theorem isTypeIIMOP_diff_eq {α ν : ℝ} {n m : ℕ} {P : ℝ[X]}
    (hmn : m ≤ n + 1) (hα : -1 < α) (hαν : -1 < α + ν)
    (hν : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℝ)) (hP : IsTypeIIMOP α ν n m P) (x : ℝ) :
    x ^ 2 * iteratedDeriv 3 (fun t : ℝ ↦ P.eval t) x +
      x * (2 * α + ν + 3 - x) * iteratedDeriv 2 (fun t : ℝ ↦ P.eval t) x +
      ((α + 1) * (α + ν + 1) + x * ((n : ℝ) - α - ν - 2)) *
        deriv (fun t : ℝ ↦ P.eval t) x +
      ((n + m : ℕ) : ℝ) * ((m : ℝ) + α + ν + 1) * P.eval x = 0 := by
  obtain ⟨c, hc⟩ := eq_const_mul_typeIIPoly_of_isTypeIIMOP hmn hα hαν hν hP
  have hy : (fun t : ℝ ↦ P.eval t) = fun t ↦ c * (typeIIPoly α ν n m).eval t :=
    funext fun t ↦ by rw [hc, eval_mul, eval_C]
  rw [hy, deriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    hc, eval_mul, eval_C]
  linear_combination c * (typeIIPoly_diff_eq hα hαν x).2

end HypergeometricAndODE

/-! ### 2. Connection Formula, Counterexample, and NNRRs (Section 3.3) -/

section ConnectionAndNNRR

private lemma coeff_X_mul_zero (P : ℝ[X]) : (X * P).coeff 0 = 0 := by simp

private lemma neg_one_pow_pred {a : ℕ} (ha : 1 ≤ a) : (-1 : ℝ) ^ (a - 1) = -((-1 : ℝ) ^ a) := by
  have h : a = (a - 1) + 1 := by omega
  conv_rhs => rw [h, pow_succ]
  ring

private lemma ascPochhammer_pred_cast {r : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    (ascPochhammer ℝ k).eval r =
      (ascPochhammer ℝ (k - 1)).eval r * (r + ((k - 1 : ℕ) : ℝ)) := by
  have h := ascPochhammer_succ_eval (k - 1) r
  rwa [Nat.sub_add_cancel hk] at h

private lemma factorial_pred_cast {k : ℕ} (hk : 1 ≤ k) :
    (k ! : ℝ) = (k : ℝ) * ((k - 1)! : ℝ) := by
  have h : k = (k - 1) + 1 := by omega
  conv_lhs => rw [h, Nat.factorial_succ, Nat.cast_mul]
  congr 1; exact_mod_cast h.symm

private lemma choose_pred_div {a : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    Ring.choose (a + 1) k = (a + 1) * Ring.choose a (k - 1) / (k : ℝ) := by
  have h := Ring.choose_smul_choose (a + 1) hk
  simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_one,
    add_sub_cancel_right] at h
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (by omega)) (by linear_combination h)

private lemma coeff_typeIIMonicPoly_top {α ν : ℝ} (hαν : -1 < α + ν) (n m : ℕ) :
    (typeIIMonicPoly α ν n m).coeff (n + m) = 1 := by
  have h := (typeIIMonicPoly_monic hαν n m).leadingCoeff
  rwa [leadingCoeff, natDegree_typeIIMonicPoly hαν n m] at h

private lemma coeff_typeIIMonicPoly_of_gt {α ν : ℝ} (hαν : -1 < α + ν) {n m r : ℕ}
    (hr : n + m < r) : (typeIIMonicPoly α ν n m).coeff r = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rw [natDegree_typeIIMonicPoly hαν]; omega)

private lemma coeff_typeIIMonicPoly_succ_m {α ν : ℝ} (hαν : -1 < α + ν)
    (n m r : ℕ) (hr : r ≤ n + m + 1) :
    (typeIIMonicPoly α ν n (m + 1)).coeff r =
      ((r : ℝ) + (m : ℝ) + α + ν + 1) / (((n + 2 * m : ℕ) : ℝ) + α + ν + 2) *
        (typeIIMonicPoly α ν (n + 1) m).coeff r := by
  rw [coeff_typeIIMonicPoly, coeff_typeIIMonicPoly,
    ite_eq_left (by omega : r ≤ n + (m + 1)), ite_eq_left (by omega : r ≤ n + 1 + m)]
  have hd2 : ((n + 2 * m : ℕ) : ℝ) + α + ν + 2 ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) (n + 2 * m)]
  have hpoch :=
    (ascPochhammer_eval_pos_of_pos (r := α + ν + 1) (by linarith) (n + 1 + 2 * m)).ne'
  have hrf : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hpm : (ascPochhammer ℝ (m + 1)).eval ((r : ℝ) + α + ν + 1) =
      (ascPochhammer ℝ m).eval ((r : ℝ) + α + ν + 1) * ((r : ℝ) + (m : ℝ) + α + ν + 1) := by
    rw [ascPochhammer_succ_eval]; ring
  have hpd : (ascPochhammer ℝ (n + 2 * (m + 1))).eval (α + ν + 1) =
      (ascPochhammer ℝ (n + 1 + 2 * m)).eval (α + ν + 1) *
        (((n + 2 * m : ℕ) : ℝ) + α + ν + 2) := by
    rw [show n + 2 * (m + 1) = (n + 1 + 2 * m) + 1 by omega, ascPochhammer_succ_eval]
    push_cast; ring
  rw [show n + (m + 1) = n + 1 + m by omega, hpm, hpd]; field_simp [hd2, hpoch, hrf]

private lemma coeff_typeIIMonicPoly_succ_n {α ν : ℝ} (hαν : -1 < α + ν)
    (n m r : ℕ) (hr : r ≤ n + m) :
    (typeIIMonicPoly α ν (n + 1) m).coeff r =
      -(((n + m + 1 : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + α + ν + 1) *
          (((n + m : ℕ) : ℝ) + α + 1)) /
        (((n + m + 1 - r : ℕ) : ℝ) * (((n + 2 * m : ℕ) : ℝ) + α + ν + 1)) *
        (typeIIMonicPoly α ν n m).coeff r := by
  rw [coeff_typeIIMonicPoly, coeff_typeIIMonicPoly,
    ite_eq_left (by omega : r ≤ n + 1 + m), ite_eq_left hr]
  have hd1 : ((n + 2 * m : ℕ) : ℝ) + α + ν + 1 ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) (n + 2 * m)]
  have hnmr_ne : ((n + m + 1 - r : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega : n + m + 1 - r ≠ 0)
  have hpoch := (ascPochhammer_eval_pos_of_pos (r := α + ν + 1) (by linarith) (n + 2 * m)).ne'
  have hrf : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hpow : (-1 : ℝ) ^ (n + 1 + m + r) = -((-1 : ℝ) ^ (n + m + r)) := by
    rw [show n + 1 + m + r = (n + m + r) + 1 by omega, pow_succ]; ring
  have hfac : ((n + 1 + m)! : ℝ) = ((n + m + 1 : ℕ) : ℝ) * ((n + m)! : ℝ) := by
    rw [show n + 1 + m = (n + m) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
  have hpnum : (ascPochhammer ℝ (n + 1 + m)).eval (α + ν + 1) =
      (ascPochhammer ℝ (n + m)).eval (α + ν + 1) * (((n + m : ℕ) : ℝ) + α + ν + 1) := by
    rw [show n + 1 + m = (n + m) + 1 by omega, ascPochhammer_succ_eval]; push_cast; ring
  have hpden : (ascPochhammer ℝ (n + 1 + 2 * m)).eval (α + ν + 1) =
      (ascPochhammer ℝ (n + 2 * m)).eval (α + ν + 1) * (((n + 2 * m : ℕ) : ℝ) + α + ν + 1) := by
    rw [show n + 1 + 2 * m = (n + 2 * m) + 1 by omega, ascPochhammer_succ_eval]; push_cast; ring
  have hch : Ring.choose (α + ((n + 1 + m : ℕ) : ℝ)) (n + 1 + m - r) =
      (α + ((n + m : ℕ) : ℝ) + 1) * Ring.choose (α + ((n + m : ℕ) : ℝ)) (n + m - r) /
        ((n + m + 1 - r : ℕ) : ℝ) := by
    have h := choose_pred_div (a := α + ((n + m : ℕ) : ℝ)) (k := n + m + 1 - r) (by omega)
    have h1 : α + ((n + 1 + m : ℕ) : ℝ) = α + ((n + m : ℕ) : ℝ) + 1 := by push_cast; ring
    have h2 : n + 1 + m - r = n + m + 1 - r := by omega
    have h3 : n + m + 1 - r - 1 = n + m - r := by omega
    rw [h1, h2]; rwa [h3] at h
  rw [hpow, hfac, hpnum, hpden, hch]; field_simp [hd1, hnmr_ne, hpoch, hrf]; push_cast; ring

private lemma coeff_typeIIMonicPoly_pred_shared {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m a b r : ℕ} (hab : a + b + 1 = n + m) (hr : r ≤ n + m) :
    (typeIIMonicPoly α ν a b).coeff r =
      -(((n + m - r : ℕ) : ℝ) * (ascPochhammer ℝ (n + 2 * m)).eval (α + ν + 1) *
          (ascPochhammer ℝ b).eval ((r : ℝ) + α + ν + 1)) /
        (((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + α + ν) * (((n + m : ℕ) : ℝ) + α) *
          (ascPochhammer ℝ (a + 2 * b)).eval (α + ν + 1) *
          (ascPochhammer ℝ m).eval ((r : ℝ) + α + ν + 1)) *
        (typeIIMonicPoly α ν n m).coeff r := by
  rw [coeff_typeIIMonicPoly, coeff_typeIIMonicPoly, ite_eq_left hr]
  by_cases hrp : r ≤ a + b
  · rw [ite_eq_left hrp]
    have hnm1 : (1 : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + m)
    have hnm_ne : ((n + m : ℕ) : ℝ) ≠ 0 := by linarith
    have hnm_av : ((n + m : ℕ) : ℝ) + α + ν ≠ 0 := by linarith
    have hnm_a : ((n + m : ℕ) : ℝ) + α ≠ 0 := by linarith
    have hp_n2m := (ascPochhammer_eval_pos_of_pos (r := α + ν + 1) (by linarith) (n + 2 * m)).ne'
    have hp_a2b := (ascPochhammer_eval_pos_of_pos (r := α + ν + 1) (by linarith) (a + 2 * b)).ne'
    have hp_m := (ascPochhammer_eval_pos_of_pos (r := (r : ℝ) + α + ν + 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) r]) m).ne'
    have hrf : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    have hnmr_ne : ((n + m - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : (-1 : ℝ) ^ (a + b + r) = -((-1 : ℝ) ^ (n + m + r)) := by
      rw [show a + b + r = (n + m + r) - 1 by omega, neg_one_pow_pred (by omega)]
    have hfac : ((n + m)! : ℝ) = ((n + m : ℕ) : ℝ) * ((a + b)! : ℝ) := by
      simpa [show n + m - 1 = a + b by omega] using factorial_pred_cast (by omega : 1 ≤ n + m)
    have hpnum : (ascPochhammer ℝ (n + m)).eval (α + ν + 1) =
        (ascPochhammer ℝ (a + b)).eval (α + ν + 1) * (((n + m : ℕ) : ℝ) + α + ν) := by
      have h := ascPochhammer_pred_cast (r := α + ν + 1) (by omega : 1 ≤ n + m)
      have hc : ((a + b : ℕ) : ℝ) + 1 = ((n + m : ℕ) : ℝ) := by exact_mod_cast hab
      rw [show n + m - 1 = a + b by omega] at h; rw [h]; congr 1; linarith
    have hch : Ring.choose (α + ((n + m : ℕ) : ℝ)) (n + m - r) =
        (α + ((n + m : ℕ) : ℝ)) * Ring.choose (α + ((a + b : ℕ) : ℝ)) (a + b - r) /
          ((n + m - r : ℕ) : ℝ) := by
      have h := choose_pred_div (a := α + ((a + b : ℕ) : ℝ)) (k := n + m - r) (by omega)
      have hc : ((a + b : ℕ) : ℝ) + 1 = ((n + m : ℕ) : ℝ) := by exact_mod_cast hab
      rw [show α + ((a + b : ℕ) : ℝ) + 1 = α + ((n + m : ℕ) : ℝ) by linarith,
        show n + m - r - 1 = a + b - r by omega] at h; exact h
    rw [hpow, hfac, hpnum, hch]
    field_simp [hnm_ne, hnm_av, hnm_a, hp_n2m, hp_a2b, hp_m, hrf, hnmr_ne]; ring
  · rw [ite_eq_right hrp, show n + m - r = 0 by omega]; simp

private lemma coeff_typeIIMonicPoly_pred_n {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hn : 1 ≤ n) (r : ℕ) (hr : r ≤ n + m) :
    (typeIIMonicPoly α ν (n - 1) m).coeff r =
      -(((n + m - r : ℕ) : ℝ) * (((n + 2 * m : ℕ) : ℝ) + α + ν)) /
        (((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + α + ν) * (((n + m : ℕ) : ℝ) + α)) *
        (typeIIMonicPoly α ν n m).coeff r := by
  rw [coeff_typeIIMonicPoly_pred_shared hα hαν (by omega : n - 1 + m + 1 = n + m) hr]
  have hn2m1 : (1 : ℝ) ≤ ((n + 2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2 * m)
  have hnm1 : (1 : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + m)
  have hp_a2b :=
    (ascPochhammer_eval_pos_of_pos (r := α + ν + 1) (by linarith) (n - 1 + 2 * m)).ne'
  have hp_m := (ascPochhammer_eval_pos_of_pos (r := (r : ℝ) + α + ν + 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) r]) m).ne'
  have hnm_ne : ((n + m : ℕ) : ℝ) ≠ 0 := by linarith
  have hnm_av : ((n + m : ℕ) : ℝ) + α + ν ≠ 0 := by linarith
  have hnm_a : ((n + m : ℕ) : ℝ) + α ≠ 0 := by linarith
  have hpden : (ascPochhammer ℝ (n + 2 * m)).eval (α + ν + 1) =
      (ascPochhammer ℝ (n - 1 + 2 * m)).eval (α + ν + 1) * (((n + 2 * m : ℕ) : ℝ) + α + ν) := by
    have h := ascPochhammer_pred_cast (r := α + ν + 1) (by omega : 1 ≤ n + 2 * m)
    have hc : ((n - 1 + 2 * m : ℕ) : ℝ) + 1 = ((n + 2 * m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n - 1 + 2 * m + 1 = n + 2 * m)
    rw [show n + 2 * m - 1 = n - 1 + 2 * m by omega] at h; rw [h]; congr 1; linarith
  rw [hpden]; field_simp [hp_a2b, hp_m, hnm_ne, hnm_av, hnm_a]

private lemma coeff_typeIIMonicPoly_pred_m {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hm : 1 ≤ m) (r : ℕ) (hr : r ≤ n + m) :
    (typeIIMonicPoly α ν n (m - 1)).coeff r =
      -(((n + m - r : ℕ) : ℝ) * (((n + 2 * m : ℕ) : ℝ) + α + ν - 1) *
          (((n + 2 * m : ℕ) : ℝ) + α + ν)) /
        (((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + α + ν) * (((n + m : ℕ) : ℝ) + α) *
          ((r : ℝ) + (m : ℝ) + α + ν)) *
        (typeIIMonicPoly α ν n m).coeff r := by
  rw [coeff_typeIIMonicPoly_pred_shared hα hαν (by omega : n + (m - 1) + 1 = n + m) hr]
  have hm1_le : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn2m2 : (2 : ℝ) ≤ ((n + 2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2 * m)
  have hnm1 : (1 : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + m)
  have hp_a2b :=
    (ascPochhammer_eval_pos_of_pos (r := α + ν + 1) (by linarith) (n + 2 * (m - 1))).ne'
  have hp_bm1 := (ascPochhammer_eval_pos_of_pos (r := (r : ℝ) + α + ν + 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) r]) (m - 1)).ne'
  have hrm_ne : (r : ℝ) + (m : ℝ) + α + ν ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hnm_ne : ((n + m : ℕ) : ℝ) ≠ 0 := by linarith
  have hnm_av : ((n + m : ℕ) : ℝ) + α + ν ≠ 0 := by linarith
  have hnm_a : ((n + m : ℕ) : ℝ) + α ≠ 0 := by linarith
  have hpm : (ascPochhammer ℝ m).eval ((r : ℝ) + α + ν + 1) =
      (ascPochhammer ℝ (m - 1)).eval ((r : ℝ) + α + ν + 1) * ((r : ℝ) + (m : ℝ) + α + ν) := by
    have h := ascPochhammer_pred_cast (r := (r : ℝ) + α + ν + 1) hm
    have hc : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (by omega : m - 1 + 1 = m)
    rw [h]; congr 1; linarith
  have hpden : (ascPochhammer ℝ (n + 2 * m)).eval (α + ν + 1) =
      (ascPochhammer ℝ (n + 2 * (m - 1))).eval (α + ν + 1) *
        ((((n + 2 * m : ℕ) : ℝ) + α + ν - 1) * (((n + 2 * m : ℕ) : ℝ) + α + ν)) := by
    have h1 := ascPochhammer_pred_cast (r := α + ν + 1) (by omega : 1 ≤ n + 2 * m)
    have h2 := ascPochhammer_pred_cast (r := α + ν + 1) (by omega : 1 ≤ n + 2 * m - 1)
    have hc1 : ((n + 2 * (m - 1) : ℕ) : ℝ) + 2 = ((n + 2 * m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 2 * (m - 1) + 2 = n + 2 * m)
    have hc2 : ((n + 2 * m - 1 : ℕ) : ℝ) + 1 = ((n + 2 * m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 2 * m - 1 + 1 = n + 2 * m)
    rw [show n + 2 * m - 1 - 1 = n + 2 * (m - 1) by omega] at h2
    have hf1 : α + ν + 1 + ((n + 2 * (m - 1) : ℕ) : ℝ) = ((n + 2 * m : ℕ) : ℝ) + α + ν - 1 := by
      linarith
    have hf2 : α + ν + 1 + ((n + 2 * m - 1 : ℕ) : ℝ) = ((n + 2 * m : ℕ) : ℝ) + α + ν := by
      linarith
    rw [h1, h2, hf1, hf2, mul_assoc]
  rw [hpm, hpden]; field_simp [hp_a2b, hp_bm1, hrm_ne, hnm_ne, hnm_av, hnm_a]

private lemma coeff_typeIIMonicPoly_pred_idx {α ν : ℝ} (hαν : -1 < α + ν)
    (n m r : ℕ) (hr : r + 1 ≤ n + m) :
    (typeIIMonicPoly α ν n m).coeff r =
      -(((r + 1 : ℕ) : ℝ) * ((r : ℝ) + α + ν + 1) * ((r : ℝ) + α + 1)) /
        (((n + m - r : ℕ) : ℝ) * ((r : ℝ) + (m : ℝ) + α + ν + 1)) *
        (typeIIMonicPoly α ν n m).coeff (r + 1) := by
  rw [coeff_typeIIMonicPoly, coeff_typeIIMonicPoly, ite_eq_left (by omega : r ≤ n + m),
    ite_eq_left hr]
  have hnmr_ne : ((n + m - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrm_ne : (r : ℝ) + (m : ℝ) + α + ν + 1 ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) m]
  have hpoch := (ascPochhammer_eval_pos_of_pos (r := α + ν + 1) (by linarith) (n + 2 * m)).ne'
  have hrf : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hr1f : ((r + 1)! : ℝ) = ((r + 1 : ℕ) : ℝ) * (r ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hpow : (-1 : ℝ) ^ (n + m + (r + 1)) = -((-1 : ℝ) ^ (n + m + r)) := by
    rw [show n + m + (r + 1) = (n + m + r) + 1 by omega, pow_succ]; ring
  have hpm_val : (ascPochhammer ℝ m).eval ((r : ℝ) + α + ν + 1) =
      ((r : ℝ) + α + ν + 1) * (ascPochhammer ℝ m).eval (((r + 1 : ℕ) : ℝ) + α + ν + 1) /
        ((r : ℝ) + (m : ℝ) + α + ν + 1) := by
    have h1 := ascPochhammer_succ_eval m ((r : ℝ) + α + ν + 1)
    have h2 := congrArg (Polynomial.eval ((r : ℝ) + α + ν + 1)) (ascPochhammer_succ_left ℝ m)
    rw [eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one] at h2
    rw [show (r : ℝ) + α + ν + 1 + (m : ℝ) = (r : ℝ) + (m : ℝ) + α + ν + 1 by ring] at h1
    rw [show (r : ℝ) + α + ν + 1 + 1 = ((r + 1 : ℕ) : ℝ) + α + ν + 1 by push_cast; ring] at h2
    exact eq_div_of_mul_eq hrm_ne (h1.symm.trans h2)
  have hch_div : Ring.choose (α + ((n + m : ℕ) : ℝ)) (n + m - r) =
      ((r : ℝ) + α + 1) * Ring.choose (α + ((n + m : ℕ) : ℝ)) (n + m - (r + 1)) /
        ((n + m - r : ℕ) : ℝ) := by
    have h := Ring.choose_smul_choose (α + ((n + m : ℕ) : ℝ))
      (show n + m - (r + 1) ≤ n + m - r by omega)
    rw [show n + m - r - (n + m - (r + 1)) = 1 by omega, Ring.choose_one_right,
      show n + m - r = (n + m - (r + 1)) + 1 by omega, Nat.choose_succ_self_right,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
    have hc : ((n + m - (r + 1) : ℕ) : ℝ) + ((r : ℝ) + 1) = ((n + m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + m - (r + 1) + (r + 1) = n + m)
    have heq1 : ((n + m - (r + 1) : ℕ) : ℝ) + 1 = ((n + m - r : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + m - (r + 1) + 1 = n + m - r)
    rw [show α + ((n + m : ℕ) : ℝ) - ((n + m - (r + 1) : ℕ) : ℝ) = (r : ℝ) + α + 1 by linarith,
      mul_comm (Ring.choose _ _), heq1,
      ← show n + m - r = (n + m - (r + 1)) + 1 by omega] at h
    exact eq_div_of_mul_eq hnmr_ne (by linear_combination h)
  rw [hpow, hr1f, hpm_val, hch_div]; field_simp [hnmr_ne, hrm_ne, hpoch, hrf, hr1_ne]

private lemma typeIIMonicPoly_zero_right {α ν : ℝ} (hαν : -1 < α + ν) (k : ℕ) :
    typeIIMonicPoly α ν k 0 = C ((-1 : ℝ) ^ k * (k ! : ℝ)) * genLaguerre ℝ α k := by
  rw [typeIIMonicPoly_def, typeIIPoly_def, typeIINormConst_def]
  simp only [Nat.add_zero, mul_zero, typeIIDiffOp_zero]
  have hpoch := (ascPochhammer_eval_pos_of_pos (r := α + ν + 1) (by linarith) k).ne'
  rw [mul_div_cancel_right₀ _ hpoch]

/-- **Repaired connection formula (`\label{NNRR_II_CF}`)**: for `-1 < α + ν`,
$$P_{n,m+1}^{(II)}(x) - P_{n+1,m}^{(II)}(x) =
  \frac{(n+m+1)(n+m+\alpha+1)(n+m+\alpha+\nu+1)}{(n+2m+\alpha+\nu+1)(n+2m+\alpha+\nu+2)}
  P_{n,m}^{(II)}(x).$$
Notice the essential `(n + m + 1)` numerator factor omitted in the source text. -/
theorem typeIIMonicPoly_connection {α ν : ℝ} (hαν : -1 < α + ν) (n m : ℕ) :
    typeIIMonicPoly α ν n (m + 1) - typeIIMonicPoly α ν (n + 1) m =
      C ((((n + m + 1 : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + α + 1) *
          (((n + m : ℕ) : ℝ) + α + ν + 1)) /
        ((((n + 2 * m : ℕ) : ℝ) + α + ν + 1) * (((n + 2 * m : ℕ) : ℝ) + α + ν + 2))) *
        typeIIMonicPoly α ν n m := by
  ext r
  rw [coeff_sub, coeff_C_mul]
  rcases le_or_gt r (n + m) with hr | hgt
  · rw [coeff_typeIIMonicPoly_succ_m hαν n m r (by omega),
      coeff_typeIIMonicPoly_succ_n hαν n m r hr]
    have hd1 : ((n + 2 * m : ℕ) : ℝ) + α + ν + 1 ≠ 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) (n + 2 * m)]
    have hd2 : ((n + 2 * m : ℕ) : ℝ) + α + ν + 2 ≠ 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) (n + 2 * m)]
    have hnmr_ne : ((n + m + 1 - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((n + m + 1 - r : ℕ) : ℝ) = ((n + m : ℕ) : ℝ) + 1 - (r : ℝ) := by
      have hc : ((n + m + 1 - r : ℕ) : ℝ) + (r : ℝ) = ((n + m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n + m + 1 - r + r = n + m + 1)
      push_cast at hc ⊢; linarith
    field_simp [hd1, hd2, hnmr_ne]; rw [hsub]; push_cast; ring
  · rcases eq_or_ne r (n + m + 1) with rfl | hne
    · rw [show n + m + 1 = n + (m + 1) by omega, coeff_typeIIMonicPoly_top hαν n (m + 1),
        show n + (m + 1) = n + 1 + m by omega, coeff_typeIIMonicPoly_top hαν (n + 1) m,
        coeff_typeIIMonicPoly_of_gt hαν (by omega : n + m < n + 1 + m), sub_self, mul_zero]
    · rw [coeff_typeIIMonicPoly_of_gt hαν (by omega), coeff_typeIIMonicPoly_of_gt hαν (by omega),
        coeff_typeIIMonicPoly_of_gt hαν hgt, sub_self, mul_zero]

/-- **Counterexample to the literal connection formula**: at `α = 0`, `ν = 0`, `n = 1`, `m = 0`,
`x = 0` (satisfying all standing assumptions `-1 < α`, `-1 < α + ν`, `ν ∉ ℤ_{≤ -1}`, and
`m + 1 ≤ n + 1`), the literal formula omitting `(n + m + 1)` gives `-2/3` while the LHS is
`-4/3`. -/
theorem typeIIMonicPoly_connection_literal_counterexample :
    (-1 : ℝ) < (0 : ℝ) ∧ (-1 : ℝ) < (0 : ℝ) + (0 : ℝ) ∧
      (∀ k : ℕ, (0 : ℝ) ≠ -((k + 1 : ℕ) : ℝ)) ∧ (0 + 1 : ℕ) ≤ 1 + 1 ∧
      (typeIIMonicPoly 0 0 1 1).eval 0 - (typeIIMonicPoly 0 0 2 0).eval 0 ≠
        ((((1 + 0 : ℕ) : ℝ) + 0 + 1) * (((1 + 0 : ℕ) : ℝ) + 0 + 0 + 1) /
          ((((1 + 2 * 0 : ℕ) : ℝ) + 0 + 0 + 1) * (((1 + 2 * 0 : ℕ) : ℝ) + 0 + 0 + 2))) *
          (typeIIMonicPoly 0 0 1 0).eval 0 := by
  refine ⟨by norm_num, by norm_num, fun k h ↦ ?_, by omega, ?_⟩
  · push_cast at h; linarith [Nat.cast_nonneg (α := ℝ) k]
  · have hc22 : Ring.choose (2 : ℝ) 2 = 1 := by
      have h := Ring.choose_natCast (R := ℝ) 2 2; norm_num at h; exact h
    have h0 : ∀ a b : ℕ, (typeIIMonicPoly 0 0 a b).eval 0 =
        (-1 : ℝ) ^ (a + b) * ((a + b)! : ℝ) * (ascPochhammer ℝ (a + b)).eval 1 *
          (ascPochhammer ℝ b).eval 1 * Ring.choose ((a + b : ℕ) : ℝ) (a + b) /
          (ascPochhammer ℝ (a + 2 * b)).eval 1 := fun a b ↦ by
      rw [← coeff_zero_eq_eval_zero, coeff_typeIIMonicPoly]; simp
    rw [h0 1 1, h0 2 0, h0 1 0]; norm_num [ascPochhammer_succ_eval, hc22]

/-- **First type II nearest-neighbor recurrence relation (`\eqref{NNRR_II_1}`)**: for `1 ≤ n`,
`-1 < α`, and `-1 < α + ν` (including the boundary `m = 0` where `b_{n,0} = 0`),
$$x P_{n,m}^{(II)}(x) = P_{n+1,m}^{(II)}(x) + c_{n,m} P_{n,m}^{(II)}(x)
  + a_{n,m} P_{n-1,m}^{(II)}(x) + b_{n,m} P_{n,m-1}^{(II)}(x).$$ -/
theorem typeIIMonicPoly_nnrr_first {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hn : 1 ≤ n) :
    X * typeIIMonicPoly α ν n m =
      typeIIMonicPoly α ν (n + 1) m + C (nnrrC α ν n m) * typeIIMonicPoly α ν n m +
        C (nnrrA α ν n m) * typeIIMonicPoly α ν (n - 1) m +
        C (nnrrB α ν n m) * typeIIMonicPoly α ν n (m - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hB0 : nnrrB α ν n 0 = 0 := by rw [nnrrB_def]; simp
    have hn_av : (n : ℝ) + α + ν ≠ 0 := by linarith
    have hn1_av : ((n + 1 : ℕ) : ℝ) + α + ν ≠ 0 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hA0 : nnrrA α ν n 0 = (n : ℝ) * ((n : ℝ) + α) := by
      rw [nnrrA_def]; simp only [Nat.add_zero, mul_zero]; exact mul_div_cancel_right₀ _ hn_av
    have hA1 : nnrrA α ν (n + 1) 0 = ((n : ℝ) + 1) * ((n : ℝ) + 1 + α) := by
      rw [nnrrA_def]; simp only [Nat.add_zero, mul_zero]
      rw [mul_div_cancel_right₀ _ hn1_av]; push_cast; ring
    have hC0 : nnrrC α ν n 0 = 2 * (n : ℝ) + α + 1 := by rw [nnrrC_def, hA1, hA0]; ring
    rw [hB0, map_zero, zero_mul, add_zero, hC0, hA0,
      typeIIMonicPoly_zero_right hαν n, typeIIMonicPoly_zero_right hαν (n + 1),
      typeIIMonicPoly_zero_right hαν (n - 1)]
    have h1 : C ((-1 : ℝ) ^ (n + 1) * ((n + 1)! : ℝ)) =
        -(C ((-1 : ℝ) ^ n * (n ! : ℝ)) * C ((n : ℝ) + 1)) := by
      rw [← map_mul, ← map_neg]; congr 1
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have h2 : C ((n : ℝ) * ((n : ℝ) + α)) * C ((-1 : ℝ) ^ (n - 1) * ((n - 1)! : ℝ)) =
        -(C ((-1 : ℝ) ^ n * (n ! : ℝ)) * C ((n : ℝ) + α)) := by
      rw [← map_mul, ← map_mul, ← map_neg]; congr 1
      rw [neg_one_pow_pred hn, factorial_pred_cast hn]; ring
    rw [h1, ← mul_assoc (C ((n : ℝ) * ((n : ℝ) + α))), h2]
    linear_combination C ((-1 : ℝ) ^ n * (n ! : ℝ)) * genLaguerre_mul_succ_of_one_le ℝ α hn
  · ext r
    simp only [coeff_add, coeff_C_mul]
    rw [nnrrC_def, nnrrA_def, nnrrA_def, nnrrB_def]
    have hnm_pos : (2 : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + m)
    have hd_le : (3 : ℝ) ≤ ((n + 2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 2 * m)
    have hd_nm : ((n + 2 * m : ℕ) : ℝ) + α + ν ≠ 0 := by linarith
    have hd_nmp1 : ((n + 2 * m : ℕ) : ℝ) + α + ν + 1 ≠ 0 := by linarith
    have hd_nmm1 : ((n + 2 * m : ℕ) : ℝ) + α + ν - 1 ≠ 0 := by linarith
    have hnm_ne : ((n + m : ℕ) : ℝ) ≠ 0 := by linarith
    have hnm_a : ((n + m : ℕ) : ℝ) + α ≠ 0 := by linarith
    have hnm_av : ((n + m : ℕ) : ℝ) + α + ν ≠ 0 := by linarith
    have hd_n1m : (((n + 1 + 2 * m : ℕ) : ℝ) + α + ν) = ((n + 2 * m : ℕ) : ℝ) + α + ν + 1 := by
      push_cast; ring
    rcases le_or_gt r (n + m) with hr | hgt
    · have hsucc := coeff_typeIIMonicPoly_succ_n hαν n m r hr
      have hpn := coeff_typeIIMonicPoly_pred_n hα hαν hn r hr
      have hpm := coeff_typeIIMonicPoly_pred_m hα hαν hm r hr
      have hnmr_ne : ((n + m + 1 - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrm_ne : (r : ℝ) + (m : ℝ) + α + ν ≠ 0 := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith [Nat.cast_nonneg (α := ℝ) r]
      have hsub1 : ((n + m + 1 - r : ℕ) : ℝ) = ((n + m : ℕ) : ℝ) + 1 - (r : ℝ) := by
        have hc : ((n + m + 1 - r : ℕ) : ℝ) + (r : ℝ) = ((n + m + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n + m + 1 - r + r = n + m + 1)
        push_cast at hc ⊢; linarith
      have hsub0 : ((n + m - r : ℕ) : ℝ) = ((n + m : ℕ) : ℝ) - (r : ℝ) := by
        have hc : ((n + m - r : ℕ) : ℝ) + (r : ℝ) = ((n + m : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n + m - r + r = n + m)
        linarith
      cases r with
      | zero =>
        rw [coeff_X_mul_zero, hsucc, hpn, hpm, hd_n1m]
        simp only [Nat.cast_zero, zero_add] at hrm_ne ⊢
        field_simp [hd_nm, hd_nmp1, hd_nmm1, hnm_ne, hnm_a, hnm_av, hnmr_ne, hrm_ne]
        rw [hsub1, hsub0]; push_cast; ring
      | succ r' =>
        rw [coeff_X_mul, coeff_typeIIMonicPoly_pred_idx hαν n m r' hr, hsucc, hpn, hpm, hd_n1m]
        have hnmr'_ne : ((n + m - r' : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hrm'_ne : (r' : ℝ) + (m : ℝ) + α + ν + 1 ≠ 0 := by
          linarith [Nat.cast_nonneg (α := ℝ) r', Nat.cast_nonneg (α := ℝ) m]
        have hsub_r' : ((n + m - r' : ℕ) : ℝ) = ((n + m : ℕ) : ℝ) - (r' : ℝ) := by
          have hc : ((n + m - r' : ℕ) : ℝ) + (r' : ℝ) = ((n + m : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n + m - r' + r' = n + m)
          linarith
        field_simp [hd_nm, hd_nmp1, hd_nmm1, hnm_ne, hnm_a, hnm_av, hnmr_ne, hrm_ne, hnmr'_ne,
          hrm'_ne]
        rw [hsub1, hsub0, hsub_r']; push_cast; ring
    · rcases eq_or_ne r (n + m + 1) with rfl | hne
      · rw [coeff_X_mul, coeff_typeIIMonicPoly_top hαν n m,
          show n + m + 1 = n + 1 + m by omega, coeff_typeIIMonicPoly_top hαν (n + 1) m,
          coeff_typeIIMonicPoly_of_gt hαν (by omega : n + m < n + 1 + m),
          coeff_typeIIMonicPoly_of_gt hαν (by omega : n - 1 + m < n + 1 + m),
          coeff_typeIIMonicPoly_of_gt hαν (by omega : n + (m - 1) < n + 1 + m)]; ring
      · have hl : (X * typeIIMonicPoly α ν n m).coeff r = 0 := by
          cases r with
          | zero => omega
          | succ r' => rw [coeff_X_mul]; exact coeff_typeIIMonicPoly_of_gt hαν (by omega)
        rw [hl, coeff_typeIIMonicPoly_of_gt hαν (by omega), coeff_typeIIMonicPoly_of_gt hαν hgt,
          coeff_typeIIMonicPoly_of_gt hαν (by omega),
          coeff_typeIIMonicPoly_of_gt hαν (by omega)]; ring

/-- **Second type II nearest-neighbor recurrence relation (`\eqref{NNRR_II_2}`)**: for `1 ≤ n`,
`-1 < α`, and `-1 < α + ν` (including the boundary `m = 0` where `b_{n,0} = 0`),
$$x P_{n,m}^{(II)}(x) = P_{n,m+1}^{(II)}(x) + d_{n,m} P_{n,m}^{(II)}(x)
  + a_{n,m} P_{n-1,m}^{(II)}(x) + b_{n,m} P_{n,m-1}^{(II)}(x).$$ -/
theorem typeIIMonicPoly_nnrr_second {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hn : 1 ≤ n) :
    X * typeIIMonicPoly α ν n m =
      typeIIMonicPoly α ν n (m + 1) + C (nnrrD α ν n m) * typeIIMonicPoly α ν n m +
        C (nnrrA α ν n m) * typeIIMonicPoly α ν (n - 1) m +
        C (nnrrB α ν n m) * typeIIMonicPoly α ν n (m - 1) := by
  have hd1 : ((n + 2 * m : ℕ) : ℝ) + α + ν + 1 ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) (n + 2 * m)]
  have hd2 : ((n + 2 * m : ℕ) : ℝ) + α + ν + 2 ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) (n + 2 * m)]
  have hCsub : C (nnrrC α ν n m) - C (nnrrD α ν n m) =
      C ((((n + m + 1 : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + α + 1) *
        (((n + m : ℕ) : ℝ) + α + ν + 1)) /
        ((((n + 2 * m : ℕ) : ℝ) + α + ν + 1) * (((n + 2 * m : ℕ) : ℝ) + α + ν + 2))) := by
    rw [← map_sub, nnrrC_sub_nnrrD α ν n m hd1 hd2]
  linear_combination typeIIMonicPoly_nnrr_first hα hαν hn -
    typeIIMonicPoly_connection hαν n m + typeIIMonicPoly α ν n m * hCsub

end ConnectionAndNNRR

end Papers.arxiv_2211_04858

end
