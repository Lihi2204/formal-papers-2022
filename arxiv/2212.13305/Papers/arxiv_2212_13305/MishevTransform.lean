module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Applications of a class
   of transformations of complex sequences", arXiv:2212.13305, https://arxiv.org/abs/2212.13305.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.SpecialFunctions.Racah
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss

/-!
# Mishev's Sequence Transform and Terminating `₄F₃(-1)` Evaluations

This module formalizes Mishev's sequence transformation inversion theorem and its direct
terminating hypergeometric consequences from John M. Campbell,
*"Applications of a class of transformations of complex sequences"* (`arXiv:2212.13305`),
Sections 1.1, 2, 3, and 3.2.

The inversion identity is proved unconditionally under standard Lean axioms over any field of
characteristic zero via a finite telescoping sum, and then applied to `x_ℓ = 1 / (ℓ! (b)_ℓ)` via
the Chu–Vandermonde evaluation of terminating `₂F₁(1)` series to establish the terminating
three-parameter `₄F₃(-1)` evaluation and its `b = 1` specialization, as well as the Jacobi
polynomial identification for `x_ℓ = y^ℓ / (1)_ℓ^2`.

## Main declarations

* `Papers.arxiv_2212_13305.pochhammerQuotient`: finite ratio of products of rising Pochhammer
  symbols.
* `Papers.arxiv_2212_13305.mishevTransform`: Mishev's sequence transform `L_a(x)_n`.
* `Papers.arxiv_2212_13305.mishev_inversion_field`: Mishev's transform inversion over any field
  of characteristic zero.
* `Papers.arxiv_2212_13305.mishev_inversion`: Mishev's transform inversion over `ℂ`.
* `Papers.arxiv_2212_13305.mishevTransform_inv_factorial_mul_pochhammer`: inner `₂F₁(1)`
  evaluation for `x_ℓ = 1 / (ℓ! (b)_ℓ)`.
* `Papers.arxiv_2212_13305.mishevTransform_inv_sq_factorial`: inner `₂F₁(1)` evaluation for
  `x_ℓ = 1 / (ℓ!)^2`.
* `Papers.arxiv_2212_13305.terminating_fourThree_eval_field`,
  `Papers.arxiv_2212_13305.terminating_fourThree_eval_complex`: terminating `₄F₃(-1)` evaluation
  for nonnegative integer `n`.
* `Papers.arxiv_2212_13305.terminating_generalizedZeilberger`: terminating `b = 1`
  specialization.
* `Papers.arxiv_2212_13305.mishevTransform_pow_div_sq_factorial`: Section 3.2 Jacobi
  polynomial representation for `x_ℓ = y^ℓ / (1)_ℓ^2`.

## Source correspondence

`ComplexV8.tex` (`arXiv:2212.13305`):
* Section 1.1: `pochhammerQuotient`,
  `mishevTransform`, `mishev_inversion_field`, `mishev_inversion`.
* Section 2:
  `mishevTransform_inv_sq_factorial`, `tsum_inv_sq_factorial_eq`,
  `terminating_generalizedZeilberger`.
* Section 3 (proof of `\label{threereal}` for `n ∈ ℕ`):
  `mishevTransform_inv_factorial_mul_pochhammer`, `terminating_fourThree_eval_field`,
  `terminating_fourThree_eval_complex`.
* Section 3.2 (closing remark): `mishevTransform_pow_div_sq_factorial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_13305

open Finset Polynomial

/-! ### 1. Pochhammer Quotient and Mishev's Transform -/

/-- The finite Pochhammer quotient `∏ i, (α i)_n / ∏ j, (β j)_n`. -/
noncomputable def pochhammerQuotient {K : Type*} [Field K] {p q : ℕ}
    (α : Fin p → K) (β : Fin q → K) (n : ℕ) : K :=
  (∏ i : Fin p, (ascPochhammer K n).eval (α i)) /
    (∏ j : Fin q, (ascPochhammer K n).eval (β j))

/-- Definitional expansion of `pochhammerQuotient`. -/
theorem pochhammerQuotient_def {K : Type*} [Field K] {p q : ℕ}
    (α : Fin p → K) (β : Fin q → K) (n : ℕ) :
    pochhammerQuotient α β n =
      (∏ i : Fin p, (ascPochhammer K n).eval (α i)) /
        (∏ j : Fin q, (ascPochhammer K n).eval (β j)) := by rfl

@[simp]
theorem pochhammerQuotient_zero {K : Type*} [Field K] {p q : ℕ}
    (α : Fin p → K) (β : Fin q → K) :
    pochhammerQuotient α β 0 = 1 := by
  simp [pochhammerQuotient_def]

/-- Mishev's sequence transform `L_a(x)_n = ∑_{k=0}^n (-n)_k (n + a)_k x_k`. -/
noncomputable def mishevTransform {K : Type*} [CommRing K] (a : K) (x : ℕ → K) (n : ℕ) : K :=
  ∑ k ∈ range (n + 1),
    (ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval ((n : K) + a) * x k

/-- Definitional expansion of `mishevTransform`. -/
theorem mishevTransform_def {K : Type*} [CommRing K] (a : K) (x : ℕ → K) (n : ℕ) :
    mishevTransform a x n =
      ∑ k ∈ range (n + 1),
        (ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval ((n : K) + a) * x k := by
  rfl

@[simp]
theorem mishevTransform_zero {K : Type*} [CommRing K] (a : K) (x : ℕ → K) :
    mishevTransform a x 0 = x 0 := by
  simp [mishevTransform_def]

/-! ### 2. Telescoping Proof of Mishev's Inversion Theorem -/

private lemma ascPochhammer_eval_ne_zero_of_forall {K : Type*} [Field K] {a : K}
    (ha : ∀ m : ℕ, a + m ≠ 0) (k : ℕ) :
    (ascPochhammer K k).eval a ≠ 0 := by
  intro h0
  rw [ascPochhammer_eval_eq_zero_iff] at h0
  rcases h0 with ⟨m, _, hm⟩
  exact ha m (by linear_combination hm)

private lemma ascPochhammer_eval_half_ratio {K : Type*} [Field K] [CharZero K] {a : K}
    (ha : ∀ m : ℕ, a ≠ -(m : K)) (k : ℕ) :
    (ascPochhammer K k).eval (1 + a / 2) / (ascPochhammer K k).eval (a / 2) =
      (a + 2 * (k : K)) / a := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  have ha2 : ∀ m : ℕ, a / 2 + (m : K) ≠ 0 := by
    intro m hm
    apply ha (2 * m)
    push_cast
    linear_combination 2 * hm
  have hden : (ascPochhammer K k).eval (a / 2) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall ha2 k
  have hmul : (a / 2) * (ascPochhammer K k).eval (1 + a / 2) =
      (a / 2 + (k : K)) * (ascPochhammer K k).eval (a / 2) := by
    have h1 := Hypergeometric.ascPochhammer_eval_succ_left k (a / 2)
    have h2 := ascPochhammer_succ_eval k (a / 2)
    rw [add_comm (a / 2) 1] at h1
    linear_combination h1.symm + h2
  rw [div_eq_div_iff hden ha0]
  linear_combination 2 * hmul

private lemma ascPochhammer_eval_one_eq_factorial {K : Type*} [CommRing K] (k : ℕ) :
    (ascPochhammer K k).eval (1 : K) = (k.factorial : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma ascPochhammer_eval_neg_self {K : Type*} [CommRing K] (k : ℕ) :
    (ascPochhammer K k).eval (-(k : K)) = (-1 : K) ^ k * (k.factorial : K) := by
  have h := Hypergeometric.ascPochhammer_eval_one_sub_sub_nat k (1 : K)
  have h1 : (1 : K) - 1 - (k : K) = -(k : K) := by ring
  rw [h1, ascPochhammer_eval_one_eq_factorial] at h
  exact h

private lemma ascPochhammer_eval_neg_of_le {K : Type*} [Field K] [CharZero K]
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) :
    (ascPochhammer K ℓ).eval (-(k : K)) =
      (-1 : K) ^ ℓ * ((k.factorial : K) / ((k - ℓ).factorial : K)) := by
  have h1 := Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := K) k ℓ
  have hfac_ℓ : (ℓ.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr ℓ.factorial_ne_zero
  have hfac_sub : ((k - ℓ).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (k - ℓ).factorial_ne_zero
  have hch : (k.choose ℓ : K) * (ℓ.factorial : K) * ((k - ℓ).factorial : K) =
      (k.factorial : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hℓk
  rw [div_eq_iff hfac_ℓ] at h1
  rw [h1, ← hch]
  field_simp [hfac_sub]

/-- Key telescoping sum for Mishev's inversion: for `m ≥ 1` and `(A + m + 1)_m ≠ 0`,
`∑_{j=0}^m (A + 2j) (A)_j (-m)_j / (j! (A + m + 1)_j) = 0`. -/
private lemma mishev_telescoping_sum {K : Type*} [Field K] [CharZero K]
    {m : ℕ} (hm : 1 ≤ m) {A : K} (hA : ∀ r : ℕ, A + (m : K) + 1 + (r : K) ≠ 0) :
    ∑ j ∈ range (m + 1),
      (A + 2 * (j : K)) *
        ((ascPochhammer K j).eval A * (ascPochhammer K j).eval (-(m : K))) /
        ((j.factorial : K) * (ascPochhammer K j).eval (A + (m : K) + 1)) = 0 := by
  let F : ℕ → K := fun j ↦
    match j with
    | 0 => 0
    | r + 1 =>
      ((ascPochhammer K (r + 1)).eval A * (ascPochhammer K (r + 1)).eval (-(m : K))) /
        ((r.factorial : K) * (ascPochhammer K r).eval (A + (m : K) + 1))
  have hdiff : ∀ j : ℕ,
      F (j + 1) - F j =
        -(m : K) * ((A + 2 * (j : K)) *
          ((ascPochhammer K j).eval A * (ascPochhammer K j).eval (-(m : K))) /
          ((j.factorial : K) * (ascPochhammer K j).eval (A + (m : K) + 1))) := by
    intro j
    cases j with
    | zero =>
      simp only [F, Nat.zero_add, ascPochhammer_one, eval_X, Nat.factorial_zero, Nat.cast_one,
        ascPochhammer_zero, eval_one, mul_one, div_one, sub_zero, Nat.cast_zero, mul_zero,
        add_zero]
      ring
    | succ r =>
      have hfac_r : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
      have hfac_r1 : ((r + 1).factorial : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (r + 1).factorial_ne_zero
      have hpoch_r : (ascPochhammer K r).eval (A + (m : K) + 1) ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_forall hA r
      have hpoch_r1 : (ascPochhammer K (r + 1)).eval (A + (m : K) + 1) ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_forall hA (r + 1)
      have hstep_A : (ascPochhammer K (r + 2)).eval A =
          (ascPochhammer K (r + 1)).eval A * (A + ((r : K) + 1)) := by
        rw [ascPochhammer_succ_eval]; push_cast; rfl
      have hstep_m : (ascPochhammer K (r + 2)).eval (-(m : K)) =
          (ascPochhammer K (r + 1)).eval (-(m : K)) * (-(m : K) + ((r : K) + 1)) := by
        rw [ascPochhammer_succ_eval]; push_cast; rfl
      have hstep_den : (ascPochhammer K (r + 1)).eval (A + (m : K) + 1) =
          (ascPochhammer K r).eval (A + (m : K) + 1) * (A + (m : K) + 1 + (r : K)) := by
        rw [ascPochhammer_succ_eval]
      have hstep_fac : ((r + 1).factorial : K) = ((r : K) + 1) * (r.factorial : K) := by
        rw [Nat.factorial_succ]; push_cast; ring
      dsimp only [F]
      rw [hstep_A, hstep_m]
      push_cast
      field_simp [hfac_r, hfac_r1, hpoch_r, hpoch_r1]
      rw [hstep_fac, hstep_den]
      ring
  have htel : ∑ j ∈ range (m + 1), (F (j + 1) - F j) = F (m + 1) - F 0 :=
    sum_range_sub F (m + 1)
  have hFm1 : F (m + 1) = 0 := by
    dsimp only [F]
    have hzero : (ascPochhammer K (m + 1)).eval (-(m : K)) = 0 :=
      ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_succ_self m)
    simp [hzero]
  have hF0 : F 0 = 0 := rfl
  have hsum_mul : -(m : K) * ∑ j ∈ range (m + 1),
      (A + 2 * (j : K)) *
        ((ascPochhammer K j).eval A * (ascPochhammer K j).eval (-(m : K))) /
        ((j.factorial : K) * (ascPochhammer K j).eval (A + (m : K) + 1)) = 0 := by
    rw [mul_sum]
    calc ∑ j ∈ range (m + 1), -(m : K) *
          ((A + 2 * (j : K)) *
            ((ascPochhammer K j).eval A * (ascPochhammer K j).eval (-(m : K))) /
            ((j.factorial : K) * (ascPochhammer K j).eval (A + (m : K) + 1)))
        = ∑ j ∈ range (m + 1), (F (j + 1) - F j) :=
            sum_congr rfl fun j _ ↦ (hdiff j).symm
      _ = F (m + 1) - F 0 := htel
      _ = 0 := by rw [hFm1, hF0, sub_zero]
  have hm_ne : -(m : K) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  exact (mul_eq_zero.mp hsum_mul).resolve_left hm_ne

/-- Off-diagonal orthogonality coefficient for Mishev's transform inversion (`ℓ < n`). -/
private lemma mishev_off_diag {K : Type*} [Field K] [CharZero K] {a : K}
    (ha : ∀ m : ℕ, a ≠ -(m : K)) {n ℓ : ℕ} (hℓn : ℓ < n) :
    ∑ k ∈ Icc ℓ n,
      pochhammerQuotient ![a, 1 + a / 2, -(n : K)] ![1, a / 2, 1 + a + (n : K)] k *
        ((ascPochhammer K ℓ).eval (-(k : K)) * (ascPochhammer K ℓ).eval ((k : K) + a)) = 0 := by
  set m : ℕ := n - ℓ with hm_def
  have hm1 : 1 ≤ m := by omega
  have hn_eq : n = ℓ + m := by omega
  have ha0 : a ≠ 0 := by simpa using ha 0
  have hden_n : ∀ r : ℕ, (1 + a + (n : K)) + (r : K) ≠ 0 := by
    intro r hr
    apply ha (n + r + 1)
    push_cast
    linear_combination hr
  have hden_ℓ : (ascPochhammer K ℓ).eval (1 + a + (n : K)) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall hden_n ℓ
  set C : K := (-1 : K) ^ ℓ * (ascPochhammer K (2 * ℓ)).eval a *
      (ascPochhammer K ℓ).eval (-(n : K)) /
      (a * (ascPochhammer K ℓ).eval (1 + a + (n : K)))
  have hreindex :
      ∑ k ∈ Icc ℓ n,
        pochhammerQuotient ![a, 1 + a / 2, -(n : K)] ![1, a / 2, 1 + a + (n : K)] k *
          ((ascPochhammer K ℓ).eval (-(k : K)) * (ascPochhammer K ℓ).eval ((k : K) + a)) =
      C * ∑ j ∈ range (m + 1),
        (a + 2 * (ℓ : K) + 2 * (j : K)) *
          ((ascPochhammer K j).eval (a + 2 * (ℓ : K)) * (ascPochhammer K j).eval (-(m : K))) /
          ((j.factorial : K) * (ascPochhammer K j).eval (a + 2 * (ℓ : K) + (m : K) + 1)) := by
    rw [mul_sum]
    refine Finset.sum_nbij' (fun k ↦ k - ℓ) (fun j ↦ ℓ + j) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_Icc] at hk; rw [mem_range]; omega
    · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
    · intro k hk; rw [mem_Icc] at hk; omega
    · intro j _; omega
    · intro k hk
      rw [mem_Icc] at hk
      set j : ℕ := k - ℓ with hj_def
      have hk_eq : k = ℓ + j := by omega
      have hfac_k : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hfac_j : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      have hden_k : (ascPochhammer K k).eval (1 + a + (n : K)) ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_forall hden_n k
      have hden_j : (ascPochhammer K j).eval (a + 2 * (ℓ : K) + (m : K) + 1) ≠ 0 := by
        have heq_arg : a + 2 * (ℓ : K) + (m : K) + 1 = 1 + a + (n : K) + (ℓ : K) := by
          rw [hn_eq]; push_cast; ring
        rw [heq_arg]
        refine ascPochhammer_eval_ne_zero_of_forall (fun r hr ↦ ?_) j
        apply hden_n (ℓ + r)
        push_cast
        linear_combination hr
      have hquot :
          pochhammerQuotient ![a, 1 + a / 2, -(n : K)] ![1, a / 2, 1 + a + (n : K)] k =
            (ascPochhammer K k).eval a * ((a + 2 * (k : K)) / a) *
              (ascPochhammer K k).eval (-(n : K)) /
              ((k.factorial : K) * (ascPochhammer K k).eval (1 + a + (n : K))) := by
        rw [pochhammerQuotient_def, Fin.prod_univ_three, Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, ascPochhammer_eval_one_eq_factorial]
        have ha2_ne : (ascPochhammer K k).eval (a / 2) ≠ 0 := by
          refine ascPochhammer_eval_ne_zero_of_forall (fun r hr ↦ ?_) k
          apply ha (2 * r); push_cast; linear_combination 2 * hr
        rw [← ascPochhammer_eval_half_ratio ha k]
        field_simp [ha2_ne, hfac_k, hden_k]
      have hneg_kℓ : (ascPochhammer K ℓ).eval (-(k : K)) =
          (-1 : K) ^ ℓ * ((k.factorial : K) / (j.factorial : K)) := by
        simpa [hj_def] using ascPochhammer_eval_neg_of_le (K := K) hk.1
      have hprod_a : (ascPochhammer K k).eval a * (ascPochhammer K ℓ).eval ((k : K) + a) =
          (ascPochhammer K (2 * ℓ)).eval a * (ascPochhammer K j).eval (a + 2 * (ℓ : K)) := by
        have h1 : (ascPochhammer K (k + ℓ)).eval a =
            (ascPochhammer K k).eval a * (ascPochhammer K ℓ).eval (a + (k : K)) :=
          Hypergeometric.ascPochhammer_eval_add k ℓ a
        have h2 : (ascPochhammer K (2 * ℓ + j)).eval a =
            (ascPochhammer K (2 * ℓ)).eval a * (ascPochhammer K j).eval (a + (2 * ℓ : ℕ)) :=
          Hypergeometric.ascPochhammer_eval_add (2 * ℓ) j a
        have hkl : k + ℓ = 2 * ℓ + j := by omega
        rw [add_comm (k : K) a, ← h1, hkl, h2]
        push_cast
        rfl
      have hprod_n : (ascPochhammer K k).eval (-(n : K)) =
          (ascPochhammer K ℓ).eval (-(n : K)) * (ascPochhammer K j).eval (-(m : K)) := by
        rw [hk_eq, Hypergeometric.ascPochhammer_eval_add]
        have harg : -(n : K) + (ℓ : K) = -(m : K) := by rw [hn_eq]; push_cast; ring
        rw [harg]
      have hprod_den : (ascPochhammer K k).eval (1 + a + (n : K)) =
          (ascPochhammer K ℓ).eval (1 + a + (n : K)) *
            (ascPochhammer K j).eval (a + 2 * (ℓ : K) + (m : K) + 1) := by
        rw [hk_eq, Hypergeometric.ascPochhammer_eval_add]
        have harg : 1 + a + (n : K) + (ℓ : K) = a + 2 * (ℓ : K) + (m : K) + 1 := by
          rw [hn_eq]; push_cast; ring
        rw [harg]
      have hlin : a + 2 * (k : K) = a + 2 * (ℓ : K) + 2 * (j : K) := by
        rw [hk_eq]; push_cast; ring
      rw [hquot, hneg_kℓ, hlin]
      have hstep :
          (ascPochhammer K k).eval a * ((a + 2 * (ℓ : K) + 2 * (j : K)) / a) *
              (ascPochhammer K k).eval (-(n : K)) /
              ((k.factorial : K) * (ascPochhammer K k).eval (1 + a + (n : K))) *
            ((-1 : K) ^ ℓ * ((k.factorial : K) / (j.factorial : K)) *
              (ascPochhammer K ℓ).eval ((k : K) + a)) =
          ((ascPochhammer K k).eval a * (ascPochhammer K ℓ).eval ((k : K) + a)) *
            ((-1 : K) ^ ℓ * (a + 2 * (ℓ : K) + 2 * (j : K)) *
              (ascPochhammer K k).eval (-(n : K))) /
            (a * (j.factorial : K) * (ascPochhammer K k).eval (1 + a + (n : K))) := by
        field_simp [ha0, hfac_k, hfac_j, hden_k]
      rw [hstep, hprod_a, hprod_n, hprod_den]
      dsimp only [C]
      field_simp [ha0, hfac_j, hden_ℓ, hden_j]
  rw [hreindex]
  have hsum0 :
      ∑ j ∈ range (m + 1),
        (a + 2 * (ℓ : K) + 2 * (j : K)) *
          ((ascPochhammer K j).eval (a + 2 * (ℓ : K)) * (ascPochhammer K j).eval (-(m : K))) /
          ((j.factorial : K) * (ascPochhammer K j).eval (a + 2 * (ℓ : K) + (m : K) + 1)) = 0 := by
    refine mishev_telescoping_sum hm1 fun r hr ↦ ?_
    apply ha (2 * ℓ + m + r + 1)
    push_cast
    linear_combination hr
  rw [hsum0, mul_zero]

/-- Diagonal coefficient for Mishev's transform inversion (`ℓ = n`). -/
private lemma mishev_diag {K : Type*} [Field K] [CharZero K] {a : K}
    (ha : ∀ m : ℕ, a ≠ -(m : K)) (n : ℕ) :
    pochhammerQuotient ![a, 1 + a / 2, -(n : K)] ![1, a / 2, 1 + a + (n : K)] n *
      ((ascPochhammer K n).eval (-(n : K)) * (ascPochhammer K n).eval ((n : K) + a)) =
      (n.factorial : K) * (ascPochhammer K n).eval (a + 1) := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  have hfac_n : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have ha2_ne : (ascPochhammer K n).eval (a / 2) ≠ 0 := by
    refine ascPochhammer_eval_ne_zero_of_forall (fun r hr ↦ ?_) n
    apply ha (2 * r); push_cast; linear_combination 2 * hr
  have hden_n : (ascPochhammer K n).eval (1 + a + (n : K)) ≠ 0 := by
    refine ascPochhammer_eval_ne_zero_of_forall (fun r hr ↦ ?_) n
    apply ha (n + r + 1); push_cast; linear_combination hr
  have hquot :
      pochhammerQuotient ![a, 1 + a / 2, -(n : K)] ![1, a / 2, 1 + a + (n : K)] n =
        (ascPochhammer K n).eval a * ((a + 2 * (n : K)) / a) *
          (ascPochhammer K n).eval (-(n : K)) /
          ((n.factorial : K) * (ascPochhammer K n).eval (1 + a + (n : K))) := by
    rw [pochhammerQuotient_def, Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, ascPochhammer_eval_one_eq_factorial]
    rw [← ascPochhammer_eval_half_ratio ha n]
    field_simp [ha2_ne, hfac_n, hden_n]
  have hprod_a : (ascPochhammer K n).eval a * (ascPochhammer K n).eval ((n : K) + a) =
      (ascPochhammer K (2 * n)).eval a := by
    rw [two_mul, Hypergeometric.ascPochhammer_eval_add, add_comm (n : K) a]
  have hprod_a1 : (ascPochhammer K n).eval (a + 1) * (ascPochhammer K n).eval (1 + a + (n : K)) =
      (ascPochhammer K (2 * n)).eval (a + 1) := by
    rw [two_mul, Hypergeometric.ascPochhammer_eval_add, add_comm 1 a]
  have hshift : a * (ascPochhammer K (2 * n)).eval (a + 1) =
      (a + 2 * (n : K)) * (ascPochhammer K (2 * n)).eval a := by
    have h1 := Hypergeometric.ascPochhammer_eval_succ_left (2 * n) a
    have h2 := ascPochhammer_succ_eval (2 * n) a
    push_cast at h2
    linear_combination h1.symm + h2
  have hneg_sq : (ascPochhammer K n).eval (-(n : K)) ^ 2 = (n.factorial : K) ^ 2 := by
    rw [ascPochhammer_eval_neg_self, mul_pow]
    have hsign : ((-1 : K) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hsign, one_mul]
  rw [hquot]
  field_simp [ha0, hfac_n, hden_n]
  calc (ascPochhammer K n).eval a * (a + 2 * (n : K)) *
        (ascPochhammer K n).eval (-(n : K)) ^ 2 * (ascPochhammer K n).eval ((n : K) + a)
      = (ascPochhammer K n).eval (-(n : K)) ^ 2 *
          ((a + 2 * (n : K)) *
            ((ascPochhammer K n).eval a * (ascPochhammer K n).eval ((n : K) + a))) := by ring
    _ = (n.factorial : K) ^ 2 *
          ((a + 2 * (n : K)) * (ascPochhammer K (2 * n)).eval a) := by rw [hneg_sq, hprod_a]
    _ = (n.factorial : K) ^ 2 *
          (a * (ascPochhammer K (2 * n)).eval (a + 1)) := by rw [← hshift]
    _ = (n.factorial : K) ^ 2 *
          (a * ((ascPochhammer K n).eval (a + 1) *
            (ascPochhammer K n).eval (1 + a + (n : K)))) := by rw [← hprod_a1]
    _ = a * (n.factorial : K) ^ 2 * (ascPochhammer K n).eval (1 + a + (n : K)) *
          (ascPochhammer K n).eval (a + 1) := by ring

/-- **Mishev's transform inversion over a characteristic-zero field**: for any sequence
`x : ℕ → K` and parameter `a ∈ K \ {0, -1, -2, ...}`, every term `x n` is recovered from
`mishevTransform a x k` (`0 ≤ k ≤ n`). -/
theorem mishev_inversion_field {K : Type*} [Field K] [CharZero K]
    (x : ℕ → K) {a : K} (ha : ∀ m : ℕ, a ≠ -(m : K)) (n : ℕ) :
    x n = (1 / ((n.factorial : K) * (ascPochhammer K n).eval (a + 1))) *
      ∑ k ∈ range (n + 1),
        pochhammerQuotient ![a, 1 + a / 2, -(n : K)] ![1, a / 2, 1 + a + (n : K)] k *
          mishevTransform a x k := by
  have hfac_n : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have ha1_ne : (ascPochhammer K n).eval (a + 1) ≠ 0 := by
    refine ascPochhammer_eval_ne_zero_of_forall (fun r hr ↦ ?_) n
    apply ha (r + 1); push_cast; linear_combination hr
  have hpre_ne : (n.factorial : K) * (ascPochhammer K n).eval (a + 1) ≠ 0 :=
    mul_ne_zero hfac_n ha1_ne
  let w : ℕ → K := fun k ↦
    pochhammerQuotient ![a, 1 + a / 2, -(n : K)] ![1, a / 2, 1 + a + (n : K)] k
  have hswap :
      ∑ k ∈ range (n + 1), w k * mishevTransform a x k =
        ∑ ℓ ∈ range (n + 1),
          (∑ k ∈ Icc ℓ n, w k *
            ((ascPochhammer K ℓ).eval (-(k : K)) *
              (ascPochhammer K ℓ).eval ((k : K) + a))) * x ℓ := by
    have h1 : ∀ k ∈ range (n + 1),
        w k * mishevTransform a x k =
          ∑ ℓ ∈ range (n + 1),
            if ℓ ≤ k then
              w k * ((ascPochhammer K ℓ).eval (-(k : K)) *
                (ascPochhammer K ℓ).eval ((k : K) + a)) * x ℓ
            else 0 := by
      intro k hk
      rw [mishevTransform_def, mul_sum, ← sum_filter]
      have hfilt : (range (n + 1)).filter (fun ℓ ↦ ℓ ≤ k) = range (k + 1) := by
        ext ℓ; simp only [mem_filter, mem_range] at hk ⊢; omega
      rw [hfilt]
      exact sum_congr rfl fun ℓ _ ↦ by ring
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [← sum_filter, sum_mul]
    have hfilt : (range (n + 1)).filter (fun k ↦ ℓ ≤ k) = Icc ℓ n := by
      ext k; simp only [mem_filter, mem_range, mem_Icc] at hℓ ⊢; omega
    rw [hfilt]
  have heval :
      ∑ ℓ ∈ range (n + 1),
        (∑ k ∈ Icc ℓ n, w k *
          ((ascPochhammer K ℓ).eval (-(k : K)) *
            (ascPochhammer K ℓ).eval ((k : K) + a))) * x ℓ =
      ((n.factorial : K) * (ascPochhammer K n).eval (a + 1)) * x n := by
    rw [sum_eq_single n]
    · simp only [Icc_self, sum_singleton]
      rw [mishev_diag ha n]
    · intro ℓ hℓ hℓne
      have hℓn : ℓ < n := by rw [mem_range] at hℓ; omega
      rw [mishev_off_diag ha hℓn, zero_mul]
    · intro hn; exact absurd (self_mem_range_succ n) hn
  rw [hswap, heval]
  field_simp [hpre_ne]

/-- **Mishev's transform inversion over `ℂ`**: for any complex sequence `(x_n)` and
`a ∈ ℂ \ {0, -1, -2, ...}`, every term `x n` is recovered from the inner transform
`∑_{ℓ=0}^k (-k)_ℓ (k + a)_ℓ x_ℓ`. -/
theorem mishev_inversion (x : ℕ → ℂ) {a : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) (n : ℕ) :
    x n = (1 / ((n.factorial : ℂ) * (ascPochhammer ℂ n).eval (a + 1))) *
      ∑ k ∈ range (n + 1),
        pochhammerQuotient ![a, 1 + a / 2, -(n : ℂ)] ![1, a / 2, 1 + a + (n : ℂ)] k *
          ∑ ℓ ∈ range (k + 1),
            (ascPochhammer ℂ ℓ).eval (-(k : ℂ)) * (ascPochhammer ℂ ℓ).eval ((k : ℂ) + a) * x ℓ :=
  mishev_inversion_field x ha n

/-! ### 3. Inner `₂F₁(1)` Evaluation and Terminating `₄F₃(-1)` Identities -/

/-- For `x_ℓ = 1 / (ℓ! (b)_ℓ)`, Mishev's transform evaluates via Chu–Vandermonde to
`(-1)^k (a - b + 1)_k / (b)_k`. -/
theorem mishevTransform_inv_factorial_mul_pochhammer {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K]
    (a : K) {b : K} (hb : ∀ m : ℕ, b + (m : K) ≠ 0) (k : ℕ) :
    mishevTransform a (fun ℓ ↦ 1 / ((ℓ.factorial : K) * (ascPochhammer K ℓ).eval b)) k =
      (-1 : K) ^ k * (ascPochhammer K k).eval (a - b + 1) / (ascPochhammer K k).eval b := by
  have hcv := ordinaryHypergeometric_neg_natCast_one (𝕂 := K) k ((k : K) + a)
    (fun r _ ↦ hb r)
  have htsum : ordinaryHypergeometric (-(k : K)) ((k : K) + a) b (1 : K) =
      mishevTransform a (fun ℓ ↦ 1 / ((ℓ.factorial : K) * (ascPochhammer K ℓ).eval b)) k := by
    rw [ordinaryHypergeometric_eq_tsum, mishevTransform_def]
    dsimp only
    rw [tsum_eq_sum (s := range (k + 1))]
    · refine sum_congr rfl fun ℓ _ ↦ ?_
      rw [one_pow, smul_eq_mul, mul_one]
      ring
    · intro ℓ hℓ
      have hlt : k < ℓ := by rw [mem_range] at hℓ; omega
      simp [ascPochhammer_eval_neg_natCast_of_lt hlt]
  rw [← htsum, hcv]
  have hrefl := Hypergeometric.ascPochhammer_eval_one_sub_sub_nat k (a - b + 1)
  have harg : (1 : K) - (a - b + 1) - (k : K) = b - ((k : K) + a) := by ring
  rw [harg] at hrefl
  rw [hrefl]

/-- Specialization `b = 1` (`x_ℓ = 1 / (ℓ!)^2`): the inner sum evaluates to `(-1)^k (a)_k / k!`. -/
theorem mishevTransform_inv_sq_factorial (a : ℂ) (k : ℕ) :
    mishevTransform a (fun ℓ ↦ 1 / ((ℓ.factorial : ℂ) ^ 2)) k =
      (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval a / (k.factorial : ℂ) := by
  have hb : ∀ m : ℕ, (1 : ℂ) + (m : ℂ) ≠ 0 := fun m ↦ by
    rw [add_comm]; exact Nat.cast_add_one_ne_zero m
  have h := mishevTransform_inv_factorial_mul_pochhammer a hb k
  have heq : (fun ℓ : ℕ ↦ 1 / ((ℓ.factorial : ℂ) ^ 2)) =
      (fun ℓ : ℕ ↦ 1 / ((ℓ.factorial : ℂ) * (ascPochhammer ℂ ℓ).eval (1 : ℂ))) := by
    funext ℓ
    rw [ascPochhammer_eval_one_eq_factorial, sq]
  rw [heq, h, ascPochhammer_eval_one_eq_factorial]
  ring_nf

/-- Infinite-series form of the inner sum for `x_ℓ = 1 / (ℓ!)^2`:
`∑' ℓ, (-k)_ℓ (k + a)_ℓ / (ℓ!)^2 = (-1)^k (a)_k / k!`. -/
theorem tsum_inv_sq_factorial_eq (a : ℂ) (k : ℕ) :
    (∑' ℓ : ℕ, (ascPochhammer ℂ ℓ).eval (-(k : ℂ)) * (ascPochhammer ℂ ℓ).eval ((k : ℂ) + a) /
      ((ℓ.factorial : ℂ) ^ 2)) =
      (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval a / (k.factorial : ℂ) := by
  rw [tsum_eq_sum (s := range (k + 1))]
  · rw [← mishevTransform_inv_sq_factorial a k, mishevTransform_def]
    exact sum_congr rfl fun ℓ _ ↦ by ring
  · intro ℓ hℓ
    have hlt : k < ℓ := by rw [mem_range] at hℓ; omega
    simp [ascPochhammer_eval_neg_natCast_of_lt hlt]

/-- **Terminating three-parameter `₄F₃(-1)` evaluation over a topological field of characteristic
zero**: for `n : ℕ`, `a ∉ {0, -1, -2, ...}`, and `b ∉ {0, -1, -2, ...}`,
`₄F₃[a, -n, a/2 + 1, a - b + 1; b, a/2, 1 + a + n; -1] = (a + 1)_n / (b)_n`. -/
theorem terminating_fourThree_eval_field {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K]
    {a b : K} (ha : ∀ m : ℕ, a ≠ -(m : K)) (hb : ∀ m : ℕ, b + (m : K) ≠ 0) (n : ℕ) :
    Hypergeometric.terminatingGeneralized n
        ![a, -(n : K), a / 2 + 1, a - b + 1] ![b, a / 2, 1 + a + (n : K)] (-1 : K) =
      (ascPochhammer K n).eval (a + 1) / (ascPochhammer K n).eval b := by
  let x : ℕ → K := fun ℓ ↦ 1 / ((ℓ.factorial : K) * (ascPochhammer K ℓ).eval b)
  have hinv := mishev_inversion_field x ha n
  have hfac_n : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have ha1_ne : (ascPochhammer K n).eval (a + 1) ≠ 0 := by
    refine ascPochhammer_eval_ne_zero_of_forall (fun r hr ↦ ?_) n
    apply ha (r + 1); push_cast; linear_combination hr
  have hb_ne : (ascPochhammer K n).eval b ≠ 0 := ascPochhammer_eval_ne_zero_of_forall hb n
  have hpre : (n.factorial : K) * (ascPochhammer K n).eval (a + 1) ≠ 0 :=
    mul_ne_zero hfac_n ha1_ne
  have hsum_eq :
      ∑ k ∈ range (n + 1),
        pochhammerQuotient ![a, 1 + a / 2, -(n : K)] ![1, a / 2, 1 + a + (n : K)] k *
          mishevTransform a x k =
      Hypergeometric.terminatingGeneralized n
        ![a, -(n : K), a / 2 + 1, a - b + 1] ![b, a / 2, 1 + a + (n : K)] (-1 : K) := by
    rw [Hypergeometric.terminatingGeneralized_def]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mishevTransform_inv_factorial_mul_pochhammer a hb k, pochhammerQuotient_def,
      Hypergeometric.generalizedCoeff_def]
    rw [Fin.prod_univ_four, Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      ascPochhammer_eval_one_eq_factorial, add_comm (1 : K) (a / 2)]
    ring
  rw [hsum_eq] at hinv
  have hxn : x n = 1 / ((n.factorial : K) * (ascPochhammer K n).eval b) := rfl
  rw [hxn] at hinv
  have hmul := congrArg (fun t ↦ ((n.factorial : K) * (ascPochhammer K n).eval (a + 1)) * t) hinv
  rw [← mul_assoc, mul_one_div_cancel hpre, one_mul] at hmul
  rw [← hmul]
  field_simp [hfac_n, hb_ne]

/-- Complex terminating `₄F₃(-1)` evaluation (expressed via `Hypergeometric.generalized`). -/
theorem terminating_fourThree_eval_complex {a b : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ))
    (hb : ∀ m : ℕ, b + (m : ℂ) ≠ 0) (n : ℕ) :
    Hypergeometric.generalized
        ![a, -(n : ℂ), a / 2 + 1, a - b + 1] ![b, a / 2, 1 + a + (n : ℂ)] (-1 : ℂ) =
      (ascPochhammer ℂ n).eval (a + 1) / (ascPochhammer ℂ n).eval b := by
  have hterm :
      Hypergeometric.terminatingGeneralized n
          ![a, -(n : ℂ), a / 2 + 1, a - b + 1] ![b, a / 2, 1 + a + (n : ℂ)] (-1 : ℂ) =
        Hypergeometric.generalized
          ![a, -(n : ℂ), a / 2 + 1, a - b + 1] ![b, a / 2, 1 + a + (n : ℂ)] (-1 : ℂ) :=
    Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := (1 : Fin 4)) _ _ rfl
  rw [← hterm]
  exact terminating_fourThree_eval_field ha hb n

/-- Terminating generalized Zeilberger `₄F₃(-1)` identity (`b = 1` specialization):
`₄F₃[a, a, -n, 1 + a/2; 1, a/2, n + a + 1; -1] = (a + 1)_n / n!` for `n : ℕ`. -/
theorem terminating_generalizedZeilberger {a : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) (n : ℕ) :
    Hypergeometric.generalized
        ![a, a, -(n : ℂ), 1 + a / 2] ![1, a / 2, (n : ℂ) + a + 1] (-1 : ℂ) =
      (ascPochhammer ℂ n).eval (a + 1) / (n.factorial : ℂ) := by
  have hb : ∀ m : ℕ, (1 : ℂ) + (m : ℂ) ≠ 0 := fun m ↦ by
    rw [add_comm]; exact Nat.cast_add_one_ne_zero m
  have h := terminating_fourThree_eval_complex ha hb n
  have hperm :
      Hypergeometric.generalized
          ![a, a, -(n : ℂ), 1 + a / 2] ![1, a / 2, (n : ℂ) + a + 1] (-1 : ℂ) =
        Hypergeometric.generalized
          ![a, -(n : ℂ), a / 2 + 1, a - 1 + 1] ![1, a / 2, 1 + a + (n : ℂ)] (-1 : ℂ) := by
    rw [Hypergeometric.generalized_def, Hypergeometric.generalized_def]
    refine tsum_congr fun k ↦ ?_
    rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def]
    rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have h1 : (1 : ℂ) + a / 2 = a / 2 + 1 := by ring
    have h2 : a - 1 + 1 = a := by ring
    have h3 : (n : ℂ) + a + 1 = 1 + a + (n : ℂ) := by ring
    rw [h1, h2, h3]
    ring
  rw [hperm, h, ascPochhammer_eval_one_eq_factorial]

/-- Setting `x_ℓ = y^ℓ / (1)_ℓ^2` in Mishev's transform (`§3.2`, closing remark) writes the inner
sum `L_a(x)_k` as the Jacobi polynomial `P_k^{(0, a - 1)}(1 - 2 y)`. -/
theorem mishevTransform_pow_div_sq_factorial {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (a y : K) (k : ℕ) :
    mishevTransform a (fun ℓ ↦ y ^ ℓ / ((ascPochhammer K ℓ).eval 1) ^ 2) k =
      (Polynomial.jacobiPoly K 0 (a - 1) k).eval (1 - 2 * y) := by
  have hα : ∀ r < k, (0 : K) + 1 + (r : K) ≠ 0 := fun r _ ↦ by
    rw [zero_add, add_comm, ← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (Nat.add_one_ne_zero r)
  have hjac := Polynomial.jacobiPoly_eval_eq_ordinaryHypergeometric (K := K) 0 (a - 1) k hα
    (1 - 2 * y)
  have hch : Ring.choose ((0 : K) + (k : K)) k = 1 := by
    rw [zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
  rw [hch, one_mul] at hjac
  have hx : (1 - (1 - 2 * y)) / 2 = y := by ring
  have hba : (k : K) + 0 + (a - 1) + 1 = (k : K) + a := by ring
  have h1 : (0 : K) + 1 = 1 := zero_add 1
  rw [hx, hba, h1] at hjac
  rw [hjac, ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [tsum_eq_sum (s := range (k + 1)), mishevTransform_def]
  · refine sum_congr rfl fun ℓ _ ↦ ?_
    rw [ascPochhammer_eval_one_eq_factorial, smul_eq_mul, sq]
    ring
  · intro ℓ hℓ
    have hlt : k < ℓ := by rw [mem_range] at hℓ; omega
    simp [ascPochhammer_eval_neg_natCast_of_lt hlt]

end Papers.arxiv_2212_13305
