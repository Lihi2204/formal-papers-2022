/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anwesh Ray, "Remarks on Catalan's equation
   over function fields", arXiv:2206.14027 (v1), https://arxiv.org/abs/2206.14027v1, DOI:
   https://doi.org/10.1016/j.ffa.2023.102271. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2206_14027.DivisorDescent
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

import Mathlib.Algebra.CharP.Lemmas
import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower

/-!
# Catalan's Equation over Global Function Fields

This module proves the main results of Anwesh Ray, *Remarks on Catalan's equation over function
fields* (`arXiv:2206.14027`):

* `Papers.arxiv_2206_14027.catalan_no_nonconstant_solution_prime` and
  `Papers.arxiv_2206_14027.catalan_no_nonconstant_solution` (Section 1, Theorem `\ref{main}`):
  under the non-characteristic and cyclotomic class-number conditions, there are no non-constant
  solutions in `\mathcal{O}_F` to `X^p - Y^q = 1` or `X^m - Y^n = 1`.
* `Papers.arxiv_2206_14027.cyclotomicClassNumber_ratFunc` and
  `Papers.arxiv_2206_14027.ratFunc_catalan_no_nonconstant_solution` (Section 1, line 227):
  specialization to rational function fields `k(T)` via `h_{k(\mu_m)(T)} = 1`.
* `Papers.arxiv_2206_14027.exists_nonconstant_ringOfIntegers`,
  `Papers.arxiv_2206_14027.catalan_characteristic_prime_nonconstant_solutions_left`, and
  `Papers.arxiv_2206_14027.catalan_characteristic_prime_nonconstant_solutions_right` (Section 2,
  Remark `\ref{remark}`): non-constant solutions always exist when `p = \ell` or `q = \ell`.

Formal counterexamples and repairs for the two source discrepancies
(`README.md#formalization-notes`), together with
concrete joint-hypothesis satisfaction witnesses on `\mathbb{F}_2(T)` and `\mathbb{F}_3(T)`,
are provided in `Papers.arxiv_2206_14027.ErrataAndWitnesses`.

## Main declarations

* `Papers.arxiv_2206_14027.catalan_no_nonconstant_solution_prime`
* `Papers.arxiv_2206_14027.catalan_no_nonconstant_solution`
* `Papers.arxiv_2206_14027.cyclotomicClassNumber_ratFunc`
* `Papers.arxiv_2206_14027.ratFunc_catalan_no_nonconstant_solution`
* `Papers.arxiv_2206_14027.exists_nonconstant_ringOfIntegers`
* `Papers.arxiv_2206_14027.catalan_characteristic_prime_nonconstant_solutions_left`
* `Papers.arxiv_2206_14027.catalan_characteristic_prime_nonconstant_solutions_right`

## Source correspondence

* `main.tex` (Section 1, lines 217–227; Section 2, lines 258–295):
  Theorem `\label{main}`, Remark `\label{remark}`, and the rational-function-field specialization.

## Formalization Notes

* Discrepancy counterexamples and repairs are formalized in
  `Papers.arxiv_2206_14027.ErrataAndWitnesses` and documented in
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Polynomial TauCeti TauCeti.Place
open scoped IntermediateField

namespace Papers.arxiv_2206_14027

open scoped Papers.arxiv_2206_14027

section MainTheoremHelpers

private lemma natCast_ne_zero_of_ne_char {k : Type*} [Field k] [Finite k] {ℓ p : ℕ}
    [CharP k ℓ] (hp : p.Prime) (hpℓ : p ≠ ℓ) : (p : k) ≠ 0 := by
  intro h0
  rw [CharP.cast_eq_zero_iff k ℓ] at h0
  exact hpℓ ((Nat.Prime.dvd_iff_eq hp (CharP.char_is_prime k ℓ).ne_one).mp h0)

private lemma mem_range_of_pow_mem_range {k F : Type*} [Field k] [Field F] [Algebra k F]
    {P_inf : Place k F} (hP_inf : P_inf.degree = 1) {z : F} {m : ℕ} (hm : 0 < m)
    (hzm : z ^ m ∈ Set.range (algebraMap k F)) :
    z ∈ Set.range (algebraMap k F) := by
  obtain ⟨c, hc⟩ := hzm
  have hex : IsIntegrallyClosedIn k F := P_inf.isIntegrallyClosedIn_of_degree_eq_one hP_inf
  have hpoly : (Polynomial.X ^ m - Polynomial.C c : Polynomial k) ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
    exact hm.ne' hdeg
  have halg : IsAlgebraic k z := ⟨_, hpoly, by simp [hc]⟩
  exact hex.algebraMap_eq_of_integral halg.isIntegral

private lemma mem_range_algebraMap_of_pow_sub_pow_eq_constant {k F : Type*}
    [Field k] [Finite k] {ℓ : ℕ} [CharP k ℓ] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {P_inf : Place k F} (hP_inf : P_inf.degree = 1)
    {q : ℕ} (hq : q.Prime) (hqℓ : q ≠ ℓ) {α₀ α₁ : constExtField k F}
    (hα₀ : α₀ ∈ extRingOfIntegers k F P_inf) (hα₁ : α₁ ∈ extRingOfIntegers k F P_inf)
    {d : constClosure k F} (hd0 : d ≠ 0)
    (hdiff : α₀ ^ q - α₁ ^ q = algebraMap (constClosure k F) (constExtField k F) d) :
    α₁ ∈ Set.range (algebraMap (constClosure k F) (constExtField k F)) := by
  let A := extRingOfIntegers k F P_inf
  have hdvd : (⟨α₀, hα₀⟩ - ⟨α₁, hα₁⟩ : A) ∣ (⟨α₀, hα₀⟩ : A) ^ q - (⟨α₁, hα₁⟩ : A) ^ q :=
    sub_dvd_pow_sub_pow (⟨α₀, hα₀⟩ : A) (⟨α₁, hα₁⟩ : A) q
  obtain ⟨w, hw⟩ := hdvd
  have hmul : (α₀ - α₁) * (w : constExtField k F) =
      algebraMap (constClosure k F) (constExtField k F) d := by
    have hcoe := congrArg (fun x : A ↦ (x : constExtField k F)) hw
    simpa [← hdiff] using hcoe.symm
  have hd_ne : algebraMap (constClosure k F) (constExtField k F) d ≠ 0 := by simpa using hd0
  have hdiff_ne : α₀ - α₁ ≠ 0 := fun h0 ↦ hd_ne (by rw [← hmul, h0, zero_mul])
  have hw_ne : (w : constExtField k F) ≠ 0 := fun h0 ↦ hd_ne (by rw [← hmul, h0, mul_zero])
  have hord_sum :
      infPoleOrder hF hP_inf (α₀ - α₁) + infPoleOrder hF hP_inf (w : constExtField k F) = 0 := by
    rw [← infPoleOrder_mul hF hP_inf hdiff_ne hw_ne, hmul,
      infPoleOrder_eq_zero_iff_mem_range_algebraMap hF hP_inf
        (Subalgebra.algebraMap_mem _ d) hd_ne]
    exact ⟨d, rfl⟩
  have hdiff_nonneg := (infPoleOrder_nonneg_and_pos_iff hF hP_inf (sub_mem hα₀ hα₁) hdiff_ne).1
  have hw_nonneg := (infPoleOrder_nonneg_and_pos_iff hF hP_inf w.2 hw_ne).1
  have hdiff_zero : infPoleOrder hF hP_inf (α₀ - α₁) = 0 := by omega
  obtain ⟨c, hc⟩ := (infPoleOrder_eq_zero_iff_mem_range_algebraMap hF hP_inf
    (sub_mem hα₀ hα₁) hdiff_ne).mp hdiff_zero
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hdiff_ne
    simpa using hc.symm
  have hadd : (α₁ + algebraMap (constClosure k F) (constExtField k F) c) ^ q - α₁ ^ q =
      algebraMap (constClosure k F) (constExtField k F) d := by
    rwa [hc, add_sub_cancel]
  exact mem_range_algebraMap_of_add_pow_sub_pow_eq hq hqℓ hc0 hadd

private lemma catalan_first_case {k F : Type*} [Field k] [Finite k] {ℓ : ℕ} [CharP k ℓ]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) {P_inf : Place k F}
    (hP_inf : P_inf.degree = 1) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpℓ : p ≠ ℓ) (hqℓ : q ≠ ℓ) (hpq : p ≠ q) (hq_ndvd : ¬ q ∣ cyclotomicClassNumber hF p)
    {X Y : F} (hXA : X ∈ ringOfIntegers P_inf) (heq : X ^ p - Y ^ q = 1) :
    X ∈ Set.range (algebraMap k F) ∧ Y ∈ Set.range (algebraMap k F) := by
  suffices hX : X ∈ Set.range (algebraMap k F) by
    have hYq : Y ^ q ∈ Set.range (algebraMap k F) := by
      obtain ⟨c, hc⟩ := hX
      refine ⟨c ^ p - 1, ?_⟩
      rw [map_sub, map_pow, map_one, hc]
      linear_combination heq
    exact ⟨hX, mem_range_of_pow_mem_range hP_inf hq.pos hYq⟩
  by_contra hX_nc
  have hp_ne : (p : k) ≠ 0 := natCast_ne_zero_of_ne_char hp hpℓ
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_kappaCyclotomic (F := F) p hp_ne
  let E := cycExtField k F p
  let Z : E := algebraMap F E X
  let v : E := algebraMap F E Y
  let a : Fin p → kappaCyclotomic k F p := fun j ↦ -(ζ ^ (j : ℕ))
  have ha_inj : Function.Injective a := by
    intro i j hij
    have hpow : ζ ^ (i : ℕ) = ζ ^ (j : ℕ) := neg_inj.mp hij
    exact Fin.ext (hζ.pow_inj i.isLt j.isLt hpow)
  let ζ_E : E := algebraMap (kappaCyclotomic k F p) E ζ
  have hζ_E : IsPrimitiveRoot ζ_E p :=
    hζ.map_of_injective (algebraMap (kappaCyclotomic k F p) E).injective
  have hprod : ∏ j : Fin p, (Z + algebraMap (kappaCyclotomic k F p) E (a j)) = v ^ q := by
    have hpoly := congrArg (Polynomial.eval Z) (X_pow_sub_one_eq_fin_prod hp.pos hζ_E)
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at hpoly
    have heq_E : Z ^ p - 1 = v ^ q := by
      have hmap := congrArg (algebraMap F E) heq
      simp only [map_sub, map_pow, map_one] at hmap
      linear_combination hmap
    rw [← heq_E, hpoly]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [a, ζ_E, sub_eq_add_neg]
  have hZA : (Z : constExtField k F) ∈ extRingOfIntegers k F P_inf :=
    algebraMap_mem_extRingOfIntegers hXA
  have hZ_nc : (Z : constExtField k F) ∉
      Set.range (algebraMap (constClosure k F) (constExtField k F)) := by
    have hZcoe : (Z : constExtField k F) = algebraMap F (constExtField k F) X := rfl
    rwa [hZcoe, algebraMap_mem_range_iff hF hP_inf]
  have hpow := exists_mem_extRingOfIntegers_pow_eq_of_prod_eq_pow hF hP_inf hp hq hpq hq_ndvd
    hZA hZ_nc ha_inj hprod
  obtain ⟨α₀, hα₀A, hα₀_eq⟩ := hpow ⟨0, hp.pos⟩
  obtain ⟨α₁, hα₁A, hα₁_eq⟩ := hpow ⟨1, hp.one_lt⟩
  have hdiff : α₀ ^ q - α₁ ^ q = algebraMap (constClosure k F) (constExtField k F)
      ((ζ : constClosure k F) - 1) := by
    have h0 : (Z : constExtField k F) +
        algebraMap (kappaCyclotomic k F p) (constExtField k F) (a ⟨0, hp.pos⟩) =
        (Z : constExtField k F) - 1 := by
      simp [a, sub_eq_add_neg]
    have h1 : (Z : constExtField k F) +
        algebraMap (kappaCyclotomic k F p) (constExtField k F) (a ⟨1, hp.one_lt⟩) =
        (Z : constExtField k F) -
          algebraMap (constClosure k F) (constExtField k F) (ζ : constClosure k F) := by
      rw [IsScalarTower.algebraMap_apply (kappaCyclotomic k F p) (constClosure k F)
        (constExtField k F)]
      simp [a, sub_eq_add_neg]
    rw [← hα₀_eq, ← hα₁_eq, h0, h1, map_sub, map_one]
    ring
  have hζ_ne : (ζ : constClosure k F) - 1 ≠ 0 := by
    intro h0
    exact hζ.ne_one hp.one_lt (Subtype.ext (sub_eq_zero.mp h0))
  have hα₁_const := mem_range_algebraMap_of_pow_sub_pow_eq_constant hF hP_inf hq hqℓ
    hα₀A hα₁A hζ_ne hdiff
  have hZ_const : (Z : constExtField k F) ∈
      Set.range (algebraMap (constClosure k F) (constExtField k F)) := by
    obtain ⟨c, hc⟩ := hα₁_const
    refine ⟨c ^ q + (ζ : constClosure k F), ?_⟩
    have h1 : (Z : constExtField k F) -
        algebraMap (constClosure k F) (constExtField k F) (ζ : constClosure k F) =
        α₁ ^ q := by
      rw [← hα₁_eq, IsScalarTower.algebraMap_apply (kappaCyclotomic k F p) (constClosure k F)
        (constExtField k F)]
      simp [a, sub_eq_add_neg]
    rw [map_add, map_pow, hc, ← h1]
    ring
  exact hZ_nc hZ_const

private lemma catalan_p_eq_two_case {k F : Type*} [Field k] [Finite k] {ℓ : ℕ} [CharP k ℓ]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) {P_inf : Place k F}
    (hP_inf : P_inf.degree = 1) {q : ℕ} (hq : q.Prime) (h2ℓ : 2 ≠ ℓ) (hqℓ : q ≠ ℓ)
    (hq2 : q ≠ 2) (h2_ndvd : ¬ 2 ∣ cyclotomicClassNumber hF q)
    {X Y : F} (hYA : Y ∈ ringOfIntegers P_inf) (heq : X ^ 2 - Y ^ q = 1) :
    X ∈ Set.range (algebraMap k F) ∧ Y ∈ Set.range (algebraMap k F) := by
  suffices hY : Y ∈ Set.range (algebraMap k F) by
    have hX2 : X ^ 2 ∈ Set.range (algebraMap k F) := by
      obtain ⟨c, hc⟩ := hY
      refine ⟨c ^ q + 1, ?_⟩
      rw [map_add, map_pow, map_one, hc]
      linear_combination -heq
    exact ⟨mem_range_of_pow_mem_range hP_inf (by omega) hX2, hY⟩
  by_contra hY_nc
  have hq_ne : (q : k) ≠ 0 := natCast_ne_zero_of_ne_char hq hqℓ
  have hq_odd : Odd q := hq.odd_of_ne_two hq2
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_kappaCyclotomic (F := F) q hq_ne
  let E := cycExtField k F q
  let Z : E := algebraMap F E Y
  let v : E := algebraMap F E X
  let a : Fin q → kappaCyclotomic k F q := fun j ↦ ζ ^ (j : ℕ)
  have ha_inj : Function.Injective a :=
    fun i j hij ↦ Fin.ext (hζ.pow_inj i.isLt j.isLt hij)
  let ζ_E : E := algebraMap (kappaCyclotomic k F q) E ζ
  have hζ_E : IsPrimitiveRoot ζ_E q :=
    hζ.map_of_injective (algebraMap (kappaCyclotomic k F q) E).injective
  have hprod : ∏ j : Fin q, (Z + algebraMap (kappaCyclotomic k F q) E (a j)) = v ^ 2 := by
    have hpoly := congrArg (Polynomial.eval (-Z)) (X_pow_sub_one_eq_fin_prod hq.pos hζ_E)
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at hpoly
    have hneg_lhs : (-Z) ^ q - 1 = -(Z ^ q + 1) := by
      rw [hq_odd.neg_pow]
      ring
    have hneg_rhs : ∏ j : Fin q, (-Z - ζ_E ^ (j : ℕ)) =
        -(∏ j : Fin q, (Z + algebraMap (kappaCyclotomic k F q) E (a j))) := by
      have hterm : (fun j : Fin q ↦ -Z - ζ_E ^ (j : ℕ)) =
          fun j : Fin q ↦ -(Z + algebraMap (kappaCyclotomic k F q) E (a j)) := by
        ext j
        have ha_coe : algebraMap (kappaCyclotomic k F q) E (a j) = ζ_E ^ (j : ℕ) := by
          simp [a, ζ_E]
        rw [ha_coe, sub_eq_add_neg, neg_add]
      rw [hterm, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hq_odd.neg_one_pow,
        neg_one_mul]
    have hsum_eq : Z ^ q + 1 = ∏ j : Fin q, (Z + algebraMap (kappaCyclotomic k F q) E (a j)) :=
      neg_inj.mp (hneg_lhs.symm.trans (hpoly.trans hneg_rhs))
    have heq_E : v ^ 2 = Z ^ q + 1 := by
      have hmap := congrArg (algebraMap F E) heq
      simp only [map_sub, map_pow, map_one] at hmap
      linear_combination hmap
    exact hsum_eq.symm.trans heq_E.symm
  have hZA : (Z : constExtField k F) ∈ extRingOfIntegers k F P_inf :=
    algebraMap_mem_extRingOfIntegers hYA
  have hZ_nc : (Z : constExtField k F) ∉
      Set.range (algebraMap (constClosure k F) (constExtField k F)) := by
    have hZcoe : (Z : constExtField k F) = algebraMap F (constExtField k F) Y := rfl
    rwa [hZcoe, algebraMap_mem_range_iff hF hP_inf]
  have hpow := exists_mem_extRingOfIntegers_pow_eq_of_prod_eq_pow hF hP_inf hq Nat.prime_two
    hq2 h2_ndvd hZA hZ_nc ha_inj hprod
  obtain ⟨α₀, hα₀A, hα₀_eq⟩ := hpow ⟨0, hq.pos⟩
  obtain ⟨α₁, hα₁A, hα₁_eq⟩ := hpow ⟨1, hq.one_lt⟩
  have hdiff : α₀ ^ 2 - α₁ ^ 2 = algebraMap (constClosure k F) (constExtField k F)
      (1 - (ζ : constClosure k F)) := by
    have h0 : (Z : constExtField k F) +
        algebraMap (kappaCyclotomic k F q) (constExtField k F) (a ⟨0, hq.pos⟩) =
        (Z : constExtField k F) + 1 := by
      simp [a]
    have h1 : (Z : constExtField k F) +
        algebraMap (kappaCyclotomic k F q) (constExtField k F) (a ⟨1, hq.one_lt⟩) =
        (Z : constExtField k F) +
          algebraMap (constClosure k F) (constExtField k F) (ζ : constClosure k F) := by
      rw [IsScalarTower.algebraMap_apply (kappaCyclotomic k F q) (constClosure k F)
        (constExtField k F)]
      simp [a]
    rw [← hα₀_eq, ← hα₁_eq, h0, h1, map_sub, map_one]
    ring
  have hζ_ne : 1 - (ζ : constClosure k F) ≠ 0 := by
    intro h0
    exact hζ.ne_one hq.one_lt (Subtype.ext (sub_eq_zero.mp h0).symm)
  have hα₁_const := mem_range_algebraMap_of_pow_sub_pow_eq_constant hF hP_inf Nat.prime_two h2ℓ
    hα₀A hα₁A hζ_ne hdiff
  have hZ_const : (Z : constExtField k F) ∈
      Set.range (algebraMap (constClosure k F) (constExtField k F)) := by
    obtain ⟨c, hc⟩ := hα₁_const
    refine ⟨c ^ 2 - (ζ : constClosure k F), ?_⟩
    have h1 : (Z : constExtField k F) +
        algebraMap (constClosure k F) (constExtField k F) (ζ : constClosure k F) = α₁ ^ 2 := by
      rw [← hα₁_eq, IsScalarTower.algebraMap_apply (kappaCyclotomic k F q) (constClosure k F)
        (constExtField k F)]
      simp [a]
    rw [map_sub, map_pow, hc, ← h1]
    ring
  exact hZ_nc hZ_const

private lemma catalan_q_eq_two_case {k F : Type*} [Field k] [Finite k] {ℓ : ℕ} [CharP k ℓ]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) {P_inf : Place k F}
    (hP_inf : P_inf.degree = 1) {p : ℕ} (hp : p.Prime) (hpℓ : p ≠ ℓ) (h2ℓ : 2 ≠ ℓ)
    (hp2 : p ≠ 2) (hp_ndvd : ¬ p ∣ cyclotomicClassNumber hF 4)
    {X Y : F} (hYA : Y ∈ ringOfIntegers P_inf) (heq : X ^ p - Y ^ 2 = 1) :
    X ∈ Set.range (algebraMap k F) ∧ Y ∈ Set.range (algebraMap k F) := by
  suffices hY : Y ∈ Set.range (algebraMap k F) by
    have hXp : X ^ p ∈ Set.range (algebraMap k F) := by
      obtain ⟨c, hc⟩ := hY
      refine ⟨c ^ 2 + 1, ?_⟩
      rw [map_add, map_pow, map_one, hc]
      linear_combination -heq
    exact ⟨mem_range_of_pow_mem_range hP_inf hp.pos hXp, hY⟩
  by_contra hY_nc
  have h2_ne : (2 : k) ≠ 0 := natCast_ne_zero_of_ne_char Nat.prime_two h2ℓ
  have h4_ne : (4 : k) ≠ 0 := by
    have h4 : (4 : k) = 2 * 2 := by norm_num
    rw [h4]
    exact mul_ne_zero h2_ne h2_ne
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_kappaCyclotomic (F := F) 4 h4_ne
  have hη_sq : η ^ 2 = -1 := by
    have h4 : (η ^ 2) ^ 2 = 1 := by
      rw [← pow_mul]
      simpa using hη.pow_eq_one
    have hne : η ^ 2 ≠ 1 := hη.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have hmul : (η ^ 2 - 1) * (η ^ 2 + 1) = 0 := by linear_combination h4
    have hadd0 : η ^ 2 + 1 = 0 := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
    exact eq_neg_of_add_eq_zero_left hadd0
  have hη_ne_neg : η ≠ -η := by
    intro h
    have h2η : (2 : kappaCyclotomic k F 4) * η = 0 := by linear_combination h
    have h2_ne' : (2 : kappaCyclotomic k F 4) ≠ 0 := by
      intro h0
      have hmap0 : algebraMap k (kappaCyclotomic k F 4) 2 =
          algebraMap k (kappaCyclotomic k F 4) 0 := by
        simpa [map_ofNat] using h0
      exact h2_ne ((algebraMap k (kappaCyclotomic k F 4)).injective hmap0)
    exact (mul_ne_zero h2_ne' (hη.ne_zero (by omega))) h2η
  let E := cycExtField k F 4
  let Z : E := algebraMap F E Y
  let v : E := algebraMap F E X
  let a : Fin 2 → kappaCyclotomic k F 4 := fun j ↦ if j.1 = 0 then η else -η
  have ha_inj : Function.Injective a := by
    intro i j hij
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact False.elim (hη_ne_neg hij)
    | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (hη_ne_neg hij.symm)
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
  let η_E : E := algebraMap (kappaCyclotomic k F 4) E η
  have hη_E_sq : η_E ^ 2 = -1 := by
    rw [← map_pow, hη_sq, map_neg, map_one]
  have hprod : ∏ j : Fin 2, (Z + algebraMap (kappaCyclotomic k F 4) E (a j)) = v ^ p := by
    rw [Fin.prod_univ_two]
    have ha0 : algebraMap (kappaCyclotomic k F 4) E (a 0) = η_E := rfl
    have ha1 : algebraMap (kappaCyclotomic k F 4) E (a 1) = -η_E := by
      simp [a, η_E, map_neg]
    rw [ha0, ha1]
    have hlhs : (Z + η_E) * (Z + -η_E) = Z ^ 2 + 1 := by
      calc (Z + η_E) * (Z + -η_E) = Z ^ 2 - η_E ^ 2 := by ring
        _ = Z ^ 2 + 1 := by rw [hη_E_sq, sub_neg_eq_add]
    have heq_E : Z ^ 2 + 1 = v ^ p := by
      have hmap := congrArg (algebraMap F E) heq
      simp only [map_sub, map_pow, map_one] at hmap
      linear_combination -hmap
    exact hlhs.trans heq_E
  have hZA : (Z : constExtField k F) ∈ extRingOfIntegers k F P_inf :=
    algebraMap_mem_extRingOfIntegers hYA
  have hZ_nc : (Z : constExtField k F) ∉
      Set.range (algebraMap (constClosure k F) (constExtField k F)) := by
    have hZcoe : (Z : constExtField k F) = algebraMap F (constExtField k F) Y := rfl
    rwa [hZcoe, algebraMap_mem_range_iff hF hP_inf]
  have hpow := exists_mem_extRingOfIntegers_pow_eq_of_prod_eq_pow hF hP_inf Nat.prime_two hp
    hp2.symm hp_ndvd hZA hZ_nc ha_inj hprod
  obtain ⟨α₀, hα₀A, hα₀_eq⟩ := hpow 0
  obtain ⟨α₁, hα₁A, hα₁_eq⟩ := hpow 1
  have hdiff : α₀ ^ p - α₁ ^ p = algebraMap (constClosure k F) (constExtField k F)
      (2 * (η : constClosure k F)) := by
    have h0 : (Z : constExtField k F) +
        algebraMap (kappaCyclotomic k F 4) (constExtField k F) (a 0) =
        (Z : constExtField k F) +
          algebraMap (constClosure k F) (constExtField k F) (η : constClosure k F) := by
      rw [IsScalarTower.algebraMap_apply (kappaCyclotomic k F 4) (constClosure k F)
        (constExtField k F)]
      simp [a]
    have h1 : (Z : constExtField k F) +
        algebraMap (kappaCyclotomic k F 4) (constExtField k F) (a 1) =
        (Z : constExtField k F) -
          algebraMap (constClosure k F) (constExtField k F) (η : constClosure k F) := by
      rw [IsScalarTower.algebraMap_apply (kappaCyclotomic k F 4) (constClosure k F)
        (constExtField k F)]
      simp [a, sub_eq_add_neg]
    rw [← hα₀_eq, ← hα₁_eq, h0, h1, map_mul, map_ofNat]
    ring
  have h2η_ne : 2 * (η : constClosure k F) ≠ 0 := by
    intro h0
    apply hη_ne_neg
    apply Subtype.ext
    have hlin : (η : constClosure k F) = -(η : constClosure k F) := by linear_combination h0
    exact hlin
  have hα₁_const := mem_range_algebraMap_of_pow_sub_pow_eq_constant hF hP_inf hp hpℓ
    hα₀A hα₁A h2η_ne hdiff
  have hZ_const : (Z : constExtField k F) ∈
      Set.range (algebraMap (constClosure k F) (constExtField k F)) := by
    obtain ⟨c, hc⟩ := hα₁_const
    refine ⟨c ^ p + (η : constClosure k F), ?_⟩
    have h1 : (Z : constExtField k F) -
        algebraMap (constClosure k F) (constExtField k F) (η : constClosure k F) = α₁ ^ p := by
      rw [← hα₁_eq, IsScalarTower.algebraMap_apply (kappaCyclotomic k F 4) (constClosure k F)
        (constExtField k F)]
      simp [a, sub_eq_add_neg]
    rw [map_add, map_pow, hc, ← h1]
    ring
  exact hZ_nc hZ_const

end MainTheoremHelpers

section MainTheorem

/-- Over a global function field `F / k` of characteristic `ℓ` with a degree-one place `P_inf`,
if primes `p, q ≠ ℓ` satisfy `p ≠ q → ¬ q ∣ h_{F(\mu_p)} ∨ ¬ p ∣ h_{F(\mu_q)}` and
`q = 2 → p ≠ 2 → 2 ∣ h_{F(\mu_p)} → ¬ p ∣ h_{F(\mu_4)}`, then every solution
`(X, Y) ∈ \mathcal{O}_F^2` to `X^p - Y^q = 1` is constant (`X, Y ∈ k`). -/
theorem catalan_no_nonconstant_solution_prime {k F : Type*} [Field k] [Finite k] {ℓ : ℕ}
    [CharP k ℓ] [Field F] [Algebra k F] (hF : IsFunctionField k F) {P_inf : Place k F}
    (hP_inf : P_inf.degree = 1) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpℓ : p ≠ ℓ)
    (hqℓ : q ≠ ℓ)
    (hc2 : p ≠ q → ¬ q ∣ cyclotomicClassNumber hF p ∨ ¬ p ∣ cyclotomicClassNumber hF q)
    (hc3 : q = 2 → p ≠ 2 → q ∣ cyclotomicClassNumber hF p →
      ¬ p ∣ cyclotomicClassNumber hF 4)
    {X Y : F} (hXA : X ∈ ringOfIntegers P_inf) (hYA : Y ∈ ringOfIntegers P_inf)
    (heq : X ^ p - Y ^ q = 1) :
    X ∈ Set.range (algebraMap k F) ∧ Y ∈ Set.range (algebraMap k F) := by
  by_cases hpq : p = q
  · subst hpq
    have hY_const : algebraMap F (constExtField k F) Y ∈
        Set.range (algebraMap (constClosure k F) (constExtField k F)) := by
      refine mem_range_algebraMap_of_pow_sub_pow_eq_constant hF hP_inf hp hpℓ
        (algebraMap_mem_extRingOfIntegers hXA) (algebraMap_mem_extRingOfIntegers hYA)
        (d := 1) one_ne_zero ?_
      have hmap := congrArg (algebraMap F (constExtField k F)) heq
      simpa using hmap
    have hY : Y ∈ Set.range (algebraMap k F) := (algebraMap_mem_range_iff hF hP_inf).mp hY_const
    have hXp : X ^ p ∈ Set.range (algebraMap k F) := by
      obtain ⟨c, hc⟩ := hY
      refine ⟨c ^ p + 1, ?_⟩
      rw [map_add, map_pow, map_one, hc]
      linear_combination -heq
    exact ⟨mem_range_of_pow_mem_range hP_inf hp.pos hXp, hY⟩
  · rcases hc2 hpq with hq_ndvd | hp_ndvd
    · exact catalan_first_case hF hP_inf hp hq hpℓ hqℓ hpq hq_ndvd hXA heq
    · by_cases hq2 : q = 2
      · subst hq2
        by_cases h2_dvd : 2 ∣ cyclotomicClassNumber hF p
        · exact catalan_q_eq_two_case hF hP_inf hp hpℓ hqℓ hpq (hc3 rfl hpq h2_dvd) hYA heq
        · exact catalan_first_case hF hP_inf hp Nat.prime_two hpℓ hqℓ hpq h2_dvd hXA heq
      · by_cases hp2 : p = 2
        · subst hp2
          exact catalan_p_eq_two_case hF hP_inf hq hpℓ hqℓ (Ne.symm hpq) hp_ndvd hYA heq
        · have hp_odd : Odd p := hp.odd_of_ne_two hp2
          have hq_odd : Odd q := hq.odd_of_ne_two hq2
          have hswap_eq : (-Y) ^ q - (-X) ^ p = 1 := by
            rw [hq_odd.neg_pow, hp_odd.neg_pow]
            linear_combination heq
          have hswap := catalan_first_case hF hP_inf hq hp hqℓ hpℓ (Ne.symm hpq) hp_ndvd
            (neg_mem hYA) hswap_eq
          obtain ⟨cY, hcY⟩ := hswap.1
          obtain ⟨cX, hcX⟩ := hswap.2
          exact ⟨⟨-cX, by rw [map_neg, hcX, neg_neg]⟩, ⟨-cY, by rw [map_neg, hcY, neg_neg]⟩⟩

/-- General exponents: for `m, n > 1` divisible by primes `p ∣ m` and `q ∣ n` satisfying the
non-characteristic and cyclotomic class-number conditions, there are no non-constant solutions
`(X, Y) ∈ \mathcal{O}_F^2` to `X^m - Y^n = 1`. -/
theorem catalan_no_nonconstant_solution {k F : Type*} [Field k] [Finite k] {ℓ : ℕ} [CharP k ℓ]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) {P_inf : Place k F}
    (hP_inf : P_inf.degree = 1) {m n p q : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hp : p.Prime) (hq : q.Prime) (hpm : p ∣ m) (hqn : q ∣ n) (hpℓ : p ≠ ℓ) (hqℓ : q ≠ ℓ)
    (hc2 : p ≠ q → ¬ q ∣ cyclotomicClassNumber hF p ∨ ¬ p ∣ cyclotomicClassNumber hF q)
    (hc3 : q = 2 → p ≠ 2 → q ∣ cyclotomicClassNumber hF p →
      ¬ p ∣ cyclotomicClassNumber hF 4)
    {X Y : F} (hXA : X ∈ ringOfIntegers P_inf) (hYA : Y ∈ ringOfIntegers P_inf)
    (heq : X ^ m - Y ^ n = 1) :
    X ∈ Set.range (algebraMap k F) ∧ Y ∈ Set.range (algebraMap k F) := by
  obtain ⟨a, ha⟩ := hpm
  obtain ⟨b, hb⟩ := hqn
  have ha_pos : 0 < a := by
    by_contra h0
    have : a = 0 := by omega
    rw [this, mul_zero] at ha
    omega
  have hb_pos : 0 < b := by
    by_contra h0
    have : b = 0 := by omega
    rw [this, mul_zero] at hb
    omega
  have heq' : (X ^ a) ^ p - (Y ^ b) ^ q = 1 := by
    rw [← pow_mul, ← pow_mul, mul_comm a p, mul_comm b q, ← ha, ← hb]
    exact heq
  have hpow := catalan_no_nonconstant_solution_prime hF hP_inf hp hq hpℓ hqℓ hc2 hc3
    (pow_mem hXA a) (pow_mem hYA b) heq'
  exact ⟨mem_range_of_pow_mem_range hP_inf ha_pos hpow.1,
    mem_range_of_pow_mem_range hP_inf hb_pos hpow.2⟩

end MainTheorem

section RationalFunctionFieldSpecialization

private lemma classNumber_eq_one_of_adjoin_eq_top {K E : Type*} [Field K] [Field E] [Algebra K E]
    (hE : IsFunctionField K E) {x : E} (hx : Transcendental K x) (htop : K⟮x⟯ = ⊤) :
    Divisor.classNumber hE = 1 := by
  let e : RatFunc K ≃ₐ[K] E :=
    (RatFunc.algEquivOfTranscendental x hx).trans
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
  let eCl := Divisor.degreeZeroClassGroupEquivOfRingEquiv (RingEquiv.refl K) e.toRingEquiv
    e.commutes (IsFunctionField.ratFunc K) hE
  rw [Divisor.classNumber_def, ← Nat.card_congr eCl.toEquiv, ← Divisor.classNumber_def,
    Divisor.classNumber_ratFunc K]

/-- For every field `k` and every `m : \mathbb{N}`, the cyclotomic constant extension `k(T)(\mu_m)`
of the rational function field has degree-zero class number `1`. -/
theorem cyclotomicClassNumber_ratFunc (k : Type*) [Field k] (m : ℕ) :
    cyclotomicClassNumber (IsFunctionField.ratFunc k) m = 1 := by
  let K := kappaCyclotomic k (RatFunc k) m
  let E := cycExtField k (RatFunc k) m
  have hE_ff : IsFunctionField K E := isFunctionField_cycExtField (IsFunctionField.ratFunc k) m
  let _ : Algebra.IsAlgebraic (RatFunc k) E := isAlgebraic_cycExtField m
  have htop : K⟮algebraMap (RatFunc k) E RatFunc.X⟯ = ⊤ := by
    rw [← Set.image_singleton]
    exact adjoin_image_eq_top_of_constantCompositum_eq_top (S := {RatFunc.X})
      RatFunc.adjoin_X (constantCompositum_kappaCyclotomic_cycExtField_eq_top m)
  have hX_tr : Transcendental K (algebraMap (RatFunc k) E RatFunc.X) := by
    intro halg
    have halg_k : IsAlgebraic k (RatFunc.X : RatFunc k) :=
      ((IsFunctionField.ratFunc k).isAlgebraic_algebraMap_iff_isAlgebraic hE_ff).mp halg
    exact RatFunc.transcendental_X halg_k
  rw [cyclotomicClassNumber_def]
  exact classNumber_eq_one_of_adjoin_eq_top hE_ff hX_tr htop

/-- Over a rational function field `k(T)` with `k` finite of characteristic `ℓ`, there are no
non-constant polynomial solutions to `X^m - Y^n = 1` whenever `m, n > 1` each have a prime factor
distinct from `ℓ`. -/
theorem ratFunc_catalan_no_nonconstant_solution (k : Type*) [Field k] [Finite k] {ℓ : ℕ}
    [CharP k ℓ] {m n p q : ℕ} (hm : 1 < m) (hn : 1 < n) (hp : p.Prime) (hq : q.Prime)
    (hpm : p ∣ m) (hqn : q ∣ n) (hpℓ : p ≠ ℓ) (hqℓ : q ≠ ℓ) {X Y : RatFunc k}
    (hXA : X ∈ ringOfIntegers (Place.infty k)) (hYA : Y ∈ ringOfIntegers (Place.infty k))
    (heq : X ^ m - Y ^ n = 1) :
    X ∈ Set.range (algebraMap k (RatFunc k)) ∧ Y ∈ Set.range (algebraMap k (RatFunc k)) := by
  refine catalan_no_nonconstant_solution (IsFunctionField.ratFunc k) (Place.degree_infty k)
    hm hn hp hq hpm hqn hpℓ hqℓ ?_ ?_ hXA hYA heq
  · intro _
    left
    rw [cyclotomicClassNumber_ratFunc]
    exact hq.not_dvd_one
  · intro _ _ _
    rw [cyclotomicClassNumber_ratFunc]
    exact hp.not_dvd_one

end RationalFunctionFieldSpecialization

section CharacteristicPrimeNecessity

/-- Every global function field `F / k` and place `P_\infty` possesses a non-constant function in
`\mathcal{O}_F`. -/
theorem exists_nonconstant_ringOfIntegers {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P_inf : Place k F) :
    ∃ z ∈ ringOfIntegers P_inf, z ∉ Set.range (algebraMap k F) := by
  have hS : ({P_inf}ᶜ : Set (Place k F))ᶜ.Nonempty := ⟨P_inf, by simp⟩
  have hfrac : IsFractionRing ↥(ringOfIntegers P_inf) F := by
    rw [ringOfIntegers_def]
    exact isFractionRing_holomorphyRing hF hS
  obtain ⟨t, ht⟩ := hF.exists_transcendental
  obtain ⟨a, b, hb, htab⟩ := IsFractionRing.div_surjective (A := ↥(ringOfIntegers P_inf)) t
  by_cases ha : (a : F) ∈ Set.range (algebraMap k F)
  · by_cases hb_range : ((b : ↥(ringOfIntegers P_inf)) : F) ∈ Set.range (algebraMap k F)
    · obtain ⟨ca, hca⟩ := ha
      obtain ⟨cb, hcb⟩ := hb_range
      exfalso
      apply ht
      rw [← htab]
      change IsAlgebraic k ((a : F) / (b : F))
      rw [← hca, ← hcb, ← map_div₀]
      exact isAlgebraic_algebraMap (ca / cb)
    · exact ⟨b, b.2, hb_range⟩
  · exact ⟨a, a.2, ha⟩

/-- In characteristic `ℓ`, when `p = ℓ`, setting `X = 1 + z^q` and `Y = z^ℓ` for any non-constant
`z ∈ \mathcal{O}_F` gives a non-constant solution in `\mathcal{O}_F` to `X^ℓ - Y^q = 1`. -/
theorem catalan_characteristic_prime_nonconstant_solutions_left {k F : Type*} [Field k] [Finite k]
    {ℓ : ℕ} [CharP k ℓ] [Field F] [Algebra k F] {P_inf : Place k F}
    (hP_inf : P_inf.degree = 1) {q : ℕ} (hq : 0 < q) {z : F} (hzA : z ∈ ringOfIntegers P_inf)
    (hz_nc : z ∉ Set.range (algebraMap k F)) :
    (1 + z ^ q) ∈ ringOfIntegers P_inf ∧
      (z ^ ℓ) ∈ ringOfIntegers P_inf ∧
      (1 + z ^ q) ^ ℓ - (z ^ ℓ) ^ q = 1 ∧
      (1 + z ^ q) ∉ Set.range (algebraMap k F) ∧
      (z ^ ℓ) ∉ Set.range (algebraMap k F) := by
  have hℓ : ℓ.Prime := CharP.char_is_prime k ℓ
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hcharF : CharP F ℓ := charP_of_injective_algebraMap (algebraMap k F).injective ℓ
  refine ⟨add_mem (one_mem _) (pow_mem hzA _), pow_mem hzA _, ?_, ?_, ?_⟩
  · rw [add_pow_char, one_pow, ← pow_mul, ← pow_mul, mul_comm q ℓ, add_sub_cancel_right]
  · rintro ⟨c, hc⟩
    apply hz_nc
    refine mem_range_of_pow_mem_range hP_inf hq ⟨c - 1, ?_⟩
    rw [map_sub, map_one, hc]
    ring
  · intro hy
    exact hz_nc (mem_range_of_pow_mem_range hP_inf hℓ.pos hy)

/-- In characteristic `ℓ`, when `q = ℓ`, setting `X = z^ℓ` and `Y = z^p - 1` for any non-constant
`z ∈ \mathcal{O}_F` gives a non-constant solution in `\mathcal{O}_F` to `X^p - Y^ℓ = 1`. -/
theorem catalan_characteristic_prime_nonconstant_solutions_right {k F : Type*} [Field k] [Finite k]
    {ℓ : ℕ} [CharP k ℓ] [Field F] [Algebra k F] {P_inf : Place k F}
    (hP_inf : P_inf.degree = 1) {p : ℕ} (hp : 0 < p) {z : F} (hzA : z ∈ ringOfIntegers P_inf)
    (hz_nc : z ∉ Set.range (algebraMap k F)) :
    (z ^ ℓ) ∈ ringOfIntegers P_inf ∧
      (z ^ p - 1) ∈ ringOfIntegers P_inf ∧
      (z ^ ℓ) ^ p - (z ^ p - 1) ^ ℓ = 1 ∧
      (z ^ ℓ) ∉ Set.range (algebraMap k F) ∧
      (z ^ p - 1) ∉ Set.range (algebraMap k F) := by
  have hℓ : ℓ.Prime := CharP.char_is_prime k ℓ
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hcharF : CharP F ℓ := charP_of_injective_algebraMap (algebraMap k F).injective ℓ
  refine ⟨pow_mem hzA _, sub_mem (pow_mem hzA _) (one_mem _), ?_, ?_, ?_⟩
  · rw [sub_pow_char, one_pow, ← pow_mul, ← pow_mul, mul_comm ℓ p]
    ring
  · exact fun hx ↦ hz_nc (mem_range_of_pow_mem_range hP_inf hℓ.pos hx)
  · rintro ⟨c, hc⟩
    apply hz_nc
    refine mem_range_of_pow_mem_range hP_inf hp ⟨c + 1, ?_⟩
    rw [map_add, map_one, hc]
    ring

end CharacteristicPrimeNecessity

end Papers.arxiv_2206_14027
