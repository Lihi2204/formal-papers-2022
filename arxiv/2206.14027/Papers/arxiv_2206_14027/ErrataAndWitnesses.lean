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

public import Papers.arxiv_2206_14027.CatalanTheorem

import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower

/-!
# Formalization Notes Counterexamples, Repairs, and Joint Witnesses

This module formalizes counterexamples and repairs for the two source discrepancies in Anwesh Ray,
*Remarks on Catalan's equation over function fields* (`arXiv:2206.14027`, documented in
`README.md#formalization-notes`), together with unconditional joint non-vacuity witnesses on
`\mathbb{F}_2(T)` and `\mathbb{F}_3(T)`.

## Main declarations

* `Papers.arxiv_2206_14027.exists_mem_support_principal_inter_of_notMem_range`: general
  counterexample showing `P_{E,\infty}` always lies in the support of `\mathrm{div}(X - \zeta^r)`
  when `X \in \mathcal{O}_F \setminus \kappa`.
* `Papers.arxiv_2206_14027.ratFunc_zmod_three_shared_infty_support`: concrete counterexample on
  `\mathbb{F}_3(T)` for `\mathrm{div}(T - 1)` and `\mathrm{div}(T + 1)`.
* `Papers.arxiv_2206_14027.disjoint_finite_support_principal_sub_const`: finite-place repair
  showing `\mathrm{div}(Z - a)` and `\mathrm{div}(Z - b)` (`a ≠ b`) share no finite place.
* `Papers.arxiv_2206_14027.classNumber_ratFunc_zmod_two_ne_zero`: counterexample showing the
  degree-zero divisor class number of `\mathbb{F}_2(T)` is `1 ≠ 0`.
* `Papers.arxiv_2206_14027.ratFunc_zmod_two_catalan`: specialization of the composite theorem
  to `\mathbb{F}_2(T)` for `X^9 - Y^{25} = 1`.
* `Papers.arxiv_2206_14027.ratFunc_zmod_three_catalan`: specialization of the composite theorem
  to `\mathbb{F}_3(T)` for `X^{25} - Y^4 = 1`.
* `Papers.arxiv_2206_14027.ratFunc_zmod_two_char_witness`: concrete non-constant solution
  witness for the `p = \ell = 2` exception on `\mathbb{F}_2(T)`.
* `Papers.arxiv_2206_14027.ratFunc_zmod_two_joint_witness`: unconditional joint non-vacuity
  witness satisfying every hypothesis of `catalan_no_nonconstant_solution` on `\mathbb{F}_2(T)`.

## Source correspondence

* `main.tex` (Section 1, line 227; Section 2, lines 270–278):
  infinite-place support overlap and rational-function-field class number.
-/

public section

noncomputable section

open Polynomial TauCeti TauCeti.Place
open scoped IntermediateField

namespace Papers.arxiv_2206_14027

open scoped Papers.arxiv_2206_14027

section ErrataCounterexamplesAndRepairs

/-- **Erratum 1 counterexample (general)**: for any global function field `F / \kappa`, degree-one
place `P_\infty`, `p : ℕ`, constant `\zeta \in \kappa(\mu_p)`, and non-constant
`X \in \mathcal{O}_F`, the infinite place of `F(\mu_p)` lies in the support of
`\mathrm{div}(X - \zeta^r)` for every `r : Fin p`; in particular `\mathrm{div}(X - \zeta^i)` and
`\mathrm{div}(X - \zeta^j)` never have disjoint supports whenever `i, j : Fin p`. -/
theorem exists_mem_support_principal_inter_of_notMem_range {k F : Type*} [Field k] [Finite k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) {P_inf : Place k F}
    (hP_inf : P_inf.degree = 1) {p : ℕ} {ζ : kappaCyclotomic k F p} {X : F}
    (hXA : X ∈ ringOfIntegers P_inf) (hX_nc : X ∉ Set.range (algebraMap k F)) (i j : Fin p) :
    let E := cycExtField k F p
    let hE_ff := isFunctionField_cycExtField hF p
    let Z : E := algebraMap F E X
    let ζ_E : E := algebraMap (kappaCyclotomic k F p) E ζ
    have hw_ne : ∀ r : Fin p, Z - ζ_E ^ (r : ℕ) ≠ 0 := by
      intro r h0
      apply hX_nc
      rw [← algebraMap_mem_range_iff hF hP_inf]
      refine ⟨(ζ : constClosure k F) ^ (r : ℕ), ?_⟩
      have hZ_eq : Z = algebraMap (kappaCyclotomic k F p) E (ζ ^ (r : ℕ)) := by
        rw [map_pow]
        exact sub_eq_zero.mp h0
      have hcoe := congrArg (algebraMap E (constExtField k F)) hZ_eq
      change algebraMap F (constExtField k F) X =
          algebraMap (kappaCyclotomic k F p) (constExtField k F) (ζ ^ (r : ℕ)) at hcoe
      rw [hcoe, IsScalarTower.algebraMap_apply (kappaCyclotomic k F p) (constClosure k F)
        (constExtField k F)]
      simp
    infPlaceCycExt hF hP_inf p ∈
        (Divisor.principal hE_ff (Units.mk0 (Z - ζ_E ^ (i : ℕ)) (hw_ne i))).support ∧
      infPlaceCycExt hF hP_inf p ∈
        (Divisor.principal hE_ff (Units.mk0 (Z - ζ_E ^ (j : ℕ)) (hw_ne j))).support := by
  intro E hE_ff Z ζ_E hw_ne
  let _ : Algebra.IsIntegral E (constExtField k F) :=
    (isAlgebraic_cycExtField_constExtField p).isIntegral
  have hZcoe : (Z : constExtField k F) = algebraMap F (constExtField k F) X := rfl
  have hZ0 : (Z : constExtField k F) ≠ 0 := by
    intro h0
    apply hX_nc
    exact (algebraMap_mem_range_iff hF hP_inf).mp ⟨0, by rw [← hZcoe, h0, map_zero]⟩
  have hZ_inf_neg : (infPlaceExt hF hP_inf).ord (Z : constExtField k F) < 0 := by
    have hZ_nc' : (Z : constExtField k F) ∉
        Set.range (algebraMap (constClosure k F) (constExtField k F)) := by
      rwa [hZcoe, algebraMap_mem_range_iff hF hP_inf]
    have hpole := (infPoleOrder_nonneg_and_pos_iff hF hP_inf
      (algebraMap_mem_extRingOfIntegers hXA) hZ0).2.mpr hZ_nc'
    rw [infPoleOrder_def, ← hZcoe] at hpole
    omega
  have hPE_Z_neg : (infPlaceCycExt hF hP_inf p).ord Z < 0 := by
    have hord := ord_algebraMap_restrict (kappaCyclotomic k F p) E (infPlaceExt hF hP_inf) Z
    rw [infPlaceCycExt_def]
    exact neg_of_mul_neg_right (hord ▸ hZ_inf_neg) (Int.natCast_nonneg _)
  have hZE0 : Z ≠ 0 := fun h0 ↦ hZ0 (by simp [h0])
  have hmem : ∀ r : Fin p, infPlaceCycExt hF hP_inf p ∈
      (Divisor.principal hE_ff (Units.mk0 (Z - ζ_E ^ (r : ℕ)) (hw_ne r))).support := by
    intro r
    rw [Finsupp.mem_support_iff]
    change (Divisor.principal hE_ff (Units.mk0 (Z - ζ_E ^ (r : ℕ)) (hw_ne r))).coeff
      (infPlaceCycExt hF hP_inf p) ≠ 0
    rw [Divisor.coeff_principal, Units.val_mk0]
    by_cases hζr : ζ_E ^ (r : ℕ) = 0
    · rw [hζr, sub_zero]
      exact hPE_Z_neg.ne
    · have hne0 : -(ζ_E ^ (r : ℕ)) ≠ 0 := neg_ne_zero.mpr hζr
      have hord_c : (infPlaceCycExt hF hP_inf p).ord (-(ζ_E ^ (r : ℕ))) = 0 := by
        have halg : IsAlgebraic (kappaCyclotomic k F p) (-(ζ_E ^ (r : ℕ))) := by
          have : -(ζ_E ^ (r : ℕ)) = algebraMap (kappaCyclotomic k F p) E (-(ζ ^ (r : ℕ))) := by
            simp [ζ_E]
          rw [this]
          exact isAlgebraic_algebraMap _
        exact (infPlaceCycExt hF hP_inf p).ord_eq_zero_of_isAlgebraic halg
      have hord_ne : (infPlaceCycExt hF hP_inf p).ord Z ≠
          (infPlaceCycExt hF hP_inf p).ord (-(ζ_E ^ (r : ℕ))) := by omega
      rw [sub_eq_add_neg, Place.ord_add_eq_min_of_ord_ne _ hZE0 hne0 hord_ne,
        min_eq_left (by omega)]
      exact hPE_Z_neg.ne
  exact ⟨hmem i, hmem j⟩

/-- **Erratum 1 counterexample (concrete)**: on `\mathbb{F}_3(T)` with `p = 2` and `\zeta = -1`,
the place at infinity belongs to the support of both `\mathrm{div}(T - 1)` and
`\mathrm{div}(T + 1)`. -/
theorem ratFunc_zmod_three_shared_infty_support :
    have h1 : (RatFunc.X - 1 : RatFunc (ZMod 3)) ≠ 0 := by
      simpa using RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (1 : ZMod 3))
    have h2 : (RatFunc.X + 1 : RatFunc (ZMod 3)) ≠ 0 := by
      simpa using RatFunc.algebraMap_ne_zero (Polynomial.X_add_C_ne_zero (1 : ZMod 3))
    Place.infty (ZMod 3) ∈
        (Divisor.principal (IsFunctionField.ratFunc (ZMod 3))
          (Units.mk0 (RatFunc.X - 1) h1)).support ∧
      Place.infty (ZMod 3) ∈
        (Divisor.principal (IsFunctionField.ratFunc (ZMod 3))
          (Units.mk0 (RatFunc.X + 1) h2)).support := by
  intro h1 h2
  rw [Divisor.mem_support_principal_iff, Divisor.mem_support_principal_iff,
    Units.val_mk0, Units.val_mk0, Place.ord_infty, Place.ord_infty]
  have hdeg1 : (RatFunc.X - 1 : RatFunc (ZMod 3)).intDegree = 1 := by
    have hcoe : (RatFunc.X - 1 : RatFunc (ZMod 3)) =
        algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) (Polynomial.X - Polynomial.C 1) := by simp
    rw [hcoe, RatFunc.intDegree_polynomial, Polynomial.natDegree_X_sub_C, Int.natCast_one]
  have hdeg2 : (RatFunc.X + 1 : RatFunc (ZMod 3)).intDegree = 1 := by
    have hcoe : (RatFunc.X + 1 : RatFunc (ZMod 3)) =
        algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) (Polynomial.X + Polynomial.C 1) := by simp
    rw [hcoe, RatFunc.intDegree_polynomial, Polynomial.natDegree_X_add_C, Int.natCast_one]
  rw [hdeg1, hdeg2]
  norm_num

/-- **Erratum 1 repair on finite places**: over a global function field `F / \kappa` with a
degree-one place `P_\infty`, away from `P_{E,\infty}` the principal divisors `\mathrm{div}(Z - a)`
and `\mathrm{div}(Z - b)` for `a ≠ b` in `\kappa(\mu_m)` never share a finite place in their
supports when `Z \in A`. -/
theorem disjoint_finite_support_principal_sub_const {k F : Type*} [Field k] [Finite k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) {P_inf : Place k F}
    (hP_inf : P_inf.degree = 1) {m : ℕ} {Z : cycExtField k F m}
    (hZA : (Z : constExtField k F) ∈ extRingOfIntegers k F P_inf)
    {a b : kappaCyclotomic k F m} (hab : a ≠ b)
    (hza : Z - algebraMap (kappaCyclotomic k F m) (cycExtField k F m) a ≠ 0)
    (hzb : Z - algebraMap (kappaCyclotomic k F m) (cycExtField k F m) b ≠ 0)
    {Q : Place (kappaCyclotomic k F m) (cycExtField k F m)}
    (hQP : Q ≠ infPlaceCycExt hF hP_inf m) :
    ¬ (Q ∈ (Divisor.principal (isFunctionField_cycExtField hF m)
        (Units.mk0 _ hza)).support ∧
      Q ∈ (Divisor.principal (isFunctionField_cycExtField hF m)
        (Units.mk0 _ hzb)).support) := by
  let _ : Algebra.IsIntegral (cycExtField k F m) (constExtField k F) :=
    (isAlgebraic_cycExtField_constExtField m).isIntegral
  have hF'_ff : IsFunctionField (constClosure k F) (constExtField k F) :=
    isFunctionField_constExtField hF
  obtain ⟨Q', hQ'⟩ := Place.restrict_surjective
    (k := kappaCyclotomic k F m) (F := cycExtField k F m) hF'_ff Q
  dsimp only at hQ'
  have hQ'ne : Q' ≠ infPlaceExt hF hP_inf := by
    intro hEq
    apply hQP
    rw [infPlaceCycExt_def, ← hQ', hEq]
  have hord_Z : 0 ≤ Q.ord Z := by
    have hQ'Z := (mem_extRingOfIntegers_iff_forall_ord_nonneg hF hP_inf).mp hZA Q' hQ'ne
    have hres := ord_algebraMap_restrict (kappaCyclotomic k F m) (cycExtField k F m) Q' Z
    rw [hQ'] at hres
    have he : (0 : ℤ) < ramificationIdx (cycExtField k F m) Q' :=
      mod_cast ramificationIdx_pos (cycExtField k F m) Q'
    exact nonneg_of_mul_nonneg_right (hres ▸ hQ'Z) he
  have hQa : 0 ≤ Q.ord (Z - algebraMap (kappaCyclotomic k F m) (cycExtField k F m) a) := by
    rw [← Q.mem_integers_iff_ord_nonneg]
    exact sub_mem (Q.mem_integers_iff_ord_nonneg.mpr hord_Z) (Q.algebraMap_mem_integers a)
  have hQb : 0 ≤ Q.ord (Z - algebraMap (kappaCyclotomic k F m) (cycExtField k F m) b) := by
    rw [← Q.mem_integers_iff_ord_nonneg]
    exact sub_mem (Q.mem_integers_iff_ord_nonneg.mpr hord_Z) (Q.algebraMap_mem_integers b)
  rintro ⟨ha_mem, hb_mem⟩
  rw [Divisor.mem_support_principal_iff, Units.val_mk0] at ha_mem
  rw [Divisor.mem_support_principal_iff, Units.val_mk0] at hb_mem
  have hva : Q.valuation (Z - algebraMap (kappaCyclotomic k F m) (cycExtField k F m) a) < 1 :=
    (Q.valuation_lt_one_iff_ord_pos hza).mpr (lt_of_le_of_ne hQa ha_mem.symm)
  have hvb : Q.valuation (Z - algebraMap (kappaCyclotomic k F m) (cycExtField k F m) b) < 1 :=
    (Q.valuation_lt_one_iff_ord_pos hzb).mpr (lt_of_le_of_ne hQb hb_mem.symm)
  have hsub : (Z - algebraMap (kappaCyclotomic k F m) (cycExtField k F m) a) -
      (Z - algebraMap (kappaCyclotomic k F m) (cycExtField k F m) b) =
      algebraMap (kappaCyclotomic k F m) (cycExtField k F m) (b - a) := by
    rw [map_sub]
    ring
  have hval_lt : Q.valuation (algebraMap (kappaCyclotomic k F m) (cycExtField k F m) (b - a)) < 1 :=
    hsub ▸ Valuation.map_sub_lt Q.valuation hva hvb
  have hval_eq : Q.valuation (algebraMap (kappaCyclotomic k F m) (cycExtField k F m) (b - a)) = 1 :=
    Q.isTrivialOn.eq_one (b - a) (sub_ne_zero.mpr hab.symm)
  exact lt_irrefl (1 : _) (hval_eq ▸ hval_lt)

/-- **Erratum 2 counterexample**: the degree-zero divisor class number of `\mathbb{F}_2(T)` is `1`,
not `0`. -/
theorem classNumber_ratFunc_zmod_two_ne_zero :
    Divisor.classNumber (IsFunctionField.ratFunc (ZMod 2)) ≠ 0 := by
  rw [Divisor.classNumber_ratFunc (ZMod 2)]
  exact one_ne_zero

end ErrataCounterexamplesAndRepairs

section JointNonVacuityWitnesses

private lemma X_mem_ringOfIntegers_ratFunc (k : Type*) [Field k] :
    (RatFunc.X : RatFunc k) ∈ ringOfIntegers (Place.infty k) := by
  rw [mem_ringOfIntegers_iff]
  intro Q hQ
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible Q with rfl | ⟨q, hq, rfl⟩
  · exact absurd rfl hQ
  · exact Place.X_mem_integers_adicOfIrreducible hq

/-- Joint intended-domain witness (`\mathbb{F}_2(T)`, `(p, q) = (3, 5)`, `(m, n) = (9, 25)`): all
hypotheses of the prime and composite theorems hold simultaneously, ruling out non-constant
solutions to `X^9 - Y^{25} = 1` over `\mathbb{F}_2[T]`. -/
theorem ratFunc_zmod_two_catalan {X Y : RatFunc (ZMod 2)}
    (hXA : X ∈ ringOfIntegers (Place.infty (ZMod 2)))
    (hYA : Y ∈ ringOfIntegers (Place.infty (ZMod 2)))
    (heq : X ^ 9 - Y ^ 25 = 1) :
    X ∈ Set.range (algebraMap (ZMod 2) (RatFunc (ZMod 2))) ∧
      Y ∈ Set.range (algebraMap (ZMod 2) (RatFunc (ZMod 2))) := by
  exact ratFunc_catalan_no_nonconstant_solution (ZMod 2) (ℓ := 2) (m := 9) (n := 25)
    (p := 3) (q := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hXA hYA heq

/-- Joint intended-domain witness covering the `q = 2` branch (`\mathbb{F}_3(T)`, `(p, q) = (5, 2)`,
`(m, n) = (25, 4)`): all hypotheses hold simultaneously with `cyclotomicClassNumber = 1`. -/
theorem ratFunc_zmod_three_catalan {X Y : RatFunc (ZMod 3)}
    (hXA : X ∈ ringOfIntegers (Place.infty (ZMod 3)))
    (hYA : Y ∈ ringOfIntegers (Place.infty (ZMod 3)))
    (heq : X ^ 25 - Y ^ 4 = 1) :
    X ∈ Set.range (algebraMap (ZMod 3) (RatFunc (ZMod 3))) ∧
      Y ∈ Set.range (algebraMap (ZMod 3) (RatFunc (ZMod 3))) := by
  exact ratFunc_catalan_no_nonconstant_solution (ZMod 3) (ℓ := 3) (m := 25) (n := 4)
    (p := 5) (q := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hXA hYA heq

/-- Concrete witness for the `p = \ell = 2` exception on `\mathbb{F}_2(T)`. -/
theorem ratFunc_zmod_two_char_witness :
    (1 + (RatFunc.X : RatFunc (ZMod 2)) ^ 3) ∈ ringOfIntegers (Place.infty (ZMod 2)) ∧
      ((RatFunc.X : RatFunc (ZMod 2)) ^ 2) ∈ ringOfIntegers (Place.infty (ZMod 2)) ∧
      (1 + (RatFunc.X : RatFunc (ZMod 2)) ^ 3) ^ 2 -
        ((RatFunc.X : RatFunc (ZMod 2)) ^ 2) ^ 3 = 1 ∧
      (1 + (RatFunc.X : RatFunc (ZMod 2)) ^ 3) ∉
        Set.range (algebraMap (ZMod 2) (RatFunc (ZMod 2))) ∧
      ((RatFunc.X : RatFunc (ZMod 2)) ^ 2) ∉
        Set.range (algebraMap (ZMod 2) (RatFunc (ZMod 2))) := by
  have hX_nc : (RatFunc.X : RatFunc (ZMod 2)) ∉
      Set.range (algebraMap (ZMod 2) (RatFunc (ZMod 2))) := by
    rintro ⟨c, hc⟩
    exact RatFunc.transcendental_X (hc ▸ isAlgebraic_algebraMap c)
  exact catalan_characteristic_prime_nonconstant_solutions_left (Place.degree_infty (ZMod 2))
    (by omega) (X_mem_ringOfIntegers_ratFunc (ZMod 2)) hX_nc

/-- Unconditional joint non-vacuity witness for `catalan_no_nonconstant_solution`: all joint
hypotheses hold on `F = \mathbb{F}_2(T)` with `P_\infty = \mathrm{Place.infty}\ \mathbb{F}_2`,
`\ell = 2`, `(m, n) = (9, 25)`, `(p, q) = (3, 5)`, and `(X, Y) = (1, 0)`. -/
theorem ratFunc_zmod_two_joint_witness :
    (Place.infty (ZMod 2)).degree = 1 ∧
      (1 : ℕ) < 9 ∧ (1 : ℕ) < 25 ∧
      Nat.Prime 3 ∧ Nat.Prime 5 ∧
      3 ∣ 9 ∧ 5 ∣ 25 ∧
      (3 : ℕ) ≠ 2 ∧ (5 : ℕ) ≠ 2 ∧
      ((3 : ℕ) ≠ 5 →
        ¬ 5 ∣ cyclotomicClassNumber (IsFunctionField.ratFunc (ZMod 2)) 3 ∨
          ¬ 3 ∣ cyclotomicClassNumber (IsFunctionField.ratFunc (ZMod 2)) 5) ∧
      ((5 : ℕ) = 2 → (3 : ℕ) ≠ 2 →
        5 ∣ cyclotomicClassNumber (IsFunctionField.ratFunc (ZMod 2)) 3 →
        ¬ 3 ∣ cyclotomicClassNumber (IsFunctionField.ratFunc (ZMod 2)) 4) ∧
      (1 : RatFunc (ZMod 2)) ∈ ringOfIntegers (Place.infty (ZMod 2)) ∧
      (0 : RatFunc (ZMod 2)) ∈ ringOfIntegers (Place.infty (ZMod 2)) ∧
      (1 : RatFunc (ZMod 2)) ^ 9 - (0 : RatFunc (ZMod 2)) ^ 25 = 1 ∧
      ((1 : RatFunc (ZMod 2)) ∈ Set.range (algebraMap (ZMod 2) (RatFunc (ZMod 2))) ∧
        (0 : RatFunc (ZMod 2)) ∈ Set.range (algebraMap (ZMod 2) (RatFunc (ZMod 2)))) := by
  have hP_inf : (Place.infty (ZMod 2)).degree = 1 := Place.degree_infty (ZMod 2)
  have hc2 : (3 : ℕ) ≠ 5 →
      ¬ 5 ∣ cyclotomicClassNumber (IsFunctionField.ratFunc (ZMod 2)) 3 ∨
        ¬ 3 ∣ cyclotomicClassNumber (IsFunctionField.ratFunc (ZMod 2)) 5 := by
    intro _
    left
    rw [cyclotomicClassNumber_ratFunc]
    exact (by decide : Nat.Prime 5).not_dvd_one
  have hc3 : (5 : ℕ) = 2 → (3 : ℕ) ≠ 2 →
      5 ∣ cyclotomicClassNumber (IsFunctionField.ratFunc (ZMod 2)) 3 →
      ¬ 3 ∣ cyclotomicClassNumber (IsFunctionField.ratFunc (ZMod 2)) 4 := by
    intro h52
    omega
  have h1A : (1 : RatFunc (ZMod 2)) ∈ ringOfIntegers (Place.infty (ZMod 2)) := one_mem _
  have h0A : (0 : RatFunc (ZMod 2)) ∈ ringOfIntegers (Place.infty (ZMod 2)) := zero_mem _
  have heq : (1 : RatFunc (ZMod 2)) ^ 9 - (0 : RatFunc (ZMod 2)) ^ 25 = 1 := by norm_num
  have hconc := catalan_no_nonconstant_solution (IsFunctionField.ratFunc (ZMod 2)) hP_inf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hc2 hc3 h1A h0A heq
  exact ⟨hP_inf, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, hc2, hc3, h1A, h0A, heq, hconc⟩

end JointNonVacuityWitnesses

end Papers.arxiv_2206_14027
