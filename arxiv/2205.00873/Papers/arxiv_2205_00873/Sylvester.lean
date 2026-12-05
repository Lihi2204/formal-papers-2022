/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyu Ren, "A Generalization of
   Newton–Maclaurin’s Inequalities", arXiv:2205.00873, https://arxiv.org/abs/2205.00873, DOI:
   https://doi.org/10.1093/imrn/rnad120. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring

/-!
# Sylvester's Root-Preservation Lemma

This module formalizes univariate Rolle multiplicity lifting, bivariate homogeneous reflection
symmetry, Sylvester's lemma on real roots of partial derivatives of real-rooted homogeneous forms
(`Lemma 2.2`), multiplicity lifting along `∂_t` and `∂_s`, and a Lean counterexample documenting
the `α = 0` gap in the `∂_s`-direction of Lemma 2.2.

## Main declarations

* `Papers.arxiv_2205_00873.splits_derivative_of_splits`: real-rootedness is preserved under
  univariate differentiation.
* `Papers.arxiv_2205_00873.rootMultiplicity_of_one_lt_derivative_rootMultiplicity`: any multiple
  root of `p.derivative` (including `0`) has multiplicity one higher in `p`, when `p` splits over
  `ℝ`.
* `Papers.arxiv_2205_00873.splits_pderiv_zero`,
  `Papers.arxiv_2205_00873.splits_pderiv_one`,
  `Papers.arxiv_2205_00873.splits_iterate_pderiv`: Sylvester's Lemma 2.2 for all mixed partial
  derivatives `∂_t^i ∂_s^j F`.
* `Papers.arxiv_2205_00873.rootMultiplicity_of_pderiv_zero`,
  `Papers.arxiv_2205_00873.rootMultiplicity_of_pderiv_one`: multiplicity lifting for `∂_t F`
  (all `α`) and `∂_s F` (`α ≠ 0`).
* `Papers.arxiv_2205_00873.lemma_2_2_s_deriv_zero_counterexample`: counterexample
  `F(t, s) = t^2 (t - s)` showing the multiplicity claim of Lemma 2.2 fails for `∂_s F` at
  `α = 0` (`arXiv:2205.00873`, `main.tex`, lines 334–347).

## Source correspondence

* `main.tex`: Section 2, Lemma 2.2.

## Formalization Notes

* `README.md#formalization-notes` item 2 (Lemma 2.2 multiplicity claim for `∂_s F` at
  `α = 0`).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2205_00873

section UnivariateRolle

/-- Over `ℝ`, if `p` has degree at least `1`, then `p.derivative` has degree `p.natDegree - 1`. -/
theorem natDegree_derivative_eq_of_pos {p : ℝ[X]} (hp : 1 ≤ p.natDegree) :
    p.derivative.natDegree = p.natDegree - 1 := by
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  have hle : p.derivative.natDegree ≤ p.natDegree - 1 := natDegree_derivative_le p
  have hcoeff : p.derivative.coeff (p.natDegree - 1) ≠ 0 := by
    rw [coeff_derivative, Nat.sub_add_cancel hp]
    refine mul_ne_zero (leadingCoeff_ne_zero.mpr hp0) ?_
    have hne : ((p.natDegree - 1 : ℕ) + 1 : ℕ) ≠ 0 := by omega
    exact_mod_cast hne
  exact le_antisymm hle (le_natDegree_of_ne_zero hcoeff)

/-- Real-rootedness is preserved under univariate differentiation
(`p.Splits → p.derivative.Splits`). -/
theorem splits_derivative_of_splits {p : ℝ[X]} (hp : p.Splits) : p.derivative.Splits := by
  by_cases hdeg : p.natDegree = 0
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hdeg
    simp
  have hpos : 1 ≤ p.natDegree := Nat.one_le_iff_ne_zero.mpr hdeg
  have hcard : p.roots.card = p.natDegree := hp.natDegree_eq_card_roots.symm
  have hrolle : p.roots.card ≤ p.derivative.roots.card + 1 := card_roots_le_derivative p
  have hle : p.derivative.roots.card ≤ p.derivative.natDegree := card_roots' p.derivative
  have hddeg : p.derivative.natDegree = p.natDegree - 1 := natDegree_derivative_eq_of_pos hpos
  rw [splits_iff_card_roots]
  omega

/-- Real-rootedness is preserved under arbitrary iterated differentiation. -/
theorem splits_iterate_derivative {p : ℝ[X]} (hp : p.Splits) (r : ℕ) :
    (derivative^[r] p).Splits := by
  induction r with
  | zero => exact hp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact splits_derivative_of_splits ih

/-- Sharp Rolle multiplicity lemma for univariate real-split polynomials:
if `p : ℝ[X]` splits, `1 ≤ p.natDegree`, and `α` is a multiple root of `p.derivative`
(`1 < p.derivative.rootMultiplicity α`), then `α` is a root of `p` and
`p.rootMultiplicity α = p.derivative.rootMultiplicity α + 1`. -/
theorem rootMultiplicity_of_one_lt_derivative_rootMultiplicity {p : ℝ[X]} (hp : p.Splits)
    (hdeg : 1 ≤ p.natDegree) {α : ℝ} (hmult : 1 < p.derivative.rootMultiplicity α) :
    p.IsRoot α ∧ p.rootMultiplicity α = p.derivative.rootMultiplicity α + 1 := by
  have hp0 : p ≠ 0 := by intro h; simp [h] at hdeg
  have hddeg : p.derivative.natDegree = p.natDegree - 1 := natDegree_derivative_eq_of_pos hdeg
  have hdp0 : p.derivative ≠ 0 := by
    intro h
    rw [h, rootMultiplicity_zero] at hmult
    omega
  set S₁ : Finset ℝ := p.roots.toFinset
  set S₂ : Finset ℝ := p.derivative.roots.toFinset \ p.roots.toFinset
  have hsum_p : p.roots.card = (∑ x ∈ S₁, (p.rootMultiplicity x - 1)) + S₁.card := by
    calc p.roots.card
        = ∑ x ∈ S₁, p.roots.count x := (Multiset.toFinset_sum_count_eq p.roots).symm
      _ = ∑ x ∈ S₁, ((p.rootMultiplicity x - 1) + 1) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [count_roots]
          have hpos : 1 ≤ p.rootMultiplicity x := by
            rw [← count_roots]
            exact Nat.succ_le_iff.mpr (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx))
          omega
      _ = (∑ x ∈ S₁, (p.rootMultiplicity x - 1)) + S₁.card := by
          rw [Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  have hsum_dp1 : ∑ x ∈ S₁, (p.rootMultiplicity x - 1) =
      ∑ x ∈ S₁, p.derivative.rootMultiplicity x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxroot : p.IsRoot x := (mem_roots hp0).mp (Multiset.mem_toFinset.mp hx)
    exact (derivative_rootMultiplicity_of_root hxroot).symm
  have hrolle : S₁.card ≤ S₂.card + 1 :=
    p.card_roots_toFinset_le_card_roots_derivative_sdiff_roots_succ
  have hS₁_pos : 1 ≤ S₁.card := by
    have hrc : p.roots.card = p.natDegree := hp.natDegree_eq_card_roots.symm
    have hne : p.roots ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hrc
      omega
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
    exact Finset.card_pos.mpr ⟨r, Multiset.mem_toFinset.mpr hr⟩
  have hS₂_card_le : S₂.card ≤ ∑ x ∈ S₂, p.derivative.rootMultiplicity x := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    rw [← count_roots]
    exact Nat.succ_le_iff.mpr (Multiset.count_pos.mpr
      (Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1))
  have hdisj : Disjoint S₁ S₂ := disjoint_sdiff_self_right
  have hdp_sum_union : (∑ x ∈ S₁, p.derivative.rootMultiplicity x) +
      (∑ x ∈ S₂, p.derivative.rootMultiplicity x) = p.derivative.roots.card := by
    rw [← Finset.sum_union hdisj, ← Multiset.toFinset_sum_count_eq p.derivative.roots]
    have hsub : p.derivative.roots.toFinset ⊆ S₁ ∪ S₂ := by
      intro x hx
      by_cases hx1 : x ∈ S₁
      · exact Finset.mem_union_left S₂ hx1
      · exact Finset.mem_union_right S₁ (Finset.mem_sdiff.mpr ⟨hx, hx1⟩)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun x _ ↦ (count_roots p.derivative).symm
    · intro x _ hxnot
      have hx0 : p.derivative.roots.count x = 0 :=
        Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hxnot)
      rwa [count_roots] at hx0
  have hdp_le : p.derivative.roots.card ≤ p.natDegree - 1 := by
    rw [← hddeg]
    exact card_roots' p.derivative
  have hp_card : p.roots.card = p.natDegree := hp.natDegree_eq_card_roots.symm
  have hS₂_eq : S₂.card = ∑ x ∈ S₂, p.derivative.rootMultiplicity x := by omega
  have hS₂_one : ∀ x ∈ S₂, p.derivative.rootMultiplicity x = 1 := by
    intro x hx
    by_contra hne
    have hge1 : 1 ≤ p.derivative.rootMultiplicity x := by
      rw [← count_roots]
      exact Nat.succ_le_iff.mpr (Multiset.count_pos.mpr
        (Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1))
    have hgt1 : 1 < p.derivative.rootMultiplicity x := by omega
    have hlt : S₂.card < ∑ y ∈ S₂, p.derivative.rootMultiplicity y := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_lt_sum (fun y hy ↦ ?_) ⟨x, hx, hgt1⟩
      rw [← count_roots]
      exact Nat.succ_le_iff.mpr (Multiset.count_pos.mpr
        (Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp hy).1))
    omega
  have hmem_dp : α ∈ p.derivative.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hdp0, ← rootMultiplicity_pos hdp0]
    omega
  have hnot_S₂ : α ∉ S₂ := fun hx ↦ by
    have := hS₂_one α hx
    omega
  have hmem_S₁ : α ∈ S₁ := by
    by_contra hnot
    exact hnot_S₂ (Finset.mem_sdiff.mpr ⟨hmem_dp, hnot⟩)
  have hroot : p.IsRoot α := (mem_roots hp0).mp (Multiset.mem_toFinset.mp hmem_S₁)
  refine ⟨hroot, ?_⟩
  have hmult_eq := derivative_rootMultiplicity_of_root hroot
  have hpos_p : 1 ≤ p.rootMultiplicity α := (rootMultiplicity_pos hp0).mpr hroot
  omega

/-- Reversing/reflecting a real-split polynomial preserves splitting (`(p.reflect d).Splits`). -/
theorem splits_reflect_of_splits {p : ℝ[X]} {d : ℕ} (hp : p.Splits) (hdeg : p.natDegree ≤ d) :
    (p.reflect d).Splits := by
  by_cases hp0 : p = 0
  · simp [hp0, Splits.zero]
  have hfactor := hp.eq_prod_roots
  set m := p.roots.card
  have hm : m = p.natDegree := hp.natDegree_eq_card_roots.symm
  have hQdeg : (p.roots.map fun a : ℝ ↦ X - C a).prod.natDegree = m :=
    natDegree_multiset_prod_X_sub_C_eq_card _
  have hd : (d - m) + m = d := by omega
  have hprod : p.reflect d =
      (C p.leadingCoeff * (p.roots.map fun a : ℝ ↦ X - C a).prod).reflect ((d - m) + m) := by
    rw [← hfactor, hd]
  rw [hprod, reflect_mul (C p.leadingCoeff) (p.roots.map fun a : ℝ ↦ X - C a).prod
    (by simp) (by rw [hQdeg])]
  refine Splits.mul (by rw [reflect_C]; exact (Splits.C _).mul (Splits.X_pow _)) ?_
  dsimp only [m]
  clear hprod hd hm hQdeg hfactor hp hdeg hp0
  induction p.roots using Multiset.induction_on with
  | empty => simp [Splits.one]
  | cons a s ih =>
    have hs_deg : (s.map fun b : ℝ ↦ X - C b).prod.natDegree = s.card :=
      natDegree_multiset_prod_X_sub_C_eq_card _
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, add_comm s.card 1]
    rw [reflect_mul (X - C a) (s.map fun b : ℝ ↦ X - C b).prod (by simp) (by rw [hs_deg])]
    refine Splits.mul ?_ ih
    have h1 : ((X - C a : ℝ[X]).reflect 1).natDegree ≤ 1 := by
      have h := natDegree_reflect_le (p := X - C a) (N := 1)
      simpa using h
    exact Splits.of_natDegree_le_one h1

/-- For `α ≠ 0`, `rootMultiplicity α⁻¹ (p.reflect d) = rootMultiplicity α p` when `p ≠ 0` and
`p.natDegree ≤ d`. -/
theorem rootMultiplicity_reflect_inv {p : ℝ[X]} {d : ℕ} (hp0 : p ≠ 0) (hdeg : p.natDegree ≤ d)
    {α : ℝ} (hα : α ≠ 0) :
    (p.reflect d).rootMultiplicity α⁻¹ = p.rootMultiplicity α := by
  have hq0 : p.reflect d ≠ 0 := by
    intro h
    have := congrArg (reflect d) h
    rw [reflect_reflect, reflect_zero] at this
    exact hp0 this
  have hqdeg : (p.reflect d).natDegree ≤ d := by
    have h := natDegree_reflect_le (p := p) (N := d)
    omega
  have hle : ∀ (f : ℝ[X]) (r : ℕ) (β : ℝ), f ≠ 0 → f.natDegree ≤ d → β ≠ 0 →
      (X - C β) ^ r ∣ f → (X - C β⁻¹) ^ r ∣ f.reflect d := by
    intro f r β hf0 hfdeg hβ hdvd
    rcases hdvd with ⟨g, hg⟩
    have hg0 : g ≠ 0 := fun h ↦ by rw [h, mul_zero] at hg; exact hf0 hg
    have hpow0 : (X - C β : ℝ[X]) ^ r ≠ 0 := pow_ne_zero r (X_sub_C_ne_zero β)
    have hpowdeg : ((X - C β : ℝ[X]) ^ r).natDegree = r := by
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    have hgdeg : r + g.natDegree ≤ d := by
      rw [← hpowdeg, ← natDegree_mul hpow0 hg0, ← hg]
      exact hfdeg
    have hsub : d = r + (d - r) := by omega
    conv_rhs => rw [hg, hsub]
    rw [reflect_mul ((X - C β) ^ r) g hpowdeg.le (by omega)]
    have hpow_refl : ((X - C β : ℝ[X]) ^ r).reflect r = (C (-β) * (X - C β⁻¹)) ^ r := by
      clear hg hg0 hpowdeg hgdeg hsub hfdeg hf0 g hpow0
      have hlin : (X - C β : ℝ[X]).reflect 1 = C (-β) * (X - C β⁻¹) := by
        have hsub_refl : (X - C β : ℝ[X]).reflect 1 = 1 - C β * X := by
          ext i
          rcases i with _ | _ | i
          · simp
          · simp
          · have hi : 1 < i + 2 := by omega
            have hdeg_lin : (X - C β : ℝ[X]).natDegree < i + 2 :=
              (natDegree_X_sub_C β).symm ▸ hi
            have hdeg_rhs : (1 - C β * X : ℝ[X]).natDegree < i + 2 := by
              have hle' : (1 - C β * X : ℝ[X]).natDegree ≤ 1 :=
                (natDegree_sub_le _ _).trans (max_le (by simp)
                  ((natDegree_C_mul_le β X).trans (by simp)))
              omega
            rw [coeff_reflect, revAt_eq_self_of_lt hi,
              coeff_eq_zero_of_natDegree_lt hdeg_lin,
              coeff_eq_zero_of_natDegree_lt hdeg_rhs]
        rw [hsub_refl, mul_sub, ← C_mul, map_neg]
        have hneg : -β * β⁻¹ = -1 := by rw [neg_mul, mul_inv_cancel₀ hβ]
        rw [hneg, map_neg, C_1]
        ring
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ, pow_succ]
        have hrdeg : ((X - C β : ℝ[X]) ^ r).natDegree ≤ r := by
          rw [natDegree_pow, natDegree_X_sub_C, mul_one]
        rw [reflect_mul ((X - C β) ^ r) (X - C β) hrdeg (by simp), ih, hlin]
    rw [hpow_refl, mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  refine le_antisymm ?_ ?_
  · rw [le_rootMultiplicity_iff hp0]
    have hdvd : (X - C α⁻¹) ^ (p.reflect d).rootMultiplicity α⁻¹ ∣ p.reflect d :=
      pow_rootMultiplicity_dvd _ _
    have hback := hle (p.reflect d) ((p.reflect d).rootMultiplicity α⁻¹) α⁻¹ hq0 hqdeg
      (inv_ne_zero hα) hdvd
    simpa [reflect_reflect, inv_inv] using hback
  · rw [le_rootMultiplicity_iff hq0]
    exact hle p (p.rootMultiplicity α) α hp0 hdeg hα (pow_rootMultiplicity_dvd p α)

end UnivariateRolle

section BivariateSylvester

/-- Evaluating `(MvPolynomial.pderiv 0 F)` at `(X, 1)` equals the univariate derivative of
`F(X, 1)`. -/
theorem aeval_X_one_pderiv_zero (F : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.aeval ![X, (1 : ℝ[X])] (MvPolynomial.pderiv 0 F) =
      (MvPolynomial.aeval ![X, (1 : ℝ[X])] F).derivative := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp, map_mul]
    fin_cases i
    · simp [derivative_mul]
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      simp [MvPolynomial.pderiv_X_of_ne hne]

/-- Evaluating `(MvPolynomial.pderiv 1 F)` at `(1, X)` equals the univariate derivative of
`F(1, X)`. -/
theorem aeval_one_X_pderiv_one (F : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.aeval ![(1 : ℝ[X]), X] (MvPolynomial.pderiv 1 F) =
      (MvPolynomial.aeval ![(1 : ℝ[X]), X] F).derivative := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp, map_mul]
    fin_cases i
    · have hne : (0 : Fin 2) ≠ 1 := by decide
      simp [MvPolynomial.pderiv_X_of_ne hne]
    · simp

private theorem reflect_sum_univ {ι : Type*} (d : ℕ) (s : Finset ι) (g : ι → ℝ[X]) :
    (∑ i ∈ s, g i).reflect d = ∑ i ∈ s, (g i).reflect d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, reflect_add, ih, Finset.sum_insert ha]

/-- A homogeneous bivariate form `F` of degree `d` satisfies
`F(1, X) = (F(X, 1)).reflect d`. -/
theorem aeval_one_X_eq_reflect_aeval_X_one {F : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    MvPolynomial.aeval ![(1 : ℝ[X]), X] F =
      (MvPolynomial.aeval ![X, (1 : ℝ[X])] F).reflect d := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, reflect_sum_univ]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : s 0 + s 1 = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
      hF (MvPolynomial.mem_support_iff.mp hs)
  simp only [MvPolynomial.aeval_monomial, algebraMap_eq,
    Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_pow, one_mul, mul_one, reflect_C_mul, reflect_monomial]
  rw [revAt_le (by omega), show d - s 0 = s 1 by omega]

/-- A homogeneous bivariate form `F` of degree `d` satisfies
`F(X, 1) = (F(1, X)).reflect d`. -/
private theorem aeval_X_one_eq_reflect_aeval_one_X {F : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    MvPolynomial.aeval ![X, (1 : ℝ[X])] F =
      (MvPolynomial.aeval ![(1 : ℝ[X]), X] F).reflect d := by
  rw [aeval_one_X_eq_reflect_aeval_X_one hF, reflect_reflect]

/-- For a homogeneous bivariate form `F` of degree `d`, `(F(X, 1)).natDegree ≤ d`. -/
theorem natDegree_aeval_X_one_le {F : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hF : F.IsHomogeneous d) :
    (MvPolynomial.aeval ![X, (1 : ℝ[X])] F).natDegree ≤ d := by
  rw [F.as_sum, map_sum]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  have hdeg : s 0 + s 1 = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
      hF (MvPolynomial.mem_support_iff.mp hs)
  simp only [MvPolynomial.aeval_monomial, algebraMap_eq,
    Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_pow, mul_one]
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- Partial derivative `∂_t` or `∂_s` preserves homogeneity of degree `d - 1`. -/
theorem isHomogeneous_pderiv {F : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hF : F.IsHomogeneous d)
    (i : Fin 2) : (MvPolynomial.pderiv i F).IsHomogeneous (d - 1) := by
  by_cases hd : d = 0
  · subst hd
    have h0 : F.totalDegree = 0 := (MvPolynomial.totalDegree_zero_iff_isHomogeneous (p := F)).mpr hF
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    rw [hC, MvPolynomial.pderiv_C]
    exact MvPolynomial.isHomogeneous_zero _ _ _
  rw [F.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hdeg : s 0 + s 1 = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
      hF (MvPolynomial.mem_support_iff.mp hs)
  rw [MvPolynomial.pderiv_monomial]
  by_cases hsi : s i = 0
  · simp [hsi, MvPolynomial.isHomogeneous_zero]
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  have hsub : (s - Finsupp.single i 1 : Fin 2 →₀ ℕ) 0 +
      (s - Finsupp.single i 1 : Fin 2 →₀ ℕ) 1 = d - 1 := by
    fin_cases i <;> simp at hsi ⊢ <;> omega
  simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype,
    Fin.sum_univ_two] using hsub

/-- For a bivariate polynomial `F`, differentiating with respect to the first variable preserves
real-rootedness of `F(X, 1)`. -/
theorem splits_pderiv_zero {F : MvPolynomial (Fin 2) ℝ}
    (hp : (MvPolynomial.aeval ![X, (1 : ℝ[X])] F).Splits) :
    (MvPolynomial.aeval ![X, (1 : ℝ[X])] (MvPolynomial.pderiv 0 F)).Splits := by
  rw [aeval_X_one_pderiv_zero]
  exact splits_derivative_of_splits hp

/-- For a homogeneous bivariate polynomial `F` of degree `d`, differentiating with respect to the
second variable preserves real-rootedness of `F(X, 1)`. -/
theorem splits_pderiv_one {F : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hF : F.IsHomogeneous d)
    (hp : (MvPolynomial.aeval ![X, (1 : ℝ[X])] F).Splits) :
    (MvPolynomial.aeval ![X, (1 : ℝ[X])] (MvPolynomial.pderiv 1 F)).Splits := by
  by_cases hd : d = 0
  · subst hd
    have h0 : F.totalDegree = 0 := (MvPolynomial.totalDegree_zero_iff_isHomogeneous (p := F)).mpr hF
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    rw [hC, MvPolynomial.pderiv_C, map_zero]
    exact Splits.zero
  have hpdeg : (MvPolynomial.aeval ![X, (1 : ℝ[X])] F).natDegree ≤ d :=
    natDegree_aeval_X_one_le hF
  have hq : (MvPolynomial.aeval ![(1 : ℝ[X]), X] F).Splits := by
    rw [aeval_one_X_eq_reflect_aeval_X_one hF]
    exact splits_reflect_of_splits hp hpdeg
  have hqd : (MvPolynomial.aeval ![(1 : ℝ[X]), X] (MvPolynomial.pderiv 1 F)).Splits := by
    rw [aeval_one_X_pderiv_one]
    exact splits_derivative_of_splits hq
  have hG := isHomogeneous_pderiv hF 1
  have hqd_deg : (MvPolynomial.aeval ![(1 : ℝ[X]), X]
      (MvPolynomial.pderiv 1 F)).natDegree ≤ d - 1 := by
    rw [aeval_one_X_pderiv_one]
    have hqdeg : (MvPolynomial.aeval ![(1 : ℝ[X]), X] F).natDegree ≤ d := by
      rw [aeval_one_X_eq_reflect_aeval_X_one hF]
      have h := natDegree_reflect_le (p := MvPolynomial.aeval ![X, (1 : ℝ[X])] F) (N := d)
      omega
    exact (natDegree_derivative_le _).trans (by omega)
  rw [aeval_X_one_eq_reflect_aeval_one_X hG]
  exact splits_reflect_of_splits hqd hqd_deg

/-- Iterated mixed partial derivatives `∂_t^a ∂_s^b F` preserve real-rootedness and homogeneity. -/
theorem splits_iterate_pderiv {F : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hF : F.IsHomogeneous d)
    (hp : (MvPolynomial.aeval ![X, (1 : ℝ[X])] F).Splits) (a b : ℕ) :
    ((MvPolynomial.pderiv 0)^[a] ((MvPolynomial.pderiv 1)^[b] F)).IsHomogeneous (d - b - a) ∧
      (MvPolynomial.aeval ![X, (1 : ℝ[X])]
        ((MvPolynomial.pderiv 0)^[a] ((MvPolynomial.pderiv 1)^[b] F))).Splits := by
  have hb : ((MvPolynomial.pderiv 1)^[b] F).IsHomogeneous (d - b) ∧
      (MvPolynomial.aeval ![X, (1 : ℝ[X])] ((MvPolynomial.pderiv 1)^[b] F)).Splits := by
    induction b with
    | zero => exact ⟨hF, hp⟩
    | succ b ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨isHomogeneous_pderiv ih.1 1, splits_pderiv_one ih.1 ih.2⟩
  induction a with
  | zero => exact hb
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨?_, splits_pderiv_zero ih.2⟩
    have h := isHomogeneous_pderiv ih.1 0
    have hsub : d - b - a - 1 = d - b - (a + 1) := by omega
    rwa [hsub] at h

/-- Multiplicity lifting for `∂_t F` (holds for **all** `α : ℝ`, including `α = 0`). -/
theorem rootMultiplicity_of_pderiv_zero {F : MvPolynomial (Fin 2) ℝ}
    (hp : (MvPolynomial.aeval ![X, (1 : ℝ[X])] F).Splits)
    (hne : MvPolynomial.aeval ![X, (1 : ℝ[X])] (MvPolynomial.pderiv 0 F) ≠ 0)
    {α : ℝ}
    (hmult : 1 < (MvPolynomial.aeval ![X, (1 : ℝ[X])]
      (MvPolynomial.pderiv 0 F)).rootMultiplicity α) :
    MvPolynomial.aeval ![X, (1 : ℝ[X])] F ≠ 0 ∧
      (MvPolynomial.aeval ![X, (1 : ℝ[X])] F).rootMultiplicity α =
        (MvPolynomial.aeval ![X, (1 : ℝ[X])]
          (MvPolynomial.pderiv 0 F)).rootMultiplicity α + 1 := by
  set p := MvPolynomial.aeval ![X, (1 : ℝ[X])] F
  have hdp : MvPolynomial.aeval ![X, (1 : ℝ[X])] (MvPolynomial.pderiv 0 F) = p.derivative :=
    aeval_X_one_pderiv_zero F
  rw [hdp] at hne hmult ⊢
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hne
  have hdeg : 1 ≤ p.natDegree := by
    by_contra hlt
    have h0 : p.natDegree = 0 := by omega
    obtain ⟨c, hc⟩ := natDegree_eq_zero.mp h0
    rw [← hc, derivative_C] at hne
    exact hne rfl
  exact ⟨hp0, (rootMultiplicity_of_one_lt_derivative_rootMultiplicity hp hdeg hmult).2⟩

/-- Multiplicity lifting for `∂_s F` on homogeneous real-split polynomials at any nonzero multiple
root `α ≠ 0`. -/
theorem rootMultiplicity_of_pderiv_one {F : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hF : F.IsHomogeneous d) (hp : (MvPolynomial.aeval ![X, (1 : ℝ[X])] F).Splits)
    (hne : MvPolynomial.aeval ![X, (1 : ℝ[X])] (MvPolynomial.pderiv 1 F) ≠ 0)
    {α : ℝ} (hα : α ≠ 0)
    (hmult : 1 < (MvPolynomial.aeval ![X, (1 : ℝ[X])]
      (MvPolynomial.pderiv 1 F)).rootMultiplicity α) :
    MvPolynomial.aeval ![X, (1 : ℝ[X])] F ≠ 0 ∧
      (MvPolynomial.aeval ![X, (1 : ℝ[X])] F).rootMultiplicity α =
        (MvPolynomial.aeval ![X, (1 : ℝ[X])]
          (MvPolynomial.pderiv 1 F)).rootMultiplicity α + 1 := by
  have hd : 1 ≤ d := by
    by_contra hlt
    have hd0 : d = 0 := by omega
    subst hd0
    have h0 : F.totalDegree = 0 := (MvPolynomial.totalDegree_zero_iff_isHomogeneous (p := F)).mpr hF
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    rw [hC, MvPolynomial.pderiv_C, map_zero] at hne
    exact hne rfl
  set p := MvPolynomial.aeval ![X, (1 : ℝ[X])] F
  set q := MvPolynomial.aeval ![(1 : ℝ[X]), X] F
  set G := MvPolynomial.pderiv 1 F
  have hG : G.IsHomogeneous (d - 1) := isHomogeneous_pderiv hF 1
  have hq_refl : q = p.reflect d := aeval_one_X_eq_reflect_aeval_X_one hF
  have hpdeg : p.natDegree ≤ d := natDegree_aeval_X_one_le hF
  have hq_splits : q.Splits := by
    rw [hq_refl]
    exact splits_reflect_of_splits hp hpdeg
  have hqd : MvPolynomial.aeval ![(1 : ℝ[X]), X] G = q.derivative := aeval_one_X_pderiv_one F
  have hG_X1 : MvPolynomial.aeval ![X, (1 : ℝ[X])] G = q.derivative.reflect (d - 1) := by
    rw [← hqd]
    exact aeval_X_one_eq_reflect_aeval_one_X hG
  have hqd_ne : q.derivative ≠ 0 := by
    intro h0
    rw [h0, reflect_zero] at hG_X1
    exact hne hG_X1
  have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hqd_ne
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    rw [h0, reflect_zero] at hq_refl
    exact hq_ne hq_refl
  have hq_deg1 : 1 ≤ q.natDegree := by
    by_contra hlt
    have h0 : q.natDegree = 0 := by omega
    obtain ⟨c, hc⟩ := natDegree_eq_zero.mp h0
    rw [← hc, derivative_C] at hqd_ne
    exact hqd_ne rfl
  have hqd_deg : q.derivative.natDegree ≤ d - 1 := by
    have hqdeg : q.natDegree ≤ d := by
      rw [hq_refl]
      have h := natDegree_reflect_le (p := p) (N := d)
      omega
    exact (natDegree_derivative_le _).trans (by omega)
  have hmult_q : 1 < q.derivative.rootMultiplicity α⁻¹ := by
    have hr := rootMultiplicity_reflect_inv hqd_ne hqd_deg (inv_ne_zero hα)
    rw [inv_inv, ← hG_X1] at hr
    omega
  have hstep := (rootMultiplicity_of_one_lt_derivative_rootMultiplicity hq_splits hq_deg1 hmult_q).2
  have hp_mult := rootMultiplicity_reflect_inv hp_ne hpdeg hα
  have hG_mult := rootMultiplicity_reflect_inv hqd_ne hqd_deg (inv_ne_zero hα)
  rw [inv_inv, ← hG_X1] at hG_mult
  rw [← hq_refl] at hp_mult
  refine ⟨hp_ne, ?_⟩
  omega

/-- Iterated multiplicity lifting along `∂_t^a` (works for all `α : ℝ`). -/
theorem rootMultiplicity_of_iterate_pderiv_zero {F : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hF : F.IsHomogeneous d) (hp : (MvPolynomial.aeval ![X, (1 : ℝ[X])] F).Splits)
    (a : ℕ) (hne : MvPolynomial.aeval ![X, (1 : ℝ[X])] ((MvPolynomial.pderiv 0)^[a] F) ≠ 0)
    {α : ℝ}
    (hmult : 1 < (MvPolynomial.aeval ![X, (1 : ℝ[X])]
      ((MvPolynomial.pderiv 0)^[a] F)).rootMultiplicity α) :
    MvPolynomial.aeval ![X, (1 : ℝ[X])] F ≠ 0 ∧
      (MvPolynomial.aeval ![X, (1 : ℝ[X])] F).rootMultiplicity α =
        (MvPolynomial.aeval ![X, (1 : ℝ[X])]
          ((MvPolynomial.pderiv 0)^[a] F)).rootMultiplicity α + a := by
  induction a generalizing F d with
  | zero => exact ⟨hne, by simp⟩
  | succ a ih =>
    have hF1 := isHomogeneous_pderiv hF 0
    have hp1 := splits_pderiv_zero hp
    rw [Function.iterate_succ_apply] at hne hmult ⊢
    obtain ⟨hne1, hmult1⟩ := ih hF1 hp1 hne hmult
    obtain ⟨hne0, hmult0⟩ := rootMultiplicity_of_pderiv_zero hp hne1 (α := α) (by omega)
    exact ⟨hne0, by omega⟩

/-- Iterated multiplicity lifting along `∂_s^b` (for `α ≠ 0`). -/
theorem rootMultiplicity_of_iterate_pderiv_one {F : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hF : F.IsHomogeneous d) (hp : (MvPolynomial.aeval ![X, (1 : ℝ[X])] F).Splits)
    (b : ℕ) (hne : MvPolynomial.aeval ![X, (1 : ℝ[X])] ((MvPolynomial.pderiv 1)^[b] F) ≠ 0)
    {α : ℝ} (hα : α ≠ 0)
    (hmult : 1 < (MvPolynomial.aeval ![X, (1 : ℝ[X])]
      ((MvPolynomial.pderiv 1)^[b] F)).rootMultiplicity α) :
    MvPolynomial.aeval ![X, (1 : ℝ[X])] F ≠ 0 ∧
      (MvPolynomial.aeval ![X, (1 : ℝ[X])] F).rootMultiplicity α =
        (MvPolynomial.aeval ![X, (1 : ℝ[X])]
          ((MvPolynomial.pderiv 1)^[b] F)).rootMultiplicity α + b := by
  induction b generalizing F d with
  | zero => exact ⟨hne, by simp⟩
  | succ b ih =>
    have hF1 := isHomogeneous_pderiv hF 1
    have hp1 := splits_pderiv_one hF hp
    rw [Function.iterate_succ_apply] at hne hmult ⊢
    obtain ⟨hne1, hmult1⟩ := ih hF1 hp1 hne hmult
    obtain ⟨hne0, hmult0⟩ :=
      rootMultiplicity_of_pderiv_one hF hp hne1 hα (α := α) (by omega)
    exact ⟨hne0, by omega⟩

/-- Counterexample showing multiplicity lifting along `∂_s F` can fail at `α = 0`:
for `F(t, s) = t^2 (t - s)`, `F` is homogeneous of degree `3`, `F(t, 1)` splits over `ℝ` with
degree `3`, `(∂_s F)(t, 1) = -t^2` is nonzero and has `α = 0` as a root of multiplicity `2`, yet
`F(t, 1)` also has `0` as a root of multiplicity `2` (rather than `3`). -/
theorem lemma_2_2_s_deriv_zero_counterexample :
    let F : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 - MvPolynomial.X 1)
    F.IsHomogeneous 3 ∧
      (MvPolynomial.aeval ![X, (1 : ℝ[X])] F).Splits ∧
      (MvPolynomial.aeval ![X, (1 : ℝ[X])] F).natDegree = 3 ∧
      MvPolynomial.aeval ![X, (1 : ℝ[X])] (MvPolynomial.pderiv 1 F) ≠ 0 ∧
      (MvPolynomial.aeval ![X, (1 : ℝ[X])] (MvPolynomial.pderiv 1 F)).rootMultiplicity 0 = 2 ∧
      (MvPolynomial.aeval ![X, (1 : ℝ[X])] F).rootMultiplicity 0 = 2 := by
  intro F
  have hhom : F.IsHomogeneous 3 := by
    have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X _ 0
    have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X _ 1
    exact (h0.pow 2).mul (h0.sub h1)
  have hF_X1 : MvPolynomial.aeval ![X, (1 : ℝ[X])] F = X ^ 2 * (X - 1) := by
    simp [F]
  have hsplits : (MvPolynomial.aeval ![X, (1 : ℝ[X])] F).Splits := by
    rw [hF_X1]
    exact (Splits.X.pow 2).mul (Splits.X_sub_C 1)
  have hne1 : (X - C (1 : ℝ) : ℝ[X]) ≠ 0 := X_sub_C_ne_zero 1
  have hdeg : (MvPolynomial.aeval ![X, (1 : ℝ[X])] F).natDegree = 3 := by
    have h1ne : (X - 1 : ℝ[X]) ≠ 0 := by simpa using hne1
    rw [hF_X1, natDegree_mul (pow_ne_zero 2 (X_ne_zero (R := ℝ))) h1ne, natDegree_X_pow,
      show (X - 1 : ℝ[X]) = X - C 1 by simp, natDegree_X_sub_C]
  have hds : MvPolynomial.aeval ![X, (1 : ℝ[X])] (MvPolynomial.pderiv 1 F) = -X ^ 2 := by
    simp [F]
  have hds_ne : MvPolynomial.aeval ![X, (1 : ℝ[X])] (MvPolynomial.pderiv 1 F) ≠ 0 := by
    rw [hds, neg_ne_zero]
    exact pow_ne_zero 2 (X_ne_zero (R := ℝ))
  have hmult_X2 : (X ^ 2 : ℝ[X]).rootMultiplicity 0 = 2 := by
    rw [show (X ^ 2 : ℝ[X]) = (X - C 0) ^ 2 by simp]
    exact rootMultiplicity_X_sub_C_pow (R := ℝ) 0 2
  have hmult_ds : (MvPolynomial.aeval ![X, (1 : ℝ[X])]
      (MvPolynomial.pderiv 1 F)).rootMultiplicity 0 = 2 := by
    rw [hds, show (-X ^ 2 : ℝ[X]) = C (-1) * X ^ 2 by simp,
      rootMultiplicity_C_mul (neg_ne_zero.mpr one_ne_zero), hmult_X2]
  have hmult_F : (MvPolynomial.aeval ![X, (1 : ℝ[X])] F).rootMultiplicity 0 = 2 := by
    have hmul_ne : (X ^ 2 * (X - 1) : ℝ[X]) ≠ 0 := by
      rw [show (X - 1 : ℝ[X]) = X - C 1 by simp]
      exact mul_ne_zero (pow_ne_zero 2 (X_ne_zero (R := ℝ))) hne1
    rw [hF_X1, rootMultiplicity_mul hmul_ne]
    have h1 : (X - C (1 : ℝ) : ℝ[X]).rootMultiplicity 0 = 0 :=
      rootMultiplicity_eq_zero (by simp [IsRoot])
    rw [show (X - 1 : ℝ[X]) = X - C (1 : ℝ) by simp, h1, add_zero, hmult_X2]
  exact ⟨hhom, hsplits, hdeg, hds_ne, hmult_ds, hmult_F⟩

end BivariateSylvester

end Papers.arxiv_2205_00873
