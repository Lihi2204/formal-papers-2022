module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, "The Meta-C-finite
   Ansatz", arXiv:2206.14852 (v1), https://arxiv.org/abs/2206.14852. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Minimal
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2206_14852.FibonacciLucas

import PaperLib.Algebra.LinearRecurrence.Closure
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2206_14852.Preliminaries
import Papers.arxiv_2206_14852.ProductAnnihilator

/-!
# Diagonal and Off-Diagonal Factorization of Product Annihilators

This module formalizes Corollary 1 (`\label{factor-corollary}`), the equal-degree root-count
characterization, and the second-order and Fibonacci--Lucas product annihilator examples from
Section 4 (`\label{sec:uniform_products}`) of Robert Dougherty-Bliss, *"The Meta-C-Finite Ansatz"*
(`arXiv:2206.14852v1`). Everything is proved under standard Lean axioms.

## Main declarations

* `product_annihilator_factorization`, `product_annihilator_factorization_of_ne_zero`,
  `product_annihilator_factorization_charZero`: monic diagonal/off-diagonal factorization
  `C i j = L (i + j) * R i j` of product annihilators with degrees `2 * d - m` and
  `(m - 1) * (2 * d - m)`, C-finite coefficients, and `(i, j)`-symmetry.
* `diag_deg_eq_offDiag_deg_iff`: for `1 ≤ m ≤ d`, `2 * d - m = (m - 1) * (2 * d - m) ↔ m = 2`.
* `second_order_product_annihilator_commRing`, `second_order_product_annihilator_field`,
  `second_order_product_annihilator`, `fib_product_annihilator`,
  `fib_product_annihilator_commRing`: general second-order and Fibonacci--Lucas product
  annihilators.

## Source correspondence

* Section 4 (`\label{sec:uniform_products}`), Corollary 1 (`\label{factor-corollary}`) and
  second-order / Fibonacci--Lucas examples: `product_annihilator_factorization`,
  `product_annihilator_factorization_of_ne_zero`, `product_annihilator_factorization_charZero`,
  `diag_deg_eq_offDiag_deg_iff`, `second_order_product_annihilator_commRing`,
  `second_order_product_annihilator`, `fib_product_annihilator`.
-/

public section

namespace Papers.arxiv_2206_14852

open Finset Polynomial LinearRecurrence

/-! ### Annihilator functoriality and C-finite polynomial coefficient closure -/

section Auxiliaries
private lemma aeval_funLeft_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (Q : R[X])
    (u : ℕ → R) (n : ℕ) :
    aeval (LinearMap.funLeft S S Nat.succ) (Q.map f) (f ∘ u) n =
      f (aeval (LinearMap.funLeft R R Nat.succ) Q u n) := by
  refine Polynomial.induction_on' Q
    (fun P₁ P₂ ih₁ ih₂ ↦ by
      simp only [Polynomial.map_add, map_add, LinearMap.add_apply, Pi.add_apply, ih₁, ih₂])
    (fun k c ↦ by
      simp only [Polynomial.map_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, LinearMap.smul_apply, funLeft_succ_pow_apply, Pi.smul_apply,
        smul_eq_mul, Function.comp_apply, map_mul])
private lemma mem_annihilatorIdeal_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {Q : R[X]} {u : ℕ → R} (hQ : Q ∈ annihilatorIdeal u) : Q.map f ∈ annihilatorIdeal (f ∘ u) := by
  rw [mem_annihilatorIdeal_iff] at hQ ⊢
  ext n; rw [aeval_funLeft_map, hQ, Pi.zero_apply, map_zero, Pi.zero_apply]
private lemma mem_annihilatorIdeal_map_iff_of_injective {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Injective f) {Q : R[X]} {u : ℕ → R} :
    Q.map f ∈ annihilatorIdeal (f ∘ u) ↔ Q ∈ annihilatorIdeal u := by
  refine ⟨fun h ↦ ?_, mem_annihilatorIdeal_map f⟩
  rw [mem_annihilatorIdeal_iff] at h ⊢
  ext n; apply hf; rw [← aeval_funLeft_map, h, Pi.zero_apply, Pi.zero_apply, map_zero]
private lemma isCFinite_sum {R α : Type*} [CommRing R] (s : Finset α) (f : α → ℕ → R)
    (hf : ∀ x ∈ s, IsCFinite (f x)) : IsCFinite (fun n ↦ ∑ x ∈ s, f x n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact IsCFinite.zero
  | insert a s' ha ih =>
    rw [show (fun n ↦ ∑ x ∈ insert a s', f x n) = f a + fun n ↦ ∑ x ∈ s', f x n from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
private lemma isCFinite_coeff_mul {R : Type*} [CommRing R] {F G : ℕ → R[X]}
    (hF : ∀ k : ℕ, IsCFinite (fun n ↦ (F n).coeff k))
    (hG : ∀ k : ℕ, IsCFinite (fun n ↦ (G n).coeff k)) (k : ℕ) :
    IsCFinite (fun n ↦ (F n * G n).coeff k) := by
  rw [show (fun n ↦ (F n * G n).coeff k) =
      fun n ↦ ∑ p ∈ Finset.antidiagonal k, (F n).coeff p.1 * (G n).coeff p.2 from
    funext fun n ↦ Polynomial.coeff_mul (F n) (G n) k]
  exact isCFinite_sum (Finset.antidiagonal k) _ fun p _ ↦ (hF p.1).mul (hG p.2)
private lemma isCFinite_coeff_prod {R α : Type*} [CommRing R] (s : Finset α) (F : α → ℕ → R[X])
    (hF : ∀ x ∈ s, ∀ k : ℕ, IsCFinite (fun n ↦ (F x n).coeff k)) :
    ∀ k : ℕ, IsCFinite (fun n ↦ (∏ x ∈ s, F x n).coeff k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k; simp only [Finset.prod_empty]; exact IsCFinite.const _
  | insert a s' ha ih =>
    intro k; simpa only [Finset.prod_insert ha] using isCFinite_coeff_mul
      (hF a (Finset.mem_insert_self a s')) (ih fun x hx ↦ hF x (Finset.mem_insert_of_mem hx)) k
private lemma isCFinite_coeff_X_sub_C_mul_pow {R : Type*} [CommRing R] (c w : R) (e : ℕ) :
    ∀ k : ℕ, IsCFinite (fun n ↦ ((X - C (c * w ^ n)) ^ e).coeff k) := by
  have hlin (k : ℕ) : IsCFinite (fun n ↦ (X - C (c * w ^ n)).coeff k) := by
    have hX : IsCFinite (fun _ : ℕ ↦ (X : R[X]).coeff k) := IsCFinite.const _
    have hC : IsCFinite (fun n : ℕ ↦ (C (c * w ^ n) : R[X]).coeff k) := by
      rcases eq_or_ne k 0 with rfl | hk
      · simp only [coeff_C_zero]
        have hw : IsCFinite (fun n : ℕ ↦ w ^ n) := by
          simpa only [pow_zero, one_mul] using (isSolution_ofMonic_pow_mul_pow w 0).isCFinite
        exact hw.smul c
      · simp only [coeff_C_of_ne_zero hk]; exact IsCFinite.zero
    have heq : (fun n ↦ ((X : R[X]) - C (c * w ^ n)).coeff k) =
        (fun _ ↦ (X : R[X]).coeff k) - fun n ↦ (C (c * w ^ n) : R[X]).coeff k :=
      funext fun _ ↦ coeff_sub _ _ k
    rw [heq]; exact hX.sub hC
  exact fun k ↦ by simpa only [Finset.prod_const, Finset.card_range] using
    isCFinite_coeff_prod (Finset.range e) (fun _ n ↦ X - C (c * w ^ n)) (fun _ _ ↦ hlin) k
private lemma minRecurrence_order_pos_of_ne_zero {K : Type*} [Field K] {a : ℕ → K}
    (ha : IsCFinite a) (ha_ne : a ≠ 0) : 0 < (minRecurrence a).order := by
  by_contra hnp; have hord0 : (minRecurrence a).order = 0 := Nat.eq_zero_of_not_pos hnp
  have hsol := isSolution_minRecurrence ha; refine ha_ne (funext fun n ↦ ?_)
  have hn := hsol n; conv_lhs at hn => rw [hord0, add_zero]
  exact hn.trans (Finset.sum_eq_zero fun i _ ↦ False.elim (Nat.not_lt_zero i.1 (hord0 ▸ i.2)))
end Auxiliaries

/-! ### Diagonal and off-diagonal factorization of product annihilators -/

section ProductFactorization
section SplitHelpers
variable {L : Type*} [Field L] [DecidableEq L]

private noncomputable def diagFactorPoly (P : L[X]) (t : ℕ) : L[X] :=
  ∏ r ∈ P.roots.toFinset, (X - C (r ^ t)) ^ (2 * P.rootMultiplicity r - 1)
private noncomputable def offDiagFactorPoly (P : L[X]) (i j : ℕ) : L[X] :=
  ∏ q ∈ (P.roots.toFinset ×ˢ P.roots.toFinset).filter (fun q ↦ q.1 ≠ q.2),
    (X - C (q.1 ^ i * q.2 ^ j)) ^ (P.rootMultiplicity q.1 + P.rootMultiplicity q.2 - 1)
private lemma diagFactorPoly_monic (P : L[X]) (t : ℕ) : (diagFactorPoly P t).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ (monic_X_sub_C _).pow _
private lemma offDiagFactorPoly_monic (P : L[X]) (i j : ℕ) : (offDiagFactorPoly P i j).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ (monic_X_sub_C _).pow _
private lemma one_le_rootMultiplicity_of_mem {P : L[X]} (hmon : P.Monic) {r : L}
    (hr : r ∈ P.roots.toFinset) : 1 ≤ P.rootMultiplicity r :=
  Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hmon.ne_zero).mpr
    ((Polynomial.mem_roots hmon.ne_zero).mp (Multiset.mem_toFinset.mp hr)))

private lemma diagFactorPoly_mul_offDiagFactorPoly (P : L[X]) (i j : ℕ) :
    diagFactorPoly P (i + j) * offDiagFactorPoly P i j =
      ∏ q ∈ P.roots.toFinset ×ˢ P.roots.toFinset,
        (X - C (q.1 ^ i * q.2 ^ j)) ^ (P.rootMultiplicity q.1 + P.rootMultiplicity q.2 - 1) := by
  set s := P.roots.toFinset
  let f (q : L × L) : L[X] :=
    (X - C (q.1 ^ i * q.2 ^ j)) ^ (P.rootMultiplicity q.1 + P.rootMultiplicity q.2 - 1)
  have hdiag : diagFactorPoly P (i + j) = ∏ q ∈ (s ×ˢ s).filter (fun q ↦ q.1 = q.2), f q := by
    dsimp only [diagFactorPoly, f, s]
    refine Finset.prod_bij (fun r _ ↦ (r, r))
      (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr, hr⟩, rfl⟩)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
      (fun q hq ↦ ⟨q.1, (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1,
        Prod.ext rfl (Finset.mem_filter.mp hq).2⟩) (fun r _ ↦ by rw [pow_add, two_mul])
  dsimp only [offDiagFactorPoly, s]
  change diagFactorPoly P (i + j) * ∏ q ∈ (s ×ˢ s).filter (fun q ↦ ¬ q.1 = q.2), f q =
    ∏ q ∈ s ×ˢ s, f q
  rw [hdiag]; exact Finset.prod_filter_mul_prod_filter_not (s ×ˢ s) (fun q ↦ q.1 = q.2) f

private lemma offDiagFactorPoly_symm (P : L[X]) (i j : ℕ) :
    offDiagFactorPoly P i j = offDiagFactorPoly P j i := by
  dsimp only [offDiagFactorPoly]
  have hswap {q : L × L}
      (hq : q ∈ (P.roots.toFinset ×ˢ P.roots.toFinset).filter (fun q ↦ q.1 ≠ q.2)) :
      q.swap ∈ (P.roots.toFinset ×ˢ P.roots.toFinset).filter (fun q ↦ q.1 ≠ q.2) := by
    obtain ⟨hq_mem, hq_ne⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp hq_mem).2, (Finset.mem_product.mp hq_mem).1⟩, hq_ne.symm⟩
  refine Finset.prod_bij (fun q _ ↦ q.swap) (fun _ hq ↦ hswap hq)
    (fun _ _ _ _ h ↦ by simpa using congrArg Prod.swap h)
    (fun q hq ↦ ⟨q.swap, hswap hq, Prod.swap_swap q⟩) fun q _ ↦ by
      simp only [Prod.fst_swap, Prod.snd_swap, mul_comm (q.1 ^ i) (q.2 ^ j),
        add_comm (P.rootMultiplicity q.1) (P.rootMultiplicity q.2)]

private lemma diagFactorPoly_natDegree {P : L[X]} (hmon : P.Monic) (hsplit : P.Splits)
    (hd : 0 < P.natDegree) (t : ℕ) :
    (diagFactorPoly P t).natDegree = 2 * P.natDegree - P.roots.toFinset.card := by
  set s := P.roots.toFinset
  have hsum := sum_roots_toFinset_rootMultiplicity_eq_natDegree hmon hsplit
  have _ := card_roots_toFinset_bounds_of_pos hmon hsplit hd
  have hdeg : (diagFactorPoly P t).natDegree = ∑ r ∈ s, (2 * P.rootMultiplicity r - 1) := by
    dsimp only [diagFactorPoly]
    rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ (monic_X_sub_C _).pow _)]
    simp only [natDegree_pow, natDegree_X_sub_C, mul_one, s]
  have hadd : (∑ r ∈ s, (2 * P.rootMultiplicity r - 1)) + s.card = 2 * P.natDegree := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, show ∑ r ∈ s,
        (2 * P.rootMultiplicity r - 1 + 1) = ∑ r ∈ s, 2 * P.rootMultiplicity r from
      Finset.sum_congr rfl fun r hr ↦ by have := one_le_rootMultiplicity_of_mem hmon hr; omega,
      ← Finset.mul_sum, hsum]
  omega
private lemma offDiagFactorPoly_natDegree {P : L[X]} (hmon : P.Monic) (hsplit : P.Splits)
    (hd : 0 < P.natDegree) (i j : ℕ) :
    (offDiagFactorPoly P i j).natDegree =
      (P.roots.toFinset.card - 1) * (2 * P.natDegree - P.roots.toFinset.card) := by
  set s := P.roots.toFinset; set m := s.card; set d := P.natDegree
  have hsum := sum_roots_toFinset_rootMultiplicity_eq_natDegree hmon hsplit
  have ⟨hm₁, hmd⟩ := card_roots_toFinset_bounds_of_pos hmon hsplit hd
  have hdeg_tot : (diagFactorPoly P (i + j)).natDegree + (offDiagFactorPoly P i j).natDegree =
      ∑ q ∈ s ×ˢ s, (P.rootMultiplicity q.1 + P.rootMultiplicity q.2 - 1) := by
    rw [← Polynomial.natDegree_mul (diagFactorPoly_monic P (i + j)).ne_zero
      (offDiagFactorPoly_monic P i j).ne_zero, diagFactorPoly_mul_offDiagFactorPoly P i j,
      natDegree_prod_of_monic _ _ (fun _ _ ↦ (monic_X_sub_C _).pow _)]
    simp only [natDegree_pow, natDegree_X_sub_C, mul_one, s]
  have htot_add : (∑ q ∈ s ×ˢ s, (P.rootMultiplicity q.1 + P.rootMultiplicity q.2 - 1)) + m * m =
      2 * m * d := by
    rw [← Finset.card_product s s, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib,
      show ∑ q ∈ s ×ˢ s, (P.rootMultiplicity q.1 + P.rootMultiplicity q.2 - 1 + 1) =
          ∑ q ∈ s ×ˢ s, (P.rootMultiplicity q.1 + P.rootMultiplicity q.2) from
        Finset.sum_congr rfl fun q hq ↦ by
          have := one_le_rootMultiplicity_of_mem hmon (Finset.mem_product.mp hq).1; omega,
      Finset.sum_product]
    simp_rw [show ∀ u : L, ∑ v ∈ s, (P.rootMultiplicity u + P.rootMultiplicity v) =
        m * P.rootMultiplicity u + d from fun u ↦ by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hsum]]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hsum]; ring
  have hL : (diagFactorPoly P (i + j)).natDegree = 2 * d - m :=
    diagFactorPoly_natDegree hmon hsplit hd (i + j)
  have hident₁ : (2 * d - m) + (m - 1) * (2 * d - m) = m * (2 * d - m) := by
    calc (2 * d - m) + (m - 1) * (2 * d - m) = (1 + (m - 1)) * (2 * d - m) := by ring
      _ = m * (2 * d - m) := by rw [Nat.add_sub_of_le hm₁]
  have hident₂ : m * (2 * d - m) + m * m = 2 * m * d := by
    rw [Nat.mul_sub_left_distrib, show m * (2 * d) = 2 * m * d by ring]
    exact Nat.sub_add_cancel (by nlinarith)
  change (offDiagFactorPoly P i j).natDegree = (m - 1) * (2 * d - m); linarith
private lemma isCFinite_diagFactorPoly_coeff (P : L[X]) (k : ℕ) :
    IsCFinite (fun s ↦ (diagFactorPoly P s).coeff k) := by
  dsimp only [diagFactorPoly]
  refine isCFinite_coeff_prod (R := L) P.roots.toFinset _ (fun r _ ↦ ?_) k
  simpa only [one_mul] using
    isCFinite_coeff_X_sub_C_mul_pow (1 : L) r (2 * P.rootMultiplicity r - 1)
private lemma isCFinite_offDiagFactorPoly_coeff_left (P : L[X]) (k j : ℕ) :
    IsCFinite (fun i ↦ (offDiagFactorPoly P i j).coeff k) := by
  dsimp only [offDiagFactorPoly]
  refine isCFinite_coeff_prod (R := L)
    ((P.roots.toFinset ×ˢ P.roots.toFinset).filter (fun q ↦ q.1 ≠ q.2)) _ (fun q _ ↦ ?_) k
  simpa only [mul_comm (q.2 ^ j) (q.1 ^ _)] using
    isCFinite_coeff_X_sub_C_mul_pow (q.2 ^ j) q.1
      (P.rootMultiplicity q.1 + P.rootMultiplicity q.2 - 1)
private lemma diagFactorPoly_mul_offDiagFactorPoly_mem_annihilatorIdeal {P : L[X]}
    (hmon : P.Monic) (hsplit : P.Splits) {a : ℕ → L} (ha : P ∈ annihilatorIdeal a) (i j : ℕ) :
    diagFactorPoly P (i + j) * offDiagFactorPoly P i j ∈
      annihilatorIdeal (fun n ↦ a (n * i) * a (n * j)) := by
  rw [diagFactorPoly_mul_offDiagFactorPoly]
  have ha_prod : (∏ r ∈ P.roots.toFinset, (X - C r) ^ P.rootMultiplicity r) ∈
      annihilatorIdeal a := eq_prod_roots_toFinset_pow_rootMultiplicity hmon hsplit ▸ ha
  exact prod_product_X_sub_C_pow_mem_annihilatorIdeal_mul_decimate (r := id) (Set.injOn_id _)
    (fun _ hr ↦ one_le_rootMultiplicity_of_mem hmon hr) ha_prod i j
end SplitHelpers

/-- **Diagonal and off-diagonal factorization of product annihilators.** Over an algebraically
closed field `K`, for any C-finite `a : ℕ → K` of positive minimal order
`d = (minRecurrence a).order` with `m = ((minCharPoly a).rootSet K).ncard` distinct roots,
`1 ≤ m ≤ d` and `n ↦ a (n * i) * a (n * j)` is annihilated by monic polynomials
`C i j = L (i + j) * R i j` of degrees `2 * d - m` and `(m - 1) * (2 * d - m)`, with C-finite
coefficients of `L s` in `s` and symmetric C-finite coefficients of `R i j` in `i` and `j`. -/
theorem product_annihilator_factorization {K : Type*} [Field K] [IsAlgClosed K] {a : ℕ → K}
    (ha : IsCFinite a) (hd : 0 < (minRecurrence a).order) :
    let d := (minRecurrence a).order; let m := ((minCharPoly a).rootSet K).ncard
    (1 ≤ m ∧ m ≤ d) ∧
      ∃ (C : ℕ → ℕ → K[X]) (L : ℕ → K[X]) (R : ℕ → ℕ → K[X]),
        (∀ i j : ℕ, (C i j).Monic ∧ C i j ∈ annihilatorIdeal (fun n ↦ a (n * i) * a (n * j)) ∧
          C i j = L (i + j) * R i j) ∧
        (∀ s : ℕ, (L s).Monic ∧ (L s).natDegree = 2 * d - m ∧
          (L s).degree = ((2 * d - m : ℕ) : WithBot ℕ)) ∧
        (∀ i j : ℕ, (R i j).Monic ∧ (R i j).natDegree = (m - 1) * (2 * d - m) ∧
          (R i j).degree = (((m - 1) * (2 * d - m) : ℕ) : WithBot ℕ)) ∧
        (∀ i j : ℕ, R i j = R j i) ∧ (∀ k : ℕ, IsCFinite (fun s ↦ (L s).coeff k)) ∧
        (∀ k : ℕ, (∀ j : ℕ, IsCFinite (fun i ↦ (R i j).coeff k)) ∧
          (∀ i : ℕ, IsCFinite (fun j ↦ (R i j).coeff k)) ∧
          (∀ i j : ℕ, (R i j).coeff k = (R j i).coeff k)) := by
  classical
  dsimp only; set P := minCharPoly a
  have hmon : P.Monic := monic_minCharPoly ha; have hsplit : P.Splits := IsAlgClosed.splits P
  have hdP : 0 < P.natDegree := by rwa [← minRecurrence_order]
  rw [show (P.rootSet K).ncard = P.roots.toFinset.card by
    rw [Polynomial.rootSet_def, Polynomial.aroots_def, Algebra.algebraMap_self, Polynomial.map_id,
      Set.ncard_coe_finset], minRecurrence_order a]
  have ha_mem : P ∈ annihilatorIdeal a :=
    (minCharPoly_dvd_iff_mem_annihilatorIdeal (u := a) (P := P)).mp dvd_rfl
  refine ⟨card_roots_toFinset_bounds_of_pos hmon hsplit hdP,
    fun i j ↦ diagFactorPoly P (i + j) * offDiagFactorPoly P i j,
    diagFactorPoly P, offDiagFactorPoly P,
    fun i j ↦ ⟨(diagFactorPoly_monic P (i + j)).mul (offDiagFactorPoly_monic P i j),
      diagFactorPoly_mul_offDiagFactorPoly_mem_annihilatorIdeal hmon hsplit ha_mem i j, rfl⟩,
    fun s ↦ ?_, fun i j ↦ ?_, offDiagFactorPoly_symm P, isCFinite_diagFactorPoly_coeff P,
    fun k ↦ ⟨isCFinite_offDiagFactorPoly_coeff_left P k, fun i ↦ ?_,
      fun i j ↦ by rw [offDiagFactorPoly_symm]⟩⟩
  · have hdeg := diagFactorPoly_natDegree hmon hsplit hdP s
    exact ⟨diagFactorPoly_monic P s, hdeg,
      (Polynomial.degree_eq_natDegree (diagFactorPoly_monic P s).ne_zero).trans (congrArg _ hdeg)⟩
  · have hdeg := offDiagFactorPoly_natDegree hmon hsplit hdP i j
    exact ⟨offDiagFactorPoly_monic P i j, hdeg,
      (Polynomial.degree_eq_natDegree (offDiagFactorPoly_monic P i j).ne_zero).trans
        (congrArg _ hdeg)⟩
  · rw [show (fun j ↦ (offDiagFactorPoly P i j).coeff k) =
        fun j ↦ (offDiagFactorPoly P j i).coeff k from
      funext fun j ↦ by rw [offDiagFactorPoly_symm]]
    exact isCFinite_offDiagFactorPoly_coeff_left P k i

/-- Variant of `product_annihilator_factorization` for any nonzero C-finite `a : ℕ → K`. -/
theorem product_annihilator_factorization_of_ne_zero {K : Type*} [Field K] [IsAlgClosed K]
    {a : ℕ → K} (ha : IsCFinite a) (ha_ne : a ≠ 0) :
    let ord := (minRecurrence a).order; let m₀ := ((minCharPoly a).rootSet K).ncard
    (1 ≤ m₀ ∧ m₀ ≤ ord) ∧
      ∃ (C_prod : ℕ → ℕ → K[X]) (L_diag : ℕ → K[X]) (R_off : ℕ → ℕ → K[X]),
        (∀ i j : ℕ, (C_prod i j).Monic ∧
          C_prod i j ∈ annihilatorIdeal (fun n ↦ a (n * i) * a (n * j)) ∧
          C_prod i j = L_diag (i + j) * R_off i j) ∧
        (∀ t : ℕ, (L_diag t).Monic ∧ (L_diag t).natDegree = 2 * ord - m₀ ∧
          (L_diag t).degree = ((2 * ord - m₀ : ℕ) : WithBot ℕ)) ∧
        (∀ i j : ℕ, (R_off i j).Monic ∧ (R_off i j).natDegree = (m₀ - 1) * (2 * ord - m₀) ∧
          (R_off i j).degree = (((m₀ - 1) * (2 * ord - m₀) : ℕ) : WithBot ℕ)) ∧
        (∀ i j : ℕ, R_off i j = R_off j i) ∧ (∀ k : ℕ, IsCFinite (fun t ↦ (L_diag t).coeff k)) ∧
        (∀ k : ℕ, (∀ j : ℕ, IsCFinite (fun i ↦ (R_off i j).coeff k)) ∧
          (∀ i : ℕ, IsCFinite (fun j ↦ (R_off i j).coeff k)) ∧
          (∀ i j : ℕ, (R_off i j).coeff k = (R_off j i).coeff k)) :=
  product_annihilator_factorization ha (minRecurrence_order_pos_of_ne_zero ha ha_ne)

/-! ### Galois descent of the product-annihilator factorization in characteristic zero -/

private lemma rootMultiplicity_algEquiv_eq {K : Type*} [Field K] {P₀ : K[X]}
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (r : AlgebraicClosure K) :
    (P₀.map (algebraMap K (AlgebraicClosure K))).rootMultiplicity (σ r) =
      (P₀.map (algebraMap K (AlgebraicClosure K))).rootMultiplicity r := by
  set P := P₀.map (algebraMap K (AlgebraicClosure K))
  have hmap : P.map σ.toRingHom = P := by rw [Polynomial.map_map]; congr 1; ext; exact σ.commutes _
  have hmult := Polynomial.eq_rootMultiplicity_map (p := P) (f := σ.toRingHom) σ.injective r
  rw [hmap] at hmult; exact hmult.symm
private lemma mem_roots_toFinset_algEquiv_iff {K : Type*} [Field K]
    [DecidableEq (AlgebraicClosure K)] {P₀ : K[X]} (hP₀ : P₀.Monic)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (r : AlgebraicClosure K) :
    σ r ∈ (P₀.map (algebraMap K (AlgebraicClosure K))).roots.toFinset ↔
      r ∈ (P₀.map (algebraMap K (AlgebraicClosure K))).roots.toFinset := by
  have hne : P₀.map (algebraMap K (AlgebraicClosure K)) ≠ 0 := (hP₀.map _).ne_zero
  rw [Multiset.mem_toFinset, Multiset.mem_toFinset, Polynomial.mem_roots hne,
    Polynomial.mem_roots hne, ← Polynomial.rootMultiplicity_pos hne,
    ← Polynomial.rootMultiplicity_pos hne, rootMultiplicity_algEquiv_eq σ r]
private lemma diagFactorPoly_algEquiv_invariant {K : Type*} [Field K]
    [DecidableEq (AlgebraicClosure K)] {P₀ : K[X]} (hP₀ : P₀.Monic) (t : ℕ)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    (diagFactorPoly (P₀.map (algebraMap K (AlgebraicClosure K))) t).map σ.toRingHom =
      diagFactorPoly (P₀.map (algebraMap K (AlgebraicClosure K))) t := by
  dsimp only [diagFactorPoly]; rw [Polynomial.map_prod]
  refine Finset.prod_bij (fun r _ ↦ σ r)
    (fun r hr ↦ (mem_roots_toFinset_algEquiv_iff hP₀ σ r).mpr hr) (fun _ _ _ _ h ↦ σ.injective h)
    (fun y hy ↦ ⟨σ.symm y, (mem_roots_toFinset_algEquiv_iff hP₀ σ.symm y).mpr hy,
      σ.apply_symm_apply y⟩) fun r _ ↦ ?_
  rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    rootMultiplicity_algEquiv_eq σ r, show σ.toRingHom (r ^ t) = (σ r) ^ t from map_pow σ r t]
private lemma offDiagFactorPoly_algEquiv_invariant {K : Type*} [Field K]
    [DecidableEq (AlgebraicClosure K)] {P₀ : K[X]} (hP₀ : P₀.Monic) (i j : ℕ)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    (offDiagFactorPoly (P₀.map (algebraMap K (AlgebraicClosure K))) i j).map σ.toRingHom =
      offDiagFactorPoly (P₀.map (algebraMap K (AlgebraicClosure K))) i j := by
  set P := P₀.map (algebraMap K (AlgebraicClosure K))
  have hmem (τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) {q : AlgebraicClosure K × _}
      (hq : q ∈ (P.roots.toFinset ×ˢ P.roots.toFinset).filter (fun q ↦ q.1 ≠ q.2)) :
      (τ q.1, τ q.2) ∈ (P.roots.toFinset ×ˢ P.roots.toFinset).filter (fun q ↦ q.1 ≠ q.2) := by
    obtain ⟨hq_mem, hq_ne⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(mem_roots_toFinset_algEquiv_iff hP₀ τ q.1).mpr (Finset.mem_product.mp hq_mem).1,
        (mem_roots_toFinset_algEquiv_iff hP₀ τ q.2).mpr (Finset.mem_product.mp hq_mem).2⟩,
      τ.injective.ne hq_ne⟩
  dsimp only [offDiagFactorPoly]; rw [Polynomial.map_prod]
  refine Finset.prod_bij (fun q _ ↦ (σ q.1, σ q.2)) (fun _ hq ↦ hmem σ hq)
    (fun _ _ _ _ h ↦ Prod.ext (σ.injective (Prod.mk.inj h).1) (σ.injective (Prod.mk.inj h).2))
    (fun y hy ↦ ⟨(σ.symm y.1, σ.symm y.2), hmem σ.symm hy,
      Prod.ext (σ.apply_symm_apply y.1) (σ.apply_symm_apply y.2)⟩) fun q _ ↦ ?_
  rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    rootMultiplicity_algEquiv_eq σ q.1, rootMultiplicity_algEquiv_eq σ q.2,
    show σ.toRingHom (q.1 ^ i * q.2 ^ j) = (σ q.1) ^ i * (σ q.2) ^ j by simp]

/-- **Galois-descended factorization of product annihilators in characteristic zero.** Over any
characteristic-zero field `K`, for `a : ℕ → K` C-finite of positive minimal order
`d = (minRecurrence a).order` with `m = ((minCharPoly a).rootSet (AlgebraicClosure K)).ncard`
distinct roots, `1 ≤ m ≤ d` and there exist `K`-rational polynomial families `C_K`, `L_K`, `R_K`
with `C_K i j = L_K (i + j) * R_K i j` of degrees `2 * d - m` and `(m - 1) * (2 * d - m)` and
symmetric C-finite coefficients over `K`. -/
theorem product_annihilator_factorization_charZero {K : Type*} [Field K] [CharZero K]
    {a : ℕ → K} (ha : IsCFinite a) (hd : 0 < (minRecurrence a).order) :
    let d := (minRecurrence a).order
    let m := ((minCharPoly a).rootSet (AlgebraicClosure K)).ncard
    (1 ≤ m ∧ m ≤ d) ∧
      ∃ (C_K : ℕ → ℕ → K[X]) (L_K : ℕ → K[X]) (R_K : ℕ → ℕ → K[X]),
        (∀ i j : ℕ, (C_K i j).Monic ∧ C_K i j ∈ annihilatorIdeal (fun n ↦ a (n * i) * a (n * j)) ∧
          C_K i j = L_K (i + j) * R_K i j) ∧
        (∀ s : ℕ, (L_K s).Monic ∧ (L_K s).natDegree = 2 * d - m ∧
          (L_K s).degree = ((2 * d - m : ℕ) : WithBot ℕ)) ∧
        (∀ i j : ℕ, (R_K i j).Monic ∧ (R_K i j).natDegree = (m - 1) * (2 * d - m) ∧
          (R_K i j).degree = (((m - 1) * (2 * d - m) : ℕ) : WithBot ℕ)) ∧
        (∀ i j : ℕ, R_K i j = R_K j i) ∧ (∀ k : ℕ, IsCFinite (fun s ↦ (L_K s).coeff k)) ∧
        (∀ k : ℕ, (∀ j : ℕ, IsCFinite (fun i ↦ (R_K i j).coeff k)) ∧
          (∀ i : ℕ, IsCFinite (fun j ↦ (R_K i j).coeff k)) ∧
          (∀ i j : ℕ, (R_K i j).coeff k = (R_K j i).coeff k)) := by
  classical
  dsimp only; let ι := algebraMap K (AlgebraicClosure K); set P₀ := minCharPoly a; set P := P₀.map ι
  have hP₀_mon : P₀.Monic := monic_minCharPoly ha; have hP_mon : P.Monic := hP₀_mon.map ι
  have hP_split : P.Splits := IsAlgClosed.splits P
  have hd_eq : (minRecurrence a).order = P.natDegree := by
    rw [minRecurrence_order, hP₀_mon.natDegree_map ι]
  have hdP : 0 < P.natDegree := hd_eq ▸ hd
  rw [show (P₀.rootSet (AlgebraicClosure K)).ncard = P.roots.toFinset.card by
    rw [Polynomial.rootSet_def, Polynomial.aroots_def, Set.ncard_coe_finset], hd_eq]
  choose L hL_map hL_mon_imp hL_deg using fun s : ℕ ↦
    exists_poly_map_eq_of_algEquiv_invariant (diagFactorPoly_algEquiv_invariant hP₀_mon s)
  choose R hR_map hR_mon_imp hR_deg using fun p : ℕ × ℕ ↦
    exists_poly_map_eq_of_algEquiv_invariant (offDiagFactorPoly_algEquiv_invariant hP₀_mon p.1 p.2)
  have hL_mon (s : ℕ) : (L s).Monic := hL_mon_imp s (diagFactorPoly_monic P s)
  have hR_mon (i j : ℕ) : (R (i, j)).Monic := hR_mon_imp (i, j) (offDiagFactorPoly_monic P i j)
  have hR_sym (i j : ℕ) : R (i, j) = R (j, i) := Polynomial.map_injective ι ι.injective <| by
    rw [hR_map (i, j), hR_map (j, i), offDiagFactorPoly_symm]
  have haL_mem : P ∈ annihilatorIdeal (ι ∘ a) := mem_annihilatorIdeal_map ι
    ((minCharPoly_dvd_iff_mem_annihilatorIdeal (u := a) (P := P₀)).mp dvd_rfl)
  refine ⟨card_roots_toFinset_bounds_of_pos hP_mon hP_split hdP,
    fun i j ↦ L (i + j) * R (i, j), L, fun i j ↦ R (i, j), ?_, ?_, ?_, hR_sym, ?_, ?_⟩
  · intro i j; refine ⟨(hL_mon (i + j)).mul (hR_mon i j), ?_, rfl⟩
    rw [← mem_annihilatorIdeal_map_iff_of_injective ι.injective, Polynomial.map_mul,
      hL_map (i + j), hR_map (i, j), show ι ∘ (fun n ↦ a (n * i) * a (n * j)) =
        fun n ↦ (ι ∘ a) (n * i) * (ι ∘ a) (n * j) from funext fun n ↦ map_mul ι _ _]
    exact diagFactorPoly_mul_offDiagFactorPoly_mem_annihilatorIdeal hP_mon hP_split haL_mem i j
  · intro s; have hdeg := (hL_deg s).trans (diagFactorPoly_natDegree hP_mon hP_split hdP s)
    exact ⟨hL_mon s, hdeg,
      (Polynomial.degree_eq_natDegree (hL_mon s).ne_zero).trans (congrArg _ hdeg)⟩
  · intro i j
    have hdeg := (hR_deg (i, j)).trans (offDiagFactorPoly_natDegree hP_mon hP_split hdP i j)
    exact ⟨hR_mon i j, hdeg,
      (Polynomial.degree_eq_natDegree (hR_mon i j).ne_zero).trans (congrArg _ hdeg)⟩
  · intro k; apply isCFinite_of_algClosure
    rw [show ι ∘ (fun s ↦ (L s).coeff k) = fun s ↦ (diagFactorPoly P s).coeff k from
      funext fun s ↦ (Polynomial.coeff_map (p := L s) (f := ι) (n := k)).symm.trans
        (congrArg (fun Q ↦ Q.coeff k) (hL_map s))]
    exact isCFinite_diagFactorPoly_coeff P k
  · intro k
    have hleft (j : ℕ) : IsCFinite (fun i ↦ (R (i, j)).coeff k) := by
      apply isCFinite_of_algClosure
      rw [show ι ∘ (fun i ↦ (R (i, j)).coeff k) = fun i ↦ (offDiagFactorPoly P i j).coeff k from
        funext fun i ↦ (Polynomial.coeff_map (p := R (i, j)) (f := ι) (n := k)).symm.trans
          (congrArg (fun Q ↦ Q.coeff k) (hR_map (i, j)))]
      exact isCFinite_offDiagFactorPoly_coeff_left P k j
    refine ⟨hleft, fun i ↦ ?_, fun i j ↦ congrArg (fun Q ↦ Q.coeff k) (hR_sym i j)⟩
    rw [show (fun j ↦ (R (i, j)).coeff k) = fun j ↦ (R (j, i)).coeff k from
      funext fun j ↦ by rw [hR_sym]]; exact hleft i

/-- For `1 ≤ m` and `m ≤ d`, `2 * d - m = (m - 1) * (2 * d - m)` holds if and only if `m = 2`. -/
theorem diag_deg_eq_offDiag_deg_iff {d m : ℕ} (hm₁ : 1 ≤ m) (hmd : m ≤ d) :
    2 * d - m = (m - 1) * (2 * d - m) ↔ m = 2 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  rcases lt_trichotomy m 2 with hm_lt | rfl | hm_gt
  · rw [show m = 1 by omega] at h; simp at h; omega
  · rfl
  · have := Nat.mul_le_mul_right (2 * d - m) (show 2 ≤ m - 1 by omega); omega
end ProductFactorization

/-! ### Second-order product annihilators and the Fibonacci--Lucas specialization -/

section SecondOrderAndFibonacci
private noncomputable def quadProdPoly {S : Type*} [CommRing S] (x y : S) (i j : ℕ) : S[X] :=
  (X ^ 2 - C (x ^ (i + j) + y ^ (i + j)) * X + C ((x * y) ^ (i + j))) *
    (X ^ 2 - C (x ^ i * y ^ j + y ^ i * x ^ j) * X + C ((x * y) ^ (i + j)))
private lemma map_quadProdPoly {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (x y : S)
    (i j : ℕ) : (quadProdPoly x y i j).map f = quadProdPoly (f x) (f y) i j := by
  dsimp only [quadProdPoly]; simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_add, map_mul, map_pow]
private lemma second_order_product_annihilator_field_aux {K : Type*} [Field K] {r₁ r₂ : K}
    {a : ℕ → K} (ha : (X - C r₁) * (X - C r₂) ∈ annihilatorIdeal a) (i j : ℕ) :
    quadProdPoly r₁ r₂ i j ∈ annihilatorIdeal (fun n ↦ a (n * i) * a (n * j)) := by
  dsimp only [quadProdPoly]
  rw [show (X ^ 2 - C (r₁ ^ (i + j) + r₂ ^ (i + j)) * X + C ((r₁ * r₂) ^ (i + j))) *
        (X ^ 2 - C (r₁ ^ i * r₂ ^ j + r₂ ^ i * r₁ ^ j) * X + C ((r₁ * r₂) ^ (i + j))) =
      (X - C (r₁ ^ i * r₁ ^ j)) * (X - C (r₁ ^ i * r₂ ^ j)) *
        (X - C (r₂ ^ i * r₁ ^ j)) * (X - C (r₂ ^ i * r₂ ^ j)) by
    rw [mul_pow, pow_add r₁ i j, pow_add r₂ i j]; simp only [map_add, map_mul]; ring]
  rcases eq_or_ne r₁ r₂ with rfl | hne
  · have ha_sq : (X - C r₁) ^ 2 ∈ annihilatorIdeal a := by simpa only [sq] using ha
    have hmul := X_sub_C_pow_mem_annihilatorIdeal_mul (a := 1) (b := 1)
      (X_sub_C_pow_mem_annihilatorIdeal_decimate ha_sq i)
      (X_sub_C_pow_mem_annihilatorIdeal_decimate ha_sq j)
    rw [show (X - C (r₁ ^ i * r₁ ^ j)) * (X - C (r₁ ^ i * r₁ ^ j)) *
        (X - C (r₁ ^ i * r₁ ^ j)) * (X - C (r₁ ^ i * r₁ ^ j)) =
      (X - C (r₁ ^ i * r₁ ^ j)) * (X - C (r₁ ^ i * r₁ ^ j)) ^ (1 + 1 + 1) by ring]
    exact Ideal.mul_mem_left _ _ hmul
  · let r : Fin 2 → K := ![r₁, r₂]
    have hinj : Set.InjOn r (Finset.univ : Finset (Fin 2)) := fun x _ y _ hxy ↦ by
      fin_cases x <;> fin_cases y <;> simp [r, hne, hne.symm] at hxy ⊢
    have ha_prod : (∏ x ∈ (Finset.univ : Finset (Fin 2)), (X - C (r x)) ^ 1) ∈
        annihilatorIdeal a := by simpa [Fin.prod_univ_two, r] using ha
    have hkill := prod_product_X_sub_C_pow_mem_annihilatorIdeal_mul_decimate hinj
      (μ := fun _ ↦ 1) (fun _ _ ↦ le_rfl) ha_prod i j
    rwa [show (∏ p ∈ (Finset.univ : Finset (Fin 2)) ×ˢ (Finset.univ : Finset (Fin 2)),
          (X - C (r p.1 ^ i * r p.2 ^ j)) ^ (1 + 1 - 1)) =
        (X - C (r₁ ^ i * r₁ ^ j)) * (X - C (r₁ ^ i * r₂ ^ j)) *
          (X - C (r₂ ^ i * r₁ ^ j)) * (X - C (r₂ ^ i * r₂ ^ j)) by
      rw [Finset.prod_product]; simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, add_tsub_cancel_right, pow_one, r]; ring]
      at hkill
private def univSecondOrderSeq {A : Type*} [CommRing A] (x₀ x₁ x₂ x₃ : A) : ℕ → A
  | 0 => x₂ | 1 => x₃
  | n + 2 => (x₀ + x₁) * univSecondOrderSeq x₀ x₁ x₂ x₃ (n + 1) -
      x₀ * x₁ * univSecondOrderSeq x₀ x₁ x₂ x₃ n
private lemma second_order_aeval_apply {A : Type*} [CommRing A] (x₀ x₁ : A) (v : ℕ → A) (n : ℕ) :
    aeval (LinearMap.funLeft A A Nat.succ) ((X - C x₀) * (X - C x₁)) v n =
      v (n + 2) - (x₀ + x₁) * v (n + 1) + x₀ * x₁ * v n := by
  rw [show (X - C x₀) * (X - C x₁) = monomial 2 1 - monomial 1 (x₀ + x₁) + monomial 0 (x₀ * x₁) by
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
    simp only [map_one, one_mul, pow_one, pow_zero, mul_one, map_add, map_mul]; ring]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, Pi.add_apply,
    Pi.sub_apply, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    LinearMap.smul_apply, funLeft_succ_pow_apply, Pi.smul_apply, smul_eq_mul, add_zero]; ring

/-- Over any commutative ring `R`, if `(X - C r₁) * (X - C r₂)` annihilates `a : ℕ → R`, then
`(X ^ 2 - C (r₁ ^ (i + j) + r₂ ^ (i + j)) * X + C ((r₁ * r₂) ^ (i + j))) *`
`(X ^ 2 - C (r₁ ^ i * r₂ ^ j + r₂ ^ i * r₁ ^ j) * X + C ((r₁ * r₂) ^ (i + j)))`
annihilates `n ↦ a (n * i) * a (n * j)` for all `i, j : ℕ`. -/
theorem second_order_product_annihilator_commRing {R : Type*} [CommRing R] {r₁ r₂ : R}
    {a : ℕ → R} (ha : (X - C r₁) * (X - C r₂) ∈ annihilatorIdeal a) (i j : ℕ) :
    ((X ^ 2 - C (r₁ ^ (i + j) + r₂ ^ (i + j)) * X + C ((r₁ * r₂) ^ (i + j))) *
      (X ^ 2 - C (r₁ ^ i * r₂ ^ j + r₂ ^ i * r₁ ^ j) * X + C ((r₁ * r₂) ^ (i + j)))) ∈
      annihilatorIdeal (fun n ↦ a (n * i) * a (n * j)) := by
  let A := MvPolynomial (Fin 4) ℤ; let x₀ : A := MvPolynomial.X 0; let x₁ : A := MvPolynomial.X 1
  let u : ℕ → A := univSecondOrderSeq x₀ x₁ (MvPolynomial.X 2) (MvPolynomial.X 3)
  let ι : A →+* FractionRing A := algebraMap A (FractionRing A)
  have huA : (X - C x₀) * (X - C x₁) ∈ annihilatorIdeal u := by
    rw [mem_annihilatorIdeal_iff]; ext n
    rw [second_order_aeval_apply, Pi.zero_apply]; dsimp only [u, univSecondOrderSeq]; ring
  have huK : (X - C (ι x₀)) * (X - C (ι x₁)) ∈ annihilatorIdeal (ι ∘ u) := by
    simpa only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using
      mem_annihilatorIdeal_map ι huA
  have hprodA : quadProdPoly x₀ x₁ i j ∈ annihilatorIdeal (fun n ↦ u (n * i) * u (n * j)) := by
    rw [← mem_annihilatorIdeal_map_iff_of_injective (IsFractionRing.injective A (FractionRing A)),
      map_quadProdPoly, show ι ∘ (fun n ↦ u (n * i) * u (n * j)) =
        fun n ↦ (ι ∘ u) (n * i) * (ι ∘ u) (n * j) from funext fun _ ↦ map_mul ι _ _]
    exact second_order_product_annihilator_field_aux huK i j
  let vals : Fin 4 → R := ![r₁, r₂, a 0, a 1]
  let φ : A →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) vals
  have hx₀ : φ x₀ = r₁ := MvPolynomial.eval₂Hom_X' (Int.castRingHom R) vals 0
  have hx₁ : φ x₁ = r₂ := MvPolynomial.eval₂Hom_X' (Int.castRingHom R) vals 1
  have hφ_seq (n : ℕ) : φ (u n) = a n := by
    have ha_rec (m : ℕ) : a (m + 2) = (r₁ + r₂) * a (m + 1) - r₁ * r₂ * a m := by
      have hzero := congrFun (mem_annihilatorIdeal_iff.mp ha) m
      rw [second_order_aeval_apply, Pi.zero_apply] at hzero; linear_combination hzero
    induction n using Nat.twoStepInduction with
    | zero => exact MvPolynomial.eval₂Hom_X' (Int.castRingHom R) vals 2
    | one => exact MvPolynomial.eval₂Hom_X' (Int.castRingHom R) vals 3
    | more k ih0 ih1 =>
      change φ ((x₀ + x₁) * u (k + 1) - x₀ * x₁ * u k) = a (k + 2)
      simp only [map_sub, map_mul, map_add, hx₀, hx₁, ih0, ih1, ha_rec k]
  have hpush := mem_annihilatorIdeal_map φ hprodA
  rwa [map_quadProdPoly, hx₀, hx₁, show φ ∘ (fun n ↦ u (n * i) * u (n * j)) =
      fun n ↦ a (n * i) * a (n * j) from
    funext fun n ↦ by simp only [Function.comp_apply, map_mul, hφ_seq]] at hpush

/-- Field specialization of `second_order_product_annihilator_commRing`. -/
theorem second_order_product_annihilator_field {K : Type*} [Field K] {r₁ r₂ : K} {a : ℕ → K}
    (ha : (X - C r₁) * (X - C r₂) ∈ annihilatorIdeal a) (i j : ℕ) :
    ((X ^ 2 - C (r₁ ^ (i + j) + r₂ ^ (i + j)) * X + C ((r₁ * r₂) ^ (i + j))) *
      (X ^ 2 - C (r₁ ^ i * r₂ ^ j + r₂ ^ i * r₁ ^ j) * X + C ((r₁ * r₂) ^ (i + j)))) ∈
      annihilatorIdeal (fun n ↦ a (n * i) * a (n * j)) :=
  second_order_product_annihilator_commRing ha i j

/-- **Second-order product annihilator in Lucas-sum form.** Over a field `K`, for nonzero
`r₁, r₂ : K` and `a : ℕ → K` annihilated by `(X - C r₁) * (X - C r₂)`, setting
`𝓛(n) = r₁ ^ n + r₂ ^ n`, `(X ^ 2 - C (𝓛 (i + j)) * X + C ((r₁ * r₂) ^ (i + j))) *`
`(X ^ 2 - C ((r₁ * r₂) ^ j * 𝓛 (i - j)) * X + C ((r₁ * r₂) ^ (i + j)))` annihilates
`n ↦ a (n * i) * a (n * j)` for all `i, j : ℕ`. -/
theorem second_order_product_annihilator {K : Type*} [Field K] {r₁ r₂ : K} (hr₁ : r₁ ≠ 0)
    (hr₂ : r₂ ≠ 0) {a : ℕ → K} (ha : (X - C r₁) * (X - C r₂) ∈ annihilatorIdeal a) (i j : ℕ) :
    let 𝓛 : ℤ → K := fun n ↦ r₁ ^ n + r₂ ^ n
    ((X ^ 2 - C (𝓛 ((i : ℤ) + j)) * X + C ((r₁ * r₂) ^ (i + j))) *
      (X ^ 2 - C ((r₁ * r₂) ^ j * 𝓛 ((i : ℤ) - j)) * X + C ((r₁ * r₂) ^ (i + j)))) ∈
      annihilatorIdeal (fun n ↦ a (n * i) * a (n * j)) := by
  dsimp only
  rw [show r₁ ^ ((i : ℤ) + j) + r₂ ^ ((i : ℤ) + j) = r₁ ^ (i + j) + r₂ ^ (i + j) by
      rw [← Nat.cast_add, zpow_natCast, zpow_natCast],
    show (r₁ * r₂) ^ j * (r₁ ^ ((i : ℤ) - j) + r₂ ^ ((i : ℤ) - j)) =
        r₁ ^ i * r₂ ^ j + r₂ ^ i * r₁ ^ j by
      rw [mul_pow, zpow_sub₀ hr₁, zpow_sub₀ hr₂, zpow_natCast, zpow_natCast, zpow_natCast,
        zpow_natCast]; field_simp [hr₁, hr₂]]
  exact second_order_product_annihilator_field ha i j
private lemma map_intCast_fibQuad {R : Type*} [CommRing R] (i j : ℕ) :
    (((X ^ 2 - C (intLucas ((i : ℤ) + j)) * X + C ((-1 : ℤ) ^ (i + j))) *
      (X ^ 2 - C ((-1 : ℤ) ^ j * intLucas ((i : ℤ) - j)) * X + C ((-1 : ℤ) ^ (i + j))) : ℤ[X]).map
        (Int.castRingHom R)) =
    (X ^ 2 - C (intLucas ((i : ℤ) + j) : R) * X + C ((-1 : R) ^ (i + j))) *
      (X ^ 2 - C ((-1 : R) ^ j * (intLucas ((i : ℤ) - j) : R)) * X + C ((-1 : R) ^ (i + j))) := by
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- **Fibonacci--Lucas product annihilator over `ℤ`.** For all `i, j : ℕ`, the integer polynomial
`(X ^ 2 - C (intLucas (i + j)) * X + C ((-1) ^ (i + j))) *`
`(X ^ 2 - C ((-1) ^ j * intLucas (i - j)) * X + C ((-1) ^ (i + j)))`
annihilates `n ↦ (Nat.fib (n * i) * Nat.fib (n * j) : ℤ)`. -/
theorem fib_product_annihilator (i j : ℕ) :
    ((X ^ 2 - C (intLucas ((i : ℤ) + j)) * X + C ((-1 : ℤ) ^ (i + j))) *
      (X ^ 2 - C ((-1 : ℤ) ^ j * intLucas ((i : ℤ) - j)) * X + C ((-1 : ℤ) ^ (i + j))) : ℤ[X]) ∈
      annihilatorIdeal (fun n ↦ (Nat.fib (n * i) * Nat.fib (n * j) : ℤ)) := by
  have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  rw [← mem_annihilatorIdeal_map_iff_of_injective hinj, map_intCast_fibQuad,
    show Int.castRingHom ℝ ∘ (fun n ↦ (Nat.fib (n * i) * Nat.fib (n * j) : ℤ)) =
      fun n ↦ (Nat.fib (n * i) : ℝ) * (Nat.fib (n * j) : ℝ) from funext fun _ ↦ by simp]
  have hfib : (X - C Real.goldenRatio) * (X - C Real.goldenConj) ∈
      annihilatorIdeal (fun n : ℕ ↦ (Nat.fib n : ℝ)) := by
    rw [show (X - C Real.goldenRatio) * (X - C Real.goldenConj) = (X ^ 2 - X - 1 : ℝ[X]) by
      have hsum := Real.goldenRatio_add_goldenConj; have hmul := Real.goldenRatio_mul_goldenConj
      calc (X - C Real.goldenRatio) * (X - C Real.goldenConj) = X ^ 2 -
          C (Real.goldenRatio + Real.goldenConj) * X + C (Real.goldenRatio * Real.goldenConj) := by
            simp only [map_add, map_mul]; ring
        _ = X ^ 2 - X - 1 := by rw [hsum, hmul, map_one, map_neg, map_one]; ring]
    exact X_sq_sub_X_sub_one_mem_annihilatorIdeal_fib
  have hreal := second_order_product_annihilator Real.goldenRatio_ne_zero
    Real.goldenConj_ne_zero hfib i j
  dsimp only at hreal
  rwa [Real.goldenRatio_mul_goldenConj, ← coe_intLucas_eq ((i : ℤ) + j),
    ← coe_intLucas_eq ((i : ℤ) - j)] at hreal

/-- Commutative-ring specialization of `fib_product_annihilator`. -/
theorem fib_product_annihilator_commRing {R : Type*} [CommRing R] (i j : ℕ) :
    ((X ^ 2 - C (intLucas ((i : ℤ) + j) : R) * X + C ((-1 : R) ^ (i + j))) *
      (X ^ 2 - C ((-1 : R) ^ j * (intLucas ((i : ℤ) - j) : R)) * X + C ((-1 : R) ^ (i + j))) :
        R[X]) ∈ annihilatorIdeal (fun n ↦ (Nat.fib (n * i) * Nat.fib (n * j) : R)) := by
  have hpush := mem_annihilatorIdeal_map (Int.castRingHom R) (fib_product_annihilator i j)
  rwa [map_intCast_fibQuad,
    show Int.castRingHom R ∘ (fun n ↦ (Nat.fib (n * i) * Nat.fib (n * j) : ℤ)) =
      fun n ↦ (Nat.fib (n * i) * Nat.fib (n * j) : R) from funext fun _ ↦ by simp] at hpush
end SecondOrderAndFibonacci

end Papers.arxiv_2206_14852
