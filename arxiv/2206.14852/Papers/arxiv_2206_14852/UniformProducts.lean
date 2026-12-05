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
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2206_14852.Preliminaries
import Papers.arxiv_2206_14852.ProductAnnihilator
import Papers.arxiv_2206_14852.UniformRecurrences

/-!
# Uniform Products of C-Finite Sequences

This module formalizes Section 4 (`\label{sec:uniform_products}`, lines 330--385) of Robert
Dougherty-Bliss, *"The Meta-C-Finite Ansatz"* (`arXiv:2206.14852v1`): the Binet-product expansion
of `n ↦ a(n i) a(n j)`, the monic product-killer polynomial `\eqref{product-killer}`, Proposition 4
(`\label{product-rec}`) over algebraically closed fields and by Galois descent over arbitrary
characteristic-zero fields, and Fibonacci counterexamples over `ℚ`, `ℂ`, and `CharZero` fields
refuting the unrepaired `Nat.choose d k` order bound. Everything is proved under standard Lean
axioms.

## Main declarations

* `exists_binet_product_expansion`, `exists_binet_product_expansion_of_ge`: Binet-product closed
  forms for `n ↦ a(n * i) * a(n * j)`.
* `productKillerPoly`, `productKillerPoly_def`, `monic_productKillerPoly`, `productKillerPoly_symm`,
  `natDegree_productKillerPoly`, `productKillerPoly_mem_annihilatorIdeal`,
  `isSolution_ofMonic_productKillerPoly`: the monic degree-`m(2d - m)` product-killer polynomial.
* `uniform_product_recurrence`, `uniform_product_recurrence_of_ne_zero`,
  `uniform_product_recurrence_charZero`, `uniform_product_recurrence_charZero_of_ne_zero`: repaired
  Proposition 4 with order bound `min (Nat.choose (m * (2 * d - m)) k) (Nat.multichoose m k)`.
* `card_rootSet_fib_charZero`, `card_rootSet_fib_isAlgClosed`,
  `prop4_unrepaired_false_on_fib_charZero`, `prop4_unrepaired_false_on_fib`,
  `prop4_unrepaired_false_on_fib_complex`, `prop4_unrepaired_k_eq_two_false_on_fib_charZero`,
  `prop4_unrepaired_k_eq_two_false_on_fib`, `prop4_unrepaired_k_eq_two_false_on_fib_complex`:
  Fibonacci counterexamples refuting both full-range (`1 ≤ k ≤ 4`) and `k = 2` `d.choose k` bounds.

## Source correspondence

* Section 4 (`\label{sec:uniform_products}`): `exists_binet_product_expansion`, `productKillerPoly`,
  `natDegree_productKillerPoly`, `productKillerPoly_mem_annihilatorIdeal`,
  `uniform_product_recurrence`, `uniform_product_recurrence_charZero`.
-/

public section

namespace Papers.arxiv_2206_14852

open Finset Polynomial LinearRecurrence

private lemma coe_roots_toFinset_eq_rootSet {L : Type*} [Field L] [DecidableEq L] (P : L[X]) :
    (↑P.roots.toFinset : Set L) = P.rootSet L := by
  rw [Polynomial.rootSet_def, Polynomial.aroots_def, Algebra.algebraMap_self, Polynomial.map_id]

private lemma card_roots_toFinset_eq_ncard_rootSet {L : Type*} [Field L] [DecidableEq L]
    (P : L[X]) : P.roots.toFinset.card = (P.rootSet L).ncard := by
  rw [← Set.ncard_coe_finset, coe_roots_toFinset_eq_rootSet]

/-! ### Binet-product expansion -/

section BinetProduct

private lemma mul_sum_eval_mul_pow {K : Type*} [CommRing K] (s : Finset K) (p : K → K[X])
    (i j n : ℕ) :
    (∑ u ∈ s, (p u).eval ((n * i : ℕ) : K) * u ^ (n * i)) *
        (∑ v ∈ s, (p v).eval ((n * j : ℕ) : K) * v ^ (n * j)) =
      ∑ u ∈ s, ∑ v ∈ s,
        (p u).eval ((n * i : ℕ) : K) * (p v).eval ((n * j : ℕ) : K) * (u ^ i * v ^ j) ^ n := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i n, mul_comm j n]; ring

/-- Over an algebraically closed characteristic-zero field `K`, if `a : ℕ → K` is C-finite and
`(minCharPoly a).coeff 0 ≠ 0`, then `a (n * i) * a (n * j)` expands over the finite root set `s` of
`minCharPoly a` as a double sum of `(p u).eval (n * i) * (p v).eval (n * j) * (u ^ i * v ^ j) ^ n`.
-/
theorem exists_binet_product_expansion {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {a : ℕ → K} (ha : IsCFinite a) (h0 : (minCharPoly a).coeff 0 ≠ 0) :
    ∃ (s : Finset K) (p : K → K[X]),
      (↑s : Set K) = (minCharPoly a).rootSet K ∧
      s.card = ((minCharPoly a).rootSet K).ncard ∧
      (∀ r ∈ s, (p r).degree < (minCharPoly a).rootMultiplicity r) ∧
      ∀ i j n : ℕ, a (n * i) * a (n * j) =
        ∑ u ∈ s, ∑ v ∈ s,
          (p u).eval ((n * i : ℕ) : K) * (p v).eval ((n * j : ℕ) : K) * (u ^ i * v ^ j) ^ n := by
  classical
  obtain ⟨p, hpdeg, hpeq⟩ := exists_binet_closed_form_of_isCFinite_of_coeff_zero_ne_zero ha h0
  refine ⟨(minCharPoly a).roots.toFinset, p, coe_roots_toFinset_eq_rootSet _,
    card_roots_toFinset_eq_ncard_rootSet _,
    fun r hr ↦ hpdeg r (Multiset.mem_toFinset.mp hr), fun i j n ↦ ?_⟩
  rw [hpeq (n * i), hpeq (n * j), mul_sum_eval_mul_pow]

/-- Over an algebraically closed characteristic-zero field `K`, every C-finite sequence `a : ℕ → K`
admits a Binet-product expansion of `a (n * i) * a (n * j)` over the nonzero roots of
`minCharPoly a` for all `1 ≤ i`, `1 ≤ j`, and `n ≥ (minCharPoly a).rootMultiplicity 0`. -/
theorem exists_binet_product_expansion_of_ge {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {a : ℕ → K} (ha : IsCFinite a) :
    ∃ (s : Finset K) (p : K → K[X]),
      (↑s : Set K) = (minCharPoly a).rootSet K \ {0} ∧
      (∀ r ∈ s, (p r).degree < (minCharPoly a).rootMultiplicity r) ∧
      ∀ i j n : ℕ, 1 ≤ i → 1 ≤ j → (minCharPoly a).rootMultiplicity 0 ≤ n →
        a (n * i) * a (n * j) = ∑ u ∈ s, ∑ v ∈ s,
          (p u).eval ((n * i : ℕ) : K) * (p v).eval ((n * j : ℕ) : K) * (u ^ i * v ^ j) ^ n := by
  classical
  obtain ⟨p, hpdeg, hpeq⟩ := exists_binet_closed_form_of_isCFinite ha
  refine ⟨(minCharPoly a).roots.toFinset.erase 0, p, ?_, ?_, fun i j n hi hj hn ↦ ?_⟩
  · rw [Finset.coe_erase, coe_roots_toFinset_eq_rootSet]
  · exact fun r hr ↦ hpdeg r (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hr))
      (Finset.ne_of_mem_erase hr)
  · rw [hpeq (n * i) (hn.trans (Nat.le_mul_of_pos_right n hi)),
      hpeq (n * j) (hn.trans (Nat.le_mul_of_pos_right n hj)), mul_sum_eval_mul_pow]

end BinetProduct

/-! ### Product-killer polynomial and weak-composition order bound -/

section ProductKiller

/-- For `P : L[X]` over a field `L` and strides `i, j : ℕ`, `productKillerPoly P i j` is the monic
polynomial `∏ q ∈ P.roots.toFinset ×ˢ P.roots.toFinset, (X - C (q.1 ^ i * q.2 ^ j)) ^
(P.rootMultiplicity q.1 + P.rootMultiplicity q.2 - 1)`. -/
noncomputable def productKillerPoly {L : Type*} [Field L] [DecidableEq L]
    (P : L[X]) (i j : ℕ) : L[X] :=
  ∏ q ∈ P.roots.toFinset ×ˢ P.roots.toFinset,
    (Polynomial.X - Polynomial.C (q.1 ^ i * q.2 ^ j)) ^
      (P.rootMultiplicity q.1 + P.rootMultiplicity q.2 - 1)

/-- Explicit formula for `productKillerPoly P i j`. -/
theorem productKillerPoly_def {L : Type*} [Field L] [DecidableEq L] (P : L[X]) (i j : ℕ) :
    productKillerPoly P i j =
      ∏ q ∈ P.roots.toFinset ×ˢ P.roots.toFinset,
        (Polynomial.X - Polynomial.C (q.1 ^ i * q.2 ^ j)) ^
          (P.rootMultiplicity q.1 + P.rootMultiplicity q.2 - 1) := by rfl

/-- Every product-killer polynomial `productKillerPoly P i j` is monic. -/
theorem monic_productKillerPoly {L : Type*} [Field L] [DecidableEq L] (P : L[X]) (i j : ℕ) :
    (productKillerPoly P i j).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ (monic_X_sub_C _).pow _

/-- The product-killer polynomial is symmetric in the stride parameters `i` and `j`. -/
theorem productKillerPoly_symm {L : Type*} [Field L] [DecidableEq L] (P : L[X]) (i j : ℕ) :
    productKillerPoly P i j = productKillerPoly P j i := by
  rw [productKillerPoly_def, productKillerPoly_def]
  refine Finset.prod_bij (fun q _ ↦ q.swap)
    (fun q hq ↦ Finset.mem_product.mpr (Finset.mem_product.mp hq).symm)
    (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun q hq ↦ ⟨q.swap, Finset.mem_product.mpr (Finset.mem_product.mp hq).symm, Prod.swap_swap q⟩)
    fun q _ ↦ by
      dsimp only [Prod.fst_swap, Prod.snd_swap]
      rw [mul_comm (q.1 ^ i) (q.2 ^ j), add_comm (P.rootMultiplicity q.1) (P.rootMultiplicity q.2)]

/-- If `P : L[X]` is monic and splits over `L`, with `d = P.natDegree` and
`m = P.roots.toFinset.card`, then `(productKillerPoly P i j).natDegree = m * (2 * d - m)`. -/
theorem natDegree_productKillerPoly {L : Type*} [Field L] [DecidableEq L]
    {P : L[X]} (hmon : P.Monic) (hsplit : P.Splits) (i j : ℕ) :
    (productKillerPoly P i j).natDegree =
      P.roots.toFinset.card * (2 * P.natDegree - P.roots.toFinset.card) := by
  set s := P.roots.toFinset; set m := s.card; set d := P.natDegree
  rw [productKillerPoly_def, natDegree_prod_of_monic _ _ fun _ _ ↦ (monic_X_sub_C _).pow _]
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hsum_Z : ∑ v ∈ s, (P.rootMultiplicity v : ℤ) = (d : ℤ) := by
    exact_mod_cast sum_roots_toFinset_rootMultiplicity_eq_natDegree hmon hsplit
  have hm_le_d : m ≤ d := (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
  have hpos_mult (r : L) (hr : r ∈ s) : 1 ≤ P.rootMultiplicity r :=
    Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hmon.ne_zero).mpr
      ((Polynomial.mem_roots hmon.ne_zero).mp (Multiset.mem_toFinset.mp hr)))
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sum, Finset.sum_product, show
    ∑ u ∈ s, ∑ v ∈ s, ((P.rootMultiplicity u + P.rootMultiplicity v - 1 : ℕ) : ℤ) =
      ∑ u ∈ s, ∑ v ∈ s, ((P.rootMultiplicity u : ℤ) + (P.rootMultiplicity v : ℤ) - 1) from
    Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [Nat.cast_sub ((hpos_mult u hu).trans (Nat.le_add_right _ _)), Nat.cast_add, Nat.cast_one]]
  rw [Nat.cast_mul, Nat.cast_sub (by omega : m ≤ 2 * d), Nat.cast_mul, Nat.cast_ofNat]
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hsum_Z,
    nsmul_eq_mul]
  ring

/-- If `P : L[X]` is monic, splits over `L`, and annihilates `a : ℕ → L`, then
`productKillerPoly P i j` annihilates `n ↦ a (n * i) * a (n * j)`. -/
theorem productKillerPoly_mem_annihilatorIdeal {L : Type*} [Field L] [DecidableEq L]
    {P : L[X]} (hmon : P.Monic) (hsplit : P.Splits) {a : ℕ → L}
    (ha : P ∈ annihilatorIdeal a) (i j : ℕ) :
    productKillerPoly P i j ∈ annihilatorIdeal (fun n ↦ a (n * i) * a (n * j)) := by
  have hpos_mult (r : L) (hr : r ∈ P.roots.toFinset) : 1 ≤ P.rootMultiplicity r :=
    Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hmon.ne_zero).mpr
      ((Polynomial.mem_roots hmon.ne_zero).mp (Multiset.mem_toFinset.mp hr)))
  have hfact : (∏ r ∈ P.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ P.rootMultiplicity r) ∈
      annihilatorIdeal a := by rwa [← eq_prod_roots_toFinset_pow_rootMultiplicity hmon hsplit]
  simpa only [productKillerPoly_def, id_eq] using
    prod_product_X_sub_C_pow_mem_annihilatorIdeal_mul_decimate (Set.injOn_id _) hpos_mult hfact i j

/-- Recurrence-solution form of `productKillerPoly_mem_annihilatorIdeal`. -/
theorem isSolution_ofMonic_productKillerPoly {L : Type*} [Field L] [DecidableEq L]
    {P : L[X]} (hmon : P.Monic) (hsplit : P.Splits) {a : ℕ → L}
    (ha : P ∈ annihilatorIdeal a) (i j : ℕ) :
    (ofMonic (productKillerPoly P i j)).IsSolution (fun n ↦ a (n * i) * a (n * j)) :=
  (isSolution_ofMonic_iff (monic_productKillerPoly P i j)).mpr
    (mem_annihilatorIdeal_iff.mp (productKillerPoly_mem_annihilatorIdeal hmon hsplit ha i j))

private lemma eq_sum_Icc_of_isSolution_ofMonic {R : Type*} [CommRing R] {Q : R[X]} {u : ℕ → R}
    (hu : (ofMonic Q).IsSolution u) {n : ℕ} (hn : Q.natDegree ≤ n) :
    u n = ∑ k ∈ Finset.Icc 1 Q.natDegree, (-Q.coeff (Q.natDegree - k)) * u (n - k) := by
  set D := Q.natDegree
  have hn_eq : n - D + (ofMonic Q).order = n := by rw [ofMonic_order]; omega
  rw [← hn_eq, hu (n - D)]; symm
  refine Finset.sum_bij (fun k hk ↦ ⟨D - k, by
      rw [ofMonic_order]; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hk; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have := (Finset.mem_Icc.mp hk₁).2; have := (Finset.mem_Icc.mp hk₂).2
      have : D - k₁ = D - k₂ := congrArg Fin.val heq; omega)
    (fun idx _ ↦ ⟨D - idx, Finset.mem_Icc.mpr
      ⟨by have := idx.isLt.trans_eq (ofMonic_order Q); omega, by omega⟩,
        by ext; dsimp only; omega⟩)
    fun k hk ↦ by have := (Finset.mem_Icc.mp hk).2; rw [ofMonic_coeffs]; congr 2; dsimp only; omega

private lemma isCFinite_and_order_le_productKillerPoly_coeff {L : Type*} [Field L] [DecidableEq L]
    {P : L[X]} (hmon : P.Monic) (hsplit : P.Splits) {k : ℕ}
    (hk : k ≤ P.roots.toFinset.card * (2 * P.natDegree - P.roots.toFinset.card)) (j : ℕ) :
    let D := P.roots.toFinset.card * (2 * P.natDegree - P.roots.toFinset.card)
    let m := P.roots.toFinset.card
    IsCFinite (fun i ↦ -(productKillerPoly P i j).coeff (D - k)) ∧
      (minRecurrence (fun i ↦ -(productKillerPoly P i j).coeff (D - k))).order ≤
        min (Nat.choose D k) (Nat.multichoose m k) := by
  set s := P.roots.toFinset; set m := s.card; set d := P.natDegree; set D := m * (2 * d - m)
  let ι := Σ q : ↥(s ×ˢ s), Fin (P.rootMultiplicity q.1.1 + P.rootMultiplicity q.1.2 - 1)
  let uRoot : ι → ↥s := fun idx ↦ ⟨idx.1.1.1, (Finset.mem_product.mp idx.1.2).1⟩
  let vRoot : ι → ↥s := fun idx ↦ ⟨idx.1.1.2, (Finset.mem_product.mp idx.1.2).2⟩
  have hprod_eq (i : ℕ) : productKillerPoly P i j =
      ∏ idx : ι, (Polynomial.X - Polynomial.C (((uRoot idx : L) ^ i) * ((vRoot idx : L) ^ j))) := by
    rw [productKillerPoly_def, ← Finset.prod_coe_sort (s ×ˢ s), Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    dsimp only [uRoot, vRoot]; rw [Finset.prod_const, Finset.card_fin]
  have hcard_ι : Fintype.card ι = D := by
    have hdeg := natDegree_productKillerPoly hmon hsplit 0 j
    rw [hprod_eq 0, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _] at hdeg
    simpa only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      using hdeg
  let S : Finset (Finset ι) := (Finset.univ : Finset ι).powersetCard k
  have hvieta (i : ℕ) : -(productKillerPoly P i j).coeff (D - k) =
      ∑ T : ↥S, (-((-1 : L) ^ k) * (∏ idx ∈ T.1, (vRoot idx : L)) ^ j) *
        (∏ idx ∈ T.1, (uRoot idx : L)) ^ i := by
    rw [hprod_eq i, show (∏ idx : ι,
        (Polynomial.X - Polynomial.C (((uRoot idx : L) ^ i) * ((vRoot idx : L) ^ j)))) =
      ∏ idx ∈ (Finset.univ : Finset ι),
        (Polynomial.X + Polynomial.C (-(((uRoot idx : L) ^ i) * ((vRoot idx : L) ^ j)))) from
      Finset.prod_congr rfl fun _ _ ↦ by rw [sub_eq_add_neg, map_neg]]
    have hle : D - k ≤ #(Finset.univ : Finset ι) := by rw [Finset.card_univ, hcard_ι]; omega
    have hsub : #(Finset.univ : Finset ι) - (D - k) = k := by rw [Finset.card_univ, hcard_ι]; omega
    rw [Finset.prod_X_add_C_coeff _ _ hle, hsub, ← Finset.sum_neg_distrib, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.prod_neg, (Finset.mem_powersetCard.mp T.2).2, Finset.prod_mul_distrib,
      Finset.prod_pow, Finset.prod_pow]; ring
  have hcf : IsCFinite (fun i ↦ -(productKillerPoly P i j).coeff (D - k)) := by
    rw [funext hvieta]; exact isCFinite_sum_pow _ _
  have hord_choose : (minRecurrence (fun i ↦ -(productKillerPoly P i j).coeff (D - k))).order ≤
      Nat.choose D k := by
    rw [funext hvieta]; refine (minRecurrence_order_sum_pow_le _ _).trans_eq ?_
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, hcard_ι]
  let firstSym : ↥S → Sym ↥s k := fun T ↦
    ⟨T.1.val.map uRoot, by simp [(Finset.mem_powersetCard.mp T.2).2]⟩
  let symProd : Sym ↥s k → L := fun M ↦ ((M : Multiset ↥s).map Subtype.val).prod
  have hprod_sym (T : ↥S) : ∏ idx ∈ T.1, (uRoot idx : L) = symProd (firstSym T) := by
    dsimp only [Finset.prod, firstSym, symProd]; rw [Sym.coe_mk, Multiset.map_map]; rfl
  have hvieta_sym (i : ℕ) : -(productKillerPoly P i j).coeff (D - k) =
      ∑ M : Sym ↥s k, (∑ T : {T : ↥S // firstSym T = M},
        (-((-1 : L) ^ k) * (∏ idx ∈ T.1.1, (vRoot idx : L)) ^ j)) * symProd M ^ i := by
    rw [hvieta i]; simp_rw [hprod_sym]
    rw [← Fintype.sum_fiberwise firstSym (fun T : ↥S ↦
      (-((-1 : L) ^ k) * (∏ idx ∈ T.1, (vRoot idx : L)) ^ j) * symProd (firstSym T) ^ i)]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun T _ ↦ by rw [T.2]
  have hord_multichoose : (minRecurrence (fun i ↦ -(productKillerPoly P i j).coeff (D - k))).order ≤
      Nat.multichoose m k := by
    rw [funext hvieta_sym]; refine (minRecurrence_order_sum_pow_le _ _).trans_eq ?_
    rw [Sym.card_sym_eq_multichoose, Fintype.card_coe]
  exact ⟨hcf, le_min hord_choose hord_multichoose⟩

end ProductKiller

/-! ### Repaired uniform product recurrence over algebraically closed and `CharZero` fields -/

section MainProposition

/-- **Uniform product recurrence theorem over an algebraically closed field.** For a C-finite
sequence `a : ℕ → K` of minimal order `d = (minRecurrence a).order` with
`m = ((minCharPoly a).rootSet K).ncard` distinct characteristic roots in `K`, the sequences
`n ↦ a (n * i) * a (n * j)` satisfy a uniform recurrence of order `m * (2 * d - m)` whose
coefficients `c k i j` are symmetric in `i, j` and C-finite in each stride of minimal order at most
`min (Nat.choose (m * (2 * d - m)) k) (Nat.multichoose m k)`. -/
theorem uniform_product_recurrence {K : Type*} [Field K] [IsAlgClosed K]
    {a : ℕ → K} (ha : IsCFinite a) :
    let d := (minRecurrence a).order
    let m := ((minCharPoly a).rootSet K).ncard
    ∃ c : ℕ → ℕ → ℕ → K,
      (∀ i j n : ℕ, m * (2 * d - m) ≤ n → a (n * i) * a (n * j) =
        ∑ k ∈ Finset.Icc 1 (m * (2 * d - m)), c k i j * (a ((n - k) * i) * a ((n - k) * j))) ∧
      (∀ k ∈ Finset.Icc 1 (m * (2 * d - m)),
        (∀ j : ℕ, IsCFinite (fun i ↦ c k i j)) ∧ (∀ i : ℕ, IsCFinite (fun j ↦ c k i j)) ∧
        (∀ i j : ℕ, c k i j = c k j i) ∧
        (∀ j : ℕ, (minRecurrence (fun i ↦ c k i j)).order ≤
          min (Nat.choose (m * (2 * d - m)) k) (Nat.multichoose m k)) ∧
        (∀ i : ℕ, (minRecurrence (fun j ↦ c k i j)).order ≤
          min (Nat.choose (m * (2 * d - m)) k) (Nat.multichoose m k))) := by
  classical
  set P := minCharPoly a; set d := (minRecurrence a).order; set m := (P.rootSet K).ncard
  have hmon : P.Monic := monic_minCharPoly ha
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hd_eq : P.natDegree = d := (minRecurrence_order a).symm
  have hm_eq : P.roots.toFinset.card = m := card_roots_toFinset_eq_ncard_rootSet P
  have hann : P ∈ annihilatorIdeal a := minCharPoly_dvd_iff_mem_annihilatorIdeal.mp dvd_rfl
  let D := m * (2 * d - m)
  let c : ℕ → ℕ → ℕ → K := fun k i j ↦ -(productKillerPoly P i j).coeff (D - k)
  have hcsymm (k i j : ℕ) : c k i j = c k j i := by
    dsimp only [c]; rw [productKillerPoly_symm P i j]
  refine ⟨c, fun i j n hn ↦ ?_, fun k hk ↦ ?_⟩
  · have hdeg : (productKillerPoly P i j).natDegree = D := by
      rw [natDegree_productKillerPoly hmon hsplit i j, hm_eq, hd_eq]
    simpa only [hdeg, c] using eq_sum_Icc_of_isSolution_ofMonic
      (isSolution_ofMonic_productKillerPoly hmon hsplit hann i j) (by omega)
  · have hk_le : k ≤ P.roots.toFinset.card * (2 * P.natDegree - P.roots.toFinset.card) := by
      rw [hm_eq, hd_eq]; exact (Finset.mem_Icc.mp hk).2
    have hi_prop (j : ℕ) := isCFinite_and_order_le_productKillerPoly_coeff hmon hsplit hk_le j
    simp only [hm_eq, hd_eq] at hi_prop
    exact ⟨fun j ↦ (hi_prop j).1, fun i ↦ (funext fun j ↦ hcsymm k j i) ▸ (hi_prop i).1,
      fun i j ↦ hcsymm k i j, fun j ↦ (hi_prop j).2,
      fun i ↦ (funext fun j ↦ hcsymm k j i) ▸ (hi_prop i).2⟩

/-- Specialization of `uniform_product_recurrence` to nonzero C-finite sequences `a ≠ 0`, recording
`1 ≤ m ≤ d` and rewriting `Nat.multichoose m k` as `Nat.choose (m + k - 1) k`. -/
theorem uniform_product_recurrence_of_ne_zero {K : Type*} [Field K] [IsAlgClosed K]
    {a : ℕ → K} (ha : IsCFinite a) (ha_ne : a ≠ 0) :
    let d := (minRecurrence a).order; let m := ((minCharPoly a).rootSet K).ncard
    let D := m * (2 * d - m)
    (1 ≤ m ∧ m ≤ d) ∧
      ∃ c : ℕ → ℕ → ℕ → K,
        (∀ i j n : ℕ, D ≤ n → a (n * i) * a (n * j) =
          ∑ k ∈ Finset.Icc 1 D, c k i j * (a ((n - k) * i) * a ((n - k) * j))) ∧
        (∀ k ∈ Finset.Icc 1 D,
          (∀ j : ℕ, IsCFinite (fun i ↦ c k i j)) ∧ (∀ i : ℕ, IsCFinite (fun j ↦ c k i j)) ∧
          (∀ i j : ℕ, c k i j = c k j i) ∧
          (∀ j : ℕ, (minRecurrence (fun i ↦ c k i j)).order ≤
            min (Nat.choose D k) (Nat.choose (m + k - 1) k)) ∧
          (∀ i : ℕ, (minRecurrence (fun j ↦ c k i j)).order ≤
            min (Nat.choose D k) (Nat.choose (m + k - 1) k))) := by
  classical
  have hd_deg : 0 < (minCharPoly a).natDegree := by
    rw [← minRecurrence_order]; exact (minRecurrence_order_pos_iff_ne_zero ha).mpr ha_ne
  have hbounds := card_roots_toFinset_bounds_of_pos (monic_minCharPoly ha)
    (IsAlgClosed.splits _) hd_deg
  rw [card_roots_toFinset_eq_ncard_rootSet, ← minRecurrence_order] at hbounds
  obtain ⟨c, hrec, hc⟩ := uniform_product_recurrence ha
  refine ⟨hbounds, c, hrec, fun k hk ↦ ?_⟩
  simp_rw [← Nat.multichoose_eq]; exact hc k hk

private lemma map_algEquiv_productKillerPoly_eq {K : Type*} [Field K]
    [DecidableEq (AlgebraicClosure K)] (Q : K[X]) (i j : ℕ)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    (productKillerPoly (Q.map (algebraMap K (AlgebraicClosure K))) i j).map σ.toRingHom =
      productKillerPoly (Q.map (algebraMap K (AlgebraicClosure K))) i j := by
  set P := Q.map (algebraMap K (AlgebraicClosure K))
  have hP_inv : P.map σ.toRingHom = P := by
    dsimp only [P]; rw [Polynomial.map_map]; congr 1; ext x; exact σ.commutes x
  by_cases hP0 : P = 0
  · simp [productKillerPoly_def, hP0]
  have hmult_eq (r : AlgebraicClosure K) : P.rootMultiplicity (σ r) = P.rootMultiplicity r := by
    have h := Polynomial.eq_rootMultiplicity_map σ.toRingHom.injective r (p := P)
    rw [hP_inv] at h; exact h.symm
  have hmem_roots (r : AlgebraicClosure K) : σ r ∈ P.roots.toFinset ↔ r ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Multiset.mem_toFinset, Polynomial.mem_roots hP0,
      Polynomial.mem_roots hP0, ← Polynomial.rootMultiplicity_pos hP0,
      ← Polynomial.rootMultiplicity_pos hP0, hmult_eq]
  rw [productKillerPoly_def, Polynomial.map_prod]
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  refine Finset.prod_bij (fun q _ ↦ (σ q.1, σ q.2))
    (fun q hq ↦ Finset.mem_product.mpr ⟨(hmem_roots q.1).mpr (Finset.mem_product.mp hq).1,
      (hmem_roots q.2).mpr (Finset.mem_product.mp hq).2⟩)
    (fun _ _ _ _ heq ↦ Prod.ext (σ.injective (congrArg Prod.fst heq))
      (σ.injective (congrArg Prod.snd heq)))
    (fun q hq ↦ ⟨(σ.symm q.1, σ.symm q.2), Finset.mem_product.mpr
      ⟨(hmem_roots _).mp (by simpa using (Finset.mem_product.mp hq).1),
       (hmem_roots _).mp (by simpa using (Finset.mem_product.mp hq).2)⟩, by simp⟩)
    fun q _ ↦ by simp [map_mul, map_pow, hmult_eq q.1, hmult_eq q.2]

/-- **Uniform product recurrence theorem over any characteristic-zero field (Galois descent).**
For a C-finite sequence `a : ℕ → K` over a characteristic-zero field `K` of minimal order
`d = (minRecurrence a).order` with `m = ((minCharPoly a).rootSet (AlgebraicClosure K)).ncard`
distinct roots in `AlgebraicClosure K`, there exist coefficient sequences `c : ℕ → ℕ → ℕ → K` over
`K` satisfying the uniform product recurrence of order `m * (2 * d - m)`, symmetry
`c k i j = c k j i`, C-finiteness in `i` and `j`, and minimal order at most
`min (Nat.choose (m * (2 * d - m)) k) (Nat.multichoose m k)`. -/
theorem uniform_product_recurrence_charZero {K : Type*} [Field K] [CharZero K]
    {a : ℕ → K} (ha : IsCFinite a) :
    let d := (minRecurrence a).order; let m := ((minCharPoly a).rootSet (AlgebraicClosure K)).ncard
    ∃ c : ℕ → ℕ → ℕ → K,
      (∀ i j n : ℕ, m * (2 * d - m) ≤ n → a (n * i) * a (n * j) =
        ∑ k ∈ Finset.Icc 1 (m * (2 * d - m)), c k i j * (a ((n - k) * i) * a ((n - k) * j))) ∧
      (∀ k ∈ Finset.Icc 1 (m * (2 * d - m)),
        (∀ j : ℕ, IsCFinite (fun i ↦ c k i j)) ∧ (∀ i : ℕ, IsCFinite (fun j ↦ c k i j)) ∧
        (∀ i j : ℕ, c k i j = c k j i) ∧
        (∀ j : ℕ, (minRecurrence (fun i ↦ c k i j)).order ≤
          min (Nat.choose (m * (2 * d - m)) k) (Nat.multichoose m k)) ∧
        (∀ i : ℕ, (minRecurrence (fun j ↦ c k i j)).order ≤
          min (Nat.choose (m * (2 * d - m)) k) (Nat.multichoose m k))) := by
  classical
  let ι := algebraMap K (AlgebraicClosure K); let aL : ℕ → AlgebraicClosure K := ι ∘ a
  have haL : IsCFinite aL := ha.map ι
  set d := (minRecurrence a).order; set m := ((minCharPoly a).rootSet (AlgebraicClosure K)).ncard
  set P_L := minCharPoly aL
  have hP_map : P_L = (minCharPoly a).map ι := minCharPoly_comp_injective ι a
  have hmonL : P_L.Monic := monic_minCharPoly haL
  have hsplitL : P_L.Splits := IsAlgClosed.splits P_L
  have hdL : P_L.natDegree = d := by
    rw [← minRecurrence_order, minRecurrence_order_comp_injective ι a]
  have hmL : P_L.roots.toFinset.card = m := by
    rw [card_roots_toFinset_eq_ncard_rootSet, hP_map,
      Polynomial.rootSet_map (AlgebraicClosure K) (AlgebraicClosure K) (minCharPoly a)]
  have hdesc (i j : ℕ) := exists_poly_map_eq_of_algEquiv_invariant
    (P := productKillerPoly P_L i j) fun σ ↦ by
      rw [hP_map]; exact map_algEquiv_productKillerPoly_eq (minCharPoly a) i j σ
  choose Q_K hQ_map _ _ using hdesc
  let D := m * (2 * d - m); let c : ℕ → ℕ → ℕ → K := fun k i j ↦ -(Q_K i j).coeff (D - k)
  have hc_map (k i j : ℕ) : ι (c k i j) = -(productKillerPoly P_L i j).coeff (D - k) := by
    dsimp only [c]; rw [map_neg, ← coeff_map, hQ_map i j]
  have hcsymm (k i j : ℕ) : c k i j = c k j i :=
    ι.injective (by rw [hc_map, hc_map, productKillerPoly_symm P_L i j])
  have hannL : P_L ∈ annihilatorIdeal aL := minCharPoly_dvd_iff_mem_annihilatorIdeal.mp dvd_rfl
  refine ⟨c, fun i j n hn ↦ ?_, fun k hk ↦ ?_⟩
  · have hdegL : (productKillerPoly P_L i j).natDegree = D := by
      rw [natDegree_productKillerPoly hmonL hsplitL i j, hmL, hdL]
    have hrecL := eq_sum_Icc_of_isSolution_ofMonic
      (isSolution_ofMonic_productKillerPoly hmonL hsplitL hannL i j)
      (by omega : (productKillerPoly P_L i j).natDegree ≤ n)
    rw [hdegL] at hrecL; apply ι.injective; rw [map_mul, map_sum]
    simpa only [aL, Function.comp_apply, hc_map, map_mul] using hrecL
  · have hk_le : k ≤ P_L.roots.toFinset.card * (2 * P_L.natDegree - P_L.roots.toFinset.card) := by
      rw [hmL, hdL]; exact (Finset.mem_Icc.mp hk).2
    have hi_prop (j : ℕ) := isCFinite_and_order_le_productKillerPoly_coeff hmonL hsplitL hk_le j
    simp only [hmL, hdL] at hi_prop
    have hcomp_i (j : ℕ) :
        ι ∘ (fun i ↦ c k i j) = fun i ↦ -(productKillerPoly P_L i j).coeff (D - k) :=
      funext fun i ↦ hc_map k i j
    have hcf_i (j : ℕ) : IsCFinite (fun i ↦ c k i j) :=
      isCFinite_of_comp_injective (hcomp_i j ▸ (hi_prop j).1)
    have hord_i (j : ℕ) : (minRecurrence (fun i ↦ c k i j)).order ≤
        min (Nat.choose D k) (Nat.multichoose m k) := by
      rw [← minRecurrence_order_comp_injective ι (fun i ↦ c k i j), hcomp_i j]; exact (hi_prop j).2
    exact ⟨hcf_i, fun i ↦ (funext fun j ↦ hcsymm k j i) ▸ hcf_i i,
      fun i j ↦ hcsymm k i j, hord_i, fun i ↦ (funext fun j ↦ hcsymm k j i) ▸ hord_i i⟩

/-- Specialization of `uniform_product_recurrence_charZero` to nonzero C-finite sequences `a ≠ 0`,
recording `1 ≤ m ≤ d` and rewriting `Nat.multichoose m k` as `Nat.choose (m + k - 1) k`. -/
theorem uniform_product_recurrence_charZero_of_ne_zero {K : Type*} [Field K] [CharZero K]
    {a : ℕ → K} (ha : IsCFinite a) (ha_ne : a ≠ 0) :
    let d := (minRecurrence a).order; let m := ((minCharPoly a).rootSet (AlgebraicClosure K)).ncard
    let N := m * (2 * d - m)
    (1 ≤ m ∧ m ≤ d) ∧
      ∃ c : ℕ → ℕ → ℕ → K,
        (∀ i j n : ℕ, N ≤ n → a (n * i) * a (n * j) =
          ∑ k ∈ Finset.Icc 1 N, c k i j * (a ((n - k) * i) * a ((n - k) * j))) ∧
        (∀ k ∈ Finset.Icc 1 N,
          (∀ j : ℕ, IsCFinite (fun i ↦ c k i j)) ∧ (∀ i : ℕ, IsCFinite (fun j ↦ c k i j)) ∧
          (∀ i j : ℕ, c k i j = c k j i) ∧
          (∀ j : ℕ, (minRecurrence (fun i ↦ c k i j)).order ≤
            min (Nat.choose N k) (Nat.choose (m + k - 1) k)) ∧
          (∀ i : ℕ, (minRecurrence (fun j ↦ c k i j)).order ≤
            min (Nat.choose N k) (Nat.choose (m + k - 1) k))) := by
  let ι := algebraMap K (AlgebraicClosure K)
  have hneL : ι ∘ a ≠ 0 := fun h0 ↦
    ha_ne (funext fun n ↦ ι.injective (by simpa using congrFun h0 n))
  have hbounds := (uniform_product_recurrence_of_ne_zero (ha.map ι) hneL).1
  rw [minRecurrence_order_comp_injective ι a, minCharPoly_comp_injective ι a,
    Polynomial.rootSet_map (AlgebraicClosure K) (AlgebraicClosure K) (minCharPoly a)] at hbounds
  obtain ⟨c, hrec, hc⟩ := uniform_product_recurrence_charZero ha
  refine ⟨hbounds, c, hrec, fun k hk ↦ ?_⟩
  simp_rw [← Nat.multichoose_eq]; exact hc k hk

end MainProposition

/-! ### Fibonacci counterexamples to the unrepaired `Nat.choose d k` order bound -/

section FibonacciCounterexamples

private lemma isCFinite_fib_field (K : Type*) [Field K] :
    IsCFinite (fun n : ℕ ↦ (Nat.fib n : K)) :=
  (minCharPoly_ne_zero_iff _).mp fun hz ↦ by
    have hd := minRecurrence_fib_order K
    rw [minRecurrence_order, hz, natDegree_zero] at hd; omega

/-- Over any algebraically closed characteristic-zero field `K`, the minimal characteristic
polynomial of `n ↦ (Nat.fib n : K)` has `2` distinct roots in `K`. -/
theorem card_rootSet_fib_isAlgClosed (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    ((minCharPoly (fun n : ℕ ↦ (Nat.fib n : K))).rootSet K).ncard = 2 := by
  classical
  set Q := minCharPoly (fun n : ℕ ↦ (Nat.fib n : K))
  have hmon : Q.Monic := monic_minCharPoly (isCFinite_fib_field K)
  have hdeg : Q.natDegree = 2 := by rw [← minRecurrence_order, minRecurrence_fib_order]
  have hsplit : Q.Splits := IsAlgClosed.splits Q
  rw [← card_roots_toFinset_eq_ncard_rootSet]
  obtain ⟨_, hle⟩ := card_roots_toFinset_bounds_of_pos hmon hsplit (by omega)
  rw [hdeg] at hle; by_contra hne2
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (by omega : Q.roots.toFinset.card = 1)
  have hsum := sum_roots_toFinset_rootMultiplicity_eq_natDegree hmon hsplit
  rw [hr, Finset.sum_singleton, hdeg] at hsum
  have hfact := eq_prod_roots_toFinset_pow_rootMultiplicity hmon hsplit
  rw [hr, Finset.prod_singleton, hsum, show (Polynomial.X - Polynomial.C r) ^ 2 =
    Polynomial.X ^ 2 - Polynomial.C (2 * r) * Polynomial.X + Polynomial.C (r ^ 2) by
      rw [map_mul, map_ofNat, map_pow]; ring] at hfact
  dsimp only [Q] at hfact; rw [minCharPoly_fib K] at hfact
  have hc1 := congrArg (fun P : K[X] ↦ P.coeff 1) hfact
  have hc0 := congrArg (fun P : K[X] ↦ P.coeff 0) hfact
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_one, coeff_C_mul, coeff_C] at hc1 hc0
  norm_num at hc1 hc0
  have h5 : (1 : K) = -4 := by
    calc (1 : K) = (2 * r) ^ 2 := by rw [← hc1]; ring
      _ = 4 * r ^ 2 := by ring
      _ = -4 := by rw [← hc0]; ring
  norm_num at h5

/-- Over any characteristic-zero field `K`, the minimal characteristic polynomial of
`n ↦ (Nat.fib n : K)` has `2` distinct roots in `AlgebraicClosure K`. -/
theorem card_rootSet_fib_charZero (K : Type*) [Field K] [CharZero K] :
    ((minCharPoly (fun n : ℕ ↦ (Nat.fib n : K))).rootSet (AlgebraicClosure K)).ncard = 2 := by
  let L := AlgebraicClosure K
  have hcomp : algebraMap K L ∘ (fun n : ℕ ↦ (Nat.fib n : K)) = fun n : ℕ ↦ (Nat.fib n : L) :=
    funext fun n ↦ map_natCast (algebraMap K L) (Nat.fib n)
  rw [← Polynomial.rootSet_map L L (minCharPoly (fun n : ℕ ↦ (Nat.fib n : K))),
    ← minCharPoly_comp_injective (algebraMap K L), hcomp]
  exact card_rootSet_fib_isAlgClosed L

private lemma sum_Icc_one_four {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∑ k ∈ Finset.Icc 1 4, f k = f 1 + f 2 + f 3 + f 4 := by
  rw [show Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, not_false_eq_true, or_self, Finset.sum_singleton, add_assoc]

/-- **Full-range Fibonacci counterexample over any characteristic-zero field.** On
`F n = (Nat.fib n : K)` (`d = m = 2`, `m * (2 * d - m) = 4`), no `c : ℕ → ℕ → ℕ → K` satisfies both
the fourth-order uniform product recurrence on positive strides and
`(minRecurrence (fun i ↦ c k i j)).order ≤ Nat.choose 2 k` for `1 ≤ k ≤ 4`. -/
theorem prop4_unrepaired_false_on_fib_charZero (K : Type*) [Field K] [CharZero K] :
    let F : ℕ → K := fun n ↦ (Nat.fib n : K)
    IsCFinite F ∧ (minRecurrence F).order = 2 ∧
      ((minCharPoly F).rootSet (AlgebraicClosure K)).ncard = 2 ∧
      ¬ ∃ c : ℕ → ℕ → ℕ → K,
        (∀ i j n : ℕ, 1 ≤ i → 1 ≤ j → 4 ≤ n → F (n * i) * F (n * j) =
          ∑ k ∈ Finset.Icc 1 4, c k i j * (F ((n - k) * i) * F ((n - k) * j))) ∧
        (∀ k ∈ Finset.Icc 1 4, ∀ j : ℕ, IsCFinite (fun i ↦ c k i j) ∧
          (minRecurrence (fun i ↦ c k i j)).order ≤ Nat.choose 2 k) := by
  refine ⟨isCFinite_fib_field K, minRecurrence_fib_order K, card_rootSet_fib_charZero K, ?_⟩
  rintro ⟨c, hrec, hord⟩
  have hc_zero (k : ℕ) (hk : k ∈ Finset.Icc 1 4) (hch : Nat.choose 2 k = 0) : c k 1 1 = 0 := by
    have hk1 := hord k hk 1
    have hfn : (fun i ↦ c k i 1) = 0 := by
      by_contra hne
      have := (minRecurrence_order_pos_iff_ne_zero hk1.1).mpr hne; have := hk1.2; omega
    exact congrFun hfn 1
  have e4 := hrec 1 1 4 le_rfl le_rfl (by omega); have e5 := hrec 1 1 5 le_rfl le_rfl (by omega)
  have e6 := hrec 1 1 6 le_rfl le_rfl (by omega)
  rw [sum_Icc_one_four, hc_zero 3 (by decide) (by decide), hc_zero 4 (by decide) (by decide)]
    at e4 e5 e6
  norm_num [Nat.fib] at e4 e5 e6
  exact (by norm_num : (2 : K) ≠ 0) (by linear_combination 7 * e6 - 11 * e5 - 19 * e4)

/-- Counterexample over `ℚ` refuting the full-range (`1 ≤ k ≤ 4`) `Nat.choose d k` bound. -/
theorem prop4_unrepaired_false_on_fib :
    let F : ℕ → ℚ := fun n ↦ (Nat.fib n : ℚ)
    IsCFinite F ∧ (minRecurrence F).order = 2 ∧
      ((minCharPoly F).rootSet (AlgebraicClosure ℚ)).ncard = 2 ∧
      ¬ ∃ c : ℕ → ℕ → ℕ → ℚ,
        (∀ i j n : ℕ, 1 ≤ i → 1 ≤ j → 4 ≤ n → F (n * i) * F (n * j) =
          ∑ k ∈ Finset.Icc 1 4, c k i j * (F ((n - k) * i) * F ((n - k) * j))) ∧
        (∀ k ∈ Finset.Icc 1 4, ∀ j : ℕ,
          IsCFinite (fun i ↦ c k i j) ∧ (minRecurrence (fun i ↦ c k i j)).order ≤ Nat.choose 2 k) :=
  prop4_unrepaired_false_on_fib_charZero ℚ

/-- Counterexample over `ℂ` refuting the full-range (`1 ≤ k ≤ 4`) `Nat.choose d k` bound. -/
theorem prop4_unrepaired_false_on_fib_complex :
    let F : ℕ → ℂ := fun n ↦ (Nat.fib n : ℂ)
    IsCFinite F ∧ (minRecurrence F).order = 2 ∧ ((minCharPoly F).rootSet ℂ).ncard = 2 ∧
      ¬ ∃ c : ℕ → ℕ → ℕ → ℂ,
        (∀ i j n : ℕ, 1 ≤ i → 1 ≤ j → 4 ≤ n → F (n * i) * F (n * j) =
          ∑ k ∈ Finset.Icc 1 4, c k i j * (F ((n - k) * i) * F ((n - k) * j))) ∧
        (∀ k ∈ Finset.Icc 1 4, ∀ j : ℕ,
          IsCFinite (fun i ↦ c k i j) ∧ (minRecurrence (fun i ↦ c k i j)).order ≤ Nat.choose 2 k) :=
  ⟨isCFinite_fib_field ℂ, minRecurrence_fib_order ℂ, card_rootSet_fib_isAlgClosed ℂ,
    (prop4_unrepaired_false_on_fib_charZero ℂ).2.2.2⟩

private lemma sq_eq_mul_of_minRecurrence_order_le_one {K : Type*} [Field K] {u : ℕ → K}
    (hu : IsCFinite u) (hord : (minRecurrence u).order ≤ 1) (n : ℕ) :
    u (n + 1) ^ 2 = u n * u (n + 2) := by
  have hsol := isSolution_minRecurrence hu
  rcases hE : minRecurrence u with ⟨d, coeffs⟩; rw [hE] at hsol hord
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hord with rfl | rfl
  · simp [fun m ↦ by simpa using hsol m]
  · rw [show u (n + 2) = coeffs 0 * u (n + 1) by simpa using hsol (n + 1),
      show u (n + 1) = coeffs 0 * u n by simpa using hsol n]; ring

/-- **Restricted (`k = 2 ≤ d`) Fibonacci counterexample over any characteristic-zero field.** -/
theorem prop4_unrepaired_k_eq_two_false_on_fib_charZero (K : Type*) [Field K] [CharZero K] :
    let F : ℕ → K := fun n ↦ (Nat.fib n : K)
    IsCFinite F ∧ (minRecurrence F).order = 2 ∧
      ((minCharPoly F).rootSet (AlgebraicClosure K)).ncard = 2 ∧
      ¬ ∃ c : ℕ → ℕ → ℕ → K,
        (∀ i j n : ℕ, 1 ≤ i → 1 ≤ j → 4 ≤ n → F (n * i) * F (n * j) =
          ∑ k ∈ Finset.Icc 1 4, c k i j * (F ((n - k) * i) * F ((n - k) * j))) ∧
        IsCFinite (fun i ↦ c 2 i 1) ∧ (minRecurrence (fun i ↦ c 2 i 1)).order ≤ Nat.choose 2 2 := by
  refine ⟨isCFinite_fib_field K, minRecurrence_fib_order K, card_rootSet_fib_charZero K, ?_⟩
  rintro ⟨c, hrec, hcf2, hord2⟩
  have hfib_eval (i n : ℕ) (hi : 1 ≤ i) (hn : 4 ≤ n) : ((Nat.fib (n * i) * Nat.fib n : ℕ) : K) =
      c 1 i 1 * ((Nat.fib ((n - 1) * i) * Nat.fib (n - 1) : ℕ) : K) +
      c 2 i 1 * ((Nat.fib ((n - 2) * i) * Nat.fib (n - 2) : ℕ) : K) +
      c 3 i 1 * ((Nat.fib ((n - 3) * i) * Nat.fib (n - 3) : ℕ) : K) +
      c 4 i 1 * ((Nat.fib ((n - 4) * i) * Nat.fib (n - 4) : ℕ) : K) := by
    have h := hrec i 1 n hi le_rfl hn
    rw [sum_Icc_one_four] at h; simpa only [mul_one, Nat.cast_mul, add_assoc] using h
  have e24 := hfib_eval 2 4 (by omega) (by omega); have e25 := hfib_eval 2 5 (by omega) (by omega)
  have e26 := hfib_eval 2 6 (by omega) (by omega); have e27 := hfib_eval 2 7 (by omega) (by omega)
  have e34 := hfib_eval 3 4 (by omega) (by omega); have e35 := hfib_eval 3 5 (by omega) (by omega)
  have e36 := hfib_eval 3 6 (by omega) (by omega); have e37 := hfib_eval 3 7 (by omega) (by omega)
  have e44 := hfib_eval 4 4 (by omega) (by omega); have e45 := hfib_eval 4 5 (by omega) (by omega)
  have e46 := hfib_eval 4 6 (by omega) (by omega); have e47 := hfib_eval 4 7 (by omega) (by omega)
  simp only [Nat.reduceMul, Nat.reduceSub, show Nat.fib 0 = 0 from rfl,
    show Nat.fib 1 = 1 from rfl, show Nat.fib 2 = 1 from rfl, show Nat.fib 3 = 2 from rfl,
    show Nat.fib 4 = 3 from rfl, show Nat.fib 5 = 5 from rfl, show Nat.fib 6 = 8 from rfl,
    show Nat.fib 7 = 13 from rfl, show Nat.fib 8 = 21 from rfl, show Nat.fib 9 = 34 from rfl,
    show Nat.fib 10 = 55 from rfl, show Nat.fib 12 = 144 from rfl, show Nat.fib 14 = 377 from rfl,
    show Nat.fib 15 = 610 from rfl, show Nat.fib 16 = 987 from rfl, show Nat.fib 18 = 2584 from rfl,
    show Nat.fib 20 = 6765 from rfl, show Nat.fib 21 = 10946 from rfl,
    show Nat.fib 24 = 46368 from rfl, show Nat.fib 28 = 317811 from rfl]
    at e24 e25 e26 e27 e34 e35 e36 e37 e44 e45 e46 e47
  norm_num at e24 e25 e26 e27 e34 e35 e36 e37 e44 e45 e46 e47
  have h22 : (50 : K) * (c 2 2 1 - 6) = 0 := by
    linear_combination 141 * e24 - 64 * e25 - 48 * e26 + 13 * e27
  have h23 : (450 : K) * (c 2 3 1 - 19) = 0 := by
    linear_combination -976 * e34 + 578 * e35 + 272 * e36 - 49 * e37
  have h24 : (3750 : K) * (c 2 4 1 - 46) = 0 := by
    linear_combination 8589 * e44 - 2304 * e45 - 672 * e46 + 73 * e47
  have hgeom := sq_eq_mul_of_minRecurrence_order_le_one hcf2
    (hord2.trans_eq (by decide : Nat.choose 2 2 = 1)) 2
  rw [sub_eq_zero.mp ((mul_eq_zero.mp h22).resolve_left (by norm_num)),
    sub_eq_zero.mp ((mul_eq_zero.mp h23).resolve_left (by norm_num)),
    sub_eq_zero.mp ((mul_eq_zero.mp h24).resolve_left (by norm_num))] at hgeom
  norm_num at hgeom

/-- Counterexample over `ℚ` refuting the `k = 2` (`k ≤ d`) unrepaired `Nat.choose d k` bound. -/
theorem prop4_unrepaired_k_eq_two_false_on_fib :
    let F : ℕ → ℚ := fun n ↦ (Nat.fib n : ℚ); IsCFinite F ∧ (minRecurrence F).order = 2 ∧
      ((minCharPoly F).rootSet (AlgebraicClosure ℚ)).ncard = 2 ∧
      ¬ ∃ c : ℕ → ℕ → ℕ → ℚ,
        (∀ i j n : ℕ, 1 ≤ i → 1 ≤ j → 4 ≤ n → F (n * i) * F (n * j) =
          ∑ k ∈ Finset.Icc 1 4, c k i j * (F ((n - k) * i) * F ((n - k) * j))) ∧
        IsCFinite (fun i ↦ c 2 i 1) ∧ (minRecurrence (fun i ↦ c 2 i 1)).order ≤ Nat.choose 2 2 :=
  prop4_unrepaired_k_eq_two_false_on_fib_charZero ℚ

/-- Counterexample over `ℂ` refuting the `k = 2` (`k ≤ d`) unrepaired `Nat.choose d k` bound. -/
theorem prop4_unrepaired_k_eq_two_false_on_fib_complex :
    let F : ℕ → ℂ := fun n ↦ (Nat.fib n : ℂ); IsCFinite F ∧ (minRecurrence F).order = 2 ∧
      ((minCharPoly F).rootSet ℂ).ncard = 2 ∧
      ¬ ∃ c : ℕ → ℕ → ℕ → ℂ,
        (∀ i j n : ℕ, 1 ≤ i → 1 ≤ j → 4 ≤ n → F (n * i) * F (n * j) =
          ∑ k ∈ Finset.Icc 1 4, c k i j * (F ((n - k) * i) * F ((n - k) * j))) ∧
        IsCFinite (fun i ↦ c 2 i 1) ∧ (minRecurrence (fun i ↦ c 2 i 1)).order ≤ Nat.choose 2 2 :=
  ⟨isCFinite_fib_field ℂ, minRecurrence_fib_order ℂ, card_rootSet_fib_isAlgClosed ℂ,
    (prop4_unrepaired_k_eq_two_false_on_fib_charZero ℂ).2.2.2⟩

end FibonacciCounterexamples
end Papers.arxiv_2206_14852
