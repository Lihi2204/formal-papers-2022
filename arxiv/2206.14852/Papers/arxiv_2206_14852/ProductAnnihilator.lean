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
public import Mathlib.Algebra.Polynomial.Splits

import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Primary Coprime Decomposition and Shift-Product Annihilators

This module develops the shift-difference product rule, primary coprime decomposition, and
split-polynomial root-multiplicity factorization underpinning Section 4
(`\label{sec:uniform_products}`) of Robert Dougherty-Bliss, *"The Meta-C-Finite Ansatz"*
(`arXiv:2206.14852v1`), proved under standard Lean axioms.

## Main declarations

* `comp_X_pow_mem_annihilatorIdeal`, `X_sub_C_pow_mem_annihilatorIdeal_decimate`: decimation of
  polynomial annihilators via composition with `X ^ m`.
* `X_sub_C_pow_mem_annihilatorIdeal_mul`: over any commutative ring `R`, if `(X - C r) ^ (a + 1)`
  annihilates `u` and `(X - C s) ^ (b + 1)` annihilates `v`, then `(X - C (r * s)) ^ (a + b + 1)`
  annihilates `u * v`.
* `exists_sum_eq_and_X_sub_C_pow_mem_annihilatorIdeal`,
  `prod_product_X_sub_C_pow_mem_annihilatorIdeal_mul_decimate`: primary coprime decomposition and
  the product-killer annihilation theorem for `n ↦ a (n * i) * a (n * j)`.
* `eq_prod_roots_toFinset_pow_rootMultiplicity`,
  `sum_roots_toFinset_rootMultiplicity_eq_natDegree`,
  `card_roots_toFinset_bounds_of_pos`: canonical distinct-root factorization, multiplicity sum, and
  root-count bounds `1 ≤ m ≤ d` for monic splitting polynomials.

## Source correspondence

* Section 4 (`\label{sec:uniform_products}`), equation `\eqref{product-killer}` and distinct-root
  characteristic factorization: `X_sub_C_pow_mem_annihilatorIdeal_mul`,
  `prod_product_X_sub_C_pow_mem_annihilatorIdeal_mul_decimate`,
  `eq_prod_roots_toFinset_pow_rootMultiplicity`,
  `sum_roots_toFinset_rootMultiplicity_eq_natDegree`.
-/

public section

namespace Papers.arxiv_2206_14852

open Finset Polynomial LinearRecurrence

/-! ### Shift-difference product rule and primary coprime decomposition -/

section ShiftProductDecomposition

/-- Over any commutative ring `R`, if `Q.comp (X ^ m)` annihilates `u : ℕ → R`, then `Q`
annihilates the decimated sequence `n ↦ u (n * m)`. -/
theorem comp_X_pow_mem_annihilatorIdeal {R : Type*} [CommRing R] {Q : R[X]} {u : ℕ → R} {m : ℕ}
    (hQ : Q.comp (Polynomial.X ^ m) ∈ annihilatorIdeal u) :
    Q ∈ annihilatorIdeal (fun n ↦ u (n * m)) := by
  rw [mem_annihilatorIdeal_iff] at hQ ⊢
  have key : ∀ P : R[X], ∀ n : ℕ,
      aeval (LinearMap.funLeft R R Nat.succ) P (fun k ↦ u (k * m)) n =
        aeval (LinearMap.funLeft R R Nat.succ) (P.comp (Polynomial.X ^ m)) u (n * m) := by
    intro P
    refine Polynomial.induction_on' P ?_ ?_
    · intro P₁ P₂ ih₁ ih₂ n
      simp only [add_comp, map_add, LinearMap.add_apply, Pi.add_apply, ih₁, ih₂]
    · intro k c n
      rw [monomial_comp, ← pow_mul, ← C_mul_X_pow_eq_monomial]
      simp only [aeval_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, LinearMap.smul_apply, funLeft_succ_pow_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [show (n + k) * m = n * m + m * k by ring]
  ext n
  rw [key Q n, hQ, Pi.zero_apply, Pi.zero_apply]

/-- Over any commutative ring `R`, if `(X - C r) ^ k` annihilates `u : ℕ → R`, then
`(X - C (r ^ m)) ^ k` annihilates `n ↦ u (n * m)` for every `m : ℕ`. -/
theorem X_sub_C_pow_mem_annihilatorIdeal_decimate {R : Type*} [CommRing R] {r : R} {k : ℕ}
    {u : ℕ → R} (hu : (Polynomial.X - Polynomial.C r) ^ k ∈ annihilatorIdeal u) (m : ℕ) :
    (Polynomial.X - Polynomial.C (r ^ m)) ^ k ∈ annihilatorIdeal (fun n ↦ u (n * m)) := by
  apply comp_X_pow_mem_annihilatorIdeal
  simp only [pow_comp, sub_comp, X_comp, C_comp]
  have hdvd : Polynomial.X - Polynomial.C r ∣ Polynomial.X ^ m - Polynomial.C (r ^ m) := by
    rw [C_pow]
    exact sub_dvd_pow_sub_pow Polynomial.X (Polynomial.C r) m
  obtain ⟨q, hq⟩ := pow_dvd_pow_of_dvd hdvd k
  rw [hq, mul_comm]
  exact Ideal.mul_mem_left _ q hu

private lemma shiftSub_pow_mul_eq_zero {R : Type*} [CommRing R] (r s : R) :
    ∀ N : ℕ, ∀ {a b : ℕ}, a + b = N → ∀ {u v : ℕ → R},
      ((LinearMap.funLeft R R Nat.succ - r • 1) ^ (a + 1)) u = 0 →
      ((LinearMap.funLeft R R Nat.succ - s • 1) ^ (b + 1)) v = 0 →
      ((LinearMap.funLeft R R Nat.succ - (r * s) • 1) ^ (a + b + 1)) (u * v) = 0 := by
  set S : Module.End R (ℕ → R) := LinearMap.funLeft R R Nat.succ
  let D (c : R) : Module.End R (ℕ → R) := S - c • 1
  have hprod (u v : ℕ → R) :
      D (r * s) (u * v) = r • (u * D s v) + s • (D r u * v) + D r u * D s v := by
    ext n
    simp only [D, S, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      LinearMap.funLeft_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a b hab u v hu hv
    change (D (r * s) ^ (a + b + 1)) (u * v) = 0
    rw [pow_succ, mul_apply_eq_comp, hprod, map_add, map_add, map_smul, map_smul]
    have ht1 : (D (r * s) ^ (a + b)) (u * D s v) = 0 := by
      rcases b with _ | b'
      · have hv0 : D s v = 0 := by simpa only [zero_add, pow_one] using hv
        rw [hv0, mul_zero, map_zero]
      · have hv' : (D s ^ (b' + 1)) (D s v) = 0 := by
          rw [← mul_apply_eq_comp, ← pow_succ]
          exact hv
        have hlt : a + b' < N := by omega
        simpa only [show a + b' + 1 = a + (b' + 1) by omega] using
          ih (a + b') hlt rfl hu hv'
    have ht2 : (D (r * s) ^ (a + b)) (D r u * v) = 0 := by
      rcases a with _ | a'
      · have hu0 : D r u = 0 := by simpa only [zero_add, pow_one] using hu
        rw [hu0, zero_mul, map_zero]
      · have hu' : (D r ^ (a' + 1)) (D r u) = 0 := by
          rw [← mul_apply_eq_comp, ← pow_succ]
          exact hu
        have hlt : a' + b < N := by omega
        simpa only [show a' + b + 1 = a' + 1 + b by omega] using
          ih (a' + b) hlt rfl hu' hv
    have ht3 : (D (r * s) ^ (a + b)) (D r u * D s v) = 0 := by
      rcases a with _ | a'
      · have hu0 : D r u = 0 := by simpa only [zero_add, pow_one] using hu
        rw [hu0, zero_mul, map_zero]
      · rcases b with _ | b'
        · have hv0 : D s v = 0 := by simpa only [zero_add, pow_one] using hv
          rw [hv0, mul_zero, map_zero]
        · have hu' : (D r ^ (a' + 1)) (D r u) = 0 := by
            rw [← mul_apply_eq_comp, ← pow_succ]
            exact hu
          have hv' : (D s ^ (b' + 1)) (D s v) = 0 := by
            rw [← mul_apply_eq_comp, ← pow_succ]
            exact hv
          have hlt : a' + b' < N := by omega
          have hstep := ih (a' + b') hlt rfl hu' hv'
          rw [show a' + 1 + (b' + 1) = (a' + b' + 1) + 1 by omega, pow_succ',
            mul_apply_eq_comp, hstep, map_zero]
    rw [ht1, ht2, ht3, smul_zero, smul_zero, add_zero, add_zero]

/-- Over any commutative ring `R`, if `(X - C r) ^ (a + 1)` annihilates `u` and
`(X - C s) ^ (b + 1)` annihilates `v`, then `(X - C (r * s)) ^ (a + b + 1)` annihilates the
pointwise product `u * v`. -/
theorem X_sub_C_pow_mem_annihilatorIdeal_mul {R : Type*} [CommRing R] {r s : R} {a b : ℕ}
    {u v : ℕ → R} (hu : (Polynomial.X - Polynomial.C r) ^ (a + 1) ∈ annihilatorIdeal u)
    (hv : (Polynomial.X - Polynomial.C s) ^ (b + 1) ∈ annihilatorIdeal v) :
    (Polynomial.X - Polynomial.C (r * s)) ^ (a + b + 1) ∈ annihilatorIdeal (u * v) := by
  rw [mem_annihilatorIdeal_iff] at hu hv ⊢
  simp only [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at hu hv ⊢
  exact shiftSub_pow_mul_eq_zero r s (a + b) rfl hu hv

/-- **Primary coprime decomposition of C-finite sequences.** Over a field `L`, if `r : α → L` is
injective on `s : Finset α` and `(∏ x ∈ s, (X - C (r x)) ^ μ x)` annihilates `u : ℕ → L`, then `u`
decomposes as `u = ∑ x ∈ s, part x` with `(X - C (r x)) ^ μ x ∈ annihilatorIdeal (part x)` for each
`x ∈ s`. -/
theorem exists_sum_eq_and_X_sub_C_pow_mem_annihilatorIdeal {L α : Type*} [Field L]
    {s : Finset α} {r : α → L} (hr : Set.InjOn r s) (μ : α → ℕ) {u : ℕ → L}
    (hu : (∏ x ∈ s, (Polynomial.X - Polynomial.C (r x)) ^ μ x) ∈ annihilatorIdeal u) :
    ∃ part : α → ℕ → L,
      u = ∑ x ∈ s, part x ∧
        ∀ x ∈ s, (Polynomial.X - Polynomial.C (r x)) ^ μ x ∈ annihilatorIdeal (part x) := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty =>
    rw [Finset.prod_empty, mem_annihilatorIdeal_iff, map_one, one_apply_eq_self] at hu
    refine ⟨fun _ ↦ 0, ?_, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩
    rw [Finset.sum_empty, hu]
  | insert a s' ha ih =>
    rw [Finset.prod_insert ha] at hu
    set P₁ : L[X] := (Polynomial.X - Polynomial.C (r a)) ^ μ a
    set P₂ : L[X] := ∏ x ∈ s', (Polynomial.X - Polynomial.C (r x)) ^ μ x
    have hcop : IsCoprime P₁ P₂ := by
      refine IsCoprime.prod_right fun x hx ↦ ?_
      have hne : r a ≠ r x := fun heq ↦
        ha (hr (Finset.mem_insert_self a s') (Finset.mem_insert_of_mem hx) heq ▸ hx)
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).pow
    obtain ⟨g₁, g₂, hbez⟩ := hcop
    set S := LinearMap.funLeft L L Nat.succ
    let u₁ : ℕ → L := aeval S (g₂ * P₂) u
    let u₂ : ℕ → L := aeval S (g₁ * P₁) u
    have hann : aeval S (P₁ * P₂) u = 0 := mem_annihilatorIdeal_iff.mp hu
    have hu_sum : u = u₁ + u₂ := by
      have h1 : aeval S (g₁ * P₁ + g₂ * P₂) u = u := by
        rw [hbez, map_one, one_apply_eq_self]
      rw [map_add, LinearMap.add_apply] at h1
      simpa only [u₁, u₂, add_comm] using h1.symm
    have hu₁ : P₁ ∈ annihilatorIdeal u₁ := by
      rw [mem_annihilatorIdeal_iff]
      dsimp only [u₁]
      rw [← mul_apply_eq_comp, ← map_mul, show P₁ * (g₂ * P₂) = g₂ * (P₁ * P₂) by ring,
        map_mul, mul_apply_eq_comp, hann, map_zero]
    have hu₂ : P₂ ∈ annihilatorIdeal u₂ := by
      rw [mem_annihilatorIdeal_iff]
      dsimp only [u₂]
      rw [← mul_apply_eq_comp, ← map_mul, show P₂ * (g₁ * P₁) = g₁ * (P₁ * P₂) by ring,
        map_mul, mul_apply_eq_comp, hann, map_zero]
    have hr' : Set.InjOn r s' := hr.mono (Finset.subset_insert a s')
    obtain ⟨part', hpart'_sum, hpart'_ann⟩ := ih hr' hu₂
    refine ⟨fun x ↦ if x = a then u₁ else part' x, ?_, ?_⟩
    · rw [Finset.sum_insert ha]
      simp only [↓reduceIte]
      have hrest : ∑ x ∈ s', (if x = a then u₁ else part' x) = ∑ x ∈ s', part' x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxa : x ≠ a := fun hxa ↦ ha (hxa ▸ hx)
        simp [hxa]
      rw [hrest, ← hpart'_sum, hu_sum]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp only [↓reduceIte]
        exact hu₁
      · have hxa : x ≠ a := fun hxa ↦ ha (hxa ▸ hx')
        simp only [hxa, ↓reduceIte]
        exact hpart'_ann x hx'

/-- **Product-killer annihilation theorem.** Over a field `L`, if `r : α → L` is injective on
`s : Finset α`, `1 ≤ μ x` for every `x ∈ s`, and `∏ x ∈ s, (X - C (r x)) ^ μ x` annihilates
`a : ℕ → L`, then for all strides `i, j : ℕ`, the product polynomial
`∏ p ∈ s ×ˢ s, (X - C (r p.1 ^ i * r p.2 ^ j)) ^ (μ p.1 + μ p.2 - 1)` annihilates
`n ↦ a (n * i) * a (n * j)`. -/
theorem prod_product_X_sub_C_pow_mem_annihilatorIdeal_mul_decimate {L α : Type*} [Field L]
    {s : Finset α} {r : α → L} (hr : Set.InjOn r s) {μ : α → ℕ} (hμ : ∀ x ∈ s, 1 ≤ μ x)
    {a : ℕ → L} (ha : (∏ x ∈ s, (Polynomial.X - Polynomial.C (r x)) ^ μ x) ∈ annihilatorIdeal a)
    (i j : ℕ) :
    (∏ p ∈ s ×ˢ s,
        (Polynomial.X - Polynomial.C (r p.1 ^ i * r p.2 ^ j)) ^ (μ p.1 + μ p.2 - 1)) ∈
      annihilatorIdeal (fun n ↦ a (n * i) * a (n * j)) := by
  obtain ⟨part, hsum, hpart⟩ := exists_sum_eq_and_X_sub_C_pow_mem_annihilatorIdeal hr μ ha
  set Q : L[X] :=
    ∏ p ∈ s ×ˢ s, (Polynomial.X - Polynomial.C (r p.1 ^ i * r p.2 ^ j)) ^ (μ p.1 + μ p.2 - 1)
  have hterm (p : α × α) (hp : p ∈ s ×ˢ s) :
      Q ∈ annihilatorIdeal (fun n ↦ part p.1 (n * i) * part p.2 (n * j)) := by
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have h1 := X_sub_C_pow_mem_annihilatorIdeal_decimate (hpart p.1 hp1) i
    have h2 := X_sub_C_pow_mem_annihilatorIdeal_decimate (hpart p.2 hp2) j
    have hm1 : μ p.1 = (μ p.1 - 1) + 1 := (Nat.sub_add_cancel (hμ p.1 hp1)).symm
    have hm2 : μ p.2 = (μ p.2 - 1) + 1 := (Nat.sub_add_cancel (hμ p.2 hp2)).symm
    rw [hm1] at h1
    rw [hm2] at h2
    have hmul := X_sub_C_pow_mem_annihilatorIdeal_mul h1 h2
    have hexp : (μ p.1 - 1) + (μ p.2 - 1) + 1 = μ p.1 + μ p.2 - 1 := by
      have := hμ p.1 hp1
      have := hμ p.2 hp2
      omega
    rw [hexp] at hmul
    obtain ⟨R_rem, hR_rem⟩ := Finset.dvd_prod_of_mem
      (fun q : α × α ↦
        (Polynomial.X - Polynomial.C (r q.1 ^ i * r q.2 ^ j)) ^ (μ q.1 + μ q.2 - 1)) hp
    dsimp only [Q]
    rw [hR_rem, mul_comm]
    exact Ideal.mul_mem_left _ R_rem hmul
  have hprod_sum :
      (fun n ↦ a (n * i) * a (n * j)) =
        ∑ p ∈ s ×ˢ s, fun n ↦ part p.1 (n * i) * part p.2 (n * j) := by
    ext n
    have ha_i : a (n * i) = ∑ x ∈ s, part x (n * i) := by
      simpa [Finset.sum_apply] using congrFun hsum (n * i)
    have ha_j : a (n * j) = ∑ y ∈ s, part y (n * j) := by
      simpa [Finset.sum_apply] using congrFun hsum (n * j)
    rw [ha_i, ha_j, Finset.sum_mul_sum, ← Finset.sum_product']
    simp [Finset.sum_apply]
  rw [hprod_sum]
  have hmem_sum :
      ∀ T : Finset (α × α), (∀ p ∈ T, p ∈ s ×ˢ s) →
        Q ∈ annihilatorIdeal (∑ p ∈ T, fun n ↦ part p.1 (n * i) * part p.2 (n * j)) := by
    classical
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sum_empty, annihilatorIdeal_zero]
      exact Submodule.mem_top
    | insert p T' hp ih =>
      intro hT
      rw [Finset.sum_insert hp]
      exact annihilatorIdeal_inf_le_add _ _
        ⟨hterm p (hT p (Finset.mem_insert_self p T')),
          ih fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)⟩
  exact hmem_sum (s ×ˢ s) fun _ hp ↦ hp

end ShiftProductDecomposition

/-! ### Distinct-root multiplicity factorization of monic splitting polynomials -/

section SplitRootFactorization

/-- Over a field `L`, every monic splitting polynomial `P : L[X]` factors over its distinct roots
as `P = ∏ r ∈ P.roots.toFinset, (X - C r) ^ P.rootMultiplicity r`. -/
theorem eq_prod_roots_toFinset_pow_rootMultiplicity {L : Type*} [Field L] [DecidableEq L]
    {P : L[X]} (hmon : P.Monic) (hsplit : P.Splits) :
    P = ∏ r ∈ P.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ P.rootMultiplicity r := by
  have hprod := hsplit.eq_prod_roots_of_monic hmon
  conv_lhs => rw [hprod]
  rw [Finset.prod_multiset_map_count]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Polynomial.count_roots]

/-- Over a field `L`, the sum of root multiplicities of a monic splitting polynomial `P : L[X]`
over `P.roots.toFinset` equals `P.natDegree`. -/
theorem sum_roots_toFinset_rootMultiplicity_eq_natDegree {L : Type*} [Field L] [DecidableEq L]
    {P : L[X]} (hmon : P.Monic) (hsplit : P.Splits) :
    ∑ r ∈ P.roots.toFinset, P.rootMultiplicity r = P.natDegree := by
  have hfact := eq_prod_roots_toFinset_pow_rootMultiplicity hmon hsplit
  have hdeg := congrArg Polynomial.natDegree hfact
  rw [natDegree_prod_of_monic _ _ (fun r _ ↦ (monic_X_sub_C r).pow _)] at hdeg
  simpa only [natDegree_pow, natDegree_X_sub_C, mul_one] using hdeg.symm

/-- Over a field `L`, if `P : L[X]` is monic, splits, and has positive `natDegree`, then the number
`m = P.roots.toFinset.card` of distinct roots satisfies `1 ≤ m` and `m ≤ P.natDegree`. -/
theorem card_roots_toFinset_bounds_of_pos {L : Type*} [Field L] [DecidableEq L]
    {P : L[X]} (hmon : P.Monic) (hsplit : P.Splits) (hd : 0 < P.natDegree) :
    1 ≤ P.roots.toFinset.card ∧ P.roots.toFinset.card ≤ P.natDegree := by
  have hsum := sum_roots_toFinset_rootMultiplicity_eq_natDegree hmon hsplit
  have hpos_mult (r : L) (hr : r ∈ P.roots.toFinset) : 1 ≤ P.rootMultiplicity r := by
    have hroot : P.IsRoot r := (Polynomial.mem_roots hmon.ne_zero).mp (Multiset.mem_toFinset.mp hr)
    exact Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hmon.ne_zero).mpr hroot)
  have hle : P.roots.toFinset.card ≤ P.natDegree := by
    rw [← hsum, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum hpos_mult
  have hge : 1 ≤ P.roots.toFinset.card := by
    by_contra h0
    have hemp : P.roots.toFinset = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hemp, Finset.sum_empty] at hsum
    omega
  exact ⟨hge, hle⟩

end SplitRootFactorization

end Papers.arxiv_2206_14852
