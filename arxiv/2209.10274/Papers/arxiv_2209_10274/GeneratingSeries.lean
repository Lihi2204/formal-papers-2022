module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darlison Nyirenda, Molatelo Rapudi, "Some
   consequences of Glaisher's map and a generalization of Sylvester's theorem",
   arXiv:2209.10274 (v1), https://arxiv.org/abs/2209.10274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10274.Defs
public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.Data.Fintype.EquivFin
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import PaperLib.RingTheory.HabiroRing.QAnalogue

import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Analysis.QCalculus.Summation
import PaperLib.NumberTheory.QSeries.Lebesgue
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

/-!
# Generating-Series Bridges, Glaisher Reciprocity, and Classical $q$-Series Identities

Formal power series generating-function bridges for all partition families of Nyirenda and Rapudi,
*Some consequences of Glaisher's map and a generalization of Sylvester's theorem*
(`arXiv:2209.10274v3`), together with the Glaisher-type reciprocity `b(n, p, k) = c(n, k, p)`,
the canonical finite-set equivalence $\phi_{k, p}$, the specialization at $(p, k) = (3, 2)$, and
both formal (`R⟦X⟧`) and analytic (`‖q‖ < 1`) formulations of Euler's distinct-parts series,
Jacobi's triple product, Euler's pentagonal number theorem, and Gauss's square-series identity.
All declarations hold under standard Lean axioms.

## Main declarations

* `hasProd_ite_one_sub_X_pow`, `multipliable_ite_one_sub_X_pow`,
  `powerSeriesMk_card_restricted_mul_tprod_eq_one`,
  `powerSeriesMk_card_restricted_mul_tprod_one_sub`:
  formal product cancellation identities for restricted partitions.
* `hasProd_powerSeriesMk_bCount`, `powerSeriesMk_bCount_eq_tprod`, `hasProd_powerSeriesMk_cCount`,
  `powerSeriesMk_cCount_eq_tprod`, `hasProd_powerSeriesMk_rCount`, `powerSeriesMk_rCount_eq_tprod`,
  `hasProd_powerSeriesMk_dCount`, `powerSeriesMk_dCount_eq_tprod`, `hasProd_powerSeriesMk_fCount`,
  `powerSeriesMk_fCount_eq_tprod`, `hasProd_powerSeriesMk_fEven_sub_fOdd`,
  `powerSeriesMk_fEven_sub_fOdd_eq_tprod`, `hasProd_powerSeriesMk_distinctCongrCount`,
  `powerSeriesMk_distinctCongrCount_eq_tprod`, `powerSeriesMk_cModNine_mul_tprod`,
  `powerSeriesMk_cModSixteenEven_mul_tprod`, `powerSeriesMk_cModSixteenOdd_mul_tprod`:
  infinite-product generating series for all partition counts.
* `powerSeriesMk_bCount_mul_pentagonal`, `bCount_eq_cCount`, `phiEquiv`,
  `bCount_three_two_eq_cCount_two_three`,
  `card_distincts_not_dvd_three_eq_odds_count_lt_three`: Glaisher reciprocity, the bijection
  $\phi_{k, p}$, and the $3$-regular distinct / odd multiplicity-$< 3$ partition identity.
* `prod_one_add_mul_pow_eq_sum_qBinom`, `hasSum_euler_distinct_series`,
  `tsum_euler_distinct_eq_tprod`, `hasSum_euler_distinct_analytic`,
  `tsum_euler_distinct_eq_qPochhammerInf`, `tsum_euler_distinct_analytic_eq_tprod`,
  `jacobi_triple_product_powerSeries`, `tsum_jacobi_triple_product_analytic`,
  `pentagonal_number_powerSeries`, `tsum_pentagonal_analytic`,
  `tprod_one_sub_eq_tprod_one_add_mul_rescale_ramanujanPhi`,
  `tprod_one_sub_mul_invOfUnit_one_add_eq_rescale_ramanujanPhi`,
  `qPochhammerInf_div_neg_eq_tsum_sq`, `tprod_div_tprod_eq_tsum_sq`: formal and analytic
  $q$-series identities.

## Source correspondence

* Section 1 (`main.tex`, L47–72): Theorem 1.1, Equation (1.1), bijection $\phi_{k, p}$ (L54),
  Equation (1.2),
  Equation (1.3), Equation (1.4), and Equation (1.5).
* Generating-function identities supporting Sections 2 and 3 (`main.tex`, L80–88, L123–128,
  L164–202, L250–252, L346–384).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_10274

open scoped Finset PowerSeries PowerSeries.WithPiTopology
open PowerSeries (X)

/-! ### `PowerSeries` Generating-Function Bridges -/

/-- Formal infinite product convergence of `∏' i, (if q (i + 1) then 1 - X ^ (i + 1) else 1)`. -/
theorem hasProd_ite_one_sub_X_pow (R : Type*) [CommRing R] [TopologicalSpace R]
    (q : ℕ → Prop) [DecidablePred q] :
    HasProd (fun i : ℕ ↦ if q (i + 1) then 1 - (X : R⟦X⟧) ^ (i + 1) else 1)
      (PowerSeries.mk fun n ↦ PowerSeries.coeff n
        (∏ i ∈ Finset.range n, if q (i + 1) then 1 - (X : R⟦X⟧) ^ (i + 1) else 1)) := by
  refine PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one Finset.range fun n i hi ↦ ?_
  split_ifs with hq
  · rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧)
      (Nat.succ_le_succ (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))))
  · simp

/-- Multipliability of the conditional Euler factors `if q (i + 1) then 1 - X ^ (i + 1) else 1`. -/
theorem multipliable_ite_one_sub_X_pow (R : Type*) [CommRing R] [TopologicalSpace R]
    (q : ℕ → Prop) [DecidablePred q] :
    Multipliable (fun i : ℕ ↦ if q (i + 1) then 1 - (X : R⟦X⟧) ^ (i + 1) else 1) :=
  (hasProd_ite_one_sub_X_pow R q).multipliable

/-- Multiplying the `p`-restricted partition generating series by its matching Euler factors
yields `1`. -/
theorem powerSeriesMk_card_restricted_mul_tprod_eq_one (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] [IsTopologicalRing R] (p : ℕ → Prop) [DecidablePred p] :
    (PowerSeries.mk fun n ↦ (#(Nat.Partition.restricted n p) : R)) *
      (∏' i : ℕ, if p (i + 1) then 1 - (X : R⟦X⟧) ^ (i + 1) else 1) = 1 := by
  have h1 := Nat.Partition.hasProd_powerSeriesMk_card_restricted R p
  have h2 := hasProd_ite_one_sub_X_pow R p
  have hmul := h1.mul h2
  have hterm : (fun i : ℕ ↦ (if p (i + 1) then ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) else 1) *
      (if p (i + 1) then 1 - (X : R⟦X⟧) ^ (i + 1) else 1)) = fun _ ↦ (1 : R⟦X⟧) := by
    ext1 i; split_ifs
    · simp_rw [pow_mul]
      exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
    · exact mul_one 1
  rw [hterm] at hmul; rw [h2.tprod_eq]; exact hmul.unique hasProd_one

/-- Multiplying the `p`-restricted partition generating series by `(X; X)_∞` leaves the
complementary Euler factors `¬ p (i + 1)`. -/
theorem powerSeriesMk_card_restricted_mul_tprod_one_sub (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] [IsTopologicalRing R] (p : ℕ → Prop) [DecidablePred p] :
    (PowerSeries.mk fun n ↦ (#(Nat.Partition.restricted n p) : R)) *
        (∏' i : ℕ, (1 - (X : R⟦X⟧) ^ (i + 1))) =
      ∏' i : ℕ, if p (i + 1) then 1 else 1 - (X : R⟦X⟧) ^ (i + 1) := by
  have h1 := Nat.Partition.hasProd_powerSeriesMk_card_restricted R p
  have h2 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R
  have hmul := h1.mul h2
  have hterm : (fun i : ℕ ↦ (if p (i + 1) then ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) else 1) *
      (1 - (X : R⟦X⟧) ^ (i + 1))) =
      fun i : ℕ ↦ if p (i + 1) then 1 else 1 - (X : R⟦X⟧) ^ (i + 1) := by
    ext1 i; split_ifs
    · simp_rw [pow_mul]
      exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
    · exact one_mul _
  rw [hterm] at hmul; rw [h2.tprod_eq]; exact hmul.tprod_eq.symm

private theorem one_add_tsum_ite_eq_sum {R : Type*} [CommSemiring R] [TopologicalSpace R]
    (i : ℕ) (P : ℕ → Prop) [DecidablePred P] {s : Finset ℕ} (hs0 : 0 ∈ s)
    (hs : ∀ j : ℕ, P (j + 1) ↔ j + 1 ∈ s) :
    (1 : R⟦X⟧) + ∑' j : ℕ, (if P (j + 1) then (1 : R) else 0) • X ^ ((i + 1) * (j + 1)) =
      ∑ j ∈ s, (X : R⟦X⟧) ^ ((i + 1) * j) := by
  let t : Finset ℕ := (s.erase 0).image (· - 1)
  have hmem_t : ∀ b : ℕ, b ∈ t ↔ b + 1 ∈ s := fun b ↦ by
    simp only [t, Finset.mem_image, Finset.mem_erase]
    exact ⟨fun ⟨x, ⟨hx0, hxs⟩, hxb⟩ ↦ by rwa [show b + 1 = x by omega],
      fun hbs ↦ ⟨b + 1, ⟨by omega, hbs⟩, rfl⟩⟩
  have ht : ∀ b ∉ t, (if P (b + 1) then (1 : R) else 0) •
      (X : R⟦X⟧) ^ ((i + 1) * (b + 1)) = 0 := fun b hb ↦ by
    split_ifs with hp
    · exact absurd ((hmem_t b).mpr ((hs b).mp hp)) hb
    · exact zero_smul _ _
  rw [tsum_eq_sum ht]
  have himg : insert 0 (t.image (· + 1)) = s := by
    ext j; rcases j with _ | b
    · simp [hs0]
    · simp [hmem_t]
  have h0 : (0 : ℕ) ∉ t.image (· + 1) := by simp
  conv_rhs => rw [← himg, Finset.sum_insert h0, mul_zero, pow_zero,
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ_injective h)]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun b hb ↦ ?_)
  have hp : P (b + 1) := (hs b).mpr ((hmem_t b).mp hb)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, one_smul]

private theorem hasProd_genFun_of_finset {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [T2Space R] (P : ℕ → ℕ → Prop) [∀ i, DecidablePred (P i)]
    (S : (n : ℕ) → Finset n.Partition)
    (hS : ∀ n (lam : n.Partition), lam ∈ S n ↔ ∀ m ∈ lam.parts, P m (lam.parts.count m)) :
    HasProd (fun i : ℕ ↦ 1 + ∑' j : ℕ, (if P (i + 1) (j + 1) then (1 : R) else 0) •
        (X : R⟦X⟧) ^ ((i + 1) * (j + 1)))
      (PowerSeries.mk fun n ↦ (#(S n) : R)) := by
  convert Nat.Partition.hasProd_genFun (fun i c ↦ if P i c then (1 : R) else 0) using 1
  ext n
  simp only [Nat.Partition.coeff_genFun, PowerSeries.coeff_mk, Finsupp.prod,
    Multiset.toFinsupp_support]
  have hprod : ∀ lam : n.Partition,
      (∏ m ∈ lam.parts.toFinset, if P m (lam.parts.toFinsupp m) then (1 : R) else 0) =
        if lam ∈ S n then 1 else 0 := fun lam ↦ by
    rw [Finset.prod_boole]
    have hiff : (∀ m ∈ lam.parts.toFinset, P m (lam.parts.toFinsupp m)) ↔ lam ∈ S n := by
      rw [hS]
      exact ⟨fun h m hm ↦ by simpa using h m (Multiset.mem_toFinset.mpr hm),
        fun h m hm ↦ by simpa using h m (Multiset.mem_toFinset.mp hm)⟩
    by_cases h : lam ∈ S n
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd (hiff.mpr h) hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd (hiff.mp hc) h,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
  simp_rw [hprod, Finset.sum_boole]
  simp

/-- `HasProd` infinite-product representation of the generating series for `bCount n p k`. -/
theorem hasProd_powerSeriesMk_bCount (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R]
    (p : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    HasProd (fun i : ℕ ↦
        if ¬ p ∣ i + 1 then ∑ j ∈ Finset.range k, (X : R⟦X⟧) ^ ((i + 1) * j) else 1)
      (PowerSeries.mk fun n ↦ (bCount n p k : R)) := by
  simp_rw [bCount_def]
  convert hasProd_genFun_of_finset (R := R) (fun i c ↦ ¬ p ∣ i ∧ c < k) (fun n ↦ BSet n p k)
    (fun _ _ ↦ by rw [mem_BSet]; exact ⟨fun ⟨h1, h2⟩ m hm ↦ ⟨h1 m hm, h2 m hm⟩,
      fun h ↦ ⟨fun m hm ↦ (h m hm).1, fun m hm ↦ (h m hm).2⟩⟩) using 1
  ext1 i; by_cases hdiv : p ∣ i + 1
  · simp [hdiv]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdiv h]
    exact (one_add_tsum_ite_eq_sum i (fun c ↦ ¬ p ∣ i + 1 ∧ c < k)
      (Finset.mem_range.mpr hk) fun j ↦ by simp [hdiv]).symm

/-- Infinite-product formula for `∑ b(n, p, k) X^n` in `R⟦X⟧`. -/
theorem powerSeriesMk_bCount_eq_tprod (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R]
    (p : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (PowerSeries.mk fun n ↦ (bCount n p k : R)) =
      ∏' i : ℕ, if ¬ p ∣ i + 1 then ∑ j ∈ Finset.range k, (X : R⟦X⟧) ^ ((i + 1) * j) else 1 :=
  (hasProd_powerSeriesMk_bCount R p hk).tprod_eq.symm

/-- `HasProd` infinite-product representation of the generating series for `cCount n k p`. -/
theorem hasProd_powerSeriesMk_cCount (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R]
    (k : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    HasProd (fun i : ℕ ↦
        if ¬ k ∣ i + 1 then ∑ j ∈ Finset.range p, (X : R⟦X⟧) ^ ((i + 1) * j) else 1)
      (PowerSeries.mk fun n ↦ (cCount n k p : R)) := by
  simp_rw [cCount_eq_bCount]; exact hasProd_powerSeriesMk_bCount R k hp

/-- Infinite-product formula for `∑ c(n, k, p) X^n` in `R⟦X⟧`. -/
theorem powerSeriesMk_cCount_eq_tprod (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R]
    (k : ℕ) {p : ℕ} (hp : 1 ≤ p) : (PowerSeries.mk fun n ↦ (cCount n k p : R)) =
      ∏' i : ℕ, if ¬ k ∣ i + 1 then ∑ j ∈ Finset.range p, (X : R⟦X⟧) ^ ((i + 1) * j) else 1 :=
  (hasProd_powerSeriesMk_cCount R k hp).tprod_eq.symm

/-- `HasProd` infinite-product representation of the generating series for `rCount n k`. -/
theorem hasProd_powerSeriesMk_rCount (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R]
    {k : ℕ} (hk : 1 ≤ k) :
    HasProd (fun i : ℕ ↦ ∑ j ∈ Finset.range k, (X : R⟦X⟧) ^ ((i + 1) * j))
      (PowerSeries.mk fun n ↦ (rCount n k : R)) := by
  simpa [rCount_def, RSet_def] using Nat.Partition.hasProd_powerSeriesMk_card_countRestricted R hk

/-- Infinite-product formula for `∑ r(n, k) X^n` in `R⟦X⟧`. -/
theorem powerSeriesMk_rCount_eq_tprod (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R]
    {k : ℕ} (hk : 1 ≤ k) :
    (PowerSeries.mk fun n ↦ (rCount n k : R)) =
      ∏' i : ℕ, ∑ j ∈ Finset.range k, (X : R⟦X⟧) ^ ((i + 1) * j) :=
  (hasProd_powerSeriesMk_rCount R hk).tprod_eq.symm

/-- `HasProd` infinite-product representation of the generating series for `dCount n`. -/
theorem hasProd_powerSeriesMk_dCount (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R] :
    HasProd (fun i : ℕ ↦ 1 + (X : R⟦X⟧) ^ (i + 1)) (PowerSeries.mk fun n ↦ (dCount n : R)) := by
  convert hasProd_powerSeriesMk_rCount R (k := 2) (by omega) using 1
  · ext1 i; simp [Finset.sum_range_succ]
  · ext n; simp

/-- Infinite-product formula `∑ d(n) X^n = ∏' i, (1 + X ^ (i + 1))` in `R⟦X⟧`. -/
theorem powerSeriesMk_dCount_eq_tprod (R : Type*) [CommSemiring R] [TopologicalSpace R]
    [T2Space R] :
    (PowerSeries.mk fun n ↦ (dCount n : R)) = ∏' i : ℕ, (1 + (X : R⟦X⟧) ^ (i + 1)) :=
  (hasProd_powerSeriesMk_dCount R).tprod_eq.symm

/-- `HasProd` infinite-product representation of the generating series for `fCount n p t`. -/
theorem hasProd_powerSeriesMk_fCount (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R]
    {p t : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t) :
    HasProd (fun i : ℕ ↦
        if p ∣ i + 1 then ∑ k ∈ Finset.range p, (X : R⟦X⟧) ^ ((i + 1) * k * t)
        else ∑ j ∈ Finset.range (p * t), (X : R⟦X⟧) ^ ((i + 1) * j))
      (PowerSeries.mk fun n ↦ (fCount n p t : R)) := by
  simp_rw [fCount_def]
  have hF (n : ℕ) (lam : n.Partition) : lam ∈ FSet n p t ↔ ∀ m ∈ lam.parts,
      if p ∣ m then ∃ k < p, lam.parts.count m = k * t else lam.parts.count m < p * t := by
    rw [mem_FSet]; refine forall₂_congr fun m hm ↦ ?_; split_ifs with hd
    · refine ⟨fun h ↦ let ⟨j, _, hj, hc⟩ := h.1 hd; ⟨j, by omega, hc⟩, fun ⟨j, hj, hc⟩ ↦
        ⟨fun _ ↦ ⟨j, Nat.pos_of_ne_zero fun hj0 ↦ by
          have hpos := Multiset.count_pos.mpr hm
          subst hj0; rw [zero_mul] at hc; omega, by omega, hc⟩,
          fun hnd ↦ absurd hd hnd⟩⟩
    · exact ⟨fun h ↦ h.2 hd, fun h ↦ ⟨fun hd' ↦ absurd hd' hd, fun _ ↦ h⟩⟩
  convert hasProd_genFun_of_finset (R := R)
    (fun i c ↦ if p ∣ i then ∃ k < p, c = k * t else c < p * t) (fun n ↦ FSet n p t) hF using 1
  ext1 i; by_cases hdiv : p ∣ i + 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdiv h]
    have hinj : Function.Injective (· * t) := fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right ht h
    have hsum : ∑ k ∈ Finset.range p, (X : R⟦X⟧) ^ ((i + 1) * k * t) =
        ∑ j ∈ (Finset.range p).image (· * t), (X : R⟦X⟧) ^ ((i + 1) * j) := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc]
    rw [hsum]
    exact (one_add_tsum_ite_eq_sum i
      (fun c ↦ if p ∣ i + 1 then ∃ k < p, c = k * t else c < p * t)
      (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), zero_mul t⟩) fun j ↦ by
        simp only [hdiv, ↓reduceIte, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h.symm⟩, fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h.symm⟩⟩).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdiv]
    exact (one_add_tsum_ite_eq_sum i
      (fun c ↦ if p ∣ i + 1 then ∃ k < p, c = k * t else c < p * t)
      (Finset.mem_range.mpr (Nat.mul_pos (by omega) ht))
      fun j ↦ by simp [hdiv]).symm

/-- Infinite-product formula for `∑ f(n, p, t) X^n` in `R⟦X⟧`. -/
theorem powerSeriesMk_fCount_eq_tprod (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R]
    {p t : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t) :
    (PowerSeries.mk fun n ↦ (fCount n p t : R)) =
      ∏' i : ℕ, if p ∣ i + 1 then ∑ k ∈ Finset.range p, (X : R⟦X⟧) ^ ((i + 1) * k * t)
        else ∑ j ∈ Finset.range (p * t), (X : R⟦X⟧) ^ ((i + 1) * j) :=
  (hasProd_powerSeriesMk_fCount R hp ht).tprod_eq.symm

/-- `HasProd` infinite-product representation of `∑ (f_e(n, t) - f_o(n, t)) X^n`. -/
theorem hasProd_powerSeriesMk_fEven_sub_fOdd (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {t : ℕ} (ht : 1 ≤ t) :
    HasProd (fun i : ℕ ↦
        if 2 ∣ i + 1 then 1 - (X : R⟦X⟧) ^ ((i + 1) * t)
        else ∑ j ∈ Finset.range (2 * t), (X : R⟦X⟧) ^ ((i + 1) * j))
      (PowerSeries.mk fun n ↦ (fEven n t : R) - (fOdd n t : R)) := by
  let f : ℕ → ℕ → R := fun i c ↦
    if 2 ∣ i then (if c = t then -1 else 0) else (if c < 2 * t then 1 else 0)
  convert Nat.Partition.hasProd_genFun f using 1
  · ext1 i; by_cases hdiv : 2 ∣ i + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdiv h, sub_eq_add_neg]; congr 1
      rw [tsum_eq_single (t - 1) fun b hb ↦ by
        have hne : b + 1 ≠ t := by omega
        simp [f, hdiv, hne]]
      have ht1 : t - 1 + 1 = t := Nat.sub_add_cancel ht
      simp only [f, hdiv, ht1, ↓reduceIte, neg_smul, one_smul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdiv]
      have hterm : (fun j : ℕ ↦ f (i + 1) (j + 1) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
          fun j : ℕ ↦ (if j + 1 < 2 * t then (1 : R) else 0) •
            (X : R⟦X⟧) ^ ((i + 1) * (j + 1)) := by
        ext1 j; simp [f, hdiv]
      rw [hterm]
      exact (one_add_tsum_ite_eq_sum i (· < 2 * t)
        (Finset.mem_range.mpr (Nat.mul_pos (by omega) ht)) fun _ ↦ Finset.mem_range.symm).symm
  · ext n
    simp only [Nat.Partition.coeff_genFun, PowerSeries.coeff_mk,
      ← sum_neg_one_pow_numDistinctEvenParts, Finsupp.prod, Multiset.toFinsupp_support,
      Multiset.toFinsupp_apply]
    have hprod : ∀ lam : n.Partition, (∏ m ∈ lam.parts.toFinset, f m (lam.parts.count m)) =
        if lam ∈ FSet n 2 t then (-1 : R) ^ numDistinctEvenParts lam else 0 := fun lam ↦ by
      by_cases hmem : lam ∈ FSet n 2 t
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, numDistinctEvenParts_def]
        have hmem' := mem_FSet.mp hmem
        have hcongr : (∏ m ∈ lam.parts.toFinset, f m (lam.parts.count m)) =
            ∏ m ∈ lam.parts.toFinset, if Even m then (-1 : R) else 1 := by
          refine Finset.prod_congr rfl fun m hm ↦ ?_
          obtain ⟨h1, h2⟩ := hmem' m (Multiset.mem_toFinset.mp hm)
          by_cases he : Even m
          · have hd : 2 ∣ m := even_iff_two_dvd.mp he
            obtain ⟨j, _, _, hc⟩ := h1 hd
            have hj1 : j = 1 := by omega
            simp [f, he, hd, hc, hj1]
          · have hnd : ¬ 2 ∣ m := fun h ↦ he (even_iff_two_dvd.mpr h)
            simp [f, he, hnd, h2 hnd]
        rw [hcongr, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
        have ⟨m, hm, hnot⟩ : ∃ m ∈ lam.parts, ¬ ((2 ∣ m → ∃ j, 1 ≤ j ∧ j ≤ 2 - 1 ∧
            lam.parts.count m = j * t) ∧ (¬ 2 ∣ m → lam.parts.count m < 2 * t)) := by
          rw [mem_FSet] at hmem
          by_contra! hall
          exact hmem hall
        refine Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hm) ?_
        by_cases hd : 2 ∣ m
        · have hne : lam.parts.count m ≠ t := fun hc ↦ hnot
            ⟨fun _ ↦ ⟨1, le_rfl, le_rfl, by simpa using hc⟩, fun hnd ↦ absurd hd hnd⟩
          simp [f, hd, hne]
        · have hle : ¬ lam.parts.count m < 2 * t := fun hlt ↦ hnot
            ⟨fun hd' ↦ absurd hd' hd, fun _ ↦ hlt⟩
          simp [f, hd, hle]
    simp_rw [hprod, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Infinite-product formula for `∑ (f_e(n, t) - f_o(n, t)) X^n` in `R⟦X⟧`. -/
theorem powerSeriesMk_fEven_sub_fOdd_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {t : ℕ} (ht : 1 ≤ t) :
    (PowerSeries.mk fun n ↦ (fEven n t : R) - (fOdd n t : R)) =
      ∏' i : ℕ, if 2 ∣ i + 1 then 1 - (X : R⟦X⟧) ^ ((i + 1) * t)
        else ∑ j ∈ Finset.range (2 * t), (X : R⟦X⟧) ^ ((i + 1) * j) :=
  (hasProd_powerSeriesMk_fEven_sub_fOdd R ht).tprod_eq.symm

/-- `HasProd` infinite-product representation of `∑ distinctCongrCount n μ γ * X^n` for `μ ≥ 1`. -/
theorem hasProd_powerSeriesMk_distinctCongrCount (R : Type*) [CommSemiring R] [TopologicalSpace R]
    [T2Space R] {μ : ℕ} (hμ : 1 ≤ μ) (γ : ℕ) :
    HasProd (fun k : ℕ ↦ 1 + (X : R⟦X⟧) ^ (μ * k + γ + 1))
      (PowerSeries.mk fun n ↦ (distinctCongrCount n μ γ : R)) := by
  classical
  simp_rw [distinctCongrCount_def]
  have hmem (n : ℕ) (lam : n.Partition) : lam ∈ DistinctCongrSet n μ γ ↔
      ∀ m ∈ lam.parts, (∃ k : ℕ, m = μ * k + γ + 1) ∧ lam.parts.count m = 1 := by
    rw [mem_distinctCongrSet_iff_exists, Multiset.nodup_iff_count_le_one]
    refine ⟨fun ⟨hnod, hex⟩ m hm ↦ ⟨hex m hm,
      le_antisymm (hnod m) (Multiset.count_pos.mpr hm)⟩,
      fun h ↦ ⟨fun m ↦ ?_, fun m hm ↦ (h m hm).1⟩⟩
    by_cases hm : m ∈ lam.parts
    · exact (h m hm).2.le
    · simp [Multiset.count_eq_zero.mpr hm]
  have hgen := hasProd_genFun_of_finset (R := R)
    (fun m c ↦ (∃ k : ℕ, m = μ * k + γ + 1) ∧ c = 1) (fun n ↦ DistinctCongrSet n μ γ) hmem
  let g : ℕ → R⟦X⟧ := fun i ↦
    if ∃ k : ℕ, i + 1 = μ * k + γ + 1 then 1 + (X : R⟦X⟧) ^ (i + 1) else 1
  have hg : HasProd g (PowerSeries.mk fun n ↦ (#(DistinctCongrSet n μ γ) : R)) := by
    refine hgen.congr_fun fun i ↦ ?_
    dsimp [g]; split_ifs with hex
    · rw [tsum_eq_single 0 fun b hb ↦ by simp [hb]]
      have hex' : ∃ k : ℕ, i = μ * k + γ := let ⟨k, hk⟩ := hex; ⟨k, by omega⟩
      simp [hex']
    · have hex' : ¬ ∃ k : ℕ, i = μ * k + γ := fun ⟨k, hk⟩ ↦ hex ⟨k, by omega⟩
      rw [tsum_eq_single 0 fun b _ ↦ by simp [hex']]; simp [hex']
  let e : ℕ → ℕ := fun k ↦ μ * k + γ
  have hinj : Function.Injective e := fun k₁ k₂ h ↦ by
    have h' : μ * k₁ = μ * k₂ := by dsimp [e] at h; omega
    exact Nat.eq_of_mul_eq_mul_left hμ h'
  have hcomp : g ∘ e = fun k : ℕ ↦ 1 + (X : R⟦X⟧) ^ (μ * k + γ + 1) := by
    ext1 k; simp only [Function.comp_apply, g, e]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, rfl⟩ h
  rw [← hcomp]
  exact (hinj.hasProd_iff fun i hi ↦ ite_eq_right_iff.mpr fun ⟨k, hk⟩ ↦
    absurd ⟨k, by dsimp [e]; omega⟩ hi).mpr hg

/-- Infinite-product formula `∑ distinctCongrCount n μ γ * X^n = ∏' k, (1 + X ^ (μ * k + γ + 1))`
in `R⟦X⟧`. -/
theorem powerSeriesMk_distinctCongrCount_eq_tprod (R : Type*) [CommSemiring R] [TopologicalSpace R]
    [T2Space R] {μ : ℕ} (hμ : 1 ≤ μ) (γ : ℕ) :
    (PowerSeries.mk fun n ↦ (distinctCongrCount n μ γ : R)) =
      ∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (μ * k + γ + 1)) :=
  (hasProd_powerSeriesMk_distinctCongrCount R hμ γ).tprod_eq.symm

private theorem powerSeriesMk_restricted_not_mul_tprod (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] [IsTopologicalRing R] (q : ℕ → Prop) [DecidablePred q] :
    (PowerSeries.mk fun n ↦ (#(Nat.Partition.restricted n fun m ↦ ¬ q m) : R)) *
        (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (k + 1))) =
      ∏' k : ℕ, if q (k + 1) then 1 - (X : R⟦X⟧) ^ (k + 1) else 1 := by
  rw [powerSeriesMk_card_restricted_mul_tprod_one_sub R (fun m ↦ ¬ q m)]
  exact tprod_congr fun k ↦ by by_cases hk : q (k + 1) <;> simp [hk]

/-- Product identity for the modulo-9 restricted partition generating series `∑ c(n, i) X^n`. -/
theorem powerSeriesMk_cModNine_mul_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] (i : ℕ) :
    (PowerSeries.mk fun n ↦ (cModNine n i : R)) * (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (k + 1))) =
      ∏' k : ℕ,
        if (k + 1 : ZMod 9) = 0 ∨ (k + 1 : ZMod 9) = (i : ZMod 9) ∨
            (k + 1 : ZMod 9) = -(i : ZMod 9)
        then 1 - (X : R⟦X⟧) ^ (k + 1) else 1 := by
  let q : ℕ → Prop := fun m ↦
    (m : ZMod 9) = 0 ∨ (m : ZMod 9) = (i : ZMod 9) ∨ (m : ZMod 9) = -(i : ZMod 9)
  have h := powerSeriesMk_restricted_not_mul_tprod R q
  have hmk : (PowerSeries.mk fun n ↦ (#(Nat.Partition.restricted n fun m ↦ ¬ q m) : R)) =
      PowerSeries.mk fun n ↦ (cModNine n i : R) := by
    ext n; simp only [PowerSeries.coeff_mk, cModNine_def, CModNineSet_def, q, not_or]
  rw [hmk] at h; rw [h]; exact tprod_congr fun k ↦ by dsimp [q]; push_cast; rfl

/-- Product identity for the even-order modulo-16 restricted partition generating series. -/
theorem powerSeriesMk_cModSixteenEven_mul_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] :
    (PowerSeries.mk fun n ↦ (cModSixteenEven n : R)) * (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (k + 1))) =
      ∏' k : ℕ,
        if ((k + 1 : ℕ) : ZMod 16) ∈ ({0, 1, -1, 6, -6, 7, -7, 8} : Finset (ZMod 16))
        then 1 - (X : R⟦X⟧) ^ (k + 1) else 1 := by
  simpa [cModSixteenEven_def, CModSixteenEvenSet_def] using
    powerSeriesMk_restricted_not_mul_tprod R fun m ↦
      (m : ZMod 16) ∈ ({0, 1, -1, 6, -6, 7, -7, 8} : Finset (ZMod 16))

/-- Product identity for the odd-order modulo-16 restricted partition generating series. -/
theorem powerSeriesMk_cModSixteenOdd_mul_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] :
    (PowerSeries.mk fun n ↦ (cModSixteenOdd n : R)) * (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (k + 1))) =
      ∏' k : ℕ,
        if ((k + 1 : ℕ) : ZMod 16) ∈ ({0, 2, -2, 3, -3, 5, -5, 8} : Finset (ZMod 16))
        then 1 - (X : R⟦X⟧) ^ (k + 1) else 1 := by
  simpa [cModSixteenOdd_def, CModSixteenOddSet_def] using
    powerSeriesMk_restricted_not_mul_tprod R fun m ↦
      (m : ZMod 16) ∈ ({0, 2, -2, 3, -3, 5, -5, 8} : Finset (ZMod 16))

/-! ### Glaisher Reciprocity, Bijection $\phi_{k, p}$, and the $(3, 2)$ Specialization -/

private theorem expand_eq_of_eq {R : Type*} [CommRing R] {a b : ℕ} (hab : a = b)
    (ha : a ≠ 0) (hb : b ≠ 0) (f : R⟦X⟧) :
    PowerSeries.expand a ha f = PowerSeries.expand b hb f := by
  subst hab; rfl

private theorem hasProd_ite_dvd_one_sub_X_pow (R : Type*) [CommRing R] [TopologicalSpace R]
    {p : ℕ} (hp : 1 ≤ p) (s : ℕ) (hs : s ≠ 0) :
    HasProd (fun i : ℕ ↦ if p ∣ i + 1 then 1 - (X : R⟦X⟧) ^ (s * (i + 1)) else 1)
      (PowerSeries.expand (s * p) (mul_ne_zero hs (by omega))
        (PowerSeries.pentagonalSeries R)) := by
  let g : ℕ → R⟦X⟧ := fun i ↦ if p ∣ i + 1 then 1 - (X : R⟦X⟧) ^ (s * (i + 1)) else 1
  let e : ℕ → ℕ := fun m ↦ p * m + (p - 1)
  have hinj : Function.Injective e := fun m₁ m₂ h ↦ by
    have h' : p * m₁ = p * m₂ := by dsimp [e] at h; omega
    exact Nat.eq_of_mul_eq_mul_left hp h'
  have hpe : ∀ m : ℕ, e m + 1 = p * (m + 1) := fun m ↦ by
    dsimp [e]
    rcases p with _ | p'
    · omega
    · change (p' + 1) * m + p' + 1 = (p' + 1) * (m + 1)
      ring
  have hcomp : g ∘ e = fun m : ℕ ↦ 1 - (X : R⟦X⟧) ^ (s * p * (m + 1)) := by
    ext1 m; simp only [Function.comp_apply, g, hpe, dvd_mul_right, ↓reduceIte, mul_assoc]
  have h1sub : HasProd (fun m : ℕ ↦ 1 - (X : R⟦X⟧) ^ (m + 1)) (PowerSeries.pentagonalSeries R) :=
    PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R
  have hbase : HasProd (fun m : ℕ ↦ 1 - (X : R⟦X⟧) ^ (s * p * (m + 1)))
      (PowerSeries.expand (s * p) (mul_ne_zero hs (by omega))
        (PowerSeries.pentagonalSeries R)) := by
    have hexp := PowerSeries.hasProd_expand_comp h1sub (s * p) (mul_ne_zero hs (by omega))
    refine hexp.congr_fun fun m ↦ ?_
    rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
  rw [← hcomp] at hbase
  refine (hinj.hasProd_iff fun i hi ↦ ?_).mp hbase
  split_ifs with hd
  · obtain ⟨m, hm⟩ := hd
    rcases m with _ | m'
    · omega
    · exfalso
      refine hi ⟨m', ?_⟩
      dsimp [e]
      rcases p with _ | p'
      · omega
      · change (p' + 1) * m' + p' = i
        linarith
  · rfl

/-- Pentagonal Euler-product clearing identity `(∑ b(n,p,k) X^n) * (X;X)_∞ * (X^{pk};X^{pk})_∞
= (X^k;X^k)_∞ * (X^p;X^p)_∞` over any commutative ring `R`. -/
theorem powerSeriesMk_bCount_mul_pentagonal (R : Type*) [CommRing R] {p k : ℕ}
    (hp : 1 ≤ p) (hk : 1 ≤ k) :
    (PowerSeries.mk fun n ↦ (bCount n p k : R)) * PowerSeries.pentagonalSeries R *
        PowerSeries.expand (p * k) (mul_ne_zero (by omega) (by omega))
          (PowerSeries.pentagonalSeries R) =
      PowerSeries.expand k (by omega) (PowerSeries.pentagonalSeries R) *
        PowerSeries.expand p (by omega) (PowerSeries.pentagonalSeries R) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have h1 := hasProd_powerSeriesMk_bCount R p hk
  have h2 : HasProd (fun i : ℕ ↦ 1 - (X : R⟦X⟧) ^ (i + 1)) (PowerSeries.pentagonalSeries R) := by
    simpa [← (PowerSeries.expand_pentagonalSeries_eq_tprod (R := R) one_ne_zero)] using
      PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R
  have h3 : HasProd (fun i : ℕ ↦ if p ∣ i + 1 then 1 - (X : R⟦X⟧) ^ (k * (i + 1)) else 1)
      (PowerSeries.expand (p * k) (mul_ne_zero (by omega) (by omega))
        (PowerSeries.pentagonalSeries R)) := by
    rw [expand_eq_of_eq (mul_comm p k)]
    exact hasProd_ite_dvd_one_sub_X_pow R hp k (by omega)
  have hlhs := (h1.mul h2).mul h3
  have h4 : HasProd (fun i : ℕ ↦ 1 - (X : R⟦X⟧) ^ (k * (i + 1)))
      (PowerSeries.expand k (by omega) (PowerSeries.pentagonalSeries R)) := by
    simpa using hasProd_ite_dvd_one_sub_X_pow R le_rfl k (by omega)
  have h5 : HasProd (fun i : ℕ ↦ if p ∣ i + 1 then 1 - (X : R⟦X⟧) ^ (i + 1) else 1)
      (PowerSeries.expand p (by omega) (PowerSeries.pentagonalSeries R)) := by
    simpa using hasProd_ite_dvd_one_sub_X_pow R hp 1 one_ne_zero
  have hrhs := h4.mul h5
  refine (hlhs.congr_fun fun i ↦ ?_).unique hrhs
  by_cases hd : p ∣ i + 1
  · simp [hd, mul_comm (1 - (X : R⟦X⟧) ^ (i + 1))]
  · simp only [hd, not_false_eq_true, ↓reduceIte, mul_one]
    simp_rw [pow_mul, geom_sum_mul_neg, ← pow_mul, mul_comm (i + 1) k]

/-- For `p, k ≥ 2`, the number `b(n, p, k)` of `p`-regular partitions of `n` with part
multiplicities `< k` equals `c(n, k, p)`, the number of `k`-regular partitions of `n` with part
multiplicities `< p`. -/
theorem bCount_eq_cCount (n : ℕ) {p k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k) :
    bCount n p k = cCount n k p := by
  rw [cCount_eq_bCount]
  have hpk := powerSeriesMk_bCount_mul_pentagonal ℤ (p := p) (k := k) (by omega) (by omega)
  have hkp := powerSeriesMk_bCount_mul_pentagonal ℤ (p := k) (k := p) (by omega) (by omega)
  have hexp_eq : PowerSeries.expand (p * k) (mul_ne_zero (by omega) (by omega))
        (PowerSeries.pentagonalSeries ℤ) =
      PowerSeries.expand (k * p) (mul_ne_zero (by omega) (by omega))
        (PowerSeries.pentagonalSeries ℤ) :=
    expand_eq_of_eq (mul_comm p k) _ _ _
  have hmul : (PowerSeries.mk fun m ↦ (bCount m p k : ℤ)) * PowerSeries.pentagonalSeries ℤ *
        PowerSeries.expand (p * k) (mul_ne_zero (by omega) (by omega))
          (PowerSeries.pentagonalSeries ℤ) =
      (PowerSeries.mk fun m ↦ (bCount m k p : ℤ)) * PowerSeries.pentagonalSeries ℤ *
        PowerSeries.expand (p * k) (mul_ne_zero (by omega) (by omega))
          (PowerSeries.pentagonalSeries ℤ) := by
    rw [hpk, mul_comm (PowerSeries.expand k _ _), ← hkp, hexp_eq]
  have h1 := (PowerSeries.isUnit_expand_pentagonalSeries (R := ℤ) (m := p * k)
    (mul_ne_zero (by omega) (by omega))).mul_right_cancel hmul
  have h2 := (PowerSeries.isUnit_pentagonalSeries (R := ℤ)).mul_right_cancel h1
  exact Int.ofNat.inj (by simpa using PowerSeries.ext_iff.mp h2 n)

/-- Cardinality equality `#(BSet n p k) = #(CSet n k p)` for `p, k ≥ 2`. -/
theorem card_BSet_eq_card_CSet (n : ℕ) {p k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k) :
    #(BSet n p k) = #(CSet n k p) := by
  rw [← bCount_def, ← cCount_def]; exact bCount_eq_cCount n hp hk

/-- Canonical Glaisher-type bijection `φ_{k, p} : BSet n p k ≃ CSet n k p` for `p, k ≥ 2`. -/
noncomputable def phiEquiv (n : ℕ) {p k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k) :
    BSet n p k ≃ CSet n k p :=
  Finset.equivOfCardEq (card_BSet_eq_card_CSet n hp hk)

theorem coe_phiEquiv_mem (n : ℕ) {p k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k)
    (x : BSet n p k) : (phiEquiv n hp hk x : n.Partition) ∈ CSet n k p := (phiEquiv n hp hk x).2

theorem coe_phiEquiv_symm_mem (n : ℕ) {p k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k)
    (y : CSet n k p) : ((phiEquiv n hp hk).symm y : n.Partition) ∈ BSet n p k :=
  ((phiEquiv n hp hk).symm y).2

/-- The number of `3`-regular partitions of `n` into distinct parts equals `c(n, 2, 3)`. -/
theorem bCount_three_two_eq_cCount_two_three (n : ℕ) : bCount n 3 2 = cCount n 2 3 :=
  bCount_eq_cCount n (by omega) (by omega)

/-- The number of partitions of `n` into distinct parts not divisible by `3` equals the number of
partitions of `n` into odd parts occurring at most twice (`< 3` times). -/
theorem card_distincts_not_dvd_three_eq_odds_count_lt_three (n : ℕ) :
    #(Nat.Partition.restricted n (¬ 3 ∣ ·) ∩ Nat.Partition.distincts n) =
      #(Nat.Partition.odds n ∩ Nat.Partition.countRestricted n 3) := by
  rw [← bCount_three_two_def, bCount_three_two_eq_cCount_two_three, cCount_def, CSet_def]
  congr 2; ext lam; simp [Nat.Partition.odds, Nat.Partition.restricted, even_iff_two_dvd]

/-! ### Classical $q$-Series Identities (Formal and Analytic) -/

/-- Finite Cauchy $q$-binomial expansion of `∏_{i=0}^{N-1} (1 + t q^i)`. -/
theorem prod_one_add_mul_pow_eq_sum_qBinom {R : Type*} [CommRing R] (t q : R) (N : ℕ) :
    ∏ i ∈ Finset.range N, (1 + t * q ^ i) =
      ∑ n ∈ Finset.range (N + 1), t ^ n * q ^ (n * (n - 1) / 2) * QAnalogue.qBinom q N n := by
  rw [QAnalogue.prod_one_add_mul_pow q t N]; exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Formal `HasSum` form of Euler's distinct-parts $q$-series identity in `R⟦X⟧`. -/
theorem hasSum_euler_distinct_series {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (t : R⟦X⟧) {q : R⟦X⟧} (hq : PowerSeries.constantCoeff q = 0) :
    HasSum (fun n : ℕ ↦ t ^ n * q ^ (n * (n - 1) / 2) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer q q n) 1)
      (∏' n : ℕ, (1 + t * q ^ n)) := by
  simpa only [QAnalogue.qPochhammer_self_eq_prod_range] using
    PowerSeries.hasSum_euler_qExp_base t hq

/-- Formal `tsum` form of Euler's distinct-parts $q$-series identity in `R⟦X⟧`. -/
theorem tsum_euler_distinct_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (t : R⟦X⟧) {q : R⟦X⟧} (hq : PowerSeries.constantCoeff q = 0) :
    (∑' n : ℕ, t ^ n * q ^ (n * (n - 1) / 2) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer q q n) 1) =
      ∏' n : ℕ, (1 + t * q ^ n) := (hasSum_euler_distinct_series t hq).tsum_eq

/-- Analytic `HasSum` form of Euler's distinct-parts $q$-series identity for `‖q‖ < 1`. -/
theorem hasSum_euler_distinct_analytic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (t : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ t ^ n * q ^ (n * (n - 1) / 2) / TauCeti.qPochhammer q q n)
      (TauCeti.qPochhammerInf (-t) q) := by
  refine (QCalculus.hasSum_euler_qPochhammerInf hq (-t)).congr_fun fun n ↦ ?_
  rw [Nat.choose_two_right]
  have hsign : (-1 : 𝕜) ^ n * (-t) ^ n = t ^ n := by rw [← mul_pow, neg_one_mul, neg_neg]
  calc t ^ n * q ^ (n * (n - 1) / 2) / TauCeti.qPochhammer q q n
      = ((-1 : 𝕜) ^ n * (-t) ^ n) * q ^ (n * (n - 1) / 2) / TauCeti.qPochhammer q q n := by
          rw [hsign]
    _ = (-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2) * (-t) ^ n / TauCeti.qPochhammer q q n := by ring

/-- Analytic `tsum` form of Euler's distinct-parts $q$-series identity in terms of `(-t; q)_∞`. -/
theorem tsum_euler_distinct_eq_qPochhammerInf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (t : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, t ^ n * q ^ (n * (n - 1) / 2) / TauCeti.qPochhammer q q n) =
      TauCeti.qPochhammerInf (-t) q := (hasSum_euler_distinct_analytic t hq).tsum_eq

/-- Analytic `tsum = tprod` form of Euler's distinct-parts $q$-series identity for `‖q‖ < 1`. -/
theorem tsum_euler_distinct_analytic_eq_tprod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (t : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, t ^ n * q ^ (n * (n - 1) / 2) / TauCeti.qPochhammer q q n) =
      ∏' n : ℕ, (1 + t * q ^ n) := by
  rw [tsum_euler_distinct_eq_qPochhammerInf t hq, QSeries.qPochhammerInf_eq_tprod (-t) hq]
  exact tprod_congr fun n ↦ by ring

/-- Formal Jacobi triple product identity in `R⟦X⟧`. -/
theorem jacobi_triple_product_powerSeries {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {a b : R⟦X⟧} (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0) :
    (∏' n : ℕ, (1 - (a * b) ^ (n + 1))) * (∏' n : ℕ, (1 + a * (a * b) ^ n)) *
        (∏' n : ℕ, (1 + b * (a * b) ^ n)) =
      ∑' k : ℤ, QAnalogue.jacobiTerm a b k := PowerSeries.jacobi_triple_product ha hb

/-- Analytic Jacobi triple product identity
`∑_{n ∈ ℤ} w^n q^{n(n+1)/2} = (q;q)_∞ (-wq;q)_∞ (-w⁻¹;q)_∞` for `‖q‖ < 1` and `w ≠ 0`. -/
theorem tsum_jacobi_triple_product_analytic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q w : 𝕜} (hq : ‖q‖ < 1) (hw : w ≠ 0) :
    (∑' n : ℤ, w ^ n * q ^ (n * (n + 1) / 2)) =
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-w * q) q *
        TauCeti.qPochhammerInf (-w⁻¹) q := by
  have h := QCalculus.tsum_jacobi_triple_product_pos hq (inv_ne_zero hw)
  rw [← (Equiv.neg ℤ).tsum_eq]
  have hterm : (fun n : ℤ ↦ w ^ (-n) * q ^ (-n * (-n + 1) / 2)) =
      fun n : ℤ ↦ q ^ (n * (n - 1) / 2) * (w⁻¹) ^ n := by
    ext1 n; rw [show -n * (-n + 1) = n * (n - 1) by ring, zpow_neg, inv_zpow, mul_comm]
  simp only [Equiv.neg_apply]
  rw [hterm, h, show -q / w⁻¹ = -w * q by rw [div_inv_eq_mul]; ring, mul_right_comm]

/-- Formal Euler pentagonal number identity in `R⟦X⟧`. -/
theorem pentagonal_number_powerSeries (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∑' k : ℤ, (Int.negOnePow k : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal k) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1)) := by
  rw [← PowerSeries.WithPiTopology.pentagonalSeries_eq_tsum]
  simpa using PowerSeries.expand_pentagonalSeries_eq_tprod (R := R) one_ne_zero

/-- Analytic Euler pentagonal number identity
`∑_{n ∈ ℤ} (-1)^n q^{n(3n-1)/2} = ∏_{n ≥ 1} (1 - q^n)` for `‖q‖ < 1`. -/
theorem tsum_pentagonal_analytic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ (n * (3 * n - 1) / 2)) = ∏' n : ℕ, (1 - q ^ (n + 1)) := by
  rw [QCalculus.tsum_pentagonal_eq_qPochhammerInf hq, QSeries.qPochhammerInf_self_eq_tprod hq]

/-- Product form of Gauss's square-series identity `(X; X)_∞ = (-X; X)_∞ * φ(-X)` in `R⟦X⟧`. -/
theorem tprod_one_sub_eq_tprod_one_add_mul_rescale_ramanujanPhi (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) =
      (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) *
        PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R) := by
  rw [PowerSeries.rescale_neg_one_ramanujanPhi_eq_tprod]
  calc (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1)))
      = PowerSeries.pentagonalSeries R := by
        simpa using (PowerSeries.expand_pentagonalSeries_eq_tprod (R := R) one_ne_zero).symm
    _ = 1 * ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R)) := by
        rw [one_mul, PowerSeries.tprod_one_sub_odd_mul_expand_two]
    _ = ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1)))) *
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R)) := by
        rw [PowerSeries.tprod_one_add_succ_mul_tprod_one_sub_odd]
    _ = (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) *
          ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 *
            PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R)) := by ring

/-- Quotient-product form of Gauss's square-series identity
`∏' n, (1 - X^(n+1)) * (1 + X^(n+1))⁻¹ = φ(-X)` in `R⟦X⟧`. -/
theorem tprod_one_sub_mul_invOfUnit_one_add_eq_rescale_ramanujanPhi (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1)) *
        PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (n + 1)) 1) =
      PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R) := by
  have hcc : ∀ n : ℕ, PowerSeries.constantCoeff (1 + (X : R⟦X⟧) ^ (n + 1)) = 1 := fun n ↦ by simp
  have hf : ∀ d, ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣
      (1 - (X : R⟦X⟧) ^ (n + 1)) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (n + 1)) 1 - 1 :=
    fun d ↦ ⟨d, fun n hn ↦ by
      have hid : (1 - (X : R⟦X⟧) ^ (n + 1)) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (n + 1)) 1 - 1 =
          -(2 : R⟦X⟧) * (X : R⟦X⟧) ^ (n + 1) *
            PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (n + 1)) 1 := by
        have h1 := PowerSeries.invOfUnit_mul (1 + (X : R⟦X⟧) ^ (n + 1)) 1 (hcc n)
        calc (1 - (X : R⟦X⟧) ^ (n + 1)) *
              PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (n + 1)) 1 - 1
            = (1 - X ^ (n + 1)) * PowerSeries.invOfUnit (1 + X ^ (n + 1)) 1 -
                (1 + X ^ (n + 1)) * PowerSeries.invOfUnit (1 + X ^ (n + 1)) 1 := by
              rw [mul_comm (1 + X ^ (n + 1)), h1]
          _ = -(2 : R⟦X⟧) * X ^ (n + 1) * PowerSeries.invOfUnit (1 + X ^ (n + 1)) 1 := by ring
      rw [hid]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ hn)) _) _⟩
  have hg : ∀ d, ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣
      (1 + (X : R⟦X⟧) ^ (n + 1)) - 1 := fun d ↦
    ⟨d, fun n hn ↦ by rw [add_sub_cancel_left]; exact pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ hn)⟩
  have hu : IsUnit (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) := by
    have heq : (fun n : ℕ ↦ (1 + (X : R⟦X⟧) ^ (n + 1))) =
        fun n : ℕ ↦ 1 + (X : R⟦X⟧) * (X : R⟦X⟧) ^ n := by
      ext1 n; rw [← pow_succ']
    rw [heq]; exact PowerSeries.isUnit_tprod_one_add_mul_pow (by simp) (by simp)
  refine hu.mul_right_cancel ?_
  rw [PowerSeries.tprod_mul_tprod hf hg]
  have hprod : (∏' n : ℕ, ((1 - (X : R⟦X⟧) ^ (n + 1)) *
        PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (n + 1)) 1 * (1 + (X : R⟦X⟧) ^ (n + 1)))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1)) :=
    tprod_congr fun n ↦ by rw [mul_assoc, PowerSeries.invOfUnit_mul _ 1 (hcc n), mul_one]
  rw [hprod, tprod_one_sub_eq_tprod_one_add_mul_rescale_ramanujanPhi, mul_comm]

/-- Analytic Gauss square-series identity `(q; q)_∞ / (-q; q)_∞ = ∑_{n ∈ ℤ} (-1)^n q^{n^2}`
for `‖q‖ < 1`. -/
theorem qPochhammerInf_div_neg_eq_tsum_sq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (-q) q =
      ∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ (n ^ 2) := by
  have hnq : ‖-q‖ < 1 := by simpa using hq
  have hbase := QSeries.tsum_pow_natAbs_sq_eq_qPochhammerInf hnq
  simp only [neg_neg, neg_sq] at hbase
  have hlhs : (∑' n : ℤ, (-q) ^ n.natAbs ^ 2) = ∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ (n ^ 2) := by
    refine tsum_congr fun n ↦ ?_
    have hsq : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
      rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
    have hpar : (-1 : 𝕜) ^ (n.natAbs ^ 2) = (-1 : 𝕜) ^ n := by
      have hev : Even (n.natAbs ^ 2) ↔ Even n := by
        rw [Nat.even_pow' two_ne_zero, Int.natAbs_even]
      rcases Int.even_or_odd n with he | ho
      · rw [(hev.mpr he).neg_one_pow, he.neg_one_zpow]
      · have hod : Odd (n.natAbs ^ 2) := Nat.not_even_iff_odd.mp fun h ↦
          Int.not_even_iff_odd.mpr ho (hev.mp h)
        rw [hod.neg_one_pow, ho.neg_one_zpow]
    rw [show (-q) ^ (n.natAbs ^ 2) = (-1 : 𝕜) ^ (n.natAbs ^ 2) * q ^ (n.natAbs ^ 2) by
      rw [← mul_pow, neg_one_mul], hpar, ← zpow_natCast q (n.natAbs ^ 2), hsq]
  rw [hlhs] at hbase
  rw [hbase, sq, mul_right_comm, QSeries.qPochhammerInf_odd_mul_even hq,
    QCalculus.qPochhammerInf_neg_eq_inv_odd hq, div_inv_eq_mul]

/-- Analytic infinite-product quotient form of Gauss's square-series identity for `‖q‖ < 1`. -/
theorem tprod_div_tprod_eq_tsum_sq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q ^ (n + 1))) / (∏' n : ℕ, (1 + q ^ (n + 1))) =
      ∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ (n ^ 2) := by
  have h1 := QSeries.qPochhammerInf_self_eq_tprod hq
  have h2 : TauCeti.qPochhammerInf (-q) q = ∏' n : ℕ, (1 + q ^ (n + 1)) := by
    rw [QSeries.qPochhammerInf_eq_tprod (-q) hq]
    exact tprod_congr fun n ↦ by rw [neg_mul, sub_neg_eq_add, ← pow_succ']
  rw [← h1, ← h2, qPochhammerInf_div_neg_eq_tsum_sq hq]

end Papers.arxiv_2209_10274
