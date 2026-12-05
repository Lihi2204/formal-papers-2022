module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Kronenburg, "Computation of P(n,m),
   the Number of Integer Partitions of n into Exactly m Parts", arXiv:2205.04988 (v4),
   https://arxiv.org/abs/2205.04988v4. Original paper copyright (c) 2022 M. J. Kronenburg, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements, algorithms, and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original author is implied. See
   README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2205_04988.Basic

import PaperLib.NumberTheory.QSeries.Lebesgue

/-!
# Distinct-Part Identity and Partition Expression for $P(n, m)$ (`arXiv:2205.04988v4`, Section 3)

Formalization of Section 3 (*An Expression for $P(n, m)$ using $P(n)$*) of M. J. Kronenburg,
*"Computation of $P(n,m)$, the Number of Integer Partitions of $n$ into Exactly $m$ Parts"*
(`arXiv:2205.04988v4`, 2022-06-06), under standard Lean axioms.

## Main declarations

- **Shifted products ($P(n, m)$)**: `card_exactParts_eq_coeff_prod_Icc_{mul,add_mul}_invOfUnit`,
  `card_exactParts_eq_coeff_prod_Icc_{mul,add_mul}_inv`,
  `card_exactParts_eq_coeff_prod_Icc_{mul,add_mul}_partitionSeries`,
  `exactPartsSeries_eq_X_pow_mul_tprod_mul_partitionSeries`.
- **Staircase bijection ($Q(n, m)$)**: `distinctExactPartsEquivExactParts`, `_apply_parts`,
  `_symm_apply_parts`, `card_distinctExactParts_eq_card_exactParts`,
  `card_distinctExactParts_add_eq_card_exactParts`, `distinctExactParts_eq_empty_of_lt`,
  `card_distinctExactParts_eq_zero_of_lt`, `distinctExactPartsSeries_eq_X_pow_mul_exactPartsSeries`,
  `distinctExactPartsInt_eq_exactPartsInt`.
- **Shifted $q$-product expansion**: `hasProd_one_sub_X_pow_add_eq_tsum`,
  `tprod_one_sub_X_pow_add_eq_tsum`, `coeff_prod_Icc_one_sub_X_pow_add`.
- **$P(n, m)$ via $P(k), Q(k, i)$**: `card_exactParts_eq_sum_distinctExactParts{,_ite}`,
  `card_exactParts_eq_sum_exactParts{,_ite}`,
  `card_exactParts_eq_card_partition_add_sum_Icc{,_ite}`,
  `card_exactParts_eq_card_partition_of_{add_one_div_two_le,ceil_div_two_le}`,
  `exactPartsInt_eq_partitionCountInt_of_ceil_div_two_le`.
- **Reordered identity & $i_{\max}$**: `iMax`, `iMax_def`, `iMaxNat`, `iMaxNat_def`,
  `iMax_nonneg_iff`, `natCast_iMaxNat_of_le`, `iMaxNat_eq_zero_of_lt`, `le_iMax_iff_two_mul`,
  `le_iMax_iff`, `le_iMaxNat_iff`, `iMaxNat_eq_zero_of_add_one_div_two_le`, `iMaxNat_le`,
  `card_exactParts_eq_card_partition_add_sum_iMaxNat`, `distinctIdentity_witnesses`.

## Source correspondence

Section 3 (`mjk34paper.ltx`, lines 180–228):
- Eq. (3.1) (lines 185–188): `card_exactParts_eq_coeff_prod_Icc_*`, `exactPartsSeries_*`.
- Eq. (3.2) (lines 190–192, Comtet [3h]): `hasProd_one_sub_X_pow_add_eq_tsum`,
  `tprod_one_sub_X_pow_add_eq_tsum`, `coeff_prod_Icc_one_sub_X_pow_add`.
- Eq. (3.3)–(3.5) (lines 197–211, Comtet p. 116): `card_exactParts_eq_sum_distinctExactParts*`,
  `distinctExactPartsEquivExactParts`, `card_exactParts_eq_sum_exactParts*`.
- Eq. (3.6)–(3.7) (lines 212–219): `card_exactParts_eq_card_partition_add_sum_Icc*`,
  `card_exactParts_eq_card_partition_of_*`, `exactPartsInt_eq_partitionCountInt_of_ceil_div_two_le`.
- `\label{newalgo1}`, `\label{newalgo2}` (Eqs. (3.8)–(3.9), lines 220–228): `iMax`, `iMaxNat`,
  `card_exactParts_eq_card_partition_add_sum_iMaxNat`, `distinctIdentity_witnesses`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2205_04988

open Nat.Partition

/-! ### Shifted Product Representation for $P(n, m)$ -/

private lemma prod_Icc_eq_prod_range_local {M : Type*} [CommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∏ j ∈ Finset.Icc 1 m, f j = ∏ j ∈ Finset.range m, f (j + 1) :=
  Finset.prod_nbij' (· - 1) (· + 1)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega) (fun _ _ ↦ by omega)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; congr 1; omega)

private lemma constantCoeff_prod_Icc_one_sub_X_pow_local {R : Type*} [CommRing R] (m : ℕ) :
    PowerSeries.constantCoeff (∏ j ∈ Finset.Icc 1 m, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) = 1 := by
  rw [map_prod]; exact Finset.prod_eq_one fun j hj ↦ by
    have : j ≠ 0 := by rw [Finset.mem_Icc] at hj; omega
    simp [this]

private lemma invOfUnit_eq_of_mul_eq_one_local {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (hb : PowerSeries.constantCoeff b = 1) (hab : a * b = 1) : PowerSeries.invOfUnit b 1 = a := by
  rw [← one_mul (PowerSeries.invOfUnit b 1), ← hab, mul_assoc,
    PowerSeries.mul_invOfUnit _ 1 (by rw [hb, Units.val_one]), mul_one]

private lemma prod_Icc_split_of_le {M : Type*} [CommMonoid M] {a b c : ℕ}
    (hab : a ≤ b + 1) (hbc : b ≤ c) (f : ℕ → M) :
    (∏ j ∈ Finset.Icc a b, f j) * (∏ j ∈ Finset.Icc (b + 1) c, f j) =
      ∏ j ∈ Finset.Icc a c, f j := by
  have hdisj : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by rw [Finset.mem_Icc] at hx1 hx2; omega
  rw [← Finset.prod_union hdisj, show Finset.Icc a b ∪ Finset.Icc (b + 1) c = Finset.Icc a c by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega]

private lemma invOfUnit_prod_Icc_eq_prod_mul_local {R : Type*} [CommRing R] (k m : ℕ)
    (hkm : k ≤ m) :
    PowerSeries.invOfUnit (∏ j ∈ Finset.Icc 1 k, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) 1 =
      (∏ j ∈ Finset.Icc (k + 1) m, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) *
        PowerSeries.invOfUnit (∏ j ∈ Finset.Icc 1 m, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) 1 := by
  refine invOfUnit_eq_of_mul_eq_one_local (constantCoeff_prod_Icc_one_sub_X_pow_local k) ?_
  rw [mul_right_comm, mul_comm (∏ j ∈ Finset.Icc (k + 1) m, _), prod_Icc_split_of_le (by omega) hkm]
  exact PowerSeries.mul_invOfUnit _ 1
    (by rw [constantCoeff_prod_Icc_one_sub_X_pow_local, Units.val_one])

private lemma X_pow_dvd_prod_one_sub_sub_one {R : Type*} [CommRing R] {s : Finset ℕ}
    {e : ℕ → ℕ} {k : ℕ} (hk : ∀ j ∈ s, k ≤ e j) :
    (PowerSeries.X : R⟦X⟧) ^ k ∣ (∏ j ∈ s, (1 - (PowerSeries.X : R⟦X⟧) ^ e j)) - 1 := by
  refine Finset.prod_induction (fun j ↦ (1 - (PowerSeries.X : R⟦X⟧) ^ e j))
    (fun a ↦ (PowerSeries.X : R⟦X⟧) ^ k ∣ a - 1) (fun a b ha hb ↦ ?_) (by simp) fun j hj ↦ ?_
  · rw [show a * b - 1 = (a - 1) * b + (b - 1) by ring]; exact dvd_add (dvd_mul_of_dvd_left ha _) hb
  · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (PowerSeries.X : R⟦X⟧) (hk j hj))

private lemma coeff_eq_of_X_pow_dvd_sub_local {R : Type*} [CommRing R] {f g : R⟦X⟧} {n : ℕ}
    (h : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣ f - g) :
    PowerSeries.coeff n f = PowerSeries.coeff n g := by
  have h0 := PowerSeries.X_pow_dvd_iff.mp h n (Nat.lt_succ_self n); rwa [map_sub, sub_eq_zero] at h0

private lemma prod_Icc_one_sub_add_eq (R : Type*) [CommRing R] (n m : ℕ) :
    ∏ j ∈ Finset.Icc (m + 1) (n - m), (1 - (PowerSeries.X : R⟦X⟧) ^ j) =
      ∏ j ∈ Finset.Icc 1 (n - 2 * m), (1 - (PowerSeries.X : R⟦X⟧) ^ (m + j)) :=
  Finset.prod_nbij' (· - m) (m + ·)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; congr 2; omega)

private lemma X_pow_succ_dvd_partitionSeries_sub_invOfUnit_prod (R : Type*) [CommRing R] (n : ℕ) :
    (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣ partitionSeries R -
        PowerSeries.invOfUnit (∏ j ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) 1 := by
  rw [PowerSeries.X_pow_dvd_iff]; intro r hr; have hrn : r ≤ n := Nat.lt_succ_iff.mp hr
  rw [map_sub, sub_eq_zero, coeff_partitionSeries_eq_coeff_invOfUnit_prod R r,
    invOfUnit_prod_Icc_eq_prod_mul_local r n hrn]
  refine coeff_eq_of_X_pow_dvd_sub_local ?_; rw [← sub_one_mul]
  exact dvd_mul_of_dvd_left (X_pow_dvd_prod_one_sub_sub_one (e := id) fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; exact hj.1) _

/-- Over any commutative ring `R`, `P(n, m)` equals `[X^n] (X^m * ∏_{j=m+1}^{n-m} (1 - X^j) /
∏_{j=1}^n (1 - X^j))`. -/
theorem card_exactParts_eq_coeff_prod_Icc_mul_invOfUnit (R : Type*) [CommRing R] (n m : ℕ) :
    (#(exactParts n m) : R) = PowerSeries.coeff n
      ((PowerSeries.X : R⟦X⟧) ^ m *
        (∏ j ∈ Finset.Icc (m + 1) (n - m), (1 - (PowerSeries.X : R⟦X⟧) ^ j)) *
        PowerSeries.invOfUnit (∏ j ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) 1) := by
  by_cases hmn : m ≤ n
  · rw [card_exactParts_eq_coeff_invOfUnit_prod R n m, invOfUnit_prod_Icc_eq_prod_mul_local m n hmn]
    set M := max m (n - m); set P1 := ∏ j ∈ Finset.Icc (m + 1) (n - m),
      (1 - (PowerSeries.X : R⟦X⟧) ^ j)
    set B := ∏ j ∈ Finset.Icc (M + 1) n, (1 - (PowerSeries.X : R⟦X⟧) ^ j)
    set invN := PowerSeries.invOfUnit (∏ j ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) 1
    rw [← prod_Icc_split_of_le (by omega : m + 1 ≤ M + 1) (max_le hmn (Nat.sub_le _ _)),
      show Finset.Icc (m + 1) M = Finset.Icc (m + 1) (n - m) by
        ext j; simp only [Finset.mem_Icc]; omega]
    have hdvd_B : (PowerSeries.X : R⟦X⟧) ^ (n - m + 1) ∣ B - 1 :=
      X_pow_dvd_prod_one_sub_sub_one (e := id) fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; exact le_trans (Nat.succ_le_succ (le_max_right m (n - m))) hj.1
    refine coeff_eq_of_X_pow_dvd_sub_local ?_
    rw [show (PowerSeries.X : R⟦X⟧) ^ m * (P1 * B * invN) - (PowerSeries.X : R⟦X⟧) ^ m * P1 *
        invN = (PowerSeries.X : R⟦X⟧) ^ m * (B - 1) * (P1 * invN) by ring,
      show n + 1 = m + (n - m + 1) by omega, pow_add]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ hdvd_B) _
  · rw [card_exactParts_eq_zero_of_lt (not_le.mp hmn), Nat.cast_zero, mul_assoc,
      PowerSeries.coeff_X_pow_mul']; simp [hmn]

/-- Shifted-index form of `card_exactParts_eq_coeff_prod_Icc_mul_invOfUnit`:
`P(n, m) = [X^n] (X^m * ∏_{j=1}^{n-2m} (1 - X^{m+j}) / ∏_{j=1}^n (1 - X^j))`. -/
theorem card_exactParts_eq_coeff_prod_Icc_add_mul_invOfUnit (R : Type*) [CommRing R] (n m : ℕ) :
    (#(exactParts n m) : R) = PowerSeries.coeff n
      ((PowerSeries.X : R⟦X⟧) ^ m *
        (∏ j ∈ Finset.Icc 1 (n - 2 * m), (1 - (PowerSeries.X : R⟦X⟧) ^ (m + j))) *
        PowerSeries.invOfUnit (∏ j ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) 1) := by
  rw [← prod_Icc_one_sub_add_eq]; exact card_exactParts_eq_coeff_prod_Icc_mul_invOfUnit R n m

/-- Over any field `K`, `P(n, m)` equals `[X^n] (X^m * ∏_{j=m+1}^{n-m} (1 - X^j) *
(∏_{j=1}^n (1 - X^j))⁻¹)`. -/
theorem card_exactParts_eq_coeff_prod_Icc_mul_inv (K : Type*) [Field K] (n m : ℕ) :
    (#(exactParts n m) : K) = PowerSeries.coeff n ((PowerSeries.X : K⟦X⟧) ^ m *
      (∏ j ∈ Finset.Icc (m + 1) (n - m), (1 - (PowerSeries.X : K⟦X⟧) ^ j)) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : K⟦X⟧) ^ j))⁻¹) := by
  rw [card_exactParts_eq_coeff_prod_Icc_mul_invOfUnit K n m, PowerSeries.invOfUnit_eq' _ 1
    (by rw [constantCoeff_prod_Icc_one_sub_X_pow_local, Units.val_one])]

/-- Shifted-index field form:
`P(n, m) = [X^n] (X^m * ∏_{j=1}^{n-2m} (1 - X^{m+j}) * (∏_{j=1}^n (1 - X^j))⁻¹)`. -/
theorem card_exactParts_eq_coeff_prod_Icc_add_mul_inv (K : Type*) [Field K] (n m : ℕ) :
    (#(exactParts n m) : K) = PowerSeries.coeff n ((PowerSeries.X : K⟦X⟧) ^ m *
      (∏ j ∈ Finset.Icc 1 (n - 2 * m), (1 - (PowerSeries.X : K⟦X⟧) ^ (m + j))) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : K⟦X⟧) ^ j))⁻¹) := by
  rw [← prod_Icc_one_sub_add_eq]; exact card_exactParts_eq_coeff_prod_Icc_mul_inv K n m

/-- Partition-series form:
`P(n, m) = [X^n] (X^m * ∏_{j=m+1}^{n-m} (1 - X^j) * partitionSeries R)`. -/
theorem card_exactParts_eq_coeff_prod_Icc_mul_partitionSeries (R : Type*) [CommRing R] (n m : ℕ) :
    (#(exactParts n m) : R) = PowerSeries.coeff n ((PowerSeries.X : R⟦X⟧) ^ m *
      (∏ j ∈ Finset.Icc (m + 1) (n - m), (1 - (PowerSeries.X : R⟦X⟧) ^ j)) *
      partitionSeries R) := by
  rw [card_exactParts_eq_coeff_prod_Icc_mul_invOfUnit R n m]; symm
  refine coeff_eq_of_X_pow_dvd_sub_local ?_; rw [← mul_sub]
  exact dvd_mul_of_dvd_right (X_pow_succ_dvd_partitionSeries_sub_invOfUnit_prod R n) _

/-- Shifted-index partition-series form:
`P(n, m) = [X^n] (X^m * ∏_{j=1}^{n-2m} (1 - X^{m+j}) * partitionSeries R)`. -/
theorem card_exactParts_eq_coeff_prod_Icc_add_mul_partitionSeries (R : Type*) [CommRing R]
    (n m : ℕ) : (#(exactParts n m) : R) = PowerSeries.coeff n ((PowerSeries.X : R⟦X⟧) ^ m *
      (∏ j ∈ Finset.Icc 1 (n - 2 * m), (1 - (PowerSeries.X : R⟦X⟧) ^ (m + j))) *
      partitionSeries R) := by
  rw [← prod_Icc_one_sub_add_eq]; exact card_exactParts_eq_coeff_prod_Icc_mul_partitionSeries R n m

private lemma hasProd_one_sub_X_pow_add {R : Type*} [CommRing R] [TopologicalSpace R] (m : ℕ) :
    HasProd (fun j : ℕ ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ (m + j + 1))
      (PowerSeries.mk fun n ↦ PowerSeries.coeff n
        (∏ j ∈ Finset.range (n + 1), (1 - (PowerSeries.X : R⟦X⟧) ^ (m + j + 1)))) := by
  simpa only [← pow_add, add_right_comm _ 1] using
    PowerSeries.hasProd_one_sub_mul_pow ((PowerSeries.X : R⟦X⟧) ^ (m + 1))
      (R := R) PowerSeries.constantCoeff_X

private lemma coeff_prod_range_one_sub_eq {R : Type*} [CommRing R] (c : ℕ) {e K : ℕ}
    (heK : e ≤ K) : PowerSeries.coeff e
      (∏ j ∈ Finset.range K, (1 - (PowerSeries.X : R⟦X⟧) ^ (c + j + 1))) =
      PowerSeries.coeff e (∏ j ∈ Finset.range e, (1 - (PowerSeries.X : R⟦X⟧) ^ (c + j + 1))) :=
  PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (g := fun j ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ (c + j + 1)) (Finset.range_mono heK) fun j hj ↦ by
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj; rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega))

private lemma X_pow_dvd_tprod_one_sub_add_sub_prod_range {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] (m d : ℕ) :
    (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
      (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (m + j + 1))) -
        ∏ j ∈ Finset.range (d + 1), (1 - (PowerSeries.X : R⟦X⟧) ^ (m + j + 1)) := by
  rw [PowerSeries.X_pow_dvd_iff]; intro e he
  rw [map_sub, (hasProd_one_sub_X_pow_add m).tprod_eq, PowerSeries.coeff_mk, sub_eq_zero,
    coeff_prod_range_one_sub_eq m (Nat.le_succ e),
    ← coeff_prod_range_one_sub_eq m (by omega : e ≤ d + 1)]

private lemma prod_Icc_mul_tprod_one_sub_X_pow_add {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] (m : ℕ) :
    (∏ j ∈ Finset.Icc 1 m, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) *
        (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (m + j + 1))) =
      PowerSeries.pentagonalSeries R := by
  ext d; have hp2 := PowerSeries.hasProd_one_sub_pow_succ (R := R) PowerSeries.constantCoeff_X
  have hdvd2 : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ PowerSeries.pentagonalSeries R -
      ∏ j ∈ Finset.range (m + (d + 1)), (1 - (PowerSeries.X : R⟦X⟧) ^ (j + 1)) := by
    rw [PowerSeries.X_pow_dvd_iff]; intro e he
    rw [map_sub, ← PowerSeries.WithPiTopology.tprod_one_sub_X_pow R, hp2.tprod_eq,
      PowerSeries.coeff_mk, sub_eq_zero]
    simpa only [zero_add] using
      (coeff_prod_range_one_sub_eq (R := R) 0 (by omega : e ≤ m + (d + 1))).symm
  rw [coeff_eq_of_X_pow_dvd_sub_local (by
    rw [← mul_sub]; exact dvd_mul_of_dvd_right (X_pow_dvd_tprod_one_sub_add_sub_prod_range m d) _),
    prod_Icc_eq_prod_range_local,
    ← Finset.prod_range_add (fun j ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ (j + 1)) m (d + 1),
    ← coeff_eq_of_X_pow_dvd_sub_local hdvd2]

/-- Generating-series infinite-product identity in `R⟦X⟧`:
`exactPartsSeries R m = X ^ m * (∏' j, (1 - X ^ (m + j + 1))) * partitionSeries R`. -/
theorem exactPartsSeries_eq_X_pow_mul_tprod_mul_partitionSeries (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] (m : ℕ) :
    exactPartsSeries R m = (PowerSeries.X : R⟦X⟧) ^ m *
      (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (m + j + 1))) * partitionSeries R := by
  rw [exactPartsSeries_eq_X_pow_mul_invOfUnit_prod R m]
  set P := ∏ j ∈ Finset.Icc 1 m, (1 - (PowerSeries.X : R⟦X⟧) ^ j)
  have hinv : PowerSeries.invOfUnit P 1 * P = 1 := by
    rw [mul_comm]; exact PowerSeries.mul_invOfUnit P 1
      (by rw [constantCoeff_prod_Icc_one_sub_X_pow_local m, Units.val_one])
  calc (PowerSeries.X : R⟦X⟧) ^ m * PowerSeries.invOfUnit P 1
      = (PowerSeries.X : R⟦X⟧) ^ m * PowerSeries.invOfUnit P 1 *
          (PowerSeries.pentagonalSeries R * partitionSeries R) := by
        rw [pentagonalSeries_mul_partitionSeries, mul_one]
    _ = (PowerSeries.X : R⟦X⟧) ^ m * (PowerSeries.invOfUnit P 1 * P) *
          (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (m + j + 1))) * partitionSeries R := by
        rw [← prod_Icc_mul_tprod_one_sub_X_pow_add m]; ring
    _ = _ := by rw [hinv, mul_one]

/-! ### Staircase Bijection Between $Q(n, m)$ and $P(n - m(m-1)/2, m)$ -/

private lemma sum_fin_val (m : ℕ) : ∑ i : Fin m, (i : ℕ) = m * (m - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) m, Finset.sum_range_id]

private lemma staircase_sub_prop {l : List ℕ} (hl : l.SortedLT) (hpos : ∀ a ∈ l, 0 < a) :
    (∀ i : Fin l.length, i.1 < l[i.1]) ∧ Monotone (fun i : Fin l.length ↦ l[i.1] - i.1) := by
  have hp := List.pairwise_iff_getElem.mp (List.sortedLT_iff_pairwise.mp hl)
  have hlt_elem : ∀ k (hk : k < l.length), k < l[k] := fun k ↦ by
    induction k with
    | zero => intro hk; exact hpos _ (List.getElem_mem hk)
    | succ k ih =>
      intro hk; have hk' : k < l.length := Nat.lt_of_succ_lt hk
      have := ih hk'; have := hp k (k + 1) hk' hk (Nat.lt_succ_self k); omega
  have hdiff : ∀ a d (had : a + d < l.length),
      l[a]'(Nat.lt_of_le_of_lt (Nat.le_add_right a d) had) + d ≤ l[a + d] := fun a d ↦ by
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro had; have had' : a + d < l.length := Nat.lt_of_succ_lt had
      have := ih had'; have := hp (a + d) (a + (d + 1)) had' had (by omega); omega
  refine ⟨fun i ↦ hlt_elem i.1 i.isLt, fun i j hij ↦ ?_⟩
  have hsub := hdiff i.1 (j.1 - i.1) (by simp [Nat.add_sub_of_le hij])
  have heq : i.1 + (j.1 - i.1) = j.1 := Nat.add_sub_of_le hij
  simp only [heq] at hsub; dsimp only; omega

private lemma list_ofFn_getD_eq {l : List ℕ} {m : ℕ} (hl : l.length = m) :
    List.ofFn (fun i : Fin m ↦ l[i.1]?.getD 0) = l :=
  List.ext_getElem (by simp [hl]) fun i _ h2 ↦ by simp [List.getElem?_eq_getElem h2]

private lemma staircase_fwd_props {n m : ℕ} (p : distinctExactParts n m) :
    (∀ i : Fin m, i.1 < (p.1.parts.sort (· ≤ ·))[i.1]?.getD 0) ∧
    Monotone (fun i : Fin m ↦ (p.1.parts.sort (· ≤ ·))[i.1]?.getD 0 - i.1) ∧
    (List.ofFn fun i : Fin m ↦ (p.1.parts.sort (· ≤ ·))[i.1]?.getD 0 - i.1).sum =
      n - m * (m - 1) / 2 := by
  set l := p.1.parts.sort (· ≤ ·); have hp := mem_distinctExactParts_iff_nodup.mp p.2
  have hl_len : l.length = m := (Multiset.length_sort _).trans hp.2
  have hl_lt : l.SortedLT :=
    (List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)).sortedLT_of_nodup
      (Multiset.coe_nodup.mp (by rw [Multiset.sort_eq]; exact hp.1))
  have hprop := staircase_sub_prop hl_lt fun a ha ↦ p.1.parts_pos ((Multiset.mem_sort _).mp ha)
  have hget (i : Fin m) : l[i.1]?.getD 0 = l[i.1]'(by omega) := by
    simp [List.getElem?_eq_getElem (by omega : i.1 < l.length)]
  refine ⟨fun i ↦ by rw [hget i]; exact hprop.1 ⟨i.1, by omega⟩, fun i j hij ↦ by
      dsimp only; rw [hget i, hget j]; exact @hprop.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij, ?_⟩
  have hadd : (∑ i : Fin m, (l[i.1]?.getD 0 - i.1)) + (∑ i : Fin m, (i : ℕ)) =
      ∑ i : Fin m, l[i.1]?.getD 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
      have h1 : i.1 < l[i.1]'(by omega) := hprop.1 ⟨i.1, by omega⟩; rw [hget i]; omega
  rw [sum_fin_val, show ∑ i : Fin m, l[i.1]?.getD 0 = n by
    rw [← Fin.sum_ofFn, list_ofFn_getD_eq hl_len, ← Multiset.sum_coe, Multiset.sort_eq,
      p.1.parts_sum]] at hadd
  rw [Fin.sum_ofFn]; omega

private lemma staircase_bwd_props {n m : ℕ} (q : exactParts (n - m * (m - 1) / 2) m) :
    (∀ i : Fin m, 0 < (q.1.parts.sort (· ≤ ·))[i.1]?.getD 0 + i.1) ∧
    StrictMono (fun i : Fin m ↦ (q.1.parts.sort (· ≤ ·))[i.1]?.getD 0 + i.1) ∧
    (List.ofFn fun i : Fin m ↦ (q.1.parts.sort (· ≤ ·))[i.1]?.getD 0 + i.1).sum = n := by
  set l' := q.1.parts.sort (· ≤ ·); have hq := mem_exactParts.mp q.2
  have hl'_len : l'.length = m := (Multiset.length_sort _).trans hq
  have hl'_le : l'.SortedLE := List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)
  have hm_le : m * (m - 1) / 2 ≤ n := by
    have := q.1.card_parts_le; rw [hq] at this; rcases Nat.eq_zero_or_pos m with rfl | _ <;> omega
  have hget (i : Fin m) : l'[i.1]?.getD 0 = l'[i.1]'(by omega) := by
    simp [List.getElem?_eq_getElem (by omega : i.1 < l'.length)]
  refine ⟨fun i ↦ by rw [hget i]; have := q.1.parts_pos ((Multiset.mem_sort _).mp
      (List.getElem_mem (by omega : i.1 < l'.length))); omega, fun i j hij ↦ by
      dsimp only; rw [hget i, hget j]; exact Nat.add_lt_add_of_le_of_lt
        (List.pairwise_iff_getElem.mp (List.sortedLE_iff_pairwise.mp hl'_le)
          i.1 j.1 (by omega) (by omega) hij) hij, ?_⟩
  rw [Fin.sum_ofFn, show ∑ i : Fin m, (l'[i.1]?.getD 0 + i.1) =
    (∑ i : Fin m, l'[i.1]?.getD 0) + (∑ i : Fin m, (i : ℕ)) from Finset.sum_add_distrib,
    ← Fin.sum_ofFn, list_ofFn_getD_eq hl'_len, ← Multiset.sum_coe, Multiset.sort_eq,
    q.1.parts_sum, sum_fin_val]; omega

/-- Explicit staircase bijection between partitions of `n` into `m` distinct parts and partitions
of `n - m * (m - 1) / 2` into `m` parts (subtracting `i` from the `i`-th smallest part). -/
def distinctExactPartsEquivExactParts (n m : ℕ) :
    distinctExactParts n m ≃ exactParts (n - m * (m - 1) / 2) m where
  toFun p :=
    let f : Fin m → ℕ := fun i ↦ (p.1.parts.sort (· ≤ ·))[i.1]?.getD 0 - i.1
    ⟨⟨(List.ofFn f : Multiset ℕ), fun {a} ha ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp ha)
        have h := (staircase_fwd_props p).1 i; dsimp only [f]; omega,
      by simpa using (staircase_fwd_props p).2.2⟩, mem_exactParts.mpr (by simp)⟩
  invFun q :=
    let g : Fin m → ℕ := fun i ↦ (q.1.parts.sort (· ≤ ·))[i.1]?.getD 0 + i.1
    ⟨⟨(List.ofFn g : Multiset ℕ), fun {a} ha ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp ha)
        exact (staircase_bwd_props q).1 i,
      by simpa using (staircase_bwd_props q).2.2⟩,
      by exact mem_distinctExactParts_iff_nodup.mpr ⟨Multiset.coe_nodup.mpr
        (List.sortedLT_ofFn_iff.mpr (staircase_bwd_props q).2.1).nodup, by simp⟩⟩
  left_inv p := by
    apply Subtype.ext; apply Nat.Partition.ext; dsimp only; set l := p.1.parts.sort (· ≤ ·)
    have hl_len : l.length = m :=
      (Multiset.length_sort _).trans (mem_distinctExactParts_iff_nodup.mp p.2).2
    let f : Fin m → ℕ := fun i ↦ l[i.1]?.getD 0 - i.1
    have hf_sorted : ((List.ofFn f : Multiset ℕ).sort (· ≤ ·)) = List.ofFn f :=
      List.Perm.eq_of_sortedLE (List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _))
        (List.sortedLE_ofFn_iff.mpr (staircase_fwd_props p).2.1)
        (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _))
    have hfin : (List.ofFn fun i : Fin m ↦
        ((List.ofFn f : Multiset ℕ).sort (· ≤ ·))[i.1]?.getD 0 + i.1) = l := by
      rw [hf_sorted]; refine List.ext_getElem (by simp [hl_len]) fun i hi1 hi2 ↦ ?_
      have hi1' : i < (List.ofFn f).length := by rw [List.length_ofFn, ← hl_len]; exact hi2
      rw [List.getElem_ofFn, List.getElem?_eq_getElem hi1', Option.getD_some, List.getElem_ofFn]
      have hlt : i < l[i]'hi2 := by
        simpa [l, List.getElem?_eq_getElem hi2] using (staircase_fwd_props p).1 ⟨i, hl_len ▸ hi2⟩
      simp only [f, List.getElem?_eq_getElem hi2, Option.getD_some]; omega
    exact (congrArg ((↑) : List ℕ → Multiset ℕ) hfin).trans (Multiset.sort_eq _ _)
  right_inv q := by
    apply Subtype.ext; apply Nat.Partition.ext; dsimp only; set l' := q.1.parts.sort (· ≤ ·)
    have hl'_len : l'.length = m := (Multiset.length_sort _).trans (mem_exactParts.mp q.2)
    let g : Fin m → ℕ := fun i ↦ l'[i.1]?.getD 0 + i.1
    have hg_sorted : ((List.ofFn g : Multiset ℕ).sort (· ≤ ·)) = List.ofFn g :=
      List.Perm.eq_of_sortedLE (List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _))
        (List.sortedLT_ofFn_iff.mpr (staircase_bwd_props q).2.1).sortedLE
        (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _))
    have hfin : (List.ofFn fun i : Fin m ↦
        ((List.ofFn g : Multiset ℕ).sort (· ≤ ·))[i.1]?.getD 0 - i.1) = l' := by
      rw [hg_sorted]; refine List.ext_getElem (by simp [hl'_len]) fun i hi1 hi2 ↦ ?_
      have hi1' : i < (List.ofFn g).length := by rw [List.length_ofFn, ← hl'_len]; exact hi2
      rw [List.getElem_ofFn, List.getElem?_eq_getElem hi1', Option.getD_some, List.getElem_ofFn]
      simp [g, List.getElem?_eq_getElem hi2]
    exact (congrArg ((↑) : List ℕ → Multiset ℕ) hfin).trans (Multiset.sort_eq _ _)

/-- Forward parts formula for `distinctExactPartsEquivExactParts`. -/
@[simp] theorem distinctExactPartsEquivExactParts_apply_parts (n m : ℕ)
    (p : distinctExactParts n m) : (distinctExactPartsEquivExactParts n m p).1.parts =
      (List.ofFn fun i : Fin m ↦ (p.1.parts.sort (· ≤ ·))[i.1]?.getD 0 - i.1) := rfl

/-- Inverse parts formula for `distinctExactPartsEquivExactParts`. -/
@[simp] theorem distinctExactPartsEquivExactParts_symm_apply_parts (n m : ℕ)
    (q : exactParts (n - m * (m - 1) / 2) m) :
    ((distinctExactPartsEquivExactParts n m).symm q).1.parts =
      (List.ofFn fun i : Fin m ↦ (q.1.parts.sort (· ≤ ·))[i.1]?.getD 0 + i.1) := rfl

/-- Number of partitions of `n` into `m` distinct parts equals `P(n - m * (m - 1) / 2, m)`. -/
theorem card_distinctExactParts_eq_card_exactParts (n m : ℕ) :
    #(distinctExactParts n m) = #(exactParts (n - m * (m - 1) / 2) m) := by
  rw [← Fintype.card_coe (distinctExactParts n m),
    ← Fintype.card_coe (exactParts (n - m * (m - 1) / 2) m)]
  exact Fintype.card_congr (distinctExactPartsEquivExactParts n m)

/-- Shifted staircase identity: `Q(n + m * (m - 1) / 2, m) = P(n, m)`. -/
theorem card_distinctExactParts_add_eq_card_exactParts (n m : ℕ) :
    #(distinctExactParts (n + m * (m - 1) / 2) m) = #(exactParts n m) := by
  rw [card_distinctExactParts_eq_card_exactParts, Nat.add_sub_cancel]

private lemma mul_pred_div_two_add_self (m : ℕ) : m * (m - 1) / 2 + m = m * (m + 1) / 2 := by
  rcases m with _ | m
  · rfl
  · have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
    have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (m + 1)))
    have : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; omega

/-- When `n < m * (m + 1) / 2`, there are no partitions of `n` into `m` distinct parts. -/
theorem distinctExactParts_eq_empty_of_lt {n m : ℕ} (h : n < m * (m + 1) / 2) :
    distinctExactParts n m = ∅ := by
  rw [← Finset.card_eq_zero, card_distinctExactParts_eq_card_exactParts,
    card_exactParts_eq_zero_of_lt]
  have := mul_pred_div_two_add_self m
  rcases m with _ | _ | m
  · simp at h
  · have hn : n = 0 := by simpa using h
    subst hn; simp
  · omega

/-- Cardinality of `distinctExactParts n m` vanishes whenever `n < m * (m + 1) / 2`. -/
@[simp, grind =]
theorem card_distinctExactParts_eq_zero_of_lt {n m : ℕ} (h : n < m * (m + 1) / 2) :
    #(distinctExactParts n m) = 0 := by rw [distinctExactParts_eq_empty_of_lt h, Finset.card_empty]

/-- Generating-series relation `distinctExactPartsSeries R m = X ^ (m * (m - 1) / 2) *
exactPartsSeries R m`. -/
theorem distinctExactPartsSeries_eq_X_pow_mul_exactPartsSeries (R : Type*) [Semiring R] (m : ℕ) :
    distinctExactPartsSeries R m =
      (PowerSeries.X : R⟦X⟧) ^ (m * (m - 1) / 2) * exactPartsSeries R m := by
  ext n; rw [coeff_distinctExactPartsSeries, card_distinctExactParts_eq_card_exactParts,
    PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · rw [coeff_exactPartsSeries]
  · have hm2 : 2 ≤ m := by
      by_contra hm; have : m * (m - 1) / 2 = 0 := by rcases m with _ | _ | _ <;> simp at hm ⊢
      omega
    rw [Nat.sub_eq_zero_of_le (not_le.mp hle).le, card_exactParts_zero_left]
    simp [show m ≠ 0 by omega]

/-- Integer-extended staircase identity:
`distinctExactPartsInt n m = exactPartsInt (n - m * (m - 1) / 2) m` for all `n, m : ℤ`. -/
theorem distinctExactPartsInt_eq_exactPartsInt (n m : ℤ) :
    distinctExactPartsInt n m = exactPartsInt (n - m * (m - 1) / 2) m := by
  by_cases hm0 : m < 0
  · simp [hm0]
  · have hm_ge : 0 ≤ m := not_lt.mp hm0
    have htri_nn : 0 ≤ m * (m - 1) / 2 := by
      rcases eq_or_lt_of_le hm_ge with rfl | _
      · simp
      · exact Int.ediv_nonneg (mul_nonneg hm_ge (by omega)) (by omega)
    by_cases hn0 : n < 0
    · simp [hn0, show n - m * (m - 1) / 2 < 0 by linarith]
    · have hn_ge : 0 ≤ n := not_lt.mp hn0
      rw [distinctExactPartsInt_of_nonneg hn_ge hm_ge, card_distinctExactParts_eq_card_exactParts]
      have htri_cast : (m * (m - 1) / 2 : ℤ) = ((m.toNat * (m.toNat - 1) / 2 : ℕ) : ℤ) := by
        rcases eq_or_lt_of_le hm_ge with rfl | _
        · simp
        · have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_ge
          have hsub : ((m.toNat - 1 : ℕ) : ℤ) = m - 1 := by omega
          have h2nat : 2 * (m.toNat * (m.toNat - 1) / 2) = m.toNat * (m.toNat - 1) := by
            rw [← Nat.sub_add_cancel (by omega : 1 ≤ m.toNat), Nat.add_sub_cancel,
              Nat.mul_comm (m.toNat - 1 + 1)]
            exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (m.toNat - 1)))
          have h2z : m * (m - 1) = ((m.toNat * (m.toNat - 1) / 2 : ℕ) : ℤ) * 2 := by
            have h := congrArg (Nat.cast : ℕ → ℤ) h2nat
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, hm_eq, hsub] at h; linarith
          exact Int.ediv_eq_of_eq_mul_left (by omega) h2z
      by_cases hle : m.toNat * (m.toNat - 1) / 2 ≤ n.toNat
      · rw [exactPartsInt_of_nonneg (by rw [htri_cast]; omega) hm_ge,
          show (n - m * (m - 1) / 2).toNat = n.toNat - m.toNat * (m.toNat - 1) / 2 by
            rw [htri_cast]; omega]
      · rw [exactPartsInt_of_neg_left (by rw [htri_cast]; omega),
          show n.toNat - m.toNat * (m.toNat - 1) / 2 = 0 by omega, card_exactParts_zero_left]
        have hm0' : m.toNat ≠ 0 := fun h0 ↦ by rw [h0] at hle; simp at hle
        simp [hm0']

/-! ### Shifted Infinite-Product Expansion and Coefficient Extraction -/

private lemma coeff_sum_distinctExactParts_eq_zero {R : Type*} [CommRing R] (m n k : ℕ)
    (hk : n < k) :
    PowerSeries.coeff n (∑ i ∈ Finset.range (k + 1),
      ((-1 : R) ^ i * (#(distinctExactParts k i) : R)) •
        (PowerSeries.X : R⟦X⟧) ^ (k + m * i)) = 0 := by
  rw [map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by
    rw [map_smul, PowerSeries.coeff_X_pow]; split_ifs <;> [omega; simp]

/-- Shifted $q$-product expansion in `R⟦X⟧`:
`∏' j, (1 - X ^ (m + j + 1)) = ∑' k, ∑ i ∈ range (k + 1), (-1)^i * Q(k, i) * X ^ (k + m * i)`. -/
theorem hasProd_one_sub_X_pow_add_eq_tsum (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] (m : ℕ) :
    HasSum (fun k : ℕ ↦ ∑ i ∈ Finset.range (k + 1), ((-1 : R) ^ i *
      (#(distinctExactParts k i) : R)) • (PowerSeries.X : R⟦X⟧) ^ (k + m * i))
      (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (m + j + 1))) := by
  have heul := PowerSeries.hasSum_euler_qExp (-(PowerSeries.X : R⟦X⟧) ^ m)
  rw [show (∏' j : ℕ, (1 + (-(PowerSeries.X : R⟦X⟧) ^ m) * (PowerSeries.X : R⟦X⟧) ^ (j + 1))) =
      ∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (m + j + 1)) from by
    congr 1; funext j; rw [neg_mul, ← sub_eq_add_neg, ← pow_add, add_assoc]] at heul
  have hterm : ∀ i : ℕ, (-1 : R) ^ i • ((PowerSeries.X : R⟦X⟧) ^ (m * i) *
      distinctExactPartsSeries R i) = (-(PowerSeries.X : R⟦X⟧) ^ m) ^ i *
        (PowerSeries.X : R⟦X⟧) ^ (i * (i + 1) / 2) * PowerSeries.invOfUnit
          (∏ j ∈ Finset.range i, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + 1))) 1 := fun i ↦ by
    have hpow : (-(PowerSeries.X : R⟦X⟧) ^ m) ^ i =
        PowerSeries.C ((-1 : R) ^ i) * (PowerSeries.X : R⟦X⟧) ^ (m * i) := by
      have hC : (-1 : R⟦X⟧) = PowerSeries.C (-1 : R) := by simp
      rw [neg_pow, ← pow_mul, hC, ← map_pow]
    rw [hpow, (mul_pred_div_two_add_self i).symm, pow_add,
      ← prod_Icc_eq_prod_range_local i (fun j ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ j)]
    simp only [mul_assoc]
    rw [← exactPartsSeries_eq_X_pow_mul_invOfUnit_prod R i,
      ← distinctExactPartsSeries_eq_X_pow_mul_exactPartsSeries R i, PowerSeries.smul_eq_C_mul]
  have heul' := heul.congr_fun hterm
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff] at heul' ⊢; intro d
  have hsum_i := (heul' d).unique (hasSum_sum_of_ne_finset_zero (s := Finset.range (d + 1))
    fun i hi ↦ by
    rw [Finset.mem_range] at hi; rw [map_smul, PowerSeries.coeff_X_pow_mul']
    split_ifs with hmi
    · have hlt : d - m * i < i * (i + 1) / 2 := by have := mul_pred_div_two_add_self i; omega
      rw [coeff_distinctExactPartsSeries, card_distinctExactParts_eq_zero_of_lt hlt,
        Nat.cast_zero, smul_zero]
    · simp)
  have hL : (∑ k ∈ Finset.range (d + 1), PowerSeries.coeff d (∑ i ∈ Finset.range (k + 1),
        ((-1 : R) ^ i * (#(distinctExactParts k i) : R)) • (PowerSeries.X : R⟦X⟧) ^ (k + m * i))) =
      ∑ k ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1),
        if k + m * i = d then (-1 : R) ^ i * (#(distinctExactParts k i) : R) else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); rw [map_sum]
    rw [show (∑ i ∈ Finset.range (k + 1), PowerSeries.coeff d (((-1 : R) ^ i *
        (#(distinctExactParts k i) : R)) • (PowerSeries.X : R⟦X⟧) ^ (k + m * i))) =
        ∑ i ∈ Finset.range (k + 1),
          if k + m * i = d then (-1 : R) ^ i * (#(distinctExactParts k i) : R) else 0 from
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases h : k + m * i = d <;> [simp [h]; simp [h, Ne.symm h]]]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkd)) fun i _ hi ↦ ?_
    have hki : k < i := by rw [Finset.mem_range] at hi; omega
    have hlt : k < i * (i + 1) / 2 := by have := mul_pred_div_two_add_self i; omega
    simp [card_distinctExactParts_eq_zero_of_lt hlt]
  have hmatch : ∑ k ∈ Finset.range (d + 1), PowerSeries.coeff d (∑ i ∈ Finset.range (k + 1),
        ((-1 : R) ^ i * (#(distinctExactParts k i) : R)) • (PowerSeries.X : R⟦X⟧) ^ (k + m * i)) =
      ∑ i ∈ Finset.range (d + 1), PowerSeries.coeff d
        ((-1 : R) ^ i • ((PowerSeries.X : R⟦X⟧) ^ (m * i) * distinctExactPartsSeries R i)) := by
    rw [hL, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, PowerSeries.coeff_X_pow_mul']
    split_ifs with hmi
    · rw [Finset.sum_eq_single (d - m * i) (fun k _ hne ↦ by split_ifs with h <;> [omega; rfl])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
      simp [Nat.sub_add_cancel hmi, coeff_distinctExactPartsSeries]
    · rw [smul_zero]; exact Finset.sum_eq_zero fun k _ ↦ by split_ifs with h <;> [omega; rfl]
  rw [hsum_i, ← hmatch]
  exact hasSum_sum_of_ne_finset_zero (s := Finset.range (d + 1)) fun k hk ↦
    coeff_sum_distinctExactParts_eq_zero m d k (by rw [Finset.mem_range] at hk; omega)

/-- Infinite-sum `tsum` form of `hasProd_one_sub_X_pow_add_eq_tsum`. -/
theorem tprod_one_sub_X_pow_add_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (m : ℕ) : (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (m + j + 1))) =
      ∑' k : ℕ, ∑ i ∈ Finset.range (k + 1),
        ((-1 : R) ^ i * (#(distinctExactParts k i) : R)) • (PowerSeries.X : R⟦X⟧) ^ (k + m * i) :=
  (hasProd_one_sub_X_pow_add_eq_tsum R m).tsum_eq.symm

/-- Purely algebraic coefficient formula for finite truncated products `∏_{j=1}^N (1 - X^{m+j})`
when `n ≤ N`, with no topological assumptions on `R`. -/
theorem coeff_prod_Icc_one_sub_X_pow_add (R : Type*) [CommRing R] {m n N : ℕ} (hnN : n ≤ N) :
    PowerSeries.coeff n (∏ j ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : R⟦X⟧) ^ (m + j))) =
      ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
        if k + m * i = n then (-1 : R) ^ i * (#(distinctExactParts k i) : R) else 0 := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hs := hasProd_one_sub_X_pow_add_eq_tsum R m
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff] at hs
  have hcoeff := (hs n).unique (hasSum_sum_of_ne_finset_zero (s := Finset.range (n + 1))
    fun k hk ↦ coeff_sum_distinctExactParts_eq_zero m n k (by rw [Finset.mem_range] at hk; omega))
  have hprod : PowerSeries.coeff n (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (m + j + 1))) =
      PowerSeries.coeff n (∏ j ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : R⟦X⟧) ^ (m + j))) := by
    rw [coeff_eq_of_X_pow_dvd_sub_local (X_pow_dvd_tprod_one_sub_add_sub_prod_range m n),
      prod_Icc_eq_prod_range_local N (fun j ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ (m + j)),
      show (∏ j ∈ Finset.range N, (1 - (PowerSeries.X : R⟦X⟧) ^ (m + (j + 1)))) =
        ∏ j ∈ Finset.range N, (1 - (PowerSeries.X : R⟦X⟧) ^ (m + j + 1)) from
          Finset.prod_congr rfl fun j _ ↦ by rw [add_assoc],
      coeff_prod_range_one_sub_eq m (Nat.le_succ n), ← coeff_prod_range_one_sub_eq m hnN]
  rw [← hprod, hcoeff]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases h : k + m * i = n <;> [simp [h]; simp [h, Ne.symm h]]

/-! ### Identities for $P(n, m)$ in Terms of $P(k)$ and $Q(k, i)$ -/

private lemma int_sub_mul_succ_lt_zero {n m k i : ℕ} (h : n < k + m * (i + 1)) :
    (n : ℤ) - k - m * (i + 1) < 0 := by
  have h2 : (n : ℤ) < ((k + m * (i + 1) : ℕ) : ℤ) := Int.ofNat_lt.mpr h
  push_cast at h2 ⊢; linarith

private lemma partitionCountInt_sub_mul_succ_ite (n m k i : ℕ) (c : ℤ) :
    c * (partitionCountInt ((n : ℤ) - k - m * (i + 1)) : ℤ) =
      if k + m * (i + 1) ≤ n then c * (Fintype.card (n - k - m * (i + 1)).Partition : ℤ)
      else 0 := by
  split_ifs with hle
  · rw [show (n : ℤ) - k - m * (i + 1) = ((n - k - m * (i + 1) : ℕ) : ℤ) by
      rw [Nat.sub_sub, Nat.cast_sub hle]; push_cast; ring, partitionCountInt_natCast]
  · rw [partitionCountInt_of_neg (int_sub_mul_succ_lt_zero (not_le.mp hle)),
      Nat.cast_zero, mul_zero]

/-- Expression for `P(n, m)` using distinct-part partition counts `Q(k, i)` and zero-extended
partition counts `partitionCountInt`. -/
theorem card_exactParts_eq_sum_distinctExactParts (n m : ℕ) :
    (#(exactParts n m) : ℤ) =
      ∑ k ∈ Finset.range (n - m + 1), ∑ i ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ i * (#(distinctExactParts k i) : ℤ) *
          (partitionCountInt ((n : ℤ) - k - m * (i + 1)) : ℤ) := by
  by_cases hmn : m ≤ n
  · have hser := card_exactParts_eq_coeff_prod_Icc_add_mul_partitionSeries ℤ n m
    have hprod_eq : PowerSeries.coeff n ((PowerSeries.X : ℤ⟦X⟧) ^ m *
          (∏ j ∈ Finset.Icc 1 (n - 2 * m), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + j))) *
          partitionSeries ℤ) = PowerSeries.coeff (n - m)
          ((∏ j ∈ Finset.Icc 1 (n - m), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + j))) *
            partitionSeries ℤ) := by
      rw [mul_assoc ((PowerSeries.X : ℤ⟦X⟧) ^ m), PowerSeries.coeff_X_pow_mul']; split_ifs
      refine coeff_eq_of_X_pow_dvd_sub_local ?_
      set P2 := ∏ j ∈ Finset.Icc 1 (n - 2 * m), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + j))
      set Ptail := ∏ j ∈ Finset.Icc (n - 2 * m + 1) (n - m), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + j))
      rw [← prod_Icc_split_of_le (b := n - 2 * m) (by omega) (by omega)
        (fun j ↦ 1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + j)),
        show P2 * partitionSeries ℤ - (P2 * Ptail) * partitionSeries ℤ =
          -(Ptail - 1) * (P2 * partitionSeries ℤ) by ring]
      exact dvd_mul_of_dvd_left (dvd_neg.mpr (X_pow_dvd_prod_one_sub_sub_one fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; omega)) _
    rw [hser, hprod_eq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hmul : (∑ r ∈ Finset.range (n - m + 1), PowerSeries.coeff r
            (∏ j ∈ Finset.Icc 1 (n - m), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + j))) *
            PowerSeries.coeff (n - m - r) (partitionSeries ℤ)) =
        ∑ r ∈ Finset.range (n - m + 1), ∑ k ∈ Finset.range (n - m + 1), ∑ i ∈ Finset.range (k + 1),
          if k + m * i = r then (-1 : ℤ) ^ i * (#(distinctExactParts k i) : ℤ) *
            (Fintype.card (n - m - r).Partition : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_le : r ≤ n - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [coeff_prod_Icc_one_sub_X_pow_add ℤ hr_le, coeff_partitionSeries, Finset.sum_mul,
        Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr_le)) fun k _ hk ↦ by
          have hkr : r < k := by rw [Finset.mem_range] at hk; omega
          rw [Finset.sum_eq_zero (fun i _ ↦ by split_ifs with h <;> [omega; rfl]), zero_mul]]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [hmul, Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [partitionCountInt_sub_mul_succ_ite]
    have hms : m * (i + 1) = m * i + m := by ring
    split_ifs with hle
    · have hki : k + m * i ≤ n - m := by omega
      rw [Finset.sum_eq_single (k + m * i) (fun r _ hne ↦ by split_ifs with h <;> [omega; rfl])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot),
        show n - m - (k + m * i) = n - k - m * (i + 1) by omega]; simp
    · exact Finset.sum_eq_zero fun r hr ↦ by
        rw [Finset.mem_range] at hr; split_ifs with h <;> [omega; rfl]
  · rw [card_exactParts_eq_zero_of_lt (not_le.mp hmn), Nat.cast_zero,
      Nat.sub_eq_zero_of_le (not_le.mp hmn).le]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    rw [partitionCountInt_sub_mul_succ_ite]; split_ifs with h <;> [omega; rfl]

/-- Guarded natural-number form of `card_exactParts_eq_sum_distinctExactParts`. -/
theorem card_exactParts_eq_sum_distinctExactParts_ite (n m : ℕ) :
    (#(exactParts n m) : ℤ) =
      ∑ k ∈ Finset.range (n - m + 1), ∑ i ∈ Finset.range (k + 1),
        if k + m * (i + 1) ≤ n then (-1 : ℤ) ^ i * (#(distinctExactParts k i) : ℤ) *
          (Fintype.card (n - k - m * (i + 1)).Partition : ℤ) else 0 := by
  rw [card_exactParts_eq_sum_distinctExactParts]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    partitionCountInt_sub_mul_succ_ite n m k i _

/-- Expression for `P(n, m)` using `P(k - i(i-1)/2, i)` and `partitionCountInt`. -/
theorem card_exactParts_eq_sum_exactParts (n m : ℕ) :
    (#(exactParts n m) : ℤ) =
      ∑ k ∈ Finset.range (n - m + 1), ∑ i ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ i * (#(exactParts (k - i * (i - 1) / 2) i) : ℤ) *
          (partitionCountInt ((n : ℤ) - k - m * (i + 1)) : ℤ) := by
  rw [card_exactParts_eq_sum_distinctExactParts]
  simp only [card_distinctExactParts_eq_card_exactParts]

/-- Guarded natural-number form of `card_exactParts_eq_sum_exactParts`. -/
theorem card_exactParts_eq_sum_exactParts_ite (n m : ℕ) :
    (#(exactParts n m) : ℤ) =
      ∑ k ∈ Finset.range (n - m + 1), ∑ i ∈ Finset.range (k + 1),
        if k + m * (i + 1) ≤ n then
          (-1 : ℤ) ^ i * (#(exactParts (k - i * (i - 1) / 2) i) : ℤ) *
            (Fintype.card (n - k - m * (i + 1)).Partition : ℤ) else 0 := by
  rw [card_exactParts_eq_sum_distinctExactParts_ite]
  simp only [card_distinctExactParts_eq_card_exactParts]

/-- Separated leading-term formula for `P(n, m)` when `m ≤ n`:
`P(n, m) = P(n - m) + ∑_{k=1}^{n-2m} ∑_{i=1}^k (-1)^i P(k - i(i-1)/2, i) P(n - k - m(i+1))`. -/
theorem card_exactParts_eq_card_partition_add_sum_Icc {n m : ℕ} (hmn : m ≤ n) :
    (#(exactParts n m) : ℤ) = (Fintype.card (n - m).Partition : ℤ) +
      ∑ k ∈ Finset.Icc 1 (n - 2 * m), ∑ i ∈ Finset.Icc 1 k,
        (-1 : ℤ) ^ i * (#(exactParts (k - i * (i - 1) / 2) i) : ℤ) *
          (partitionCountInt ((n : ℤ) - k - m * (i + 1)) : ℤ) := by
  rw [card_exactParts_eq_sum_exactParts, Finset.sum_range_succ']
  have hk0 : (∑ i ∈ Finset.range (0 + 1), (-1 : ℤ) ^ i *
      (#(exactParts (0 - i * (i - 1) / 2) i) : ℤ) *
        (partitionCountInt ((n : ℤ) - (0 : ℕ) - m * (i + 1)) : ℤ)) =
      (Fintype.card (n - m).Partition : ℤ) := by
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero,
      card_exactParts_zero_right, ite_true, Nat.cast_one, mul_one, one_mul, zero_add, sub_zero]
    rw [show (n : ℤ) - m = ((n - m : ℕ) : ℤ) by omega, partitionCountInt_natCast]
  rw [hk0, add_comm]; congr 1
  have hshift : (∑ k ∈ Finset.range (n - m), ∑ i ∈ Finset.range (k + 1 + 1), (-1 : ℤ) ^ i *
      (#(exactParts (k + 1 - i * (i - 1) / 2) i) : ℤ) *
        (partitionCountInt ((n : ℤ) - ((k + 1 : ℕ) : ℤ) - m * (i + 1)) : ℤ)) =
      ∑ k ∈ Finset.Icc 1 (n - m), ∑ i ∈ Finset.Icc 1 k, (-1 : ℤ) ^ i *
        (#(exactParts (k - i * (i - 1) / 2) i) : ℤ) *
          (partitionCountInt ((n : ℤ) - k - m * (i + 1)) : ℤ) := by
    refine Finset.sum_nbij' (· + 1) (· - 1)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun _ _ ↦ by omega) (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega) fun k _ ↦ ?_
    rw [Finset.sum_range_succ']
    rw [show (-1 : ℤ) ^ 0 * (#(exactParts (k + 1 - 0 * (0 - 1) / 2) 0) : ℤ) *
        (partitionCountInt ((n : ℤ) - ((k + 1 : ℕ) : ℤ) - m * ((0 : ℕ) + 1)) : ℤ) = 0 by
      simp [card_exactParts_zero_right], add_zero]
    exact Finset.sum_nbij' (· + 1) (· - 1)
      (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega)
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega)
      (fun _ _ ↦ by omega) (fun i hi ↦ by rw [Finset.mem_Icc] at hi; omega) (fun _ _ ↦ rfl)
  rw [hshift]; symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun k hk hnot ↦ ?_
  rw [Finset.mem_Icc] at hk hnot; refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hlt_nat : n < k + m * (i + 1) := by
    have : n - 2 * m < k := by omega
    have : 2 * m ≤ m * (i + 1) := by nlinarith
    omega
  rw [partitionCountInt_of_neg (int_sub_mul_succ_lt_zero hlt_nat), Nat.cast_zero, mul_zero]

/-- Guarded natural-number form of `card_exactParts_eq_card_partition_add_sum_Icc`. -/
theorem card_exactParts_eq_card_partition_add_sum_Icc_ite {n m : ℕ} (hmn : m ≤ n) :
    (#(exactParts n m) : ℤ) = (Fintype.card (n - m).Partition : ℤ) +
      ∑ k ∈ Finset.Icc 1 (n - 2 * m), ∑ i ∈ Finset.Icc 1 k,
        if k + m * (i + 1) ≤ n then
          (-1 : ℤ) ^ i * (#(exactParts (k - i * (i - 1) / 2) i) : ℤ) *
            (Fintype.card (n - k - m * (i + 1)).Partition : ℤ)
        else 0 := by
  rw [card_exactParts_eq_card_partition_add_sum_Icc hmn]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    partitionCountInt_sub_mul_succ_ite n m k i _

/-- Pure natural-number half-threshold identity: if `m ≤ n` and `(n + 1) / 2 ≤ m`, then
`P(n, m) = P(n - m)`. -/
theorem card_exactParts_eq_card_partition_of_add_one_div_two_le {n m : ℕ} (hmn : m ≤ n)
    (hm : (n + 1) / 2 ≤ m) : #(exactParts n m) = Fintype.card (n - m).Partition := by
  have h := card_exactParts_eq_card_partition_add_sum_Icc hmn
  rw [show n - 2 * m = 0 by omega, Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero] at h
  exact_mod_cast h

private lemma add_one_div_two_le_iff_ceil_div_two_le {n m : ℕ} :
    (n + 1) / 2 ≤ m ↔ ⌈(n : ℝ) / 2⌉ ≤ m := by
  rw [Int.ceil_le, Int.cast_natCast]; constructor
  · intro hm; have : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * m)
    linarith
  · intro hm; have : n ≤ 2 * m := by exact_mod_cast (by linarith : (n : ℝ) ≤ 2 * (m : ℝ))
    omega

/-- Ceiling-threshold identity: if `m ≤ n` and `⌈n / 2⌉ ≤ m`, then `P(n, m) = P(n - m)`. -/
theorem card_exactParts_eq_card_partition_of_ceil_div_two_le {n m : ℕ} (hmn : m ≤ n)
    (hm : ⌈(n : ℝ) / 2⌉ ≤ m) : #(exactParts n m) = Fintype.card (n - m).Partition :=
  card_exactParts_eq_card_partition_of_add_one_div_two_le hmn
    (add_one_div_two_le_iff_ceil_div_two_le.mpr hm)

/-- Integer-extended ceiling-threshold identity: if `⌈n / 2⌉ ≤ m`, then
`exactPartsInt n m = partitionCountInt (n - m)` for all `n, m : ℤ`. -/
theorem exactPartsInt_eq_partitionCountInt_of_ceil_div_two_le {n m : ℤ}
    (hm : ⌈(n : ℝ) / 2⌉ ≤ m) : exactPartsInt n m = partitionCountInt (n - m) := by
  have hm_real : (n : ℝ) / 2 ≤ (m : ℝ) := Int.ceil_le.mp hm
  have h2m : n ≤ 2 * m := by exact_mod_cast (by push_cast; linarith : (n : ℝ) ≤ (2 * m : ℤ))
  by_cases hn0 : n < 0
  · rw [exactPartsInt_of_neg_left hn0, partitionCountInt_of_neg (by omega)]
  · have hn_ge : 0 ≤ n := not_lt.mp hn0; have hm_ge : 0 ≤ m := by omega
    rw [exactPartsInt_of_nonneg hn_ge hm_ge]
    by_cases hmn : m ≤ n
    · rw [card_exactParts_eq_card_partition_of_add_one_div_two_le
        (by omega : m.toNat ≤ n.toNat) (by omega : (n.toNat + 1) / 2 ≤ m.toNat),
        show n - m = ((n.toNat - m.toNat : ℕ) : ℤ) by omega, partitionCountInt_natCast]
    · rw [card_exactParts_eq_zero_of_lt (by omega : n.toNat < m.toNat),
        partitionCountInt_of_neg (by omega)]

/-! ### Reordered Sum Identity and Upper Index Bound $i_{\max}(n, m)$ -/

/-- Upper summation index `⌊(√(8n + (2m - 1)²) - 2m - 1) / 2⌋` for the reordered partition
identity. -/
noncomputable def iMax (n m : ℕ) : ℤ :=
  ⌊(Real.sqrt (8 * (n : ℝ) + (2 * (m : ℝ) - 1) ^ 2) - 2 * (m : ℝ) - 1) / 2⌋

/-- Definitional unfolding of `iMax`. -/
theorem iMax_def (n m : ℕ) :
    iMax n m = ⌊(Real.sqrt (8 * (n : ℝ) + (2 * (m : ℝ) - 1) ^ 2) - 2 * (m : ℝ) - 1) / 2⌋ := rfl

/-- Natural-number truncation `(iMax n m).toNat` of `iMax n m`. -/
noncomputable def iMaxNat (n m : ℕ) : ℕ := (iMax n m).toNat

/-- Definitional unfolding of `iMaxNat`. -/
theorem iMaxNat_def (n m : ℕ) : iMaxNat n m = (iMax n m).toNat := rfl

private lemma eight_mul_add_sq_nonneg (n m : ℕ) :
    0 ≤ 8 * (n : ℝ) + (2 * (m : ℝ) - 1) ^ 2 := by positivity

/-- Exact quadratic bound characterization: `(i : ℤ) ≤ iMax n m ↔ i(i + 1) + 2m(i + 1) ≤ 2n`. -/
theorem le_iMax_iff_two_mul {n m i : ℕ} :
    (i : ℤ) ≤ iMax n m ↔ i * (i + 1) + 2 * m * (i + 1) ≤ 2 * n := by
  rw [iMax_def, Int.le_floor, Int.cast_natCast,
    show (i : ℝ) ≤ (Real.sqrt (8 * (n : ℝ) + (2 * (m : ℝ) - 1) ^ 2) - 2 * (m : ℝ) - 1) / 2 ↔
      2 * (i : ℝ) + 2 * (m : ℝ) + 1 ≤ Real.sqrt (8 * (n : ℝ) + (2 * (m : ℝ) - 1) ^ 2) from by
      constructor <;> intro h <;> linarith,
    Real.le_sqrt (by positivity) (eight_mul_add_sq_nonneg n m),
    show (2 * (i : ℝ) + 2 * (m : ℝ) + 1) ^ 2 ≤ 8 * (n : ℝ) + (2 * (m : ℝ) - 1) ^ 2 ↔
      ((i * (i + 1) + 2 * m * (i + 1) : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) from by
      push_cast; constructor <;> intro h <;> linarith,
    Nat.cast_le]

/-- Nonnegativity of `iMax n m` holds if and only if `m ≤ n`. -/
theorem iMax_nonneg_iff {n m : ℕ} : 0 ≤ iMax n m ↔ m ≤ n := by
  have h := le_iMax_iff_two_mul (n := n) (m := m) (i := 0); norm_cast at h; omega

/-- For `m ≤ n`, casting `iMaxNat n m` back to `ℤ` recovers `iMax n m`. -/
theorem natCast_iMaxNat_of_le {n m : ℕ} (hmn : m ≤ n) : (iMaxNat n m : ℤ) = iMax n m := by
  rw [iMaxNat_def, Int.toNat_of_nonneg (iMax_nonneg_iff.mpr hmn)]

/-- When `n < m`, `iMaxNat n m` clamps to `0`. -/
theorem iMaxNat_eq_zero_of_lt {n m : ℕ} (hnm : n < m) : iMaxNat n m = 0 := by
  rw [iMaxNat_def]; have : iMax n m < 0 := by rw [← not_le, iMax_nonneg_iff]; omega
  omega

/-- Index characterization for `m ≤ n`:
`(i : ℤ) ≤ iMax n m ↔ i * (i + 1) / 2 ≤ n - m * (i + 1)`. -/
theorem le_iMax_iff {n m i : ℕ} (hmn : m ≤ n) :
    (i : ℤ) ≤ iMax n m ↔ i * (i + 1) / 2 ≤ n - m * (i + 1) := by
  rw [le_iMax_iff_two_mul]
  have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self i))
  have : 2 * (m * (i + 1)) = 2 * m * (i + 1) := by ring
  rcases i with _ | i
  · simp [hmn]
  · have : 1 ≤ (i + 1) * (i + 1 + 1) / 2 := by nlinarith
    omega

/-- Natural-number index characterization for `m ≤ n`:
`i ≤ iMaxNat n m ↔ i * (i + 1) / 2 ≤ n - m * (i + 1)`. -/
theorem le_iMaxNat_iff {n m i : ℕ} (hmn : m ≤ n) :
    i ≤ iMaxNat n m ↔ i * (i + 1) / 2 ≤ n - m * (i + 1) := by
  rw [← le_iMax_iff hmn, ← natCast_iMaxNat_of_le hmn, Int.ofNat_le]

/-- When `(n + 1) / 2 ≤ m`, `iMaxNat n m = 0`. -/
theorem iMaxNat_eq_zero_of_add_one_div_two_le {n m : ℕ} (hm : (n + 1) / 2 ≤ m) :
    iMaxNat n m = 0 := by
  by_cases hmn : m ≤ n
  · by_contra hne; have := (le_iMaxNat_iff hmn).mp (Nat.pos_of_ne_zero hne); omega
  · exact iMaxNat_eq_zero_of_lt (not_le.mp hmn)

/-- Upper bound `iMaxNat n m ≤ n`. -/
theorem iMaxNat_le (n m : ℕ) : iMaxNat n m ≤ n := by
  by_cases hmn : m ≤ n
  · by_cases hi : iMaxNat n m = 0
    · simp [hi]
    · have := le_iMax_iff_two_mul.mp ((natCast_iMaxNat_of_le hmn).le)
      have : 1 ≤ iMaxNat n m := Nat.pos_of_ne_zero hi; nlinarith
  · rw [iMaxNat_eq_zero_of_lt (not_le.mp hmn)]; exact Nat.zero_le n

private lemma one_le_tri {i : ℕ} (hi : 1 ≤ i) : 1 ≤ i * (i + 1) / 2 := by
  have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self i)); nlinarith

/-- Reordered expression for `P(n, m)` (`m ≤ n`):
`P(n, m) = P(n - m) + ∑_{i=1}^{iMaxNat n m} (-1)^i ∑_{k=i(i+1)/2}^{n - m(i+1)}
P(k - i(i-1)/2, i) P(n - k - m(i+1))`. -/
theorem card_exactParts_eq_card_partition_add_sum_iMaxNat {n m : ℕ} (hmn : m ≤ n) :
    (#(exactParts n m) : ℤ) = (Fintype.card (n - m).Partition : ℤ) +
      ∑ i ∈ Finset.Icc 1 (iMaxNat n m), (-1 : ℤ) ^ i *
        ∑ k ∈ Finset.Icc (i * (i + 1) / 2) (n - m * (i + 1)),
          (#(exactParts (k - i * (i - 1) / 2) i) : ℤ) *
            (Fintype.card (n - k - m * (i + 1)).Partition : ℤ) := by
  rw [card_exactParts_eq_card_partition_add_sum_Icc hmn]; congr 1
  let F : ℕ × ℕ → ℤ := fun p ↦ (-1 : ℤ) ^ p.2 *
    (#(exactParts (p.1 - p.2 * (p.2 - 1) / 2) p.2) : ℤ) *
      (partitionCountInt ((n : ℤ) - p.1 - m * (p.2 + 1)) : ℤ)
  let Rbox := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
  let S₁ := Rbox.filter fun p ↦ p.1 ≤ n - 2 * m ∧ p.2 ≤ p.1
  let S₂ := Rbox.filter fun p ↦
    p.2 ≤ iMaxNat n m ∧ p.2 * (p.2 + 1) / 2 ≤ p.1 ∧ p.1 ≤ n - m * (p.2 + 1)
  have hLHS : (∑ k ∈ Finset.Icc 1 (n - 2 * m), ∑ i ∈ Finset.Icc 1 k, F (k, i)) = ∑ p ∈ S₁, F p := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun s ↦ (s.1, s.2)) (fun p ↦ ⟨p.1, p.2⟩)
      (fun s hs ↦ by
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hs
        simp only [S₁, Rbox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨hs.1.1, by omega⟩, ⟨hs.2.1, by omega⟩⟩, hs.1.2, hs.2.2⟩)
      (fun p hp ↦ by
        simp only [S₁, Rbox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        simp only [Finset.mem_sigma, Finset.mem_Icc]
        exact ⟨⟨hp.1.1.1, hp.2.1⟩, ⟨hp.1.2.1, hp.2.2⟩⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hRHS : (∑ i ∈ Finset.Icc 1 (iMaxNat n m), (-1 : ℤ) ^ i *
      ∑ k ∈ Finset.Icc (i * (i + 1) / 2) (n - m * (i + 1)),
        (#(exactParts (k - i * (i - 1) / 2) i) : ℤ) *
          (Fintype.card (n - k - m * (i + 1)).Partition : ℤ)) = ∑ p ∈ S₂, F p := by
    rw [show (∑ i ∈ Finset.Icc 1 (iMaxNat n m), (-1 : ℤ) ^ i *
        ∑ k ∈ Finset.Icc (i * (i + 1) / 2) (n - m * (i + 1)),
          (#(exactParts (k - i * (i - 1) / 2) i) : ℤ) *
            (Fintype.card (n - k - m * (i + 1)).Partition : ℤ)) =
        ∑ i ∈ Finset.Icc 1 (iMaxNat n m),
          ∑ k ∈ Finset.Icc (i * (i + 1) / 2) (n - m * (i + 1)), F (k, i) from by
      refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hi hk
      have htri := one_le_tri hi.1; dsimp only [F]
      rw [show (n : ℤ) - k - m * (i + 1) = ((n - k - m * (i + 1) : ℕ) : ℤ) by
        rw [Nat.sub_sub, Nat.cast_sub (by omega : k + m * (i + 1) ≤ n)]; push_cast; ring,
        partitionCountInt_natCast, mul_assoc], Finset.sum_sigma']
    refine Finset.sum_nbij' (fun s ↦ (s.2, s.1)) (fun p ↦ ⟨p.2, p.1⟩)
      (fun s hs ↦ by
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hs
        have htri := one_le_tri hs.1.1; have := iMaxNat_le n m
        simp only [S₂, Rbox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨by omega, by omega⟩, ⟨hs.1.1, by omega⟩⟩, hs.1.2, hs.2.1, hs.2.2⟩)
      (fun p hp ↦ by
        simp only [S₂, Rbox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        simp only [Finset.mem_sigma, Finset.mem_Icc]
        exact ⟨⟨hp.1.2.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2⟩⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [hLHS, hRHS]; symm; refine Finset.sum_subset (fun p hp ↦ ?_) fun p hp hnot ↦ ?_
  · simp only [S₂, S₁, Rbox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    have hi1 : 1 ≤ p.2 := hp.1.2.1
    have htri : p.2 ≤ p.2 * (p.2 + 1) / 2 := by have := mul_pred_div_two_add_self p.2; omega
    have hm2 : 2 * m ≤ m * (p.2 + 1) := by nlinarith
    exact ⟨hp.1, by omega, by omega⟩
  · simp only [S₁, S₂, Rbox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hnot
    by_cases htri : p.1 < p.2 * (p.2 + 1) / 2
    · have hadd := mul_pred_div_two_add_self p.2; dsimp only [F]
      rw [card_exactParts_eq_zero_of_lt (by omega : p.1 - p.2 * (p.2 - 1) / 2 < p.2),
        Nat.cast_zero, mul_zero, zero_mul]
    · have hlt_n : n - m * (p.2 + 1) < p.1 := by
        by_contra! hle; exact hnot ⟨hp.1, (le_iMaxNat_iff hmn).mpr (by omega), by omega, hle⟩
      have h1 := one_le_tri hp.1.2.1; dsimp only [F]
      rw [partitionCountInt_of_neg (int_sub_mul_succ_lt_zero (by omega)), Nat.cast_zero, mul_zero]

/-! ### Non-Vacuity and Concrete Witnesses -/

/-- Concrete witnesses checking `distinctExactParts`, `exactParts`, `iMax`, `iMaxNat`, and the
Section 3 identities on small parameters. -/
theorem distinctIdentity_witnesses :
    #(distinctExactParts 7 3) = 1 ∧ #(distinctExactParts 8 3) = 2 ∧
    #(exactParts 7 4) = Fintype.card (Nat.Partition 3) ∧
    iMax 10 2 = 2 ∧ iMaxNat 10 2 = 2 ∧ #(exactParts 10 2) = 5 ∧
    iMax 3 5 < 0 ∧ iMaxNat 3 5 = 0 ∧
    exactPartsInt (-2) (-1) = partitionCountInt ((-2 : ℤ) - (-1)) := by
  have h42 : #(exactParts 4 2) = 2 := by rw [card_exactParts_eq_add (by omega) (by omega)]; simp
  have h43 : #(exactParts 4 3) = 1 := by
    rw [card_exactParts_eq_add (by omega) (by omega),
      show #(exactParts 3 2) = 1 by rw [card_exactParts_eq_add (by omega) (by omega)]; simp]; simp
  have h53 : #(exactParts 5 3) = 2 := by
    rw [card_exactParts_eq_add (by omega) (by omega), h42]; simp
  have h10_2 : #(exactParts 10 2) = 5 := by
    have h62 : #(exactParts 6 2) = 3 := by
      rw [card_exactParts_eq_add (by omega) (by omega), h42]; simp
    have h82 : #(exactParts 8 2) = 4 := by
      rw [card_exactParts_eq_add (by omega) (by omega), h62]; simp
    rw [card_exactParts_eq_add (by omega) (by omega), h82]; simp
  have hi10 : iMax 10 2 = 2 := by
    refine le_antisymm ?_ ((le_iMax_iff (by omega)).mpr (by decide))
    rw [← Int.lt_add_one_iff]
    exact not_le.mp (mt (le_iMax_iff (n := 10) (m := 2) (i := 3) (by omega)).mp (by decide))
  refine ⟨by rw [card_distinctExactParts_eq_card_exactParts,
      show 7 - 3 * (3 - 1) / 2 = 4 by rfl, h43],
    by rw [card_distinctExactParts_eq_card_exactParts, show 8 - 3 * (3 - 1) / 2 = 5 by rfl, h53],
    card_exactParts_eq_card_partition_of_ceil_div_two_le (by omega) (by rw [Int.ceil_le]; norm_num),
    hi10, by rw [iMaxNat_def, hi10]; rfl, h10_2,
    not_le.mp (mt iMax_nonneg_iff.mp (by omega)), iMaxNat_eq_zero_of_lt (by omega),
    exactPartsInt_eq_partitionCountInt_of_ceil_div_two_le (by rw [Int.ceil_le]; norm_num)⟩

end Papers.arxiv_2205_04988
