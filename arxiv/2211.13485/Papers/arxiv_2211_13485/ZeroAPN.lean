module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Kaleyski, Kjetil Nesheim,
   Pantelimon Stănică, "An infinite family of 0-APN monomials with two parameters",
   arXiv:2211.13485 (v1), https://arxiv.org/abs/2211.13485. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Papers.arxiv_2211_13485.Defs

import PaperLib.FieldTheory.Finite.PowerWaring
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Two-Parameter $0$-APN Monomials, Frobenius Cascades, and Image Cardinalities

Sufficient conditions, Frobenius-subfield cascades, divisibility refinements, infinite-dimension
existence, and image-fiber characterizations for $0$-APN monomials $x \mapsto x^{e(l, k)}$ over
$\mathbb{F}_{2^n}$ (`GaloisField 2 n`).

## Main declarations

* `isZeroAPN_monomialFun_of_isPointAPN_one`, `isAPN_monomialFun_iff_isPointAPN_one`: $1$-APN
  implies $0$-APN for monomials, and a monomial is APN iff it is $1$-APN.
* `add_one_pow_expFamily`, `pow_expFamily_add_add_one_pow_add_one`,
  `frobenius_step_expFamily_homog`, `frobenius_step_expFamily`: power-set expansion of
  $(x + 1)^{e(l, k)}$ and Frobenius $2^k$-power telescoping identities.
* `isZeroAPN_expFamily`: sufficient coprimality conditions $\gcd(kl, n) = 1$ and
  $\gcd(e(l - 1, k), 2^n - 1) = 1$ for $x^{e(l, k)}$ to be $0$-APN.
* `corCascade_mem_frobeniusPow`, `isZeroAPN_of_forall_coprime`,
  `corCascade_counterexample_l_eq_one`, `isZeroAPN_expFamily_one_iff`,
  `isZeroAPN_monomialFun_of_dvd`, `isZeroAPN_expFamily_iff_forall_gcd`,
  `infinite_zeroAPN_dimensions`: Frobenius-subfield cascade for $2 \le l$, exact $l = 1$
  characterization and counterexample, subfield monotonicity, minimal-subfield $0$-APN
  equivalence, and infinitely many $0$-APN dimensions.
* `isZeroAPN_expFamily_of_gcd_le_two`, `isZeroAPN_expFamily_three_two_iff`,
  `isZeroAPN_monomialFun_of_two_pow_sub_one_dvd`,
  `not_isAPN_monomialFun_of_two_pow_sub_one_dvd`: $\gcd(kl, n) \le 2$ refinement under
  $3 \mid e(l, k)$, exact characterization of $e(3, 2) = 21$ ($6 \nmid n$), and $0$-APN vs.
  non-APN behavior when $2^m - 1 \mid d$ ($m > 2$).
* `gcd_expFamily_two_pow_sub_one`, `isPermutation_X_pow_expFamily_iff`,
  `bijective_monomialFun_expFamily_iff`, `three_to_one_monomialFun_expFamily_iff`,
  `isAPN_monomialFun_expFamily_two_one`, `isAPN_monomialFun_three_expFamily_two_one`:
  $\gcd(e(l, k), 2^n - 1)$ formula, permutation/$3$-to-$1$ criteria, and APN witnesses.

## Source correspondence

* `main.tex` (`arXiv:2211.13485v1`):
  * Section 2 (`main.tex:322`) — $1$-APN implies $0$-APN and APN characterization for monomials.
  * Section 3 (`main.tex:328-438`), `\label{thmMainTheorem}`, `\label{eqDerivative}`,
    `\label{eqInductionStep}`, `\label{corCascade}`, `\label{propImageSet}` — $0$-APN sufficient
    conditions, Frobenius subfield cascade, $e(3, 2) = 21$ characterization, and image-set
    criteria.

## Formalization notes

* `\label{corCascade}` (`main.tex:390-395`) requires $2 \le l$ (and $0 < n$ for the subfield
  membership clause): at $l = 1$, $e(1, k) = 1$, so $x^1 + (x + 1)^1 + 1 = 0$ holds identically
  on $\mathbb{F}_{2^2}$ while $\{2, \dots, 1\}$ is empty and $x \mapsto x$ is not $0$-APN over
  $\mathbb{F}_{2^2}$ (`corCascade_counterexample_l_eq_one`).
-/

public section

namespace Papers.arxiv_2211_13485

open Polynomial

/-! ### Internal characteristic-two and finite-field helpers -/

private theorem add_self_galoisField_two {n : ℕ} (x : GaloisField 2 n) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

private theorem two_mul_eq_zero_gf {R : Type*} [Semiring R] [CharP R 2] (x : R) : 2 * x = 0 := by
  rw [CharTwo.two_eq_zero, zero_mul]

private theorem eq_of_add_eq_zero {n : ℕ} {x y : GaloisField 2 n} (h : x + y = 0) : x = y := by
  calc
    x = x + (y + y) := by rw [add_self_galoisField_two, add_zero]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = y := by rw [h, zero_add]

private theorem pow_pred_eq_one_of_pow_eq_self {n m : ℕ} {y : GaloisField 2 n} (hy0 : y ≠ 0)
    (hy : y ^ (m + 1) = y) : y ^ m = 1 :=
  mul_left_cancel₀ hy0 (by rw [← pow_succ', mul_one]; exact hy)

private theorem eq_zero_or_eq_one_of_mem_range_zmod_two {n : ℕ} {x : GaloisField 2 n}
    (hx : x ∈ Set.range (algebraMap (ZMod 2) (GaloisField 2 n))) : x = 0 ∨ x = 1 := by
  rcases hx with ⟨c, rfl⟩
  have hc : c * (c - 1) = 0 := by rw [mul_sub, mul_one, ← sq, ZMod.pow_card, sub_self]
  rcases mul_eq_zero.mp hc with rfl | hc1
  · exact Or.inl (map_zero _)
  · rw [sub_eq_zero.mp hc1]; exact Or.inr (map_one _)

private theorem eq_zero_or_eq_one_galoisField_two_zero (x : GaloisField 2 0) :
    x = 0 ∨ x = 1 := by
  have hadj := Polynomial.SplittingField.adjoin_rootSet (X ^ 2 ^ 0 - X : (ZMod 2)[X])
  have hroot :
      (X ^ 2 ^ 0 - X : (ZMod 2)[X]).rootSet (X ^ 2 ^ 0 - X : (ZMod 2)[X]).SplittingField = ∅ := by
    change (X ^ 2 ^ 0 - X : (ZMod 2)[X]).rootSet (GaloisField 2 0) = ∅
    have hp : (X ^ 2 ^ 0 - X : (ZMod 2)[X]) = 0 := by simp
    rw [hp, Polynomial.rootSet_zero]
  rw [hroot, Algebra.adjoin_empty] at hadj
  rcases Algebra.mem_bot.mp ((Subalgebra.ext_iff.mp hadj x).mpr Algebra.mem_top) with ⟨c, rfl⟩
  have hc : c * (c - 1) = 0 := by rw [mul_sub, mul_one, ← sq, ZMod.pow_card, sub_self]
  rcases mul_eq_zero.mp hc with rfl | hc1
  · exact Or.inl (map_zero _)
  · rw [sub_eq_zero.mp hc1]; exact Or.inr (map_one _)

private theorem isPointAPN_of_eq_zero (F : GaloisField 2 0 → GaloisField 2 0)
    (x₀ : GaloisField 2 0) : IsPointAPN F x₀ := by
  rw [isPointAPN_iff]; intro y z _
  rcases eq_zero_or_eq_one_galoisField_two_zero x₀ with rfl | rfl <;>
    rcases eq_zero_or_eq_one_galoisField_two_zero y with rfl | rfl <;>
    rcases eq_zero_or_eq_one_galoisField_two_zero z with rfl | rfl <;>
    simp [add_self_galoisField_two]

private theorem exists_ne_zero_ne_one_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ z : GaloisField 2 n, z ≠ 0 ∧ z ≠ 1 := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 n)
  by_contra! hall
  have hsub : (Finset.univ : Finset (GaloisField 2 n)) ⊆ {0, 1} := fun z _ ↦ by
    by_cases hz0 : z = 0 <;> simp [hz0, hall z]
  have hle : Fintype.card (GaloisField 2 n) ≤ 2 :=
    (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 n (by omega)
  have h4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right Nat.zero_lt_two hn
  omega

private theorem eq_zero_or_eq_one_of_mem_frobeniusPow_one {n : ℕ} {x : GaloisField 2 n}
    (hx : x ∈ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) 1) : x = 0 ∨ x = 1 := by
  rw [IntermediateField.frobeniusPow_one, IntermediateField.mem_bot] at hx
  exact eq_zero_or_eq_one_of_mem_range_zmod_two hx

private theorem mem_frobeniusPow_gcd_of_add_pow_eq_zero {n m : ℕ} (hn : 0 < n)
    {x : GaloisField 2 n} (hx : x + x ^ (2 ^ m) = 0) :
    x ∈ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) (Nat.gcd m n) := by
  have hmem : x ∈ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) m := by
    rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod]; exact (eq_of_add_eq_zero hx).symm
  rwa [IntermediateField.frobeniusPow_eq_gcd, GaloisField.finrank 2 hn.ne'] at hmem

private theorem eq_zero_or_eq_one_of_pow_eq_add_one_pow {n e : ℕ} (hn : 0 < n)
    (he : Nat.Coprime e (2 ^ n - 1)) {x : GaloisField 2 n}
    (hx : x ^ e + (x + 1) ^ e = 0) : x = 0 ∨ x = 1 := by
  by_contra! hne
  rcases hne with ⟨hx0, hx1⟩
  have hx1' : x + 1 ≠ 0 := fun h0 ↦ hx1 (eq_of_add_eq_zero h0)
  let u : (GaloisField 2 n)ˣ := Units.mk0 (x * (x + 1)⁻¹) (mul_ne_zero hx0 (inv_ne_zero hx1'))
  have hue : u ^ e = 1 := Units.ext <| by
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, mul_pow, inv_pow,
      eq_of_add_eq_zero hx, mul_inv_cancel₀ (pow_ne_zero e hx1')]
  have hucard : u ^ (2 ^ n - 1) = 1 := by
    let _ := Fintype.ofFinite (GaloisField 2 n)
    have hc : Fintype.card (GaloisField 2 n) = 2 ^ n := by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 n hn.ne'
    exact Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_one, ← hc]
      exact FiniteField.pow_card_sub_one_eq_one (u : GaloisField 2 n) u.ne_zero)
  have hord : orderOf u ∣ 1 := he.gcd_eq_one ▸
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hue) (orderOf_dvd_of_pow_eq_one hucard)
  have hval : x * (x + 1)⁻¹ = 1 :=
    congrArg Units.val (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord))
  have hxx1 : x = x + 1 :=
    (inv_mul_cancel_right₀ hx1' x).symm.trans (by rw [hval, one_mul])
  exact zero_ne_one (add_left_cancel (a := x) (by rw [add_zero]; exact hxx1))

/-! ### Pointwise $1$-APN reduction for monomials -/

/-- If a monomial $x \mapsto x^d$ over $\mathbb{F}_{2^n}$ is $1$-APN, then it is $0$-APN. -/
theorem isZeroAPN_monomialFun_of_isPointAPN_one {n d : ℕ}
    (h : IsPointAPN (monomialFun n d) 1) : IsZeroAPN (monomialFun n d) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [isZeroAPN_def]; exact isPointAPN_of_eq_zero _ 0
  rcases eq_or_ne n 1 with rfl | hn1
  · exact isZeroAPN_of_eq_one _
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨z, hz0, hz1⟩ := exists_ne_zero_ne_one_of_two_le (by omega : 2 ≤ n)
    have hsum : monomialFun n 0 1 + monomialFun n 0 0 + monomialFun n 0 z +
        monomialFun n 0 (1 + 0 + z) = 0 := by
      simp only [monomialFun_apply, pow_zero]
      rw [add_self_galoisField_two, zero_add, add_self_galoisField_two]
    have hprod := isPointAPN_iff.mp h 0 z hsum
    simp only [add_zero, zero_add, one_mul] at hprod
    exact (mul_eq_zero.mp hprod).elim (fun h1z ↦ False.elim (hz1 (eq_of_add_eq_zero h1z).symm))
      (fun hz ↦ False.elim (hz0 hz))
  · rw [isZeroAPN_monomialFun_iff hd]; intro x hx
    have hsum : monomialFun n d 1 + monomialFun n d x + monomialFun n d 0 +
        monomialFun n d (1 + x + 0) = 0 := by
      simp only [monomialFun_apply, one_pow, zero_pow hd.ne', add_zero, add_comm (1 : _) x]
      exact (by abel : 1 + x ^ d + (x + 1) ^ d = x ^ d + (x + 1) ^ d + 1).trans hx
    have hprod := isPointAPN_iff.mp h x 0 hsum
    simp only [add_zero, mul_one] at hprod
    exact (mul_eq_zero.mp hprod).elim (fun h1x ↦ Or.inr (eq_of_add_eq_zero h1x).symm) Or.inl

/-- A monomial $x \mapsto x^d$ over $\mathbb{F}_{2^n}$ is APN if and only if it is $1$-APN. -/
theorem isAPN_monomialFun_iff_isPointAPN_one {n d : ℕ} :
    Function.IsAPN (monomialFun n d) ↔ IsPointAPN (monomialFun n d) 1 := by
  refine ⟨fun h ↦ isAPN_iff_forall_isPointAPN.mp h 1, fun h ↦ isAPN_iff_forall_isPointAPN.mpr ?_⟩
  intro x₀
  by_cases hx₀ : x₀ = 0
  · subst hx₀; rw [← isZeroAPN_def]; exact isZeroAPN_monomialFun_of_isPointAPN_one h
  · exact (isPointAPN_monomialFun_iff_of_ne_zero one_ne_zero hx₀).mp h

/-! ### Power-set expansion and Frobenius telescoping identities -/

/-- Over $\mathbb{F}_{2^n}$, $(x + 1)^{e(l, k)}$ expands over the power set of
$\{0, \dots, l - 1\}$ as $\sum_{I \subseteq \{0, \dots, l - 1\}} \prod_{i \in I} x^{2^{ik}}$. -/
theorem add_one_pow_expFamily {n : ℕ} (l k : ℕ) (x : GaloisField 2 n) :
    (x + 1) ^ expFamily l k =
      ∑ I ∈ (Finset.range l).powerset, ∏ i ∈ I, x ^ (2 ^ (i * k)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [expFamily_succ_left, pow_add, ih, add_pow_char_pow, one_pow, mul_add, mul_one,
      Finset.sum_mul, Finset.range_add_one, Finset.powerset_insert]
    have hnot : ∀ {I : Finset ℕ}, I ∈ (Finset.range l).powerset → l ∉ I := fun hI h ↦
      Nat.lt_irrefl l (Finset.mem_range.mp (Finset.mem_powerset.mp hI h))
    have hdisj : Disjoint (Finset.range l).powerset
        ((Finset.range l).powerset.image (insert l)) := Finset.disjoint_left.mpr fun J hJ hJi ↦ by
      rcases Finset.mem_image.mp hJi with ⟨I, _, rfl⟩
      exact hnot hJ (Finset.mem_insert_self l I)
    rw [Finset.sum_union hdisj, add_comm]; congr 1
    rw [Finset.sum_image fun I₁ hI₁ I₂ hI₂ heq ↦ by
      simpa only [Finset.erase_insert (hnot hI₁), Finset.erase_insert (hnot hI₂)] using
        congrArg (fun S : Finset ℕ ↦ S.erase l) heq]
    exact Finset.sum_congr rfl fun I hI ↦ by rw [Finset.prod_insert (hnot hI), mul_comm]

private theorem prod_range_pow_two_pow {n : ℕ} (l k : ℕ) (x : GaloisField 2 n) :
    ∏ i ∈ Finset.range l, x ^ (2 ^ (i * k)) = x ^ expFamily l k := by
  induction l with
  | zero => simp
  | succ l ih => rw [Finset.prod_range_succ, ih, expFamily_succ_left, pow_add]

/-- For $0 < l$, $x^{e(l, k)} + (x + 1)^{e(l, k)} + 1$ equals the sum of
$\prod_{i \in I} x^{2^{ik}}$ over all proper nonempty subsets
$I \subsetneq \{0, \dots, l - 1\}$. -/
theorem pow_expFamily_add_add_one_pow_add_one {n l : ℕ} (hl : 0 < l) (k : ℕ)
    (x : GaloisField 2 n) :
    x ^ expFamily l k + (x + 1) ^ expFamily l k + 1 =
      ∑ I ∈ ((Finset.range l).powerset.erase ∅).erase (Finset.range l),
        ∏ i ∈ I, x ^ (2 ^ (i * k)) := by
  rw [add_one_pow_expFamily]
  have hemp : (∅ : Finset ℕ) ∈ (Finset.range l).powerset := Finset.empty_mem_powerset _
  have hne : Finset.range l ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨0, Finset.mem_range.mpr hl⟩
  have hrng : Finset.range l ∈ (Finset.range l).powerset.erase ∅ :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset_self _⟩
  rw [← Finset.add_sum_erase _ _ hemp, Finset.prod_empty,
    ← Finset.add_sum_erase _ _ hrng, prod_range_pow_two_pow]
  set S := ∑ I ∈ ((Finset.range l).powerset.erase ∅).erase (Finset.range l),
    ∏ i ∈ I, x ^ (2 ^ (i * k))
  exact (by abel : x ^ expFamily l k + (1 + (x ^ expFamily l k + S)) + 1 =
    (x ^ expFamily l k + x ^ expFamily l k) + (1 + 1) + S).trans
    (by rw [add_self_galoisField_two, add_self_galoisField_two, zero_add, zero_add])

/-- Homogeneous Frobenius telescoping identity: for $1 \le l$, adding
$x^{e(l, k)} + (x + 1)^{e(l, k)}$ to its $2^k$-th power factors as
$(x + x^{2^{lk}})(x^{e(l - 1, k)} + (x + 1)^{e(l - 1, k)})^{2^k}$. -/
theorem frobenius_step_expFamily_homog {n l : ℕ} (hl : 1 ≤ l) (k : ℕ) (x : GaloisField 2 n) :
    (x ^ expFamily l k + (x + 1) ^ expFamily l k) +
        (x ^ expFamily l k + (x + 1) ^ expFamily l k) ^ (2 ^ k) =
      (x + x ^ (2 ^ (l * k))) *
        (x ^ expFamily (l - 1) k + (x + 1) ^ expFamily (l - 1) k) ^ (2 ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  have he1 : expFamily (m + 1) k = 1 + expFamily m k * 2 ^ k := by
    rw [expFamily_succ_left', mul_comm]
  have he2 : expFamily (m + 1) k * 2 ^ k = expFamily m k * 2 ^ k + 2 ^ ((m + 1) * k) := by
    rw [expFamily_succ_left, add_mul, ← pow_add, add_mul, one_mul]
  have hx1 : x ^ expFamily (m + 1) k = x * (x ^ expFamily m k) ^ (2 ^ k) := by
    rw [he1, pow_add, pow_one, pow_mul]
  have hy1 : (x + 1) ^ expFamily (m + 1) k = (x + 1) * ((x + 1) ^ expFamily m k) ^ (2 ^ k) := by
    rw [he1, pow_add, pow_one, pow_mul]
  have hx2 : (x ^ expFamily (m + 1) k) ^ (2 ^ k) =
      (x ^ expFamily m k) ^ (2 ^ k) * x ^ (2 ^ ((m + 1) * k)) := by
    rw [← pow_mul, he2, pow_add, pow_mul]
  have hy2 : ((x + 1) ^ expFamily (m + 1) k) ^ (2 ^ k) =
      ((x + 1) ^ expFamily m k) ^ (2 ^ k) * (x ^ (2 ^ ((m + 1) * k)) + 1) := by
    rw [← pow_mul, he2, pow_add, pow_mul, add_pow_char_pow, one_pow]
  change (x ^ expFamily (m + 1) k + (x + 1) ^ expFamily (m + 1) k) +
      (x ^ expFamily (m + 1) k + (x + 1) ^ expFamily (m + 1) k) ^ (2 ^ k) =
    (x + x ^ (2 ^ ((m + 1) * k))) * (x ^ expFamily m k + (x + 1) ^ expFamily m k) ^ (2 ^ k)
  rw [add_pow_char_pow, add_pow_char_pow, hx2, hy2, hx1, hy1]
  set a := (x ^ expFamily m k) ^ (2 ^ k)
  set b := ((x + 1) ^ expFamily m k) ^ (2 ^ k)
  have hring : (x * a + (x + 1) * b) +
      (a * x ^ (2 ^ ((m + 1) * k)) + b * (x ^ (2 ^ ((m + 1) * k)) + 1)) =
      (x + x ^ (2 ^ ((m + 1) * k))) * (a + b) + 2 * b := by ring
  rw [hring, two_mul_eq_zero_gf, add_zero]

/-- Frobenius telescoping identity: for $1 \le l$, adding
$x^{e(l, k)} + (x + 1)^{e(l, k)} + 1$ to its $2^k$-th power factors as
$(x + x^{2^{lk}})(x^{e(l - 1, k)} + (x + 1)^{e(l - 1, k)})^{2^k}$. -/
theorem frobenius_step_expFamily {n l : ℕ} (hl : 1 ≤ l) (k : ℕ) (x : GaloisField 2 n) :
    (x ^ expFamily l k + (x + 1) ^ expFamily l k + 1) +
        (x ^ expFamily l k + (x + 1) ^ expFamily l k + 1) ^ (2 ^ k) =
      (x + x ^ (2 ^ (l * k))) *
        (x ^ expFamily (l - 1) k + (x + 1) ^ expFamily (l - 1) k) ^ (2 ^ k) := by
  rw [add_pow_char_pow, one_pow]
  set H := x ^ expFamily l k + (x + 1) ^ expFamily l k
  have hc : (H + 1) + (H ^ (2 ^ k) + 1) = H + H ^ (2 ^ k) :=
    (by abel : (H + 1) + (H ^ (2 ^ k) + 1) = (H + H ^ (2 ^ k)) + (1 + 1)).trans
      (by rw [add_self_galoisField_two, add_zero])
  rw [hc]; exact frobenius_step_expFamily_homog hl k x

/-! ### Sufficient coprimality conditions for $0$-APN-ness -/

/-- If $\gcd(kl, n) = 1$ and $\gcd(e(l - 1, k), 2^n - 1) = 1$, then $x \mapsto x^{e(l, k)}$ is
$0$-APN over $\mathbb{F}_{2^n}$. -/
theorem isZeroAPN_expFamily {n l k : ℕ} (hkl : Nat.Coprime (k * l) n)
    (he : Nat.Coprime (expFamily (l - 1) k) (2 ^ n - 1)) :
    IsZeroAPN (monomialFun n (expFamily l k)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [isZeroAPN_def]; exact isPointAPN_of_eq_zero _ 0
  rcases eq_or_ne n 1 with rfl | hn1
  · exact isZeroAPN_of_eq_one _
  rcases eq_or_ne l 0 with rfl | hl0
  · rw [mul_zero, Nat.Coprime, Nat.gcd_zero_left] at hkl; exact False.elim (hn1 hkl)
  rcases eq_or_ne l 1 with rfl | hl1
  · change Nat.Coprime (expFamily 0 k) (2 ^ n - 1) at he
    rw [expFamily_zero_left, Nat.Coprime, Nat.gcd_zero_left] at he
    have h4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 2 ≤ n)
    omega
  rw [isZeroAPN_monomialFun_iff (expFamily_pos (by omega) k)]; intro x hx
  have hstep := frobenius_step_expFamily (by omega : 1 ≤ l) k x
  rw [hx, zero_pow (pow_ne_zero k two_ne_zero), add_zero] at hstep
  rcases mul_eq_zero.mp hstep.symm with hpow | hhom
  · have hmem := mem_frobeniusPow_gcd_of_add_pow_eq_zero (by omega) hpow
    rw [mul_comm l k, hkl.gcd_eq_one] at hmem
    exact eq_zero_or_eq_one_of_mem_frobeniusPow_one hmem
  · exact eq_zero_or_eq_one_of_pow_eq_add_one_pow (by omega) he (eq_zero_of_pow_eq_zero hhom)

/-! ### Frobenius subfield cascade, $l = 1$ counterexample, and infinite dimensions -/

private theorem exists_pow_eq_of_homog_eq_zero {n : ℕ} :
    ∀ {m : ℕ}, 1 ≤ m → ∀ (k : ℕ) {x : GaloisField 2 n},
      x ^ expFamily m k + (x + 1) ^ expFamily m k = 0 →
      ∃ j ∈ Finset.Icc 2 m, x + x ^ (2 ^ (j * k)) = 0
  | 0, hm, _, _, _ => by omega
  | 1, _, k, x, hx => by
    rw [expFamily_one_left, pow_one, pow_one] at hx
    exact False.elim <| one_ne_zero <|
      (by rw [add_self_galoisField_two, zero_add] : (1 : GaloisField 2 n) = (x + x) + 1).trans <|
        (by abel : (x + x) + 1 = x + (x + 1)).trans hx
  | m + 2, _, k, x, hx => by
    have hstep := frobenius_step_expFamily_homog (by omega : 1 ≤ m + 2) k x
    rw [hx, zero_pow (pow_ne_zero k two_ne_zero), add_zero] at hstep
    rcases mul_eq_zero.mp hstep.symm with htop | hrec
    · exact ⟨m + 2, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, htop⟩
    · obtain ⟨j, hj, hjx⟩ :=
        exists_pow_eq_of_homog_eq_zero (by omega : 1 ≤ m + 1) k (eq_zero_of_pow_eq_zero hrec)
      exact ⟨j, Finset.Icc_subset_Icc_right (by omega) hj, hjx⟩

/-- For $0 < n$ and $2 \le l$, every root $x \in \mathbb{F}_{2^n}$ of
$x^{e(l, k)} + (x + 1)^{e(l, k)} + 1 = 0$ lies in the Frobenius subfield
$\mathbb{F}_{2^{\gcd(jk, n)}}$ for some $j \in \{2, \dots, l\}$. -/
theorem corCascade_mem_frobeniusPow {n l k : ℕ} (hn : 0 < n) (hl : 2 ≤ l)
    {x : GaloisField 2 n} (hx : x ^ expFamily l k + (x + 1) ^ expFamily l k + 1 = 0) :
    ∃ j ∈ Finset.Icc 2 l,
      x ∈ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) (Nat.gcd (j * k) n) := by
  have hstep := frobenius_step_expFamily (by omega : 1 ≤ l) k x
  rw [hx, zero_pow (pow_ne_zero k two_ne_zero), add_zero] at hstep
  rcases mul_eq_zero.mp hstep.symm with htop | hrec
  · exact ⟨l, Finset.mem_Icc.mpr ⟨hl, le_rfl⟩, mem_frobeniusPow_gcd_of_add_pow_eq_zero hn htop⟩
  · obtain ⟨j, hj, hjx⟩ :=
      exists_pow_eq_of_homog_eq_zero (by omega : 1 ≤ l - 1) k (eq_zero_of_pow_eq_zero hrec)
    exact ⟨j, Finset.Icc_subset_Icc_right (by omega) hj,
      mem_frobeniusPow_gcd_of_add_pow_eq_zero hn hjx⟩

/-- For $2 \le l$, if $\gcd(jk, n) = 1$ for every $j \in \{2, \dots, l\}$, then
$x \mapsto x^{e(l, k)}$ is $0$-APN over $\mathbb{F}_{2^n}$. -/
theorem isZeroAPN_of_forall_coprime {n l k : ℕ} (hl : 2 ≤ l)
    (hcop : ∀ j ∈ Finset.Icc 2 l, Nat.Coprime (j * k) n) :
    IsZeroAPN (monomialFun n (expFamily l k)) := by
  have h2 : Nat.Coprime (2 * k) n := hcop 2 (Finset.mem_Icc.mpr ⟨le_rfl, hl⟩)
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.Coprime, Nat.gcd_zero_right] at h2; omega
    · exact hn
  rw [isZeroAPN_monomialFun_iff (expFamily_pos (by omega) k)]; intro x hx
  obtain ⟨j, hj, hmem⟩ := corCascade_mem_frobeniusPow hn hl hx
  rw [(hcop j hj).gcd_eq_one] at hmem
  exact eq_zero_or_eq_one_of_mem_frobeniusPow_one hmem

/-- At $l = 1$, $k = 1$, and $n = 2$, the condition $\gcd(jk, n) = 1$ for all
$j \in \{2, \dots, l\}$ holds vacuously while $x^{e(1, 1)} + (x + 1)^{e(1, 1)} + 1 = 0$ has
solutions with no $j \in \{2, \dots, 1\}$ and $x \mapsto x^{e(1, 1)}$ is not $0$-APN over
$\mathbb{F}_{2^2}$. -/
theorem corCascade_counterexample_l_eq_one :
    (∀ j ∈ Finset.Icc 2 1, Nat.Coprime (j * 1) 2) ∧
    (∃ x : GaloisField 2 2,
      x ^ expFamily 1 1 + (x + 1) ^ expFamily 1 1 + 1 = 0 ∧
      ¬ ∃ j ∈ Finset.Icc 2 1,
        x ∈ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 2) (Nat.gcd (j * 1) 2)) ∧
    ¬ IsZeroAPN (monomialFun 2 (expFamily 1 1)) := by
  refine ⟨by simp, ⟨0, ?_, by simp⟩, fun h0 ↦ ?_⟩
  · rw [expFamily_one_left, pow_one, pow_one, zero_add, zero_add, add_self_galoisField_two]
  · rw [isZeroAPN_monomialFun_iff (expFamily_pos Nat.one_pos 1)] at h0
    obtain ⟨z, hz0, hz1⟩ := exists_ne_zero_ne_one_of_two_le (le_rfl : 2 ≤ 2)
    have hz : z ^ expFamily 1 1 + (z + 1) ^ expFamily 1 1 + 1 = 0 := by
      rw [expFamily_one_left, pow_one, pow_one]
      exact (by abel : z + (z + 1) + 1 = (z + z) + (1 + 1)).trans
        (by rw [add_self_galoisField_two, add_self_galoisField_two, zero_add])
    exact (h0 z hz).elim hz0 hz1

/-- For $0 < n$, the length-$1$ monomial $x \mapsto x^{e(1, k)} = x$ is $0$-APN over
$\mathbb{F}_{2^n}$ if and only if $n = 1$. -/
theorem isZeroAPN_expFamily_one_iff {n k : ℕ} (hn : 0 < n) :
    IsZeroAPN (monomialFun n (expFamily 1 k)) ↔ n = 1 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · by_contra hn1
    rw [isZeroAPN_monomialFun_iff (expFamily_pos Nat.one_pos k)] at h0
    obtain ⟨z, hz0, hz1⟩ := exists_ne_zero_ne_one_of_two_le (by omega : 2 ≤ n)
    have hz : z ^ expFamily 1 k + (z + 1) ^ expFamily 1 k + 1 = 0 := by
      rw [expFamily_one_left, pow_one, pow_one]
      exact (by abel : z + (z + 1) + 1 = (z + z) + (1 + 1)).trans
        (by rw [add_self_galoisField_two, add_self_galoisField_two, zero_add])
    exact (h0 z hz).elim hz0 hz1
  · rintro rfl
    exact isZeroAPN_of_eq_one _

/-- Subfield monotonicity of $0$-APN monomials: if $0 < m$, $0 < n$, $0 < d$, and $m \mid n$, then
$0$-APN-ness of $x \mapsto x^d$ over $\mathbb{F}_{2^n}$ implies $0$-APN-ness over
$\mathbb{F}_{2^m}$. -/
theorem isZeroAPN_monomialFun_of_dvd {m n d : ℕ} (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    (hmn : m ∣ n) (h0 : IsZeroAPN (monomialFun n d)) :
    IsZeroAPN (monomialFun m d) := by
  have hdvd : Module.finrank (ZMod 2) (GaloisField 2 m) ∣
      Module.finrank (ZMod 2) (GaloisField 2 n) := by
    rwa [GaloisField.finrank 2 hm.ne', GaloisField.finrank 2 hn.ne']
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd
  rw [isZeroAPN_monomialFun_iff hd] at h0 ⊢
  intro x hx
  have hfx : (f x) ^ d + (f x + 1) ^ d + 1 = 0 := by
    calc
      (f x) ^ d + (f x + 1) ^ d + 1 = f (x ^ d + (x + 1) ^ d + 1) := by simp
      _ = 0 := by rw [hx, map_zero]
  rcases h0 (f x) hfx with h0' | h1'
  · exact Or.inl (f.injective (h0'.trans (map_zero f).symm))
  · exact Or.inr (f.injective (h1'.trans (map_one f).symm))

/-- Subfield cascade characterization of $0$-APN-ness for $x \mapsto x^{e(l, k)}$: for $0 < n$ and
$2 \le l$, $x \mapsto x^{e(l, k)}$ is $0$-APN over $\mathbb{F}_{2^n}$ if and only if it is $0$-APN
over $\mathbb{F}_{2^{\gcd(jk, n)}}$ for every $j \in \{2, \dots, l\}$. -/
theorem isZeroAPN_expFamily_iff_forall_gcd {n l k : ℕ} (hn : 0 < n) (hl : 2 ≤ l) :
    IsZeroAPN (monomialFun n (expFamily l k)) ↔
      ∀ j ∈ Finset.Icc 2 l, IsZeroAPN (monomialFun (Nat.gcd (j * k) n) (expFamily l k)) := by
  have hd : 0 < expFamily l k := expFamily_pos (by omega) k
  refine ⟨fun h0 j _ ↦ isZeroAPN_monomialFun_of_dvd (Nat.gcd_pos_of_pos_right _ hn) hn hd
    (Nat.gcd_dvd_right _ _) h0, fun hall ↦ ?_⟩
  rw [isZeroAPN_monomialFun_iff hd]
  intro x hx
  obtain ⟨j, hj, hmem⟩ := corCascade_mem_frobeniusPow hn hl hx
  set m := Nat.gcd (j * k) n
  let E := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) m
  have hm_dvd : m ∣ Module.finrank (ZMod 2) (GaloisField 2 n) := by
    rw [GaloisField.finrank 2 hn.ne']
    exact Nat.gcd_dvd_right _ _
  have hcard : Nat.card E = 2 ^ m := by
    rw [IntermediateField.natCard_frobeniusPow_of_dvd hm_dvd, Nat.card_zmod]
  let φ : E ≃ₐ[ZMod 2] GaloisField 2 m := GaloisField.algEquivGaloisField 2 m hcard
  let y : E := ⟨x, hmem⟩
  have hy : y ^ expFamily l k + (y + 1) ^ expFamily l k + 1 = 0 := by
    apply Subtype.ext
    simpa [y] using hx
  have hφy : (φ y) ^ expFamily l k + (φ y + 1) ^ expFamily l k + 1 = 0 := by
    calc
      (φ y) ^ expFamily l k + (φ y + 1) ^ expFamily l k + 1
        = φ (y ^ expFamily l k + (y + 1) ^ expFamily l k + 1) := by simp
      _ = 0 := by rw [hy, map_zero]
  rcases (isZeroAPN_monomialFun_iff hd).mp (hall j hj) (φ y) hφy with h0 | h1
  · exact Or.inl (congrArg Subtype.val (φ.injective (h0.trans (map_zero φ).symm)))
  · exact Or.inr (congrArg Subtype.val (φ.injective (h1.trans (map_one φ).symm)))

/-- For every $2 \le l$ and $0 < k$, there are infinitely many positive dimensions $n$ over which
$x \mapsto x^{e(l, k)}$ is $0$-APN. -/
theorem infinite_zeroAPN_dimensions {l k : ℕ} (hl : 2 ≤ l) (hk : 0 < k) :
    {n : ℕ | 0 < n ∧ IsZeroAPN (monomialFun n (expFamily l k))}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun B ↦ ?_
  obtain ⟨p, hgt, hp⟩ := Nat.exists_infinite_primes (max B (l * k) + 1)
  have hB : B < p := lt_of_le_of_lt (le_max_left B (l * k)) (by omega)
  have hlk : l * k < p := lt_of_le_of_lt (le_max_right B (l * k)) (by omega)
  refine ⟨p, ⟨hp.pos, isZeroAPN_of_forall_coprime hl fun j hj ↦ ?_⟩, hB⟩
  have hb := Finset.mem_Icc.mp hj
  have hjk_lt : j * k < p := lt_of_le_of_lt (Nat.mul_le_mul_right k hb.2) hlk
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  exact fun hdvd ↦ Nat.not_le_of_gt hjk_lt (Nat.le_of_dvd (Nat.mul_pos (by omega) hk) hdvd)

/-! ### Divisibility refinement for $\gcd(kl, n) \le 2$ and characterization of $e(3, 2) = 21$ -/

/-- If $0 < n$, $\gcd(kl, n) \le 2$, $\gcd(e(l - 1, k), 2^n - 1) = 1$, and $3 \mid e(l, k)$, then
$x \mapsto x^{e(l, k)}$ is $0$-APN over $\mathbb{F}_{2^n}$. -/
theorem isZeroAPN_expFamily_of_gcd_le_two {n l k : ℕ} (hn : 0 < n)
    (hkl : Nat.gcd (k * l) n ≤ 2) (he : Nat.Coprime (expFamily (l - 1) k) (2 ^ n - 1))
    (h3 : 3 ∣ expFamily l k) : IsZeroAPN (monomialFun n (expFamily l k)) := by
  rcases eq_or_ne n 1 with rfl | hn1
  · exact isZeroAPN_of_eq_one _
  rcases eq_or_ne l 0 with rfl | hl0
  · rw [mul_zero, Nat.gcd_zero_left] at hkl
    have hn_eq : n = 2 := by omega
    subst hn_eq
    change Nat.Coprime (expFamily 0 k) (2 ^ 2 - 1) at he
    rw [expFamily_zero_left, Nat.Coprime, Nat.gcd_zero_left] at he; omega
  rcases eq_or_ne l 1 with rfl | hl1
  · rw [expFamily_one_left] at h3; omega
  rw [isZeroAPN_monomialFun_iff (expFamily_pos (by omega) k)]; intro x hx
  have hstep := frobenius_step_expFamily (by omega : 1 ≤ l) k x
  rw [hx, zero_pow (pow_ne_zero k two_ne_zero), add_zero] at hstep
  rcases mul_eq_zero.mp hstep.symm with htop | hhom
  · have hmem := mem_frobeniusPow_gcd_of_add_pow_eq_zero hn htop
    have hgpos : 0 < Nat.gcd (l * k) n := Nat.gcd_pos_of_pos_right _ hn
    have hgle : Nat.gcd (l * k) n ≤ 2 := by rwa [mul_comm]
    rcases (by omega : Nat.gcd (l * k) n = 1 ∨ Nat.gcd (l * k) n = 2) with hg1 | hg2
    · rw [hg1] at hmem; exact eq_zero_or_eq_one_of_mem_frobeniusPow_one hmem
    · rw [hg2, IntermediateField.mem_frobeniusPow, Nat.card_zmod] at hmem
      by_contra! hne
      rcases hne with ⟨hx0, hx1⟩
      have hx1' : x + 1 ≠ 0 := fun h0 ↦ hx1 (eq_of_add_eq_zero h0)
      have hx3 : x ^ 3 = 1 := pow_pred_eq_one_of_pow_eq_self hx0 hmem
      have hy3 : (x + 1) ^ 3 = 1 :=
        pow_pred_eq_one_of_pow_eq_self hx1' (by rw [show 3 + 1 = 2 ^ 2 from rfl,
          add_pow_char_pow, one_pow, hmem])
      rcases h3 with ⟨q, hq⟩
      rw [hq, pow_mul, pow_mul, hx3, hy3, one_pow, add_self_galoisField_two, zero_add] at hx
      exact one_ne_zero hx
  · exact eq_zero_or_eq_one_of_pow_eq_add_one_pow hn he (eq_zero_of_pow_eq_zero hhom)

private theorem expFamily_three_two : expFamily 3 2 = 21 := by
  rw [expFamily_succ_left, expFamily_succ_left, expFamily_one_left]; norm_num

/-- For $0 < n$, the monomial $x \mapsto x^{e(3, 2)} = x^{21}$ is $0$-APN over $\mathbb{F}_{2^n}$
if and only if $6 \nmid n$. -/
theorem isZeroAPN_expFamily_three_two_iff {n : ℕ} (hn : 0 < n) :
    IsZeroAPN (monomialFun n (expFamily 3 2)) ↔ ¬ 6 ∣ n := by
  constructor
  · intro h0 h6
    have hdvd63 : 63 ∣ 2 ^ n - 1 := by
      have hg := Nat.pow_sub_one_gcd_pow_sub_one 2 6 n
      rw [Nat.gcd_eq_left h6] at hg
      have hd := Nat.gcd_dvd_right (2 ^ 6 - 1) (2 ^ n - 1)
      rwa [hg] at hd
    rcases dvd_trans (by norm_num : 9 ∣ 63) hdvd63 with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      have := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_dvd hn h6); omega
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 n)ˣ)
    have hord : orderOf g = 2 ^ n - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, GaloisField.card 2 n hn.ne']
    let u : (GaloisField 2 n)ˣ := g ^ q
    have hu9 : u ^ 9 = 1 := by rw [← pow_mul, mul_comm, ← hq, ← hord, pow_orderOf_eq_one]
    have hu3_ne : u ^ 3 ≠ 1 := fun hu3 ↦ by
      have hdvd : orderOf g ∣ 3 * q := orderOf_dvd_of_pow_eq_one (by rwa [mul_comm, pow_mul])
      have := Nat.le_of_dvd (by omega) (hord.trans hq ▸ hdvd); omega
    let x : GaloisField 2 n := (u : GaloisField 2 n)
    have hx9 : x ^ 9 = 1 := by rw [← Units.val_pow_eq_pow_val, hu9, Units.val_one]
    have hx3_ne : x ^ 3 ≠ 1 := fun h3 ↦
      hu3_ne (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact h3))
    have hx6 : x ^ 6 + x ^ 3 + 1 = 0 := by
      have hf : (x ^ 3 + 1) * (x ^ 6 + x ^ 3 + 1) =
          (x ^ 9 - 1) + 2 * (x ^ 6 + x ^ 3 + 1) := by ring
      rw [hx9, sub_self, two_mul_eq_zero_gf, add_zero] at hf
      exact (mul_eq_zero.mp hf).resolve_left fun h ↦ hx3_ne (eq_of_add_eq_zero h)
    have hx16 : x ^ 16 = x ^ 4 + x := by
      have h16 : x ^ 16 - (x ^ 4 + x) =
          x ^ 7 * (x ^ 9 - 1) + x * (x ^ 6 + x ^ 3 + 1) - 2 * (x ^ 4 + x) := by ring
      rw [hx9, sub_self, hx6, two_mul_eq_zero_gf, mul_zero, mul_zero, zero_add, sub_zero] at h16
      exact sub_eq_zero.mp h16
    have hx21 : x ^ 21 = x ^ 3 := by
      rw [show 21 = 9 * 2 + 3 from rfl, pow_add, pow_mul, hx9, one_pow, one_mul]
    have hy21 : (x + 1) ^ 21 = x ^ 3 + 1 := by
      rw [show (x + 1) ^ 21 = (x + 1) ^ (2 ^ 4) * (x + 1) ^ (2 ^ 2) * (x + 1) by ring,
        add_pow_char_pow, add_pow_char_pow, one_pow, one_pow,
        show (x ^ (2 ^ 4) + 1) * (x ^ (2 ^ 2) + 1) * (x + 1) =
          (x ^ 16 + 1) * (x ^ 4 + 1) * (x + 1) by ring, hx16]
      have hred : (x ^ 4 + x + 1) * (x ^ 4 + 1) * (x + 1) = (x ^ 9 - 1) +
          (x ^ 2 + 1) * (x ^ 6 + x ^ 3 + 1) + (x ^ 3 + 1) + 2 * (x ^ 5 + x ^ 4 - x ^ 3 + x) := by
        ring
      rw [hred, hx9, sub_self, hx6, two_mul_eq_zero_gf, mul_zero, zero_add, zero_add, add_zero]
    have hroot : x ^ expFamily 3 2 + (x + 1) ^ expFamily 3 2 + 1 = 0 := by
      rw [expFamily_three_two, hx21, hy21]
      exact (by abel : x ^ 3 + (x ^ 3 + 1) + 1 = (x ^ 3 + x ^ 3) + (1 + 1)).trans
        (by rw [add_self_galoisField_two, add_self_galoisField_two, zero_add])
    exact ((isZeroAPN_monomialFun_iff (expFamily_pos (by omega) 2)).mp h0 x hroot).elim
      u.ne_zero fun h1 ↦ hx3_ne (by rw [h1, one_pow])
  · intro hnot6
    rw [isZeroAPN_monomialFun_iff (expFamily_pos (by omega) 2)]; intro x hx
    obtain ⟨j, hj, hmem⟩ := corCascade_mem_frobeniusPow hn (by omega : 2 ≤ 3) hx
    have hj_bounds := Finset.mem_Icc.mp hj
    have hm_pos : 0 < Nat.gcd (j * 2) n := Nat.gcd_pos_of_pos_right _ hn
    have hcases : Nat.gcd (j * 2) n ∣ 4 ∨ Nat.gcd (j * 2) n = 3 := by
      rcases (by omega : j = 2 ∨ j = 3) with rfl | rfl
      · exact Or.inl (Nat.gcd_dvd_left 4 n)
      · generalize hm_eq : Nat.gcd (3 * 2) n = m at hm_pos ⊢
        have hm6 : m ∣ 6 := hm_eq ▸ Nat.gcd_dvd_left 6 n
        have hm_ne6 : m ≠ 6 := fun h6 ↦ hnot6 (h6 ▸ hm_eq ▸ Nat.gcd_dvd_right 6 n)
        have hm_le6 : m ≤ 6 := Nat.le_of_dvd (by omega) hm6
        rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨4, rfl⟩
        · exact Or.inl ⟨2, rfl⟩
        · exact Or.inr rfl
        all_goals norm_num at hm6
    by_contra! hne
    rcases hne with ⟨hx0, hx1⟩
    have hx1' : x + 1 ≠ 0 := fun h0 ↦ hx1 (eq_of_add_eq_zero h0)
    rw [expFamily_three_two] at hx
    rcases hcases with hm4 | hm3
    · have hmem4 : x ∈ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) 4 :=
        IntermediateField.frobeniusPow_le_of_dvd hm4 hmem
      rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod] at hmem4
      have hx15 : x ^ 15 = 1 := pow_pred_eq_one_of_pow_eq_self hx0 hmem4
      have hy15 : (x + 1) ^ 15 = 1 :=
        pow_pred_eq_one_of_pow_eq_self hx1' (by rw [show 15 + 1 = 2 ^ 4 from rfl,
          add_pow_char_pow, one_pow, hmem4])
      rw [show 21 = 15 + 6 from rfl, pow_add, pow_add, hx15, hy15, one_mul, one_mul] at hx
      have h6_id : x ^ 6 + (x + 1) ^ 6 + 1 = x ^ 2 * (x + 1) ^ 2 := by
        have hpow6 : (x + 1) ^ 6 = (x + 1) ^ (2 ^ 2) * (x + 1) ^ (2 ^ 1) := by ring
        rw [hpow6, add_pow_char_pow, add_pow_char_pow, one_pow, one_pow]
        have hring : x ^ 6 + (x ^ (2 ^ 2) + 1) * (x ^ (2 ^ 1) + 1) + 1 =
            x ^ 2 * (x + 1) ^ 2 + 2 * (x ^ 6 + 1 - x ^ 3) := by ring
        rw [hring, two_mul_eq_zero_gf, add_zero]
      rw [h6_id] at hx
      exact mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 hx1') hx
    · rw [hm3, IntermediateField.mem_frobeniusPow, Nat.card_zmod] at hmem
      have hx7 : x ^ 7 = 1 := pow_pred_eq_one_of_pow_eq_self hx0 hmem
      have hy7 : (x + 1) ^ 7 = 1 :=
        pow_pred_eq_one_of_pow_eq_self hx1' (by rw [show 7 + 1 = 2 ^ 3 from rfl,
          add_pow_char_pow, one_pow, hmem])
      rw [show 21 = 7 * 3 from rfl, pow_mul, pow_mul, hx7, hy7, one_pow,
        add_self_galoisField_two, zero_add] at hx
      exact one_ne_zero hx

/-! ### Image cardinalities, permutations, $3$-to-$1$ mappings, and APN witnesses -/

private theorem gcd_mul_left_of_coprime {a b c : ℕ} (hcb : Nat.Coprime c b) :
    Nat.gcd (c * a) b = Nat.gcd a b :=
  (Nat.gcd_greatest ((Nat.gcd_dvd_left a b).trans (Nat.dvd_mul_left a c))
    (Nat.gcd_dvd_right a b) fun _ hda hdb ↦
    Nat.dvd_gcd ((hcb.of_dvd_right hdb).symm.dvd_of_dvd_mul_left hda) hdb).symm

/-- If $\gcd(k, n) = 1$, then $\gcd(e(l, k), 2^n - 1) = 2^{\gcd(l, n)} - 1$. -/
theorem gcd_expFamily_two_pow_sub_one {l k n : ℕ} (hk : Nat.Coprime k n) :
    Nat.gcd (expFamily l k) (2 ^ n - 1) = 2 ^ Nat.gcd l n - 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [Nat.Coprime, Nat.gcd_zero_left] at hk; subst hk; simp
  · have hcop2 : Nat.Coprime (2 ^ k - 1) (2 ^ n - 1) := by
      rw [Nat.Coprime, Nat.pow_sub_one_gcd_pow_sub_one, hk.gcd_eq_one, pow_one]
    calc
      Nat.gcd (expFamily l k) (2 ^ n - 1)
        = Nat.gcd ((2 ^ k - 1) * expFamily l k) (2 ^ n - 1) :=
            (gcd_mul_left_of_coprime hcop2).symm
      _ = Nat.gcd (2 ^ (l * k) - 1) (2 ^ n - 1) := by rw [two_pow_sub_one_mul_expFamily]
      _ = 2 ^ Nat.gcd (l * k) n - 1 := Nat.pow_sub_one_gcd_pow_sub_one 2 (l * k) n
      _ = 2 ^ Nat.gcd l n - 1 := by rw [mul_comm l k, gcd_mul_left_of_coprime hk]

/-- For $0 < n$, $0 < l$, and $\gcd(k, n) = 1$, the monomial polynomial
$X^{e(l, k)} \in \mathbb{F}_{2^n}[X]$ is a permutation polynomial if and only if
$\gcd(l, n) = 1$. -/
theorem isPermutation_X_pow_expFamily_iff {n l k : ℕ} (hn : 0 < n) (hl : 0 < l)
    (hk : Nat.Coprime k n) :
    (X ^ expFamily l k : (GaloisField 2 n)[X]).IsPermutation ↔ Nat.Coprime l n := by
  rw [FiniteField.isPermutation_X_pow_iff (expFamily_pos hl k),
    GaloisField.card 2 n hn.ne', Nat.Coprime, gcd_expFamily_two_pow_sub_one hk, Nat.Coprime]
  have hge1 : 1 ≤ 2 ^ Nat.gcd l n := Nat.one_le_two_pow
  refine ⟨fun h1 ↦ Nat.pow_right_injective (by omega : 2 ≤ 2)
    (by omega : 2 ^ Nat.gcd l n = 2 ^ 1), fun h1 ↦ ?_⟩
  rw [h1]; rfl

/-- For $0 < n$, $0 < l$, and $\gcd(k, n) = 1$, the monomial function
$x \mapsto x^{e(l, k)}$ on $\mathbb{F}_{2^n}$ is bijective if and only if $\gcd(l, n) = 1$. -/
theorem bijective_monomialFun_expFamily_iff {n l k : ℕ} (hn : 0 < n) (hl : 0 < l)
    (hk : Nat.Coprime k n) :
    Function.Bijective (monomialFun n (expFamily l k)) ↔ Nat.Coprime l n := by
  rw [← isPermutation_X_pow_expFamily_iff hn hl hk, Polynomial.isPermutation_iff]
  rw [show (fun x : GaloisField 2 n ↦ (X ^ expFamily l k : (GaloisField 2 n)[X]).eval x) =
    monomialFun n (expFamily l k) by funext x; simp]

private theorem natCard_pow_fiber_eq_gcd {F : Type*} [Field F] [Finite F] {d : ℕ}
    (hd : 0 < d) {y : F} (hy : y ≠ 0) (hex : ∃ x : F, x ^ d = y) :
    Nat.card {x : F // x ^ d = y} = Nat.gcd d (Nat.card F - 1) := by
  set g := Nat.gcd d (Nat.card F - 1)
  have hcard_gt : 1 < Nat.card F := Finite.one_lt_card
  have hg0 : 1 ≤ g := Nat.gcd_pos_of_pos_right d (by omega)
  have hker_g : Nat.card {u : F // u ^ g = 1} = g := FiniteField.natCard_pow_fiber_of_exists hg0
    (Nat.gcd_dvd_right d (Nat.card F - 1)) one_ne_zero ⟨1, one_pow g⟩
  have hiff : ∀ u : F, u ^ d = 1 ↔ u ^ g = 1 := fun u ↦ by
    by_cases hu : u = 0
    · subst hu; simp [zero_pow hd.ne', zero_pow (by omega : g ≠ 0)]
    · let v : Fˣ := Units.mk0 u hu
      rw [show u ^ d = 1 ↔ v ^ d = 1 by simp [Units.ext_iff, v],
        show u ^ g = 1 ↔ v ^ g = 1 by simp [Units.ext_iff, v]]
      refine ⟨fun hvd ↦ ?_, fun hvg ↦ ?_⟩
      · have hv_card : v ^ (Nat.card F - 1) = 1 := by
          let _ := Fintype.ofFinite F
          rw [Nat.card_eq_fintype_card]
          exact Units.ext ((Units.val_pow_eq_pow_val v _).trans
            (FiniteField.pow_card_sub_one_eq_one u hu))
        exact orderOf_dvd_iff_pow_eq_one.mp
          (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hvd) (orderOf_dvd_of_pow_eq_one hv_card))
      · rcases Nat.gcd_dvd_left d (Nat.card F - 1) with ⟨c, hc⟩; rw [hc, pow_mul, hvg, one_pow]
  have hker_d : Nat.card {u : F // u ^ d = 1} = g :=
    hker_g ▸ Nat.card_congr (Equiv.subtypeEquivRight hiff)
  rcases hex with ⟨x₀, hx₀⟩
  have hx₀0 : x₀ ≠ 0 := fun h0 ↦ hy (by rw [← hx₀, h0, zero_pow hd.ne'])
  exact hker_d ▸ Nat.card_congr
    { toFun := fun (x : {x : F // x ^ d = y}) ↦ (⟨x₀⁻¹ * x.1, by
        rw [mul_pow, inv_pow, x.2, ← hx₀, inv_mul_cancel₀ (pow_ne_zero d hx₀0)]⟩ :
        {u : F // u ^ d = 1})
      invFun := fun u ↦ ⟨x₀ * u.1, by rw [mul_pow, hx₀, u.2, mul_one]⟩
      left_inv := fun x ↦ Subtype.ext (mul_inv_cancel_left₀ hx₀0 x.1)
      right_inv := fun u ↦ Subtype.ext (inv_mul_cancel_left₀ hx₀0 u.1) }

/-- For $0 < n$, $0 < l$, and $\gcd(k, n) = 1$, the monomial function
$x \mapsto x^{e(l, k)}$ is $3$-to-$1$ onto its nonzero image in $\mathbb{F}_{2^n}^\times$ if and
only if $\gcd(l, n) = 2$. -/
theorem three_to_one_monomialFun_expFamily_iff {n l k : ℕ} (hn : 0 < n) (hl : 0 < l)
    (hk : Nat.Coprime k n) :
    (∀ y : GaloisField 2 n, y ≠ 0 →
      (∃ x : GaloisField 2 n, monomialFun n (expFamily l k) x = y) →
      Nat.card {x : GaloisField 2 n // monomialFun n (expFamily l k) x = y} = 3) ↔
    Nat.gcd l n = 2 := by
  have hd : 0 < expFamily l k := expFamily_pos hl k
  refine ⟨fun h3 ↦ ?_, fun hgcd y hy hex ↦ ?_⟩
  · have h1 := h3 1 one_ne_zero ⟨1, by simp⟩
    simp only [monomialFun_apply] at h1
    rw [natCard_pow_fiber_eq_gcd hd one_ne_zero ⟨1, one_pow _⟩,
      GaloisField.card 2 n hn.ne', gcd_expFamily_two_pow_sub_one hk] at h1
    have hge1 : 1 ≤ 2 ^ Nat.gcd l n := Nat.one_le_two_pow
    exact Nat.pow_right_injective (by omega : 2 ≤ 2) (by omega : 2 ^ Nat.gcd l n = 2 ^ 2)
  · simp only [monomialFun_apply] at hex ⊢
    rw [natCard_pow_fiber_eq_gcd hd hy hex, GaloisField.card 2 n hn.ne',
      gcd_expFamily_two_pow_sub_one hk, hgcd]; rfl

/-- When $2^n - 1 \mid d$ and $0 < d$, the indicator monomial $x \mapsto x^d$ over
$\mathbb{F}_{2^n}$ ($0 < n$) is always $0$-APN. -/
theorem isZeroAPN_monomialFun_of_two_pow_sub_one_dvd {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hdvd : 2 ^ n - 1 ∣ d) : IsZeroAPN (monomialFun n d) := by
  let _ := Fintype.ofFinite (GaloisField 2 n)
  have hc : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 n hn.ne'
  rcases hdvd with ⟨q, rfl⟩
  rw [isZeroAPN_monomialFun_iff hd]
  intro x hx
  by_contra! hne
  rcases hne with ⟨hx0, hx1⟩
  have hx1' : x + 1 ≠ 0 := fun h0 ↦ hx1 (eq_of_add_eq_zero h0)
  have hpow_x : x ^ (2 ^ n - 1) = 1 :=
    hc ▸ FiniteField.pow_card_sub_one_eq_one x hx0
  have hpow_x1 : (x + 1) ^ (2 ^ n - 1) = 1 :=
    hc ▸ FiniteField.pow_card_sub_one_eq_one (x + 1) hx1'
  rw [pow_mul, pow_mul, hpow_x, hpow_x1, one_pow,
    add_self_galoisField_two, zero_add] at hx
  exact one_ne_zero hx

/-- If $3 \le m$, $m \mid n$, $0 < n$, $0 < d$, and $2^m - 1 \mid d$, then $x \mapsto x^d$ is
never APN over $\mathbb{F}_{2^n}$ (whereas at $m = 2$, $x^3$ is APN). -/
theorem not_isAPN_monomialFun_of_two_pow_sub_one_dvd {m n d : ℕ} (hm : 3 ≤ m) (hn : 0 < n)
    (hmn : m ∣ n) (hdvd : 2 ^ m - 1 ∣ d) :
    ¬ Function.IsAPN (monomialFun n d) := by
  classical
  intro hapn
  have h1apn := isAPN_monomialFun_iff_isPointAPN_one.mp hapn
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 m) ∣
      Module.finrank (ZMod 2) (GaloisField 2 n) := by
    rwa [GaloisField.finrank 2 (by omega), GaloisField.finrank 2 hn.ne']
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hfin
  let _ := Fintype.ofFinite (GaloisField 2 m)
  have hcard : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 m (by omega)
  have h8 : 8 ≤ Fintype.card (GaloisField 2 m) := by
    rw [hcard]; exact Nat.pow_le_pow_right Nat.zero_lt_two hm
  obtain ⟨y, hy0, hy1⟩ := exists_ne_zero_ne_one_of_two_le (by omega : 2 ≤ m)
  have hS_lt : ({0, 1, y, 1 + y} : Finset (GaloisField 2 m)).card <
      (Finset.univ : Finset (GaloisField 2 m)).card := by
    have hle4 : ({0, 1, y, 1 + y} : Finset (GaloisField 2 m)).card ≤ 4 :=
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
        (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
          (Finset.card_insert_le _ _).trans (by simp)
    rw [Finset.card_univ]; omega
  obtain ⟨z, _, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hS_lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
  rcases hz_not with ⟨hz0, hz1, hzy, hz1y⟩
  have h1yz_ne : (1 : GaloisField 2 m) + y + z ≠ 0 := fun h0 ↦
    hz1y (eq_of_add_eq_zero (by rw [add_comm]; exact h0))
  rcases hdvd with ⟨q, rfl⟩
  have hpow1 : ∀ {w : GaloisField 2 m}, w ≠ 0 → w ^ ((2 ^ m - 1) * q) = 1 := fun {w} hw ↦ by
    rw [pow_mul, ← hcard, FiniteField.pow_card_sub_one_eq_one w hw, one_pow]
  have hsum_m : (1 : GaloisField 2 m) ^ ((2 ^ m - 1) * q) + y ^ ((2 ^ m - 1) * q) +
      z ^ ((2 ^ m - 1) * q) + (1 + y + z) ^ ((2 ^ m - 1) * q) = 0 := by
    rw [one_pow, hpow1 hy0, hpow1 hz0, hpow1 h1yz_ne, add_self_galoisField_two, zero_add,
      add_self_galoisField_two]
  have hsum_n : monomialFun n ((2 ^ m - 1) * q) 1 + monomialFun n ((2 ^ m - 1) * q) (f y) +
      monomialFun n ((2 ^ m - 1) * q) (f z) +
      monomialFun n ((2 ^ m - 1) * q) (1 + f y + f z) = 0 := by
    simp only [monomialFun_apply]
    calc
      (1 : GaloisField 2 n) ^ ((2 ^ m - 1) * q) + (f y) ^ ((2 ^ m - 1) * q) +
          (f z) ^ ((2 ^ m - 1) * q) + (1 + f y + f z) ^ ((2 ^ m - 1) * q)
        = f (1 ^ ((2 ^ m - 1) * q) + y ^ ((2 ^ m - 1) * q) +
            z ^ ((2 ^ m - 1) * q) + (1 + y + z) ^ ((2 ^ m - 1) * q)) := by simp
      _ = 0 := by rw [hsum_m, map_zero]
  have hprod := isPointAPN_iff.mp h1apn (f y) (f z) hsum_n
  have hprod_m : (1 + y) * (1 + z) * (y + z) = 0 := by
    apply f.injective
    calc
      f ((1 + y) * (1 + z) * (y + z)) = (1 + f y) * (1 + f z) * (f y + f z) := by simp
      _ = f 0 := by rw [hprod, map_zero]
  rcases mul_eq_zero.mp hprod_m with h12 | hyz
  · rcases mul_eq_zero.mp h12 with h1y | h1z
    · exact hy1 (eq_of_add_eq_zero h1y).symm
    · exact hz1 (eq_of_add_eq_zero h1z).symm
  · exact hzy (eq_of_add_eq_zero hyz).symm

/-- The Gold cubic monomial $x \mapsto x^{e(2, 1)} = x^3$ is APN over $\mathbb{F}_{2^n}$ for every
dimension $n$. -/
theorem isAPN_monomialFun_expFamily_two_one (n : ℕ) :
    Function.IsAPN (monomialFun n (expFamily 2 1)) := by
  rw [isAPN_monomialFun_iff_isPointAPN_one, isPointAPN_iff]
  have he : expFamily 2 1 = 3 := by rw [expFamily_succ_left, expFamily_one_left]; norm_num
  intro y z hsum; simp only [monomialFun_apply, he] at hsum
  have hfac : (1 : GaloisField 2 n) ^ 3 + y ^ 3 + z ^ 3 + (1 + y + z) ^ 3 =
      (1 + y) * (1 + z) * (y + z) + 2 * (1 + y + z + y ^ 2 + 2 * y * z + z ^ 2 + y ^ 3 +
        y ^ 2 * z + y * z ^ 2 + z ^ 3) := by ring
  rw [two_mul_eq_zero_gf, add_zero] at hfac; rwa [← hfac]

/-- Concrete APN witness: $x \mapsto x^{e(2, 1)} = x^3$ is APN over $\mathbb{F}_{2^3}$. -/
theorem isAPN_monomialFun_three_expFamily_two_one :
    Function.IsAPN (monomialFun 3 (expFamily 2 1)) :=
  isAPN_monomialFun_expFamily_two_one 3

end Papers.arxiv_2211_13485

end
