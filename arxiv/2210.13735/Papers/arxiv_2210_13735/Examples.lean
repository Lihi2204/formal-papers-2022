module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Angelo, Max Wenqiang Xu, "A
   polynomial with a root mod $p$ for every $p$ has a real root", arXiv:2210.13735,
   https://arxiv.org/abs/2210.13735. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.Separable
public import Papers.arxiv_2210_13735.FrobeniusRoots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Brandl--Bubboloni--Hupp Example Polynomials

This module formalizes the two reducible polynomials in $\mathbb{Q}[X]$ of Brandl, Bubboloni, and
Hupp,
$$(X^2 + 1)(X^2 + 2)(X^2 - 2) \quad\text{and}\quad (X^2 + X + 1)(X^3 - 2),$$
proving under standard Lean axioms that neither polynomial has a rational root, yet both have
roots modulo every prime $p$, and establishing their exact real root counts and modular sharpness.

## Main declarations

* `Papers.«arxiv-2210.13735».examplePoly1`: the degree-$6$ monic separable reducible polynomial
  $(X^2 + 1)(X^2 + 2)(X^2 - 2) \in \mathbb{Q}[X]$, together with `not_isRoot_examplePoly1_rat`,
  `two_le_modRootCount_examplePoly1`, `two_le_modRootMultCount_examplePoly1`,
  `hasRootMod_examplePoly1`, `modRootCount_examplePoly1_eleven`, `real_rootSet_examplePoly1`,
  `ncard_real_rootSet_examplePoly1`, and `card_real_roots_examplePoly1`.
* `Papers.«arxiv-2210.13735».examplePoly2`: the degree-$5$ monic separable reducible polynomial
  $(X^2 + X + 1)(X^3 - 2) \in \mathbb{Q}[X]$, together with `not_isRoot_examplePoly2_rat`,
  `one_le_modRootCount_examplePoly2`, `one_le_modRootMultCount_examplePoly2`,
  `hasRootMod_examplePoly2`, `modRootCount_examplePoly2_five`, `real_rootSet_examplePoly2`,
  `ncard_real_rootSet_examplePoly2`, and `card_real_roots_examplePoly2`.

## Source correspondence

* Eq. (1.1) and Examples 2.3–2.4 (`arXiv:2210.13735v2`, Sections 1 and 2): formalized as
  `examplePoly1`, `examplePoly2`, `not_isRoot_examplePoly1_rat`, `not_isRoot_examplePoly2_rat`,
  `hasRootMod_examplePoly1`, and `hasRootMod_examplePoly2`.
* Multi-root sharpness remark (`arXiv:2210.13735v2`, Section 3, following Theorem 3.1): formalized
  as `two_le_modRootCount_examplePoly1`, `two_le_modRootMultCount_examplePoly1`,
  `modRootCount_examplePoly1_eleven`, `ncard_real_rootSet_examplePoly1`,
  `card_real_roots_examplePoly1`, `one_le_modRootCount_examplePoly2`,
  `one_le_modRootMultCount_examplePoly2`, `modRootCount_examplePoly2_five`,
  `ncard_real_rootSet_examplePoly2`, and `card_real_roots_examplePoly2`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_13735

open Polynomial

/-! ### 1. Shared arithmetic and polynomial helpers -/

/-- No rational number has $n$-th power equal to $2$ for $n \ge 2$. -/
private lemma rat_pow_ne_two {n : ℕ} (hn : 2 ≤ n) (q : ℚ) : q ^ n ≠ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro hq
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hrat : (q.num : ℚ) ^ (m + 2) = 2 * (q.den : ℚ) ^ (m + 2) := by
    have hdiv : ((q.num : ℚ) / q.den) ^ (m + 2) = 2 := by rwa [Rat.num_div_den]
    rw [div_pow, div_eq_iff (pow_ne_zero (m + 2) hden_ne)] at hdiv
    exact hdiv
  have hint : q.num ^ (m + 2) = 2 * (q.den : ℤ) ^ (m + 2) := by exact_mod_cast hrat
  have hdvd_num : (2 : ℤ) ∣ q.num :=
    Int.prime_two.dvd_of_dvd_pow ⟨(q.den : ℤ) ^ (m + 2), hint⟩
  obtain ⟨k, hk⟩ := hdvd_num
  have hden_sq : (q.den : ℤ) ^ (m + 2) = 2 * (2 ^ m * k ^ (m + 2)) := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
    calc
      2 * (q.den : ℤ) ^ (m + 2) = (2 * k) ^ (m + 2) := by rw [← hk, hint]
      _ = 2 * (2 * (2 ^ m * k ^ (m + 2))) := by ring
  have hdvd_den_int : (2 : ℤ) ∣ (q.den : ℤ) :=
    Int.prime_two.dvd_of_dvd_pow ⟨2 ^ m * k ^ (m + 2), hden_sq⟩
  have hdvd_num_nat : 2 ∣ q.num.natAbs := Int.ofNat_dvd_left.mp ⟨k, hk⟩
  have hdvd_den_nat : 2 ∣ q.den := Int.ofNat_dvd.mp hdvd_den_int
  exact absurd (q.reduced ▸ Nat.dvd_gcd hdvd_num_nat hdvd_den_nat) (by decide)

/-- Over any linearly ordered field, $x^2 + x + 1$ is strictly positive. -/
private lemma sq_add_self_add_one_pos {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (x : F) : 0 < x ^ 2 + x + 1 := by
  have hid : x ^ 2 + x + 1 = (x + 1 / 2) ^ 2 + 3 / 4 := by ring
  rw [hid]
  positivity

/-- For a separable rational polynomial, its real root multiset has cardinality equal to the
cardinality of its real `rootSet`. -/
private lemma card_map_real_roots_eq_ncard_rootSet {f : Polynomial ℚ} (hsep : f.Separable) :
    (f.map (algebraMap ℚ ℝ)).roots.card = (f.rootSet ℝ).ncard := by
  rw [rootSet_def, aroots_def, Set.ncard_coe_finset,
    Multiset.toFinset_card_of_nodup (nodup_roots hsep.map)]

/-- For any odd prime $p$, $2 \neq 0$ in `ZMod p`. -/
private lemma two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  rw [Ne, (by norm_cast : (2 : ZMod p) = ((2 : ℕ) : ZMod p)), ZMod.natCast_eq_zero_iff]
  intro hdvd
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)

/-- For any prime $p \neq 3$, $3 \neq 0$ in `ZMod p`. -/
private lemma three_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  rw [Ne, (by norm_cast : (3 : ZMod p) = ((3 : ℕ) : ZMod p)), ZMod.natCast_eq_zero_iff]
  intro hdvd
  exact hp3 ((Nat.dvd_prime Nat.prime_three).mp hdvd |>.resolve_left hp.ne_one)

/-- For any odd prime $p$ and nonzero $u \in \mathbb{Z}/p\mathbb{Z}$, $u \neq -u$. -/
private lemma ne_neg_self_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {u : ZMod p} (hu : u ≠ 0) :
    u ≠ -u := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro heq
  have h2u : (2 : ZMod p) * u = 0 := by linear_combination heq
  exact (mul_eq_zero.mp h2u).elim (two_ne_zero_zmod hp hp2) hu

/-- Over any commutative ring in which $2$ and $3$ are units, the polynomial
$(X^2 + 1)(X^2 + 2)(X^2 - 2)$ is separable. -/
private lemma separable_example1_of_isUnit_two_three {R : Type*} [CommRing R]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) :
    ((X ^ 2 + 1) * (X ^ 2 + 2) * (X ^ 2 - 2) : Polynomial R).Separable := by
  obtain ⟨u2, hu2⟩ := h2.exists_right_inv
  obtain ⟨u3, hu3⟩ := h3.exists_right_inv
  have hC2 : (2 : Polynomial R) * C u2 = 1 := by
    simpa [map_ofNat] using congrArg (C : R →+* Polynomial R) hu2
  have hC3 : (3 : Polynomial R) * C u3 = 1 := by
    simpa [map_ofNat] using congrArg (C : R →+* Polynomial R) hu3
  have hC4 : (4 : Polynomial R) * C u2 ^ 2 = 1 := by
    linear_combination (2 * C u2 + 1) * hC2
  have hd_sq : derivative (X ^ 2 : Polynomial R) = 2 * X := by
    simp [derivative_pow, map_ofNat]
  have hs1 : (X ^ 2 + 1 : Polynomial R).Separable := by
    refine ⟨1, -C u2 * X, ?_⟩
    rw [derivative_add, hd_sq, derivative_one, add_zero]
    linear_combination -X ^ 2 * hC2
  have hs2 : (X ^ 2 + 2 : Polynomial R).Separable := by
    refine ⟨2 * C u2 ^ 2, -C u2 ^ 2 * X, ?_⟩
    have hd2 : derivative (2 : Polynomial R) = 0 := by
      rw [← map_ofNat C 2, derivative_C]
    rw [derivative_add, hd_sq, hd2, add_zero]
    linear_combination hC4
  have hs3 : (X ^ 2 - 2 : Polynomial R).Separable := by
    refine ⟨-2 * C u2 ^ 2, C u2 ^ 2 * X, ?_⟩
    have hd2 : derivative (2 : Polynomial R) = 0 := by
      rw [← map_ofNat C 2, derivative_C]
    rw [derivative_sub, hd_sq, hd2, sub_zero]
    linear_combination hC4
  have hcop12 : IsCoprime (X ^ 2 + 1 : Polynomial R) (X ^ 2 + 2) :=
    ⟨-1, 1, by ring⟩
  have hcop13 : IsCoprime (X ^ 2 + 1 : Polynomial R) (X ^ 2 - 2) :=
    ⟨C u3, -C u3, by linear_combination hC3⟩
  have hcop23 : IsCoprime (X ^ 2 + 2 : Polynomial R) (X ^ 2 - 2) :=
    ⟨C u2 ^ 2, -C u2 ^ 2, by linear_combination hC4⟩
  exact (hs1.mul hs2 hcop12).mul hs3 (IsCoprime.mul_left hcop13 hcop23)

/-- Over any commutative ring in which $2$ and $3$ are units, the polynomial
$(X^2 + X + 1)(X^3 - 2)$ is separable. -/
private lemma separable_example2_of_isUnit_two_three {R : Type*} [CommRing R]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) :
    ((X ^ 2 + X + 1) * (X ^ 3 - 2) : Polynomial R).Separable := by
  obtain ⟨u2, hu2⟩ := h2.exists_right_inv
  obtain ⟨u3, hu3⟩ := h3.exists_right_inv
  have hC2 : (2 : Polynomial R) * C u2 = 1 := by
    simpa [map_ofNat] using congrArg (C : R →+* Polynomial R) hu2
  have hC3 : (3 : Polynomial R) * C u3 = 1 := by
    simpa [map_ofNat] using congrArg (C : R →+* Polynomial R) hu3
  have hs1 : (X ^ 2 + X + 1 : Polynomial R).Separable := by
    refine ⟨4 * C u3, -C u3 * (2 * X + 1), ?_⟩
    have hd : derivative (X ^ 2 + X + 1 : Polynomial R) = 2 * X + 1 := by
      simp [derivative_pow, map_ofNat]
    rw [hd]
    linear_combination hC3
  have hs2 : (X ^ 3 - 2 : Polynomial R).Separable := by
    refine ⟨-3 * C u2 * C u3, C u2 * C u3 * X, ?_⟩
    have hd2 : derivative (2 : Polynomial R) = 0 := by
      rw [← map_ofNat C 2, derivative_C]
    have hd : derivative (X ^ 3 - 2 : Polynomial R) = 3 * X ^ 2 := by
      rw [derivative_sub, hd2, sub_zero]
      simp [derivative_pow, map_ofNat]
    rw [hd]
    linear_combination 3 * C u3 * hC2 + hC3
  have hcop : IsCoprime (X ^ 2 + X + 1 : Polynomial R) (X ^ 3 - 2) :=
    ⟨X - 1, -1, by ring⟩
  exact hs1.mul hs2 hcop

/-! ### 2. First Brandl--Bubboloni--Hupp polynomial: $(X^2 + 1)(X^2 + 2)(X^2 - 2)$ -/

/-- First Brandl--Bubboloni--Hupp polynomial $(X^2 + 1)(X^2 + 2)(X^2 - 2) \in \mathbb{Q}[X]$. -/
@[expose]
noncomputable def examplePoly1 : Polynomial ℚ :=
  (X ^ 2 + 1) * (X ^ 2 + 2) * (X ^ 2 - 2)

/-- Definitional unfolding of `examplePoly1`. -/
theorem examplePoly1_def : examplePoly1 = (X ^ 2 + 1) * (X ^ 2 + 2) * (X ^ 2 - 2) := rfl

private noncomputable def exampleIntPoly1 : Polynomial ℤ :=
  (X ^ 2 + 1) * (X ^ 2 + 2) * (X ^ 2 - 2)

private lemma examplePoly1_eq_map_intCast :
    examplePoly1 = exampleIntPoly1.map (Int.castRingHom ℚ) := by
  simp [examplePoly1, exampleIntPoly1]

private lemma monic_X_sq_add_one_rat : (X ^ 2 + 1 : Polynomial ℚ).Monic := by
  rw [← C_1]
  exact monic_X_pow_add_C (1 : ℚ) (by decide : 2 ≠ 0)

private lemma monic_X_sq_add_two_rat : (X ^ 2 + 2 : Polynomial ℚ).Monic := by
  rw [← map_ofNat C 2]
  exact monic_X_pow_add_C (2 : ℚ) (by decide : 2 ≠ 0)

private lemma monic_X_sq_sub_two_rat : (X ^ 2 - 2 : Polynomial ℚ).Monic := by
  rw [sub_eq_add_neg, ← map_ofNat C 2, ← C_neg]
  exact monic_X_pow_add_C (-2 : ℚ) (by decide : 2 ≠ 0)

private lemma natDegree_X_sq_add_one_rat : (X ^ 2 + 1 : Polynomial ℚ).natDegree = 2 := by
  rw [← C_1]
  exact natDegree_X_pow_add_C (n := 2) (r := (1 : ℚ))

private lemma natDegree_X_sq_add_two_rat : (X ^ 2 + 2 : Polynomial ℚ).natDegree = 2 := by
  rw [← map_ofNat C 2]
  exact natDegree_X_pow_add_C (n := 2) (r := (2 : ℚ))

private lemma natDegree_X_sq_sub_two_rat : (X ^ 2 - 2 : Polynomial ℚ).natDegree = 2 := by
  rw [sub_eq_add_neg, ← map_ofNat C 2, ← C_neg]
  exact natDegree_X_pow_add_C (n := 2) (r := (-2 : ℚ))

/-- `examplePoly1` is monic. -/
theorem monic_examplePoly1 : examplePoly1.Monic := by
  rw [examplePoly1_def]
  exact (monic_X_sq_add_one_rat.mul monic_X_sq_add_two_rat).mul monic_X_sq_sub_two_rat

/-- `examplePoly1` is nonzero. -/
theorem examplePoly1_ne_zero : examplePoly1 ≠ 0 :=
  monic_examplePoly1.ne_zero

/-- `examplePoly1` has degree $6$. -/
@[simp]
theorem natDegree_examplePoly1 : examplePoly1.natDegree = 6 := by
  rw [examplePoly1_def,
    (monic_X_sq_add_one_rat.mul monic_X_sq_add_two_rat).natDegree_mul monic_X_sq_sub_two_rat,
    monic_X_sq_add_one_rat.natDegree_mul monic_X_sq_add_two_rat,
    natDegree_X_sq_add_one_rat, natDegree_X_sq_add_two_rat, natDegree_X_sq_sub_two_rat]

/-- `degree` of `examplePoly1` is $6$. -/
@[simp]
theorem degree_examplePoly1 : examplePoly1.degree = 6 := by
  rw [degree_eq_natDegree examplePoly1_ne_zero, natDegree_examplePoly1]
  rfl

/-- `examplePoly1` is reducible over $\mathbb{Q}$. -/
theorem not_irreducible_examplePoly1 : ¬ Irreducible examplePoly1 := by
  intro hirr
  rw [examplePoly1_def] at hirr
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [monic_X_sq_add_one_rat.natDegree_mul monic_X_sq_add_two_rat,
      natDegree_X_sq_add_one_rat, natDegree_X_sq_add_two_rat] at hd
    omega
  · have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_sq_sub_two_rat] at hd
    omega

/-- `examplePoly1` is separable over $\mathbb{Q}$. -/
theorem separable_examplePoly1 : examplePoly1.Separable := by
  rw [examplePoly1_def]
  exact separable_example1_of_isUnit_two_three
    (isUnit_iff_ne_zero.mpr (by norm_num)) (isUnit_iff_ne_zero.mpr (by norm_num))

/-- `examplePoly1` has no root in $\mathbb{Q}$. -/
theorem not_isRoot_examplePoly1_rat (q : ℚ) : ¬ examplePoly1.IsRoot q := by
  rw [examplePoly1_def, IsRoot.def, eval_mul, eval_mul]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one, eval_ofNat, mul_eq_zero, not_or]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · positivity
  · positivity
  · exact sub_ne_zero.mpr (rat_pow_ne_two (by decide) q)

/-- The rational root set of `examplePoly1` is empty. -/
@[simp]
theorem rat_rootSet_examplePoly1 : examplePoly1.rootSet ℚ = ∅ := by
  ext q
  simp only [mem_rootSet_of_ne examplePoly1_ne_zero, aeval_def, eval₂_eq_eval_map,
    Algebra.algebraMap_self, Polynomial.map_id, Set.mem_empty_iff_false, iff_false]
  exact not_isRoot_examplePoly1_rat q

/-- `examplePoly1` is $p$-integral at every prime $p$. -/
theorem isPIntegral_examplePoly1 {p : ℕ} (hp : p.Prime) : IsPIntegral examplePoly1 p := by
  rw [examplePoly1_eq_map_intCast]
  exact isPIntegral_map_intCast_of_prime hp

/-- Explicit modulo-$p$ reduction of `examplePoly1`. -/
theorem modPPoly_examplePoly1 (p : ℕ) :
    modPPoly examplePoly1 p = (X ^ 2 + 1) * (X ^ 2 + 2) * (X ^ 2 - 2) := by
  rw [examplePoly1_eq_map_intCast, modPPoly_map_intCast]
  simp [exampleIntPoly1]

/-- At every prime $p$, the modulo-$p$ reduction of `examplePoly1` is nonzero. -/
theorem modPPoly_examplePoly1_ne_zero {p : ℕ} (hp : p.Prime) :
    modPPoly examplePoly1 p ≠ 0 := by
  refine modPPoly_ne_zero_of_not_dvd_leadingCoeff hp (isPIntegral_examplePoly1 hp) ?_
  rw [monic_examplePoly1.leadingCoeff, Rat.num_one]
  exact fun hdvd ↦ hp.not_dvd_one (Int.ofNat_dvd.mp hdvd)

/-- At every prime $p \ge 5$, the modulo-$p$ reduction of `examplePoly1` is separable. -/
theorem separable_modPPoly_examplePoly1 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    (modPPoly examplePoly1 p).Separable := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [modPPoly_examplePoly1]
  exact separable_example1_of_isUnit_two_three
    (isUnit_iff_ne_zero.mpr (two_ne_zero_zmod hp hp2))
    (isUnit_iff_ne_zero.mpr (three_ne_zero_zmod hp hp3))

private lemma isRoot_modPPoly_examplePoly1_eq_zero (p : ℕ) (x : ZMod p) :
    (modPPoly examplePoly1 p).IsRoot x ↔
      (x ^ 2 + 1) * (x ^ 2 + 2) * (x ^ 2 - 2) = 0 := by
  rw [modPPoly_examplePoly1, IsRoot.def]
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_one, eval_ofNat]

private lemma isRoot_modPPoly_examplePoly1_iff {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    (modPPoly examplePoly1 p).IsRoot x ↔
      (x ^ 2 + 1 = 0 ∨ x ^ 2 + 2 = 0) ∨ x ^ 2 - 2 = 0 := by
  rw [isRoot_modPPoly_examplePoly1_eq_zero, mul_eq_zero, mul_eq_zero]

/-- Modulo $2$, `examplePoly1` has exactly $2$ distinct roots ($0$ and $1$). -/
theorem modRootCount_examplePoly1_two : modRootCount examplePoly1 2 = 2 := by
  have hset : {x : ZMod 2 | (modPPoly examplePoly1 2).IsRoot x} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, isRoot_modPPoly_examplePoly1_eq_zero]
    rw [← ZMod.natCast_zmod_val x]
    have hlt : x.val < 2 := ZMod.val_lt x
    generalize x.val = k at hlt ⊢
    rcases k with _ | _ | k
    · decide
    · decide
    · omega
  rw [modRootCount_def, hset, Set.ncard_univ, Nat.card_zmod]

/-- Modulo $3$, `examplePoly1` has exactly $2$ distinct roots ($1$ and $2$). -/
theorem modRootCount_examplePoly1_three : modRootCount examplePoly1 3 = 2 := by
  have hset : {x : ZMod 3 | (modPPoly examplePoly1 3).IsRoot x} = {1, 2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      isRoot_modPPoly_examplePoly1_eq_zero]
    rw [← ZMod.natCast_zmod_val x]
    have hlt : x.val < 3 := ZMod.val_lt x
    generalize x.val = k at hlt ⊢
    rcases k with _ | _ | _ | k
    · decide
    · decide
    · decide
    · omega
  rw [modRootCount_def, hset, Set.ncard_pair (by decide : (1 : ZMod 3) ≠ 2)]

/-- `examplePoly1` has at least $2$ distinct roots modulo every prime $p$. -/
theorem two_le_modRootCount_examplePoly1 {p : ℕ} (hp : p.Prime) :
    2 ≤ modRootCount examplePoly1 p := by
  by_cases hp2 : p = 2
  · subst hp2
    exact le_of_eq modRootCount_examplePoly1_two.symm
  · let _ : Fact p.Prime := ⟨hp⟩
    have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp hp2
    obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
    let u₁ : (ZMod p)ˣ := Units.mk0 (-1 : ZMod p) (neg_ne_zero.mpr one_ne_zero)
    let u₂ : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h2
    obtain ⟨n₁, hn₁⟩ := hg u₁
    obtain ⟨n₂, hn₂⟩ := hg u₂
    dsimp only at hn₁ hn₂
    have hex : ∃ u : ZMod p, u ≠ 0 ∧
        ((u ^ 2 + 1 = 0 ∨ u ^ 2 + 2 = 0) ∨ u ^ 2 - 2 = 0) := by
      rcases Nat.even_or_odd n₁ with ⟨m₁, rfl⟩ | ⟨m₁, rfl⟩
      · refine ⟨((g ^ m₁ : (ZMod p)ˣ) : ZMod p), Units.ne_zero _, Or.inl (Or.inl ?_)⟩
        have hsq : ((g ^ m₁ : (ZMod p)ˣ) : ZMod p) ^ 2 = -1 := by
          have hu : (g ^ m₁) ^ 2 = u₁ := by rw [sq, ← pow_add, hn₁]
          have hval := congrArg (Units.val : (ZMod p)ˣ → ZMod p) hu
          simpa [u₁] using hval
        rw [hsq, neg_add_cancel]
      · rcases Nat.even_or_odd n₂ with ⟨m₂, rfl⟩ | ⟨m₂, rfl⟩
        · refine ⟨((g ^ m₂ : (ZMod p)ˣ) : ZMod p), Units.ne_zero _, Or.inr ?_⟩
          have hsq : ((g ^ m₂ : (ZMod p)ˣ) : ZMod p) ^ 2 = 2 := by
            have hu : (g ^ m₂) ^ 2 = u₂ := by rw [sq, ← pow_add, hn₂]
            have hval := congrArg (Units.val : (ZMod p)ˣ → ZMod p) hu
            simpa [u₂] using hval
          rw [hsq, sub_self]
        · refine ⟨((g ^ (m₁ + m₂ + 1) : (ZMod p)ˣ) : ZMod p),
            Units.ne_zero _, Or.inl (Or.inr ?_)⟩
          have hsq : ((g ^ (m₁ + m₂ + 1) : (ZMod p)ˣ) : ZMod p) ^ 2 = -2 := by
            have hu : (g ^ (m₁ + m₂ + 1)) ^ 2 = u₁ * u₂ := by
              rw [← pow_mul,
                (by omega : (m₁ + m₂ + 1) * 2 = (2 * m₁ + 1) + (2 * m₂ + 1)),
                pow_add, hn₁, hn₂]
            have hval := congrArg (Units.val : (ZMod p)ˣ → ZMod p) hu
            simpa [u₁, u₂] using hval
          rw [hsq, neg_add_cancel]
    obtain ⟨u, hu0, huroot⟩ := hex
    have hpair_sub : ({u, -u} : Set (ZMod p)) ⊆
        {x : ZMod p | (modPPoly examplePoly1 p).IsRoot x} := by
      intro x hx
      rw [Set.mem_ofPred_eq, isRoot_modPPoly_examplePoly1_iff]
      rcases hx with rfl | rfl
      · exact huroot
      · simpa [neg_sq] using huroot
    rw [modRootCount_def, ← Set.ncard_pair (ne_neg_self_zmod hp hp2 hu0)]
    exact Set.ncard_le_ncard hpair_sub (Set.toFinite _)

/-- `examplePoly1` has at least $2$ roots counted with multiplicity modulo every prime $p$. -/
theorem two_le_modRootMultCount_examplePoly1 {p : ℕ} (hp : p.Prime) :
    2 ≤ modRootMultCount examplePoly1 p := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact (two_le_modRootCount_examplePoly1 hp).trans
    (modRootCount_le_modRootMultCount (modPPoly_examplePoly1_ne_zero hp))

/-- `examplePoly1` has a root modulo every prime $p$. -/
theorem hasRootMod_examplePoly1 {p : ℕ} (hp : p.Prime) : HasRootMod examplePoly1 p := by
  rw [← modRootCount_pos_iff_hasRootMod hp (isPIntegral_examplePoly1 hp)]
  linarith [two_le_modRootCount_examplePoly1 hp]

/-- Modulo $11$, `examplePoly1` has $2$ distinct roots ($3$ and $8$), witnessing sharpness of
`two_le_modRootCount_examplePoly1`. -/
theorem modRootCount_examplePoly1_eleven : modRootCount examplePoly1 11 = 2 := by
  have hset : {x : ZMod 11 | (modPPoly examplePoly1 11).IsRoot x} = {3, 8} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      isRoot_modPPoly_examplePoly1_eq_zero]
    rw [← ZMod.natCast_zmod_val x]
    have hlt : x.val < 11 := ZMod.val_lt x
    generalize x.val = k at hlt ⊢
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals first | decide | omega
  rw [modRootCount_def, hset, Set.ncard_pair (by decide : (3 : ZMod 11) ≠ 8)]

/-- Modulo $11$, `examplePoly1` has $2$ roots counted with multiplicity, witnessing sharpness of
`two_le_modRootMultCount_examplePoly1`. -/
theorem modRootMultCount_examplePoly1_eleven : modRootMultCount examplePoly1 11 = 2 := by
  have hp : Nat.Prime 11 := by decide
  have _ : Fact (Nat.Prime 11) := ⟨hp⟩
  rw [modRootMultCount_eq_modRootCount_of_separable
      (separable_modPPoly_examplePoly1 hp (by decide) (by decide)),
    modRootCount_examplePoly1_eleven]

/-- Existence of a prime at which both modular root counts of `examplePoly1` equal $2$. -/
theorem exists_prime_modRootCount_examplePoly1_eq_two :
    ∃ p : ℕ, p.Prime ∧ modRootCount examplePoly1 p = 2 ∧
      modRootMultCount examplePoly1 p = 2 :=
  ⟨11, by decide, modRootCount_examplePoly1_eleven, modRootMultCount_examplePoly1_eleven⟩

/-- The real root set of `examplePoly1` is $\{\sqrt{2}, -\sqrt{2}\}$. -/
theorem real_rootSet_examplePoly1 :
    examplePoly1.rootSet ℝ = {Real.sqrt 2, -Real.sqrt 2} := by
  ext x
  rw [mem_rootSet_of_ne examplePoly1_ne_zero, examplePoly1_def]
  simp only [map_mul, map_add, map_sub, map_pow, aeval_X, map_one, map_ofNat,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  have h1 : (x ^ 2 + 1 : ℝ) ≠ 0 := by positivity
  have h2 : (x ^ 2 + 2 : ℝ) ≠ 0 := by positivity
  have hsq : x ^ 2 = 2 ↔ x = Real.sqrt 2 ∨ x = -Real.sqrt 2 := by
    conv_lhs => rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact sq_eq_sq_iff_eq_or_eq_neg
  rw [mul_eq_zero, mul_eq_zero, or_iff_right h1, or_iff_right h2, sub_eq_zero, hsq]

/-- `examplePoly1` has exactly $2$ distinct real roots. -/
@[simp]
theorem ncard_real_rootSet_examplePoly1 : (examplePoly1.rootSet ℝ).ncard = 2 := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [real_rootSet_examplePoly1, Set.ncard_pair (by linarith)]

/-- `examplePoly1` has exactly $2$ real roots counted with multiplicity. -/
@[simp]
theorem card_real_roots_examplePoly1 :
    (examplePoly1.map (algebraMap ℚ ℝ)).roots.card = 2 := by
  rw [card_map_real_roots_eq_ncard_rootSet separable_examplePoly1,
    ncard_real_rootSet_examplePoly1]

/-! ### 3. Second Brandl--Bubboloni--Hupp polynomial: $(X^2 + X + 1)(X^3 - 2)$ -/

/-- Second Brandl--Bubboloni--Hupp polynomial $(X^2 + X + 1)(X^3 - 2) \in \mathbb{Q}[X]$. -/
@[expose]
noncomputable def examplePoly2 : Polynomial ℚ :=
  (X ^ 2 + X + 1) * (X ^ 3 - 2)

/-- Definitional unfolding of `examplePoly2`. -/
theorem examplePoly2_def : examplePoly2 = (X ^ 2 + X + 1) * (X ^ 3 - 2) := rfl

private noncomputable def exampleIntPoly2 : Polynomial ℤ :=
  (X ^ 2 + X + 1) * (X ^ 3 - 2)

private lemma examplePoly2_eq_map_intCast :
    examplePoly2 = exampleIntPoly2.map (Int.castRingHom ℚ) := by
  simp [examplePoly2, exampleIntPoly2]

private lemma degree_cyclotomic3_rat : (X ^ 2 + X + 1 : Polynomial ℚ).degree = 2 := by
  compute_degree!

private lemma natDegree_cyclotomic3_rat : (X ^ 2 + X + 1 : Polynomial ℚ).natDegree = 2 :=
  natDegree_eq_of_degree_eq_some degree_cyclotomic3_rat

private lemma monic_cyclotomic3_rat : (X ^ 2 + X + 1 : Polynomial ℚ).Monic := by
  rw [Monic, Polynomial.leadingCoeff, natDegree_cyclotomic3_rat]
  simp [coeff_X, coeff_one]

private lemma monic_X_cube_sub_two_rat : (X ^ 3 - 2 : Polynomial ℚ).Monic := by
  rw [sub_eq_add_neg, ← map_ofNat C 2, ← C_neg]
  exact monic_X_pow_add_C (-2 : ℚ) (by decide : 3 ≠ 0)

private lemma natDegree_X_cube_sub_two_rat : (X ^ 3 - 2 : Polynomial ℚ).natDegree = 3 := by
  rw [sub_eq_add_neg, ← map_ofNat C 2, ← C_neg]
  exact natDegree_X_pow_add_C (n := 3) (r := (-2 : ℚ))

/-- `examplePoly2` is monic. -/
theorem monic_examplePoly2 : examplePoly2.Monic := by
  rw [examplePoly2_def]
  exact monic_cyclotomic3_rat.mul monic_X_cube_sub_two_rat

/-- `examplePoly2` is nonzero. -/
theorem examplePoly2_ne_zero : examplePoly2 ≠ 0 :=
  monic_examplePoly2.ne_zero

/-- `examplePoly2` has degree $5$. -/
@[simp]
theorem natDegree_examplePoly2 : examplePoly2.natDegree = 5 := by
  rw [examplePoly2_def, monic_cyclotomic3_rat.natDegree_mul monic_X_cube_sub_two_rat,
    natDegree_cyclotomic3_rat, natDegree_X_cube_sub_two_rat]

/-- `degree` of `examplePoly2` is $5$. -/
@[simp]
theorem degree_examplePoly2 : examplePoly2.degree = 5 := by
  rw [degree_eq_natDegree examplePoly2_ne_zero, natDegree_examplePoly2]
  rfl

/-- `examplePoly2` is reducible over $\mathbb{Q}$. -/
theorem not_irreducible_examplePoly2 : ¬ Irreducible examplePoly2 := by
  intro hirr
  rw [examplePoly2_def] at hirr
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_cyclotomic3_rat] at hd
    omega
  · have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_cube_sub_two_rat] at hd
    omega

/-- `examplePoly2` is separable over $\mathbb{Q}$. -/
theorem separable_examplePoly2 : examplePoly2.Separable := by
  rw [examplePoly2_def]
  exact separable_example2_of_isUnit_two_three
    (isUnit_iff_ne_zero.mpr (by norm_num)) (isUnit_iff_ne_zero.mpr (by norm_num))

/-- `examplePoly2` has no root in $\mathbb{Q}$. -/
theorem not_isRoot_examplePoly2_rat (q : ℚ) : ¬ examplePoly2.IsRoot q := by
  rw [examplePoly2_def, IsRoot.def, eval_mul]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one, eval_ofNat, mul_eq_zero, not_or]
  exact ⟨(sq_add_self_add_one_pos q).ne', sub_ne_zero.mpr (rat_pow_ne_two (by decide) q)⟩

/-- The rational root set of `examplePoly2` is empty. -/
@[simp]
theorem rat_rootSet_examplePoly2 : examplePoly2.rootSet ℚ = ∅ := by
  ext q
  simp only [mem_rootSet_of_ne examplePoly2_ne_zero, aeval_def, eval₂_eq_eval_map,
    Algebra.algebraMap_self, Polynomial.map_id, Set.mem_empty_iff_false, iff_false]
  exact not_isRoot_examplePoly2_rat q

/-- `examplePoly2` is $p$-integral at every prime $p$. -/
theorem isPIntegral_examplePoly2 {p : ℕ} (hp : p.Prime) : IsPIntegral examplePoly2 p := by
  rw [examplePoly2_eq_map_intCast]
  exact isPIntegral_map_intCast_of_prime hp

/-- Explicit modulo-$p$ reduction of `examplePoly2`. -/
theorem modPPoly_examplePoly2 (p : ℕ) :
    modPPoly examplePoly2 p = (X ^ 2 + X + 1) * (X ^ 3 - 2) := by
  rw [examplePoly2_eq_map_intCast, modPPoly_map_intCast]
  simp [exampleIntPoly2]

/-- At every prime $p$, the modulo-$p$ reduction of `examplePoly2` is nonzero. -/
theorem modPPoly_examplePoly2_ne_zero {p : ℕ} (hp : p.Prime) :
    modPPoly examplePoly2 p ≠ 0 := by
  refine modPPoly_ne_zero_of_not_dvd_leadingCoeff hp (isPIntegral_examplePoly2 hp) ?_
  rw [monic_examplePoly2.leadingCoeff, Rat.num_one]
  exact fun hdvd ↦ hp.not_dvd_one (Int.ofNat_dvd.mp hdvd)

/-- At every prime $p \ge 5$, the modulo-$p$ reduction of `examplePoly2` is separable. -/
theorem separable_modPPoly_examplePoly2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    (modPPoly examplePoly2 p).Separable := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [modPPoly_examplePoly2]
  exact separable_example2_of_isUnit_two_three
    (isUnit_iff_ne_zero.mpr (two_ne_zero_zmod hp hp2))
    (isUnit_iff_ne_zero.mpr (three_ne_zero_zmod hp hp3))

private lemma isRoot_modPPoly_examplePoly2_eq_zero (p : ℕ) (x : ZMod p) :
    (modPPoly examplePoly2 p).IsRoot x ↔ (x ^ 2 + x + 1) * (x ^ 3 - 2) = 0 := by
  rw [modPPoly_examplePoly2, IsRoot.def]
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_one, eval_ofNat]

private lemma isRoot_modPPoly_examplePoly2_iff {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    (modPPoly examplePoly2 p).IsRoot x ↔ x ^ 2 + x + 1 = 0 ∨ x ^ 3 - 2 = 0 := by
  rw [isRoot_modPPoly_examplePoly2_eq_zero, mul_eq_zero]

/-- `examplePoly2` has at least $1$ root modulo every prime $p$. -/
theorem one_le_modRootCount_examplePoly2 {p : ℕ} (hp : p.Prime) :
    1 ≤ modRootCount examplePoly2 p := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [one_le_modRootCount_iff]
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨0, (isRoot_modPPoly_examplePoly2_eq_zero 2 0).mpr (by decide)⟩
  · by_cases hp3 : p = 3
    · subst hp3
      exact ⟨1, (isRoot_modPPoly_examplePoly2_eq_zero 3 1).mpr (by decide)⟩
    · let _ : Fact p.Prime := ⟨hp⟩
      have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
      by_cases hdvd : 3 ∣ p - 1
      · have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 (hcard.symm ▸ hdvd)
        refine ⟨(u : ZMod p), (isRoot_modPPoly_examplePoly2_iff (u : ZMod p)).mpr (Or.inl ?_)⟩
        have hu3 : ((u : ZMod p)) ^ 3 = 1 := by
          have hpow : u ^ 3 = 1 := by rw [← hu, pow_orderOf_eq_one]
          have hval := congrArg (Units.val : (ZMod p)ˣ → ZMod p) hpow
          simpa using hval
        have hu1 : (u : ZMod p) ≠ 1 := by
          intro h1
          have hu_eq : u = 1 := Units.ext (by simpa using h1)
          rw [hu_eq, orderOf_one] at hu
          omega
        have hprod : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) = 0 := by
          calc
            ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1)
                = (u : ZMod p) ^ 3 - 1 := by ring
            _ = 0 := by rw [hu3, sub_self]
        exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hu1)
      · have hcop : Nat.Coprime 3 (p - 1) := Nat.prime_three.coprime_iff_not_dvd.mpr hdvd
        have hinj : Function.Injective (fun u : (ZMod p)ˣ ↦ u ^ 3) := by
          intro u v (huv : u ^ 3 = v ^ 3)
          have hw3 : (u * v⁻¹) ^ 3 = 1 := by
            rw [mul_pow, inv_pow, huv, mul_inv_cancel]
          have hd1 : orderOf (u * v⁻¹) ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hw3
          have hd2 : orderOf (u * v⁻¹) ∣ p - 1 := hcard ▸ orderOf_dvd_card
          have hd_gcd : orderOf (u * v⁻¹) ∣ Nat.gcd 3 (p - 1) := Nat.dvd_gcd hd1 hd2
          rw [hcop.gcd_eq_one, Nat.dvd_one] at hd_gcd
          exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp hd_gcd)
        have hsurj : Function.Surjective (fun u : (ZMod p)ˣ ↦ u ^ 3) :=
          Finite.injective_iff_surjective.mp hinj
        obtain ⟨u, hu⟩ := hsurj (Units.mk0 (2 : ZMod p) (two_ne_zero_zmod hp hp2))
        refine ⟨(u : ZMod p), (isRoot_modPPoly_examplePoly2_iff (u : ZMod p)).mpr (Or.inr ?_)⟩
        have hu3 : (u : ZMod p) ^ 3 = 2 := by
          have hval := congrArg (Units.val : (ZMod p)ˣ → ZMod p) hu
          simpa using hval
        rw [hu3, sub_self]

/-- `examplePoly2` has at least $1$ root counted with multiplicity modulo every prime $p$. -/
theorem one_le_modRootMultCount_examplePoly2 {p : ℕ} (hp : p.Prime) :
    1 ≤ modRootMultCount examplePoly2 p := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact (one_le_modRootCount_examplePoly2 hp).trans
    (modRootCount_le_modRootMultCount (modPPoly_examplePoly2_ne_zero hp))

/-- `examplePoly2` has a root modulo every prime $p$. -/
theorem hasRootMod_examplePoly2 {p : ℕ} (hp : p.Prime) : HasRootMod examplePoly2 p := by
  rw [← modRootCount_pos_iff_hasRootMod hp (isPIntegral_examplePoly2 hp)]
  exact one_le_modRootCount_examplePoly2 hp

/-- Modulo $2$, `examplePoly2` has exactly $1$ distinct root ($0$). -/
theorem modRootCount_examplePoly2_two : modRootCount examplePoly2 2 = 1 := by
  have hset : {x : ZMod 2 | (modPPoly examplePoly2 2).IsRoot x} = {0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isRoot_modPPoly_examplePoly2_eq_zero]
    rw [← ZMod.natCast_zmod_val x]
    have hlt : x.val < 2 := ZMod.val_lt x
    generalize x.val = k at hlt ⊢
    rcases k with _ | _ | k
    all_goals first | decide | omega
  rw [modRootCount_def, hset, Set.ncard_singleton]

/-- Modulo $5$, `examplePoly2` has exactly $1$ distinct root ($3$), witnessing sharpness of
`one_le_modRootCount_examplePoly2`. -/
theorem modRootCount_examplePoly2_five : modRootCount examplePoly2 5 = 1 := by
  have hset : {x : ZMod 5 | (modPPoly examplePoly2 5).IsRoot x} = {3} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isRoot_modPPoly_examplePoly2_eq_zero]
    rw [← ZMod.natCast_zmod_val x]
    have hlt : x.val < 5 := ZMod.val_lt x
    generalize x.val = k at hlt ⊢
    rcases k with _ | _ | _ | _ | _ | k
    all_goals first | decide | omega
  rw [modRootCount_def, hset, Set.ncard_singleton]

/-- Modulo $5$, `examplePoly2` has $1$ root counted with multiplicity, witnessing sharpness of
`one_le_modRootMultCount_examplePoly2`. -/
theorem modRootMultCount_examplePoly2_five : modRootMultCount examplePoly2 5 = 1 := by
  have hp : Nat.Prime 5 := by decide
  have _ : Fact (Nat.Prime 5) := ⟨hp⟩
  rw [modRootMultCount_eq_modRootCount_of_separable
      (separable_modPPoly_examplePoly2 hp (by decide) (by decide)),
    modRootCount_examplePoly2_five]

/-- Existence of a prime at which both modular root counts of `examplePoly2` equal $1$. -/
theorem exists_prime_modRootCount_examplePoly2_eq_one :
    ∃ p : ℕ, p.Prime ∧ modRootCount examplePoly2 p = 1 ∧
      modRootMultCount examplePoly2 p = 1 :=
  ⟨5, by decide, modRootCount_examplePoly2_five, modRootMultCount_examplePoly2_five⟩

/-- The real root set of `examplePoly2` is $\{2^{1/3}\}$. -/
theorem real_rootSet_examplePoly2 :
    examplePoly2.rootSet ℝ = {(2 : ℝ) ^ ((1 : ℝ) / 3)} := by
  set c : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc_cube : c ^ 3 = 2 := by
    dsimp [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  ext x
  rw [mem_rootSet_of_ne examplePoly2_ne_zero, examplePoly2_def]
  simp only [map_mul, map_add, map_sub, map_pow, aeval_X, map_one, map_ofNat,
    Set.mem_singleton_iff]
  rw [mul_eq_zero, or_iff_right (sq_add_self_add_one_pos x).ne', ← hc_cube]
  have hfac : x ^ 3 - c ^ 3 = (x - c) * ((x + c / 2) ^ 2 + 3 / 4 * c ^ 2) := by ring
  have hquad_pos : 0 < (x + c / 2) ^ 2 + 3 / 4 * c ^ 2 := by positivity
  rw [hfac, mul_eq_zero, or_iff_left hquad_pos.ne', sub_eq_zero]

/-- `examplePoly2` has exactly $1$ distinct real root. -/
@[simp]
theorem ncard_real_rootSet_examplePoly2 : (examplePoly2.rootSet ℝ).ncard = 1 := by
  rw [real_rootSet_examplePoly2, Set.ncard_singleton]

/-- `examplePoly2` has exactly $1$ real root counted with multiplicity. -/
@[simp]
theorem card_real_roots_examplePoly2 :
    (examplePoly2.map (algebraMap ℚ ℝ)).roots.card = 1 := by
  rw [card_map_real_roots_eq_ncard_rootSet separable_examplePoly2,
    ncard_real_rootSet_examplePoly2]

/-! ### 4. Combined sharpness summaries -/

/-- Complete sharpness package for the first Brandl--Bubboloni--Hupp polynomial
$(X^2 + 1)(X^2 + 2)(X^2 - 2)$. -/
theorem examplePoly1_sharp_summary :
    examplePoly1.Monic ∧
      examplePoly1.natDegree = 6 ∧
      examplePoly1.Separable ∧
      ¬ Irreducible examplePoly1 ∧
      (∀ q : ℚ, ¬ examplePoly1.IsRoot q) ∧
      (∀ p : ℕ, p.Prime →
        HasRootMod examplePoly1 p ∧ 2 ≤ modRootCount examplePoly1 p ∧
          2 ≤ modRootMultCount examplePoly1 p) ∧
      (∃ p : ℕ, p.Prime ∧ modRootCount examplePoly1 p = 2 ∧
        modRootMultCount examplePoly1 p = 2) ∧
      (examplePoly1.rootSet ℝ).ncard = 2 ∧
      (examplePoly1.map (algebraMap ℚ ℝ)).roots.card = 2 :=
  ⟨monic_examplePoly1, natDegree_examplePoly1, separable_examplePoly1,
    not_irreducible_examplePoly1, not_isRoot_examplePoly1_rat,
    fun _ hp ↦ ⟨hasRootMod_examplePoly1 hp, two_le_modRootCount_examplePoly1 hp,
      two_le_modRootMultCount_examplePoly1 hp⟩,
    exists_prime_modRootCount_examplePoly1_eq_two,
    ncard_real_rootSet_examplePoly1, card_real_roots_examplePoly1⟩

/-- Complete sharpness package for the second Brandl--Bubboloni--Hupp polynomial
$(X^2 + X + 1)(X^3 - 2)$. -/
theorem examplePoly2_sharp_summary :
    examplePoly2.Monic ∧
      examplePoly2.natDegree = 5 ∧
      examplePoly2.Separable ∧
      ¬ Irreducible examplePoly2 ∧
      (∀ q : ℚ, ¬ examplePoly2.IsRoot q) ∧
      (∀ p : ℕ, p.Prime →
        HasRootMod examplePoly2 p ∧ 1 ≤ modRootCount examplePoly2 p ∧
          1 ≤ modRootMultCount examplePoly2 p) ∧
      (∃ p : ℕ, p.Prime ∧ modRootCount examplePoly2 p = 1 ∧
        modRootMultCount examplePoly2 p = 1) ∧
      (examplePoly2.rootSet ℝ).ncard = 1 ∧
      (examplePoly2.map (algebraMap ℚ ℝ)).roots.card = 1 :=
  ⟨monic_examplePoly2, natDegree_examplePoly2, separable_examplePoly2,
    not_irreducible_examplePoly2, not_isRoot_examplePoly2_rat,
    fun _ hp ↦ ⟨hasRootMod_examplePoly2 hp, one_le_modRootCount_examplePoly2 hp,
      one_le_modRootMultCount_examplePoly2 hp⟩,
    exists_prime_modRootCount_examplePoly2_eq_one,
    ncard_real_rootSet_examplePoly2, card_real_roots_examplePoly2⟩

end Papers.arxiv_2210_13735
