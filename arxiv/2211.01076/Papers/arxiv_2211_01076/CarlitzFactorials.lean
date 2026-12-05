module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh S Thakur, "Fermat-Wilson
   Supercongruences, arithmetic derivatives and strange factorizations", arXiv:2211.01076,
   https://arxiv.org/abs/2211.01076v1, DOI: https://doi.org/10.5802/jtnb.1285. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import PaperLib.NumberTheory.FunctionField.PolyArith

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Carlitz Factorials, Bracket Polynomials, and Modular Congruences

Over a finite field `K` of cardinality `q = Nat.card K`, this module formalizes Carlitz's
bracket polynomials `[n] = X ^ q ^ n - X`, the Carlitz factorial denominators `L_n` and `D_n`
(together with their prime-power factorizations and the least common multiple characterization of
`L_d`), and the small-degree polynomial product `F_d` of all nonzero polynomials of degree strictly
below `d`, together with their fundamental algebraic, structural, and congruence identities.

## Main declarations

* **Definitions and basic APIs**:
  `bracketPoly`, `carlitzL`, `carlitzD`, `carlitzSmallProd`, with `*_def`, `@[simp, grind =]`
  evaluation/recursion lemmas, `carlitzL_eq_prod`, and `carlitzSmallProd_eq_prod_biUnion`.
* **Degrees, derivatives, factorizations, and non-divisibility**:
  `monic_bracketPoly`, `natDegree_bracketPoly`, `bracketPoly_ne_zero`, `separable_bracketPoly`,
  `squarefree_bracketPoly`, `derivative_bracketPoly`, `bracketPoly_eq_prod`,
  `dvd_bracketPoly_iff_natDegree_dvd`, `monic_carlitzL`, `carlitzL_ne_zero`, `natDegree_carlitzL`,
  `not_dvd_carlitzL_of_natDegree_gt`, `monic_carlitzD`, `carlitzD_ne_zero`, `natDegree_carlitzD`,
  `not_dvd_carlitzD_of_natDegree_gt`, `carlitzSmallProd_ne_zero`,
  `not_dvd_carlitzSmallProd_of_natDegree_ge`.
* **Prime-power factorizations and least common multiple characterization**:
  `carlitzL_eq_prod_primes`, `carlitzD_eq_prod_primes`, `dvd_carlitzL_of_natDegree_le`,
  `carlitzL_dvd_iff_forall_monicPolysOfNatDegree`, `carlitzL_dvd_iff_forall_polysOfNatDegree`,
  `lcm_monicPolysOfNatDegree_eq_carlitzL`, `lcm_polysOfNatDegree_eq_carlitzL`.
* **Fundamental Carlitz product identities**:
  `carlitzD_eq_prod_sub`, `carlitzD_eq_prod_monicPolys`, `carlitzSmallProd_one`,
  `carlitzSmallProd_mul_carlitzL`, `carlitzSmallProd_mul_carlitzL_pred`.
* **Wilson congruence and supercongruences**:
  `wilson_congruence`, `carlitzD_divByMonic_eq`,
  `pow_card_sub_one_dvd_carlitzD_div_sub_carlitzSmallProd`, `dvd_carlitzD_divByMonic_add_one`,
  `carlitzD_pred_pow_card_modEq`, `bracketPoly_dvd_carlitzD_pred_pow_card_sub_carlitzL`.
* **Concrete non-vacuity witness**:
  `carlitzFactorials_nonvacuity_zmod_three`.

## Source correspondence

* `main.tex` (Dinesh S. Thakur, *Fermat-Wilson Supercongruences,
  arithmetic derivatives and strange factorizations*, `arXiv:2211.01076`):
  * Section 2 (lines 116–134): `carlitzSmallProd`, `wilson_congruence`.
  * Section 7, introduction (lines 345–350): `bracketPoly`, `carlitzL`, `carlitzD`,
    `bracketPoly_eq_prod`, `carlitzD_eq_prod_monicPolys`, `carlitzL_eq_prod_primes`,
    `carlitzD_eq_prod_primes`, `dvd_carlitzL_of_natDegree_le`,
    `carlitzL_dvd_iff_forall_monicPolysOfNatDegree`, `carlitzL_dvd_iff_forall_polysOfNatDegree`,
    `lcm_monicPolysOfNatDegree_eq_carlitzL`, `lcm_polysOfNatDegree_eq_carlitzL`.
  * Section 7.1 (lines 360–370): `carlitzSmallProd_mul_carlitzL`,
    `not_dvd_carlitzL_of_natDegree_gt`, `not_dvd_carlitzD_of_natDegree_gt`,
    `carlitzD_pred_pow_card_modEq`.
  * Section 7.2 (lines 408–418): `carlitzD_eq_prod_sub`, `carlitzSmallProd_mul_carlitzL_pred`,
    `bracketPoly_dvd_carlitzD_pred_pow_card_sub_carlitzL`, `carlitzD_divByMonic_eq`,
    `pow_card_sub_one_dvd_carlitzD_div_sub_carlitzSmallProd`, `dvd_carlitzD_divByMonic_add_one`.
  * Concrete non-vacuity benchmark over `ZMod 3` (Section 2 & Section 7.2):
    `carlitzFactorials_nonvacuity_zmod_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_01076

open Polynomial

/-! ### 1. Definitions and Basic APIs -/

section Defs

variable (K : Type*) [Field K]

/-- The Carlitz bracket polynomial `[n] = X ^ (Nat.card K ^ n) - X` in `K[X]`. -/
noncomputable def bracketPoly (n : ℕ) : K[X] := X ^ (Nat.card K ^ n) - X

/-- Definitional unfolding of `bracketPoly`. -/
theorem bracketPoly_def (n : ℕ) : bracketPoly K n = X ^ (Nat.card K ^ n) - X := rfl

/-- The `0`-th bracket polynomial vanishes: `[0] = 0`. -/
@[simp, grind =] theorem bracketPoly_zero : bracketPoly K 0 = 0 := by simp [bracketPoly_def]

/-- Closed form for `[1]`: `bracketPoly K 1 = X ^ Nat.card K - X`. -/
theorem bracketPoly_one : bracketPoly K 1 = X ^ Nat.card K - X := by simp [bracketPoly_def]

/-- The Carlitz `L`-polynomial `L_n` defined by `L_0 = 1` and `L_{n + 1} = [n + 1] * L_n`. -/
noncomputable def carlitzL : ℕ → K[X]
  | 0 => 1
  | n + 1 => bracketPoly K (n + 1) * carlitzL n

/-- Definitional unfolding of `carlitzL`. -/
theorem carlitzL_def (n : ℕ) : carlitzL K n = match n with
    | 0 => 1 | k + 1 => bracketPoly K (k + 1) * carlitzL K k := by cases n <;> rfl

/-- Base case `carlitzL K 0 = 1`. -/
@[simp, grind =] theorem carlitzL_zero : carlitzL K 0 = 1 := rfl

/-- Recursion step `carlitzL K (n + 1) = bracketPoly K (n + 1) * carlitzL K n`. -/
@[simp, grind =] theorem carlitzL_succ (n : ℕ) :
    carlitzL K (n + 1) = bracketPoly K (n + 1) * carlitzL K n := rfl

/-- Product formula `carlitzL K n = ∏ i ∈ Finset.range n, bracketPoly K (i + 1)`. -/
theorem carlitzL_eq_prod (n : ℕ) :
    carlitzL K n = ∏ i ∈ Finset.range n, bracketPoly K (i + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [carlitzL_succ, ih, Finset.prod_range_succ, mul_comm]

/-- The Carlitz factorial `D_n` defined by `D_0 = 1` and
`D_{n + 1} = [n + 1] * D_n ^ Nat.card K`. -/
noncomputable def carlitzD : ℕ → K[X]
  | 0 => 1
  | n + 1 => bracketPoly K (n + 1) * carlitzD n ^ Nat.card K

/-- Definitional unfolding of `carlitzD`. -/
theorem carlitzD_def (n : ℕ) : carlitzD K n = match n with
    | 0 => 1 | k + 1 => bracketPoly K (k + 1) * carlitzD K k ^ Nat.card K := by cases n <;> rfl

/-- Base case `carlitzD K 0 = 1`. -/
@[simp, grind =] theorem carlitzD_zero : carlitzD K 0 = 1 := rfl

/-- Recursion step `carlitzD K (n + 1) = bracketPoly K (n + 1) * carlitzD K n ^ Nat.card K`. -/
@[simp, grind =] theorem carlitzD_succ (n : ℕ) :
    carlitzD K (n + 1) = bracketPoly K (n + 1) * carlitzD K n ^ Nat.card K := rfl

/-- The product `F_d` of all nonzero polynomials in `K[X]` of `natDegree < d`. -/
noncomputable def carlitzSmallProd [Finite K] (d : ℕ) : K[X] :=
  ∏ j ∈ Finset.range d, ∏ g ∈ polysOfNatDegree K j, g

/-- Definitional unfolding of `carlitzSmallProd`. -/
theorem carlitzSmallProd_def [Finite K] (d : ℕ) :
    carlitzSmallProd K d = ∏ j ∈ Finset.range d, ∏ g ∈ polysOfNatDegree K j, g := rfl

/-- Empty-range value `carlitzSmallProd K 0 = 1`. -/
@[simp, grind =] theorem carlitzSmallProd_zero [Finite K] : carlitzSmallProd K 0 = 1 := by
  simp [carlitzSmallProd_def]

/-- Degree-slice recursion for `carlitzSmallProd`. -/
@[simp, grind =] theorem carlitzSmallProd_succ [Finite K] (d : ℕ) :
    carlitzSmallProd K (d + 1) = carlitzSmallProd K d * ∏ g ∈ polysOfNatDegree K d, g := by
  simp [carlitzSmallProd_def, Finset.prod_range_succ]

/-- Single-finset characterization of `carlitzSmallProd K d` over `(Finset.range d).biUnion`. -/
theorem carlitzSmallProd_eq_prod_biUnion [Finite K] [DecidableEq K] (d : ℕ) :
    carlitzSmallProd K d = ∏ g ∈ (Finset.range d).biUnion (polysOfNatDegree K), g := by
  rw [carlitzSmallProd_def, Finset.prod_biUnion]
  intro i _ j _ hij; refine Finset.disjoint_left.mpr fun g hgi hgj ↦ hij ?_
  rw [mem_polysOfNatDegree] at hgi hgj; exact hgi.2.symm.trans hgj.2

end Defs

/-! ### 2. Structural Properties, Derivatives, and Divisibility -/

section Structure

variable (K : Type*) [Field K] [Finite K]

/-- For `1 ≤ n`, `bracketPoly K n` is monic. -/
theorem monic_bracketPoly {n : ℕ} (hn : 1 ≤ n) : (bracketPoly K n).Monic := by
  rw [bracketPoly_def]; exact monic_X_pow_natCard_pow_sub_X K hn

/-- For `1 ≤ n`, `(bracketPoly K n).natDegree = Nat.card K ^ n`. -/
theorem natDegree_bracketPoly {n : ℕ} (hn : 1 ≤ n) :
    (bracketPoly K n).natDegree = Nat.card K ^ n := by
  rw [bracketPoly_def]; exact natDegree_X_pow_natCard_pow_sub_X K hn

/-- For `1 ≤ n`, `bracketPoly K n ≠ 0`. -/
theorem bracketPoly_ne_zero {n : ℕ} (hn : 1 ≤ n) : bracketPoly K n ≠ 0 :=
  (monic_bracketPoly K hn).ne_zero

/-- For `1 ≤ n`, `bracketPoly K n` is separable. -/
theorem separable_bracketPoly {n : ℕ} (hn : 1 ≤ n) : (bracketPoly K n).Separable := by
  rw [bracketPoly_def]; exact separable_X_pow_natCard_pow_sub_X K hn

/-- For `1 ≤ n`, `bracketPoly K n` is squarefree. -/
theorem squarefree_bracketPoly {n : ℕ} (hn : 1 ≤ n) : Squarefree (bracketPoly K n) := by
  rw [bracketPoly_def]; exact squarefree_X_pow_natCard_pow_sub_X K hn

/-- For `1 ≤ n`, the formal derivative of `bracketPoly K n` equals `-1`. -/
theorem derivative_bracketPoly {n : ℕ} (hn : 1 ≤ n) : derivative (bracketPoly K n) = -1 := by
  let _ := Fintype.ofFinite K
  have hcast : ((Nat.card K ^ n : ℕ) : K) = 0 := by
    rw [Nat.cast_pow, Nat.card_eq_fintype_card, FiniteField.cast_card_eq_zero,
      zero_pow (by omega : n ≠ 0)]
  rw [bracketPoly_def, derivative_sub, derivative_X_pow, derivative_X, hcast, C_0, zero_mul,
    zero_sub]

/-- For `1 ≤ n`, `bracketPoly K n` factors as the product of all monic irreducible polynomials
of degree dividing `n`. -/
theorem bracketPoly_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    bracketPoly K n = ∏ d ∈ n.divisors, ∏ f ∈ monicIrreduciblesFinset K d, f := by
  rw [bracketPoly_def]; exact X_pow_natCard_pow_sub_X_eq_prod K hn

variable {K} in
/-- An irreducible polynomial `p : K[X]` divides `bracketPoly K n` iff `p.natDegree ∣ n`. -/
theorem dvd_bracketPoly_iff_natDegree_dvd {p : K[X]} (hp : Irreducible p) (n : ℕ) :
    p ∣ bracketPoly K n ↔ p.natDegree ∣ n := by
  rw [bracketPoly_def]; exact hp.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.symm

/-- For every `n : ℕ`, `carlitzL K n` is monic. -/
theorem monic_carlitzL (n : ℕ) : (carlitzL K n).Monic := by
  induction n with
  | zero => simp
  | succ k ih => rw [carlitzL_succ]; exact (monic_bracketPoly K (Nat.succ_pos k)).mul ih

/-- For every `n : ℕ`, `carlitzL K n ≠ 0`. -/
theorem carlitzL_ne_zero (n : ℕ) : carlitzL K n ≠ 0 := (monic_carlitzL K n).ne_zero

/-- Degree formula for `carlitzL K n`: `∑ i ∈ Finset.range n, Nat.card K ^ (i + 1)`. -/
theorem natDegree_carlitzL (n : ℕ) :
    (carlitzL K n).natDegree = ∑ i ∈ Finset.range n, Nat.card K ^ (i + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [carlitzL_succ, (monic_bracketPoly K (Nat.succ_pos k)).natDegree_mul'
      (carlitzL_ne_zero K k), natDegree_bracketPoly K (Nat.succ_pos k), ih,
      Finset.sum_range_succ, add_comm]

variable {K} in
/-- An irreducible polynomial `p : K[X]` does not divide `carlitzL K n` when `n < p.natDegree`. -/
theorem not_dvd_carlitzL_of_natDegree_gt {p : K[X]} (hp : Irreducible p) {n : ℕ}
    (hn : n < p.natDegree) : ¬ p ∣ carlitzL K n := by
  induction n with
  | zero => simpa using hp.not_isUnit ∘ isUnit_of_dvd_one
  | succ k ih =>
    rw [carlitzL_succ]; intro hdvd
    rcases hp.prime.dvd_or_dvd hdvd with hbr | hL
    · rw [dvd_bracketPoly_iff_natDegree_dvd hp] at hbr
      exact absurd (Nat.le_of_dvd (Nat.succ_pos k) hbr) (not_le_of_gt hn)
    · exact ih (Nat.lt_of_succ_lt hn) hL

/-- For every `n : ℕ`, `carlitzD K n` is monic. -/
theorem monic_carlitzD (n : ℕ) : (carlitzD K n).Monic := by
  induction n with
  | zero => simp
  | succ k ih => rw [carlitzD_succ]; exact (monic_bracketPoly K (Nat.succ_pos k)).mul (ih.pow _)

/-- For every `n : ℕ`, `carlitzD K n ≠ 0`. -/
theorem carlitzD_ne_zero (n : ℕ) : carlitzD K n ≠ 0 := (monic_carlitzD K n).ne_zero

/-- Degree formula for `carlitzD K n`: `(carlitzD K n).natDegree = n * Nat.card K ^ n`. -/
theorem natDegree_carlitzD (n : ℕ) : (carlitzD K n).natDegree = n * Nat.card K ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [carlitzD_succ, (monic_bracketPoly K (Nat.succ_pos k)).natDegree_mul'
      ((monic_carlitzD K k).pow _).ne_zero, natDegree_bracketPoly K (Nat.succ_pos k),
      (monic_carlitzD K k).natDegree_pow, ih, pow_succ']; ring

variable {K} in
/-- An irreducible polynomial `p : K[X]` does not divide `carlitzD K n` when `n < p.natDegree`. -/
theorem not_dvd_carlitzD_of_natDegree_gt {p : K[X]} (hp : Irreducible p) {n : ℕ}
    (hn : n < p.natDegree) : ¬ p ∣ carlitzD K n := by
  induction n with
  | zero => simpa using hp.not_isUnit ∘ isUnit_of_dvd_one
  | succ k ih =>
    rw [carlitzD_succ]; intro hdvd
    rcases hp.prime.dvd_or_dvd hdvd with hbr | hD
    · rw [dvd_bracketPoly_iff_natDegree_dvd hp] at hbr
      exact absurd (Nat.le_of_dvd (Nat.succ_pos k) hbr) (not_le_of_gt hn)
    · exact ih (Nat.lt_of_succ_lt hn) (hp.prime.dvd_of_dvd_pow hD)

/-- For every `d : ℕ`, `carlitzSmallProd K d ≠ 0`. -/
theorem carlitzSmallProd_ne_zero (d : ℕ) : carlitzSmallProd K d ≠ 0 := by
  rw [carlitzSmallProd_def, Finset.prod_ne_zero_iff]
  intro j _; rw [Finset.prod_ne_zero_iff]
  exact fun g hg ↦ ((mem_polysOfNatDegree j).mp hg).1

variable {K} in
/-- An irreducible polynomial `p : K[X]` does not divide `carlitzSmallProd K d` when
`d ≤ p.natDegree`. -/
theorem not_dvd_carlitzSmallProd_of_natDegree_ge {p : K[X]} (hp : Irreducible p) {d : ℕ}
    (hd : d ≤ p.natDegree) : ¬ p ∣ carlitzSmallProd K d := by
  classical
  rw [carlitzSmallProd_eq_prod_biUnion]
  intro hdvd
  obtain ⟨g, hg, hpg⟩ := hp.prime.exists_mem_finset_dvd hdvd
  obtain ⟨j, hj, hgj⟩ := Finset.mem_biUnion.mp hg
  obtain ⟨hg0, hdeg⟩ := (mem_polysOfNatDegree j).mp hgj
  exact absurd ((natDegree_le_of_dvd hpg hg0).trans_lt (hdeg ▸ Finset.mem_range.mp hj))
    (not_lt_of_ge hd)

end Structure

/-! ### 3. Prime-Power Factorizations and Least Common Multiple Characterization -/

section PrimeFactorizationsAndLcm

private lemma monicAssociate_mem {K : Type*} [Field K] {g : K[X]} (hg : g ≠ 0) :
    let u := Units.mk0 g.leadingCoeff (leadingCoeff_ne_zero.mpr hg)
    let a := C (u⁻¹ : K) * g
    a.Monic ∧ a.natDegree = g.natDegree ∧ C (u : K) * a = g := by
  intro u a
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg
  have ham : a.Monic := by
    simp only [a, u, Monic.def, leadingCoeff_mul, leadingCoeff_C, Units.val_mk0,
      inv_mul_cancel₀ hlc]
  exact ⟨ham, by dsimp only [a]; exact natDegree_C_mul (Units.ne_zero u⁻¹),
    by simp [a, u, ← mul_assoc, ← C.map_mul, mul_inv_cancel₀ hlc]⟩

private lemma bracketPoly_eq_prod_Icc (K : Type*) [Field K] [Finite K] (d : ℕ) :
    bracketPoly K (d + 1) =
      ∏ k ∈ Finset.Icc 1 (d + 1),
        ∏ ℘ ∈ monicIrreduciblesFinset K k, ℘ ^ (if k ∣ d + 1 then 1 else 0) := by
  rw [bracketPoly_eq_prod K (Nat.succ_pos d)]
  have hcongr : (∏ k ∈ (d + 1).divisors, ∏ ℘ ∈ monicIrreduciblesFinset K k, ℘) =
      ∏ k ∈ (d + 1).divisors,
        ∏ ℘ ∈ monicIrreduciblesFinset K k, ℘ ^ (if k ∣ d + 1 then 1 else 0) :=
    Finset.prod_congr rfl fun k hk ↦ Finset.prod_congr rfl fun ℘ _ ↦ by
      rw [ite_eq_left (Nat.mem_divisors.mp hk).1, pow_one]
  rw [hcongr]
  refine Finset.prod_subset (fun k hk ↦ ?_) fun k _ hk ↦ ?_
  · have hdvd := (Nat.mem_divisors.mp hk).1
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos d),
      Nat.le_of_dvd (Nat.succ_pos d) hdvd⟩
  · have hndvd : ¬ k ∣ d + 1 := fun hdvd ↦ hk (Nat.mem_divisors.mpr ⟨hdvd, Nat.succ_ne_zero d⟩)
    simp [hndvd]

/-- Prime-power factorization of `carlitzL`: for every `d : ℕ`, `carlitzL K d` factors over all
degrees `1 ≤ k ≤ d` and monic irreducibles `℘` of degree `k` as `∏ k, ∏ ℘, ℘ ^ (d / k)`. -/
theorem carlitzL_eq_prod_primes (K : Type*) [Field K] [Finite K] (d : ℕ) :
    carlitzL K d =
      ∏ k ∈ Finset.Icc 1 d, ∏ ℘ ∈ monicIrreduciblesFinset K k, ℘ ^ (d / k) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hL : carlitzL K d =
        ∏ k ∈ Finset.Icc 1 (d + 1), ∏ ℘ ∈ monicIrreduciblesFinset K k, ℘ ^ (d / k) := by
      rw [ih, Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le d)),
        Nat.div_eq_of_lt (Nat.lt_succ_self d)]; simp
    rw [carlitzL_succ, bracketPoly_eq_prod_Icc, hL, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ℘ _ ↦ ?_
    rw [← pow_add, Nat.succ_div, add_comm (d / k)]

/-- Prime-power factorization of `carlitzD`: for every `d : ℕ`, `carlitzD K d` factors over all
degrees `1 ≤ k ≤ d` and monic irreducibles `℘` of degree `k` with exponent
`∑ e ∈ Finset.Icc 1 (d / k), Nat.card K ^ (d - e * k)`. -/
theorem carlitzD_eq_prod_primes (K : Type*) [Field K] [Finite K] (d : ℕ) :
    carlitzD K d =
      ∏ k ∈ Finset.Icc 1 d, ∏ ℘ ∈ monicIrreduciblesFinset K k,
        ℘ ^ (∑ e ∈ Finset.Icc 1 (d / k), Nat.card K ^ (d - e * k)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hD : carlitzD K d =
        ∏ k ∈ Finset.Icc 1 (d + 1), ∏ ℘ ∈ monicIrreduciblesFinset K k,
          ℘ ^ (∑ e ∈ Finset.Icc 1 (d / k), Nat.card K ^ (d - e * k)) := by
      rw [ih, Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le d)),
        Nat.div_eq_of_lt (Nat.lt_succ_self d)]; simp
    rw [carlitzD_succ, bracketPoly_eq_prod_Icc, hD, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ℘ _ ↦ ?_
    rw [← pow_mul, ← pow_add]; congr 1
    have hshift : (∑ e ∈ Finset.Icc 1 (d / k), Nat.card K ^ (d - e * k)) * Nat.card K =
        ∑ e ∈ Finset.Icc 1 (d / k), Nat.card K ^ (d + 1 - e * k) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun e he ↦ ?_
      have hek : e * k ≤ d :=
        (Nat.mul_le_mul_right k (Finset.mem_Icc.mp he).2).trans (Nat.div_mul_le_self d k)
      rw [← pow_succ, show d - e * k + 1 = d + 1 - e * k by omega]
    rw [hshift, Nat.succ_div]
    split_ifs with hdvd
    · rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le (d / k))), add_comm 1]
      have hmul : (d / k + 1) * k = d + 1 := by
        calc (d / k + 1) * k = ((d + 1) / k) * k := by rw [Nat.succ_div_of_dvd hdvd]
          _ = d + 1 := Nat.div_mul_cancel hdvd
      rw [hmul, Nat.sub_self, pow_zero]
    · simp

/-- Every nonzero polynomial `f : K[X]` of degree `f.natDegree ≤ d` divides `carlitzL K d`. -/
theorem dvd_carlitzL_of_natDegree_le {K : Type*} [Field K] [Finite K] {f : K[X]}
    (hf0 : f ≠ 0) {d : ℕ} (hd : f.natDegree ≤ d) : f ∣ carlitzL K d := by
  revert hf0 hd
  refine UniqueFactorizationMonoid.induction_on_coprime f
    (fun h0 _ ↦ False.elim (h0 rfl)) (fun hu _ _ ↦ hu.dvd) ?_ ?_
  · intro p m hp _ hdeg
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hmem := monicAssociate_mem hp.ne_zero
      set u := Units.mk0 p.leadingCoeff (leadingCoeff_ne_zero.mpr hp.ne_zero)
      set ℘ := C (u⁻¹ : K) * p
      have hassoc : Associated p ℘ := ⟨Units.map C.toMonoidHom u⁻¹, by simp [℘, mul_comm]⟩
      have h℘i : Irreducible ℘ := hassoc.irreducible hp.irreducible
      set k := ℘.natDegree
      have hk1 : 1 ≤ k := h℘i.natDegree_pos
      have hmk : m * k ≤ d := by rwa [natDegree_pow, ← hmem.2.1] at hdeg
      have hkd : k ≤ d := (Nat.le_mul_of_pos_left k hm).trans hmk
      have hm_le : m ≤ d / k := (Nat.le_div_iff_mul_le hk1).mpr hmk
      have h℘_mem : ℘ ∈ monicIrreduciblesFinset K k :=
        mem_monicIrreduciblesFinset.mpr ⟨hmem.1, h℘i, rfl⟩
      rw [carlitzL_eq_prod_primes]
      exact (hassoc.pow_pow).dvd.trans ((pow_dvd_pow ℘ hm_le).trans
        ((Finset.dvd_prod_of_mem _ h℘_mem).trans
          (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hk1, hkd⟩))))
  · intro a b hrel ha hb hab0 hdeg
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
    rw [natDegree_mul ha0 hb0] at hdeg
    exact hrel.mul_dvd (ha ha0 (by omega)) (hb hb0 (by omega))

private lemma isRelPrime_of_monic_irreducible {K : Type*} [Field K] {p q : K[X]}
    (hpm : p.Monic) (hpi : Irreducible p) (hqm : q.Monic) (hqi : Irreducible q) (hne : p ≠ q) :
    IsRelPrime p q := fun _ hdp hdq ↦ by
  classical
  rcases hpi.dvd_iff.mp hdp with hu | hap
  · exact hu
  · rcases hqi.dvd_iff.mp hdq with hu | haq
    · exact hu
    · exact False.elim (hne (by
        rw [← hpm.normalize_eq_self, ← hqm.normalize_eq_self]
        exact normalize_eq_normalize_iff_associated.mpr (hap.trans haq.symm)))

/-- Universal divisibility characterization of `carlitzL K d` over monic polynomials of degree `d`:
`carlitzL K d` divides `h` if and only if every monic polynomial of `natDegree = d` divides `h`. -/
theorem carlitzL_dvd_iff_forall_monicPolysOfNatDegree {K : Type*} [Field K] [Finite K]
    {d : ℕ} {h : K[X]} :
    carlitzL K d ∣ h ↔ ∀ f ∈ monicPolysOfNatDegree K d, f ∣ h := by
  constructor
  · intro hL f hf
    obtain ⟨hfm, hdeg⟩ := (mem_monicPolysOfNatDegree d).mp hf
    exact (dvd_carlitzL_of_natDegree_le hfm.ne_zero hdeg.le).trans hL
  · intro hdiv
    rw [carlitzL_eq_prod_primes,
      ← Finset.prod_sigma (Finset.Icc 1 d) (monicIrreduciblesFinset K) (fun x ↦ x.2 ^ (d / x.1))]
    refine Finset.prod_dvd_of_isRelPrime (fun x hx y hy hxy ↦ ?_) fun x hx ↦ ?_
    · obtain ⟨_, hxm, hxi, hxdeg⟩ := by
        simpa [Finset.mem_sigma, mem_monicIrreduciblesFinset] using hx
      obtain ⟨_, hym, hyi, hydeg⟩ := by
        simpa [Finset.mem_sigma, mem_monicIrreduciblesFinset] using hy
      have hne : x.2 ≠ y.2 := fun heq ↦ hxy (Sigma.ext (by rw [← hxdeg, ← hydeg, heq])
        (heq_of_eq heq))
      exact (isRelPrime_of_monic_irreducible hxm hxi hym hyi hne).pow
    · obtain ⟨h℘m, _, h℘deg⟩ := mem_monicIrreduciblesFinset.mp (Finset.mem_sigma.mp hx).2
      let f : K[X] := X ^ (d - d / x.1 * x.1) * x.2 ^ (d / x.1)
      have hfm : f.Monic := (monic_X_pow _).mul (h℘m.pow _)
      have hfdeg : f.natDegree = d := by
        rw [Monic.natDegree_mul (monic_X_pow _) (h℘m.pow _), natDegree_X_pow, h℘m.natDegree_pow,
          h℘deg, Nat.sub_add_cancel (Nat.div_mul_le_self d x.1)]
      exact (dvd_mul_left _ _).trans (hdiv f ((mem_monicPolysOfNatDegree d).mpr ⟨hfm, hfdeg⟩))

/-- Universal divisibility characterization of `carlitzL K d` over all nonzero polynomials of
degree `d`: `carlitzL K d` divides `h` if and only if every nonzero polynomial of `natDegree = d`
divides `h`. -/
theorem carlitzL_dvd_iff_forall_polysOfNatDegree {K : Type*} [Field K] [Finite K]
    {d : ℕ} {h : K[X]} :
    carlitzL K d ∣ h ↔ ∀ f ∈ polysOfNatDegree K d, f ∣ h := by
  constructor
  · intro hL f hf
    obtain ⟨hf0, hdeg⟩ := (mem_polysOfNatDegree d).mp hf
    exact (dvd_carlitzL_of_natDegree_le hf0 hdeg.le).trans hL
  · intro hdiv
    refine carlitzL_dvd_iff_forall_monicPolysOfNatDegree.mpr fun f hf ↦ ?_
    obtain ⟨hfm, hdeg⟩ := (mem_monicPolysOfNatDegree d).mp hf
    exact hdiv f ((mem_polysOfNatDegree d).mpr ⟨hfm.ne_zero, hdeg⟩)

/-- Normalized least common multiple identity over monic polynomials of degree `d`:
`(monicPolysOfNatDegree K d).lcm id = carlitzL K d`. -/
theorem lcm_monicPolysOfNatDegree_eq_carlitzL (K : Type*) [Field K] [Finite K] [DecidableEq K]
    (d : ℕ) : (monicPolysOfNatDegree K d).lcm id = carlitzL K d := by
  rw [← Finset.normalize_lcm, ← (monic_carlitzL K d).normalize_eq_self]
  exact normalize_eq_normalize
    (Finset.lcm_dvd (carlitzL_dvd_iff_forall_monicPolysOfNatDegree.mp dvd_rfl))
    (carlitzL_dvd_iff_forall_monicPolysOfNatDegree.mpr fun _ hf ↦ Finset.dvd_lcm hf)

/-- Normalized least common multiple identity over all nonzero polynomials of degree `d`:
`(polysOfNatDegree K d).lcm id = carlitzL K d`. -/
theorem lcm_polysOfNatDegree_eq_carlitzL (K : Type*) [Field K] [Finite K] [DecidableEq K]
    (d : ℕ) : (polysOfNatDegree K d).lcm id = carlitzL K d := by
  rw [← Finset.normalize_lcm, ← (monic_carlitzL K d).normalize_eq_self]
  exact normalize_eq_normalize
    (Finset.lcm_dvd (carlitzL_dvd_iff_forall_polysOfNatDegree.mp dvd_rfl))
    (carlitzL_dvd_iff_forall_polysOfNatDegree.mpr fun _ hf ↦ Finset.dvd_lcm hf)

end PrimeFactorizationsAndLcm

/-! ### 4. Fundamental Carlitz Product Identities -/

section ProductIdentities

/-- Difference-of-powers product identity for `carlitzD`:
`carlitzD K d = ∏ i ∈ Finset.range d, (X ^ Nat.card K ^ d - X ^ Nat.card K ^ i)`. -/
theorem carlitzD_eq_prod_sub (K : Type*) [Field K] [Finite K] (d : ℕ) :
    carlitzD K d = ∏ i ∈ Finset.range d, (X ^ Nat.card K ^ d - X ^ Nat.card K ^ i) := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [carlitzD_succ, ih, ← Finset.prod_pow, bracketPoly_def]
    have hpow : ∀ i : ℕ,
        ((X : K[X]) ^ Nat.card K ^ k - X ^ Nat.card K ^ i) ^ Nat.card K =
          X ^ Nat.card K ^ (k + 1) - X ^ Nat.card K ^ (i + 1) := fun i ↦ by
      rw [TauCeti.FiniteField.sub_pow_natCard K K[X], ← pow_mul, ← pow_mul, pow_succ, pow_succ]
    simp_rw [hpow, Finset.prod_range_succ' (fun i ↦
      (X : K[X]) ^ Nat.card K ^ (k + 1) - X ^ Nat.card K ^ i) k, pow_zero, pow_one, mul_comm]

private noncomputable def tupleToPoly (K : Type*) [Field K] (d : ℕ) (v : Fin d → K) : K[X] :=
  ∑ k : Fin d, C (v k) * X ^ (k : ℕ)

private theorem coeff_tupleToPoly {K : Type*} [Field K] {d : ℕ} (v : Fin d → K) (k : Fin d) :
    (tupleToPoly K d v).coeff (k : ℕ) = v k := by
  rw [tupleToPoly, finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; rw [coeff_C_mul_X_pow, ite_eq_right (Fin.val_injective.ne hjk.symm)]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

private theorem tupleToPoly_injective (K : Type*) [Field K] (d : ℕ) :
    Function.Injective (tupleToPoly K d) := fun v₁ v₂ h ↦ by
  ext k; rw [← coeff_tupleToPoly v₁ k, ← coeff_tupleToPoly v₂ k, h]

private theorem degree_tupleToPoly_lt {K : Type*} [Field K] {d : ℕ} (v : Fin d → K) :
    (tupleToPoly K d v).degree < (d : WithBot ℕ) := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun k _ ↦ ?_)
  exact (degree_C_mul_X_pow_le (k : ℕ) (v k)).trans_lt (WithBot.coe_lt_coe.mpr k.is_lt)

private theorem tupleToPoly_neg {K : Type*} [Field K] {d : ℕ} (v : Fin d → K) :
    tupleToPoly K d (-v) = -tupleToPoly K d v := by simp [tupleToPoly, Finset.sum_neg_distrib]

private theorem tupleToPoly_eq_of_degree_lt {K : Type*} [Field K] {d : ℕ} {g : K[X]}
    (hg : g.degree < (d : WithBot ℕ)) :
    g = tupleToPoly K d (fun k : Fin d ↦ g.coeff (k : ℕ)) := by
  by_cases hg0 : g = 0
  · subst hg0; simp [tupleToPoly]
  · conv_lhs => rw [g.as_sum_range_C_mul_X_pow' ((natDegree_lt_iff_degree_lt hg0).mpr hg)]
    rw [tupleToPoly, Fin.sum_univ_eq_sum_range (fun i ↦ C (g.coeff i) * X ^ i)]

private theorem eval_tupleToPoly_pow {K : Type*} [Field K] [Finite K] {d : ℕ} (v : Fin d → K)
    (m : ℕ) :
    (tupleToPoly K d v) ^ (Nat.card K ^ m) =
      ∑ k : Fin d, C (v k) * ((X : K[X]) ^ (k : ℕ)) ^ (Nat.card K ^ m) := by
  let _ := Fintype.ofFinite K
  have hfro : ∀ a : K[X], a ^ (Nat.card K ^ m) = ((FiniteField.frobeniusAlgHom K K[X]) ^ m) a :=
    fun a ↦ (TauCeti.FiniteField.frobeniusAlgHom_pow_apply K K[X] m a).symm
  rw [hfro, tupleToPoly, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← smul_eq_C_mul, map_smul, ← hfro, smul_eq_C_mul]

private theorem monicPolysOfNatDegree_eq_image (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (d : ℕ) :
    monicPolysOfNatDegree K d =
      Finset.univ.image (fun v : Fin d → K ↦ X ^ d + tupleToPoly K d v) := by
  ext f; rw [mem_monicPolysOfNatDegree, Finset.mem_image]; constructor
  · rintro ⟨hfm, hdeg⟩
    have hlt : (f - X ^ d).degree < (d : WithBot ℕ) := by
      rw [degree_lt_iff_coeff_zero]; intro m hm; rw [coeff_sub, coeff_X_pow]
      rcases eq_or_lt_of_le hm with rfl | hgt
      · simp [← hdeg, hfm.leadingCoeff]
      · simp [hgt.ne', coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt)]
    exact ⟨fun k ↦ (f - X ^ d).coeff (k : ℕ), Finset.mem_univ _,
      by rw [← tupleToPoly_eq_of_degree_lt hlt, add_sub_cancel]⟩
  · rintro ⟨v, -, rfl⟩
    have hlt : (tupleToPoly K d v).degree < (X ^ d : K[X]).degree := by
      rw [degree_X_pow]; exact degree_tupleToPoly_lt v
    exact ⟨(monic_X_pow d).add_of_left hlt, by
      rw [natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hlt), natDegree_X_pow]⟩

private noncomputable def mooreMatrixPoly (K : Type*) [Field K] (d : ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) (Polynomial K[X]) :=
  let colPoly : Fin (d + 1) → Polynomial K[X] :=
    Fin.snoc (fun k : Fin d ↦ Polynomial.C ((X : K[X]) ^ (k : ℕ))) Polynomial.X
  Matrix.of fun i j ↦ colPoly j ^ (Nat.card K ^ (i : ℕ))

private lemma mooreMatrixPoly_det_eval_vanish {K : Type*} [Field K] [Finite K] (d : ℕ)
    (v : Fin d → K) : (mooreMatrixPoly K d).det.eval (tupleToPoly K d v) = 0 := by
  let g := tupleToPoly K d v
  rw [show (mooreMatrixPoly K d).det.eval g =
      ((mooreMatrixPoly K d).map (Polynomial.evalRingHom g)).det from
    RingHom.map_det (Polynomial.evalRingHom g) (mooreMatrixPoly K d)]
  refine Matrix.det_eq_zero_of_not_linearIndependent_cols (Fintype.not_linearIndependent_iff.mpr ?_)
  let c : Fin (d + 1) → K[X] := Fin.snoc (fun k : Fin d ↦ -C (v k)) 1
  refine ⟨c, ?_, ⟨Fin.last d, by simp [c]⟩⟩
  ext i; rw [Finset.sum_apply, Pi.zero_apply, Fin.sum_univ_castSucc]
  have hlast : (c (Fin.last d) • ((mooreMatrixPoly K d).map
      (Polynomial.evalRingHom g)).col (Fin.last d)) i = g ^ (Nat.card K ^ (i : ℕ)) := by
    simp [c, mooreMatrixPoly]
  have hsum : (∑ k : Fin d, (c k.castSucc • ((mooreMatrixPoly K d).map
      (Polynomial.evalRingHom g)).col k.castSucc) i) =
      -∑ k : Fin d, C (v k) * ((X : K[X]) ^ (k : ℕ)) ^ (Nat.card K ^ (i : ℕ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [c, mooreMatrixPoly, smul_eq_mul]
  rw [hlast, hsum, ← eval_tupleToPoly_pow v (i : ℕ), neg_add_cancel]

private lemma det_vandermonde_X_pow_ne_zero (K : Type*) [Field K] [Finite K] (d : ℕ) :
    (Matrix.vandermonde fun i : Fin d ↦ (X : K[X]) ^ (Nat.card K ^ (i : ℕ))).det ≠ 0 := by
  rw [Matrix.det_vandermonde_ne_zero_iff]; intro i j hij
  have hdeg := congrArg natDegree hij; simp only [natDegree_X_pow] at hdeg
  exact Fin.val_injective (Nat.pow_right_injective Finite.one_lt_card hdeg)

private lemma mooreMatrixPoly_det_deg_lc (K : Type*) [Field K] [Finite K] (d : ℕ) :
    let Δ := (Matrix.vandermonde fun i : Fin d ↦ (X : K[X]) ^ (Nat.card K ^ (i : ℕ))).det
    (mooreMatrixPoly K d).det.degree = ((Nat.card K ^ d : ℕ) : WithBot ℕ) ∧
      (mooreMatrixPoly K d).det.leadingCoeff = Δ := by
  classical
  let Δ := (Matrix.vandermonde fun i : Fin d ↦ (X : K[X]) ^ (Nat.card K ^ (i : ℕ))).det
  let coeff_i : Fin (d + 1) → K[X] := fun i ↦ (-1 : K[X]) ^ ((i : ℕ) + d) *
    (Matrix.of fun r c : Fin d ↦ ((X : K[X]) ^ (c : ℕ)) ^ (Nat.card K ^ (i.succAbove r : ℕ))).det
  have hlap : (mooreMatrixPoly K d).det =
      ∑ i : Fin (d + 1), Polynomial.C (coeff_i i) * Polynomial.X ^ (Nat.card K ^ (i : ℕ)) := by
    rw [mooreMatrixPoly, Matrix.det_succ_column _ (Fin.last d)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : ((mooreMatrixPoly K d).submatrix i.succAbove (Fin.last d).succAbove).det =
        Polynomial.C ((Matrix.of fun r c : Fin d ↦
          ((X : K[X]) ^ (c : ℕ)) ^ (Nat.card K ^ (i.succAbove r : ℕ))).det) := by
      rw [RingHom.map_det (Polynomial.C : K[X] →+* _)]
      congr 1; ext r c; simp [mooreMatrixPoly, Fin.succAbove_last]
    change (-1) ^ ((i : ℕ) + (Fin.last d : ℕ)) * (mooreMatrixPoly K d) i (Fin.last d) *
      ((mooreMatrixPoly K d).submatrix i.succAbove (Fin.last d).succAbove).det = _
    rw [show (mooreMatrixPoly K d) i (Fin.last d) = Polynomial.X ^ (Nat.card K ^ (i : ℕ)) by
        simp [mooreMatrixPoly], hsub, show (-1 : Polynomial K[X]) ^ ((i : ℕ) + (Fin.last d : ℕ)) =
        Polynomial.C ((-1 : K[X]) ^ ((i : ℕ) + d)) by simp [Fin.val_last]]
    dsimp only [coeff_i]; rw [Polynomial.C_mul]; ring
  have htop : Polynomial.C (coeff_i (Fin.last d)) *
      Polynomial.X ^ (Nat.card K ^ (Fin.last d : ℕ)) =
      Polynomial.C Δ * Polynomial.X ^ (Nat.card K ^ d) := by
    have h1 : (-1 : K[X]) ^ (d + d) = 1 := by rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    have h2 : (Matrix.of fun r c : Fin d ↦
        ((X : K[X]) ^ (c : ℕ)) ^ (Nat.card K ^ ((Fin.last d).succAbove r : ℕ))).det = Δ := by
      congr 1; ext r c; simp [Matrix.vandermonde_apply, Fin.succAbove_last, ← pow_mul, mul_comm]
    dsimp only [coeff_i]; rw [Fin.val_last, h1, one_mul, h2]
  have hsplit : (mooreMatrixPoly K d).det = (∑ i ∈ Finset.univ.erase (Fin.last d),
      Polynomial.C (coeff_i i) * Polynomial.X ^ (Nat.card K ^ (i : ℕ))) +
      Polynomial.C Δ * Polynomial.X ^ (Nat.card K ^ d) := by
    rw [hlap, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last d)), add_comm, htop]
  have hrest : (∑ i ∈ Finset.univ.erase (Fin.last d), Polynomial.C (coeff_i i) *
      Polynomial.X ^ (Nat.card K ^ (i : ℕ))).degree < ((Nat.card K ^ d : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe (Nat.card K ^ d))).mpr fun i hi ↦
        (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr
          (Nat.pow_lt_pow_right (Finite.one_lt_card (α := K))
            (Fin.val_lt_last (Finset.mem_erase.mp hi).1))))
  have htop_deg : (Polynomial.C Δ * Polynomial.X ^ (Nat.card K ^ d)).degree =
      ((Nat.card K ^ d : ℕ) : WithBot ℕ) :=
    Polynomial.degree_C_mul_X_pow _ (det_vandermonde_X_pow_ne_zero K d)
  exact ⟨by rw [hsplit, Polynomial.degree_add_eq_right_of_degree_lt (htop_deg ▸ hrest), htop_deg],
    by rw [hsplit, Polynomial.leadingCoeff_add_of_degree_lt (htop_deg ▸ hrest),
      Polynomial.leadingCoeff_C_mul_X_pow]⟩

/-- Carlitz factorial `D_d` equals the product of all monic polynomials in `K[X]` of
`natDegree = d`. -/
theorem carlitzD_eq_prod_monicPolys (K : Type*) [Field K] [Finite K] (d : ℕ) :
    carlitzD K d = ∏ f ∈ monicPolysOfNatDegree K d, f := by
  classical
  let _ := Fintype.ofFinite K
  let P := (mooreMatrixPoly K d).det
  let Δ := (Matrix.vandermonde fun i : Fin d ↦ (X : K[X]) ^ (Nat.card K ^ (i : ℕ))).det
  have hΔ_ne : Δ ≠ 0 := det_vandermonde_X_pow_ne_zero K d
  obtain ⟨hP_deg, hP_lc⟩ := mooreMatrixPoly_det_deg_lc K d
  let Q : Polynomial K[X] := ∏ v : Fin d → K, (Polynomial.X - Polynomial.C (tupleToPoly K d v))
  have hQ_mon : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hQ_deg : Q.natDegree = Nat.card K ^ d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin]
  have hPQ : P = Polynomial.C Δ * Q := by
    refine Polynomial.eq_of_degree_sub_lt_of_eval_index_eq Finset.univ
      (fun v₁ _ v₂ _ hv ↦ tupleToPoly_injective K d hv) ?_ fun v _ ↦ ?_
    · have hcard : ((Finset.univ : Finset (Fin d → K)).card : WithBot ℕ) =
          ((Nat.card K ^ d : ℕ) : WithBot ℕ) := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin]
      have hP_ne : P ≠ 0 := fun hP0 ↦ by
        dsimp only [P] at hP0
        rw [hP0, Polynomial.degree_zero] at hP_deg; exact WithBot.bot_ne_coe hP_deg
      have hCQ_deg : (Polynomial.C Δ * Q).degree = ((Nat.card K ^ d : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_C_mul hΔ_ne, Polynomial.degree_eq_natDegree hQ_mon.ne_zero, hQ_deg]
      have hCQ_lc : (Polynomial.C Δ * Q).leadingCoeff = Δ := by
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hQ_mon.leadingCoeff, mul_one]
      rw [hcard]
      exact (Polynomial.degree_sub_lt_left (hP_deg.trans hCQ_deg.symm) hP_ne
        (hP_lc.trans hCQ_lc.symm)).trans_eq hP_deg
    · rw [mooreMatrixPoly_det_eval_vanish d v, Polynomial.eval_mul, Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ v), mul_zero]; simp
  have heval_rhs : (Polynomial.C Δ * Q).eval ((X : K[X]) ^ d) =
      Δ * ∏ f ∈ monicPolysOfNatDegree K d, f := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    congr 1; simp_rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [monicPolysOfNatDegree_eq_image, Finset.prod_image
      (fun v₁ _ v₂ _ hv ↦ tupleToPoly_injective K d (add_left_cancel hv))]
    refine Finset.prod_bij (fun v _ ↦ -v) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ neg_inj.mp h) (fun v _ ↦ ⟨-v, Finset.mem_univ _, neg_neg v⟩)
      fun v _ ↦ by rw [tupleToPoly_neg, ← sub_eq_add_neg]
  have heval_lhs : P.eval ((X : K[X]) ^ d) = Δ * carlitzD K d := by
    let f : ℕ → K[X] := fun n ↦ X ^ (Nat.card K ^ n)
    have hev : P.eval ((X : K[X]) ^ d) =
        ((mooreMatrixPoly K d).map (Polynomial.evalRingHom ((X : K[X]) ^ d))).det :=
      RingHom.map_det (Polynomial.evalRingHom ((X : K[X]) ^ d)) (mooreMatrixPoly K d)
    have hmat : (mooreMatrixPoly K d).map (Polynomial.evalRingHom ((X : K[X]) ^ d)) =
        Matrix.vandermonde fun i : Fin (d + 1) ↦ f (i : ℕ) := by
      ext i j; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;>
        simp [f, mooreMatrixPoly, Matrix.vandermonde_apply, ← pow_mul, mul_comm]
    rw [hev, hmat, Matrix.det_vandermonde, Fin.prod_univ_castSucc, carlitzD_eq_prod_sub]
    have hlast : ∏ j ∈ Finset.Ioi (Fin.last d), (f j - f (Fin.last d)) = 1 :=
      Finset.prod_eq_one fun j hj ↦ absurd (Finset.mem_Ioi.mp hj) (not_lt_of_ge (Fin.le_last j))
    have hsplit : ∀ k : Fin d, ∏ j ∈ Finset.Ioi k.castSucc, (f j - f k.castSucc) =
        (f d - f k) * ∏ l ∈ Finset.Ioi k, (f l - f k) := fun k ↦ by
      have hIoi : Finset.Ioi k.castSucc =
          insert (Fin.last d) ((Finset.Ioi k).map Fin.castSuccEmb) := by
        ext j; refine Fin.lastCases ?_ (fun l ↦ ?_) j
        · simp [Fin.castSucc_lt_last]
        · simp [Fin.castSucc_lt_castSucc_iff, Fin.le_last]
      rw [hIoi, Finset.prod_insert (by simp [Fin.castSucc_lt_last]), Finset.prod_map]; rfl
    have hprod_fin : ∏ k : Fin d, (f d - f k) = ∏ i ∈ Finset.range d, (f d - f i) :=
      Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ f d - f i) d
    rw [hlast, mul_one]; simp_rw [hsplit]
    rw [Finset.prod_mul_distrib, hprod_fin, ← Matrix.det_vandermonde, mul_comm]
  exact mul_left_cancel₀ hΔ_ne (by rw [← heval_lhs, ← heval_rhs, hPQ])

private lemma char_two_or_natCard_odd (K : Type*) [Field K] [Finite K] :
    CharP K 2 ∨ Odd (Nat.card K) := by
  let _ := Fintype.ofFinite K
  obtain ⟨p, _, k, _, hcard⟩ := FiniteField.card' K
  rcases (CharP.char_is_prime K p).eq_two_or_odd with rfl | hp_odd
  · exact Or.inl ‹CharP K 2›
  · exact Or.inr (by rw [Nat.card_eq_fintype_card, hcard]; exact (Nat.odd_iff.mpr hp_odd).pow)

private lemma neg_one_eq_one_of_char_two {K : Type*} [Field K] (h2 : CharP K 2) : (-1 : K) = 1 :=
  neg_eq_iff_add_eq_zero.mpr (by rw [one_add_one_eq_two]; exact CharP.cast_eq_zero K 2)

private lemma prod_units_C_eq_neg_one (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    (∏ u : Kˣ, C (u : K)) = -1 := by
  calc (∏ u : Kˣ, C (u : K)) = C (∏ u : Kˣ, (u : K)) := by rw [← map_prod]
    _ = C ((∏ u : Kˣ, u : Kˣ) : K) := by rw [Units.coe_prod]
    _ = -1 := by rw [FiniteField.prod_univ_units_id_eq_neg_one, Units.val_neg, Units.val_one,
        map_neg, map_one]

private lemma neg_one_pow_natCard_pow (K : Type*) [Field K] [Finite K] (d : ℕ) :
    (-1 : K[X]) ^ (Nat.card K ^ d) = -1 := by
  rcases char_two_or_natCard_odd K with h2 | hodd
  · have hnegP : (-1 : K[X]) = 1 := by rw [← C_1, ← C_neg, neg_one_eq_one_of_char_two h2, C_1]
    rw [hnegP, one_pow]
  · exact hodd.pow.neg_one_pow

private lemma prod_C_mul_monic {K : Type*} [Field K] [Finite K] (S T : Finset K[X])
    (hS : ∀ a ∈ S, a.Monic)
    (hmem : ∀ g : K[X], g ∈ T ↔ ∃ a ∈ S, ∃ u : Kˣ, C (u : K) * a = g) :
    ∏ g ∈ T, g = (-1 : K[X]) ^ S.card * (∏ a ∈ S, a) ^ (Nat.card K - 1) := by
  classical
  let _ := Fintype.ofFinite K
  have hbij : ∏ g ∈ T, g = ∏ au ∈ S ×ˢ (Finset.univ : Finset Kˣ), C (au.2 : K) * au.1 := by
    refine (Finset.prod_bij (fun (au : K[X] × Kˣ) _ ↦ C (au.2 : K) * au.1)
      ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · rintro ⟨a, u⟩ hau; exact (hmem _).mpr ⟨a, (Finset.mem_product.mp hau).1, u, rfl⟩
    · rintro ⟨a₁, u₁⟩ hau₁ ⟨a₂, u₂⟩ hau₂ (heq : C (u₁ : K) * a₁ = C (u₂ : K) * a₂)
      have ha₁ := hS a₁ (Finset.mem_product.mp hau₁).1
      have ha₂ := hS a₂ (Finset.mem_product.mp hau₂).1
      have hlc := congrArg leadingCoeff heq
      rw [leadingCoeff_mul, leadingCoeff_C, ha₁.leadingCoeff, mul_one,
        leadingCoeff_mul, leadingCoeff_C, ha₂.leadingCoeff, mul_one] at hlc
      obtain rfl : u₁ = u₂ := Units.ext hlc
      exact Prod.ext (mul_left_cancel₀ (C_ne_zero.mpr u₁.ne_zero) heq) rfl
    · intro g hg; obtain ⟨a, ha, u, rfl⟩ := (hmem g).mp hg
      exact ⟨(a, u), Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩, rfl⟩
  rw [hbij, Finset.prod_product]
  have hinner : ∀ a ∈ S, ∏ u : Kˣ, (C (u : K) * a) = -1 * a ^ (Nat.card K - 1) := fun a _ ↦ by
    rw [Finset.prod_mul_distrib, prod_units_C_eq_neg_one, Finset.prod_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, Nat.card_units]
  rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow]

private lemma prod_polysOfNatDegree_eq (K : Type*) [Field K] [Finite K] (d : ℕ) :
    (∏ g ∈ polysOfNatDegree K d, g) = -(carlitzD K d ^ (Nat.card K - 1)) := by
  have hprod := prod_C_mul_monic (monicPolysOfNatDegree K d) (polysOfNatDegree K d)
    (fun a ha ↦ ((mem_monicPolysOfNatDegree d).mp ha).1) fun g ↦ by
    rw [mem_polysOfNatDegree]; constructor
    · rintro ⟨hg0, hdeg⟩; obtain ⟨ham, had, heq⟩ := monicAssociate_mem hg0
      exact ⟨_, (mem_monicPolysOfNatDegree d).mpr ⟨ham, had.trans hdeg⟩, _, heq⟩
    · rintro ⟨a, ha, u, rfl⟩; obtain ⟨ham, hdeg⟩ := (mem_monicPolysOfNatDegree d).mp ha
      exact ⟨mul_ne_zero (C_ne_zero.mpr u.ne_zero) ham.ne_zero,
        by rw [natDegree_C_mul u.ne_zero, hdeg]⟩
  rwa [card_monicPolysOfNatDegree, neg_one_pow_natCard_pow, ← carlitzD_eq_prod_monicPolys,
    neg_one_mul] at hprod

/-- Base evaluation `carlitzSmallProd K 1 = -1`. -/
theorem carlitzSmallProd_one (K : Type*) [Field K] [Finite K] : carlitzSmallProd K 1 = -1 := by
  rw [carlitzSmallProd_succ, carlitzSmallProd_zero, one_mul, prod_polysOfNatDegree_eq,
    carlitzD_zero, one_pow]

/-- Fundamental Carlitz product identity:
`carlitzSmallProd K d * carlitzL K d = (-1) ^ d * carlitzD K d`. -/
theorem carlitzSmallProd_mul_carlitzL (K : Type*) [Field K] [Finite K] (d : ℕ) :
    carlitzSmallProd K d * carlitzL K d = (-1 : K[X]) ^ d * carlitzD K d := by
  induction d with
  | zero => simp
  | succ k ih =>
    have hq : 1 ≤ Nat.card K := Nat.card_pos
    rw [carlitzSmallProd_succ, carlitzL_succ, carlitzD_succ, prod_polysOfNatDegree_eq]
    calc (carlitzSmallProd K k * -(carlitzD K k ^ (Nat.card K - 1))) *
          (bracketPoly K (k + 1) * carlitzL K k)
      _ = -(carlitzSmallProd K k * carlitzL K k) * bracketPoly K (k + 1) *
            carlitzD K k ^ (Nat.card K - 1) := by ring
      _ = -((-1 : K[X]) ^ k * carlitzD K k) * bracketPoly K (k + 1) *
            carlitzD K k ^ (Nat.card K - 1) := by rw [ih]
      _ = (-1 : K[X]) ^ (k + 1) * bracketPoly K (k + 1) *
            (carlitzD K k ^ 1 * carlitzD K k ^ (Nat.card K - 1)) := by
          rw [pow_succ', pow_one]; ring
      _ = (-1 : K[X]) ^ (k + 1) * (bracketPoly K (k + 1) * carlitzD K k ^ Nat.card K) := by
          rw [← pow_add, Nat.add_sub_cancel' hq, mul_assoc]

/-- Shifted Carlitz product identity for `1 ≤ d`:
`carlitzSmallProd K d * carlitzL K (d - 1) = (-1) ^ d * carlitzD K (d - 1) ^ Nat.card K`. -/
theorem carlitzSmallProd_mul_carlitzL_pred (K : Type*) [Field K] [Finite K] {d : ℕ}
    (hd : 1 ≤ d) :
    carlitzSmallProd K d * carlitzL K (d - 1) =
      (-1 : K[X]) ^ d * carlitzD K (d - 1) ^ Nat.card K := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h := carlitzSmallProd_mul_carlitzL K (k + 1)
  rw [carlitzL_succ, carlitzD_succ] at h; rw [Nat.add_sub_cancel]
  exact mul_left_cancel₀ (bracketPoly_ne_zero K (Nat.succ_pos k)) (by linear_combination h)

end ProductIdentities

/-! ### 5. Wilson Congruence and Supercongruence Relations -/

section WilsonAndCongruences

/-- **Wilson's congruence for polynomials**: for every irreducible `p : K[X]` over a finite
field `K`, `p ∣ carlitzSmallProd K p.natDegree + 1`. -/
theorem wilson_congruence {K : Type*} [Field K] [Finite K] {p : K[X]} (hp : Irreducible p) :
    p ∣ carlitzSmallProd K p.natDegree + 1 := by
  classical
  let R := K[X] ⧸ Ideal.span {p}
  have hmax : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp
  let _ : Field R := Ideal.Quotient.field (Ideal.span {p})
  have hfin : Finite R := Nat.finite_of_card_ne_zero (by
    rw [natCard_quotient_span_eq_polyNorm hp.ne_zero, ne_eq, polyNorm_eq_zero_iff]
    exact hp.ne_zero)
  let _ := Fintype.ofFinite R
  let mk : K[X] →+* R := Ideal.Quotient.mk (Ideal.span {p})
  let m : K[X] := C p.leadingCoeff⁻¹ * p
  have hm_monic : m.Monic := by
    rw [Monic.def, leadingCoeff_mul, leadingCoeff_C,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp.ne_zero)]
  have hassoc : Associated p m :=
    (associated_unit_mul_left p _
      ((IsUnit.mk0 _ (inv_ne_zero (leadingCoeff_ne_zero.mpr hp.ne_zero))).map C)).symm
  have hm_deg : m.natDegree = p.natDegree :=
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hassoc).symm
  have hspan : Ideal.span {p} = Ideal.span {m} := Ideal.span_singleton_eq_span_singleton.mpr hassoc
  let S := (Finset.range p.natDegree).biUnion (polysOfNatDegree K)
  have hS_ne_zero : ∀ g ∈ S, mk g ≠ 0 := fun g hg hmk0 ↦ by
    obtain ⟨j, hj, hgj⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨hg0, hdeg⟩ := (mem_polysOfNatDegree j).mp hgj
    have hdvd : p ∣ g := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
    exact absurd ((natDegree_le_of_dvd hdvd hg0).trans_lt
      (hdeg ▸ Finset.mem_range.mp hj)) (lt_irrefl _)
  have hprod_mk : mk (carlitzSmallProd K p.natDegree) = ∏ u : Rˣ, (u : R) := by
    rw [carlitzSmallProd_eq_prod_biUnion, map_prod]
    refine Finset.prod_bij (fun g hg ↦ Units.mk0 (mk g) (hS_ne_zero g hg))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro g₁ hg₁ g₂ hg₂ heq
      have hdvd : p ∣ g₁ - g₂ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
        (by rw [map_sub, sub_eq_zero]; exact congrArg Units.val heq))
      by_contra hne
      obtain ⟨j₁, hj₁, hgj₁⟩ := Finset.mem_biUnion.mp hg₁
      obtain ⟨j₂, hj₂, hgj₂⟩ := Finset.mem_biUnion.mp hg₂
      have hdeg₁ : g₁.natDegree < p.natDegree :=
        ((mem_polysOfNatDegree j₁).mp hgj₁).2 ▸ Finset.mem_range.mp hj₁
      have hdeg₂ : g₂.natDegree < p.natDegree :=
        ((mem_polysOfNatDegree j₂).mp hgj₂).2 ▸ Finset.mem_range.mp hj₂
      exact absurd (natDegree_le_of_dvd hdvd (sub_ne_zero.mpr hne))
        (not_le_of_gt ((natDegree_sub_le g₁ g₂).trans_lt (max_lt hdeg₁ hdeg₂)))
    · intro u _; obtain ⟨h, hh⟩ := Ideal.Quotient.mk_surjective (u : R); let g := h %ₘ m
      have hgm : mk g = (u : R) := by
        rw [← hh, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, hspan,
          Ideal.mem_span_singleton]
        exact ⟨-(h /ₘ m), by linear_combination modByMonic_add_div h m⟩
      have hg0 : g ≠ 0 := fun hg ↦ u.ne_zero (by rw [← hgm, hg, map_zero])
      have hgdeg : g.natDegree < p.natDegree := by
        rw [← hm_deg]; exact (natDegree_lt_iff_degree_lt hg0).mpr
          ((degree_modByMonic_lt h hm_monic).trans_eq (degree_eq_natDegree hm_monic.ne_zero))
      exact ⟨g, Finset.mem_biUnion.mpr ⟨g.natDegree, Finset.mem_range.mpr hgdeg,
        (mem_polysOfNatDegree g.natDegree).mpr ⟨hg0, rfl⟩⟩, Units.ext hgm⟩
  have hmk_neg : mk (carlitzSmallProd K p.natDegree) = -1 := by
    rw [hprod_mk, ← Units.coe_prod, FiniteField.prod_univ_units_id_eq_neg_one, Units.val_neg,
      Units.val_one]
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_add, map_one, hmk_neg,
    neg_add_cancel]

private theorem prod_units_add_C_mul_aux (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (a b : K[X]) :
    ∏ u : Kˣ, (a + C (u : K) * b) = a ^ (Nat.card K - 1) - b ^ (Nat.card K - 1) := by
  set q := Nat.card K; have hq : 2 ≤ q := Finite.one_lt_card
  have hU : Fintype.card Kˣ = q - 1 := by rw [← Nat.card_eq_fintype_card, Nat.card_units]
  by_cases hb : b = 0
  · subst hb; simp [Finset.prod_const, hU, zero_pow (by omega : q - 1 ≠ 0)]
  · let F : Polynomial K[X] := Polynomial.X ^ (q - 1) - Polynomial.C (b ^ (q - 1))
    let G : Polynomial K[X] := ∏ u : Kˣ, (Polynomial.X + Polynomial.C (C (u : K) * b))
    have hF_mon : F.Monic := Polynomial.monic_X_pow_sub_C _ (by omega : q - 1 ≠ 0)
    have hF_deg : F.natDegree = q - 1 := Polynomial.natDegree_X_pow_sub_C _
    have hG_mon : G.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _
    have hG_deg : G.natDegree = q - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _]
      simp_rw [Polynomial.natDegree_X_add_C]; simp [hU]
    have hinj : Set.InjOn (fun u : Kˣ ↦ -C (u : K) * b) (Finset.univ : Finset Kˣ) :=
      fun _ _ _ _ hu ↦ Units.ext (C_injective (neg_inj.mp (mul_right_cancel₀ hb hu)))
    have hFG : F = G := by
      refine Polynomial.eq_of_degree_sub_lt_of_eval_index_eq Finset.univ hinj ?_ fun u _ ↦ ?_
      · rw [Finset.card_univ, hU]
        exact (Polynomial.degree_sub_lt_left
          (by rw [Polynomial.degree_eq_natDegree hF_mon.ne_zero,
            Polynomial.degree_eq_natDegree hG_mon.ne_zero, hF_deg, hG_deg])
          hF_mon.ne_zero (hF_mon.leadingCoeff.trans hG_mon.leadingCoeff.symm)).trans_eq
          (by rw [Polynomial.degree_eq_natDegree hF_mon.ne_zero, hF_deg])
      · simp only [F, G, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add]
        have hu_pow : (-C (u : K) * b) ^ (q - 1) = b ^ (q - 1) := by
          rw [show -C (u : K) * b = C (-(u : K)) * b by simp, mul_pow, ← C_pow,
            show q - 1 = Fintype.card K - 1 from by rw [← Nat.card_eq_fintype_card],
            FiniteField.pow_card_sub_one_eq_one _ (neg_ne_zero.mpr u.ne_zero), C_1, one_mul]
        rw [hu_pow, sub_self, Finset.prod_eq_zero (Finset.mem_univ u)]; simp [neg_mul]
    simpa [F, G, Polynomial.eval_prod] using (congrArg (Polynomial.eval a) hFG).symm

/-- Quotient of `carlitzD K p.natDegree` by a monic irreducible `p : K[X]`:
`carlitzD K d /ₘ p = (bracketPoly K d /ₘ p) * carlitzD K (d - 1) ^ Nat.card K`. -/
theorem carlitzD_divByMonic_eq {K : Type*} [Field K] [Finite K] {p : K[X]}
    (hpm : p.Monic) (hpi : Irreducible p) :
    carlitzD K p.natDegree /ₘ p =
      (bracketPoly K p.natDegree /ₘ p) * carlitzD K (p.natDegree - 1) ^ Nat.card K := by
  have hd : 1 ≤ p.natDegree := hpi.natDegree_pos
  have hdvd : p ∣ bracketPoly K p.natDegree :=
    (dvd_bracketPoly_iff_natDegree_dvd hpi p.natDegree).mpr dvd_rfl
  have hbr : p * (bracketPoly K p.natDegree /ₘ p) = bracketPoly K p.natDegree := by
    have hdiv := modByMonic_add_div (bracketPoly K p.natDegree) p
    rwa [(modByMonic_eq_zero_iff_dvd hpm).mpr hdvd, zero_add] at hdiv
  have hD : carlitzD K p.natDegree =
      p * ((bracketPoly K p.natDegree /ₘ p) * carlitzD K (p.natDegree - 1) ^ Nat.card K) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, carlitzD_succ, Nat.sub_add_cancel hd, ← hbr, mul_assoc]
  rw [hD, mul_divByMonic_cancel_left _ hpm]

/-- **Mod-`℘^{q - 1}` supercongruence for `D_d / ℘ - F_d`**: for any monic polynomial
`p : K[X]` of degree `d = p.natDegree`, `p ^ (Nat.card K - 1)` divides
`carlitzD K d /ₘ p - carlitzSmallProd K d`. -/
theorem pow_card_sub_one_dvd_carlitzD_div_sub_carlitzSmallProd
    {K : Type*} [Field K] [Finite K] {p : K[X]} (hpm : p.Monic) :
    p ^ (Nat.card K - 1) ∣ carlitzD K p.natDegree /ₘ p - carlitzSmallProd K p.natDegree := by
  classical
  let _ := Fintype.ofFinite K; set d := p.natDegree; set q := Nat.card K
  have hD_div : carlitzD K d /ₘ p = ∏ f ∈ (monicPolysOfNatDegree K d).erase p, f := by
    have hD := carlitzD_eq_prod_monicPolys K d
    rw [← Finset.mul_prod_erase _ _ ((mem_monicPolysOfNatDegree d).mpr ⟨hpm, rfl⟩)] at hD
    rw [hD, mul_divByMonic_cancel_left _ hpm]
  let M_lt : Finset K[X] := (Finset.range d).biUnion (monicPolysOfNatDegree K)
  have hM_lt_mem : ∀ a : K[X], a ∈ M_lt ↔ a.Monic ∧ a.natDegree < d := fun a ↦ by
    simp only [M_lt, Finset.mem_biUnion, Finset.mem_range, mem_monicPolysOfNatDegree]
    exact ⟨fun ⟨j, hj, hm, hd⟩ ↦ ⟨hm, hd ▸ hj⟩, fun ⟨hm, hd⟩ ↦ ⟨a.natDegree, hd, hm, rfl⟩⟩
  have hbij_D : ∏ f ∈ (monicPolysOfNatDegree K d).erase p, f =
      ∏ a ∈ M_lt, ∏ u : Kˣ, (p + C (u : K) * a) := by
    rw [← Finset.prod_product (s := M_lt) (t := (Finset.univ : Finset Kˣ))
      (f := fun au ↦ p + C (au.2 : K) * au.1)]
    refine (Finset.prod_bij (fun (au : K[X] × Kˣ) _ ↦ p + C (au.2 : K) * au.1)
      ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · rintro ⟨a, u⟩ hau; obtain ⟨ham, had⟩ := (hM_lt_mem a).mp (Finset.mem_product.mp hau).1
      have hua0 : C (u : K) * a ≠ 0 := mul_ne_zero (C_ne_zero.mpr u.ne_zero) ham.ne_zero
      have hdeg_lt : (C (u : K) * a).degree < p.degree := by
        rw [degree_eq_natDegree hua0, degree_eq_natDegree hpm.ne_zero, Nat.cast_lt,
          natDegree_C_mul u.ne_zero]; exact had
      rw [Finset.mem_erase, mem_monicPolysOfNatDegree]
      exact ⟨fun h ↦ hua0 (add_left_cancel (h.trans (add_zero p).symm)),
        hpm.add_of_left hdeg_lt,
        natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hdeg_lt)⟩
    · rintro ⟨a₁, u₁⟩ hau₁ ⟨a₂, u₂⟩ hau₂ heq
      have ha₁ := ((hM_lt_mem a₁).mp (Finset.mem_product.mp hau₁).1).1
      have ha₂ := ((hM_lt_mem a₂).mp (Finset.mem_product.mp hau₂).1).1
      have hmul_eq : C (u₁ : K) * a₁ = C (u₂ : K) * a₂ := add_left_cancel heq
      have hlc := congrArg leadingCoeff hmul_eq
      rw [leadingCoeff_mul, leadingCoeff_C, ha₁.leadingCoeff, mul_one,
        leadingCoeff_mul, leadingCoeff_C, ha₂.leadingCoeff, mul_one] at hlc
      obtain rfl : u₁ = u₂ := Units.ext hlc
      exact Prod.ext (mul_left_cancel₀ (C_ne_zero.mpr u₁.ne_zero) hmul_eq) rfl
    · intro f hf; rw [Finset.mem_erase, mem_monicPolysOfNatDegree] at hf
      obtain ⟨hfne, hfm, hfd⟩ := hf; have hb0 : f - p ≠ 0 := sub_ne_zero.mpr hfne
      have hblt : (f - p).natDegree < d := by
        rw [natDegree_lt_iff_degree_lt hb0, degree_lt_iff_coeff_zero]; intro m hm; rw [coeff_sub]
        rcases eq_or_lt_of_le hm with rfl | hgt
        · rw [show f.coeff d = 1 from by rw [← hfd, coeff_natDegree, hfm.leadingCoeff],
            show p.coeff d = 1 from by simpa [d] using hpm.leadingCoeff, sub_self]
        · rw [coeff_eq_zero_of_natDegree_lt (hfd ▸ hgt), coeff_eq_zero_of_natDegree_lt hgt,
            sub_self]
      obtain ⟨ham, had, heq⟩ := monicAssociate_mem hb0
      exact ⟨(_, _), Finset.mem_product.mpr ⟨(hM_lt_mem _).mpr ⟨ham, had.trans_lt hblt⟩,
        Finset.mem_univ _⟩, by dsimp only; rw [heq, add_sub_cancel]⟩
  have hF_C_mul : carlitzSmallProd K d = (-1 : K[X]) ^ M_lt.card * (∏ a ∈ M_lt, a) ^ (q - 1) := by
    rw [carlitzSmallProd_eq_prod_biUnion]
    refine prod_C_mul_monic M_lt _ (fun a ha ↦ ((hM_lt_mem a).mp ha).1) fun g ↦ ?_
    rw [Finset.mem_biUnion]; constructor
    · rintro ⟨j, hj, hgj⟩; obtain ⟨hg0, hdeg⟩ := (mem_polysOfNatDegree j).mp hgj
      obtain ⟨ham, had, heq⟩ := monicAssociate_mem hg0
      exact ⟨_, (hM_lt_mem _).mpr ⟨ham, had.trans_lt (hdeg ▸ Finset.mem_range.mp hj)⟩, _, heq⟩
    · rintro ⟨a, ha, u, rfl⟩; obtain ⟨ham, had⟩ := (hM_lt_mem a).mp ha
      exact ⟨a.natDegree, Finset.mem_range.mpr had, (mem_polysOfNatDegree _).mpr
        ⟨mul_ne_zero (C_ne_zero.mpr u.ne_zero) ham.ne_zero, natDegree_C_mul u.ne_zero⟩⟩
  let mkq := Ideal.Quotient.mk (Ideal.span {p ^ (q - 1)})
  have hcongr : mkq (carlitzD K d /ₘ p) = mkq (carlitzSmallProd K d) := by
    have hD_prod : carlitzD K d /ₘ p = ∏ a ∈ M_lt, (p ^ (q - 1) - a ^ (q - 1)) := by
      rw [hD_div, hbij_D]; exact Finset.prod_congr rfl fun a _ ↦ prod_units_add_C_mul_aux K p a
    have hF_prod : carlitzSmallProd K d = ∏ a ∈ M_lt, (-(a ^ (q - 1))) := by
      rw [hF_C_mul, Finset.prod_neg, Finset.prod_pow]
    rw [hD_prod, hF_prod, map_prod, map_prod]; refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨1, by ring⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hcongr, sub_self]

/-- Corollary of Wilson's congruence and the supercongruence: for monic irreducible
`p : K[X]`, `p ∣ carlitzD K p.natDegree /ₘ p + 1`. -/
theorem dvd_carlitzD_divByMonic_add_one {K : Type*} [Field K] [Finite K] {p : K[X]}
    (hpm : p.Monic) (hpi : Irreducible p) : p ∣ carlitzD K p.natDegree /ₘ p + 1 := by
  have hq : 1 ≤ Nat.card K - 1 := Nat.le_sub_of_add_le' Finite.one_lt_card
  have hdvd1 : p ∣ carlitzD K p.natDegree /ₘ p - carlitzSmallProd K p.natDegree :=
    dvd_trans (dvd_pow_self p (by omega))
      (pow_card_sub_one_dvd_carlitzD_div_sub_carlitzSmallProd hpm)
  convert dvd_add hdvd1 (wilson_congruence hpi) using 1; ring

private lemma prod_sub_modEq_sq {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (a : ι → R) (T : R) :
    T ^ 2 ∣ (∏ i ∈ s, (a i - T)) -
      ((∏ i ∈ s, a i) - T * ∑ i ∈ s, ∏ j ∈ s.erase i, a j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx, Finset.erase_insert hx]
    have hsum : ∑ i ∈ s, ∏ j ∈ (insert x s).erase i, a j =
        a x * ∑ i ∈ s, ∏ j ∈ s.erase i, a j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.erase_insert_of_ne (fun h : x = i ↦ hx (h ▸ hi)),
        Finset.prod_insert (fun h ↦ hx (Finset.erase_subset _ _ h))]
    rw [hsum]
    set P := ∏ i ∈ s, a i; set S := ∑ i ∈ s, ∏ j ∈ s.erase i, a j; set Q := ∏ i ∈ s, (a i - T)
    have hmul : (a x - T) * Q - (a x * P - T * (P + a x * S)) =
        (a x - T) * (Q - (P - T * S)) + T ^ 2 * S := by ring
    rw [hmul]; exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

/-- **Mod-`[d]^2` Carlitz congruence**: for `1 ≤ d`, `bracketPoly K d ^ 2` divides
`carlitzD K (d - 1) ^ Nat.card K - (-1) ^ (d - 1) * (carlitzL K (d - 1) +`
`bracketPoly K d * derivative (carlitzL K (d - 1)))`. -/
theorem carlitzD_pred_pow_card_modEq {K : Type*} [Field K] [Finite K] {d : ℕ} (hd : 1 ≤ d) :
    bracketPoly K d ^ 2 ∣
      carlitzD K (d - 1) ^ Nat.card K -
        (-1 : K[X]) ^ (d - 1) *
          (carlitzL K (d - 1) + bracketPoly K d * derivative (carlitzL K (d - 1))) := by
  classical
  have hD : carlitzD K (d - 1) ^ Nat.card K =
      ∏ i ∈ Finset.range (d - 1), (bracketPoly K d - bracketPoly K (i + 1)) := by
    rw [carlitzD_eq_prod_sub, ← Finset.prod_pow]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [TauCeti.FiniteField.sub_pow_natCard K K[X], ← pow_mul, ← pow_mul, ← pow_succ,
      ← pow_succ, Nat.sub_add_cancel hd, bracketPoly_def, bracketPoly_def]; ring
  have hneg : ∏ i ∈ Finset.range (d - 1), (bracketPoly K d - bracketPoly K (i + 1)) =
      (-1 : K[X]) ^ (d - 1) *
        ∏ i ∈ Finset.range (d - 1), (bracketPoly K (i + 1) - bracketPoly K d) := by
    rw [Finset.prod_congr rfl fun i _ ↦ (show bracketPoly K d - bracketPoly K (i + 1) =
          (-1 : K[X]) * (bracketPoly K (i + 1) - bracketPoly K d) from by ring),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hderiv : derivative (carlitzL K (d - 1)) = -∑ i ∈ Finset.range (d - 1),
      ∏ j ∈ (Finset.range (d - 1)).erase i, bracketPoly K (j + 1) := by
    rw [carlitzL_eq_prod, derivative_prod_finset, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [derivative_bracketPoly K (Nat.succ_pos i)]; ring
  rw [hD, hneg, ← mul_sub]; refine dvd_mul_of_dvd_right ?_ _
  have hmod := prod_sub_modEq_sq (Finset.range (d - 1)) (fun i ↦ bracketPoly K (i + 1))
    (bracketPoly K d)
  have hsub : carlitzL K (d - 1) - bracketPoly K d * ∑ i ∈ Finset.range (d - 1),
        ∏ j ∈ (Finset.range (d - 1)).erase i, bracketPoly K (j + 1) =
      carlitzL K (d - 1) + bracketPoly K d * derivative (carlitzL K (d - 1)) := by
    rw [hderiv]; ring
  rwa [← carlitzL_eq_prod, hsub] at hmod

/-- **Mod-`[d]` Carlitz congruence**: for `1 ≤ d`, `bracketPoly K d` divides
`carlitzD K (d - 1) ^ Nat.card K - (-1) ^ (d - 1) * carlitzL K (d - 1)`. -/
theorem bracketPoly_dvd_carlitzD_pred_pow_card_sub_carlitzL {K : Type*} [Field K] [Finite K]
    {d : ℕ} (hd : 1 ≤ d) :
    bracketPoly K d ∣
      carlitzD K (d - 1) ^ Nat.card K - (-1 : K[X]) ^ (d - 1) * carlitzL K (d - 1) := by
  have hdvd :
      bracketPoly K d ∣
        carlitzD K (d - 1) ^ Nat.card K -
          (-1 : K[X]) ^ (d - 1) *
            (carlitzL K (d - 1) + bracketPoly K d * derivative (carlitzL K (d - 1))) :=
    dvd_trans (dvd_pow_self _ two_ne_zero) (carlitzD_pred_pow_card_modEq hd)
  convert dvd_add hdvd
    (dvd_mul_right (bracketPoly K d) ((-1 : K[X]) ^ (d - 1) * derivative (carlitzL K (d - 1))))
    using 1
  ring

end WilsonAndCongruences

/-! ### 6. Concrete Non-Vacuity Benchmark over `ZMod 3` -/

section Benchmarks

/-- Concrete non-vacuity witness over `ZMod 3` with the monic irreducible quadratic
`℘ = X ^ 2 + 1`: verifies Wilson's congruence, the modulo `℘ ^ 2` supercongruence for
`carlitzD (ZMod 3) 2 /ₘ ℘`, and the modulo `[2]` Carlitz congruence. -/
theorem carlitzFactorials_nonvacuity_zmod_three :
    let ℘ : (ZMod 3)[X] := X ^ 2 + 1
    ℘.Monic ∧ Irreducible ℘ ∧ ℘.natDegree = 2 ∧
      (℘ ∣ carlitzSmallProd (ZMod 3) 2 + 1) ∧
      (℘ ^ 2 ∣ carlitzD (ZMod 3) 2 /ₘ ℘ - carlitzSmallProd (ZMod 3) 2) ∧
      (bracketPoly (ZMod 3) 2 ∣
        carlitzD (ZMod 3) 1 ^ 3 - (-1 : (ZMod 3)[X]) * carlitzL (ZMod 3) 1) := by
  intro ℘
  have hc1 : ℘ = X ^ 2 + C 1 := by dsimp only [℘]; rw [C_1]
  have hmon : ℘.Monic := by rw [hc1]; exact monic_X_pow_add_C 1 (by decide)
  have hdeg : ℘.natDegree = 2 := by rw [hc1]; exact natDegree_X_pow_add_C
  have hroot : ∀ x : ZMod 3, x ^ 2 + 1 ≠ 0 := by decide
  have hirr : Irreducible ℘ := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun x hx ↦ ?_
    simp only [℘, IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
    exact hroot x hx
  have hcard : Nat.card (ZMod 3) - 1 = 2 := by rw [Nat.card_zmod]
  have hwil := wilson_congruence hirr
  rw [hdeg] at hwil
  have hsup := pow_card_sub_one_dvd_carlitzD_div_sub_carlitzSmallProd hmon
  rw [hdeg, hcard] at hsup
  refine ⟨hmon, hirr, hdeg, hwil, hsup, ?_⟩
  simpa only [Nat.card_zmod, Nat.reduceSub, pow_one] using
    bracketPoly_dvd_carlitzD_pred_pow_card_sub_carlitzL (K := ZMod 3) (by decide : 1 ≤ 2)

end Benchmarks

end Papers.arxiv_2211_01076
