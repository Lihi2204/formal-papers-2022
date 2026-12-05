module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Zieve, "A note on the paper
   arXiv:2112.14547", arXiv:2201.01106, https://arxiv.org/abs/2201.01106. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Polynomial.RationalIterate
public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Algebra.Polynomial.Homogenize
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.RootsOfUnity
import TauCeti.FieldTheory.RatFunc.Mobius
import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Projective Rational Function Machinery and Foundational Permutation Lemmas

This module formalizes the foundational algebraic and projective rational-function lemmas from
Section 2 of Michael Zieve's note `arXiv:2201.01106` under standard Lean axioms:

1. **Loci $\mu_{q+1}$ and $\mathbb{P}^1(\mathbb{F}_q)$ and coefficient $q$-th powers**:
   `unitCircleSet`, `unitCircleP1`, `sublineP1`, their cardinalities $q + 1$, and `coeffPowPoly`.
2. **Projective evaluation and algebraic composition**: `evalRatFuncP1`, `ratFuncComp`,
   `ratFuncCompAlgHom`, and functoriality `evalRatFuncP1_ratFuncComp` on $\mathbb{P}^1(L)$.
3. **Reduction from $\mathbb{F}_{q^2}$ to $\mu_{q+1}$**: permutation criterion for
   $X^r A(X^{q-1})$ and rewrite of $X^r A(X)^{q-1}$ on $\mu_{q+1}$ as $X^s A^{(q)}(1/X) / A(X)$.
4. **Order-$3$ Möbius involution $\rho(X) = (X + \omega)/(\omega X + 1)$**: order-$3$ units in
   $\mathbb{F}_{2^{2k}}^\times$, $\rho \circ \rho = X$, parity-driven bijections, and conjugation.

## Main declarations

- `Papers.arxiv_2201_01106.unitCircleSet`, `Papers.arxiv_2201_01106.unitCircleP1`,
  `Papers.arxiv_2201_01106.sublineP1`, `Papers.arxiv_2201_01106.coeffPowPoly`
- `Papers.arxiv_2201_01106.evalRatFuncP1`, `Papers.arxiv_2201_01106.ratFuncComp`,
  `Papers.arxiv_2201_01106.ratFuncCompAlgHom`,
  `Papers.arxiv_2201_01106.evalRatFuncP1_ratFuncComp`
- `Papers.arxiv_2201_01106.isPermutation_X_pow_mul_comp_X_pow_sub_one_iff`
- `Papers.arxiv_2201_01106.associatedMuRatFunc`,
  `Papers.arxiv_2201_01106.associatedLowDegRatFunc`,
  `Papers.arxiv_2201_01106.bijOn_associatedMuRatFunc_iff`
- `Papers.arxiv_2201_01106.rhoRatFunc`,
  `Papers.arxiv_2201_01106.bijOn_rhoRatFunc_unitCircleP1_of_even`,
  `Papers.arxiv_2201_01106.bijOn_rhoRatFunc_interchange_of_odd`,
  `Papers.arxiv_2201_01106.bijOn_rho_conj_unitCircleP1_iff_of_even`,
  `Papers.arxiv_2201_01106.bijOn_rho_conj_unitCircleP1_iff_of_odd`

## Source correspondence

- `main.tex`, Section 2 (lines 157–190):
  - Lines 159, 172: `unitCircleSet`, `unitCircleP1`, `sublineP1`, `coeffPowPoly`.
  - Lemma 2.1 (`\label{old}`, lines 162–164): `isPermutation_X_pow_mul_comp_X_pow_sub_one_iff`.
  - Lemma 2.2 (`\label{rewrite}`, lines 168–170): `associatedMuRatFunc`, `associatedLowDegRatFunc`,
    `mapsTo_associatedMuRatFunc_unitCircle_union_zero`,
    `eqOn_evalRatFuncP1_associatedLowDegRatFunc_of_no_roots`,
    `bijOn_associatedMuRatFunc_iff`, `bijOn_eval_X_pow_mul_pow_unitCircleSet_iff`.
  - Lines 173–181, Lemma 2.3 (`\label{rho}`): `rhoRatFunc`, `exists_orderOf_eq_three`,
    `ratFuncComp_rhoRatFunc_self`, `bijOn_rhoRatFunc_unitCircleP1_of_even`,
    `bijOn_rhoRatFunc_interchange_of_odd`.
  - Line 189: `bijOn_rho_conj_unitCircleP1_iff_of_even`, `bijOn_rho_conj_unitCircleP1_iff_of_odd`.
-/

public section

open Polynomial

namespace Papers.arxiv_2201_01106

/-! ### 1. Loci $\mu_{q+1}$ and $\mathbb{P}^1(\mathbb{F}_q)$ and Coefficient $q$-th Powers -/

/-- The subset $\mu_{q+1} = \{x \in L \mid x^{q+1} = 1\}$ of $(q + 1)$-st roots of unity in $L$. -/
def unitCircleSet (q : ℕ) (L : Type*) [Monoid L] : Set L := {x : L | x ^ (q + 1) = 1}

/-- Definitional unfolding of `unitCircleSet`. -/
theorem unitCircleSet_def (q : ℕ) (L : Type*) [Monoid L] :
    unitCircleSet q L = {x : L | x ^ (q + 1) = 1} := by rfl

/-- Membership in `unitCircleSet q L` holds if and only if $x^{q+1} = 1$. -/
@[simp, grind =]
theorem mem_unitCircleSet_iff {q : ℕ} {L : Type*} [Monoid L] {x : L} :
    x ∈ unitCircleSet q L ↔ x ^ (q + 1) = 1 := by rfl

/-- Zero does not belong to `unitCircleSet q L` in any nontrivial monoid with zero. -/
theorem zero_notMem_unitCircleSet (q : ℕ) (L : Type*) [MonoidWithZero L] [Nontrivial L] :
    (0 : L) ∉ unitCircleSet q L := by simp

/-- One belongs to `unitCircleSet q L` in any monoid. -/
theorem one_mem_unitCircleSet (q : ℕ) (L : Type*) [Monoid L] :
    (1 : L) ∈ unitCircleSet q L := by simp

private lemma ne_zero_of_mem_unitCircleSet {q : ℕ} {L : Type*} [MonoidWithZero L] [Nontrivial L]
    {u : L} (hu : u ∈ unitCircleSet q L) : u ≠ 0 :=
  fun h0 ↦ zero_notMem_unitCircleSet q L (h0 ▸ hu)

/-- The projective locus $\mu_{q+1} \subseteq \mathbb{P}^1(L)$ obtained via `P1.finite`. -/
def unitCircleP1 (q : ℕ) (L : Type*) [Monoid L] : Set (P1 L) := P1.finite '' unitCircleSet q L

/-- Definitional unfolding of `unitCircleP1`. -/
theorem unitCircleP1_def (q : ℕ) (L : Type*) [Monoid L] :
    unitCircleP1 q L = P1.finite '' unitCircleSet q L := by rfl

/-- Membership characterization for `unitCircleP1`. -/
@[simp, grind =]
theorem mem_unitCircleP1_iff {q : ℕ} {L : Type*} [Monoid L] {z : P1 L} :
    z ∈ unitCircleP1 q L ↔ ∃ x ∈ unitCircleSet q L, P1.finite x = z := by rfl

/-- An affine point `P1.finite x` lies in `unitCircleP1 q L` iff `x ∈ unitCircleSet q L`. -/
theorem finite_mem_unitCircleP1_iff {q : ℕ} {L : Type*} [Monoid L] {x : L} :
    P1.finite x ∈ unitCircleP1 q L ↔ x ∈ unitCircleSet q L :=
  P1.finite_injective.mem_set_image

/-- The point at infinity `P1.infty` never belongs to `unitCircleP1 q L`. -/
theorem infty_notMem_unitCircleP1 (q : ℕ) (L : Type*) [Monoid L] :
    P1.infty ∉ unitCircleP1 q L := by simp

/-- The projective subline $\mathbb{P}^1(\mathbb{F}_q) = \{x \in L \mid x^q = x\} \cup \{\infty\}$
inside $\mathbb{P}^1(L)$. -/
def sublineP1 (q : ℕ) (L : Type*) [MonoidWithZero L] : Set (P1 L) :=
  (P1.finite '' {x : L | x ^ q = x}) ∪ {P1.infty}

/-- Definitional unfolding of `sublineP1`. -/
theorem sublineP1_def (q : ℕ) (L : Type*) [MonoidWithZero L] :
    sublineP1 q L = (P1.finite '' {x : L | x ^ q = x}) ∪ {P1.infty} := by rfl

/-- Membership characterization for `sublineP1`. -/
@[simp, grind =]
theorem mem_sublineP1_iff {q : ℕ} {L : Type*} [MonoidWithZero L] {z : P1 L} :
    z ∈ sublineP1 q L ↔ (∃ x : L, x ^ q = x ∧ P1.finite x = z) ∨ z = P1.infty := by
  simp [sublineP1, or_comm]

/-- An affine point `P1.finite x` lies in `sublineP1 q L` iff $x^q = x$. -/
theorem finite_mem_sublineP1_iff {q : ℕ} {L : Type*} [MonoidWithZero L] {x : L} :
    P1.finite x ∈ sublineP1 q L ↔ x ^ q = x := by simp

/-- The point at infinity `P1.infty` belongs to `sublineP1 q L`. -/
theorem infty_mem_sublineP1 (q : ℕ) (L : Type*) [MonoidWithZero L] :
    P1.infty ∈ sublineP1 q L := by simp

/-- Over an extension $L / K$ of a finite field $K$, `sublineP1 (Nat.card K) L` is the image of
$\mathbb{P}^1(K)$ under `P1.map (algebraMap K L)`. -/
theorem sublineP1_eq_range_map {K L : Type*} [Field K] [Finite K] [Field L] [Algebra K L] :
    sublineP1 (Nat.card K) L = Set.range (P1.map (algebraMap K L)) := by
  ext z
  cases z with
  | finite x =>
    rw [finite_mem_sublineP1_iff,
      TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap, Set.mem_range]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨P1.finite a, by simp [ha]⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    cases w with
    | finite a => exact ⟨a, P1.finite.inj hw⟩
    | infty => simp at hw
  | infty => exact ⟨fun _ ↦ ⟨P1.infty, rfl⟩, fun _ ↦ infty_mem_sublineP1 _ _⟩

private lemma two_le_of_natCard_eq_sq {L : Type*} [Field L] [Finite L] {q : ℕ}
    (hL : Nat.card L = q ^ 2) : 2 ≤ q := by
  have h1 : 1 < Nat.card L := Finite.one_lt_card
  rw [hL] at h1; nlinarith

private lemma sq_sub_one_eq_mul {q : ℕ} (hq : 1 ≤ q) : q ^ 2 - 1 = (q + 1) * (q - 1) := by
  zify [hq, show 1 ≤ q ^ 2 by nlinarith]; ring

private lemma ncard_pow_eq_one_of_dvd {L : Type*} [Field L] [Finite L] {m : ℕ} (hm : m ≠ 0)
    (hdvd : m ∣ Nat.card Lˣ) : {x : L | x ^ m = 1}.ncard = m := by
  let H : Subgroup Lˣ := (powMonoidHom m : Lˣ →* Lˣ).ker
  have hH : Nat.card H = m := by rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right hdvd]
  have himg : {x : L | x ^ m = 1} = (fun u : Lˣ ↦ (u : L)) '' (H : Set Lˣ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
    refine ⟨fun hx ↦ ?_, fun ⟨u, hu, hux⟩ ↦ ?_⟩
    · have hx0 : x ≠ 0 := by rintro rfl; rw [zero_pow hm] at hx; exact zero_ne_one hx
      exact ⟨Units.mk0 x hx0, Units.ext (by simpa using hx), rfl⟩
    · have hu' : u ^ m = 1 := hu
      rw [← hux, ← Units.val_pow_eq_pow_val, hu', Units.val_one]
  rw [himg, Set.ncard_image_of_injective _ Units.val_injective, ← Nat.card_coe_set_eq]
  exact hH

/-- In a finite field $L$ of cardinality $q^2$, the set $\mu_{q+1}$ has cardinality $q + 1$. -/
theorem ncard_unitCircleSet {L : Type*} [Field L] [Finite L] {q : ℕ}
    (hL : Nat.card L = q ^ 2) : (unitCircleSet q L).ncard = q + 1 := by
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hL
  refine ncard_pow_eq_one_of_dvd (by omega) ?_
  rw [Nat.card_units, hL, sq_sub_one_eq_mul (by omega)]
  exact dvd_mul_right (q + 1) (q - 1)

/-- In a finite field $L$ of cardinality $q^2$, the projective locus `unitCircleP1 q L` has
cardinality $q + 1$. -/
theorem ncard_unitCircleP1 {L : Type*} [Field L] [Finite L] {q : ℕ}
    (hL : Nat.card L = q ^ 2) : (unitCircleP1 q L).ncard = q + 1 := by
  rw [unitCircleP1_def, Set.ncard_image_of_injective _ P1.finite_injective,
    ncard_unitCircleSet hL]

private lemma ncard_frobeniusFixedSet {L : Type*} [Field L] [Finite L] {q : ℕ}
    (hL : Nat.card L = q ^ 2) : {x : L | x ^ q = x}.ncard = q := by
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hL
  let S : Set L := {x : L | x ^ (q - 1) = 1}
  have hS_card : S.ncard = q - 1 := by
    refine ncard_pow_eq_one_of_dvd (by omega) ?_
    rw [Nat.card_units, hL, sq_sub_one_eq_mul (by omega)]
    exact dvd_mul_left (q - 1) (q + 1)
  have hset : {x : L | x ^ q = x} = insert (0 : L) S := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, S]
    by_cases hx0 : x = 0
    · subst hx0; simp [zero_pow (by omega : q ≠ 0)]
    · simp only [hx0, false_or]
      calc x ^ q = x ↔ x ^ (q - 1) * x = 1 * x := by
            rw [one_mul, ← pow_succ, show q - 1 + 1 = q by omega]
        _ ↔ x ^ (q - 1) = 1 := mul_left_inj' hx0
  have h0_notMem : (0 : L) ∉ S := by simp [S, zero_pow (by omega : q - 1 ≠ 0)]
  rw [hset, Set.ncard_insert_of_notMem h0_notMem, hS_card]
  omega

/-- In a finite field $L$ of cardinality $q^2$, the projective subline `sublineP1 q L` has
cardinality $q + 1$. -/
theorem ncard_sublineP1 {L : Type*} [Field L] [Finite L] {q : ℕ}
    (hL : Nat.card L = q ^ 2) : (sublineP1 q L).ncard = q + 1 := by
  have heq : sublineP1 q L = insert P1.infty (P1.finite '' {x : L | x ^ q = x}) := by
    rw [sublineP1_def, Set.union_comm, Set.singleton_union]
  rw [heq, Set.ncard_insert_of_notMem (by simp),
    Set.ncard_image_of_injective _ P1.finite_injective, ncard_frobeniusFixedSet hL]

/-- The polynomial $A^{(q)}(X)$ obtained from $A(X) \in R[X]$ by raising every nonzero coefficient
to the $q$-th power. -/
noncomputable def coeffPowPoly (q : ℕ) {R : Type*} [Semiring R] (A : R[X]) : R[X] :=
  A.sum fun i c ↦ Polynomial.monomial i (c ^ q)

/-- Definitional unfolding of `coeffPowPoly`. -/
theorem coeffPowPoly_def (q : ℕ) {R : Type*} [Semiring R] (A : R[X]) :
    coeffPowPoly q A = A.sum fun i c ↦ Polynomial.monomial i (c ^ q) := by rfl

/-- For $q \neq 0$, the $i$-th coefficient of `coeffPowPoly q A` is `(A.coeff i) ^ q`. -/
@[simp]
theorem coeff_coeffPowPoly {q : ℕ} (hq : q ≠ 0) {R : Type*} [Semiring R] (A : R[X]) (i : ℕ) :
    (coeffPowPoly q A).coeff i = A.coeff i ^ q := by
  rw [coeffPowPoly, sum_def, finsetSum_coeff]
  by_cases hi : i ∈ A.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [coeff_monomial, hji]
    · intro hnot
      exact absurd hi hnot
  · have hc0 : A.coeff i = 0 := notMem_support_iff.mp hi
    rw [hc0, zero_pow hq]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    simp [coeff_monomial, hji]

/-- Raising coefficients of the zero polynomial to the $q$-th power gives $0$. -/
@[simp]
theorem coeffPowPoly_zero (q : ℕ) {R : Type*} [Semiring R] :
    coeffPowPoly q (0 : R[X]) = 0 := by
  simp [coeffPowPoly]

/-- Raising coefficients of $1 \in R[X]$ to the $q$-th power gives $1$. -/
@[simp]
theorem coeffPowPoly_one (q : ℕ) {R : Type*} [Semiring R] :
    coeffPowPoly q (1 : R[X]) = 1 := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · rw [coeffPowPoly, ← C_1, ← monomial_zero_left, sum_def, support_monomial 0 one_ne_zero,
      Finset.sum_singleton, coeff_monomial_same, one_pow]

private lemma exists_eq_ringChar_pow_of_natCard_eq_sq {L : Type*} [Field L] [Finite L] {q : ℕ}
    (hL : Nat.card L = q ^ 2) : ∃ m : ℕ, q = ringChar L ^ m := by
  let _ := Fintype.ofFinite L
  set p := ringChar L
  obtain ⟨n, hp, hcard⟩ := FiniteField.card L p
  have hqn : q ∣ p ^ (n : ℕ) := ⟨q, by rw [← sq, ← hL, Nat.card_eq_fintype_card, hcard]⟩
  obtain ⟨m, _, hqm⟩ := (Nat.dvd_prime_pow hp).mp hqn
  exact ⟨m, hqm⟩

private lemma coeffPowPoly_eq_map_iterateFrobenius {L : Type*} [Field L] {p m : ℕ}
    [Fact p.Prime] [CharP L p] (A : L[X]) :
    coeffPowPoly (p ^ m) A = A.map (iterateFrobenius L p m) := by
  have hpm : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  ext i
  rw [coeff_coeffPowPoly hpm, coeff_map, iterateFrobenius_def]

/-- Over a finite field $L$ of cardinality $q^2$, raising $A(x)$ to the $q$-th power evaluates
$A^{(q)}$ at $x^q$. -/
theorem pow_eval_eq_eval_coeffPowPoly {L : Type*} [Field L] [Finite L] {q : ℕ}
    (hL : Nat.card L = q ^ 2) (A : L[X]) (x : L) :
    A.eval x ^ q = (coeffPowPoly q A).eval (x ^ q) := by
  obtain ⟨m, rfl⟩ := exists_eq_ringChar_pow_of_natCard_eq_sq hL
  set p := ringChar L
  have : Fact p.Prime := ⟨CharP.char_is_prime L p⟩
  rw [coeffPowPoly_eq_map_iterateFrobenius (p := p) (m := m) A, eval_map]
  simpa [iterateFrobenius_def] using A.hom_eval₂ (RingHom.id L) (iterateFrobenius L p m) x

/-- Symmetric form of `pow_eval_eq_eval_coeffPowPoly`: evaluating $A^{(q)}$ at $x^q$ equals
$A(x)^q$. -/
theorem eval_coeffPowPoly_pow_eq_pow_eval {L : Type*} [Field L] [Finite L] {q : ℕ}
    (hL : Nat.card L = q ^ 2) (A : L[X]) (x : L) :
    (coeffPowPoly q A).eval (x ^ q) = A.eval x ^ q :=
  (pow_eval_eq_eval_coeffPowPoly hL A x).symm

/-! ### 2. Projective Evaluation `evalRatFuncP1` and Composition `ratFuncComp` -/

/-- Projective evaluation of a rational function $\varphi \in K(X)$ at $z \in \mathbb{P}^1(L)$
for any field extension $L / K$, defined via its coprime normalized numerator and monic denominator.
-/
noncomputable def evalRatFuncP1 (L : Type*) [Field L] {K : Type*} [Field K] [Algebra K L]
    (φ : RatFunc K) (z : P1 L) : P1 L :=
  Polynomial.evalP1 L (max φ.num.natDegree φ.denom.natDegree) φ.num φ.denom z

/-- Definitional unfolding of `evalRatFuncP1`. -/
theorem evalRatFuncP1_def (L : Type*) [Field L] {K : Type*} [Field K] [Algebra K L]
    (φ : RatFunc K) (z : P1 L) :
    evalRatFuncP1 L φ z =
      Polynomial.evalP1 L (max φ.num.natDegree φ.denom.natDegree) φ.num φ.denom z := by rfl

private lemma isRationalMapPair_num_denom {K : Type*} [Field K] (φ : RatFunc K) :
    Polynomial.IsRationalMapPair (max φ.num.natDegree φ.denom.natDegree) φ.num φ.denom :=
  (Polynomial.isRationalMapPair_iff _ _ _).mpr
    ⟨Or.inr φ.denom_ne_zero, rfl, φ.isCoprime_num_denom⟩

/-- Evaluating `evalRatFuncP1` at an affine point `P1.finite x` gives
`[aeval x φ.num : aeval x φ.denom]`. -/
@[simp]
theorem evalRatFuncP1_finite (L : Type*) [Field L] {K : Type*} [Field K] [Algebra K L]
    (φ : RatFunc K) (x : L) :
    evalRatFuncP1 L φ (P1.finite x) =
      P1.mkHom (Polynomial.aeval x φ.num) (Polynomial.aeval x φ.denom) := by
  rw [evalRatFuncP1_def, Polynomial.evalP1_finite (le_max_left _ _) (le_max_right _ _)]

/-- Evaluating `evalRatFuncP1` at `P1.infty` gives the ratio of degree-$d$ coefficients where
$d = \max(\deg \varphi.\mathrm{num}, \deg \varphi.\mathrm{denom})$. -/
theorem evalRatFuncP1_infty (L : Type*) [Field L] {K : Type*} [Field K] [Algebra K L]
    (φ : RatFunc K) :
    evalRatFuncP1 L φ P1.infty =
      P1.mkHom (algebraMap K L (φ.num.coeff (max φ.num.natDegree φ.denom.natDegree)))
        (algebraMap K L (φ.denom.coeff (max φ.num.natDegree φ.denom.natDegree))) := by
  rw [evalRatFuncP1_def, Polynomial.evalP1_infty]

/-- A constant rational function `RatFunc.C c` evaluates constantly to
`P1.finite (algebraMap K L c)` on $\mathbb{P}^1(L)$. -/
@[simp]
theorem evalRatFuncP1_C (L : Type*) [Field L] {K : Type*} [Field K] [Algebra K L]
    (c : K) (z : P1 L) :
    evalRatFuncP1 L (RatFunc.C c) z = P1.finite (algebraMap K L c) := by
  cases z with
  | finite x => simp
  | infty => rw [evalRatFuncP1_infty]; simp

/-- Evaluating a polynomial $p \in K[X]$ coerced to `RatFunc K` at `P1.finite x` gives
`P1.finite (aeval x p)`. -/
theorem evalRatFuncP1_algebraMap (L : Type*) [Field L] {K : Type*} [Field K] [Algebra K L]
    (p : K[X]) (x : L) :
    evalRatFuncP1 L (algebraMap K[X] (RatFunc K) p) (P1.finite x) =
      P1.finite (Polynomial.aeval x p) := by simp

/-- Evaluating `RatFunc.X` on $\mathbb{P}^1(L)$ is the identity map. -/
@[simp]
theorem evalRatFuncP1_X (L : Type*) [Field L] {K : Type*} [Field K] [Algebra K L] (z : P1 L) :
    evalRatFuncP1 L (RatFunc.X : RatFunc K) z = z := by
  cases z with
  | finite x => simp
  | infty => rw [evalRatFuncP1_infty]; simp [coeff_one]

/-- If $p, q \in K[X]$ and $q(x) \neq 0$ in $L$, then evaluating $p / q \in K(X)$ at `P1.finite x`
gives `P1.finite (p(x) / q(x))`. -/
theorem evalRatFuncP1_div_of_aeval_ne_zero (L : Type*) [Field L] {K : Type*} [Field K]
    [Algebra K L] (p q : K[X]) {x : L} (hqx : Polynomial.aeval x q ≠ 0) :
    evalRatFuncP1 L (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)
      (P1.finite x) = P1.finite (Polynomial.aeval x p / Polynomial.aeval x q) := by
  set φ : RatFunc K := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q
  have hq0 : q ≠ 0 := fun h0 ↦ hqx (by simp [h0])
  have hdenx : Polynomial.aeval x φ.denom ≠ 0 := fun h0 ↦ by
    obtain ⟨r, hr⟩ := RatFunc.denom_div_dvd p q; exact hqx (by rw [hr, map_mul, h0, zero_mul])
  have hcross : φ.num * q = p * φ.denom := (RatFunc.num_mul_eq_mul_denom_iff hq0).mpr rfl
  rw [evalRatFuncP1_finite, P1.mkHom_of_ne_zero _ hdenx, P1.finite_inj, div_eq_div_iff hdenx hqx]
  simpa only [map_mul] using congrArg (Polynomial.aeval x) hcross

/-- Evaluating $X^n \in K(X)$ ($n \in \mathbb{Z}$) at `P1.finite x` for $x \neq 0$ gives
`P1.finite (x ^ n)`. -/
theorem evalRatFuncP1_X_zpow_finite (L : Type*) [Field L] {K : Type*} [Field K] [Algebra K L]
    (n : ℤ) {x : L} (hx : x ≠ 0) :
    evalRatFuncP1 L (RatFunc.X ^ n : RatFunc K) (P1.finite x) = P1.finite (x ^ n) := by
  cases n with
  | ofNat m =>
    have hX : (RatFunc.X ^ (m : ℤ) : RatFunc K) = algebraMap K[X] (RatFunc K) (X ^ m) := by
      rw [zpow_natCast, ← RatFunc.algebraMap_X, ← map_pow]
    rw [Int.ofNat_eq_natCast, hX, evalRatFuncP1_algebraMap, map_pow, aeval_X, zpow_natCast]
  | negSucc m =>
    have hX : (RatFunc.X ^ Int.negSucc m : RatFunc K) =
        algebraMap K[X] (RatFunc K) 1 / algebraMap K[X] (RatFunc K) (X ^ (m + 1)) := by
      rw [zpow_negSucc, ← one_div, ← RatFunc.algebraMap_X, ← map_pow, map_one]
    rw [hX, evalRatFuncP1_div_of_aeval_ne_zero L 1 (X ^ (m + 1))
      (by simp [pow_ne_zero (m + 1) hx])]
    simp [zpow_negSucc]

/-- For $n > 0$, evaluating $X^n \in K(X)$ at `P1.infty` gives `P1.infty`. -/
theorem evalRatFuncP1_X_pow_infty (L : Type*) [Field L] {K : Type*} [Field K] [Algebra K L]
    {n : ℕ} (hn : 0 < n) :
    evalRatFuncP1 L (RatFunc.X ^ n : RatFunc K) P1.infty = P1.infty := by
  have hX : (RatFunc.X ^ n : RatFunc K) = algebraMap K[X] (RatFunc K) (X ^ n) := by
    rw [← RatFunc.algebraMap_X, ← map_pow]
  rw [hX, evalRatFuncP1_infty, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
  simp [coeff_one, hn.ne']

/-- Algebraic composition
$\varphi \circ \psi = \varphi.\mathrm{num}(\psi) / \varphi.\mathrm{denom}(\psi)$ in $K(X)$. -/
noncomputable def ratFuncComp {K : Type*} [Field K] (φ ψ : RatFunc K) : RatFunc K :=
  Polynomial.aeval ψ φ.num / Polynomial.aeval ψ φ.denom

/-- Definitional unfolding of `ratFuncComp`. -/
theorem ratFuncComp_def {K : Type*} [Field K] (φ ψ : RatFunc K) :
    ratFuncComp φ ψ = Polynomial.aeval ψ φ.num / Polynomial.aeval ψ φ.denom := by rfl

/-- Left composition with a constant rational function `RatFunc.C c` yields `RatFunc.C c`. -/
@[simp]
theorem ratFuncComp_C {K : Type*} [Field K] (c : K) (ψ : RatFunc K) :
    ratFuncComp (RatFunc.C c) ψ = RatFunc.C c := by
  rw [ratFuncComp_def, RatFunc.num_C, RatFunc.denom_C]; simp [← RatFunc.algebraMap_eq_C]

/-- Left composition with `RatFunc.X` yields $\psi$. -/
@[simp]
theorem ratFuncComp_X {K : Type*} [Field K] (ψ : RatFunc K) :
    ratFuncComp RatFunc.X ψ = ψ := by
  rw [ratFuncComp_def, RatFunc.num_X, RatFunc.denom_X]; simp

/-- Right composition with `RatFunc.X` yields $\varphi$. -/
@[simp]
theorem ratFuncComp_X_right {K : Type*} [Field K] (φ : RatFunc K) :
    ratFuncComp φ RatFunc.X = φ := by
  rw [ratFuncComp_def, RatFunc.aeval_X_left_eq_algebraMap, RatFunc.aeval_X_left_eq_algebraMap,
    RatFunc.num_div_denom]

/-- Composing a polynomial $p \in K[X]$ (coerced to $K(X)$) with $\psi$ evaluates `aeval ψ p`. -/
@[simp]
theorem ratFuncComp_algebraMap {K : Type*} [Field K] (p : K[X]) (ψ : RatFunc K) :
    ratFuncComp (algebraMap K[X] (RatFunc K) p) ψ = Polynomial.aeval ψ p := by
  rw [ratFuncComp_def, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, div_one]

private lemma aeval_injective_of_ne_C {K : Type*} [Field K] {ψ : RatFunc K}
    (hψ : ¬ ∃ c : K, ψ = RatFunc.C c) :
    Function.Injective (Polynomial.aeval ψ : K[X] →ₐ[K] RatFunc K) :=
  (injective_iff_map_eq_zero _).mpr (transcendental_iff.mp (ψ.transcendental_of_ne_C hψ))

/-- For any nonconstant $\psi \in K(X)$, right composition $\varphi \mapsto \varphi \circ \psi$ is
an injective $K$-algebra endomorphism of $K(X)$. -/
noncomputable def ratFuncCompAlgHom {K : Type*} [Field K] {ψ : RatFunc K}
    (hψ : ¬ ∃ c : K, ψ = RatFunc.C c) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.liftAlgHom (Polynomial.aeval ψ)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_injective_of_ne_C hψ))

/-- Applying `ratFuncCompAlgHom` evaluates `ratFuncComp`. -/
@[simp, grind =]
theorem ratFuncCompAlgHom_apply {K : Type*} [Field K] {ψ : RatFunc K}
    (hψ : ¬ ∃ c : K, ψ = RatFunc.C c) (φ : RatFunc K) :
    ratFuncCompAlgHom hψ φ = ratFuncComp φ ψ := by
  rw [ratFuncCompAlgHom, RatFunc.liftAlgHom_apply, ratFuncComp_def]

private lemma ratFuncCompAlgHom_injective {K : Type*} [Field K] {ψ : RatFunc K}
    (hψ : ¬ ∃ c : K, ψ = RatFunc.C c) :
    Function.Injective (ratFuncCompAlgHom hψ) :=
  RatFunc.liftAlgHom_injective (Polynomial.aeval ψ) (aeval_injective_of_ne_C hψ)

/-- Additivity of `ratFuncComp` in its first argument when the inner function is nonconstant. -/
theorem ratFuncComp_add {K : Type*} [Field K] (φ₁ φ₂ : RatFunc K) {ψ : RatFunc K}
    (hψ : ¬ ∃ c : K, ψ = RatFunc.C c) :
    ratFuncComp (φ₁ + φ₂) ψ = ratFuncComp φ₁ ψ + ratFuncComp φ₂ ψ := by
  rw [← ratFuncCompAlgHom_apply hψ, ← ratFuncCompAlgHom_apply hψ, ← ratFuncCompAlgHom_apply hψ,
    map_add]

/-- Multiplicativity of `ratFuncComp` in its first argument when $\psi$ is nonconstant. -/
theorem ratFuncComp_mul {K : Type*} [Field K] (φ₁ φ₂ : RatFunc K) {ψ : RatFunc K}
    (hψ : ¬ ∃ c : K, ψ = RatFunc.C c) :
    ratFuncComp (φ₁ * φ₂) ψ = ratFuncComp φ₁ ψ * ratFuncComp φ₂ ψ := by
  rw [← ratFuncCompAlgHom_apply hψ, ← ratFuncCompAlgHom_apply hψ, ← ratFuncCompAlgHom_apply hψ,
    map_mul]

/-- Division compatibility of `ratFuncComp` in its first argument when $\psi$ is nonconstant. -/
theorem ratFuncComp_div {K : Type*} [Field K] (φ₁ φ₂ : RatFunc K) {ψ : RatFunc K}
    (hψ : ¬ ∃ c : K, ψ = RatFunc.C c) :
    ratFuncComp (φ₁ / φ₂) ψ = ratFuncComp φ₁ ψ / ratFuncComp φ₂ ψ := by
  rw [← ratFuncCompAlgHom_apply hψ, ← ratFuncCompAlgHom_apply hψ, ← ratFuncCompAlgHom_apply hψ,
    map_div₀]

/-- Natural-power compatibility of `ratFuncComp` when $\psi$ is nonconstant. -/
theorem ratFuncComp_pow {K : Type*} [Field K] (φ : RatFunc K) (n : ℕ) {ψ : RatFunc K}
    (hψ : ¬ ∃ c : K, ψ = RatFunc.C c) :
    ratFuncComp (φ ^ n) ψ = ratFuncComp φ ψ ^ n := by
  rw [← ratFuncCompAlgHom_apply hψ, ← ratFuncCompAlgHom_apply hψ, map_pow]

/-- Integer-power compatibility of `ratFuncComp` when $\psi$ is nonconstant. -/
theorem ratFuncComp_zpow {K : Type*} [Field K] (φ : RatFunc K) (n : ℤ) {ψ : RatFunc K}
    (hψ : ¬ ∃ c : K, ψ = RatFunc.C c) :
    ratFuncComp (φ ^ n) ψ = ratFuncComp φ ψ ^ n := by
  rw [← ratFuncCompAlgHom_apply hψ, ← ratFuncCompAlgHom_apply hψ, map_zpow₀]

/-- The composition of two nonconstant rational functions is nonconstant. -/
theorem ne_C_ratFuncComp {K : Type*} [Field K] {φ ψ : RatFunc K}
    (hφ : ¬ ∃ c : K, φ = RatFunc.C c) (hψ : ¬ ∃ c : K, ψ = RatFunc.C c) :
    ¬ ∃ c : K, ratFuncComp φ ψ = RatFunc.C c := by
  rintro ⟨c, hc⟩; apply hφ; refine ⟨c, ratFuncCompAlgHom_injective hψ ?_⟩
  rw [ratFuncCompAlgHom_apply, ratFuncCompAlgHom_apply, ratFuncComp_C, hc]

private lemma ratFunc_algHom_ext {K L : Type*} [Field K] [Field L] [Algebra K L]
    {f g : RatFunc K →ₐ[K] L} (hX : f RatFunc.X = g RatFunc.X) : f = g := by
  have hpoly : f.comp (IsScalarTower.toAlgHom K K[X] (RatFunc K)) =
      g.comp (IsScalarTower.toAlgHom K K[X] (RatFunc K)) :=
    Polynomial.algHom_ext (by simpa [IsScalarTower.toAlgHom_apply] using hX)
  have hp (p : K[X]) : f (algebraMap K[X] (RatFunc K) p) = g (algebraMap K[X] (RatFunc K) p) :=
    AlgHom.congr_fun hpoly p
  exact AlgHom.ext fun φ ↦ by rw [← RatFunc.num_div_denom φ, map_div₀, map_div₀, hp, hp]

/-- Associativity of `ratFuncComp` whenever the inner two rational functions are nonconstant. -/
theorem ratFuncComp_assoc {K : Type*} [Field K] (φ : RatFunc K) {ψ χ : RatFunc K}
    (hψ : ¬ ∃ c : K, ψ = RatFunc.C c) (hχ : ¬ ∃ c : K, χ = RatFunc.C c) :
    ratFuncComp (ratFuncComp φ ψ) χ = ratFuncComp φ (ratFuncComp ψ χ) := by
  have heq : (ratFuncCompAlgHom hχ).comp (ratFuncCompAlgHom hψ) =
      ratFuncCompAlgHom (ne_C_ratFuncComp hψ hχ) := ratFunc_algHom_ext (by simp)
  simpa using AlgHom.congr_fun heq φ

private lemma algebraMap_homComp_eq_aeval_mul_pow {K : Type*} [Field K] {d : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ d) (ψ : RatFunc K) :
    algebraMap K[X] (RatFunc K) (Polynomial.homComp d p ψ.num ψ.denom) =
      Polynomial.aeval ψ p * (algebraMap K[X] (RatFunc K) ψ.denom) ^ d := by
  have hden0 : algebraMap K[X] (RatFunc K) ψ.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero ψ.denom_ne_zero
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
  rw [Polynomial.homComp_def, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hpow_split : (algebraMap K[X] (RatFunc K) ψ.denom) ^ d =
      (algebraMap K[X] (RatFunc K) ψ.denom) ^ i *
        (algebraMap K[X] (RatFunc K) ψ.denom) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  simp only [map_mul, map_pow, RatFunc.algebraMap_C, aeval_C, aeval_X, RatFunc.algebraMap_eq_C]
  have hψ_div : ψ ^ i =
      algebraMap K[X] (RatFunc K) ψ.num ^ i / algebraMap K[X] (RatFunc K) ψ.denom ^ i := by
    conv_lhs => rw [← RatFunc.num_div_denom ψ, div_pow]
  rw [hψ_div, hpow_split]
  calc RatFunc.C (p.coeff i) * algebraMap K[X] (RatFunc K) ψ.num ^ i *
        algebraMap K[X] (RatFunc K) ψ.denom ^ (d - i)
      = RatFunc.C (p.coeff i) *
          (algebraMap K[X] (RatFunc K) ψ.num ^ i / algebraMap K[X] (RatFunc K) ψ.denom ^ i *
            algebraMap K[X] (RatFunc K) ψ.denom ^ i) *
          algebraMap K[X] (RatFunc K) ψ.denom ^ (d - i) := by
        rw [div_mul_cancel₀ _ (pow_ne_zero i hden0)]
    _ = _ := by ring

/-- **Functoriality of projective evaluation**: for any $\varphi \in K(X)$ and any nonconstant
$\psi \in K(X)$, evaluating $\varphi \circ \psi$ on $\mathbb{P}^1(L)$ agrees with the composition
of the maps induced by $\varphi$ and $\psi$. -/
theorem evalRatFuncP1_ratFuncComp (L : Type*) [Field L] {K : Type*} [Field K] [Algebra K L]
    (φ : RatFunc K) {ψ : RatFunc K} (hψ : ¬ ∃ c : K, ψ = RatFunc.C c) (z : P1 L) :
    evalRatFuncP1 L (ratFuncComp φ ψ) z = evalRatFuncP1 L φ (evalRatFuncP1 L ψ z) := by
  set d₁ := max φ.num.natDegree φ.denom.natDegree
  set d₂ := max ψ.num.natDegree ψ.denom.natDegree
  set P := Polynomial.homComp d₁ φ.num ψ.num ψ.denom
  set Q := Polynomial.homComp d₁ φ.denom ψ.num ψ.denom
  have hφ_pair := isRationalMapPair_num_denom φ; have hψ_pair := isRationalMapPair_num_denom ψ
  have hP_le : P.natDegree ≤ d₁ * d₂ :=
    Polynomial.natDegree_homComp_le d₁ φ.num (le_max_left _ _) (le_max_right _ _)
  have hQ_le : Q.natDegree ≤ d₁ * d₂ :=
    Polynomial.natDegree_homComp_le d₁ φ.denom (le_max_left _ _) (le_max_right _ _)
  have hPhom : P.homogenize (d₁ * d₂) =
      MvPolynomial.mvComp (φ.num.homogenize d₁) (ψ.num.homogenize d₂) (ψ.denom.homogenize d₂) :=
    Polynomial.homogenize_homComp d₁ d₂ φ.num (le_max_left _ _) (le_max_right _ _)
  have hQhom : Q.homogenize (d₁ * d₂) =
      MvPolynomial.mvComp (φ.denom.homogenize d₁) (ψ.num.homogenize d₂) (ψ.denom.homogenize d₂) :=
    Polynomial.homogenize_homComp d₁ d₂ φ.denom (le_max_left _ _) (le_max_right _ _)
  have hPQ_pair : Polynomial.IsRationalMapPair (d₁ * d₂) P Q := by
    rw [Polynomial.isRationalMapPair_iff_hasNoCommonProjRoot (L := AlgebraicClosure K) hP_le hQ_le,
      hPhom, hQhom, MvPolynomial.hasNoCommonProjRoot_iff]
    intro u v hu hv; rw [MvPolynomial.aeval_mvComp] at hu hv
    have hmid := (hφ_pair.hasNoCommonProjRoot (L := AlgebraicClosure K)) _ _ hu hv
    exact (hψ_pair.hasNoCommonProjRoot (L := AlgebraicClosure K)) u v hmid.1 hmid.2
  have hP_alg : algebraMap K[X] (RatFunc K) P =
      Polynomial.aeval ψ φ.num * (algebraMap K[X] (RatFunc K) ψ.denom) ^ d₁ :=
    algebraMap_homComp_eq_aeval_mul_pow (d := d₁) (p := φ.num) (le_max_left _ _) ψ
  have hQ_alg : algebraMap K[X] (RatFunc K) Q =
      Polynomial.aeval ψ φ.denom * (algebraMap K[X] (RatFunc K) ψ.denom) ^ d₁ :=
    algebraMap_homComp_eq_aeval_mul_pow (d := d₁) (p := φ.denom) (le_max_right _ _) ψ
  have hden_pow_ne : (algebraMap K[X] (RatFunc K) ψ.denom) ^ d₁ ≠ 0 :=
    pow_ne_zero d₁ (RatFunc.algebraMap_ne_zero ψ.denom_ne_zero)
  have haeval_denom_ne : Polynomial.aeval ψ φ.denom ≠ 0 := fun h0 ↦
    φ.denom_ne_zero (aeval_injective_of_ne_C hψ (h0.trans (map_zero _).symm))
  have hQ_ne : Q ≠ 0 := fun hQ0 ↦
    mul_ne_zero haeval_denom_ne hden_pow_ne (by rw [← hQ_alg, hQ0, map_zero])
  have hcomp_eq : ratFuncComp φ ψ =
      algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q := by
    rw [ratFuncComp_def, hP_alg, hQ_alg, mul_div_mul_right _ _ hden_pow_ne]
  set c : K := Q.leadingCoeff⁻¹
  have hc : c ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hQ_ne)
  have hcop_scaled : IsCoprime (C c * P) (C c * Q) := by
    obtain ⟨a, b, hab⟩ := hPQ_pair.isCoprime
    exact ⟨C c⁻¹ * a, C c⁻¹ * b, by
      calc C c⁻¹ * a * (C c * P) + C c⁻¹ * b * (C c * Q)
          = C (c⁻¹ * c) * (a * P + b * Q) := by rw [C_mul]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hc, C_1, hab, mul_one]⟩
  have hQ_monic : (C c * Q).Monic := mul_comm (C c) Q ▸ monic_mul_leadingCoeff_inv hQ_ne
  have hcomp_scaled : ratFuncComp φ ψ =
      algebraMap K[X] (RatFunc K) (C c * P) / algebraMap K[X] (RatFunc K) (C c * Q) := by
    rw [hcomp_eq, map_mul, map_mul,
      mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero (C_ne_zero.mpr hc))]
  obtain ⟨hnum, hdenom⟩ :=
    (RatFunc.num_eq_and_denom_eq_iff_eq_div hcop_scaled hQ_monic).mpr hcomp_scaled
  have hmax : max (ratFuncComp φ ψ).num.natDegree (ratFuncComp φ ψ).denom.natDegree = d₁ * d₂ := by
    rw [hnum, hdenom, natDegree_C_mul hc, natDegree_C_mul hc, hPQ_pair.max_natDegree]
  rw [evalRatFuncP1_def, hmax, hnum, hdenom, Polynomial.evalP1_C_mul _ _ _ hc,
    Polynomial.evalP1_def, hPhom, hQhom,
    MvPolynomial.homEvalP1_mvComp (isHomogeneous_homogenize _) (isHomogeneous_homogenize _)
      (hψ_pair.hasNoCommonProjRoot (L := L)),
    ← Polynomial.evalP1_def, ← Polynomial.evalP1_def, ← evalRatFuncP1_def, ← evalRatFuncP1_def]

/-- For every nonzero integer $n \neq 0$, the monomial $X^n \in K(X)$ is nonconstant. -/
theorem ne_C_X_zpow {K : Type*} [Field K] {n : ℤ} (hn : n ≠ 0) :
    ¬ ∃ c : K, (RatFunc.X ^ n : RatFunc K) = RatFunc.C c := by
  have hpow {m : ℕ} (hm : m ≠ 0) (c : K) (hc : (RatFunc.X ^ m : RatFunc K) = RatFunc.C c) :
      False := by
    have hpoly : (X ^ m : K[X]) = C c := by
      apply RatFunc.algebraMap_injective K; simpa [← RatFunc.algebraMap_X] using hc
    have hdeg := congrArg natDegree hpoly; simp [hm] at hdeg
  rintro ⟨c, hc⟩
  cases n with
  | ofNat m => exact hpow (fun hm0 : m = 0 ↦ hn (by simp [hm0])) c (by simpa using hc)
  | negSucc m =>
    rw [zpow_negSucc, ← inv_inj, inv_inv, ← map_inv₀] at hc
    exact hpow (Nat.succ_ne_zero m) c⁻¹ hc

/-- When $\gcd(n, q + 1) = 1$ in $\mathbb{Z}$, the monomial $X^n \in K(X)$ induces a bijection of
`unitCircleP1 q L` onto itself. -/
theorem bijOn_evalRatFuncP1_X_zpow_unitCircleP1 (L : Type*) [Field L] {K : Type*} [Field K]
    [Algebra K L] {q : ℕ} {n : ℤ} (hcop : IsCoprime n (q + 1 : ℤ)) :
    Set.BijOn (evalRatFuncP1 L (RatFunc.X ^ n : RatFunc K))
      (unitCircleP1 q L) (unitCircleP1 q L) := by
  obtain ⟨a, b, hab⟩ := hcop
  have hpow_z {w : L} (hw : w ∈ unitCircleSet q L) : w ^ (q + 1 : ℤ) = 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, zpow_natCast]; exact hw
  have hmem_zpow (m : ℤ) {w : L} (hw : w ∈ unitCircleSet q L) : w ^ m ∈ unitCircleSet q L := by
    rw [mem_unitCircleSet_iff, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      hw, one_zpow]
  have hleft {u : L} (hu : u ∈ unitCircleSet q L) (x y : ℤ) (hxy : x * y + b * (q + 1 : ℤ) = 1) :
      (u ^ x) ^ y = u := by
    rw [← zpow_mul, show x * y = 1 - b * (q + 1 : ℤ) by linear_combination hxy,
      zpow_sub₀ (ne_zero_of_mem_unitCircleSet hu), zpow_one, mul_comm b, zpow_mul, hpow_z hu,
      one_zpow, div_one]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [evalRatFuncP1_X_zpow_finite L n (ne_zero_of_mem_unitCircleSet hu),
      finite_mem_unitCircleP1_iff]
    exact hmem_zpow n hu
  · rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ heq
    rw [evalRatFuncP1_X_zpow_finite L n (ne_zero_of_mem_unitCircleSet hu₁),
      evalRatFuncP1_X_zpow_finite L n (ne_zero_of_mem_unitCircleSet hu₂), P1.finite_inj] at heq
    have h1 : (u₁ ^ n) ^ a = (u₂ ^ n) ^ a := congrArg (fun w : L ↦ w ^ a) heq
    rw [hleft hu₁ n a (by linear_combination hab), hleft hu₂ n a (by linear_combination hab)] at h1
    rw [h1]
  · rintro _ ⟨v, hv, rfl⟩
    have hva : v ^ a ∈ unitCircleSet q L := hmem_zpow a hv
    refine ⟨P1.finite (v ^ a), finite_mem_unitCircleP1_iff.mpr hva, ?_⟩
    rw [evalRatFuncP1_X_zpow_finite L n (ne_zero_of_mem_unitCircleSet hva), P1.finite_inj]
    exact hleft hv a n hab

/-- When $n > 0$ and $\gcd(n, q - 1) = 1$, the monomial $X^n \in K(X)$ induces a bijection of
`sublineP1 q L` onto itself. -/
theorem bijOn_evalRatFuncP1_X_pow_sublineP1 (L : Type*) [Field L] {K : Type*} [Field K]
    [Algebra K L] {q n : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n (q - 1)) :
    Set.BijOn (evalRatFuncP1 L (RatFunc.X ^ n : RatFunc K))
      (sublineP1 q L) (sublineP1 q L) := by
  have hX : (RatFunc.X ^ n : RatFunc K) = algebraMap K[X] (RatFunc K) (X ^ n) := by
    rw [← RatFunc.algebraMap_X, ← map_pow]
  by_cases hq2 : q < 2
  · rw [show q - 1 = 0 by omega, Nat.coprime_zero_right] at hcop
    subst hcop
    rw [show evalRatFuncP1 L (RatFunc.X ^ 1 : RatFunc K) = id from funext fun z ↦ by simp]
    exact Set.bijOn_id (sublineP1 q L)
  · push Not at hq2
    obtain ⟨a, b, hab⟩ := hcop.isCoprime
    have hpow_inv {u : L} (hu0 : u ≠ 0) (huq : u ^ q = u) (x y : ℤ)
        (hxy : x * y + b * ((q - 1 : ℕ) : ℤ) = 1) : (u ^ x) ^ y = u := by
      have hu1 : u ^ (q - 1) = 1 := mul_left_cancel₀ hu0
        (by rw [mul_one, ← pow_succ', show q - 1 + 1 = q by omega, huq])
      rw [← zpow_mul, show x * y = 1 - b * ((q - 1 : ℕ) : ℤ) by linear_combination hxy,
        zpow_sub₀ hu0, zpow_one, mul_comm b, zpow_mul, zpow_natCast, hu1, one_zpow, div_one]
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      rcases mem_sublineP1_iff.mp hz with ⟨x, hxq, rfl⟩ | rfl
      · rw [hX, evalRatFuncP1_algebraMap, map_pow, aeval_X, finite_mem_sublineP1_iff,
          ← pow_mul, mul_comm, pow_mul, hxq]
      · rw [evalRatFuncP1_X_pow_infty L hn]; exact infty_mem_sublineP1 q L
    · intro z₁ hz₁ z₂ hz₂ heq
      rcases mem_sublineP1_iff.mp hz₁ with ⟨x₁, hx₁, rfl⟩ | rfl <;>
        rcases mem_sublineP1_iff.mp hz₂ with ⟨x₂, hx₂, rfl⟩ | rfl
      · rw [hX, evalRatFuncP1_algebraMap, evalRatFuncP1_algebraMap, map_pow, map_pow, aeval_X,
          aeval_X, P1.finite_inj] at heq
        by_cases hx₁0 : x₁ = 0
        · subst hx₁0; rw [zero_pow hn.ne'] at heq; rw [(pow_eq_zero_iff hn.ne').mp heq.symm]
        · have hx₂0 : x₂ ≠ 0 := fun h0 ↦
            hx₁0 ((pow_eq_zero_iff hn.ne').mp (by simpa [h0, hn.ne'] using heq))
          have h1 : (x₁ ^ n) ^ a = (x₂ ^ n) ^ a := congrArg (fun w : L ↦ w ^ a) heq
          rw [← zpow_natCast x₁ n, ← zpow_natCast x₂ n,
            hpow_inv hx₁0 hx₁ n a (by linear_combination hab),
            hpow_inv hx₂0 hx₂ n a (by linear_combination hab)] at h1
          rw [h1]
      · rw [evalRatFuncP1_X_pow_infty L hn, hX, evalRatFuncP1_algebraMap] at heq
        exact absurd heq (P1.finite_ne_infty _)
      · rw [evalRatFuncP1_X_pow_infty L hn, hX, evalRatFuncP1_algebraMap] at heq
        exact absurd heq (P1.infty_ne_finite _)
      · rfl
    · intro w hw
      rcases mem_sublineP1_iff.mp hw with ⟨y, hyq, rfl⟩ | rfl
      · by_cases hy0 : y = 0
        · subst hy0
          refine ⟨P1.finite 0, by simp [zero_pow (by omega : q ≠ 0)], ?_⟩
          rw [hX, evalRatFuncP1_algebraMap, map_pow, aeval_X, zero_pow hn.ne']
        · have hya_q : (y ^ a) ^ q = y ^ a := by
            rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hyq]
          refine ⟨P1.finite (y ^ a), finite_mem_sublineP1_iff.mpr hya_q, ?_⟩
          rw [hX, evalRatFuncP1_algebraMap, map_pow, aeval_X, P1.finite_inj, ← zpow_natCast]
          exact hpow_inv hy0 hyq a n hab
      · exact ⟨P1.infty, infty_mem_sublineP1 q L, evalRatFuncP1_X_pow_infty L hn⟩

/-! ### 3. Criterion for $X^r A(X^{q-1})$ to Permute $\mathbb{F}_{q^2}$ -/

/-- Over a finite field $L$ of cardinality $q^2$ and for $r > 0$, the polynomial
$f(X) = X^r A(X^{q-1}) \in L[X]$ permutes $L$ if and only if $\gcd(r, q - 1) = 1$ and
$g_0(X) = X^r A(X)^{q-1}$ permutes $\mu_{q+1}$. -/
theorem isPermutation_X_pow_mul_comp_X_pow_sub_one_iff {L : Type*} [Field L] [Finite L]
    {q r : ℕ} (hL : Nat.card L = q ^ 2) (hr : 0 < r) (A : L[X]) :
    (X ^ r * A.comp (X ^ (q - 1)) : L[X]).IsPermutation ↔
      Nat.Coprime r (q - 1) ∧
        Set.BijOn (fun x : L ↦ (X ^ r * A ^ (q - 1)).eval x)
          (unitCircleSet q L) (unitCircleSet q L) := by
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hL
  set f : L[X] := X ^ r * A.comp (X ^ (q - 1))
  set g₀ : L → L := fun u ↦ (X ^ r * A ^ (q - 1)).eval u
  have hf_eval (x : L) : f.eval x = x ^ r * A.eval (x ^ (q - 1)) := by simp [f, eval_comp]
  have hg₀_eval (u : L) : g₀ u = u ^ r * A.eval u ^ (q - 1) := by simp [g₀]
  have hf_zero : f.eval 0 = 0 := by rw [hf_eval, zero_pow hr.ne', zero_mul]
  have hf_pow (x : L) : f.eval x ^ (q - 1) = g₀ (x ^ (q - 1)) := by
    rw [hf_eval, hg₀_eval, mul_pow, ← pow_mul, mul_comm r (q - 1), pow_mul]
  have hpow_mem_unitCircle {x : L} (hx : x ≠ 0) : x ^ (q - 1) ∈ unitCircleSet q L := by
    let _ := Fintype.ofFinite L
    rw [mem_unitCircleSet_iff, ← pow_mul, mul_comm, ← sq_sub_one_eq_mul (by omega), ← hL,
      Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one x hx
  let π : Lˣ →* Lˣ := powMonoidHom (q - 1)
  have hdvd_m : q - 1 ∣ Nat.card Lˣ := by
    rw [Nat.card_units, hL, sq_sub_one_eq_mul (by omega)]; exact dvd_mul_left (q - 1) (q + 1)
  have hker_card : Nat.card π.ker = q - 1 := by
    rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right hdvd_m]
  have hsurj_unitCircle {u : L} (hu : u ∈ unitCircleSet q L) :
      ∃ x : L, x ≠ 0 ∧ x ^ (q - 1) = u := by
    let U : Subgroup Lˣ := (powMonoidHom (q + 1) : Lˣ →* Lˣ).ker
    have hdvd_p : q + 1 ∣ Nat.card Lˣ := by
      rw [Nat.card_units, hL, sq_sub_one_eq_mul (by omega)]; exact dvd_mul_right (q + 1) (q - 1)
    have hU_card : Nat.card U = q + 1 := by
      rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right hdvd_p]
    have hle : π.range ≤ U := by
      rintro _ ⟨v, rfl⟩; exact Units.ext (by simpa [π] using hpow_mem_unitCircle v.ne_zero)
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv, hker_card,
      Nat.card_units, hL, sq_sub_one_eq_mul (by omega)] at hlag
    have hrange_eq : π.range = U := Subgroup.eq_of_le_of_card_ge hle
      (by rw [hU_card, Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) hlag.symm])
    have huU : Units.mk0 u (ne_zero_of_mem_unitCircleSet hu) ∈ U :=
      Units.ext (by simpa using hu)
    rw [← hrange_eq] at huU
    obtain ⟨v, hv⟩ := huU
    exact ⟨(v : L), v.ne_zero, by simpa [π, Units.ext_iff] using hv⟩
  refine ⟨fun hf ↦ ?_, fun ⟨hcop, hg₀⟩ ↦ ?_⟩
  · rw [Polynomial.isPermutation_iff] at hf
    have hf_ne_zero {x : L} (hx : x ≠ 0) : f.eval x ≠ 0 := fun h0 ↦
      hx (hf.1 (h0.trans hf_zero.symm))
    have hg₀_maps : Set.MapsTo g₀ (unitCircleSet q L) (unitCircleSet q L) := by
      intro u hu; obtain ⟨x, hx0, rfl⟩ := hsurj_unitCircle hu
      rw [← hf_pow]; exact hpow_mem_unitCircle (hf_ne_zero hx0)
    have hcop : Nat.Coprime r (q - 1) := by
      have hpow_inj : Function.Injective (powMonoidHom r : π.ker →* π.ker) := by
        intro z₁ z₂ hz
        have hz_val : ((z₁ : Lˣ) : L) ^ r = ((z₂ : Lˣ) : L) ^ r := by
          simpa [Subtype.ext_iff, Units.ext_iff] using hz
        have hz₁_u : (z₁ : Lˣ) ^ (q - 1) = 1 := z₁.2
        have hz₂_u : (z₂ : Lˣ) ^ (q - 1) = 1 := z₂.2
        have hz₁_qm1 : ((z₁ : Lˣ) : L) ^ (q - 1) = 1 := by simpa [Units.ext_iff] using hz₁_u
        have hz₂_qm1 : ((z₂ : Lˣ) : L) ^ (q - 1) = 1 := by simpa [Units.ext_iff] using hz₂_u
        have hfeq : f.eval ((z₁ : Lˣ) : L) = f.eval ((z₂ : Lˣ) : L) := by
          rw [hf_eval, hf_eval, hz₁_qm1, hz₂_qm1, hz_val]
        exact Subtype.ext (Units.ext (hf.1 hfeq))
      have hker1 : Nat.card (powMonoidHom r : π.ker →* π.ker).ker = 1 :=
        Subgroup.card_eq_one.mpr ((MonoidHom.ker_eq_bot_iff _).mpr hpow_inj)
      rwa [IsCyclic.card_powMonoidHom_ker, hker_card, Nat.gcd_comm] at hker1
    have hg₀_surj : Set.SurjOn g₀ (unitCircleSet q L) (unitCircleSet q L) := by
      intro v hv; obtain ⟨y, hy0, rfl⟩ := hsurj_unitCircle hv
      obtain ⟨x, hx⟩ := hf.2 y
      have hx' : f.eval x = y := hx
      have hx0 : x ≠ 0 := fun h0 ↦ hy0 (hx'.symm.trans (h0 ▸ hf_zero))
      exact ⟨x ^ (q - 1), hpow_mem_unitCircle hx0, by rw [← hf_pow, hx']⟩
    have hg₀_inj : Set.InjOn g₀ (unitCircleSet q L) :=
      Set.injOn_of_ncard_image_eq (by rw [Set.Subset.antisymm hg₀_maps.image_subset hg₀_surj])
    exact ⟨hcop, hg₀_maps, hg₀_inj, hg₀_surj⟩
  · rw [Polynomial.isPermutation_iff_injective]
    have hA_ne {u : L} (hu : u ∈ unitCircleSet q L) : A.eval u ≠ 0 := fun h0 ↦
      ne_zero_of_mem_unitCircleSet (hg₀.mapsTo hu)
        (by rw [hg₀_eval, h0, zero_pow (by omega), mul_zero])
    have hf_ne_zero {x : L} (hx : x ≠ 0) : f.eval x ≠ 0 := by
      rw [hf_eval]; exact mul_ne_zero (pow_ne_zero r hx) (hA_ne (hpow_mem_unitCircle hx))
    intro x₁ x₂ hfeq
    have hfeq' : f.eval x₁ = f.eval x₂ := hfeq
    by_cases hx₁0 : x₁ = 0
    · subst hx₁0; symm; by_contra hx₂0; exact hf_ne_zero hx₂0 (hfeq'.symm.trans hf_zero)
    · have hx₂0 : x₂ ≠ 0 := fun h0 ↦ hf_ne_zero hx₁0 (hfeq'.trans (h0 ▸ hf_zero))
      have hu_eq : x₁ ^ (q - 1) = x₂ ^ (q - 1) := hg₀.injOn (hpow_mem_unitCircle hx₁0)
        (hpow_mem_unitCircle hx₂0) (by rw [← hf_pow, ← hf_pow, hfeq'])
      have hxr_eq : x₁ ^ r = x₂ ^ r := mul_right_cancel₀ (hA_ne (hpow_mem_unitCircle hx₂0))
        (by rwa [hf_eval, hf_eval, hu_eq] at hfeq')
      let w : Lˣ := Units.mk0 x₁ hx₁0 * (Units.mk0 x₂ hx₂0)⁻¹
      have hw_r : w ^ r = 1 := by ext; simp [w, mul_pow, inv_pow, hxr_eq, hx₂0]
      have hw_qm1 : w ^ (q - 1) = 1 := by ext; simp [w, mul_pow, inv_pow, hu_eq, hx₂0]
      have hw1 : w = 1 := by
        have hgcd := pow_gcd_eq_one.mpr ⟨hw_r, hw_qm1⟩
        rwa [hcop.gcd_eq_one, pow_one] at hgcd
      exact congrArg Units.val (mul_inv_eq_one.mp hw1)

/-! ### 4. Rational-Function Rewrite on $\mu_{q+1}$ -/

/-- The associated rational function $g_0(X) = X^r A(X)^{q-1} \in L(X)$ for $r \in \mathbb{Z}$. -/
noncomputable def associatedMuRatFunc (q : ℕ) (r : ℤ) {L : Type*} [Field L] (A : L[X]) :
    RatFunc L :=
  RatFunc.X ^ r * (algebraMap L[X] (RatFunc L) A) ^ (q - 1)

/-- Definitional unfolding of `associatedMuRatFunc`. -/
theorem associatedMuRatFunc_def (q : ℕ) (r : ℤ) {L : Type*} [Field L] (A : L[X]) :
    associatedMuRatFunc q r A =
      RatFunc.X ^ r * (algebraMap L[X] (RatFunc L) A) ^ (q - 1) := by rfl

/-- The low-degree rational function $g(X) = X^s A^{(q)}(1/X) / A(X) \in L(X)$. -/
noncomputable def associatedLowDegRatFunc (q : ℕ) (s : ℤ) {L : Type*} [Field L] (A : L[X]) :
    RatFunc L :=
  RatFunc.X ^ s * Polynomial.aeval RatFunc.X⁻¹ (coeffPowPoly q A) /
    algebraMap L[X] (RatFunc L) A

/-- Definitional unfolding of `associatedLowDegRatFunc`. -/
theorem associatedLowDegRatFunc_def (q : ℕ) (s : ℤ) {L : Type*} [Field L] (A : L[X]) :
    associatedLowDegRatFunc q s A =
      RatFunc.X ^ s * Polynomial.aeval RatFunc.X⁻¹ (coeffPowPoly q A) /
        algebraMap L[X] (RatFunc L) A := by rfl

private lemma exists_zpow_X_eq_div {L : Type*} [Field L] (n : ℤ) :
    ∃ P Q : L[X], (∀ u : L, u ≠ 0 → Q.eval u ≠ 0) ∧
      (∀ u : L, u ≠ 0 → P.eval u / Q.eval u = u ^ n) ∧
      (RatFunc.X ^ n : RatFunc L) =
        algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q := by
  cases n with
  | ofNat m =>
    refine ⟨X ^ m, 1, fun _ _ ↦ by simp, fun u _ ↦ by simp [zpow_natCast], ?_⟩
    rw [Int.ofNat_eq_natCast, zpow_natCast, map_one, div_one, ← RatFunc.algebraMap_X, ← map_pow]
  | negSucc m =>
    refine ⟨1, X ^ (m + 1), fun u hu ↦ by simp [pow_ne_zero (m + 1) hu],
      fun u _ ↦ by simp [zpow_negSucc], ?_⟩
    rw [zpow_negSucc, ← one_div, map_one, ← RatFunc.algebraMap_X, ← map_pow]

/-- Evaluating `associatedMuRatFunc q r A` at any nonzero affine point `P1.finite u` ($u \neq 0$)
yields `P1.finite (u ^ r * A.eval u ^ (q - 1))`. -/
theorem evalRatFuncP1_associatedMuRatFunc_finite {L : Type*} [Field L] (q : ℕ) (r : ℤ) (A : L[X])
    {u : L} (hu : u ≠ 0) :
    evalRatFuncP1 L (associatedMuRatFunc q r A) (P1.finite u) =
      P1.finite (u ^ r * A.eval u ^ (q - 1)) := by
  obtain ⟨P, Q, hQ0, hPQ_val, hXr⟩ := exists_zpow_X_eq_div (L := L) r
  have hrep : associatedMuRatFunc q r A =
      algebraMap L[X] (RatFunc L) (P * A ^ (q - 1)) / algebraMap L[X] (RatFunc L) Q := by
    rw [associatedMuRatFunc_def, hXr, div_mul_eq_mul_div, ← map_pow, ← map_mul]
  rw [hrep, evalRatFuncP1_div_of_aeval_ne_zero L _ _ (by simpa [coe_aeval_eq_eval] using hQ0 u hu),
    P1.finite_inj]
  simp only [coe_aeval_eq_eval, eval_mul, eval_pow]; rw [mul_div_right_comm, hPQ_val u hu]

/-- Evaluating `associatedLowDegRatFunc q s A` at `P1.finite u` when $u \neq 0$ and $A(u) \neq 0$
yields `P1.finite (u ^ s * (coeffPowPoly q A).eval u⁻¹ / A.eval u)`. -/
theorem evalRatFuncP1_associatedLowDegRatFunc_finite {L : Type*} [Field L] (q : ℕ) (s : ℤ)
    (A : L[X]) {u : L} (hu : u ≠ 0) (hAu : A.eval u ≠ 0) :
    evalRatFuncP1 L (associatedLowDegRatFunc q s A) (P1.finite u) =
      P1.finite (u ^ s * (coeffPowPoly q A).eval u⁻¹ / A.eval u) := by
  obtain ⟨Ps, Qs, hQs0, hPQs_val, hXs⟩ := exists_zpow_X_eq_div (L := L) s
  set B : L[X] := coeffPowPoly q A; set d : ℕ := B.natDegree
  have hXinv_eq : (RatFunc.X⁻¹ : RatFunc L) =
      algebraMap L[X] (RatFunc L) 1 / algebraMap L[X] (RatFunc L) X := by
    rw [← one_div, map_one, RatFunc.algebraMap_X]
  obtain ⟨hXinv_num, hXinv_den⟩ :=
    (RatFunc.num_eq_and_denom_eq_iff_eq_div isCoprime_one_left monic_X).mpr hXinv_eq
  have haeval_B : Polynomial.aeval RatFunc.X⁻¹ B =
      algebraMap L[X] (RatFunc L) (Polynomial.homComp d B 1 X) /
        algebraMap L[X] (RatFunc L) (X ^ d) := by
    have h1 := algebraMap_homComp_eq_aeval_mul_pow (p := B) (d := d) le_rfl RatFunc.X⁻¹
    rw [hXinv_num, hXinv_den] at h1
    rw [map_pow, eq_div_iff (pow_ne_zero d RatFunc.X_ne_zero)]; exact h1.symm
  have hrep : associatedLowDegRatFunc q s A =
      algebraMap L[X] (RatFunc L) (Ps * Polynomial.homComp d B 1 X) /
        algebraMap L[X] (RatFunc L) (Qs * X ^ d * A) := by
    rw [associatedLowDegRatFunc_def, hXs, haeval_B, div_mul_div_comm, div_div,
      ← map_mul, ← map_mul, ← map_mul]
  have hden_u : Polynomial.aeval u (Qs * X ^ d * A) ≠ 0 := by
    simp only [coe_aeval_eq_eval, eval_mul, eval_pow, eval_X]
    exact mul_ne_zero (mul_ne_zero (hQs0 u hu) (pow_ne_zero d hu)) hAu
  have hhom_eval : (Polynomial.homComp d B 1 X).eval u = B.eval u⁻¹ * u ^ d := by
    rw [Polynomial.eval_homComp, B.eval_eq_sum_range' (Nat.lt_succ_self d), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hud : u ^ d = u ^ i * u ^ (d - i) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    rw [eval_one, eval_X, one_pow, mul_one, hud, inv_pow, mul_assoc (B.coeff i),
      ← mul_assoc (u ^ i)⁻¹, inv_mul_cancel₀ (pow_ne_zero i hu), one_mul]
  rw [hrep, evalRatFuncP1_div_of_aeval_ne_zero L _ _ hden_u, P1.finite_inj]
  simp only [coe_aeval_eq_eval, eval_mul, eval_pow, eval_X, hhom_eval]
  have hQsu := hQs0 u hu; have hud0 := pow_ne_zero d hu
  rw [← hPQs_val u hu]; field_simp [hQsu, hud0, hAu]

/-- Affine form of the image property on $\mu_{q+1}$: over a finite field $L$ of cardinality $q^2$,
$u \mapsto u^r A(u)^{q-1}$ maps $\mu_{q+1}$ into $\mu_{q+1} \cup \{0\}$. -/
theorem mem_unitCircleSet_union_zero_associatedMu {L : Type*} [Field L] [Finite L] {q : ℕ}
    (hL : Nat.card L = q ^ 2) (r : ℤ) (A : L[X]) {u : L} (hu : u ∈ unitCircleSet q L) :
    u ^ r * A.eval u ^ (q - 1) ∈ unitCircleSet q L ∪ {0} := by
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hL
  by_cases hAu : A.eval u = 0
  · exact Or.inr (by simp [hAu, zero_pow (by omega : q - 1 ≠ 0)])
  · left; let _ := Fintype.ofFinite L
    have hu1 : (u ^ r) ^ (q + 1) = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hu, one_zpow]
    have hA1 : (A.eval u ^ (q - 1)) ^ (q + 1) = 1 := by
      rw [← pow_mul, mul_comm, ← sq_sub_one_eq_mul (by omega), ← hL, Nat.card_eq_fintype_card]
      exact FiniteField.pow_card_sub_one_eq_one (A.eval u) hAu
    rw [mem_unitCircleSet_iff, mul_pow, hu1, hA1, one_mul]

/-- Over a finite field $L$ of cardinality $q^2$, `associatedMuRatFunc q r A` maps
`unitCircleP1 q L` into `unitCircleP1 q L ∪ {P1.finite 0}`. -/
theorem mapsTo_associatedMuRatFunc_unitCircle_union_zero {L : Type*} [Field L] [Finite L] {q : ℕ}
    (hL : Nat.card L = q ^ 2) (r : ℤ) (A : L[X]) :
    Set.MapsTo (evalRatFuncP1 L (associatedMuRatFunc q r A))
      (unitCircleP1 q L) (unitCircleP1 q L ∪ {P1.finite 0}) := by
  rintro _ ⟨u, hu, rfl⟩
  rw [evalRatFuncP1_associatedMuRatFunc_finite q r A (ne_zero_of_mem_unitCircleSet hu)]
  rcases mem_unitCircleSet_union_zero_associatedMu hL r A hu with hmem | hzero
  · exact Or.inl (finite_mem_unitCircleP1_iff.mpr hmem)
  · rw [Set.mem_singleton_iff.mp hzero]; exact Or.inr rfl

/-- When $s \equiv r \pmod{q + 1}$ and $A$ has no roots in $\mu_{q+1}$, `associatedLowDegRatFunc`
and `associatedMuRatFunc` induce the same function on `unitCircleP1 q L`. -/
theorem eqOn_evalRatFuncP1_associatedLowDegRatFunc_of_no_roots {L : Type*} [Field L] [Finite L]
    {q : ℕ} (hL : Nat.card L = q ^ 2) {r s : ℤ} (hsr : s ≡ r [ZMOD (q + 1 : ℤ)]) (A : L[X])
    (hroots : ∀ u ∈ unitCircleSet q L, A.eval u ≠ 0) :
    Set.EqOn (evalRatFuncP1 L (associatedLowDegRatFunc q s A))
      (evalRatFuncP1 L (associatedMuRatFunc q r A)) (unitCircleP1 q L) := by
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hL
  rintro _ ⟨u, hu, rfl⟩
  have hu0 : u ≠ 0 := ne_zero_of_mem_unitCircleSet hu
  have hAu : A.eval u ≠ 0 := hroots u hu
  rw [evalRatFuncP1_associatedLowDegRatFunc_finite q s A hu0 hAu,
    evalRatFuncP1_associatedMuRatFunc_finite q r A hu0, P1.finite_inj]
  have huinv : u⁻¹ = u ^ q := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hu])
  have hu_zpow : u ^ (q + 1 : ℤ) = 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, zpow_natCast]; exact hu
  obtain ⟨k, hk⟩ := hsr.symm.dvd
  have hus : u ^ s = u ^ r := by
    rw [show s = r + (q + 1 : ℤ) * k by linear_combination hk, zpow_add₀ hu0, zpow_mul, hu_zpow,
      one_zpow, mul_one]
  rw [huinv, eval_coeffPowPoly_pow_eq_pow_eval hL A u, hus, mul_div_assoc,
    (div_eq_iff hAu).mpr (by rw [← pow_succ, show q - 1 + 1 = q by omega])]

/-- Over a finite field $L$ of cardinality $q^2$ and for $s \equiv r \pmod{q + 1}$,
`associatedMuRatFunc q r A` permutes `unitCircleP1 q L` if and only if
`associatedLowDegRatFunc q s A` permutes `unitCircleP1 q L` and $A$ has no roots in $\mu_{q+1}$. -/
theorem bijOn_associatedMuRatFunc_iff {L : Type*} [Field L] [Finite L] {q : ℕ}
    (hL : Nat.card L = q ^ 2) {r s : ℤ} (hsr : s ≡ r [ZMOD (q + 1 : ℤ)]) (A : L[X]) :
    Set.BijOn (evalRatFuncP1 L (associatedMuRatFunc q r A))
        (unitCircleP1 q L) (unitCircleP1 q L) ↔
      Set.BijOn (evalRatFuncP1 L (associatedLowDegRatFunc q s A))
          (unitCircleP1 q L) (unitCircleP1 q L) ∧
        ∀ u ∈ unitCircleSet q L, A.eval u ≠ 0 := by
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hL
  refine ⟨fun hbij ↦ ?_, fun ⟨hbij, hroots⟩ ↦
    hbij.congr (eqOn_evalRatFuncP1_associatedLowDegRatFunc_of_no_roots hL hsr A hroots)⟩
  have hroots : ∀ u ∈ unitCircleSet q L, A.eval u ≠ 0 := fun u hu hAu0 ↦ by
    have hmem := hbij.mapsTo (finite_mem_unitCircleP1_iff.mpr hu)
    rw [evalRatFuncP1_associatedMuRatFunc_finite q r A (ne_zero_of_mem_unitCircleSet hu),
      hAu0, zero_pow (by omega : q - 1 ≠ 0), mul_zero, finite_mem_unitCircleP1_iff] at hmem
    exact zero_notMem_unitCircleSet q L hmem
  exact ⟨hbij.congr (eqOn_evalRatFuncP1_associatedLowDegRatFunc_of_no_roots hL hsr A hroots).symm,
    hroots⟩

private lemma bijOn_image_of_injective_iff {α β : Type*} {i : α → β} (hi : Function.Injective i)
    {f : α → α} {g : β → β} {S T : Set α} (hfg : ∀ x ∈ S, g (i x) = i (f x)) :
    Set.BijOn g (i '' S) (i '' T) ↔ Set.BijOn f S T := by
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ heq ↦ ?_, fun y hy ↦ ?_⟩,
    fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · exact hi.mem_set_image.mp (hfg x hx ▸ h.mapsTo ⟨x, hx, rfl⟩)
  · exact hi (h.injOn ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ (by rw [hfg x₁ hx₁, hfg x₂ hx₂, heq]))
  · obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := h.surjOn ⟨y, hy, rfl⟩; exact ⟨x, hx, hi (hfg x hx ▸ hxy)⟩
  · rintro _ ⟨x, hx, rfl⟩; rw [hfg x hx]; exact ⟨f x, h.mapsTo hx, rfl⟩
  · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ heq
    rw [hfg x₁ hx₁, hfg x₂ hx₂] at heq; rw [h.injOn hx₁ hx₂ (hi heq)]
  · rintro _ ⟨y, hy, rfl⟩; obtain ⟨x, hx, rfl⟩ := h.surjOn hy; exact ⟨i x, ⟨x, hx, rfl⟩, hfg x hx⟩

/-- Bridge between affine polynomial evaluation $x \mapsto X^r A(X)^{q-1}$ on `unitCircleSet q L`
and projective evaluation of `associatedLowDegRatFunc q s A` on `unitCircleP1 q L` when
$s \equiv r \pmod{q + 1}$. -/
theorem bijOn_eval_X_pow_mul_pow_unitCircleSet_iff {L : Type*} [Field L] [Finite L] {q r : ℕ}
    (hL : Nat.card L = q ^ 2) {s : ℤ} (hsr : s ≡ (r : ℤ) [ZMOD (q + 1 : ℤ)]) (A : L[X]) :
    Set.BijOn (fun x : L ↦ (X ^ r * A ^ (q - 1)).eval x)
        (unitCircleSet q L) (unitCircleSet q L) ↔
      Set.BijOn (evalRatFuncP1 L (associatedLowDegRatFunc q s A))
          (unitCircleP1 q L) (unitCircleP1 q L) ∧
        ∀ u ∈ unitCircleSet q L, A.eval u ≠ 0 := by
  rw [← bijOn_associatedMuRatFunc_iff hL hsr A, unitCircleP1_def,
    bijOn_image_of_injective_iff P1.finite_injective]
  intro u hu
  rw [evalRatFuncP1_associatedMuRatFunc_finite q (r : ℤ) A (ne_zero_of_mem_unitCircleSet hu)]
  simp [zpow_natCast]

/-! ### 5. Degree-One Involution $\rho(X)$, Action on $\mu_{q+1}$, and Conjugation -/

private instance instFiniteP1 {K : Type*} [Finite K] : Finite (P1 K) :=
  Finite.of_surjective (fun o : Option K ↦ o.elim P1.infty P1.finite) fun z ↦ by
    cases z <;> [exact ⟨some _, rfl⟩; exact ⟨none, rfl⟩]

/-- The degree-one rational function $\rho(X) = (X + \omega) / (\omega X + 1) \in F(X)$. -/
noncomputable def rhoRatFunc {F : Type*} [Field F] (ω : F) : RatFunc F :=
  (RatFunc.X + RatFunc.C ω) / (RatFunc.C ω * RatFunc.X + 1)

/-- Definitional unfolding of `rhoRatFunc`. -/
theorem rhoRatFunc_def {F : Type*} [Field F] (ω : F) :
    rhoRatFunc ω = (RatFunc.X + RatFunc.C ω) / (RatFunc.C ω * RatFunc.X + 1) := by rfl

private lemma rhoRatFunc_eq_mobiusOf {F : Type*} [Field F] (ω : F) :
    rhoRatFunc ω = RatFunc.mobiusOf 1 ω ω 1 := by
  rw [rhoRatFunc_def, RatFunc.mobiusOf_def, map_one, one_mul]

/-- Any finite field $L$ of cardinality $(2^k)^2$ has characteristic $2$. -/
theorem charP_two_of_natCard_eq_two_pow_sq {L : Type*} [Field L] [Finite L] {k : ℕ}
    (hL : Nat.card L = (2 ^ k) ^ 2) : CharP L 2 := by
  let _ := Fintype.ofFinite L; set p := ringChar L
  obtain ⟨n, hp, hcard⟩ := FiniteField.card L p
  have hdvd : p ∣ 2 ^ (k * 2) := by
    rw [pow_mul, ← hL, Nat.card_eq_fintype_card, hcard]; exact dvd_pow_self p n.ne_zero
  exact ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)) ▸
    ringChar.charP L

/-- Every finite field $L$ of cardinality $(2^k)^2$ contains an element $\omega \in L^\times$ of
multiplicative order $3$. -/
theorem exists_orderOf_eq_three {L : Type*} [Field L] [Finite L] {k : ℕ}
    (hL : Nat.card L = (2 ^ k) ^ 2) : ∃ ω : Lˣ, orderOf ω = 3 := by
  let _ := Fintype.ofFinite Lˣ; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h4 : ∀ m : ℕ, 4 ^ m % 3 = 1 := fun m ↦ by
    induction m with | zero => rfl | succ m ih => rw [pow_succ]; omega
  have hmod : (2 ^ k) ^ 2 % 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; exact h4 k
  have hgt1 : 1 < (2 ^ k) ^ 2 := hL ▸ Finite.one_lt_card
  exact exists_prime_orderOf_dvd_card 3
    (by rw [← Nat.card_eq_fintype_card, Nat.card_units, hL]; omega)

/-- Any unit $\omega \in F^\times$ of order $3$ in a field $F$ satisfies
$\omega^2 + \omega + 1 = 0$. -/
theorem sq_add_self_add_one_eq_zero_of_orderOf_eq_three {F : Type*} [Field F] {ω : Fˣ}
    (hω : orderOf ω = 3) : (ω : F) ^ 2 + (ω : F) + 1 = 0 := by
  have hpow3 : (ω : F) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hω, pow_orderOf_eq_one, Units.val_one]
  have hne1 : (ω : F) ≠ 1 := fun h1 ↦ by
    have hw1 : ω = 1 := Units.ext (by simpa using h1); rw [hw1, orderOf_one] at hω; omega
  have hfac : ((ω : F) - 1) * ((ω : F) ^ 2 + (ω : F) + 1) = 0 := by linear_combination hpow3
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)

private lemma rho_det_ne_zero {F : Type*} [Field F] {ω : F} (hω : ω ^ 2 ≠ 1) :
    (1 : F) * 1 - ω * ω ≠ 0 := fun h0 ↦ hω (by linear_combination -h0)

private lemma sq_ne_one_of_charTwo_ne_one {F : Type*} [Field F] [CharP F 2] {ω : F}
    (hω : ω ≠ 1) : ω ^ 2 ≠ 1 := fun h1 ↦
  hω <| CharTwo.add_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    calc (ω + 1) ^ 2 = ω ^ 2 + 1 + 2 * ω := by ring
      _ = 0 := by rw [h1, CharTwo.two_eq_zero, zero_mul, add_zero, CharTwo.add_self_eq_zero]

private lemma sq_ne_one_of_orderOf_eq_three {F : Type*} [Field F] {ω : Fˣ}
    (hω : orderOf ω = 3) : (ω : F) ^ 2 ≠ 1 := fun hsq ↦ by
  have hdvd : 3 ∣ 2 := hω ▸ orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by simpa using hsq)); omega

/-- Whenever $\omega^2 \neq 1$ in $F$, $\rho(X) = (X + \omega)/(\omega X + 1)$ is nonconstant. -/
theorem ne_C_rhoRatFunc_of_sq_ne_one {F : Type*} [Field F] {ω : F} (hω : ω ^ 2 ≠ 1) :
    ¬ ∃ c : F, rhoRatFunc ω = RatFunc.C c := by
  rintro ⟨c, hc⟩; have htr := RatFunc.transcendental_mobiusOf (rho_det_ne_zero hω)
  rw [← rhoRatFunc_eq_mobiusOf, hc, ← RatFunc.algebraMap_eq_C] at htr
  exact htr (isAlgebraic_algebraMap c)

/-- For any unit $\omega \in F^\times$ of order $3$, `rhoRatFunc (ω : F)` is nonconstant. -/
theorem ne_C_rhoRatFunc {F : Type*} [Field F] {ω : Fˣ} (hω : orderOf ω = 3) :
    ¬ ∃ c : F, rhoRatFunc (ω : F) = RatFunc.C c :=
  ne_C_rhoRatFunc_of_sq_ne_one (sq_ne_one_of_orderOf_eq_three hω)

/-- Over a field $F$ of characteristic $2$ with $\omega \neq 1$, $\rho \circ \rho = X$ in $F(X)$. -/
theorem ratFuncComp_rhoRatFunc_self_of_ne_one {F : Type*} [Field F] [CharP F 2] {ω : F}
    (hω : ω ≠ 1) : ratFuncComp (rhoRatFunc ω) (rhoRatFunc ω) = RatFunc.X := by
  have hsq : ω ^ 2 ≠ 1 := sq_ne_one_of_charTwo_ne_one hω
  have hdet := rho_det_ne_zero hsq; have hneC := ne_C_rhoRatFunc_of_sq_ne_one hsq
  have halg : (RatFunc.mobiusAutOf hdet).toAlgHom = ratFuncCompAlgHom hneC :=
    ratFunc_algHom_ext (by simp [rhoRatFunc_eq_mobiusOf])
  have happ : RatFunc.mobiusAutOf hdet (rhoRatFunc ω) =
      ratFuncComp (rhoRatFunc ω) (rhoRatFunc ω) := by
    simpa using AlgHom.congr_fun halg (rhoRatFunc ω)
  rw [← happ, rhoRatFunc_eq_mobiusOf, RatFunc.mobiusAutOf_mobiusOf]
  have hzero : (1 : F) * ω + ω * 1 = 0 := by rw [one_mul, mul_one, CharTwo.add_self_eq_zero]
  have hdet2 : ((1 : F) * 1 + ω * ω) * (ω * ω + 1 * 1) -
      (1 * ω + ω * 1) * (ω * 1 + 1 * ω) ≠ 0 := by
    rw [add_comm (ω * ω) (1 * 1), ← CharTwo.sub_eq_add, hzero, zero_mul, sub_zero]
    exact mul_ne_zero hdet hdet
  refine (RatFunc.mobiusOf_eq_X_iff hdet2).mpr ⟨hzero, ?_, add_comm _ _⟩
  rw [mul_one, one_mul, CharTwo.add_self_eq_zero]

/-- For an order-$3$ unit $\omega \in F^\times$ in characteristic $2$,
`ratFuncComp (rhoRatFunc (ω : F)) (rhoRatFunc (ω : F)) = RatFunc.X`. -/
@[simp]
theorem ratFuncComp_rhoRatFunc_self {F : Type*} [Field F] [CharP F 2] {ω : Fˣ}
    (hω : orderOf ω = 3) :
    ratFuncComp (rhoRatFunc (ω : F)) (rhoRatFunc (ω : F)) = RatFunc.X :=
  ratFuncComp_rhoRatFunc_self_of_ne_one fun h1 ↦
    sq_ne_one_of_orderOf_eq_three hω (by rw [h1, one_pow])

private lemma involutive_evalRatFuncP1_rhoRatFunc (E : Type*) [Field E] {F : Type*} [Field F]
    [CharP F 2] [Algebra F E] {ω : F} (hω : ω ≠ 1) :
    Function.Involutive (evalRatFuncP1 E (rhoRatFunc ω)) := fun z ↦ by
  have hneC := ne_C_rhoRatFunc_of_sq_ne_one (sq_ne_one_of_charTwo_ne_one hω)
  rw [← evalRatFuncP1_ratFuncComp E _ hneC, ratFuncComp_rhoRatFunc_self_of_ne_one hω,
    evalRatFuncP1_X]

private lemma evalRatFuncP1_rhoRatFunc_infty (E : Type*) [Field E] {F : Type*} [Field F]
    [CharP F 2] [Algebra F E] {ω : F} (hω0 : ω ≠ 0) (hω1 : ω ≠ 1) :
    evalRatFuncP1 E (rhoRatFunc ω) P1.infty = P1.finite (algebraMap F E ω⁻¹) := by
  set P : F[X] := C ω⁻¹ * X + 1; set Q : F[X] := X + C ω⁻¹
  have hQ_monic : Q.Monic := monic_X_add_C ω⁻¹
  have hc_ne : 1 + ω⁻¹ ^ 2 ≠ 0 := fun h0 ↦ by
    have hsq : ω⁻¹ ^ 2 = 1 := (CharTwo.add_eq_zero.mp h0).symm
    rw [inv_pow, inv_eq_one] at hsq; exact sq_ne_one_of_charTwo_ne_one hω1 hsq
  have hcop : IsCoprime P Q := by
    refine ⟨C (1 + ω⁻¹ ^ 2)⁻¹, -C (1 + ω⁻¹ ^ 2)⁻¹ * C ω⁻¹, ?_⟩
    have hdiff : P - C ω⁻¹ * Q = C (1 + ω⁻¹ ^ 2) := by
      simp only [P, Q]
      rw [mul_add, ← C_mul, ← sq,
        show C ω⁻¹ * X + 1 - (C ω⁻¹ * X + C (ω⁻¹ ^ 2)) = 1 - C (ω⁻¹ ^ 2) by ring,
        CharTwo.sub_eq_add, ← C_1, ← map_add]
    calc C (1 + ω⁻¹ ^ 2)⁻¹ * P + -C (1 + ω⁻¹ ^ 2)⁻¹ * C ω⁻¹ * Q
        = C (1 + ω⁻¹ ^ 2)⁻¹ * (P - C ω⁻¹ * Q) := by ring
      _ = 1 := by rw [hdiff, ← C_mul, inv_mul_cancel₀ hc_ne, C_1]
  have hdiv : rhoRatFunc ω =
      algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) Q := by
    have hω_mul : RatFunc.C ω⁻¹ * RatFunc.C ω = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hω0, map_one]
    have h1 : algebraMap F[X] (RatFunc F) P * (RatFunc.C ω * RatFunc.X + 1) =
        (RatFunc.X + RatFunc.C ω) * algebraMap F[X] (RatFunc F) Q := by
      simp only [P, Q, map_add, map_mul, map_one, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      calc (RatFunc.C ω⁻¹ * RatFunc.X + 1) * (RatFunc.C ω * RatFunc.X + 1)
          = (RatFunc.C ω⁻¹ * RatFunc.C ω) * RatFunc.X ^ 2 +
              (RatFunc.C ω⁻¹ + RatFunc.C ω) * RatFunc.X + 1 := by ring
        _ = (RatFunc.X + RatFunc.C ω) * (RatFunc.X + RatFunc.C ω⁻¹) := by
            rw [hω_mul, one_mul, ← hω_mul]; ring
    have hden1 : RatFunc.C ω * RatFunc.X + 1 ≠ 0 := by
      have heq : (RatFunc.C ω * RatFunc.X + 1 : RatFunc F) =
          algebraMap F[X] (RatFunc F) (C ω * X + 1) := by
        simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      rw [heq]
      exact RatFunc.algebraMap_ne_zero fun h0 ↦
        hω0 (by simpa [coeff_one] using congrArg (fun p : F[X] ↦ p.coeff 1) h0)
    rw [rhoRatFunc_def, div_eq_div_iff hden1 (RatFunc.algebraMap_ne_zero hQ_monic.ne_zero)]
    exact h1.symm
  obtain ⟨hnum, hdenom⟩ := (RatFunc.num_eq_and_denom_eq_iff_eq_div hcop hQ_monic).mpr hdiv
  have hP_deg : P.natDegree = 1 := by
    simp only [P, ← C_1]; exact natDegree_linear (inv_ne_zero hω0)
  rw [evalRatFuncP1_infty, hnum, hdenom, hP_deg, natDegree_X_add_C, max_self]
  simp [P, Q, coeff_one]

private lemma evalRatFuncP1_rhoRatFunc_inv_omega (E : Type*) [Field E] {F : Type*} [Field F]
    [CharP F 2] [Algebra F E] {ω : F} (hω0 : ω ≠ 0) (hω1 : ω ≠ 1) :
    evalRatFuncP1 E (rhoRatFunc ω) (P1.finite (algebraMap F E ω⁻¹)) = P1.infty := by
  rw [← evalRatFuncP1_rhoRatFunc_infty E hω0 hω1]
  exact involutive_evalRatFuncP1_rhoRatFunc E hω1 P1.infty

private lemma evalRatFuncP1_rhoRatFunc_finite_of_ne (E : Type*) [Field E] {F : Type*} [Field F]
    [Algebra F E] (ω : F) {x : E} (hx : algebraMap F E ω * x + 1 ≠ 0) :
    evalRatFuncP1 E (rhoRatFunc ω) (P1.finite x) =
      P1.finite ((x + algebraMap F E ω) / (algebraMap F E ω * x + 1)) := by
  have hrep : rhoRatFunc ω =
      algebraMap F[X] (RatFunc F) (X + C ω) / algebraMap F[X] (RatFunc F) (C ω * X + 1) := by
    simp [rhoRatFunc_def]
  rw [hrep, evalRatFuncP1_div_of_aeval_ne_zero E _ _ (by simpa using hx)]; simp

private lemma pow_two_pow_of_orderOf_eq_three {F : Type*} [Field F] {ω : Fˣ}
    (hω : orderOf ω = 3) :
    (∀ m : ℕ, (ω : F) ^ (2 ^ (2 * m)) = (ω : F)) ∧
      (∀ m : ℕ, (ω : F) ^ (2 ^ (2 * m + 1)) = (ω : F)⁻¹) := by
  have hpow3 : (ω : F) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hω, pow_orderOf_eq_one, Units.val_one]
  have hsq_inv : (ω : F) ^ 2 = (ω : F)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hpow3])
  have heven : ∀ m : ℕ, (ω : F) ^ (2 ^ (2 * m)) = (ω : F) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 ^ (2 * (m + 1)) = 2 ^ (2 * m) * 4 by ring, pow_mul, ih,
        show (ω : F) ^ 4 = (ω : F) ^ 3 * (ω : F) by ring, hpow3, one_mul]
  exact ⟨heven, fun m ↦ by rw [pow_succ, pow_mul, heven m, hsq_inv]⟩

/-- When $k$ is even and $|L| = (2^k)^2$, the degree-one involution $\rho(X)$ associated to an
order-$3$ unit $\omega \in L^\times$ permutes `unitCircleP1 (2 ^ k) L`. -/
theorem bijOn_rhoRatFunc_unitCircleP1_of_even {L : Type*} [Field L] [Finite L] {k : ℕ}
    (hL : Nat.card L = (2 ^ k) ^ 2) {ω : Lˣ} (hω : orderOf ω = 3) (heven : Even k) :
    Set.BijOn (evalRatFuncP1 L (rhoRatFunc (ω : L)))
      (unitCircleP1 (2 ^ k) L) (unitCircleP1 (2 ^ k) L) := by
  have : CharP L 2 := charP_two_of_natCard_eq_two_pow_sq hL
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hω_ne1 : (ω : L) ≠ 1 := fun h1 ↦ sq_ne_one_of_orderOf_eq_three hω (by rw [h1, one_pow])
  obtain ⟨m, rfl⟩ := heven.exists_two_nsmul; set q := 2 ^ (2 • m)
  have hωq : (ω : L) ^ q = (ω : L) := by
    simpa [q, two_nsmul, ← two_mul] using (pow_two_pow_of_orderOf_eq_three hω).1 m
  have hinv := involutive_evalRatFuncP1_rhoRatFunc L hω_ne1
  have hmaps : Set.MapsTo (evalRatFuncP1 L (rhoRatFunc (ω : L)))
      (unitCircleP1 q L) (unitCircleP1 q L) := by
    rintro _ ⟨u, hu, rfl⟩
    have hu0 : u ≠ 0 := ne_zero_of_mem_unitCircleSet hu
    have huq : u ^ q = u⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hu])
    have hden_ne : (ω : L) * u + 1 ≠ 0 := fun h0 ↦ by
      have hu_eq : u = (ω : L)⁻¹ := eq_inv_of_mul_eq_one_right (CharTwo.add_eq_zero.mp h0)
      have hω_pow : ((ω : L)⁻¹) ^ (q + 1) = 1 := hu_eq ▸ hu
      rw [inv_pow, inv_eq_one, pow_succ, hωq, ← sq] at hω_pow
      exact sq_ne_one_of_orderOf_eq_three hω hω_pow
    have hnum_ne : u + (ω : L) ≠ 0 := fun h0 ↦ by
      have hω_pow : (ω : L) ^ (q + 1) = 1 := (CharTwo.add_eq_zero.mp h0) ▸ hu
      rw [pow_succ, hωq, ← sq] at hω_pow
      exact sq_ne_one_of_orderOf_eq_three hω hω_pow
    rw [evalRatFuncP1_rhoRatFunc_finite_of_ne L (ω : L) (by simpa using hden_ne),
      finite_mem_unitCircleP1_iff, mem_unitCircleSet_iff]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hfrob : ((u + (ω : L)) / ((ω : L) * u + 1)) ^ q =
        (u ^ q + (ω : L) ^ q) / ((ω : L) ^ q * u ^ q + 1) := by
      simpa only [q, iterateFrobenius_def, map_add, map_mul, map_one] using
        map_div₀ (iterateFrobenius L 2 (2 • m)) (u + (ω : L)) ((ω : L) * u + 1)
    have hden_inv : (ω : L) * u⁻¹ + 1 ≠ 0 := fun h0 ↦
      hnum_ne (by simpa [add_mul, inv_mul_cancel_right₀ hu0, add_comm] using congrArg (· * u) h0)
    have hyq : ((u + (ω : L)) / ((ω : L) * u + 1)) ^ q = ((ω : L) * u + 1) / (u + (ω : L)) := by
      rw [hfrob, huq, hωq, div_eq_div_iff hden_inv hnum_ne]
      linear_combination (1 - (ω : L) ^ 2) * mul_inv_cancel₀ hu0
    rw [pow_succ, hyq]; field_simp [hnum_ne, hden_ne]
  exact ⟨hmaps, hinv.injective.injOn, fun z hz ↦ ⟨_, hmaps hz, hinv z⟩⟩

/-- When $k$ is odd and $|L| = (2^k)^2$, the degree-one involution $\rho(X)$ associated to an
order-$3$ unit $\omega \in L^\times$ interchanges `unitCircleP1 (2 ^ k) L` and
`sublineP1 (2 ^ k) L`. -/
theorem bijOn_rhoRatFunc_interchange_of_odd {L : Type*} [Field L] [Finite L] {k : ℕ}
    (hL : Nat.card L = (2 ^ k) ^ 2) {ω : Lˣ} (hω : orderOf ω = 3) (hodd : Odd k) :
    Set.BijOn (evalRatFuncP1 L (rhoRatFunc (ω : L)))
        (unitCircleP1 (2 ^ k) L) (sublineP1 (2 ^ k) L) ∧
      Set.BijOn (evalRatFuncP1 L (rhoRatFunc (ω : L)))
        (sublineP1 (2 ^ k) L) (unitCircleP1 (2 ^ k) L) := by
  have : CharP L 2 := charP_two_of_natCard_eq_two_pow_sq hL
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hω_ne1 : (ω : L) ≠ 1 := fun h1 ↦ sq_ne_one_of_orderOf_eq_three hω (by rw [h1, one_pow])
  obtain ⟨m, rfl⟩ := hodd; set q := 2 ^ (2 * m + 1)
  have hωq : (ω : L) ^ q = (ω : L)⁻¹ := (pow_two_pow_of_orderOf_eq_three hω).2 m
  set R : P1 L → P1 L := evalRatFuncP1 L (rhoRatFunc (ω : L))
  have hinv : Function.Involutive R := involutive_evalRatFuncP1_rhoRatFunc L hω_ne1
  have hmaps : Set.MapsTo R (unitCircleP1 q L) (sublineP1 q L) := by
    rintro _ ⟨u, hu, rfl⟩
    have hu0 : u ≠ 0 := ne_zero_of_mem_unitCircleSet hu
    have huq : u ^ q = u⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hu])
    by_cases hu_inv : u = (ω : L)⁻¹
    · subst hu_inv
      rw [show R (P1.finite (ω : L)⁻¹) = P1.infty from
        evalRatFuncP1_rhoRatFunc_inv_omega L ω.ne_zero hω_ne1]
      exact infty_mem_sublineP1 q L
    · have hden_ne : (ω : L) * u + 1 ≠ 0 := fun h0 ↦
        hu_inv (eq_inv_of_mul_eq_one_right (CharTwo.add_eq_zero.mp h0))
      rw [show R (P1.finite u) = P1.finite ((u + (ω : L)) / ((ω : L) * u + 1)) from
        evalRatFuncP1_rhoRatFunc_finite_of_ne L (ω : L) (by simpa using hden_ne),
        finite_mem_sublineP1_iff]
      have hfrob : ((u + (ω : L)) / ((ω : L) * u + 1)) ^ q =
          (u ^ q + (ω : L) ^ q) / ((ω : L) ^ q * u ^ q + 1) := by
        simpa only [q, iterateFrobenius_def, map_add, map_mul, map_one] using
          map_div₀ (iterateFrobenius L 2 (2 * m + 1)) (u + (ω : L)) ((ω : L) * u + 1)
      have hden_inv : (ω : L)⁻¹ * u⁻¹ + 1 ≠ 0 := fun h0 ↦ hden_ne <| by
        simpa [add_mul, mul_mul_mul_comm, inv_mul_cancel₀ ω.ne_zero, inv_mul_cancel₀ hu0,
          add_comm] using congrArg (· * ((ω : L) * u)) h0
      rw [hfrob, huq, hωq, div_eq_div_iff hden_inv hden_ne]
      linear_combination ((ω : L) - (ω : L)⁻¹) * mul_inv_cancel₀ hu0 +
        (u - u⁻¹) * mul_inv_cancel₀ ω.ne_zero
  have himg_eq : R '' unitCircleP1 q L = sublineP1 q L := by
    refine Set.eq_of_subset_of_ncard_le hmaps.image_subset ?_
    rw [Set.ncard_image_of_injective _ hinv.injective, ncard_unitCircleP1 hL, ncard_sublineP1 hL]
  have hmaps2 : Set.MapsTo R (sublineP1 q L) (unitCircleP1 q L) := by
    rw [← himg_eq]; rintro _ ⟨z, hz, rfl⟩; rwa [hinv z]
  have himg_eq2 : R '' sublineP1 q L = unitCircleP1 q L := by
    refine Set.eq_of_subset_of_ncard_le hmaps2.image_subset ?_
    rw [Set.ncard_image_of_injective _ hinv.injective, ncard_sublineP1 hL, ncard_unitCircleP1 hL]
  exact ⟨⟨hmaps, hinv.injective.injOn, himg_eq.ge⟩, hmaps2, hinv.injective.injOn, himg_eq2.ge⟩

private lemma evalRatFuncP1_rhoRatFunc_map (E : Type*) [Field E] {F : Type*} [Field F]
    [CharP F 2] [Algebra F E] {ω : F} (hω0 : ω ≠ 0) (hω1 : ω ≠ 1) (z : P1 F) :
    evalRatFuncP1 E (rhoRatFunc (algebraMap F E ω)) (P1.map (algebraMap F E) z) =
      P1.map (algebraMap F E) (evalRatFuncP1 F (rhoRatFunc ω) z) := by
  have : CharP E 2 := (RingHom.charP_iff (algebraMap F E) (algebraMap F E).injective 2).mp ‹_›
  have hωE0 : algebraMap F E ω ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr hω0
  have hωE1 : algebraMap F E ω ≠ 1 := fun h1 ↦
    hω1 ((algebraMap F E).injective (h1.trans (map_one _).symm))
  cases z with
  | infty =>
    rw [P1.map_infty, evalRatFuncP1_rhoRatFunc_infty E hωE0 hωE1,
      evalRatFuncP1_rhoRatFunc_infty F hω0 hω1]; simp
  | finite x =>
    by_cases hx : x = ω⁻¹
    · subst hx
      have harg : P1.map (algebraMap F E) (P1.finite ω⁻¹) =
          P1.finite (algebraMap E E (algebraMap F E ω)⁻¹) := by simp
      have hargF : P1.finite ω⁻¹ = P1.finite (algebraMap F F ω⁻¹) := by simp
      rw [harg, evalRatFuncP1_rhoRatFunc_inv_omega E hωE0 hωE1,
        hargF, evalRatFuncP1_rhoRatFunc_inv_omega F hω0 hω1, P1.map_infty]
    · have hdenF : ω * x + 1 ≠ 0 := fun h0 ↦
        hx (eq_inv_of_mul_eq_one_right (CharTwo.add_eq_zero.mp h0))
      have hdenE : algebraMap F E ω * algebraMap F E x + 1 ≠ 0 := by
        rw [← map_mul, ← map_one (algebraMap F E), ← map_add]
        exact (map_ne_zero_iff _ (algebraMap F E).injective).mpr hdenF
      rw [P1.map_finite,
        evalRatFuncP1_rhoRatFunc_finite_of_ne E (algebraMap F E ω) (by simpa using hdenE),
        evalRatFuncP1_rhoRatFunc_finite_of_ne F ω (by simpa using hdenF), P1.map_finite]; simp

/-- In any field extension $E / L$ of a finite field $L$ with $|L| = q^2$, pushing forward
`unitCircleP1 q L` along `P1.map (algebraMap L E)` equals `unitCircleP1 q E`. -/
theorem image_map_unitCircleP1_eq (E : Type*) [Field E] {L : Type*} [Field L] [Finite L]
    [Algebra L E] {q : ℕ} (hL : Nat.card L = q ^ 2) :
    P1.map (algebraMap L E) '' unitCircleP1 q L = unitCircleP1 q E := by
  have hset : algebraMap L E '' unitCircleSet q L = unitCircleSet q E := by
    have hsub : algebraMap L E '' unitCircleSet q L ⊆ unitCircleSet q E := by
      rintro _ ⟨u, hu, rfl⟩; rw [mem_unitCircleSet_iff, ← map_pow, hu, map_one]
    have hp_ne : (X ^ (q + 1) - 1 : E[X]) ≠ 0 := X_pow_sub_C_ne_zero (Nat.succ_pos q) 1
    have hdeg : (X ^ (q + 1) - 1 : E[X]).natDegree ≤ q + 1 := by
      rw [← C_1]; exact (natDegree_X_pow_sub_C (n := q + 1) (a := (1 : E))).le
    have hfin : (unitCircleSet q E).Finite :=
      (Polynomial.finite_setOfPred_isRoot hp_ne).subset fun y hy ↦ by
        simp [mem_unitCircleSet_iff.mp hy]
    have hle : (unitCircleSet q E).ncard ≤ q + 1 := by
      rw [Set.ncard_eq_toFinset_card _ hfin]
      refine (card_le_degree_of_subset_roots (p := X ^ (q + 1) - 1) fun y hy ↦ ?_).trans hdeg
      rw [mem_roots hp_ne, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one,
        (hfin.mem_toFinset.mp hy : y ^ (q + 1) = 1), sub_self]
    refine Set.eq_of_subset_of_ncard_le hsub ?_ hfin
    rwa [Set.ncard_image_of_injective _ (algebraMap L E).injective, ncard_unitCircleSet hL]
  rw [unitCircleP1_def, unitCircleP1_def, ← Set.image_comp, ← hset, ← Set.image_comp]; rfl

/-- In any field extension $E / L$ of a finite field $L$ with $|L| = q^2$, pushing forward
`sublineP1 q L` along `P1.map (algebraMap L E)` equals `sublineP1 q E`. -/
theorem image_map_sublineP1_eq (E : Type*) [Field E] {L : Type*} [Field L] [Finite L]
    [Algebra L E] {q : ℕ} (hL : Nat.card L = q ^ 2) :
    P1.map (algebraMap L E) '' sublineP1 q L = sublineP1 q E := by
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hL
  have hset : algebraMap L E '' {x : L | x ^ q = x} = {y : E | y ^ q = y} := by
    have hsub : algebraMap L E '' {x : L | x ^ q = x} ⊆ {y : E | y ^ q = y} := by
      rintro _ ⟨x, hx, rfl⟩; simp only [Set.mem_ofPred_eq] at hx ⊢; rw [← map_pow, hx]
    have hp_ne : (X ^ q - X : E[X]) ≠ 0 := X_pow_sub_X_ne_zero (by omega)
    have hdeg : (X ^ q - X : E[X]).natDegree = q := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow, natDegree_X]; omega),
        natDegree_X_pow]
    have hfin : {y : E | y ^ q = y}.Finite :=
      (Polynomial.finite_setOfPred_isRoot hp_ne).subset fun y hy ↦ by
        rw [Set.mem_ofPred_eq, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]; exact hy
    have hle : {y : E | y ^ q = y}.ncard ≤ q := by
      rw [Set.ncard_eq_toFinset_card _ hfin]
      refine (card_le_degree_of_subset_roots fun y hy ↦ ?_).trans hdeg.le
      rw [mem_roots hp_ne, IsRoot.def, eval_sub, eval_pow, eval_X,
        (hfin.mem_toFinset.mp hy : y ^ q = y), sub_self]
    refine Set.eq_of_subset_of_ncard_le hsub ?_ hfin
    rwa [Set.ncard_image_of_injective _ (algebraMap L E).injective, ncard_frobeniusFixedSet hL]
  rw [sublineP1_def, sublineP1_def, Set.image_union, Set.image_singleton, P1.map_infty,
    ← Set.image_comp, ← hset, ← Set.image_comp]; rfl

private lemma bijOn_involutive_conj_iff {α : Type*} {R H : α → α} (hinv : Function.Involutive R)
    {S T : Set α} (hST : Set.BijOn R S T) (hTS : Set.BijOn R T S) :
    Set.BijOn (fun z ↦ R (H (R z))) S S ↔ Set.BijOn H T T :=
  ⟨fun hconj ↦ (hST.comp (hconj.comp hTS)).congr fun w _ ↦ by simp [hinv w, hinv (H w)],
    fun hH ↦ hTS.comp (hH.comp hST)⟩

private lemma bijOn_rho_conj_iff_of_bijOn {L E : Type*} [Field L] [Finite L] [Field E]
    [Algebra L E] {k : ℕ} (hL : Nat.card L = (2 ^ k) ^ 2) {ω : Lˣ} (hω : orderOf ω = 3)
    {S T : Set (P1 L)} (hST : Set.BijOn (evalRatFuncP1 L (rhoRatFunc (ω : L))) S T)
    (hTS : Set.BijOn (evalRatFuncP1 L (rhoRatFunc (ω : L))) T S)
    {h : RatFunc E} (hh : ¬ ∃ c : E, h = RatFunc.C c) :
    Set.BijOn
        (evalRatFuncP1 E
          (ratFuncComp (rhoRatFunc (algebraMap L E (ω : L)))
            (ratFuncComp h (rhoRatFunc (algebraMap L E (ω : L))))))
        (P1.map (algebraMap L E) '' S) (P1.map (algebraMap L E) '' S) ↔
      Set.BijOn (evalRatFuncP1 E h)
        (P1.map (algebraMap L E) '' T) (P1.map (algebraMap L E) '' T) := by
  have : CharP L 2 := charP_two_of_natCard_eq_two_pow_sq hL
  have : CharP E 2 := (RingHom.charP_iff (algebraMap L E) (algebraMap L E).injective 2).mp ‹_›
  have hω_ne1 : (ω : L) ≠ 1 := fun h1 ↦ sq_ne_one_of_orderOf_eq_three hω (by rw [h1, one_pow])
  have hωE_ne1 : algebraMap L E (ω : L) ≠ 1 := fun h1 ↦
    hω_ne1 ((algebraMap L E).injective (h1.trans (map_one _).symm))
  have hρ_neC : ¬ ∃ c : E, rhoRatFunc (algebraMap L E (ω : L)) = RatFunc.C c :=
    ne_C_rhoRatFunc_of_sq_ne_one (sq_ne_one_of_charTwo_ne_one hωE_ne1)
  have hhρ_neC := ne_C_ratFuncComp hh hρ_neC
  have hinv := involutive_evalRatFuncP1_rhoRatFunc E hωE_ne1
  have hlift {A B : Set (P1 L)}
      (hAB : Set.BijOn (evalRatFuncP1 L (rhoRatFunc (ω : L))) A B) :
      Set.BijOn (evalRatFuncP1 E (rhoRatFunc (algebraMap L E (ω : L))))
        (P1.map (algebraMap L E) '' A) (P1.map (algebraMap L E) '' B) :=
    (bijOn_image_of_injective_iff (P1.map_injective (algebraMap L E).injective)
      fun z _ ↦ evalRatFuncP1_rhoRatFunc_map E ω.ne_zero hω_ne1 z).mpr hAB
  have heq_fn : evalRatFuncP1 E
      (ratFuncComp (rhoRatFunc (algebraMap L E (ω : L)))
        (ratFuncComp h (rhoRatFunc (algebraMap L E (ω : L))))) =
      fun z ↦ evalRatFuncP1 E (rhoRatFunc (algebraMap L E (ω : L)))
        (evalRatFuncP1 E h (evalRatFuncP1 E (rhoRatFunc (algebraMap L E (ω : L))) z)) := by
    ext z; rw [evalRatFuncP1_ratFuncComp E _ hhρ_neC, evalRatFuncP1_ratFuncComp E _ hρ_neC]
  rw [heq_fn]; exact bijOn_involutive_conj_iff hinv (hlift hST) (hlift hTS)

/-- **Conjugation criterion for even $k$**: over any extension $E / L$ of $L$ ($|L| = (2^k)^2$,
$k$ even) and any nonconstant $h \in E(X)$, $\rho \circ h \circ \rho$ permutes
`P1.map (algebraMap L E) '' unitCircleP1 (2 ^ k) L` if and only if $h$ does. -/
theorem bijOn_rho_conj_unitCircleP1_iff_of_even {L E : Type*} [Field L] [Finite L] [Field E]
    [Algebra L E] {k : ℕ} (hL : Nat.card L = (2 ^ k) ^ 2) {ω : Lˣ}
    (hω : orderOf ω = 3) (heven : Even k) {h : RatFunc E} (hh : ¬ ∃ c : E, h = RatFunc.C c) :
    Set.BijOn
        (evalRatFuncP1 E
          (ratFuncComp (rhoRatFunc (algebraMap L E (ω : L)))
            (ratFuncComp h (rhoRatFunc (algebraMap L E (ω : L))))))
        (P1.map (algebraMap L E) '' unitCircleP1 (2 ^ k) L)
        (P1.map (algebraMap L E) '' unitCircleP1 (2 ^ k) L) ↔
      Set.BijOn (evalRatFuncP1 E h)
        (P1.map (algebraMap L E) '' unitCircleP1 (2 ^ k) L)
        (P1.map (algebraMap L E) '' unitCircleP1 (2 ^ k) L) := by
  have hbij := bijOn_rhoRatFunc_unitCircleP1_of_even hL hω heven
  exact bijOn_rho_conj_iff_of_bijOn hL hω hbij hbij hh

/-- Specialization of `bijOn_rho_conj_unitCircleP1_iff_of_even` to $E = L$. -/
theorem bijOn_rho_conj_unitCircleP1_self_iff_of_even {L : Type*} [Field L] [Finite L] {k : ℕ}
    (hL : Nat.card L = (2 ^ k) ^ 2) {ω : Lˣ} (hω : orderOf ω = 3)
    (heven : Even k) {h : RatFunc L} (hh : ¬ ∃ c : L, h = RatFunc.C c) :
    Set.BijOn
        (evalRatFuncP1 L (ratFuncComp (rhoRatFunc (ω : L)) (ratFuncComp h (rhoRatFunc (ω : L)))))
        (unitCircleP1 (2 ^ k) L) (unitCircleP1 (2 ^ k) L) ↔
      Set.BijOn (evalRatFuncP1 L h) (unitCircleP1 (2 ^ k) L) (unitCircleP1 (2 ^ k) L) := by
  simpa [image_map_unitCircleP1_eq L hL] using
    bijOn_rho_conj_unitCircleP1_iff_of_even (E := L) hL hω heven hh

/-- **Conjugation criterion for odd $k$**: over any extension $E / L$ of $L$ ($|L| = (2^k)^2$,
$k$ odd) and any nonconstant $h \in E(X)$, $\rho \circ h \circ \rho$ permutes
`P1.map (algebraMap L E) '' unitCircleP1 (2 ^ k) L` if and only if $h$ permutes
`P1.map (algebraMap L E) '' sublineP1 (2 ^ k) L`. -/
theorem bijOn_rho_conj_unitCircleP1_iff_of_odd {L E : Type*} [Field L] [Finite L] [Field E]
    [Algebra L E] {k : ℕ} (hL : Nat.card L = (2 ^ k) ^ 2) {ω : Lˣ}
    (hω : orderOf ω = 3) (hodd : Odd k) {h : RatFunc E} (hh : ¬ ∃ c : E, h = RatFunc.C c) :
    Set.BijOn
        (evalRatFuncP1 E
          (ratFuncComp (rhoRatFunc (algebraMap L E (ω : L)))
            (ratFuncComp h (rhoRatFunc (algebraMap L E (ω : L))))))
        (P1.map (algebraMap L E) '' unitCircleP1 (2 ^ k) L)
        (P1.map (algebraMap L E) '' unitCircleP1 (2 ^ k) L) ↔
      Set.BijOn (evalRatFuncP1 E h)
        (P1.map (algebraMap L E) '' sublineP1 (2 ^ k) L)
        (P1.map (algebraMap L E) '' sublineP1 (2 ^ k) L) := by
  obtain ⟨hbij1, hbij2⟩ := bijOn_rhoRatFunc_interchange_of_odd hL hω hodd
  exact bijOn_rho_conj_iff_of_bijOn hL hω hbij1 hbij2 hh

/-- Specialization of `bijOn_rho_conj_unitCircleP1_iff_of_odd` to $E = L$. -/
theorem bijOn_rho_conj_unitCircleP1_self_iff_of_odd {L : Type*} [Field L] [Finite L] {k : ℕ}
    (hL : Nat.card L = (2 ^ k) ^ 2) {ω : Lˣ} (hω : orderOf ω = 3)
    (hodd : Odd k) {h : RatFunc L} (hh : ¬ ∃ c : L, h = RatFunc.C c) :
    Set.BijOn
        (evalRatFuncP1 L (ratFuncComp (rhoRatFunc (ω : L)) (ratFuncComp h (rhoRatFunc (ω : L)))))
        (unitCircleP1 (2 ^ k) L) (unitCircleP1 (2 ^ k) L) ↔
      Set.BijOn (evalRatFuncP1 L h) (sublineP1 (2 ^ k) L) (sublineP1 (2 ^ k) L) := by
  simpa [image_map_unitCircleP1_eq L hL, image_map_sublineP1_eq L hL] using
    bijOn_rho_conj_unitCircleP1_iff_of_odd (E := L) hL hω hodd hh

end Papers.arxiv_2201_01106
