module

/- Source paper attribution (adapted work):
Marat Nasrutdinov and Serge Tronin, "RSA cryptosystem for rings with commuting ideals",
arXiv:2206.14775 (v1, 2022-06-29), https://arxiv.org/abs/2206.14775 (DOI:
10.1134/S1995080222150227). Copyright (c) 2022 Marat Nasrutdinov and Serge Tronin.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original authors or licensors is implied.
See README.md. -/

public import PaperLib.RingTheory.TwoSidedIdeal.Commuting
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Tactic.IntervalCases
import TauCeti.RingTheory.DedekindDomain.Totient
import TauCeti.RingTheory.Norm.Cokernel

/-!
# Euler's Function for Ideals of Rings

This module formalizes Section 3 (*Euler's function for ideals*) of Marat Nasrutdinov and
Serge Tronin, *RSA cryptosystem for rings with commuting ideals* (`arXiv:2206.14775v1`):

1. **Definition of Euler's function for two-sided ideals (Definition 2)**:
   `eulerTotient A := Nat.card (R ⧸ A)ˣ` (`|U(R / A)|`), accompanied by the finite
   unit-group predicate `HasFiniteUnitQuotient A := Finite (R ⧸ A)ˣ`, isomorphism
   invariance, commutative-ideal bridge `quotientToTwoSidedRingEquiv`, and closed-form
   evaluations on `⊤` (`1`) and maximal ideals with finite field quotients (`|R / M| - 1`).
2. **Multiplicativity of Euler's function in CI-rings (Theorem 3)**:
   for any finite family $A_1, \dots, A_n$ of pairwise comaximal two-sided ideals in a CI-ring $R$,
   $$\varphi(A_1 A_2 \cdots A_n) = \prod_{i=1}^n \varphi(A_i)$$
   (`eulerTotient_finProd`, `eulerTotient_noncommProd`,
   `eulerTotient_mul`), repairing the typographical `... \varphi(A_1)` at the end of
   line 207 in `main.tex` (with an explicit counterexample to the
   literal repeat-first-factor expression on $R = \mathbb{Z}$, $A_1 = (2)$, $A_2 = (3)$).
3. **Examples 1–4 of Euler's function**:
   - **Example 1 ($\mathbb{Z}$)**: `eulerTotient_int_span_nat` proving
     $\varphi(n\mathbb{Z}) = \varphi(n)$ for every $n \ne 0$.
   - **Example 2 (Gaussian integers $\mathbb{Z}[i]$)**: `gaussianInt_eulerTotient_span_eq` proving
     $\varphi((m)) = |m|^2 \prod_{p \mid m} (1 - 1 / |p|^2)$ over pairwise non-associated Gaussian
     prime divisors of any nonzero $m \in \mathbb{Z}[i]$.
   - **Example 3 (Quadratic integer rings $\mathbb{Z}[\sqrt{k}]$)**:
     `zsqrtd_natCard_quotient_span` ($\nu(m) = |R / (m)| = |N(m)|$), the Dedekind-domain
     prime-ideal product formula `zsqrtd_eulerTotient_span_eq_prod_heightOneSpectrum`, the
     principal-ideal prime-element product formula `zsqrtd_eulerTotient_span_eq_prod_primes` using
     $|N(p)|$, and a concrete counterexample (`gaussianInt_eulerTotient_two_ne_literal_example3`) on
     $R = \mathbb{Z}[\sqrt{-1}]$, $m = 2$, showing that the literal denominator $N(m)$ printed on
     line 200 yields $4 (1 - 1/4) = 3 \ne 2 = \varphi((2))$.
   - **Example 4 (Polynomial rings $\mathbb{F}_q[X]$ over finite fields)**:
     `polynomial_eulerTotient_span_eq` proving
     $\varphi((m)) = q^{\deg(m)} \prod_{p \mid m} (1 - q^{-\deg(p)})$ for every nonzero $m \in F[X]$
     over a finite field $F$ of cardinality $q$.

## Main declarations

* `HasFiniteUnitQuotient`, `eulerTotient`,
  `eulerTotient_def`, `eulerTotient_top`,
  `eulerTotient_eq_of_ringEquiv`, `quotientToTwoSidedRingEquiv`,
  `eulerTotient_toTwoSided`: Definition 2 and basic API.
* `eulerTotient_mul`, `eulerTotient_finProd`,
  `eulerTotient_noncommProd`,
  `eulerTotient_int_two_mul_three_ne_sq_first`: Theorem 3 and typographical note
  witness.
* `eulerTotient_int_span_nat`: Example 1 ($\mathbb{Z}$).
* `card_units_quotient_span_eq_absNorm_mul_prod_primes`,
  `gaussianInt_absNorm_span_singleton`, `gaussianInt_eulerTotient_span_eq`,
  `gaussianInt_eulerTotient_two_eq_two`, `gaussianInt_eulerTotient_two_ne_literal_example3`:
  Example 2 ($\mathbb{Z}[i]$) and Example 3 discrepancy witness.
* `zsqrtd_natCard_quotient_span`, `zsqrtd_finite_quotient_span`,
  `zsqrtd_eulerTotient_span_eq_prod_heightOneSpectrum`,
  `zsqrtd_eulerTotient_span_eq_prod_primes`,
  `zsqrtd_neg_one_eulerTotient_two_eq_two`: Example 3 ($\mathbb{Z}[\sqrt{k}]$) and witness.
* `polynomial_absNorm_span_singleton`, `polynomial_eulerTotient_span_eq`,
  `zmod_two_polynomial_eulerTotient_X_eq_one`: Example 4 ($\mathbb{F}_q[X]$) and witness.

## Source correspondence

In `main.tex` (`arXiv:2206.14775v1`, Section 3, lines 180–216):
* Definition 2 (lines 184–189): `HasFiniteUnitQuotient`, `eulerTotient`.
* Example 1 (line 191): `eulerTotient_int_span_nat`.
* Example 2 (lines 193–196): `gaussianInt_eulerTotient_span_eq`.
* Example 3 (lines 198–202): `zsqrtd_natCard_quotient_span`,
  `zsqrtd_eulerTotient_span_eq_prod_heightOneSpectrum`,
  `zsqrtd_eulerTotient_span_eq_prod_primes`,
  `gaussianInt_eulerTotient_two_ne_literal_example3`.
* Example 4 (lines 204–205): `polynomial_eulerTotient_span_eq`.
* Theorem 3 (lines 207–215): `eulerTotient_finProd`,
  `eulerTotient_noncommProd`, `eulerTotient_mul`,
  `eulerTotient_int_two_mul_three_ne_sq_first`.

## Formalization Notes

* **Example 3 (lines 198–202)**: the displayed formula writes $1 - 1 / N(m)$ inside the product
  over $p \mid m$ rather than $1 - 1 / |N(p)|$ (or $1 - 1 / N(\mathfrak{p})$ for prime ideals
  $\mathfrak{p} \mid (m)$ when $\mathbb{Z}[\sqrt{k}]$ is Dedekind). On $R = \mathbb{Z}[\sqrt{-1}]$,
  $m = 2 = -i(1 + i)^2$ has unique prime divisor $p = 1 + i$ up to associates, $\nu(2) = N(2) = 4$,
  and $\varphi((2)) = 2$, whereas $4(1 - 1 / N(2)) = 3 \ne 2$
  (`gaussianInt_eulerTotient_two_ne_literal_example3`). See `README.md#formalization-notes`.
* **Theorem 3 (lines 207 and 214)**: the right-hand side is printed as
  $\varphi(A_1)\varphi(A_2)\dots\varphi(A_1)$ with final subscript $1$ instead of $n$; line 214 of
  the proof writes $\prod_{i=1}^n |U(R / A_i)|$, confirming the intended product
  $\prod_{i=1}^n \varphi(A_i)$ (`eulerTotient_finProd`, with witness
  `eulerTotient_int_two_mul_three_ne_sq_first`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2206_14775

open scoped Pointwise
open Polynomial IsDedekindDomain Ring TwoSidedIdeal

/-! ### 1. Definition of Euler's function for ideals (Definition 2) -/

/-- Canonical ring isomorphism between the `TwoSidedIdeal` quotient `R ⧸ I.toTwoSided` and the
`Ideal` quotient `R ⧸ I` for any two-sided `I : Ideal R`. -/
noncomputable def quotientToTwoSidedRingEquiv {R : Type*} [Ring R] (I : Ideal R)
    [I.IsTwoSided] : R ⧸ I.toTwoSided ≃+* R ⧸ I :=
  (quotEquivOfEq (by
    ext x
    rw [Ideal.mem_toTwoSided, mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.symm)).trans
    (quotientKerEquivOfSurjective (Ideal.Quotient.mk I : R →ₙ+* R ⧸ I)
      (show Function.Surjective (Ideal.Quotient.mk I : R →ₙ+* R ⧸ I) from
        Ideal.Quotient.mk_surjective))

/-- Evaluation of `quotientToTwoSidedRingEquiv` on a quotient class. -/
@[simp, grind =]
theorem quotientToTwoSidedRingEquiv_mk {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] (x : R) :
    quotientToTwoSidedRingEquiv I (TwoSidedIdeal.Quotient.mk I.toTwoSided x) =
      Ideal.Quotient.mk I x := by
  rw [quotientToTwoSidedRingEquiv, RingEquiv.trans_apply, quotEquivOfEq_mk,
    quotientKerEquivOfSurjective_mk]
  rfl

section EulerTotientDef

variable {R : Type*} [Ring R]

/-- Domain condition $|U(R / A)| < \infty$ from Definition 2 (`arXiv:2206.14775v1`): the unit group
`(R ⧸ A)ˣ` of the quotient ring `R ⧸ A` is finite. -/
def HasFiniteUnitQuotient (A : TwoSidedIdeal R) : Prop :=
  Finite (R ⧸ A)ˣ

/-- Definitional unfolding of `HasFiniteUnitQuotient`. -/
theorem hasFiniteUnitQuotient_def (A : TwoSidedIdeal R) :
    HasFiniteUnitQuotient A ↔ Finite (R ⧸ A)ˣ := by
  rw [HasFiniteUnitQuotient]

/-- Characterization of `HasFiniteUnitQuotient`. -/
@[simp, grind =]
theorem hasFiniteUnitQuotient_iff (A : TwoSidedIdeal R) :
    HasFiniteUnitQuotient A ↔ Finite (R ⧸ A)ˣ :=
  hasFiniteUnitQuotient_def A

/-- Whenever the quotient ring `R ⧸ A` is finite, `HasFiniteUnitQuotient A` holds automatically. -/
theorem hasFiniteUnitQuotient_of_finite (A : TwoSidedIdeal R) [Finite (R ⧸ A)] :
    HasFiniteUnitQuotient A := by
  rw [hasFiniteUnitQuotient_def]
  infer_instance

/-- **Definition 2** (`arXiv:2206.14775v1`): **Euler's function** $\varphi(A) = |U(R / A)|$ of a
two-sided ideal $A$ of a unital associative ring $R$, defined as `Nat.card (R ⧸ A)ˣ`. Whenever
`HasFiniteUnitQuotient A` holds (in particular whenever `R ⧸ A` is finite), `eulerTotient A` is the
exact finite cardinality of the unit group of `R ⧸ A`. -/
noncomputable def eulerTotient (A : TwoSidedIdeal R) : ℕ :=
  Nat.card (R ⧸ A)ˣ

/-- Definitional unfolding of `eulerTotient`. -/
theorem eulerTotient_def (A : TwoSidedIdeal R) : eulerTotient A = Nat.card (R ⧸ A)ˣ := by
  rw [eulerTotient]

/-- When `(R ⧸ A)ˣ` carries a `Fintype` instance, `eulerTotient A` agrees with
`Fintype.card (R ⧸ A)ˣ`. -/
theorem eulerTotient_eq_fintypeCard (A : TwoSidedIdeal R) [Fintype (R ⧸ A)ˣ] :
    eulerTotient A = Fintype.card (R ⧸ A)ˣ := by
  rw [eulerTotient_def, Nat.card_eq_fintype_card]

/-- If `A` has finite unit quotient, then `0 < eulerTotient A`. -/
theorem eulerTotient_pos (A : TwoSidedIdeal R) (hfin : HasFiniteUnitQuotient A) :
    0 < eulerTotient A := by
  rw [hasFiniteUnitQuotient_def] at hfin
  rw [eulerTotient_def]
  exact Nat.card_pos

/-- Transport of `eulerTotient` along any ring isomorphism `R ⧸ A ≃+* S`. -/
theorem eulerTotient_eq_natCard_units_of_ringEquiv {S : Type*} [Ring S] (A : TwoSidedIdeal R)
    (e : R ⧸ A ≃+* S) : eulerTotient A = Nat.card Sˣ := by
  rw [eulerTotient_def]
  exact Nat.card_congr (Units.mapEquiv e.toMulEquiv).toEquiv

/-- Invariance of `eulerTotient` across a ring isomorphism `e : R ≃+* S`. -/
theorem eulerTotient_eq_of_ringEquiv {S : Type*} [Ring S] (e : R ≃+* S) (A : TwoSidedIdeal R) :
    eulerTotient (A.map e) = eulerTotient A := by
  have hker : ker ((TwoSidedIdeal.Quotient.mk (A.map e)).comp (e : R →ₙ+* S)) = A := by
    ext x
    rw [mem_ker, NonUnitalRingHom.coe_comp, Function.comp_apply,
      TwoSidedIdeal.Quotient.eq_zero_iff_mem]
    exact mem_map_iff_of_surjective e e.surjective |> Iff.trans <|
      ⟨fun ⟨y, hy, hxy⟩ ↦ e.injective hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hsurj :
      Function.Surjective ((TwoSidedIdeal.Quotient.mk (A.map e)).comp (e : R →ₙ+* S)) :=
    (TwoSidedIdeal.Quotient.mk_surjective (A.map e)).comp e.surjective
  let eqv : R ⧸ A ≃+* S ⧸ A.map e :=
    (quotEquivOfEq hker.symm).trans (quotientKerEquivOfSurjective _ hsurj)
  exact (eulerTotient_eq_natCard_units_of_ringEquiv A eqv).symm

/-- On the improper ideal `⊤`, `R ⧸ ⊤` is subsingleton, so `eulerTotient (⊤ : TwoSidedIdeal R) =
1`. -/
@[simp, grind =]
theorem eulerTotient_top : eulerTotient (⊤ : TwoSidedIdeal R) = 1 := by
  have : Subsingleton (R ⧸ (⊤ : TwoSidedIdeal R)) := by
    rw [← not_nontrivial_iff_subsingleton, nontrivial_quotient_iff]
    simp
  rw [eulerTotient_def]
  exact Nat.card_unique

/-- Compatibility of `eulerTotient` with `Ideal.toTwoSided` for any two-sided ideal
`I : Ideal R`. -/
@[grind =]
theorem eulerTotient_toTwoSided (I : Ideal R) [I.IsTwoSided] :
    eulerTotient I.toTwoSided = Nat.card (R ⧸ I)ˣ :=
  eulerTotient_eq_natCard_units_of_ringEquiv I.toTwoSided (quotientToTwoSidedRingEquiv I)

end EulerTotientDef

/-! ### 2. Multiplicativity of Euler's function in CI-rings (Theorem 3) -/

section Multiplicativity

variable {R : Type*} [Ring R] [IsCommutingIdealRing R]

/-- Binary case of **Theorem 3** (`arXiv:2206.14775v1`): for two comaximal two-sided ideals `A, B`
(`A ⊔ B = ⊤`) in a unital CI-ring `R`, `eulerTotient (A * B) = eulerTotient A * eulerTotient B`. -/
theorem eulerTotient_mul {A B : TwoSidedIdeal R} (hAB : A ⊔ B = ⊤) :
    eulerTotient (A * B) = eulerTotient A * eulerTotient B := by
  have hinf : A * B = A ⊓ B :=
    (inf_eq_mul_of_sup_eq_top_of_mul_comm hAB (mul_comm_of_isCommutingIdealRing A B)).symm
  let e : R ⧸ (A * B) ≃+* (R ⧸ A) × (R ⧸ B) :=
    (quotEquivOfEq hinf).trans (quotientInfRingEquivProd hAB)
  let eu : (R ⧸ (A * B))ˣ ≃* (R ⧸ A)ˣ × (R ⧸ B)ˣ :=
    (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
  rw [eulerTotient_def, eulerTotient_def, eulerTotient_def, Nat.card_congr eu.toEquiv,
    Nat.card_prod]

/-- **Theorem 3** (`arXiv:2206.14775v1`, ordered `Fin n` tuple form): in a unital CI-ring `R`, for
any finite tuple `A : Fin n → TwoSidedIdeal R` of pairwise comaximal two-sided ideals,
$$\varphi(A_1 A_2 \cdots A_n) = \prod_{i=1}^n \varphi(A_i).$$ -/
theorem eulerTotient_finProd {n : ℕ} (A : Fin n → TwoSidedIdeal R)
    (hA : Pairwise fun i j ↦ A i ⊔ A j = ⊤) :
    eulerTotient (List.ofFn A).prod = ∏ i, eulerTotient (A i) := by
  let e := quotientFinProdRingEquivPi A hA
  let eu : (R ⧸ (List.ofFn A).prod)ˣ ≃* ∀ i, (R ⧸ A i)ˣ :=
    (Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits
  rw [eulerTotient_def, Nat.card_congr eu.toEquiv, Nat.card_pi]
  rfl

/-- **Theorem 3** (`arXiv:2206.14775v1`, unordered `Fintype` form): in a unital CI-ring `R`, for
any finite family `A : ι → TwoSidedIdeal R` of pairwise comaximal two-sided ideals,
`eulerTotient` of their product equals `∏ i, eulerTotient (A i)`. -/
theorem eulerTotient_noncommProd {ι : Type*} [Fintype ι] (A : ι → TwoSidedIdeal R)
    (hA : Pairwise fun i j ↦ A i ⊔ A j = ⊤) :
    eulerTotient (Finset.univ.noncommProd A
      (fun _ _ _ _ _ ↦ mul_comm_of_isCommutingIdealRing _ _)) =
      ∏ i, eulerTotient (A i) := by
  let e := quotientNoncommProdRingEquivPi A hA
  let eu : (R ⧸ Finset.univ.noncommProd A _)ˣ ≃* ∀ i, (R ⧸ A i)ˣ :=
    (Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits
  rw [eulerTotient_def, Nat.card_congr eu.toEquiv, Nat.card_pi]
  rfl

end Multiplicativity

/-! ### 3. Example 1: Ring of integers $\mathbb{Z}$ -/

/-- **Example 1** (`arXiv:2206.14775v1`, line 191): in $R = \mathbb{Z}$, for any nonzero natural
number $n \ne 0$ and the principal ideal $A = n\mathbb{Z}$, $\varphi(A) = \varphi(n)$ coincides
with Euler's classical totient `Nat.totient n`. -/
theorem eulerTotient_int_span_nat {n : ℕ} (hn : n ≠ 0) :
    eulerTotient (Ideal.span {(n : ℤ)}).toTwoSided = n.totient := by
  have : NeZero n := ⟨hn⟩
  rw [eulerTotient_toTwoSided]
  let e := Int.quotientSpanEquivZMod (n : ℤ)
  rw [Nat.card_congr (Units.mapEquiv e.toMulEquiv).toEquiv, Int.natAbs_natCast,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- For any nonzero integer $z \in \mathbb{Z}$, $\varphi(z\mathbb{Z}) = \varphi(|z|)$. -/
theorem eulerTotient_int_span {z : ℤ} (hz : z ≠ 0) :
    eulerTotient (Ideal.span {z}).toTwoSided = z.natAbs.totient := by
  have hne : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have : NeZero z.natAbs := ⟨hne⟩
  rw [eulerTotient_toTwoSided]
  let e := Int.quotientSpanEquivZMod z
  rw [Nat.card_congr (Units.mapEquiv e.toMulEquiv).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- Typographical witness for Theorem 3 (line 207): on $R = \mathbb{Z}$ with comaximal ideals
$A_1 = 2\mathbb{Z}$ and $A_2 = 3\mathbb{Z}$, $\varphi(A_1 A_2) = \varphi(6) = 2 = \varphi(A_1)
\varphi(A_2)$, whereas the literal printed $\varphi(A_1)\varphi(A_1) = 1 \cdot 1 = 1 \ne 2$. -/
theorem eulerTotient_int_two_mul_three_ne_sq_first :
    let A₁ : TwoSidedIdeal ℤ := (Ideal.span {(2 : ℤ)}).toTwoSided
    let A₂ : TwoSidedIdeal ℤ := (Ideal.span {(3 : ℤ)}).toTwoSided
    A₁ ⊔ A₂ = ⊤ ∧
      eulerTotient (A₁ * A₂) = eulerTotient A₁ * eulerTotient A₂ ∧
      eulerTotient (A₁ * A₂) ≠ eulerTotient A₁ * eulerTotient A₁ := by
  intro A₁ A₂
  have hsup : A₁ ⊔ A₂ = ⊤ := by
    rw [← one_mem_iff, mem_sup]
    exact ⟨-2, Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton.mpr ⟨-1, by ring⟩),
      3, Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton.mpr ⟨1, by ring⟩), by norm_num⟩
  have hA₁ : eulerTotient A₁ = 1 := by
    have h2 := eulerTotient_int_span_nat (n := 2) (by decide)
    have ht2 : Nat.totient 2 = 1 := by decide
    exact h2.trans ht2
  have hA₂ : eulerTotient A₂ = 2 := by
    have h3 := eulerTotient_int_span_nat (n := 3) (by decide)
    have ht3 : Nat.totient 3 = 2 := by decide
    exact h3.trans ht3
  have hmul : eulerTotient (A₁ * A₂) = eulerTotient A₁ * eulerTotient A₂ :=
    eulerTotient_mul hsup
  refine ⟨hsup, hmul, ?_⟩
  rw [hmul, hA₁, hA₂]
  decide

/-! ### 4. General PID bridge for Euler's function over prime elements -/

/-- Over an infinite commutative principal ideal domain `R`, for any `m : R` with finite quotient
`R ⧸ Ideal.span {m}` and any finite set `P : Finset R` of pairwise non-associated prime elements
representing all prime divisors of `m` up to associates, Euler's function satisfies
$$\varphi((m)) = N((m)) \prod_{p \in P} \left(1 - \frac{1}{N((p))}\right)$$
in every characteristic-zero field `F`. -/
theorem card_units_quotient_span_eq_absNorm_mul_prod_primes
    {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Infinite R]
    {F : Type*} [Field F] [CharZero F] {m : R} [Finite (R ⧸ Ideal.span {m})]
    (P : Finset R) (hprime : ∀ p ∈ P, Prime p)
    (hpair : Set.Pairwise (P : Set R) fun p q ↦ ¬ Associated p q)
    (hdvd : ∀ q : R, Prime q → (q ∣ m ↔ ∃ p ∈ P, Associated p q)) :
    (eulerTotient (Ideal.span {m}).toTwoSided : F) =
      (Ideal.absNorm (Ideal.span {m}) : F) *
        ∏ p ∈ P, (1 - (Ideal.absNorm (Ideal.span {p}) : F)⁻¹) := by
  classical
  rw [eulerTotient_toTwoSided]
  let toSpec : {p : R // p ∈ P} → HeightOneSpectrum R := fun p ↦
    ⟨Ideal.span {p.1}, (Ideal.span_singleton_prime (hprime p.1 p.2).ne_zero).mpr (hprime p.1 p.2),
      mt Ideal.span_singleton_eq_bot.mp (hprime p.1 p.2).ne_zero⟩
  have htoSpec_inj : Function.Injective toSpec := by
    intro p₁ p₂ heq
    have hspan : Ideal.span {p₁.1} = Ideal.span {p₂.1} := congrArg HeightOneSpectrum.asIdeal heq
    have hassoc : Associated p₁.1 p₂.1 := Ideal.span_singleton_eq_span_singleton.mp hspan
    by_contra hne
    exact hpair p₁.2 p₂.2 (fun hv ↦ hne (Subtype.ext hv)) hassoc
  let S : Finset (HeightOneSpectrum R) := Finset.univ.image toSpec
  have hS : ∀ v : HeightOneSpectrum R, v ∈ S ↔ v.asIdeal ∣ Ideal.span {m} := by
    intro v
    rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hpP⟩, _, rfl⟩
      change Ideal.span {p} ∣ Ideal.span {m}
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact (hdvd p (hprime p hpP)).mpr ⟨p, hpP, Associated.refl p⟩
    · intro hv_dvd
      obtain ⟨q, hq_sub⟩ := (IsPrincipalIdealRing.principal v.asIdeal).principal
      have hq : v.asIdeal = Ideal.span {q} := hq_sub.trans (Ideal.submodule_span_eq (s := {q}))
      have hq_ne : q ≠ 0 := fun h0 ↦ v.ne_bot (hq.trans (by simp [h0]))
      have hq_isPrime : (Ideal.span {q}).IsPrime := hq ▸ v.isPrime
      have hq_prime : Prime q := (Ideal.span_singleton_prime hq_ne).mp hq_isPrime
      have hq_dvd_m : q ∣ m := by
        rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_le_iff_mem, ← hq, ← Ideal.dvd_iff_le]
        exact hv_dvd
      obtain ⟨p, hpP, hpq⟩ := (hdvd q hq_prime).mp hq_dvd_m
      refine ⟨⟨p, hpP⟩, Finset.mem_univ _, ?_⟩
      apply HeightOneSpectrum.ext
      change Ideal.span {p} = v.asIdeal
      rw [hq, Ideal.span_singleton_eq_span_singleton]
      exact hpq
  rw [Ideal.card_units_quotient_eq_absNorm_mul_prod (Ideal.span {m}) hS]
  congr 1
  rw [Finset.prod_image (fun x _ y _ hxy ↦ htoSpec_inj hxy)]
  exact Finset.prod_coe_sort P fun p ↦ 1 - (Ideal.absNorm (Ideal.span {p}) : F)⁻¹

/-! ### 5. Examples 2 and 3: Quadratic integer rings $\mathbb{Z}[\sqrt{k}]$ and $\mathbb{Z}[i]$ -/

local instance instInfiniteZsqrtd (d : ℤ) : Infinite (ℤ√d) :=
  Infinite.of_injective (fun n : ℤ ↦ (⟨n, 0⟩ : ℤ√d)) fun _ _ h ↦ congrArg Zsqrtd.re h

private def linearEquivFinTwoLocal (d : ℤ) : ℤ√d ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun z := ![z.re, z.im]
  invFun f := ⟨f 0, f 1⟩
  left_inv z := by cases z; rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ z := by ext i; fin_cases i <;> simp [zsmul_eq_mul]

private noncomputable def basisIntLocal (d : ℤ) : Module.Basis (Fin 2) ℤ (ℤ√d) :=
  Module.Basis.ofEquivFun (linearEquivFinTwoLocal d)

private lemma algebraNorm_eq_norm_local {d : ℤ} (z : ℤ√d) : Algebra.norm ℤ z = z.norm := by
  rw [Algebra.norm_eq_matrix_det (basisIntLocal d), Matrix.det_fin_two]
  simp [basisIntLocal, linearEquivFinTwoLocal, Algebra.leftMulMatrix_eq_repr_mul, Zsqrtd.norm_def]

/-- **Quotient cardinality in $\mathbb{Z}[\sqrt{d}]$** (Example 3, line 202): for any $m = a + b
\sqrt{d} \in \mathbb{Z}[\sqrt{d}]$ with nonzero norm $N(m) = a^2 - d b^2 \ne 0$, the index
$\nu(m) = |\mathbb{Z}[\sqrt{d}] / (m)|$ equals $|N(m)|$. -/
theorem zsqrtd_natCard_quotient_span {d : ℤ} {m : ℤ√d} (hm : m.norm ≠ 0) :
    Nat.card (ℤ√d ⧸ Ideal.span {m}) = m.norm.natAbs := by
  have : Module.Free ℤ (ℤ√d) := Module.Free.of_basis (basisIntLocal d)
  have : Module.Finite ℤ (ℤ√d) := Module.Finite.of_basis (basisIntLocal d)
  have hnorm : Algebra.norm ℤ (algebraMap (ℤ√d) (ℤ√d) m) ≠ 0 := by
    simpa [algebraNorm_eq_norm_local] using hm
  have hcard :=
    TauCeti.Algebra.natCard_quotSMulTop_of_norm_ne_zero (A := ℤ) (R := ℤ√d) (S := ℤ√d) hnorm
  have hspan : (m • ⊤ : Submodule (ℤ√d) (ℤ√d)) = Ideal.span {m} := by
    ext x
    simp [Submodule.mem_smul_pointwise_iff_exists, Ideal.mem_span_singleton', mul_comm]
  have h1 : Nat.card (QuotSMulTop m (ℤ√d)) = Nat.card (ℤ√d ⧸ Ideal.span {m}) :=
    Nat.card_congr (Submodule.quotEquivOfEq _ _ hspan).toEquiv
  rw [h1, Algebra.algebraMap_self_apply, algebraNorm_eq_norm_local] at hcard
  have hne : m.norm.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
  have : NeZero m.norm.natAbs := ⟨hne⟩
  rw [hcard, Nat.card_congr (Int.quotientSpanEquivZMod m.norm).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card]

/-- Whenever $m \in \mathbb{Z}[\sqrt{d}]$ has nonzero norm $N(m) \ne 0$, the quotient ring
$\mathbb{Z}[\sqrt{d}] / (m)$ is finite. -/
theorem zsqrtd_finite_quotient_span {d : ℤ} {m : ℤ√d} (hm : m.norm ≠ 0) :
    Finite (ℤ√d ⧸ Ideal.span {m}) := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [zsqrtd_natCard_quotient_span hm]
  exact Int.natAbs_ne_zero.mpr hm

/-- **Example 3 (Dedekind prime-ideal form)** (`arXiv:2206.14775v1`, lines 198–202, repaired):
when $R = \mathbb{Z}[\sqrt{d}]$ is a Dedekind domain and $m \in R$ has $N(m) \ne 0$, for the finite
set $S$ of prime ideals $\mathfrak{p}$ dividing $(m)$,
$$\varphi((m)) = |N(m)| \prod_{\mathfrak{p} \in S} \left(1 - \frac{1}{N(\mathfrak{p})}\right).$$ -/
theorem zsqrtd_eulerTotient_span_eq_prod_heightOneSpectrum {d : ℤ} [IsDedekindDomain (ℤ√d)]
    {F : Type*} [Field F] [CharZero F] {m : ℤ√d} (hm : m.norm ≠ 0)
    {S : Finset (HeightOneSpectrum (ℤ√d))} (hS : ∀ v, v ∈ S ↔ v.asIdeal ∣ Ideal.span {m}) :
    (eulerTotient (Ideal.span {m}).toTwoSided : F) =
      (m.norm.natAbs : F) * ∏ v ∈ S, (1 - (Ideal.absNorm v.asIdeal : F)⁻¹) := by
  have : Finite (ℤ√d ⧸ Ideal.span {m}) := zsqrtd_finite_quotient_span hm
  rw [eulerTotient_toTwoSided,
    Ideal.card_units_quotient_eq_absNorm_mul_prod (Ideal.span {m}) hS,
    Ideal.absNorm_eq_natCard, zsqrtd_natCard_quotient_span hm]

/-- **Example 3 (principal-ideal prime-element form)** (`arXiv:2206.14775v1`, lines 198–202,
repaired): when $R = \mathbb{Z}[\sqrt{d}]$ is a principal ideal domain (e.g. $d = -1, -2, 2$),
for any $m \in R$ with $N(m) \ne 0$ and pairwise non-associated prime divisors $P$,
$$\varphi((m)) = |N(m)| \prod_{p \in P} \left(1 - \frac{1}{|N(p)|}\right).$$ -/
theorem zsqrtd_eulerTotient_span_eq_prod_primes {d : ℤ} [IsDomain (ℤ√d)]
    [IsPrincipalIdealRing (ℤ√d)] {F : Type*} [Field F] [CharZero F] {m : ℤ√d} (hm : m.norm ≠ 0)
    (P : Finset (ℤ√d)) (hprime : ∀ p ∈ P, Prime p)
    (hpair : Set.Pairwise (P : Set (ℤ√d)) fun p q ↦ ¬ Associated p q)
    (hdvd : ∀ q : ℤ√d, Prime q → (q ∣ m ↔ ∃ p ∈ P, Associated p q)) :
    (eulerTotient (Ideal.span {m}).toTwoSided : F) =
      (m.norm.natAbs : F) * ∏ p ∈ P, (1 - (p.norm.natAbs : F)⁻¹) := by
  have : Finite (ℤ√d ⧸ Ideal.span {m}) := zsqrtd_finite_quotient_span hm
  rw [card_units_quotient_span_eq_absNorm_mul_prod_primes P hprime hpair hdvd,
    Ideal.absNorm_eq_natCard, zsqrtd_natCard_quotient_span hm]
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_dvd_m : p ∣ m := (hdvd p (hprime p hp)).mpr ⟨p, hp, Associated.refl p⟩
  obtain ⟨c, hc⟩ := hp_dvd_m
  have hm_mul : m.norm = p.norm * c.norm := by rw [hc, Zsqrtd.norm_mul]
  have hpnorm : p.norm ≠ 0 := left_ne_zero_of_mul (hm_mul ▸ hm)
  rw [Ideal.absNorm_eq_natCard, zsqrtd_natCard_quotient_span hpnorm]

/-- For any Gaussian integer $m \in \mathbb{Z}[i]$, the absolute ideal norm of $(m)$ equals
$m.\mathrm{norm}.\mathrm{natAbs} = a^2 + b^2 = |m|^2$. -/
theorem gaussianInt_absNorm_span_singleton (m : GaussianInt) :
    Ideal.absNorm (Ideal.span {m}) = m.norm.natAbs := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hnorm : m.norm ≠ 0 := fun h ↦ hm0 ((Zsqrtd.norm_eq_zero_iff (by decide) m).mp h)
    rw [Ideal.absNorm_eq_natCard, zsqrtd_natCard_quotient_span hnorm]

/-- **Example 2** (`arXiv:2206.14775v1`, lines 193–196): in the ring of Gaussian integers
$\mathbb{Z}[i]$, for any nonzero $m \in \mathbb{Z}[i]$ and any finite set $P$ of pairwise
non-associated Gaussian primes representing the prime divisors of $m$,
$$\varphi((m)) = |m|^2 \prod_{p \in P} \left(1 - \frac{1}{|p|^2}\right),$$
where $|z|^2 = \mathrm{re}(z)^2 + \mathrm{im}(z)^2 = \mathrm{Zsqrtd.norm}(z)$. -/
theorem gaussianInt_eulerTotient_span_eq {F : Type*} [Field F] [CharZero F] {m : GaussianInt}
    (hm : m ≠ 0) (P : Finset GaussianInt) (hprime : ∀ p ∈ P, Prime p)
    (hpair : Set.Pairwise (P : Set GaussianInt) fun p q ↦ ¬ Associated p q)
    (hdvd : ∀ q : GaussianInt, Prime q → (q ∣ m ↔ ∃ p ∈ P, Associated p q)) :
    (eulerTotient (Ideal.span {m}).toTwoSided : F) =
      (m.norm : F) * ∏ p ∈ P, (1 - (p.norm : F)⁻¹) := by
  have hm_norm : m.norm ≠ 0 := fun h ↦ hm ((Zsqrtd.norm_eq_zero_iff (by decide) m).mp h)
  rw [zsqrtd_eulerTotient_span_eq_prod_primes hm_norm P hprime hpair hdvd]
  have hm_cast : (m.norm.natAbs : F) = (m.norm : F) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by decide) m)]
  rw [hm_cast]
  congr 1
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hp_cast : (p.norm.natAbs : F) = (p.norm : F) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by decide) p)]
  rw [hp_cast]

private lemma prime_one_add_i : Prime (⟨1, 1⟩ : GaussianInt) := by
  rw [← irreducible_iff_prime]
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have hn := (Zsqrtd.norm_eq_one_iff' (by decide) ⟨1, 1⟩).mpr hu
    norm_num [Zsqrtd.norm] at hn
  · have hnorm : a.norm * b.norm = 2 := by
      rw [← Zsqrtd.norm_mul, ← hab]; decide
    have ha_nn : 0 ≤ a.norm := Zsqrtd.norm_nonneg (by decide) a
    have hb_nn : 0 ≤ b.norm := Zsqrtd.norm_nonneg (by decide) b
    have hb_pos : 0 < b.norm := by
      rcases eq_or_lt_of_le hb_nn with hb0 | hpos
      · rw [← hb0, mul_zero] at hnorm; norm_num at hnorm
      · exact hpos
    have ha_le : a.norm ≤ 2 := by nlinarith
    have hor : a.norm = 1 ∨ b.norm = 1 := by
      interval_cases a.norm <;> omega
    exact hor.imp ((Zsqrtd.norm_eq_one_iff' (by decide) a).mp)
      ((Zsqrtd.norm_eq_one_iff' (by decide) b).mp)

private lemma two_eq_neg_i_mul_sq :
    (2 : GaussianInt) = ⟨0, -1⟩ * (⟨1, 1⟩ : GaussianInt) ^ 2 := by
  ext <;> decide

private lemma prime_dvd_two_iff (q : GaussianInt) (hq : Prime q) :
    q ∣ (2 : GaussianInt) ↔ Associated (⟨1, 1⟩ : GaussianInt) q := by
  constructor
  · intro hdvd
    rw [two_eq_neg_i_mul_sq] at hdvd
    have hu : IsUnit (⟨0, -1⟩ : GaussianInt) :=
      (Zsqrtd.norm_eq_one_iff' (by decide) ⟨0, -1⟩).mp (by decide)
    have hdvd2 : q ∣ (⟨1, 1⟩ : GaussianInt) ^ 2 :=
      (hq.dvd_mul.mp hdvd).resolve_left (fun hq_u ↦ hq.not_isUnit (isUnit_of_dvd_unit hq_u hu))
    exact (hq.associated_of_dvd prime_one_add_i (hq.dvd_of_dvd_pow hdvd2)).symm
  · rintro ⟨u, rfl⟩
    rw [two_eq_neg_i_mul_sq, sq]
    refine ⟨(↑u⁻¹ : GaussianInt) * ⟨0, -1⟩ * ⟨1, 1⟩, ?_⟩
    symm
    calc (⟨1, 1⟩ * (u : GaussianInt)) * ((↑u⁻¹ : GaussianInt) * ⟨0, -1⟩ * ⟨1, 1⟩)
        = ⟨1, 1⟩ * ((u : GaussianInt) * ↑u⁻¹) * ⟨0, -1⟩ * ⟨1, 1⟩ := by ring
      _ = ⟨0, -1⟩ * (⟨1, 1⟩ * ⟨1, 1⟩) := by rw [Units.mul_inv]; ring

/-- Concrete evaluation $\varphi((2)) = 2$ in $\mathbb{Z}[i] = \mathbb{Z}[\sqrt{-1}]$. -/
theorem gaussianInt_eulerTotient_two_eq_two :
    eulerTotient (Ideal.span {(2 : GaussianInt)}).toTwoSided = 2 := by
  have hrat : (eulerTotient (Ideal.span {(2 : GaussianInt)}).toTwoSided : ℚ) = 2 := by
    have h := gaussianInt_eulerTotient_span_eq (F := ℚ) (m := (2 : GaussianInt)) (by decide)
      ({⟨1, 1⟩} : Finset GaussianInt)
      (fun p hp ↦ (Finset.mem_singleton.mp hp) ▸ prime_one_add_i)
      (by simp)
      (fun q hq ↦ by simp [prime_dvd_two_iff q hq])
    rw [h, Finset.prod_singleton]
    have hn2 : ((2 : GaussianInt).norm : ℚ) = 4 := by decide
    have hn11 : ((⟨1, 1⟩ : GaussianInt).norm : ℚ) = 2 := by decide
    rw [hn2, hn11]
    norm_num
  exact_mod_cast hrat

/-- **Counterexample to the literal denominator $N(m)$ in Example 3** (`arXiv:2206.14775v1`,
line 200): in $R = \mathbb{Z}[\sqrt{-1}] = \mathbb{Z}[i]$, $m = 2$ has unique prime divisor
$p = 1 + i$ up to associates, $\nu(2) = |R / (2)| = 4$, and $N(2) = 4$; the true value of Euler's
function is $\varphi((2)) = 2$, whereas the literal expression $|\nu(m)| \prod_{p \mid m} (1 - 1 /
N(m))$ evaluates to $4 (1 - 1 / 4) = 3 \ne 2$. -/
theorem gaussianInt_eulerTotient_two_ne_literal_example3 :
    let m : GaussianInt := 2
    let P : Finset GaussianInt := {⟨1, 1⟩}
    (∀ p ∈ P, Prime p) ∧
      (∀ q : GaussianInt, Prime q → (q ∣ m ↔ ∃ p ∈ P, Associated p q)) ∧
      (eulerTotient (Ideal.span {m}).toTwoSided : ℚ) = 2 ∧
      (Nat.card (GaussianInt ⧸ Ideal.span {m}) : ℚ) *
        (∏ _p ∈ P, (1 - (m.norm : ℚ)⁻¹)) = 3 ∧
      (eulerTotient (Ideal.span {m}).toTwoSided : ℚ) ≠
        (Nat.card (GaussianInt ⧸ Ideal.span {m}) : ℚ) *
          (∏ _p ∈ P, (1 - (m.norm : ℚ)⁻¹)) := by
  intro m P
  have hcard : Nat.card (GaussianInt ⧸ Ideal.span {m}) = 4 := by
    rw [zsqrtd_natCard_quotient_span (by decide : m.norm ≠ 0)]
    decide
  have htot : (eulerTotient (Ideal.span {m}).toTwoSided : ℚ) = 2 := by
    exact_mod_cast gaussianInt_eulerTotient_two_eq_two
  have hlit : (Nat.card (GaussianInt ⧸ Ideal.span {m}) : ℚ) *
      (∏ _p ∈ P, (1 - (m.norm : ℚ)⁻¹)) = 3 := by
    rw [hcard, Finset.prod_singleton]
    have hm_norm : (m.norm : ℚ) = 4 := by decide
    rw [hm_norm]
    norm_num
  exact ⟨fun p hp ↦ (Finset.mem_singleton.mp hp) ▸ prime_one_add_i,
    fun q hq ↦ by simp [P, m, prime_dvd_two_iff q hq],
    htot, hlit, by rw [htot, hlit]; norm_num⟩

/-! ### 6. Example 4: Polynomial ring $\mathbb{F}_q[X]$ over a finite field -/

/-- Over a finite field $F$ of cardinality $q$, the absolute ideal norm of a nonzero polynomial
$m \in F[X]$ equals $q^{\deg(m)}$. -/
theorem polynomial_absNorm_span_singleton {F : Type*} [Field F] [Fintype F] {m : F[X]}
    (hm : m ≠ 0) :
    Ideal.absNorm (Ideal.span {m}) = Fintype.card F ^ m.natDegree := by
  rw [Ideal.absNorm_eq_natCard]
  let PB := AdjoinRoot.powerBasis hm
  let e := PB.basis.equivFun
  have heq : Nat.card (AdjoinRoot m) = Fintype.card F ^ m.natDegree := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_fin,
      AdjoinRoot.powerBasis_dim hm]
  exact heq

/-- For any nonzero polynomial $m \in F[X]$ over a finite field $F$, the quotient ring
$F[X] / (m)$ is finite. -/
theorem polynomial_finite_quotient_span {F : Type*} [Field F] [Finite F] {m : F[X]} (hm : m ≠ 0) :
    Finite (F[X] ⧸ Ideal.span {m}) := by
  let _ : Fintype F := Fintype.ofFinite F
  refine Nat.finite_of_card_ne_zero ?_
  rw [← Ideal.absNorm_eq_natCard, polynomial_absNorm_span_singleton hm]
  exact pow_ne_zero _ Fintype.card_ne_zero

/-- **Example 4** (`arXiv:2206.14775v1`, lines 204–205): in the polynomial ring $F[X]$ over a
finite field $F = \mathrm{GF}(q)$ (`q = Fintype.card F`), for any nonzero polynomial $m \in F[X]$
and any finite set $P$ of pairwise non-associated irreducible (prime) polynomials representing all
prime divisors of $m$ (for instance, the monic irreducible factors of $m$),
$$\varphi((m)) = q^{\deg(m)} \prod_{p \in P} \left(1 - q^{-\deg(p)}\right)$$
in every characteristic-zero field $K$. -/
theorem polynomial_eulerTotient_span_eq {F : Type*} [Field F] [Fintype F]
    {K : Type*} [Field K] [CharZero K] {m : F[X]} (hm : m ≠ 0)
    (P : Finset F[X]) (hprime : ∀ p ∈ P, Prime p)
    (hpair : Set.Pairwise (P : Set F[X]) fun p q ↦ ¬ Associated p q)
    (hdvd : ∀ q : F[X], Prime q → (q ∣ m ↔ ∃ p ∈ P, Associated p q)) :
    (eulerTotient (Ideal.span {m}).toTwoSided : K) =
      (Fintype.card F : K) ^ m.natDegree *
        ∏ p ∈ P, (1 - ((Fintype.card F : K) ^ p.natDegree)⁻¹) := by
  have : Finite (F[X] ⧸ Ideal.span {m}) := polynomial_finite_quotient_span hm
  rw [card_units_quotient_span_eq_absNorm_mul_prod_primes P hprime hpair hdvd,
    polynomial_absNorm_span_singleton hm, Nat.cast_pow]
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [polynomial_absNorm_span_singleton (hprime p hp).ne_zero, Nat.cast_pow]

/-- Non-vacuity witness for `zsqrtd_eulerTotient_span_eq_prod_primes` on $\mathbb{Z}[\sqrt{-1}]$
with $m = 2$, yielding $\varphi((2)) = 2$. -/
theorem zsqrtd_neg_one_eulerTotient_two_eq_two :
    eulerTotient (Ideal.span {(2 : ℤ√(-1))}).toTwoSided = 2 := by
  have hrat : (eulerTotient (Ideal.span {(2 : ℤ√(-1))}).toTwoSided : ℚ) = 2 := by
    have h := zsqrtd_eulerTotient_span_eq_prod_primes (d := (-1 : ℤ)) (F := ℚ)
      (m := (2 : ℤ√(-1))) (by decide)
      ({⟨1, 1⟩} : Finset (ℤ√(-1)))
      (fun p hp ↦ (Finset.mem_singleton.mp hp) ▸ prime_one_add_i)
      (by simp)
      (fun q hq ↦ by simp [prime_dvd_two_iff q hq])
    rw [h, Finset.prod_singleton]
    have hn2 : (((2 : ℤ√(-1)).norm.natAbs : ℕ) : ℚ) = 4 := by decide
    have hn11 : (((⟨1, 1⟩ : ℤ√(-1)).norm.natAbs : ℕ) : ℚ) = 2 := by decide
    rw [hn2, hn11]
    norm_num
  exact_mod_cast hrat

/-- Non-vacuity witness for `polynomial_eulerTotient_span_eq` on $\mathbb{F}_2[X]$ with $m = X$,
yielding $\varphi((X)) = 1$. -/
theorem zmod_two_polynomial_eulerTotient_X_eq_one :
    eulerTotient (Ideal.span {(Polynomial.X : (ZMod 2)[X])}).toTwoSided = 1 := by
  have hrat : (eulerTotient (Ideal.span {(Polynomial.X : (ZMod 2)[X])}).toTwoSided : ℚ) = 1 := by
    have h := polynomial_eulerTotient_span_eq (F := ZMod 2) (K := ℚ)
      (m := (Polynomial.X : (ZMod 2)[X])) Polynomial.X_ne_zero
      ({Polynomial.X} : Finset (ZMod 2)[X])
      (fun p hp ↦ (Finset.mem_singleton.mp hp) ▸ Polynomial.prime_X)
      (by simp)
      (fun q hq ↦ by
        simp only [Finset.mem_singleton, exists_eq_left]
        exact ⟨fun hdvd ↦
          (Polynomial.prime_X.irreducible.dvd_iff.mp hdvd).resolve_left hq.not_isUnit,
          fun hassoc ↦ hassoc.symm.dvd⟩)
    rw [h, Finset.prod_singleton, ZMod.card, Polynomial.natDegree_X]
    norm_num
  exact_mod_cast hrat

end Papers.arxiv_2206_14775
