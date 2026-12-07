module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "On a problem of Romanoff
   type", arXiv:2201.12783, https://arxiv.org/abs/2201.12783, DOI:
   https://doi.org/10.4064/aa220207-14-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import TauCeti.Data.ZMod.BinaryQuadraticForm
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.LocalRing
import TauCeti.Data.ZMod.Two
import TauCeti.Data.ZMod.UnitSquare
import TauCeti.NumberTheory.LegendreSymbol.QuadraticCongruence

/-!
# Quadratic Congruences and Prime-Power Root Counts

Formalizes under standard Lean axioms the Chinese remainder multiplicativity and complete
prime-power root-counting formulas for integer quadratic polynomials modulo $m$ from Section 2 of
Yuchen Ding, *On a problem of Romanoff type* (`arXiv:2201.12783v3`,
`main.tex`).

By the Chinese remainder decomposition of $\mathbb{Z}/m\mathbb{Z}$, the root count
`polyModRootCount f m` of $f \in \mathbb{Z}[X]$ modulo $m \ge 1$ factors over the prime-power
divisors of $m$ both over `m.primeFactors` and as a `finprod` over all primes. For a quadratic
polynomial $a z^2 + b z + c$ with discriminant $\Delta = b^2 - 4 a c$ and a prime $p \nmid a$, the
root count modulo $p^e$ is governed by `quadDiscrLevel p Δ` and `TauCeti.kroneckerSym Δ₀ p` (which
agrees with the Legendre symbol at odd primes via `TauCeti.kroneckerSym_eq_legendreSym` and
satisfies the modulo-$8$ formula at $p = 2$).

## Main declarations

- `polyModRootCount`, `quadModRootCount`, `sqModRootCount`: solution counts in `ZMod m` for
  general, quadratic, and square congruences.
- `polyModRootCount_mul_of_coprime`, `polyModRootCount_eq_prod_primeFactors`,
  `polyModRootCount_eq_finprod_primes`: Chinese remainder multiplicativity and prime-power
  factorization formulas.
- `kroneckerSym_two_of_emod_four`: explicit evaluation of `TauCeti.kroneckerSym Δ 2` for
  $\Delta \equiv 0, 1 \pmod{4}$.
- `quadDiscrLevel`, `isGreatest_quadDiscrLevel`: maximal $\ell \in \mathbb{N}$ with
  $p^{2\ell} \mid \Delta$ and $(\Delta / p^{2\ell}) \bmod 4 \in \{0, 1\}$.
- `quadModRootCount_of_discr_eq_zero`, `quadModRootCount_of_discr_eq_zero_add`,
  `quadModRootCount_prime_pow_of_discr_ne_zero`, `quadModRootCount_of_gt_kronecker_one`,
  `quadModRootCount_of_gt_kronecker_neg_one`, `quadModRootCount_of_gt_kronecker_zero`,
  `quadModRootCount_of_le_two_mul`, `quadModRootCount_of_le_two_mul_add`,
  `quadModRootCount_of_lt_two_mul_add`, `quadModRootCount_boundary_two_mul_example`: complete
  prime-power evaluation of `quadModRootCount a b c (p ^ e)`.

## Source correspondence

Supports `main.tex` (`arXiv:2201.12783v3`, Section 2, lines 136–160):
- Congruence solution counts (lines 136–139): `polyModRootCount`, `polyModRootCount_def`,
  `polyModRootCount_one`, `polyModRootCount_eq_card_filter`, `quadModRootCount`,
  `quadModRootCount_def`, `quadModRootCount_one`, `quadModRootCount_eq_natCard`,
  `quadModRootCount_eq_card_filter`, `sqModRootCount`, `sqModRootCount_def`, `sqModRootCount_one`,
  `sqModRootCount_eq_card_filter`, `sqModRootCount_eq_polyModRootCount`,
  `sqModRootCount_eq_quadModRootCount`, `quadModRootCount_one_zero`.
- Lemma 2.1 (, lines 136–139): `polyModRootCount_mul_of_coprime`,
  `polyModRootCount_eq_prod_primeFactors`, `polyModRootCount_eq_finprod_primes`,
  `quadModRootCount_eq_prod_primeFactors`, `quadModRootCount_eq_finprod_primes`,
  `sqModRootCount_eq_prod_primeFactors`.
- Equation (2.1) (, lines 141–149): `kroneckerSym_two_of_emod_four` (with odd-prime
  agreement `TauCeti.kroneckerSym_eq_legendreSym`).
- Lemma 2.2 (, lines 150–160): `quadDiscrLevel`, `quadDiscrLevel_def`,
  `isGreatest_quadDiscrLevel`, `quadModRootCount_of_discr_eq_zero`,
  `quadModRootCount_of_discr_eq_zero_add`, `quadModRootCount_prime_pow_of_discr_ne_zero`,
  `quadModRootCount_of_gt_kronecker_one`, `quadModRootCount_of_gt_kronecker_neg_one`,
  `quadModRootCount_of_gt_kronecker_zero`, `quadModRootCount_of_le_two_mul`,
  `quadModRootCount_of_le_two_mul_add`, `quadModRootCount_of_lt_two_mul_add`,
  `quadModRootCount_boundary_two_mul_example`.

## Formalization Notes

- In Lemma 2.2 (, `main.tex` line 159, `arXiv:2201.12783v3`), after treating
  $e > 2\ell$, the text states "if $e < 2\ell$ is written as $e = 2k + r$ with $r = 0$ or $1$,
  then $n_{p^e}(f) = p^k$", omitting the boundary exponent $e = 2\ell$ (where $e = 2\ell + 0$
  likewise gives $n_{p^{2\ell}}(f) = p^\ell$, and which is invoked when proving Proposition 2.1).
  We provide both the literal strict-inequality statement `quadModRootCount_of_lt_two_mul_add` and
  the inclusive formulas `quadModRootCount_of_le_two_mul` and `quadModRootCount_of_le_two_mul_add`,
  together with the concrete boundary witness `quadModRootCount_boundary_two_mul_example`
  ($p = 3$, $f(z) = z^2 - 9$, $\Delta = 36$, $\ell = 1$, $e = 2 = 2\ell$, $n_9(f) = 3 = 3^1$).
-/

public section

open scoped Finset

namespace Papers.arxiv_2201_12783

/-! ### Polynomial, quadratic, and square congruence root counts -/

/-- The number of residue classes `z : ZMod m` satisfying `f(z) = 0`. -/
noncomputable def polyModRootCount (f : Polynomial ℤ) (m : ℕ) : ℕ :=
  Nat.card {z : ZMod m // Polynomial.aeval z f = 0}

/-- Definitional unfolding of `polyModRootCount`. -/
theorem polyModRootCount_def (f : Polynomial ℤ) (m : ℕ) :
    polyModRootCount f m = Nat.card {z : ZMod m // Polynomial.aeval z f = 0} := by rfl

/-- Modulo `1`, every integer polynomial has a unique root in `ZMod 1`. -/
@[simp, grind =]
theorem polyModRootCount_one (f : Polynomial ℤ) : polyModRootCount f 1 = 1 := by
  rw [polyModRootCount, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun ⟨z, _⟩ ⟨w, _⟩ ↦ Subtype.ext (Subsingleton.elim z w)⟩, ⟨⟨0, Subsingleton.elim _ _⟩⟩⟩

/-- For nonzero `m`, `polyModRootCount f m` is the filtered finset cardinality on `ZMod m`. -/
theorem polyModRootCount_eq_card_filter (f : Polynomial ℤ) (m : ℕ) [NeZero m] :
    polyModRootCount f m =
      ((Finset.univ : Finset (ZMod m)).filter fun z ↦ Polynomial.aeval z f = 0).card := by
  rw [polyModRootCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The number of residue classes `z : ZMod m` satisfying `a * z ^ 2 + b * z + c = 0`. -/
noncomputable def quadModRootCount (a b c : ℤ) (m : ℕ) : ℕ :=
  polyModRootCount (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
    Polynomial.C c) m

/-- Definitional unfolding of `quadModRootCount`. -/
theorem quadModRootCount_def (a b c : ℤ) (m : ℕ) :
    quadModRootCount a b c m = polyModRootCount
      (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
        Polynomial.C c) m := by rfl

/-- Modulo `1`, every quadratic congruence has a unique solution in `ZMod 1`. -/
@[simp, grind =]
theorem quadModRootCount_one (a b c : ℤ) : quadModRootCount a b c 1 = 1 :=
  polyModRootCount_one _

/-- Characterization of `quadModRootCount` via `Nat.card` on `ZMod m`. -/
theorem quadModRootCount_eq_natCard (a b c : ℤ) (m : ℕ) :
    quadModRootCount a b c m =
      Nat.card {z : ZMod m // (a : ZMod m) * z ^ 2 + (b : ZMod m) * z + (c : ZMod m) = 0} := by
  rw [quadModRootCount, polyModRootCount]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ ?_)
  simp [map_add, map_mul, map_pow]

/-- For nonzero `m`, `quadModRootCount a b c m` is the filtered finset cardinality on `ZMod m`. -/
theorem quadModRootCount_eq_card_filter (a b c : ℤ) (m : ℕ) [NeZero m] :
    quadModRootCount a b c m =
      #{z : ZMod m | (a : ZMod m) * z ^ 2 + (b : ZMod m) * z + (c : ZMod m) = 0} := by
  rw [quadModRootCount_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The number of residue classes `z : ZMod m` satisfying `z ^ 2 = a`. -/
noncomputable def sqModRootCount (a : ℤ) (m : ℕ) : ℕ :=
  Nat.card {z : ZMod m // z ^ 2 = (a : ZMod m)}

/-- Definitional unfolding of `sqModRootCount`. -/
theorem sqModRootCount_def (a : ℤ) (m : ℕ) :
    sqModRootCount a m = Nat.card {z : ZMod m // z ^ 2 = (a : ZMod m)} := by rfl

/-- Modulo `1`, `z ^ 2 = a` has a unique solution in `ZMod 1`. -/
@[simp, grind =]
theorem sqModRootCount_one (a : ℤ) : sqModRootCount a 1 = 1 := by
  rw [sqModRootCount, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun ⟨z, _⟩ ⟨w, _⟩ ↦ Subtype.ext (Subsingleton.elim z w)⟩, ⟨⟨0, Subsingleton.elim _ _⟩⟩⟩

/-- For nonzero `m`, `sqModRootCount a m` equals `#{z : ZMod m | z ^ 2 = a}`. -/
theorem sqModRootCount_eq_card_filter (a : ℤ) (m : ℕ) [NeZero m] :
    sqModRootCount a m = #{z : ZMod m | z ^ 2 = (a : ZMod m)} := by
  rw [sqModRootCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `sqModRootCount a m` agrees with `polyModRootCount (X ^ 2 - C a) m`. -/
theorem sqModRootCount_eq_polyModRootCount (a : ℤ) (m : ℕ) :
    sqModRootCount a m = polyModRootCount (Polynomial.X ^ 2 - Polynomial.C a) m := by
  rw [sqModRootCount, polyModRootCount]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ by simp [sub_eq_zero])

/-- `sqModRootCount a m` agrees with `quadModRootCount 1 0 (-a) m`. -/
theorem sqModRootCount_eq_quadModRootCount (a : ℤ) (m : ℕ) :
    sqModRootCount a m = quadModRootCount 1 0 (-a) m := by
  rw [sqModRootCount, quadModRootCount_eq_natCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ by simp [add_neg_eq_zero])

/-- The quadratic congruence `z ^ 2 + a = 0` in `ZMod m` has `sqModRootCount (-a) m` solutions. -/
theorem quadModRootCount_one_zero (a : ℤ) (m : ℕ) :
    quadModRootCount 1 0 a m = sqModRootCount (-a) m := by
  rw [sqModRootCount_eq_quadModRootCount, neg_neg]

/-! ### Multiplicativity and prime-power factorization of root counts -/

/-- Chinese remainder multiplicativity for `polyModRootCount` on coprime positive moduli. -/
theorem polyModRootCount_mul_of_coprime {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : Nat.Coprime m n) (f : Polynomial ℤ) :
    polyModRootCount f (m * n) = polyModRootCount f m * polyModRootCount f n := by
  have hm0 : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hn0 : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hmn0 : NeZero (m * n) := ⟨Nat.mul_ne_zero hm0.out hn0.out⟩
  rw [polyModRootCount_eq_card_filter, polyModRootCount_eq_card_filter,
    polyModRootCount_eq_card_filter, ← Fintype.card_subtype, ← Fintype.card_subtype,
    ← Fintype.card_subtype, ← Fintype.card_prod]
  let e := ZMod.chineseRemainder hmn
  have he_fst (z : ZMod (m * n)) : Polynomial.aeval (e z).1 f = (e (Polynomial.aeval z f)).1 :=
    Polynomial.aeval_algHom_apply ((RingHom.fst _ _).comp e.toRingHom).toIntAlgHom z f
  have he_snd (z : ZMod (m * n)) : Polynomial.aeval (e z).2 f = (e (Polynomial.aeval z f)).2 :=
    Polynomial.aeval_algHom_apply ((RingHom.snd _ _).comp e.toRingHom).toIntAlgHom z f
  refine Fintype.card_congr ((e.toEquiv.subtypeEquiv fun z ↦ ?_).trans
    (Equiv.subtypeProdEquivProd (p := fun x ↦ Polynomial.aeval x f = 0)
      (q := fun y ↦ Polynomial.aeval y f = 0)))
  rw [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ← map_eq_zero_iff e e.injective, Prod.ext_iff]
  simp only [he_fst, he_snd, Prod.fst_zero, Prod.snd_zero]

/-- For `1 ≤ m`, `polyModRootCount f m` factors over `p ∈ m.primeFactors`. -/
theorem polyModRootCount_eq_prod_primeFactors {m : ℕ} (hm : 1 ≤ m) (f : Polynomial ℤ) :
    polyModRootCount f m = ∏ p ∈ m.primeFactors, polyModRootCount f (p ^ m.factorization p) :=
  ZMod.natCard_aeval_eq_zero_eq_prod_primeFactors (Nat.ne_of_gt hm) f

/-- For `1 ≤ m`, `polyModRootCount f m` equals the `finprod` over all primes `p`. -/
theorem polyModRootCount_eq_finprod_primes {m : ℕ} (hm : 1 ≤ m) (f : Polynomial ℤ) :
    polyModRootCount f m =
      ∏ᶠ (p : ℕ) (_ : p.Prime), polyModRootCount f (p ^ m.factorization p) := by
  rw [polyModRootCount_eq_prod_primeFactors hm f]
  symm
  refine finprod_cond_eq_prod_of_cond_iff _ fun {p} hp_ne ↦ ?_
  have hfac : m.factorization p ≠ 0 := fun h0 ↦ hp_ne (by rw [h0, pow_zero, polyModRootCount_one])
  have hmem : p ∈ m.primeFactors := by rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  exact ⟨fun _ ↦ hmem, Nat.prime_of_mem_primeFactors⟩

/-- Prime-power factorization product for `quadModRootCount` over `m.primeFactors`. -/
theorem quadModRootCount_eq_prod_primeFactors {m : ℕ} (hm : 1 ≤ m) (a b c : ℤ) :
    quadModRootCount a b c m =
      ∏ p ∈ m.primeFactors, quadModRootCount a b c (p ^ m.factorization p) :=
  polyModRootCount_eq_prod_primeFactors hm _

/-- Prime-power factorization product for `quadModRootCount` over all primes. -/
theorem quadModRootCount_eq_finprod_primes {m : ℕ} (hm : 1 ≤ m) (a b c : ℤ) :
    quadModRootCount a b c m =
      ∏ᶠ (p : ℕ) (_ : p.Prime), quadModRootCount a b c (p ^ m.factorization p) :=
  polyModRootCount_eq_finprod_primes hm _

/-- Prime-power factorization product for `sqModRootCount` over `m.primeFactors`. -/
theorem sqModRootCount_eq_prod_primeFactors {m : ℕ} (hm : 1 ≤ m) (a : ℤ) :
    sqModRootCount a m = ∏ p ∈ m.primeFactors, sqModRootCount a (p ^ m.factorization p) := by
  simp_rw [sqModRootCount_eq_polyModRootCount]
  exact polyModRootCount_eq_prod_primeFactors hm _

/-! ### Kronecker symbol at `2` and maximal square-discriminant level -/

/-- For `Δ ≡ 0` or `1 (mod 4)`, `TauCeti.kroneckerSym Δ 2` equals `1` if `Δ ≡ 1 (mod 8)`, `-1` if
`Δ ≡ 5 (mod 8)`, and `0` if `Δ ≡ 0 (mod 4)`. -/
theorem kroneckerSym_two_of_emod_four {Δ : ℤ} (hΔ : Δ % 4 = 0 ∨ Δ % 4 = 1) :
    TauCeti.kroneckerSym Δ 2 = if Δ % 8 = 1 then 1 else if Δ % 8 = 5 then -1 else 0 := by
  rw [TauCeti.kroneckerSym_two_right, ZMod.χ₈_int_eq_if_mod_eight]
  rcases hΔ with h0 | h1 <;> split_ifs <;> omega

private lemma discr_emod_four (a b c : ℤ) :
    (b ^ 2 - 4 * a * c) % 4 = 0 ∨ (b ^ 2 - 4 * a * c) % 4 = 1 := by
  rcases Int.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact .inl (by
      have : (k + k) ^ 2 - 4 * a * c = 4 * (k ^ 2 - a * c) := by ring
      omega)
  · exact .inr (by
      have : (2 * k + 1) ^ 2 - 4 * a * c = 4 * (k ^ 2 + k - a * c) + 1 := by ring
      omega)

/-- For a prime `p` and nonzero discriminant `Δ`, the largest `ℓ : ℕ` such that
`(p : ℤ) ^ (2 * ℓ) ∣ Δ` and `(Δ / (p : ℤ) ^ (2 * ℓ)) % 4 ∈ {0, 1}`. -/
noncomputable def quadDiscrLevel (p : ℕ) (Δ : ℤ) : ℕ :=
  sSup {ℓ : ℕ | (p : ℤ) ^ (2 * ℓ) ∣ Δ ∧ (Δ / (p : ℤ) ^ (2 * ℓ)) % 4 ∈ ({0, 1} : Set ℤ)}

/-- Definitional unfolding of `quadDiscrLevel`. -/
theorem quadDiscrLevel_def (p : ℕ) (Δ : ℤ) :
    quadDiscrLevel p Δ =
      sSup {ℓ : ℕ | (p : ℤ) ^ (2 * ℓ) ∣ Δ ∧
        (Δ / (p : ℤ) ^ (2 * ℓ)) % 4 ∈ ({0, 1} : Set ℤ)} := by rfl

private lemma le_half_factorization_of_sq_pow_dvd {p ℓ : ℕ} {Δ : ℤ} (hp : p.Prime) (hΔ : Δ ≠ 0)
    (hdvd : (p : ℤ) ^ (2 * ℓ) ∣ Δ) : ℓ ≤ Δ.natAbs.factorization p / 2 := by
  have hdvd_nat : p ^ (2 * ℓ) ∣ Δ.natAbs := by rw [← Int.natCast_dvd, Nat.cast_pow]; exact hdvd
  have hle := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hΔ)).mp hdvd_nat
  omega

/-- For prime `p` and nonzero `Δ` with `Δ % 4 = 0 ∨ Δ % 4 = 1`, `quadDiscrLevel p Δ` is the
greatest `ℓ : ℕ` satisfying `(p : ℤ) ^ (2 * ℓ) ∣ Δ` and `(Δ / (p : ℤ) ^ (2 * ℓ)) % 4 ∈ {0, 1}`. -/
theorem isGreatest_quadDiscrLevel {p : ℕ} (hp : p.Prime) {Δ : ℤ} (hΔ : Δ ≠ 0)
    (hΔ4 : Δ % 4 = 0 ∨ Δ % 4 = 1) :
    IsGreatest
      {ℓ : ℕ | (p : ℤ) ^ (2 * ℓ) ∣ Δ ∧ (Δ / (p : ℤ) ^ (2 * ℓ)) % 4 ∈ ({0, 1} : Set ℤ)}
      (quadDiscrLevel p Δ) := by
  set S := {ℓ : ℕ | (p : ℤ) ^ (2 * ℓ) ∣ Δ ∧ (Δ / (p : ℤ) ^ (2 * ℓ)) % 4 ∈ ({0, 1} : Set ℤ)}
  have h0 : 0 ∈ S := ⟨one_dvd Δ, by simpa [pow_zero] using hΔ4⟩
  have hbdd : BddAbove S :=
    ⟨Δ.natAbs.factorization p / 2, fun ℓ hℓ ↦ le_half_factorization_of_sq_pow_dvd hp hΔ hℓ.1⟩
  exact ⟨Nat.sSup_mem ⟨0, h0⟩ hbdd, fun ℓ hℓ ↦ le_csSup hbdd hℓ⟩

private lemma quadDiscrLevel_of_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {Δ : ℤ} (hΔ : Δ ≠ 0)
    (hΔ4 : Δ % 4 = 0 ∨ Δ % 4 = 1) :
    quadDiscrLevel p Δ = Δ.natAbs.factorization p / 2 := by
  set m := Δ.natAbs.factorization p / 2
  have hdvd : (p : ℤ) ^ (2 * m) ∣ Δ := by
    rw [← Nat.cast_pow, Int.natCast_dvd]
    exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hΔ)).mpr (by omega)
  obtain ⟨q, hq⟩ := hdvd
  obtain ⟨k, hk⟩ := ((Int.odd_natCast p).mpr (hp.odd_of_ne_two hp2)).pow (n := m)
  have hp4 : ((p : ℤ) ^ (2 * m)) % 4 = 1 := by
    have h1 : (p : ℤ) ^ (2 * m) = (2 * k + 1) ^ 2 := by rw [pow_mul', hk]
    have h2 : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega
  have hmod : Δ % 4 = q % 4 := by rw [hq, Int.mul_emod, hp4, one_mul, Int.emod_emod]
  refine (isGreatest_quadDiscrLevel hp hΔ hΔ4).unique
    ⟨⟨⟨q, hq⟩, ?_⟩, fun ℓ hℓ ↦ le_half_factorization_of_sq_pow_dvd hp hΔ hℓ.1⟩
  rw [hq, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))]
  rwa [← hmod]

private lemma quadDiscrLevel_two_of_emod_four_eq_one {Δ : ℤ} (hΔ1 : Δ % 4 = 1) :
    quadDiscrLevel 2 Δ = 0 := by
  refine (isGreatest_quadDiscrLevel Nat.prime_two (by omega) (.inr hΔ1)).unique
    ⟨by simp [hΔ1], fun ℓ hℓ ↦ ?_⟩
  by_contra hlt
  obtain ⟨t, rfl⟩ : ∃ t, ℓ = t + 1 := ⟨ℓ - 1, by omega⟩
  have h4Δ : (4 : ℤ) ∣ Δ := dvd_trans ⟨(2 : ℤ) ^ (2 * t), by ring⟩ hℓ.1
  omega

private lemma quadDiscrLevel_two_four_mul {v : ℕ} {u : ℤ} (hu : Odd u) :
    quadDiscrLevel 2 (4 * ((2 : ℤ) ^ v * u)) =
      if Even v ∧ u % 4 = 1 then v / 2 + 1 else v / 2 := by
  set Δ : ℤ := 4 * ((2 : ℤ) ^ v * u)
  have hu0 : u ≠ 0 := by rintro rfl; exact Int.not_odd_zero hu
  have hΔ0 : Δ ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero v (by norm_num)) hu0)
  have hΔ4 : Δ % 4 = 0 ∨ Δ % 4 = 1 := .inl (Int.emod_eq_zero_of_dvd ⟨(2 : ℤ) ^ v * u, rfl⟩)
  have hΔ_eq : Δ = (2 : ℤ) ^ (v + 2) * u := by dsimp [Δ]; ring
  have hv_fac : Δ.natAbs.factorization 2 = v + 2 := by
    have habs : Δ.natAbs = 2 ^ (v + 2) * u.natAbs := by
      rw [hΔ_eq, Int.natAbs_mul, Int.natAbs_pow]; rfl
    have hu_odd : ¬ 2 ∣ u.natAbs :=
      Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp (Int.natAbs_odd.mpr hu))
    rw [habs, Nat.factorization_mul (pow_ne_zero _ two_ne_zero) (Int.natAbs_ne_zero.mpr hu0),
      Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hu_odd, add_zero]
  have hmax : ∀ ℓ, (2 : ℤ) ^ (2 * ℓ) ∣ Δ → ℓ ≤ v / 2 + 1 := fun ℓ hℓ ↦ by
    have := le_half_factorization_of_sq_pow_dvd Nat.prime_two hΔ0 hℓ; omega
  have hv_mem : v / 2 ∈ {ℓ : ℕ | (2 : ℤ) ^ (2 * ℓ) ∣ Δ ∧
      (Δ / (2 : ℤ) ^ (2 * ℓ)) % 4 ∈ ({0, 1} : Set ℤ)} := by
    set r := v + 2 - 2 * (v / 2)
    have hsplit : Δ = (2 : ℤ) ^ (2 * (v / 2)) * ((2 : ℤ) ^ r * u) := by
      rw [hΔ_eq, ← mul_assoc, ← pow_add, show 2 * (v / 2) + r = v + 2 by omega]
    refine ⟨⟨(2 : ℤ) ^ r * u, hsplit⟩, ?_⟩
    rw [hsplit, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by norm_num))]
    obtain ⟨t, ht⟩ : ∃ t, r = t + 2 := ⟨r - 2, by omega⟩
    exact .inl (ht ▸ Int.emod_eq_zero_of_dvd ⟨(2 : ℤ) ^ t * u, by ring⟩)
  split_ifs with hcond
  · obtain ⟨⟨q, rfl⟩, hu4⟩ := hcond
    rw [show (q + q) / 2 = q by omega]
    refine (isGreatest_quadDiscrLevel Nat.prime_two hΔ0 hΔ4).unique
      ⟨?_, fun ℓ hℓ ↦ by have := hmax ℓ hℓ.1; omega⟩
    have hsplit : Δ = (2 : ℤ) ^ (2 * (q + 1)) * u := by rw [hΔ_eq]; ring
    refine ⟨⟨u, hsplit⟩, ?_⟩
    simp only [Nat.cast_ofNat]
    rw [hsplit, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by norm_num))]
    exact .inr hu4
  · refine (isGreatest_quadDiscrLevel Nat.prime_two hΔ0 hΔ4).unique ⟨hv_mem, fun ℓ hℓ ↦ ?_⟩
    have hle := hmax ℓ hℓ.1
    by_contra hgt
    have hℓ_eq : ℓ = v / 2 + 1 := by omega
    rw [hℓ_eq] at hℓ
    rcases Nat.even_or_odd v with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hu4_ne : u % 4 ≠ 1 := fun h1 ↦ hcond ⟨⟨q, rfl⟩, h1⟩
      have hsplit : Δ = (2 : ℤ) ^ (2 * ((q + q) / 2 + 1)) * u := by
        rw [hΔ_eq, show 2 * ((q + q) / 2 + 1) = q + q + 2 by omega]
      have hdiv : Δ / (2 : ℤ) ^ (2 * ((q + q) / 2 + 1)) = u := by
        rw [hsplit, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by norm_num))]
      have hmem4 : (Δ / ((2 : ℕ) : ℤ) ^ (2 * ((q + q) / 2 + 1))) % 4 ∈ ({0, 1} : Set ℤ) := hℓ.2
      simp only [Nat.cast_ofNat, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem4
      obtain ⟨t, rfl⟩ := hu
      rw [hdiv] at hmem4
      omega
    · have hsplit : Δ = (2 : ℤ) ^ (2 * ((2 * q + 1) / 2 + 1)) * (2 * u) := by
        rw [hΔ_eq, show 2 * ((2 * q + 1) / 2 + 1) = 2 * q + 2 by omega]; ring
      have hdiv : Δ / (2 : ℤ) ^ (2 * ((2 * q + 1) / 2 + 1)) = 2 * u := by
        rw [hsplit, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by norm_num))]
      have hmem4 :
          (Δ / ((2 : ℕ) : ℤ) ^ (2 * ((2 * q + 1) / 2 + 1))) % 4 ∈ ({0, 1} : Set ℤ) := hℓ.2
      simp only [Nat.cast_ofNat, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem4
      obtain ⟨t, rfl⟩ := hu
      rw [hdiv] at hmem4
      omega

/-! ### Prime-power square root counts -/

private lemma prime_pow_dvd_sq_iff {p : ℕ} (hp : p.Prime) (e n : ℕ) :
    p ^ e ∣ n ^ 2 ↔ p ^ ((e + 1) / 2) ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hn), hp.pow_dvd_iff_le_factorization hn,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    omega

private lemma sqModRootCount_zero_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sqModRootCount 0 (p ^ e) = p ^ (e / 2) := by
  have hpe : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  rw [sqModRootCount_eq_card_filter]
  set c := (e + 1) / 2
  set d := e / 2
  have hpe_eq : p ^ c * p ^ d = p ^ e := by rw [← pow_add, show c + d = e by omega]
  have hpc_pos : 0 < p ^ c := pow_pos hp.pos c
  symm
  rw [← Finset.card_range (p ^ d)]
  refine Finset.card_bij (fun k _ ↦ ((p ^ c * k : ℕ) : ZMod (p ^ e))) ?_ ?_ ?_
  · intro k _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Int.cast_zero, ← Nat.cast_pow,
      ZMod.natCast_eq_zero_iff]
    exact (prime_pow_dvd_sq_iff hp e (p ^ c * k)).mpr ⟨k, rfl⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have hk₁_lt : p ^ c * k₁ < p ^ e :=
      hpe_eq ▸ Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hk₁) hpc_pos
    have hk₂_lt : p ^ c * k₂ < p ^ e :=
      hpe_eq ▸ Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hk₂) hpc_pos
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hk₁_lt, ZMod.val_natCast_of_lt hk₂_lt] at hval
    exact Nat.eq_of_mul_eq_mul_left hpc_pos hval
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Int.cast_zero] at hz
    have hz_sq : ((z.val ^ 2 : ℕ) : ZMod (p ^ e)) = 0 := by
      rwa [Nat.cast_pow, ZMod.natCast_zmod_val]
    obtain ⟨k, hk⟩ := (prime_pow_dvd_sq_iff hp e z.val).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp hz_sq)
    have hk_lt : k < p ^ d :=
      (Nat.mul_lt_mul_left hpc_pos).mp (by rw [← hk, hpe_eq]; exact z.val_lt)
    exact ⟨k, Finset.mem_range.mpr hk_lt, by rw [← hk, ZMod.natCast_zmod_val]⟩

private lemma sqModRootCount_prime_pow_of_le_val {p e v : ℕ} (hp : p.Prime) {D : ℤ}
    (hD : (p : ℤ) ^ v ∣ D) (he : e ≤ v) :
    sqModRootCount D (p ^ e) = p ^ (e / 2) := by
  have hdvd : ((p ^ e : ℕ) : ℤ) ∣ D := by rw [Nat.cast_pow]; exact dvd_trans (pow_dvd_pow _ he) hD
  have hcast : (D : ZMod (p ^ e)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd D (p ^ e)).mpr hdvd
  rw [show sqModRootCount D (p ^ e) = sqModRootCount 0 (p ^ e) by simp [sqModRootCount, hcast],
    sqModRootCount_zero_prime_pow hp e]

private lemma sqModRootCount_prime_pow_of_odd_val_lt {p e v : ℕ} (hp : p.Prime) (hv : Odd v)
    (he : v < e) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) :
    sqModRootCount ((p : ℤ) ^ v * u) (p ^ e) = 0 := by
  have hpe : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  rw [sqModRootCount, Nat.card_eq_zero]
  refine .inl ⟨fun ⟨w, hw⟩ ↦ hu ?_⟩
  have hdvd_e : ((p ^ e : ℕ) : ℤ) ∣ (w.val : ℤ) ^ 2 - (p : ℤ) ^ v * u :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by simpa [ZMod.natCast_zmod_val] using hw.symm)
  rw [Nat.cast_pow] at hdvd_e
  have hdvd_v1 : (p : ℤ) ^ (v + 1) ∣ (w.val : ℤ) ^ 2 - (p : ℤ) ^ v * u :=
    dvd_trans (pow_dvd_pow (p : ℤ) (by omega : v + 1 ≤ e)) hdvd_e
  have hdvd_v : (p : ℤ) ^ v ∣ (w.val : ℤ) ^ 2 := by
    simpa using dvd_add (dvd_trans (pow_dvd_pow _ (Nat.le_succ v)) hdvd_v1) (dvd_mul_right _ u)
  obtain ⟨q, rfl⟩ := hv
  have hq1 : p ^ (q + 1) ∣ w.val := by
    have := (prime_pow_dvd_sq_iff hp (2 * q + 1) w.val).mp (by exact_mod_cast hdvd_v)
    rwa [show (2 * q + 1 + 1) / 2 = q + 1 by omega] at this
  obtain ⟨t, ht⟩ := hq1
  have hsq_v1 : (p : ℤ) ^ (2 * q + 2) ∣ (w.val : ℤ) ^ 2 := ⟨(t : ℤ) ^ 2, by push_cast [ht]; ring⟩
  obtain ⟨r, hr⟩ : (p : ℤ) ^ (2 * q + 2) ∣ (p : ℤ) ^ (2 * q + 1) * u := by
    simpa using dvd_sub hsq_v1 hdvd_v1
  have hp0 : (p : ℤ) ^ (2 * q + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  exact ⟨r, mul_left_cancel₀ hp0 (by linear_combination hr)⟩

private lemma sqModRootCount_prime_pow_mul {p : ℕ} (hp : p.Prime) (q d : ℕ) (u : ℤ) :
    sqModRootCount ((p : ℤ) ^ (2 * q) * u) (p ^ (2 * q + d)) =
      p ^ q * sqModRootCount u (p ^ d) := by
  have hp_pos : 0 < p := hp.pos
  have hpd : NeZero (p ^ d) := ⟨pow_ne_zero d hp.ne_zero⟩
  have hpe : NeZero (p ^ (2 * q + d)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hd_pos : 0 < p ^ d := pow_pos hp_pos d
  rw [sqModRootCount_eq_card_filter, sqModRootCount_eq_card_filter, ← Finset.card_range (p ^ q),
    ← Finset.card_product]
  symm
  refine Finset.card_bij
    (fun rs _ ↦ ((p ^ q * (p ^ d * rs.1 + rs.2.val) : ℕ) : ZMod (p ^ (2 * q + d)))) ?_ ?_ ?_
  · rintro ⟨r, s⟩ hrs
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and] at hrs ⊢
    obtain ⟨k, hk⟩ : ((p ^ d : ℕ) : ℤ) ∣ (s.val : ℤ) ^ 2 - u :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
        (by push_cast; rw [ZMod.natCast_zmod_val, hrs.2])
    rw [Nat.cast_pow] at hk
    have hdiff : ((p ^ (2 * q + d) : ℕ) : ℤ) ∣
        ((p ^ q * (p ^ d * r + s.val) : ℕ) : ℤ) ^ 2 - (p : ℤ) ^ (2 * q) * u := by
      rw [Nat.cast_pow]
      refine ⟨(p : ℤ) ^ d * (r : ℤ) ^ 2 + 2 * (r : ℤ) * (s.val : ℤ) + k, ?_⟩
      push_cast; rw [pow_add (p : ℤ) (2 * q) d]; linear_combination (p : ℤ) ^ (2 * q) * hk
    simpa only [Int.cast_pow, Int.cast_natCast] using
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (p ^ (2 * q + d))).mpr hdiff).symm
  · rintro ⟨r₁, s₁⟩ hrs₁ ⟨r₂, s₂⟩ hrs₂ heq
    change ((p ^ q * (p ^ d * r₁ + s₁.val) : ℕ) : ZMod (p ^ (2 * q + d))) =
      ((p ^ q * (p ^ d * r₂ + s₂.val) : ℕ) : ZMod (p ^ (2 * q + d))) at heq
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and] at hrs₁ hrs₂
    have hlt (r : ℕ) (hr : r < p ^ q) (s : ZMod (p ^ d)) :
        p ^ q * (p ^ d * r + s.val) < p ^ (2 * q + d) := by
      have : p ^ d * r + s.val < p ^ d * p ^ q := by nlinarith [s.val_lt]
      calc p ^ q * (p ^ d * r + s.val) < p ^ q * (p ^ d * p ^ q) :=
            Nat.mul_lt_mul_of_pos_left this (pow_pos hp_pos q)
        _ = p ^ (2 * q + d) := by rw [← pow_add, ← pow_add]; ring_nf
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt r₁ hrs₁.1 s₁),
      ZMod.val_natCast_of_lt (hlt r₂ hrs₂.1 s₂)] at hval
    have hlin := Nat.eq_of_mul_eq_mul_left (pow_pos hp_pos q) hval
    have hs_eq : s₁.val = s₂.val := by
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt s₁.val_lt, Nat.mod_eq_of_lt s₂.val_lt] using
        congrArg (· % p ^ d) hlin
    exact congrArg₂ Prod.mk (Nat.eq_of_mul_eq_mul_left hd_pos (by omega))
      (ZMod.val_injective _ hs_eq)
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hdvd_e : ((p ^ (2 * q + d) : ℕ) : ℤ) ∣ (w.val : ℤ) ^ 2 - (p : ℤ) ^ (2 * q) * u :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
        (by simpa [ZMod.natCast_zmod_val] using hw.symm)
    rw [Nat.cast_pow] at hdvd_e
    have hdvd_2q : (p : ℤ) ^ (2 * q) ∣ (w.val : ℤ) ^ 2 := by
      simpa using dvd_add (dvd_trans (pow_dvd_pow _ (by omega : 2 * q ≤ 2 * q + d)) hdvd_e)
        (dvd_mul_right ((p : ℤ) ^ (2 * q)) u)
    have hpq_dvd : p ^ q ∣ w.val := by
      have := (prime_pow_dvd_sq_iff hp (2 * q) w.val).mp (by exact_mod_cast hdvd_2q)
      rwa [show (2 * q + 1) / 2 = q by omega] at this
    obtain ⟨t, ht⟩ := hpq_dvd
    have ht_lt : t < p ^ (q + d) := (Nat.mul_lt_mul_left (pow_pos hp_pos q)).mp
      (by rw [← ht, ← pow_add, show q + (q + d) = 2 * q + d by omega]; exact w.val_lt)
    set r := t / p ^ d
    set s : ZMod (p ^ d) := (t : ZMod (p ^ d))
    have hr_lt : r < p ^ q := by
      rw [Nat.div_lt_iff_lt_mul hd_pos]; simpa [pow_add, mul_comm] using ht_lt
    have hs_sq : s ^ 2 = (u : ZMod (p ^ d)) := by
      obtain ⟨m, hm⟩ := hdvd_e
      have htu : ((p ^ d : ℕ) : ℤ) ∣ (t : ℤ) ^ 2 - u := by
        rw [Nat.cast_pow]
        refine ⟨m, mul_left_cancel₀ (pow_ne_zero (2 * q) (Nat.cast_ne_zero.mpr hp.ne_zero)) ?_⟩
        have hm' : (w.val : ℤ) ^ 2 - (p : ℤ) ^ (2 * q) * u =
            (p : ℤ) ^ (2 * q) * ((p : ℤ) ^ d * m) := by rw [← mul_assoc, ← pow_add]; exact hm
        have hw_sq : (w.val : ℤ) ^ 2 = (p : ℤ) ^ (2 * q) * (t : ℤ) ^ 2 := by push_cast [ht]; ring
        linear_combination hm' - hw_sq
      simpa [s] using ((ZMod.intCast_eq_intCast_iff_dvd_sub u ((t : ℤ) ^ 2) (p ^ d)).mpr htu).symm
    refine ⟨(r, s), by simp [hr_lt, hs_sq], ?_⟩
    rw [show p ^ d * r + s.val = t by rw [ZMod.val_natCast]; exact Nat.div_add_mod t (p ^ d),
      ← ht, ZMod.natCast_zmod_val]

/-! ### Dyadic unit square roots -/

private lemma sq_eq_one_mod_two_pow_three_add (k : ℕ) (x : ZMod (2 ^ (k + 3))) :
    x ^ 2 = 1 ↔ x = 1 ∨ x = -1 ∨ x = 1 + (2 ^ (k + 2) : ZMod (2 ^ (k + 3))) ∨
      x = -1 + (2 ^ (k + 2) : ZMod (2 ^ (k + 3))) := by
  have hzero : (2 : ZMod (2 ^ (k + 3))) * (2 ^ (k + 2) : ZMod (2 ^ (k + 3))) = 0 := by
    simpa [pow_succ'] using (ZMod.natCast_self (2 ^ (k + 3)))
  have hsq_half : ((2 ^ (k + 2) : ZMod (2 ^ (k + 3)))) ^ 2 = 0 := by
    calc ((2 ^ (k + 2) : ZMod (2 ^ (k + 3)))) ^ 2
        = 2 ^ (k + 1) * ((2 : ZMod (2 ^ (k + 3))) * (2 ^ (k + 2) : ZMod (2 ^ (k + 3)))) := by ring
      _ = 0 := by rw [hzero, mul_zero]
  constructor
  · intro hx
    have h4dvd : 4 ∣ 2 ^ (k + 3) := ⟨2 ^ (k + 1), by ring⟩
    set π := ZMod.castHom h4dvd (ZMod 4)
    have hπ : π x ^ 2 = 1 := by rw [← map_pow, hx, map_one]
    have h_one : ∀ y : ZMod (2 ^ (k + 3)), y ^ 2 = 1 → π y = 1 →
        y = 1 ∨ y = 1 + (2 ^ (k + 2) : ZMod (2 ^ (k + 3))) := by
      intro y hy hπy
      have hy_mod4 : ((y.val : ℕ) : ZMod 4) = 1 := by
        rwa [ZMod.castHom_apply, ZMod.cast_eq_val] at hπy
      obtain ⟨t, ht⟩ : (4 : ℤ) ∣ (y.val : ℤ) - 1 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (by push_cast; rw [hy_mod4, sub_self])
      have hdvd_sq : ((2 ^ (k + 3) : ℕ) : ℤ) ∣ (y.val : ℤ) ^ 2 - 1 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          (by push_cast; rw [ZMod.natCast_zmod_val, hy, sub_self])
      have hyt : (y.val : ℤ) ^ 2 - 1 = 8 * (t * (2 * t + 1)) := by
        rw [show (y.val : ℤ) = 4 * t + 1 by linarith]; ring
      rw [hyt, show ((2 ^ (k + 3) : ℕ) : ℤ) = 8 * (2 : ℤ) ^ k by push_cast; ring] at hdvd_sq
      have h2k := (mul_dvd_mul_iff_left (by norm_num : (8 : ℤ) ≠ 0)).mp hdvd_sq
      obtain ⟨m, hm⟩ := (IsCoprime.pow_left ⟨-t, 1, by ring⟩).dvd_of_dvd_mul_right h2k
      have hy_eq : (y.val : ℤ) = 1 + (2 : ℤ) ^ (k + 2) * m := by
        have : (4 : ℤ) * ((2 : ℤ) ^ k * m) = (2 : ℤ) ^ (k + 2) * m := by ring
        linarith
      have hy_cast : y = 1 + (2 ^ (k + 2) : ZMod (2 ^ (k + 3))) * (m : ZMod (2 ^ (k + 3))) := by
        simpa [ZMod.natCast_zmod_val] using congrArg (fun z : ℤ ↦ (z : ZMod (2 ^ (k + 3)))) hy_eq
      rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact .inl (by
          rw [hy_cast]; push_cast; linear_combination (r : ZMod (2 ^ (k + 3))) * hzero)
      · exact .inr (by
          rw [hy_cast]; push_cast; linear_combination (r : ZMod (2 ^ (k + 3))) * hzero)
    rcases (by decide : ∀ y : ZMod 4, y ^ 2 = 1 → y = 1 ∨ y = -1) (π x) hπ with h1 | hneg1
    · exact (h_one x hx h1).elim .inl (.inr ∘ .inr ∘ .inl)
    · rcases h_one (-x) (by rw [neg_sq, hx]) (by rw [map_neg, hneg1, neg_neg]) with h | h
      · exact .inr (.inl (neg_eq_iff_eq_neg.mp h))
      · exact .inr (.inr (.inr (by linear_combination -h - hzero)))
  · rintro (rfl | rfl | rfl | rfl)
    · ring
    · ring
    · linear_combination hzero + hsq_half
    · linear_combination -hzero + hsq_half

private lemma sqModRootCount_one_two_pow_three_add (k : ℕ) :
    sqModRootCount 1 (2 ^ (k + 3)) = 4 := by
  have hne : NeZero (2 ^ (k + 3)) := ⟨pow_ne_zero _ two_ne_zero⟩
  rw [sqModRootCount_eq_card_filter]
  set h : ZMod (2 ^ (k + 3)) := ((2 ^ (k + 2) : ℕ) : ZMod (2 ^ (k + 3)))
  have hh_ne : h ≠ 0 := fun h0 ↦ (pow_ne_zero (k + 2) two_ne_zero) (by
    have hlt : 2 ^ (k + 2) < 2 ^ (k + 3) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hval := congrArg ZMod.val h0
    rwa [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval)
  have h4dvd : 4 ∣ 2 ^ (k + 3) := ⟨2 ^ (k + 1), by ring⟩
  set π := ZMod.castHom h4dvd (ZMod 4)
  have hπh : π h = 0 := by
    rw [show h = ((2 ^ (k + 2) : ℕ) : ZMod (2 ^ (k + 3))) from rfl, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr ⟨2 ^ k, by ring⟩
  have h1_ne : (1 : ZMod 4) ≠ -1 := by decide
  have h01 : (1 : ZMod (2 ^ (k + 3))) ≠ -1 := fun e ↦ h1_ne (by simpa using congrArg π e)
  have h02 : (1 : ZMod (2 ^ (k + 3))) ≠ 1 + h := fun e ↦ hh_ne (by linear_combination -e)
  have h03 : (1 : ZMod (2 ^ (k + 3))) ≠ -1 + h :=
    fun e ↦ h1_ne (by simpa [hπh] using congrArg π e)
  have h12 : (-1 : ZMod (2 ^ (k + 3))) ≠ 1 + h := fun e ↦
    h1_ne (by simpa [hπh] using (congrArg π e).symm)
  have h13 : (-1 : ZMod (2 ^ (k + 3))) ≠ -1 + h := fun e ↦ hh_ne (by linear_combination -e)
  have h23 : (1 + h : ZMod (2 ^ (k + 3))) ≠ -1 + h := fun e ↦ h01 (by linear_combination e)
  have hset : ({z : ZMod (2 ^ (k + 3)) | z ^ 2 = ((1 : ℤ) : ZMod (2 ^ (k + 3)))} :
      Finset (ZMod (2 ^ (k + 3)))) = {1, -1, 1 + h, -1 + h} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Int.cast_one, Finset.mem_insert,
      Finset.mem_singleton, h, Nat.cast_pow, Nat.cast_ofNat]
    exact sq_eq_one_mod_two_pow_three_add k z
  rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · exact Finset.notMem_singleton.mpr h23
  · simp [h12, h13]
  · simp [h01, h02, h03]

private lemma sqModRootCount_odd_two_pow_three_add (k : ℕ) {u : ℤ} (hu : Odd u) :
    sqModRootCount u (2 ^ (k + 3)) = if u % 8 = 1 then 4 else 0 := by
  split_ifs with hu8
  · have hmod : u ≡ 1 [ZMOD 8] := by rw [Int.ModEq, hu8]; norm_num
    obtain ⟨v, hv⟩ := ZMod.exists_unit_sq_mul_intCast_eq_of_modEq_eight (k + 2) odd_one hmod
    simp only [Int.cast_one, one_mul] at hv
    rw [← sqModRootCount_one_two_pow_three_add k, sqModRootCount, sqModRootCount]
    refine Nat.card_congr ((Units.mulRight v⁻¹).subtypeEquiv fun x ↦ ?_)
    simp only [Units.mulRight_apply, Int.cast_one, ← hv]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [mul_pow, hx, ← mul_pow, Units.mul_inv, one_pow]
    · calc x ^ 2 = x ^ 2 * (↑v⁻¹ * (v : ZMod (2 ^ (k + 3)))) ^ 2 := by
            rw [Units.inv_mul, one_pow, mul_one]
        _ = (x * ↑v⁻¹) ^ 2 * (v : ZMod (2 ^ (k + 3))) ^ 2 := by ring
        _ = (v : ZMod (2 ^ (k + 3))) ^ 2 := by rw [hx, one_mul]
  · obtain ⟨t, rfl⟩ := hu
    have h8dvd : 8 ∣ 2 ^ (k + 3) := ⟨2 ^ k, by ring⟩
    set r := (2 * t + 1) % (8 : ℤ)
    have hr_cases : r = 3 ∨ r = 5 ∨ r = 7 := by omega
    have hno8 : ∀ y : ZMod 8, y ^ 2 ≠ ((2 * t + 1 : ℤ) : ZMod 8) := fun y ↦ by
      rw [← ZMod.intCast_mod (2 * t + 1) 8]
      change y ^ 2 ≠ (r : ZMod 8)
      rcases hr_cases with h | h | h <;> rw [h] <;> revert y <;> decide
    rw [sqModRootCount_eq_polyModRootCount, polyModRootCount]
    refine ZMod.natCard_aeval_eq_zero_eq_zero_of_dvd h8dvd fun y ↦ ?_
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_intCast]
    exact sub_ne_zero.mpr (hno8 y)

private lemma sqModRootCount_odd_two {u : ℤ} (hu : Odd u) : sqModRootCount u 2 = 1 := by
  obtain ⟨t, rfl⟩ := hu
  have ht1 : (2 * t + 1) % ((2 : ℕ) : ℤ) = 1 := by omega
  have hu2 : ((2 * t + 1 : ℤ) : ZMod 2) = 1 := by
    rw [← ZMod.intCast_mod (2 * t + 1) 2, ht1, Int.cast_one]
  rw [sqModRootCount_eq_card_filter, hu2]; decide

private lemma sqModRootCount_odd_four {u : ℤ} (hu : Odd u) :
    sqModRootCount u 4 = if u % 4 = 1 then 2 else 0 := by
  obtain ⟨t, rfl⟩ := hu
  set r := (2 * t + 1) % (4 : ℤ)
  have hr : r = 1 ∨ r = 3 := by omega
  rw [sqModRootCount_eq_card_filter, ← ZMod.intCast_mod (2 * t + 1) 4]
  change #{z : ZMod 4 | z ^ 2 = (r : ZMod 4)} = if r = 1 then 2 else 0
  rcases hr with h | h <;> rw [h] <;> decide

/-! ### Completing the square and dyadic odd-middle roots -/

private lemma isUnit_intCast_prime_pow {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 1 ≤ e) {a : ℤ}
    (hpa : ¬ (p : ℤ) ∣ a) : IsUnit (a : ZMod (p ^ e)) := by
  have : Fact p.Prime := ⟨hp⟩
  rwa [ZMod.isUnit_prime_pow_iff_castHom_ne_zero p e he, map_intCast, Ne,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma quadModRootCount_eq_sqModRootCount_of_isUnit {a b c u v w D : ℤ} {m : ℕ}
    (hu : IsUnit (u : ZMod m)) (hw : IsUnit (w : ZMod m))
    (hid : ∀ z : ZMod m, ((u : ZMod m) * z + (v : ZMod m)) ^ 2 - (D : ZMod m) =
      (w : ZMod m) * ((a : ZMod m) * z ^ 2 + (b : ZMod m) * z + (c : ZMod m))) :
    quadModRootCount a b c m = sqModRootCount D m := by
  let φ : ZMod m ≃ ZMod m := (Units.mulLeft hu.unit).trans (Equiv.addRight (v : ZMod m))
  rw [quadModRootCount_eq_natCard, sqModRootCount]
  refine Nat.card_congr (φ.subtypeEquiv fun z ↦ ?_)
  have hφ : φ z = (u : ZMod m) * z + (v : ZMod m) := by
    simp [φ, Units.mulLeft_apply, IsUnit.unit_spec]
  rw [hφ, ← sub_eq_zero (a := (_ ^ 2)), hid z, hw.mul_right_eq_zero]

private lemma quadModRootCount_odd_prime_eq_sqModRootCount {a b c : ℤ} {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hpa : ¬ (p : ℤ) ∣ a) (e : ℕ) :
    quadModRootCount a b c (p ^ e) = sqModRootCount (b ^ 2 - 4 * a * c) (p ^ e) := by
  rcases eq_or_ne e 0 with rfl | he0
  · simp
  have he : 1 ≤ e := Nat.pos_of_ne_zero he0
  have h2_ndvd : ¬ (p : ℤ) ∣ 2 := fun h ↦
    hp2 (Nat.le_antisymm (by exact_mod_cast Int.le_of_dvd (by norm_num) h) hp.two_le)
  have h2pa : ¬ (p : ℤ) ∣ 2 * a := fun h ↦
    ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h).elim h2_ndvd hpa
  have hu : IsUnit ((2 * a : ℤ) : ZMod (p ^ e)) := isUnit_intCast_prime_pow hp he h2pa
  have h4a : IsUnit ((4 * a : ℤ) : ZMod (p ^ e)) := by
    convert (isUnit_intCast_prime_pow hp he h2_ndvd).mul hu using 1; push_cast; ring
  exact quadModRootCount_eq_sqModRootCount_of_isUnit (v := b) hu h4a fun z ↦ by push_cast; ring

private lemma quadModRootCount_two_pow_even_middle_eq_sqModRootCount {a b₁ c : ℤ}
    (h2a : ¬ (2 : ℤ) ∣ a) (e : ℕ) :
    quadModRootCount a (2 * b₁) c (2 ^ e) = sqModRootCount (b₁ ^ 2 - a * c) (2 ^ e) := by
  rcases eq_or_ne e 0 with rfl | he0
  · simp
  have ha := isUnit_intCast_prime_pow Nat.prime_two (Nat.pos_of_ne_zero he0) h2a
  exact quadModRootCount_eq_sqModRootCount_of_isUnit (v := b₁) ha ha fun z ↦ by push_cast; ring

private lemma quadModRootCount_two_pow_odd_middle {a b c : ℤ} (h2a : ¬ (2 : ℤ) ∣ a)
    (h2b : ¬ (2 : ℤ) ∣ b) {e : ℕ} (he : 1 ≤ e) :
    quadModRootCount a b c (2 ^ e) = if (2 : ℤ) ∣ c then 2 else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hne : NeZero (2 ^ (k + 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  have hnontriv : Nontrivial (ZMod (2 ^ (k + 1))) :=
    ZMod.nontrivial_iff.mpr (Nat.one_lt_two_pow k.succ_ne_zero).ne'
  split_ifs with h2c
  · obtain ⟨c₁, rfl⟩ := h2c
    have ha : IsUnit (a : ZMod (2 ^ (k + 1))) := isUnit_intCast_prime_pow Nat.prime_two he h2a
    have hb : IsUnit (b : ZMod (2 ^ (k + 1))) := isUnit_intCast_prime_pow Nat.prime_two he h2b
    obtain ⟨s, hs⟩ := (ZMod.two_mul_sq_add_bijective (k := k) (c := (a : ZMod (2 ^ (k + 1)))) hb).2
      (-(c₁ : ZMod (2 ^ (k + 1))))
    set z₀ : ZMod (2 ^ (k + 1)) := 2 * s
    have hz₀ : (a : ZMod (2 ^ (k + 1))) * z₀ ^ 2 + (b : ZMod (2 ^ (k + 1))) * z₀ +
        ((2 * c₁ : ℤ) : ZMod (2 ^ (k + 1))) = 0 := by
      dsimp only [z₀]; push_cast; linear_combination 2 * hs
    set u : ZMod (2 ^ (k + 1)) := 2 * ((a : ZMod (2 ^ (k + 1))) * z₀) + (b : ZMod (2 ^ (k + 1)))
    have hu : IsUnit u := ZMod.isUnit_two_mul_add hb
    set z₁ : ZMod (2 ^ (k + 1)) := z₀ - (↑ha.unit⁻¹ : ZMod (2 ^ (k + 1))) * u
    have hdiff_unit : IsUnit (z₀ - z₁) :=
      (show z₀ - z₁ = (↑ha.unit⁻¹ : ZMod (2 ^ (k + 1))) * u by dsimp [z₁]; ring) ▸
        ha.unit⁻¹.isUnit.mul hu
    have hz₀₁_ne : z₀ ≠ z₁ := fun h ↦ not_isUnit_zero (sub_eq_zero.mpr h ▸ hdiff_unit)
    have ha_z₁ : (a : ZMod (2 ^ (k + 1))) * z₁ =
        -((a : ZMod (2 ^ (k + 1))) * z₀ + (b : ZMod (2 ^ (k + 1)))) := by
      calc (a : ZMod (2 ^ (k + 1))) * z₁
          = (a : ZMod (2 ^ (k + 1))) * z₀ - ((a : ZMod (2 ^ (k + 1))) * ↑ha.unit⁻¹) * u := by
              dsimp [z₁]; ring
        _ = -((a : ZMod (2 ^ (k + 1))) * z₀ + (b : ZMod (2 ^ (k + 1)))) := by
              rw [ha.mul_val_inv, one_mul]; dsimp [u]; ring
    have hfac (z : ZMod (2 ^ (k + 1))) :
        (a : ZMod (2 ^ (k + 1))) * z ^ 2 + (b : ZMod (2 ^ (k + 1))) * z +
          ((2 * c₁ : ℤ) : ZMod (2 ^ (k + 1))) =
        (a : ZMod (2 ^ (k + 1))) * ((z - z₀) * (z - z₁)) := by
      linear_combination hz₀ + (z - z₀) * ha_z₁
    have hset : ({z : ZMod (2 ^ (k + 1)) |
        (a : ZMod (2 ^ (k + 1))) * z ^ 2 + (b : ZMod (2 ^ (k + 1))) * z +
          ((2 * c₁ : ℤ) : ZMod (2 ^ (k + 1))) = 0} : Finset (ZMod (2 ^ (k + 1)))) = {z₀, z₁} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfac z, ha.mul_right_eq_zero,
        Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hmul ↦ ?_, by rintro (rfl | rfl) <;> ring⟩
      rcases ZMod.eq_two_mul_or_eq_two_mul_add_one (z - z₀) with ⟨t₀, ht₀⟩ | ⟨t₀, ht₀⟩
      · rcases ZMod.eq_two_mul_or_eq_two_mul_add_one (z - z₁) with ⟨t₁, ht₁⟩ | ⟨t₁, ht₁⟩
        · exact False.elim (ZMod.not_isUnit_two_mul (t₁ - t₀)
            ((show z₀ - z₁ = 2 * (t₁ - t₀) by linear_combination ht₁ - ht₀) ▸ hdiff_unit))
        · exact .inl (sub_eq_zero.mp
            ((ht₁ ▸ ZMod.isUnit_two_mul_add isUnit_one).mul_left_eq_zero.mp hmul))
      · exact .inr (sub_eq_zero.mp
          ((ht₀ ▸ ZMod.isUnit_two_mul_add isUnit_one).mul_right_eq_zero.mp hmul))
    rw [quadModRootCount_eq_card_filter, hset, Finset.card_pair hz₀₁_ne]
  · have h2dvd : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 k.succ_ne_zero
    have hcast2 : ∀ x : ℤ, ¬ (2 : ℤ) ∣ x → (x : ZMod 2) = 1 := fun x hx ↦ by
      have hx1 : x % ((2 : ℕ) : ℤ) = 1 := by omega
      rw [← ZMod.intCast_mod x 2, hx1, Int.cast_one]
    have hno2 : ∀ y : ZMod 2, (1 : ZMod 2) * y ^ 2 + 1 * y + 1 ≠ 0 := by decide
    rw [quadModRootCount, polyModRootCount]
    refine ZMod.natCard_aeval_eq_zero_eq_zero_of_dvd h2dvd fun y ↦ ?_
    rw [map_add, map_add, map_mul, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_C,
      Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast, eq_intCast, eq_intCast,
      hcast2 a h2a, hcast2 b h2b, hcast2 c h2c]
    exact hno2 y

/-! ### Prime-power evaluation of quadratic congruences -/

/-- When `b ^ 2 - 4 * a * c = 0` and the prime `p` does not divide `a`, the congruence
`a * z ^ 2 + b * z + c = 0` has `p ^ (e / 2)` solutions modulo `p ^ e` for every `e : ℕ`. -/
theorem quadModRootCount_of_discr_eq_zero {a b c : ℤ} {p e : ℕ} (hp : p.Prime)
    (hpa : ¬ (p : ℤ) ∣ a) (hΔ : b ^ 2 - 4 * a * c = 0) :
    quadModRootCount a b c (p ^ e) = p ^ (e / 2) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · obtain ⟨b₁, hb₁⟩ := Int.even_pow.mp (⟨2 * a * c, by linarith⟩ : Even (b ^ 2)) |>.1
    have hb2 : b = 2 * b₁ := by omega
    have hbac : b₁ ^ 2 - a * c = 0 := by
      rw [hb2] at hΔ
      have h4 : 4 * (b₁ ^ 2 - a * c) = 0 := by linear_combination hΔ
      omega
    rw [hb2, quadModRootCount_two_pow_even_middle_eq_sqModRootCount hpa e, hbac,
      sqModRootCount_zero_prime_pow Nat.prime_two e]
  · rw [quadModRootCount_odd_prime_eq_sqModRootCount hp hp2 hpa e, hΔ,
      sqModRootCount_zero_prime_pow hp e]

/-- Remainder-form specialization of `quadModRootCount_of_discr_eq_zero`: writing `e = 2 * k + r`
with `r = 0 ∨ r = 1`, when `b ^ 2 - 4 * a * c = 0` and `p ∤ a`, the congruence
`a * z ^ 2 + b * z + c = 0` has `p ^ k` solutions modulo `p ^ e`. -/
theorem quadModRootCount_of_discr_eq_zero_add {a b c : ℤ} {p e k r : ℕ} (hp : p.Prime)
    (hpa : ¬ (p : ℤ) ∣ a) (hΔ : b ^ 2 - 4 * a * c = 0) (hekr : e = 2 * k + r)
    (hr : r = 0 ∨ r = 1) :
    quadModRootCount a b c (p ^ e) = p ^ k := by
  rw [quadModRootCount_of_discr_eq_zero hp hpa hΔ]; congr 1; rcases hr with rfl | rfl <;> omega

private lemma quadModRootCount_odd_prime_pow_of_discr_ne_zero {a b c : ℤ} {p e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpa : ¬ (p : ℤ) ∣ a) (hΔ : b ^ 2 - 4 * a * c ≠ 0) :
    let ℓ := quadDiscrLevel p (b ^ 2 - 4 * a * c)
    let Δ₀ := (b ^ 2 - 4 * a * c) / (p : ℤ) ^ (2 * ℓ)
    quadModRootCount a b c (p ^ e) =
      if e ≤ 2 * ℓ then p ^ (e / 2)
      else if TauCeti.kroneckerSym Δ₀ p = 1 then 2 * p ^ ℓ
      else if TauCeti.kroneckerSym Δ₀ p = -1 then 0
      else if e = 2 * ℓ + 1 then p ^ ℓ else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  rw [quadModRootCount_odd_prime_eq_sqModRootCount hp hp2 hpa e]
  set Δ := b ^ 2 - 4 * a * c
  rw [quadDiscrLevel_of_ne_two hp hp2 hΔ (discr_emod_four a b c)]
  set v := Δ.natAbs.factorization p
  have hv_dvd : (p : ℤ) ^ v ∣ Δ := by
    rw [← Nat.cast_pow, Int.natCast_dvd]; exact Nat.ordProj_dvd Δ.natAbs p
  obtain ⟨u, hu_eq⟩ := hv_dvd
  have hpu : ¬ (p : ℤ) ∣ u := fun ⟨t, ht⟩ ↦ by
    have h2 : p ^ (v + 1) ∣ Δ.natAbs := by
      rw [← Int.natCast_dvd, Nat.cast_pow]; exact ⟨t, by rw [hu_eq, ht]; ring⟩
    have := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hΔ)).mp h2
    omega
  rcases Nat.even_or_odd v with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hv2q : v = 2 * q := by omega
    rw [show v / 2 = q by omega]
    have hΔ₀_eq : Δ / (p : ℤ) ^ (2 * q) = u := by
      rw [hu_eq, hv2q, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))]
    rw [hΔ₀_eq]
    have hunit_sq {d : ℕ} (hd : d ≠ 0) :
        (sqModRootCount u (p ^ d) : ℤ) = TauCeti.kroneckerSym u p + 1 := by
      rw [TauCeti.kroneckerSym_eq_legendreSym u p hp2]
      exact TauCeti.ZMod.natCard_sqrts_prime_pow_eq_legendreSym_add_one hp2 hd
        (by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd])
    split_ifs with he_le hkr1 hkr_neg1
    · exact sqModRootCount_prime_pow_of_le_val hp ⟨u, by rw [hu_eq, hv2q]⟩ he_le
    · obtain ⟨d, hd0, rfl⟩ : ∃ d, d ≠ 0 ∧ e = 2 * q + d := ⟨e - 2 * q, by omega, by omega⟩
      have hcnt := hunit_sq hd0; rw [hkr1] at hcnt
      rw [hu_eq, hv2q, sqModRootCount_prime_pow_mul hp q d u,
        show sqModRootCount u (p ^ d) = 2 by omega, mul_comm]
    · obtain ⟨d, hd0, rfl⟩ : ∃ d, d ≠ 0 ∧ e = 2 * q + d := ⟨e - 2 * q, by omega, by omega⟩
      have hcnt := hunit_sq hd0; rw [hkr_neg1] at hcnt
      rw [hu_eq, hv2q, sqModRootCount_prime_pow_mul hp q d u,
        show sqModRootCount u (p ^ d) = 0 by omega, mul_zero]
    all_goals
      exfalso
      rcases TauCeti.kroneckerSym_trichotomy u p with h0 | h1 | hneg1
      · have hcop : Nat.Coprime u.natAbs p :=
          (hp.coprime_iff_not_dvd.mpr fun hd ↦ hpu (Int.natCast_dvd.mpr hd)).symm
        exact TauCeti.kroneckerSym_eq_zero_iff.mp h0
          (by rwa [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast])
      · exact hkr1 h1
      · exact hkr_neg1 hneg1
  · rw [show v / 2 = q by omega]
    have hΔ₀_eq : Δ / (p : ℤ) ^ (2 * q) = (p : ℤ) * u := by
      rw [show Δ = (p : ℤ) ^ (2 * q) * ((p : ℤ) * u) by rw [hu_eq, hq]; ring,
        Int.mul_ediv_cancel_left _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))]
    have hkr0 : TauCeti.kroneckerSym (Δ / (p : ℤ) ^ (2 * q)) p = 0 := by
      rw [hΔ₀_eq, TauCeti.kroneckerSym_eq_zero_iff]
      intro hgcd1
      have hdvd_gcd : p ∣ ((p : ℤ) * u).gcd (p : ℤ) :=
        Nat.dvd_gcd (by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_right p _) (by simp)
      rw [hgcd1] at hdvd_gcd
      exact hp.not_dvd_one hdvd_gcd
    rw [hkr0]
    split_ifs with he_le h1 hneg1 he_eq
    · exact sqModRootCount_prime_pow_of_le_val hp ⟨u, hu_eq⟩ (by omega)
    · norm_num at h1
    · norm_num at hneg1
    · rw [he_eq, sqModRootCount_prime_pow_of_le_val hp ⟨u, hu_eq⟩ (by omega)]; congr 1; omega
    · rw [hu_eq, hq]; exact sqModRootCount_prime_pow_of_odd_val_lt hp ⟨q, rfl⟩ (by omega) hpu

private lemma quadModRootCount_two_pow_of_discr_ne_zero {a b c : ℤ} {e : ℕ}
    (h2a : ¬ (2 : ℤ) ∣ a) (hΔ : b ^ 2 - 4 * a * c ≠ 0) :
    let ℓ := quadDiscrLevel 2 (b ^ 2 - 4 * a * c)
    let Δ₀ := (b ^ 2 - 4 * a * c) / (2 : ℤ) ^ (2 * ℓ)
    quadModRootCount a b c (2 ^ e) =
      if e ≤ 2 * ℓ then 2 ^ (e / 2)
      else if TauCeti.kroneckerSym Δ₀ 2 = 1 then 2 * 2 ^ ℓ
      else if TauCeti.kroneckerSym Δ₀ 2 = -1 then 0
      else if e = 2 * ℓ + 1 then 2 ^ ℓ else 0 := by
  dsimp only
  set Δ := b ^ 2 - 4 * a * c
  rcases Int.even_or_odd b with ⟨b₁, hb₁⟩ | ⟨b₁, hb₁⟩
  · have hb_eq : b = 2 * b₁ := by omega
    rw [hb_eq, quadModRootCount_two_pow_even_middle_eq_sqModRootCount h2a e]
    set D := b₁ ^ 2 - a * c
    have hΔ_4D : Δ = 4 * D := by dsimp [Δ, D]; rw [hb_eq]; ring
    have hD0 : D ≠ 0 := fun h ↦ hΔ (by rw [hΔ_4D, h, mul_zero])
    set v := D.natAbs.factorization 2
    have hv_dvd : ((2 : ℕ) : ℤ) ^ v ∣ D := by
      rw [← Nat.cast_pow, Int.natCast_dvd]; exact Nat.ordProj_dvd D.natAbs 2
    obtain ⟨u, hu_eq⟩ := hv_dvd
    have hu_eq2 : D = (2 : ℤ) ^ v * u := by simpa using hu_eq
    have hu_odd : Odd u := by
      rw [Int.odd_iff]
      by_contra h_even
      obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero (by omega : u % 2 = 0)
      have h2 : 2 ^ (v + 1) ∣ D.natAbs := by
        rw [← Int.natCast_dvd, Nat.cast_pow]; exact ⟨t, by rw [hu_eq2, ht]; ring⟩
      have := (Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hD0)).mp h2
      omega
    have hℓ_if : quadDiscrLevel 2 Δ = if Even v ∧ u % 4 = 1 then v / 2 + 1 else v / 2 := by
      rw [hΔ_4D, hu_eq2]; exact quadDiscrLevel_two_four_mul hu_odd
    rcases Nat.even_or_odd v with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hv2q : v = 2 * q := by omega
      obtain ⟨t, ht⟩ := id hu_odd
      rcases (by omega : u % 4 = 1 ∨ u % 4 = 3) with hu4 | hu4
      · have hℓ : quadDiscrLevel 2 Δ = q + 1 := by
          rw [hℓ_if, ite_eq_left_iff.mpr fun hc ↦ absurd ⟨⟨q, hq⟩, hu4⟩ hc]; omega
        rw [hℓ]
        have hΔ₀_eq : Δ / (2 : ℤ) ^ (2 * (q + 1)) = u := by
          rw [show Δ = (2 : ℤ) ^ (2 * (q + 1)) * u by rw [hΔ_4D, hu_eq2, hv2q]; ring,
            Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by norm_num))]
        by_cases he_le : e ≤ 2 * (q + 1)
        · rw [ite_eq_left_iff.mpr fun hc ↦ absurd he_le hc]
          rcases le_or_gt e (2 * q) with he_2q | he_gt
          · exact sqModRootCount_prime_pow_of_le_val Nat.prime_two ⟨u, by rw [hu_eq, hv2q]⟩ he_2q
          · rcases (by omega : e = 2 * q + 1 ∨ e = 2 * q + 2) with rfl | rfl
            · rw [hu_eq, hv2q, sqModRootCount_prime_pow_mul Nat.prime_two q 1 u, pow_one,
                sqModRootCount_odd_two hu_odd, mul_one]; congr 1; omega
            · rw [hu_eq, hv2q, sqModRootCount_prime_pow_mul Nat.prime_two q 2 u,
                show 2 ^ 2 = 4 from rfl, sqModRootCount_odd_four hu_odd,
                ite_eq_left_iff.mpr fun hc ↦ absurd hu4 hc,
                show (2 * q + 2) / 2 = q + 1 by omega, pow_succ]
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc he_le, hΔ₀_eq,
            kroneckerSym_two_of_emod_four (.inr hu4)]
          obtain ⟨k, rfl⟩ : ∃ k, e = 2 * q + (k + 3) := ⟨e - (2 * q + 3), by omega⟩
          rw [hu_eq, hv2q, sqModRootCount_prime_pow_mul Nat.prime_two q (k + 3) u,
            sqModRootCount_odd_two_pow_three_add k hu_odd]
          rcases (by omega : u % 8 = 1 ∨ u % 8 = 5) with hu8 | hu8 <;> simp [hu8]; ring
      · have hℓ : quadDiscrLevel 2 Δ = q := by
          rw [hℓ_if, ite_eq_right_iff.mpr fun hc ↦ by omega]; omega
        rw [hℓ]
        have hΔ₀_eq : Δ / (2 : ℤ) ^ (2 * q) = 4 * u := by
          rw [show Δ = (2 : ℤ) ^ (2 * q) * (4 * u) by rw [hΔ_4D, hu_eq2, hv2q]; ring,
            Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by norm_num))]
        have hkr0 : TauCeti.kroneckerSym (Δ / (2 : ℤ) ^ (2 * q)) 2 = 0 := by
          rw [hΔ₀_eq, kroneckerSym_two_of_emod_four (.inl (Int.emod_eq_zero_of_dvd ⟨u, rfl⟩))]
          omega
        rw [hkr0]
        split_ifs with he_le h1 hneg1 he_eq
        · exact sqModRootCount_prime_pow_of_le_val Nat.prime_two ⟨u, by rw [hu_eq, hv2q]⟩ he_le
        · norm_num at h1
        · norm_num at hneg1
        · rw [he_eq, hu_eq, hv2q, sqModRootCount_prime_pow_mul Nat.prime_two q 1 u, pow_one,
            sqModRootCount_odd_two hu_odd, mul_one]
        · obtain ⟨d, hd2, rfl⟩ : ∃ d, 2 ≤ d ∧ e = 2 * q + d := ⟨e - 2 * q, by omega, by omega⟩
          rw [hu_eq, hv2q, sqModRootCount_prime_pow_mul Nat.prime_two q d u]
          have h4dvd : 4 ∣ 2 ^ d := by
            obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩; exact ⟨2 ^ m, by ring⟩
          have hno4 : ∀ y : ZMod 4, y ^ 2 ≠ (u : ZMod 4) := fun y ↦ by
            rw [← ZMod.intCast_mod u 4]
            change y ^ 2 ≠ ((u % (4 : ℤ) : ℤ) : ZMod 4)
            rw [hu4]; revert y; decide
          have hcnt0 : sqModRootCount u (2 ^ d) = 0 := by
            rw [sqModRootCount_eq_polyModRootCount, polyModRootCount]
            refine ZMod.natCard_aeval_eq_zero_eq_zero_of_dvd h4dvd fun y ↦ ?_
            rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_intCast]
            exact sub_ne_zero.mpr (hno4 y)
          rw [hcnt0, mul_zero]
    · have hℓ : quadDiscrLevel 2 Δ = q := by
        rw [hℓ_if, ite_eq_right_iff.mpr fun hc ↦ absurd hc.1 (Nat.not_even_iff_odd.mpr ⟨q, hq⟩)]
        omega
      rw [hℓ]
      have hΔ₀_eq : Δ / (2 : ℤ) ^ (2 * q) = 8 * u := by
        rw [show Δ = (2 : ℤ) ^ (2 * q) * (8 * u) by rw [hΔ_4D, hu_eq2, hq]; ring,
          Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by norm_num))]
      have hkr0 : TauCeti.kroneckerSym (Δ / (2 : ℤ) ^ (2 * q)) 2 = 0 := by
        rw [hΔ₀_eq,
          kroneckerSym_two_of_emod_four (.inl (Int.emod_eq_zero_of_dvd ⟨2 * u, by ring⟩))]
        omega
      rw [hkr0]
      split_ifs with he_le h1 hneg1 he_eq
      · exact sqModRootCount_prime_pow_of_le_val Nat.prime_two ⟨u, hu_eq⟩ (by omega)
      · norm_num at h1
      · norm_num at hneg1
      · rw [he_eq, sqModRootCount_prime_pow_of_le_val Nat.prime_two ⟨u, hu_eq⟩ (by omega)]
        congr 1; omega
      · rw [hu_eq, hq]
        exact sqModRootCount_prime_pow_of_odd_val_lt Nat.prime_two ⟨q, rfl⟩ (by omega)
          (fun h2u ↦ Int.not_even_iff_odd.mpr hu_odd (even_iff_two_dvd.mpr h2u))
  · have hΔ1 : Δ % 4 = 1 := by
      have : Δ = 4 * (b₁ ^ 2 + b₁ - a * c) + 1 := by dsimp [Δ]; rw [hb₁]; ring
      omega
    rw [quadDiscrLevel_two_of_emod_four_eq_one hΔ1]
    simp only [mul_zero, pow_zero, Int.ediv_one, mul_one]
    rcases eq_or_ne e 0 with rfl | he0
    · simp
    · have h2b : ¬ (2 : ℤ) ∣ b := by rw [hb₁]; omega
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega : ¬ e ≤ 0),
        quadModRootCount_two_pow_odd_middle h2a h2b (Nat.pos_of_ne_zero he0),
        kroneckerSym_two_of_emod_four (.inr hΔ1)]
      have hb_sq : b ^ 2 % 8 = 1 := by
        rcases Int.even_or_odd b₁ with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · have : b ^ 2 = 8 * (2 * t ^ 2 + t) + 1 := by rw [hb₁]; ring
          omega
        · have : b ^ 2 = 8 * (2 * t ^ 2 + 3 * t + 1) + 1 := by rw [hb₁]; ring
          omega
      by_cases h2c : (2 : ℤ) ∣ c
      · obtain ⟨c₁, rfl⟩ := h2c
        have hac : (4 * a * (2 * c₁)) % 8 = 0 :=
          Int.emod_eq_zero_of_dvd ⟨a * c₁, by ring⟩
        have hΔ8 : Δ % 8 = 1 := by dsimp [Δ]; omega
        simp [hΔ8]
      · obtain ⟨a₁, ha₁⟩ := Int.odd_iff.mpr (by omega : a % 2 = 1)
        obtain ⟨c₁, hc₁⟩ := Int.odd_iff.mpr (by omega : c % 2 = 1)
        have hac : (4 * a * c) % 8 = 4 := by
          have : 4 * a * c = 8 * (2 * a₁ * c₁ + a₁ + c₁) + 4 := by rw [ha₁, hc₁]; ring
          omega
        have hΔ8 : Δ % 8 = 5 := by dsimp [Δ]; omega
        simp [h2c, hΔ8]

/-- Complete prime-power evaluation of `quadModRootCount a b c (p ^ e)` when `p` is prime, `p ∤ a`,
and the discriminant `Δ = b ^ 2 - 4 * a * c` is nonzero. -/
theorem quadModRootCount_prime_pow_of_discr_ne_zero {a b c : ℤ} {p e : ℕ} (hp : p.Prime)
    (hpa : ¬ (p : ℤ) ∣ a) (hΔ : b ^ 2 - 4 * a * c ≠ 0) :
    let ℓ := quadDiscrLevel p (b ^ 2 - 4 * a * c)
    let Δ₀ := (b ^ 2 - 4 * a * c) / (p : ℤ) ^ (2 * ℓ)
    quadModRootCount a b c (p ^ e) =
      if e ≤ 2 * ℓ then p ^ (e / 2)
      else if TauCeti.kroneckerSym Δ₀ p = 1 then 2 * p ^ ℓ
      else if TauCeti.kroneckerSym Δ₀ p = -1 then 0
      else if e = 2 * ℓ + 1 then p ^ ℓ else 0 := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact quadModRootCount_two_pow_of_discr_ne_zero hpa hΔ
  · exact quadModRootCount_odd_prime_pow_of_discr_ne_zero hp hp2 hpa hΔ

/-- For prime `p` with `p ∤ a`, `Δ = b ^ 2 - 4 * a * c ≠ 0`, `ℓ = quadDiscrLevel p Δ`, `2 * ℓ < e`,
and `(Δ₀ / p) = 1`, `a * z ^ 2 + b * z + c = 0` has `2 * p ^ ℓ` solutions modulo `p ^ e`. -/
theorem quadModRootCount_of_gt_kronecker_one {a b c : ℤ} {p e : ℕ} (hp : p.Prime)
    (hpa : ¬ (p : ℤ) ∣ a) (hΔ : b ^ 2 - 4 * a * c ≠ 0)
    (he : 2 * quadDiscrLevel p (b ^ 2 - 4 * a * c) < e)
    (hkr : TauCeti.kroneckerSym
      ((b ^ 2 - 4 * a * c) / (p : ℤ) ^ (2 * quadDiscrLevel p (b ^ 2 - 4 * a * c))) p = 1) :
    quadModRootCount a b c (p ^ e) = 2 * p ^ quadDiscrLevel p (b ^ 2 - 4 * a * c) := by
  have h := quadModRootCount_prime_pow_of_discr_ne_zero (e := e) hp hpa hΔ
  dsimp only at h
  rw [h, ite_eq_right_iff.mpr fun hc ↦ absurd hc (Nat.not_le.mpr he),
    ite_eq_left_iff.mpr fun hc ↦ absurd hkr hc]

/-- For prime `p` with `p ∤ a`, `Δ = b ^ 2 - 4 * a * c ≠ 0`, `ℓ = quadDiscrLevel p Δ`, `2 * ℓ < e`,
and `(Δ₀ / p) = -1`, `a * z ^ 2 + b * z + c = 0` has `0` solutions modulo `p ^ e`. -/
theorem quadModRootCount_of_gt_kronecker_neg_one {a b c : ℤ} {p e : ℕ} (hp : p.Prime)
    (hpa : ¬ (p : ℤ) ∣ a) (hΔ : b ^ 2 - 4 * a * c ≠ 0)
    (he : 2 * quadDiscrLevel p (b ^ 2 - 4 * a * c) < e)
    (hkr : TauCeti.kroneckerSym
      ((b ^ 2 - 4 * a * c) / (p : ℤ) ^ (2 * quadDiscrLevel p (b ^ 2 - 4 * a * c))) p = -1) :
    quadModRootCount a b c (p ^ e) = 0 := by
  have h := quadModRootCount_prime_pow_of_discr_ne_zero (e := e) hp hpa hΔ
  dsimp only at h
  rw [h, ite_eq_right_iff.mpr fun hc ↦ absurd hc (Nat.not_le.mpr he),
    ite_eq_right_iff.mpr fun hc ↦ by rw [hkr] at hc; norm_num at hc,
    ite_eq_left_iff.mpr fun hc ↦ absurd hkr hc]

/-- For prime `p` with `p ∤ a`, `Δ = b ^ 2 - 4 * a * c ≠ 0`, `ℓ = quadDiscrLevel p Δ`, `2 * ℓ < e`,
and `(Δ₀ / p) = 0`, `a * z ^ 2 + b * z + c = 0` has `p ^ ℓ` solutions if `e = 2 * ℓ + 1` and `0`
otherwise. -/
theorem quadModRootCount_of_gt_kronecker_zero {a b c : ℤ} {p e : ℕ} (hp : p.Prime)
    (hpa : ¬ (p : ℤ) ∣ a) (hΔ : b ^ 2 - 4 * a * c ≠ 0)
    (he : 2 * quadDiscrLevel p (b ^ 2 - 4 * a * c) < e)
    (hkr : TauCeti.kroneckerSym
      ((b ^ 2 - 4 * a * c) / (p : ℤ) ^ (2 * quadDiscrLevel p (b ^ 2 - 4 * a * c))) p = 0) :
    quadModRootCount a b c (p ^ e) =
      if e = 2 * quadDiscrLevel p (b ^ 2 - 4 * a * c) + 1
      then p ^ quadDiscrLevel p (b ^ 2 - 4 * a * c) else 0 := by
  have h := quadModRootCount_prime_pow_of_discr_ne_zero (e := e) hp hpa hΔ
  dsimp only at h
  rw [h, ite_eq_right_iff.mpr fun hc ↦ absurd hc (Nat.not_le.mpr he),
    ite_eq_right_iff.mpr fun hc ↦ by rw [hkr] at hc; norm_num at hc,
    ite_eq_right_iff.mpr fun hc ↦ by rw [hkr] at hc; norm_num at hc]

/-- For prime `p` with `p ∤ a`, `Δ = b ^ 2 - 4 * a * c ≠ 0`, and `e ≤ 2 * quadDiscrLevel p Δ`, the
congruence `a * z ^ 2 + b * z + c = 0` has `p ^ (e / 2)` solutions modulo `p ^ e`. -/
theorem quadModRootCount_of_le_two_mul {a b c : ℤ} {p e : ℕ} (hp : p.Prime)
    (hpa : ¬ (p : ℤ) ∣ a) (hΔ : b ^ 2 - 4 * a * c ≠ 0)
    (he : e ≤ 2 * quadDiscrLevel p (b ^ 2 - 4 * a * c)) :
    quadModRootCount a b c (p ^ e) = p ^ (e / 2) := by
  have h := quadModRootCount_prime_pow_of_discr_ne_zero (e := e) hp hpa hΔ
  dsimp only at h
  rw [h, ite_eq_left_iff.mpr fun hc ↦ absurd he hc]

/-- Remainder-form specialization for `e ≤ 2 * quadDiscrLevel p Δ`: writing `e = 2 * k + r` with
`r = 0 ∨ r = 1`, `a * z ^ 2 + b * z + c = 0` has `p ^ k` solutions modulo `p ^ e`. -/
theorem quadModRootCount_of_le_two_mul_add {a b c : ℤ} {p e k r : ℕ} (hp : p.Prime)
    (hpa : ¬ (p : ℤ) ∣ a) (hΔ : b ^ 2 - 4 * a * c ≠ 0)
    (he : e ≤ 2 * quadDiscrLevel p (b ^ 2 - 4 * a * c)) (hekr : e = 2 * k + r)
    (hr : r = 0 ∨ r = 1) :
    quadModRootCount a b c (p ^ e) = p ^ k := by
  rw [quadModRootCount_of_le_two_mul hp hpa hΔ he]
  congr 1; rcases hr with rfl | rfl <;> omega

/-- Remainder-form specialization for `e < 2 * quadDiscrLevel p Δ`: writing `e = 2 * k + r` with
`r = 0 ∨ r = 1`, `a * z ^ 2 + b * z + c = 0` has `p ^ k` solutions modulo `p ^ e`. -/
theorem quadModRootCount_of_lt_two_mul_add {a b c : ℤ} {p e k r : ℕ} (hp : p.Prime)
    (hpa : ¬ (p : ℤ) ∣ a) (hΔ : b ^ 2 - 4 * a * c ≠ 0)
    (he : e < 2 * quadDiscrLevel p (b ^ 2 - 4 * a * c)) (hekr : e = 2 * k + r)
    (hr : r = 0 ∨ r = 1) :
    quadModRootCount a b c (p ^ e) = p ^ k :=
  quadModRootCount_of_le_two_mul_add hp hpa hΔ (Nat.le_of_lt he) hekr hr

/-- Concrete boundary witness at `e = 2 * quadDiscrLevel p Δ`: for `p = 3`, `a = 1`, `b = 0`,
`c = -9`, and `e = 2`, the discriminant `Δ = 36` has `quadDiscrLevel 3 36 = 1`, so `e = 2 * 1`
lies strictly between `e < 2 * ℓ` and `2 * ℓ < e`, and `quadModRootCount 1 0 (-9) (3 ^ 2) = 3`
matches `p ^ (e / 2) = 3 ^ 1`. -/
theorem quadModRootCount_boundary_two_mul_example :
    quadDiscrLevel 3 ((0 : ℤ) ^ 2 - 4 * 1 * (-9)) = 1 ∧
      quadModRootCount 1 0 (-9) (3 ^ 2) = 3 := by
  have hℓ : quadDiscrLevel 3 ((0 : ℤ) ^ 2 - 4 * 1 * (-9)) = 1 := by
    rw [quadDiscrLevel_of_ne_two Nat.prime_three (by decide) (by norm_num) (.inl (by norm_num))]
    have h36 : ((0 : ℤ) ^ 2 - 4 * 1 * (-9)).natAbs = 2 ^ 2 * 3 ^ 2 := by decide
    rw [h36, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three,
      Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same]
    norm_num
  exact ⟨hℓ, by
    rw [quadModRootCount_of_le_two_mul Nat.prime_three (by norm_num) (by norm_num) (by omega)]
    norm_num⟩

end Papers.arxiv_2201_12783
