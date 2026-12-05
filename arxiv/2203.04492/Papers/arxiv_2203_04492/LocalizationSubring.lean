

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Nozaki, "Bounds for sets with few
   distances distinct modulo a prime ideal", arXiv:2203.04492v3, https://arxiv.org/abs/2203.04492.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Jacobson.Radical

import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Nakayama

/-!
# Nakayama's Lemma, Localization Embeddings, and Ideal-Unit Localizations

Reusable algebraic prerequisites for Nozaki's mod-$\mathfrak{p}$ and general-ideal bounds on
sets with few squared distances:

1. **Nakayama's lemma** (`Submodule` namespace): A finitely generated module `M` over a commutative
   ring `A` with `I • ⊤ = ⊤` for an ideal `I` contained in every maximal ideal of `A` is trivial
   (`Subsingleton M`).
2. **Fraction-field embeddings of localizations** (`Localization` namespace): Canonical injective
   ring homomorphisms `Localization.toFractionRing` from `Localization S` into `K` whenever
   `IsFractionRing A K` and `S ≤ nonZeroDivisors A`.
3. **Ideal-unit localizations** (`Ideal` namespace): The submonoid `I.unitPreimageSubmonoid` of
   elements reducing to units modulo `I`, containment `I • A_I ≤ Ring.jacobson A_I` via
   `Ring.mem_jacobson_iff`, and comparison homomorphisms `A_I / I A_I →+* A_p / p A_p` for prime
   ideals `p` containing `I` (including prime factors in a Dedekind domain).

## Main declarations

* `Submodule.subsingleton_of_forall_isMaximal_of_smul_top_eq_top`: Nakayama's lemma for ideals
  contained in all maximal ideals.
* `Submodule.eq_bot_of_le_smul_of_forall_isMaximal`: submodule form of Nakayama's lemma.
* `Localization.toFractionRing`, `Localization.toFractionRing_def`,
  `Localization.toFractionRing_algebraMap`, `Localization.toFractionRing_mk'`,
  `Localization.toFractionRing_injective`, `Localization.toFractionRing_comp_map`: embedding
  `Localization S` into `Frac(A)`.
* `Ideal.unitPreimageSubmonoid`, `Ideal.unitPreimageSubmonoid_def`,
  `Ideal.mem_unitPreimageSubmonoid_iff`, `Ideal.unitPreimageSubmonoid_le_nonZeroDivisors`,
  `Ideal.ideal_map_unitPreimage_le_ringJacobson`: properties of $A_I = S^{-1} A$.
* `Ideal.unitPreimageToAtPrime`, `Ideal.unitPreimageToAtPrime_def`,
  `Ideal.unitPreimageToAtPrime_algebraMap`, `Ideal.unitPreimageToAtPrime_mk'`,
  `Ideal.quotientUnitPreimageToAtPrime`, `Ideal.quotientUnitPreimageToAtPrime_def`,
  `Ideal.quotientUnitPreimageToAtPrime_mk`, `Ideal.toFractionRing_comp_unitPreimageToAtPrime`,
  `Ideal.le_of_mem_normalizedFactors`, `Ideal.isPrime_of_mem_normalizedFactors`: prime-factor
  comparison maps $A_I / I A_I \to A_{\mathfrak{p}} / \mathfrak{p} A_{\mathfrak{p}}$.

## Source correspondence

* `main.tex` (`arXiv:2203.04492v3`):
  - Section 2, Theorem 2.1 (Nakayama's lemma).
  - Section 3, construction of $A_I = S^{-1} A$, Theorem 3.4, and the prime-ideal dominance
    comparison.

## Formalization notes

* All declarations live inside `namespace Papers.arxiv_2203_04492`.
* In Theorem 3.4, properness `I ≠ ⊤` is required so that `0 ∉ Ideal.unitPreimageSubmonoid I` and
  `Localization (Ideal.unitPreimageSubmonoid I)` embeds into `Frac(A)` (at `I = ⊤`, `0` is a unit
  in `A ⧸ ⊤`, collapsing `A_⊤` to the zero ring).
-/

@[expose] public section

namespace Papers.arxiv_2203_04492

namespace Submodule

section Nakayama

/-- **Nakayama's lemma** (submodule form): if `N` is a finitely generated `A`-submodule, `I` lies
in every maximal ideal of `A`, and `N ≤ I • N`, then `N = ⊥`. -/
theorem eq_bot_of_le_smul_of_forall_isMaximal {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] (I : Ideal A) (N : Submodule A M) (hN : N.FG)
    (hI : ∀ m : Ideal A, m.IsMaximal → I ≤ m) (hIN : N ≤ I • N) : N = ⊥ := by
  have hIjac : I ≤ Ring.jacobson A := by
    rw [← Ideal.jacobson_bot, Ideal.jacobson]
    exact le_sInf fun m hm ↦ hI m hm.2
  exact Submodule.eq_bot_of_le_smul_of_le_jacobson I N hN hIN hIjac

/-- **Nakayama's lemma**: if `A` is a commutative ring, `I` is an ideal contained in every maximal
ideal of `A`, and `M` is a finitely generated `A`-module satisfying `I • ⊤ = ⊤`, then `M` is
trivial (`Subsingleton M`). -/
theorem subsingleton_of_forall_isMaximal_of_smul_top_eq_top {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] (I : Ideal A)
    (hI : ∀ m : Ideal A, m.IsMaximal → I ≤ m) (hIM : I • (⊤ : Submodule A M) = ⊤) :
    Subsingleton M := by
  have htop : (⊤ : Submodule A M) = ⊥ :=
    eq_bot_of_le_smul_of_forall_isMaximal I ⊤ Module.Finite.fg_top hI hIM.ge
  refine ⟨fun x y ↦ ?_⟩
  have hx : x ∈ (⊥ : Submodule A M) := htop ▸ Submodule.mem_top
  have hy : y ∈ (⊥ : Submodule A M) := htop ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at hx hy
  exact hx.trans hy.symm

end Nakayama

end Submodule

namespace Localization

section FractionRingMap

open nonZeroDivisors

variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- Canonical ring homomorphism embedding `Localization S` into the fraction field `K` whenever
`S ≤ nonZeroDivisors A`. -/
noncomputable def toFractionRing {S : Submonoid A} (hS : S ≤ nonZeroDivisors A) :
    Localization S →+* K :=
  IsLocalization.lift (M := S) (g := algebraMap A K) fun s ↦
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hS s.2)).isUnit

theorem toFractionRing_def {S : Submonoid A} (hS : S ≤ nonZeroDivisors A) :
    toFractionRing (K := K) hS =
      IsLocalization.lift (M := S) (g := algebraMap A K) fun s ↦
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hS s.2)).isUnit := rfl

@[simp, grind =]
theorem toFractionRing_algebraMap {S : Submonoid A} (hS : S ≤ nonZeroDivisors A) (a : A) :
    toFractionRing hS (algebraMap A (Localization S) a) = algebraMap A K a :=
  IsLocalization.lift_eq _ a

/-- Evaluating `Localization.toFractionRing` on a localization fraction `mk' a s` yields
`algebraMap A K a / algebraMap A K s`. -/
theorem toFractionRing_mk' {S : Submonoid A} (hS : S ≤ nonZeroDivisors A) (a : A) (s : S) :
    toFractionRing hS (IsLocalization.mk' (Localization S) a s) =
      algebraMap A K a / algebraMap A K s := by
  have hs0 : algebraMap A K s.1 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hS s.2)
  rw [eq_div_iff hs0, ← toFractionRing_algebraMap hS s.1, ← map_mul, IsLocalization.mk'_spec,
    toFractionRing_algebraMap]

/-- `Localization.toFractionRing` is injective whenever `S ≤ nonZeroDivisors A` and `A` is a
domain with fraction field `K`. -/
theorem toFractionRing_injective {S : Submonoid A} (hS : S ≤ nonZeroDivisors A) :
    Function.Injective (toFractionRing (K := K) hS) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rcases IsLocalization.exists_mk'_eq S x with ⟨a, s, rfl⟩
  have ha0 : algebraMap A K a = 0 := by
    have hmul := congrArg (· * algebraMap A K s.1) hx
    rw [zero_mul, ← toFractionRing_algebraMap hS s.1, ← map_mul, IsLocalization.mk'_spec,
      toFractionRing_algebraMap] at hmul
    exact hmul
  have ha : a = 0 := (IsFractionRing.to_map_eq_zero_iff (R := A) (K := K)).mp ha0
  rw [ha, IsLocalization.mk'_zero]

/-- Compatibility of `Localization.toFractionRing` with the canonical localization map induced by
an inclusion of denominator submonoids `S₁ ≤ S₂`. -/
theorem toFractionRing_comp_map {S₁ S₂ : Submonoid A} (hS₁ : S₁ ≤ nonZeroDivisors A)
    (hS₂ : S₂ ≤ nonZeroDivisors A) (h12 : S₁ ≤ S₂) :
    (toFractionRing (K := K) hS₂).comp
        (IsLocalization.map (Localization S₂) (RingHom.id A) (T := S₂)
          (show S₁ ≤ S₂.comap (RingHom.id A) from fun _ hx ↦ h12 hx)) =
      toFractionRing (K := K) hS₁ := by
  apply IsLocalization.ringHom_ext S₁
  ext a
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
    IsLocalization.map_eq, RingHom.id_apply, toFractionRing_algebraMap,
    toFractionRing_algebraMap]

end FractionRingMap

end Localization

namespace Ideal

section UnitPreimage

/-- The multiplicative submonoid of `A` consisting of all elements whose residue in `A ⧸ I` is a
unit: $S = \bigcup_{R \in (A / I)^\times} R$. -/
def unitPreimageSubmonoid {A : Type*} [CommRing A] (I : Ideal A) : Submonoid A :=
  (IsUnit.submonoid (A ⧸ I)).comap (Ideal.Quotient.mk I)

theorem unitPreimageSubmonoid_def {A : Type*} [CommRing A] (I : Ideal A) :
    unitPreimageSubmonoid I = (IsUnit.submonoid (A ⧸ I)).comap (Ideal.Quotient.mk I) := rfl

@[simp, grind =]
theorem mem_unitPreimageSubmonoid_iff {A : Type*} [CommRing A] {I : Ideal A} {x : A} :
    x ∈ unitPreimageSubmonoid I ↔ IsUnit (Ideal.Quotient.mk I x) := Iff.rfl

/-- Every element whose residue modulo `I` is a unit avoids every prime ideal `p` containing `I`. -/
theorem unitPreimageSubmonoid_le_primeCompl {A : Type*} [CommRing A] {I p : Ideal A} [p.IsPrime]
    (hp : I ≤ p) : unitPreimageSubmonoid I ≤ p.primeCompl := by
  intro x hx hxp
  rcases hx.exists_right_inv with ⟨y, hy⟩
  rcases Ideal.Quotient.mk_surjective y with ⟨z, rfl⟩
  rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem] at hy
  have h1 : (1 : A) ∈ p := by
    have hxzp : x * z ∈ p := p.mul_mem_right z hxp
    simpa using p.sub_mem hxzp (hp hy)
  exact ‹p.IsPrime›.ne_top ((Ideal.eq_top_iff_one p).mpr h1)

/-- For every proper ideal `I ≠ ⊤`, `0` does not lie in `unitPreimageSubmonoid I`. -/
theorem zero_notMem_unitPreimageSubmonoid {A : Type*} [CommRing A] {I : Ideal A}
    (hI : I ≠ ⊤) : (0 : A) ∉ unitPreimageSubmonoid I := by
  rw [mem_unitPreimageSubmonoid_iff, map_zero]
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  exact not_isUnit_zero

/-- For a proper ideal `I ≠ ⊤` in an integral domain `A`, every element of
`unitPreimageSubmonoid I` is a non-zero-divisor, so `Localization (unitPreimageSubmonoid I)` embeds
into `Frac(A)`. -/
theorem unitPreimageSubmonoid_le_nonZeroDivisors {A : Type*} [CommRing A] [IsDomain A]
    {I : Ideal A} (hI : I ≠ ⊤) : unitPreimageSubmonoid I ≤ nonZeroDivisors A := by
  intro x hx
  refine mem_nonZeroDivisors_of_ne_zero fun hx0 ↦ ?_
  subst hx0
  exact zero_notMem_unitPreimageSubmonoid hI hx

/-- In $A_I = (\mathrm{unitPreimageSubmonoid}\, I)^{-1} A$, the extended ideal `I A_I` lies inside
the Jacobson radical `Ring.jacobson A_I` (hence is contained in every maximal ideal of `A_I`). -/
theorem ideal_map_unitPreimage_le_ringJacobson {A : Type*} [CommRing A] (I : Ideal A) :
    Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I ≤
      Ring.jacobson (Localization (unitPreimageSubmonoid I)) := by
  intro x hx
  rw [Ring.mem_jacobson_iff]
  intro y
  have hxy : x * y ∈ Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I :=
    Ideal.mul_mem_right y _ hx
  rcases (IsLocalization.mem_map_algebraMap_iff (unitPreimageSubmonoid I)
      (Localization (unitPreimageSubmonoid I))).mp hxy with ⟨⟨i, s⟩, hxy_eq⟩
  have hmul : (x * y + 1) * algebraMap A (Localization (unitPreimageSubmonoid I)) s.1 =
      algebraMap A (Localization (unitPreimageSubmonoid I)) (i.1 + s.1) := by
    rw [add_mul, one_mul, hxy_eq, map_add]
  have his : i.1 + s.1 ∈ unitPreimageSubmonoid I := by
    rw [mem_unitPreimageSubmonoid_iff, map_add,
      Ideal.Quotient.eq_zero_iff_mem.mpr i.2, zero_add]
    exact s.2
  have hu : IsUnit ((x * y + 1) *
      algebraMap A (Localization (unitPreimageSubmonoid I)) s.1) := by
    rw [hmul]
    exact IsLocalization.map_units (Localization (unitPreimageSubmonoid I)) ⟨i.1 + s.1, his⟩
  exact isUnit_of_mul_isUnit_left hu

/-- The radical ideal $I.\mathrm{radical} \cdot A_I$ (corresponding to
$\mathfrak{p}_1 \cdots \mathfrak{p}_r A_I$ in a Dedekind domain) also lies inside
`Ring.jacobson A_I`. -/
theorem ideal_radical_map_unitPreimage_le_ringJacobson {A : Type*} [CommRing A] (I : Ideal A) :
    Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I.radical ≤
      Ring.jacobson (Localization (unitPreimageSubmonoid I)) := by
  have hjac_rad : (Ring.jacobson (Localization (unitPreimageSubmonoid I))).IsRadical := by
    rw [← Ideal.jacobson_bot]
    exact Ideal.isRadical_jacobson _
  rw [Ideal.map_le_iff_le_comap]
  rintro r ⟨n, hn⟩
  rw [Ideal.mem_comap]
  refine hjac_rad ⟨n, ?_⟩
  rw [← map_pow]
  exact ideal_map_unitPreimage_le_ringJacobson I (Ideal.mem_map_of_mem _ hn)

/-- Whenever `I ≤ p` for a prime ideal `p`, the canonical localization homomorphism
$A_I \to A_{\mathfrak{p}}$. -/
noncomputable def unitPreimageToAtPrime {A : Type*} [CommRing A] {I p : Ideal A} [p.IsPrime]
    (hp : I ≤ p) : Localization (unitPreimageSubmonoid I) →+* Localization.AtPrime p :=
  IsLocalization.map (Localization.AtPrime p) (RingHom.id A) (T := p.primeCompl)
    (show unitPreimageSubmonoid I ≤ p.primeCompl.comap (RingHom.id A) from
      fun _ hx ↦ unitPreimageSubmonoid_le_primeCompl hp hx)

theorem unitPreimageToAtPrime_def {A : Type*} [CommRing A] {I p : Ideal A} [p.IsPrime]
    (hp : I ≤ p) :
    unitPreimageToAtPrime hp =
      IsLocalization.map (Localization.AtPrime p) (RingHom.id A) (T := p.primeCompl)
        (show unitPreimageSubmonoid I ≤ p.primeCompl.comap (RingHom.id A) from
          fun _ hx ↦ unitPreimageSubmonoid_le_primeCompl hp hx) := rfl

@[simp, grind =]
theorem unitPreimageToAtPrime_algebraMap {A : Type*} [CommRing A] {I p : Ideal A} [p.IsPrime]
    (hp : I ≤ p) (a : A) :
    unitPreimageToAtPrime hp (algebraMap A _ a) = algebraMap A (Localization.AtPrime p) a := by
  rw [unitPreimageToAtPrime_def, IsLocalization.map_eq, RingHom.id_apply]

@[simp, grind =]
theorem unitPreimageToAtPrime_mk' {A : Type*} [CommRing A] {I p : Ideal A} [p.IsPrime]
    (hp : I ≤ p) (a : A) (s : unitPreimageSubmonoid I) :
    unitPreimageToAtPrime hp (IsLocalization.mk' (Localization (unitPreimageSubmonoid I)) a s) =
      IsLocalization.mk' (Localization.AtPrime p) a
        ⟨s.1, unitPreimageSubmonoid_le_primeCompl hp s.2⟩ := by
  rw [unitPreimageToAtPrime_def]
  exact IsLocalization.map_mk' _ a s

/-- Passing from $A_I$ to $A_{\mathfrak{p}}$ and then to `K = Frac(A)` agrees with embedding
$A_I$ directly into `K`. -/
theorem toFractionRing_comp_unitPreimageToAtPrime {A K : Type*} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] {I p : Ideal A} [p.IsPrime] (hp : I ≤ p)
    (hI_ne : I ≠ ⊤) :
    (Localization.toFractionRing (K := K) p.primeCompl_le_nonZeroDivisors).comp
        (unitPreimageToAtPrime hp) =
      Localization.toFractionRing (K := K) (unitPreimageSubmonoid_le_nonZeroDivisors hI_ne) :=
  Localization.toFractionRing_comp_map (unitPreimageSubmonoid_le_nonZeroDivisors hI_ne)
    p.primeCompl_le_nonZeroDivisors (unitPreimageSubmonoid_le_primeCompl hp)

/-- The image of `I A_I` under `unitPreimageToAtPrime hp` lies inside `p A_p`. -/
theorem ideal_map_unitPreimageToAtPrime_le {A : Type*} [CommRing A] {I p : Ideal A} [p.IsPrime]
    (hp : I ≤ p) :
    Ideal.map (unitPreimageToAtPrime hp)
        (Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I) ≤
      Ideal.map (algebraMap A (Localization.AtPrime p)) p := by
  rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, RingHom.comp_apply, unitPreimageToAtPrime_algebraMap]
  exact Ideal.mem_map_of_mem _ (hp ha)

/-- The canonical quotient ring homomorphism
$A_I / I A_I \to A_{\mathfrak{p}} / \mathfrak{p} A_{\mathfrak{p}}$ induced by `I ≤ p`. -/
noncomputable def quotientUnitPreimageToAtPrime {A : Type*} [CommRing A] {I p : Ideal A}
    [p.IsPrime] (hp : I ≤ p) :
    (Localization (unitPreimageSubmonoid I) ⧸
        Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I) →+*
      (Localization.AtPrime p ⧸ Ideal.map (algebraMap A (Localization.AtPrime p)) p) :=
  Ideal.quotientMap (Ideal.map (algebraMap A (Localization.AtPrime p)) p)
    (unitPreimageToAtPrime hp)
    (Ideal.map_le_iff_le_comap.mp (ideal_map_unitPreimageToAtPrime_le hp))

theorem quotientUnitPreimageToAtPrime_def {A : Type*} [CommRing A] {I p : Ideal A}
    [p.IsPrime] (hp : I ≤ p) :
    quotientUnitPreimageToAtPrime hp =
      Ideal.quotientMap (Ideal.map (algebraMap A (Localization.AtPrime p)) p)
        (unitPreimageToAtPrime hp)
        (Ideal.map_le_iff_le_comap.mp (ideal_map_unitPreimageToAtPrime_le hp)) := rfl

@[simp, grind =]
theorem quotientUnitPreimageToAtPrime_mk {A : Type*} [CommRing A] {I p : Ideal A} [p.IsPrime]
    (hp : I ≤ p) (x : Localization (unitPreimageSubmonoid I)) :
    quotientUnitPreimageToAtPrime hp (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (unitPreimageToAtPrime hp x) := rfl

section DedekindFactors

open UniqueFactorizationMonoid

variable {A : Type*} [CommRing A] [IsDedekindDomain A]

/-- Every prime factor in `UniqueFactorizationMonoid.normalizedFactors I` of a nonzero ideal `I`
in a Dedekind domain is a prime ideal. -/
theorem isPrime_of_mem_normalizedFactors {I p : Ideal A} (hI0 : I ≠ ⊥)
    (hp : p ∈ normalizedFactors I) : p.IsPrime :=
  ((Ideal.mem_normalizedFactors_iff hI0).mp hp).1

/-- Every prime factor in `UniqueFactorizationMonoid.normalizedFactors I` of a nonzero ideal `I`
in a Dedekind domain contains `I`. -/
theorem le_of_mem_normalizedFactors {I p : Ideal A} (hI0 : I ≠ ⊥)
    (hp : p ∈ normalizedFactors I) : I ≤ p :=
  ((Ideal.mem_normalizedFactors_iff hI0).mp hp).2

end DedekindFactors

end UnitPreimage

end Ideal

end Papers.arxiv_2203_04492
