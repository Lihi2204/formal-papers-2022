module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vlad Robu, "A Generalisation of Euler
   Totient Function", arXiv:2211.10644v1, https://arxiv.org/abs/2211.10644v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import PaperLib.NumberTheory.Chebotarev.Polynomial.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Core Definitions for the Generalized Euler Totient Function

This module introduces the arithmetic, modular-root, Galois-theoretic, and Euler-product
definitions used throughout the formalization of Vlad Robu's *A Generalisation of Euler's
Totient Function* (`arXiv:2211.10644`).

## Main declarations

- `Papers.«arxiv-2211.10644».phiPoly`: the generalized totient function $\varphi_P(n)$ counting
  $k \in \{0, \dots, n - 1\}$ with $\gcd(P(k), n) = 1$.
- `Papers.«arxiv-2211.10644».polyZeroCount`: the residue-zero counting function $f_P(n)$ counting
  $k \in \{0, \dots, n - 1\}$ with $n \mid P(k)$.
- `Papers.«arxiv-2211.10644».polyRootCountMod`: the multiplicity-weighted root count $g_P(p)$ of
  $P \bmod p$ in $\mathbb{F}_p$.
- `Papers.«arxiv-2211.10644».fixedDivisor`: the fixed divisor $\delta = \gcd_{k \ge 0} P(k)$.
- `Papers.«arxiv-2211.10644».rootFixProportion`: the proportion $q$ of elements of the Galois
  group of $P$ over $\mathbb{Q}$ fixing a given root of $P$.
- `Papers.«arxiv-2211.10644».mertensGenFactor`: the convergent infinite product
  $\mathcal{G}_d = \prod_{p > d} (1 - d / p)(1 - 1 / p)^{-d}$.
- `Papers.«arxiv-2211.10644».primeSetWithRootCount`,
  `Papers.«arxiv-2211.10644».primeIdealSetWithRootCount`: the set $P_k$ of primes $p > \deg P$
  where $P$ has exactly $k$ roots modulo $p$ counted with multiplicity.

## Source correspondence

`main.tex` (`arXiv:2211.10644`):
- Section 1 (`main.tex:236`): `mertensGenFactor`.
- Section 2 (`main.tex:274-282`, `325`): `fixedDivisor`, `rootFixProportion`, `phiPoly`,
  `polyZeroCount`, `polyRootCountMod`, `primeSetWithRootCount`, `primeIdealSetWithRootCount`.
-/

@[expose] public section

open Polynomial
open scoped NumberField
open IsDedekindDomain (HeightOneSpectrum)

namespace Papers.arxiv_2211_10644

/-! ### Generalized Totient and Modular Zero-Counting Functions -/

section ArithmeticFunctions

/-- The generalized Euler totient function $\varphi_P(n)$ counting the number of integers
$k \in \{0, 1, \dots, n - 1\}$ such that $P(k)$ is coprime to $n$. -/
def phiPoly (P : ℤ[X]) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun k : ℕ ↦ Int.gcd (P.eval (k : ℤ)) n = 1).card

/-- Definitional unfolding of `phiPoly`. -/
lemma phiPoly_def (P : ℤ[X]) (n : ℕ) :
    phiPoly P n =
      ((Finset.range n).filter fun k : ℕ ↦ Int.gcd (P.eval (k : ℤ)) n = 1).card := rfl

/-- At $P = X$, `phiPoly` recovers Euler's classical totient function `Nat.totient`. -/
@[simp]
theorem phiPoly_X (n : ℕ) : phiPoly Polynomial.X n = n.totient := by
  rw [phiPoly_def, Nat.totient]
  congr 1
  ext k
  simp [Nat.Coprime, Int.gcd, Nat.gcd_comm]

/-- For $n = 0$, `phiPoly P 0 = 0`. -/
@[simp]
theorem phiPoly_zero (P : ℤ[X]) : phiPoly P 0 = 0 := by
  simp [phiPoly_def]

/-- For $n = 1$, `phiPoly P 1 = 1`. -/
@[simp]
theorem phiPoly_one (P : ℤ[X]) : phiPoly P 1 = 1 := by
  simp [phiPoly_def]

/-- The residue-zero count $f_P(n)$ counting integers $k \in \{0, 1, \dots, n - 1\}$ such that
$n \mid P(k)$. -/
def polyZeroCount (P : ℤ[X]) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun k : ℕ ↦ (n : ℤ) ∣ P.eval (k : ℤ)).card

/-- Definitional unfolding of `polyZeroCount`. -/
lemma polyZeroCount_def (P : ℤ[X]) (n : ℕ) :
    polyZeroCount P n =
      ((Finset.range n).filter fun k : ℕ ↦ (n : ℤ) ∣ P.eval (k : ℤ)).card := rfl

/-- Always `polyZeroCount P n ≤ n`. -/
theorem polyZeroCount_le (P : ℤ[X]) (n : ℕ) : polyZeroCount P n ≤ n := by
  rw [polyZeroCount_def]
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

/-- For $n = 1$, every integer is divisible by $1$, so `polyZeroCount P 1 = 1`. -/
@[simp]
theorem polyZeroCount_one (P : ℤ[X]) : polyZeroCount P 1 = 1 := by
  simp [polyZeroCount_def]

/-- At $P = X$ and any positive integer $n$, `polyZeroCount X n = 1`. -/
theorem polyZeroCount_X {n : ℕ} (hn : 0 < n) : polyZeroCount Polynomial.X n = 1 := by
  rw [polyZeroCount_def]
  have hfilter : ((Finset.range n).filter fun k : ℕ ↦ (n : ℤ) ∣ (k : ℤ)) = {0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Int.ofNat_dvd, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, hdvd⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd hk
    · rintro rfl
      exact ⟨hn, dvd_zero n⟩
  simpa using congrArg Finset.card hfilter

/-- Characterization of `polyZeroCount P n` as the number of roots of $P \bmod n$ in `ZMod n`
when `n ≠ 0`. -/
theorem polyZeroCount_eq_card_zmod_roots (P : ℤ[X]) {n : ℕ} [NeZero n] :
    polyZeroCount P n =
      (Finset.univ.filter fun x : ZMod n ↦
        (P.map (Int.castRingHom (ZMod n))).eval x = 0).card := by
  rw [polyZeroCount_def]
  refine Finset.card_bij (fun k _ ↦ (k : ZMod n)) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_map]
    have hcast : (k : ZMod n) = Int.castRingHom (ZMod n) (k : ℤ) := by simp
    rw [hcast, Polynomial.eval₂_at_apply, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr hk.2
  · intro k₁ hk₁ k₂ hk₂ hEq
    simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    have hval := congrArg ZMod.val hEq
    rwa [ZMod.val_natCast_of_lt hk₁.1, ZMod.val_natCast_of_lt hk₂.1] at hval
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_map] at hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt x, (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp ?_⟩
    have hcast : Int.castRingHom (ZMod n) (x.val : ℤ) = x := by simp
    have heq : ((P.eval (x.val : ℤ) : ℤ) : ZMod n) =
        Int.castRingHom (ZMod n) (P.eval (x.val : ℤ)) := rfl
    rw [heq, ← Polynomial.eval₂_at_apply, hcast]
    exact hx

/-- For a prime $p$ with $P \bmod p \neq 0$, `polyZeroCount P p` equals the number of distinct
roots of $P \bmod p$ in `ZMod p`. -/
theorem polyZeroCount_eq_card_roots_toFinset (P : ℤ[X]) {p : ℕ} [Fact p.Prime]
    (hP : P.map (Int.castRingHom (ZMod p)) ≠ 0) :
    polyZeroCount P p = (P.map (Int.castRingHom (ZMod p))).roots.toFinset.card := by
  rw [polyZeroCount_eq_card_zmod_roots]
  congr 1
  ext x
  simp [Polynomial.mem_roots hP, Polynomial.IsRoot.def]

/-- The multiplicity-weighted count $g_P(p)$ of roots of $P \bmod p$ in $\mathbb{F}_p$,
defined to be $0$ if $p$ is not prime. -/
noncomputable def polyRootCountMod (P : ℤ[X]) (p : ℕ) : ℕ :=
  if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    (P.map (Int.castRingHom (ZMod p))).roots.card
  else 0

/-- Definitional unfolding of `polyRootCountMod`. -/
lemma polyRootCountMod_def (P : ℤ[X]) (p : ℕ) :
    polyRootCountMod P p =
      if hp : p.Prime then
        let _ : Fact p.Prime := ⟨hp⟩
        (P.map (Int.castRingHom (ZMod p))).roots.card
      else 0 := rfl

/-- Evaluation of `polyRootCountMod` at a prime `p`. -/
@[simp]
lemma polyRootCountMod_of_prime (P : ℤ[X]) {p : ℕ} [Fact p.Prime] :
    polyRootCountMod P p = (P.map (Int.castRingHom (ZMod p))).roots.card := by
  rw [polyRootCountMod_def, dite_eq_left Fact.out]

/-- `polyRootCountMod` vanishes at non-primes. -/
@[simp]
lemma polyRootCountMod_of_not_prime (P : ℤ[X]) {p : ℕ} (hp : ¬ p.Prime) :
    polyRootCountMod P p = 0 := by
  rw [polyRootCountMod_def, dite_eq_right hp]

/-- Distinct modular roots are bounded above by roots counted with multiplicity:
$f_P(p) \le g_P(p)$ whenever $P \bmod p \neq 0$. -/
theorem polyZeroCount_le_polyRootCountMod (P : ℤ[X]) {p : ℕ} [Fact p.Prime]
    (hP : P.map (Int.castRingHom (ZMod p)) ≠ 0) :
    polyZeroCount P p ≤ polyRootCountMod P p := by
  rw [polyZeroCount_eq_card_roots_toFinset P hP, polyRootCountMod_of_prime]
  exact Multiset.toFinset_card_le _

/-- For any prime $p$, $g_P(p) \le \deg P$. -/
theorem polyRootCountMod_le_natDegree (P : ℤ[X]) {p : ℕ} [Fact p.Prime] :
    polyRootCountMod P p ≤ P.natDegree := by
  rw [polyRootCountMod_of_prime]
  exact (Polynomial.card_roots' _).trans Polynomial.natDegree_map_le

/-- A nonconstant irreducible polynomial in `ℤ[X]` is primitive. -/
theorem isPrimitive_of_irreducible_of_pos_natDegree {P : ℤ[X]} (hP : Irreducible P)
    (hdeg : 0 < P.natDegree) : P.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_content_eq_one]
  by_contra hne
  have hP0 : P ≠ 0 := hP.ne_zero
  have hcon_ne : P.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hP0
  have hnorm : normalize P.content = P.content := Polynomial.normalize_content
  have hnotunit : ¬ IsUnit (Polynomial.C P.content) := by
    rw [Polynomial.isUnit_C, Int.isUnit_iff]
    rintro (h1 | hm1)
    · exact hne h1
    · rw [hm1] at hnorm
      exact absurd hnorm (by decide)
  have hfac : P = Polynomial.C P.content * P.primPart := P.eq_C_content_mul_primPart
  rcases hP.isUnit_or_isUnit hfac with hc | hpp
  · exact hnotunit hc
  · have hdeg_pp : P.primPart.natDegree = P.natDegree := P.natDegree_primPart
    have h0 : P.primPart.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hpp
    omega

/-- A nonconstant irreducible polynomial in `ℤ[X]` reduces to a nonzero polynomial modulo every
prime $p$. -/
theorem map_zmod_ne_zero_of_irreducible {P : ℤ[X]} (hP : Irreducible P) (hdeg : 0 < P.natDegree)
    (p : ℕ) [Fact p.Prime] : P.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro hzero
  have hprim := isPrimitive_of_irreducible_of_pos_natDegree hP hdeg
  have hdvd : ∀ i ∈ P.support, (p : ℤ) ∣ P.coeff i := fun i _ ↦ by
    have hci : (P.map (Int.castRingHom (ZMod p))).coeff i = 0 := by rw [hzero, coeff_zero]
    rw [coeff_map, eq_intCast] at hci
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hci
  have hcdvd : (p : ℤ) ∣ P.content := Finset.dvd_gcd hdvd
  rw [Polynomial.isPrimitive_iff_content_eq_one.mp hprim] at hcdvd
  have hp1 : p ∣ 1 := Int.ofNat_dvd.mp hcdvd
  exact (Fact.out : p.Prime).not_dvd_one hp1

/-- A nonconstant irreducible polynomial in `ℤ[X]` remains irreducible over `ℚ`. -/
theorem irreducible_map_rat_of_irreducible {P : ℤ[X]} (hP : Irreducible P)
    (hdeg : 0 < P.natDegree) : Irreducible (P.map (Int.castRingHom ℚ)) := by
  have hprim := isPrimitive_of_irreducible_of_pos_natDegree hP hdeg
  have hmap : Int.castRingHom ℚ = algebraMap ℤ ℚ := Subsingleton.elim _ _
  rw [hmap]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hP

/-- For a prime $p$ with $P \bmod p \neq 0$, the multiplicity-weighted root count $g_P(p)$ equals
the multiplicity of $1$ in `P.factorDegrees p`. -/
theorem polyRootCountMod_eq_count_one_factorDegrees (P : ℤ[X]) {p : ℕ} [Fact p.Prime]
    (hP : P.map (Int.castRingHom (ZMod p)) ≠ 0) :
    polyRootCountMod P p = (P.factorDegrees p).count 1 := by
  classical
  rw [polyRootCountMod_of_prime, Polynomial.factorDegrees_def]
  set f : (ZMod p)[X] := P.map (Int.castRingHom (ZMod p))
  have hprod : Associated (UniqueFactorizationMonoid.normalizedFactors f).prod f :=
    UniqueFactorizationMonoid.prod_normalizedFactors hP
  obtain ⟨u, hu⟩ := hprod
  have hu0 : (u : (ZMod p)[X]) ≠ 0 := u.ne_zero
  have hprod0 : (UniqueFactorizationMonoid.normalizedFactors f).prod ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hu; exact hP hu.symm
  have hroots_eq : f.roots = (UniqueFactorizationMonoid.normalizedFactors f).prod.roots := by
    have hu_roots : (u : (ZMod p)[X]).roots = 0 := by
      ext a
      simp only [Multiset.count_zero, Polynomial.count_roots,
        Polynomial.rootMultiplicity_eq_zero_iff]
      intro hroot
      have hdeg0 : (u : (ZMod p)[X]).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hroot hu0
      simp only [Polynomial.IsRoot.def, Polynomial.eval_C] at hroot
      exact False.elim (hu0 (by rw [hroot, map_zero]))
    calc f.roots = ((UniqueFactorizationMonoid.normalizedFactors f).prod * (u : (ZMod p)[X])).roots
            := by rw [hu]
      _ = (UniqueFactorizationMonoid.normalizedFactors f).prod.roots + (u : (ZMod p)[X]).roots
            := Polynomial.roots_mul (mul_ne_zero hprod0 hu0)
      _ = (UniqueFactorizationMonoid.normalizedFactors f).prod.roots
            := by rw [hu_roots, add_zero]
  rw [hroots_eq]
  have hcard_prod : ∀ s : Multiset (ZMod p)[X],
      (∀ q ∈ s, Irreducible q ∧ q.Monic) →
        s.prod.roots.card = (s.map Polynomial.natDegree).count 1 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons q s ih =>
      intro hs
      have hq : Irreducible q ∧ q.Monic := hs q (Multiset.mem_cons_self q s)
      have hs' : ∀ r ∈ s, Irreducible r ∧ r.Monic :=
        fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
      have hs_prod_ne : s.prod ≠ 0 :=
        Multiset.prod_ne_zero fun h0 ↦ (hs' 0 h0).1.ne_zero rfl
      rw [Multiset.prod_cons, Polynomial.roots_mul (mul_ne_zero hq.1.ne_zero hs_prod_ne),
        Multiset.card_add, ih hs', Multiset.map_cons, Multiset.count_cons, add_comm]
      congr 1
      by_cases hdeg1 : q.natDegree = 1
      · rw [ite_eq_left hdeg1.symm]
        rw [hq.2.eq_X_add_C hdeg1]
        have hX : (X + C (q.coeff 0) : (ZMod p)[X]) = X - C (-q.coeff 0) := by
          simp [sub_eq_add_neg]
        rw [hX, Polynomial.roots_X_sub_C, Multiset.card_singleton]
      · rw [ite_eq_right (Ne.symm hdeg1)]
        by_contra hpos
        have hne : q.roots ≠ 0 := fun h0 ↦ hpos (by simp [h0])
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        have hroot : q.IsRoot a := (Polynomial.mem_roots hq.1.ne_zero).mp ha
        obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
        rcases hq.1.isUnit_or_isUnit hr with hlin | hru
        · exact (Polynomial.irreducible_X_sub_C a).not_isUnit hlin
        · have hr0 : r ≠ 0 := hru.ne_zero
          have hdeg_eq : q.natDegree = 1 := by
            rw [hr, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hr0,
              Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hru, add_zero]
          exact hdeg1 hdeg_eq
  exact hcard_prod _ fun q hq ↦
    let ⟨hirr, hmon, _⟩ := (Polynomial.mem_normalizedFactors_iff hP).mp hq
    ⟨hirr, hmon⟩

end ArithmeticFunctions

/-! ### Fixed Divisor $\delta = \gcd_{k \ge 0} P(k)$ -/

section FixedDivisor

/-- The fixed divisor $\delta = \gcd_{k \ge 0} P(k)$ of an integer polynomial $P \in \mathbb{Z}[X]$,
defined as the nonnegative integer generator of the ideal in $\mathbb{Z}$ spanned by
$\{P(k) \mid k \in \mathbb{N}\}$. -/
noncomputable def fixedDivisor (P : ℤ[X]) : ℕ :=
  (Submodule.IsPrincipal.generator
    (Ideal.span (Set.range fun k : ℕ ↦ P.eval (k : ℤ)))).natAbs

/-- Definitional unfolding of `fixedDivisor`. -/
lemma fixedDivisor_def (P : ℤ[X]) :
    fixedDivisor P =
      (Submodule.IsPrincipal.generator
        (Ideal.span (Set.range fun k : ℕ ↦ P.eval (k : ℤ)))).natAbs := rfl

/-- Universal property of `fixedDivisor P`: a natural number $m$ divides `fixedDivisor P` if and
only if $m \mid P(k)$ for every natural number $k$. -/
theorem dvd_fixedDivisor_iff (P : ℤ[X]) (m : ℕ) :
    m ∣ fixedDivisor P ↔ ∀ k : ℕ, (m : ℤ) ∣ P.eval (k : ℤ) := by
  rw [fixedDivisor_def, ← Int.ofNat_dvd_left]
  set I : Ideal ℤ := Ideal.span (Set.range fun k : ℕ ↦ P.eval (k : ℤ))
  set g : ℤ := Submodule.IsPrincipal.generator I
  have hspan : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  constructor
  · intro hmg k
    have hkI : P.eval (k : ℤ) ∈ I := Ideal.subset_span ⟨k, rfl⟩
    rw [hspan, Ideal.mem_span_singleton] at hkI
    exact hmg.trans hkI
  · intro hall
    have hsub : I ≤ Ideal.span {(m : ℤ)} := by
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      exact Ideal.mem_span_singleton.mpr (hall k)
    have hgI : g ∈ I := Submodule.IsPrincipal.generator_mem I
    exact Ideal.mem_span_singleton.mp (hsub hgI)

/-- A nonzero integer polynomial has strictly positive fixed divisor. -/
theorem fixedDivisor_pos_of_ne_zero {P : ℤ[X]} (hP : P ≠ 0) : 0 < fixedDivisor P := by
  by_contra h0
  have hzero : fixedDivisor P = 0 := Nat.eq_zero_of_not_pos h0
  have hall : ∀ k : ℕ, P.eval (k : ℤ) = 0 := fun k ↦ by
    have hd := (dvd_fixedDivisor_iff P 0).mp (by rw [hzero]) k
    simpa using hd
  have hinf : (Set.range (Nat.cast : ℕ → ℤ)).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  have hfin : {x : ℤ | P.eval x = 0}.Finite := by
    refine (P.roots.toFinset.finite_toSet).subset fun x hx ↦ ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP,
      Polynomial.IsRoot.def]
    exact hx
  exact hinf (hfin.subset fun _ ⟨k, hk⟩ ↦ hk ▸ hall k)

/-- A prime $p$ divides `fixedDivisor P` if and only if $P$ vanishes identically modulo $p$,
i.e. `polyZeroCount P p = p`. -/
theorem prime_dvd_fixedDivisor_iff (P : ℤ[X]) {p : ℕ} (hp : p.Prime) :
    p ∣ fixedDivisor P ↔ polyZeroCount P p = p := by
  rw [dvd_fixedDivisor_iff, polyZeroCount_def]
  constructor
  · intro hall
    have hfilt :
        ((Finset.range p).filter fun k : ℕ ↦ (p : ℤ) ∣ P.eval (k : ℤ)) = Finset.range p := by
      rw [Finset.filter_eq_self]
      intro k _
      exact hall k
    rw [hfilt, Finset.card_range]
  · intro hcard k
    have hfilt :
        ((Finset.range p).filter fun j : ℕ ↦ (p : ℤ) ∣ P.eval (j : ℤ)) = Finset.range p :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_range]; omega)
    have hmod : k % p ∈ Finset.range p := Finset.mem_range.mpr (Nat.mod_lt k hp.pos)
    rw [← hfilt, Finset.mem_filter] at hmod
    have hcong : Int.castRingHom (ZMod p) (k : ℤ) =
        Int.castRingHom (ZMod p) ((k % p : ℕ) : ℤ) := by
      simp only [eq_intCast]
      rw [ZMod.intCast_eq_intCast_iff]
      exact_mod_cast (Nat.mod_modEq k p).symm
    have hev : ((P.eval (k : ℤ) : ℤ) : ZMod p) =
        ((P.eval ((k % p : ℕ) : ℤ) : ℤ) : ZMod p) := by
      change Int.castRingHom (ZMod p) (P.eval (k : ℤ)) =
        Int.castRingHom (ZMod p) (P.eval ((k % p : ℕ) : ℤ))
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval₂_at_apply, hcong]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      (hev.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hmod.2))

/-- If $\gcd(n, \delta) = 1$ and $p \mid n$ is prime, then $f_P(p) \le p - 1$. -/
theorem polyZeroCount_le_pred_of_coprime_fixedDivisor {P : ℤ[X]} {n p : ℕ}
    (hcop : Nat.Coprime n (fixedDivisor P)) (hp : p.Prime) (hpn : p ∣ n) :
    polyZeroCount P p ≤ p - 1 := by
  have hndvd : ¬ p ∣ fixedDivisor P := fun hd ↦
    hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpn hd)
  have hne : polyZeroCount P p ≠ p := mt (prime_dvd_fixedDivisor_iff P hp).mpr hndvd
  have hle : polyZeroCount P p ≤ p := polyZeroCount_le P p
  omega

/-- Concrete check: the fixed divisor of $X$ is $1$. -/
@[simp]
theorem fixedDivisor_X : fixedDivisor Polynomial.X = 1 := by
  refine Nat.eq_one_of_dvd_one ?_
  have h1 : (fixedDivisor Polynomial.X : ℤ) ∣ Polynomial.X.eval (1 : ℕ) :=
    (dvd_fixedDivisor_iff Polynomial.X (fixedDivisor Polynomial.X)).mp dvd_rfl 1
  exact Int.ofNat_dvd.mp (by simpa using h1)

/-- Concrete check: the fixed divisor of $X^2 + X + 2$ is $2$. -/
theorem fixedDivisor_X_sq_add_X_add_two : fixedDivisor (X ^ 2 + X + 2 : ℤ[X]) = 2 := by
  refine Nat.dvd_antisymm ?_ ?_
  · have h0 : (fixedDivisor (X ^ 2 + X + 2 : ℤ[X]) : ℤ) ∣ (X ^ 2 + X + 2 : ℤ[X]).eval (0 : ℕ) :=
      (dvd_fixedDivisor_iff _ _).mp dvd_rfl 0
    exact Int.ofNat_dvd.mp (by simpa using h0)
  · rw [dvd_fixedDivisor_iff]
    intro k
    have hev : (X ^ 2 + X + 2 : ℤ[X]).eval (k : ℤ) = (k : ℤ) * ((k : ℤ) + 1) + 2 := by
      simp [sq]; ring
    rw [hev]
    rcases Int.even_or_odd (k : ℤ) with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m * (2 * m + 1) + 1, by rw [hm]; ring⟩
    · exact ⟨(2 * m + 1) * (m + 1) + 1, by rw [hm]; ring⟩

end FixedDivisor

/-! ### Galois Root-Fixing Proportion, Prime Sets $P_k$, and Generalized Mertens Factor -/

section GaloisAndMertensDefs

/-- The proportion $q$ of permutations in the Galois group of $P$ over $\mathbb{Q}$ that fix a
given root $r$ of $P$ in a splitting extension $E / \mathbb{Q}$. -/
noncomputable def rootFixProportion (P : ℤ[X]) {E : Type*} [Field E] [Algebra ℚ E]
    [Fact (((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)]
    (r : (P.map (Int.castRingHom ℚ)).rootSet E) : ℝ :=
  (Nat.card {σ : (P.map (Int.castRingHom ℚ)).Gal //
      Polynomial.Gal.galActionHom (P.map (Int.castRingHom ℚ)) E σ r = r} : ℝ) /
    (Nat.card (P.map (Int.castRingHom ℚ)).Gal : ℝ)

/-- Definitional unfolding of `rootFixProportion`. -/
lemma rootFixProportion_def (P : ℤ[X]) {E : Type*} [Field E] [Algebra ℚ E]
    [Fact (((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)]
    (r : (P.map (Int.castRingHom ℚ)).rootSet E) :
    rootFixProportion P r =
      (Nat.card {σ : (P.map (Int.castRingHom ℚ)).Gal //
          Polynomial.Gal.galActionHom (P.map (Int.castRingHom ℚ)) E σ r = r} : ℝ) /
        (Nat.card (P.map (Int.castRingHom ℚ)).Gal : ℝ) := rfl

/-- The set $P_k$ of rational primes $p > \deg P$ for which $P \bmod p$ has exactly $k$ roots in
$\mathbb{F}_p$ counted with multiplicity. -/
def primeSetWithRootCount (P : ℤ[X]) (k : ℕ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ P.natDegree < p ∧ polyRootCountMod P p = k}

/-- Definitional unfolding of `primeSetWithRootCount`. -/
lemma primeSetWithRootCount_def (P : ℤ[X]) (k : ℕ) :
    primeSetWithRootCount P k =
      {p : ℕ | p.Prime ∧ P.natDegree < p ∧ polyRootCountMod P p = k} := rfl

/-- Membership criterion for `primeSetWithRootCount`. -/
@[simp]
lemma mem_primeSetWithRootCount_iff {P : ℤ[X]} {k p : ℕ} :
    p ∈ primeSetWithRootCount P k ↔ p.Prime ∧ P.natDegree < p ∧ polyRootCountMod P p = k := by
  rw [primeSetWithRootCount_def, Set.mem_ofPred_eq]

/-- The set of height-one primes of $\mathcal{O}_{\mathbb{Q}}$ corresponding to
`primeSetWithRootCount P k`. -/
def primeIdealSetWithRootCount (P : ℤ[X]) (k : ℕ) : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {𝔭 | Ideal.absNorm 𝔭.asIdeal ∈ primeSetWithRootCount P k}

/-- Definitional unfolding of `primeIdealSetWithRootCount`. -/
lemma primeIdealSetWithRootCount_def (P : ℤ[X]) (k : ℕ) :
    primeIdealSetWithRootCount P k =
      {𝔭 | Ideal.absNorm 𝔭.asIdeal ∈ primeSetWithRootCount P k} := rfl

/-- Membership criterion for `primeIdealSetWithRootCount`. -/
@[simp]
lemma mem_primeIdealSetWithRootCount_iff {P : ℤ[X]} {k : ℕ} {𝔭 : HeightOneSpectrum (𝓞 ℚ)} :
    𝔭 ∈ primeIdealSetWithRootCount P k ↔
      Ideal.absNorm 𝔭.asIdeal ∈ primeSetWithRootCount P k := by
  rw [primeIdealSetWithRootCount_def, Set.mem_ofPred_eq]

/-- The local Euler factor $(1 - d / p)(1 - 1 / p)^{-d}$ for a prime $p > d$, extended by $1$
elsewhere. -/
noncomputable def mertensGenTerm (d p : ℕ) : ℝ :=
  if p.Prime ∧ d < p then
    (1 - (d : ℝ) / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ (-(d : ℤ))
  else 1

/-- Definitional unfolding of `mertensGenTerm`. -/
lemma mertensGenTerm_def (d p : ℕ) :
    mertensGenTerm d p =
      if p.Prime ∧ d < p then
        (1 - (d : ℝ) / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ (-(d : ℤ))
      else 1 := rfl

/-- Evaluation of `mertensGenTerm` at a prime $p > d$. -/
@[simp]
lemma mertensGenTerm_of_prime_of_lt {d p : ℕ} (hp : p.Prime) (hdp : d < p) :
    mertensGenTerm d p = (1 - (d : ℝ) / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ (-(d : ℤ)) :=
  ite_eq_left ⟨hp, hdp⟩

/-- `mertensGenTerm` equals $1$ at non-primes or primes $p \le d$. -/
lemma mertensGenTerm_of_not {d p : ℕ} (h : ¬ (p.Prime ∧ d < p)) :
    mertensGenTerm d p = 1 :=
  ite_eq_right h

/-- The convergent infinite product $\mathcal{G}_d = \prod_{p > d} (1 - d / p)(1 - 1 / p)^{-d}$. -/
noncomputable def mertensGenFactor (d : ℕ) : ℝ :=
  ∏' p : ℕ, mertensGenTerm d p

/-- Definitional unfolding of `mertensGenFactor`. -/
lemma mertensGenFactor_def (d : ℕ) :
    mertensGenFactor d = ∏' p : ℕ, mertensGenTerm d p := rfl

end GaloisAndMertensDefs

end Papers.arxiv_2211_10644
