module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anwesh Ray, "Diophantine equations of the
   form $Y^n=f(X)$ over function fields", arXiv:2207.03080v1, https://arxiv.org/abs/2207.03080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Pole-Order Valuations and Constancy over Multivariate Polynomial Rings

This module formalizes Section 2 (valuations and the core equation $f^q - g^q = c$) and Section 4
(constancy of polynomial solutions to $Y^q = f(X)$ in $K[T_1, \dots, T_r]$) of Anwesh Ray,
*Diophantine equations of the form $Y^n=f(X)$ over function fields* (`arXiv:2207.03080v1`).

## Main declarations

- `Papers.«arxiv-2207.03080».IsLiteralDiscreteVal`,
  `Papers.«arxiv-2207.03080».literalDiscreteVal_eq_zero_of_ne_zero`: the literal valuation axioms
  and proof that condition (5) collapses $d$ to $0$ on every ring.
- `Papers.«arxiv-2207.03080».IsPoleOrderVal`, `Papers.«arxiv-2207.03080».nonposSubring`,
  `Papers.«arxiv-2207.03080».dvd_le_of_ne_zero`, `Papers.«arxiv-2207.03080».lemma_2_1`,
  `Papers.«arxiv-2207.03080».lemma_2_1_eq_zero_of_const`,
  `Papers.«arxiv-2207.03080».lemma_2_1_counterexample_c_zero`: repaired pole-order valuation
  axioms, nonpositive subring, counterexample at $c = 0$, and the $c \neq 0$ bound for
  $f^q - g^q = c$.
- `Papers.«arxiv-2207.03080».mvPolyVarDeg`,
  `Papers.«arxiv-2207.03080».isPoleOrderVal_mvPolyVarDeg`,
  `Papers.«arxiv-2207.03080».forall_mvPolyVarDeg_le_zero_iff_mem_range_C`,
  `Papers.«arxiv-2207.03080».theorem_4_1_mvPolynomial`, `Papers.«arxiv-2207.03080».theorem_4_1`,
  `Papers.«arxiv-2207.03080».theorem_4_1_pow_cor_mvPolynomial`,
  `Papers.«arxiv-2207.03080».theorem_4_1_pow_cor`,
  `Papers.«arxiv-2207.03080».theorem_4_1_pow_cor_counterexample`: coordinate-wise pole-order
  valuations on `MvPolynomial σ K`, constancy of solutions to $Y^q = f(X)$ and $Y^n = f(X)$, and
  counterexample for the un-repaired power corollary (`main.tex:250`).

## Source correspondence

- Definition 2.1(1)–(5):
  `IsLiteralDiscreteVal`, `IsPoleOrderVal`, `nonposSubring`, `dvd_le_of_ne_zero`.
- Lemma 2.2 (equation (2.1)):
  `lemma_2_1_counterexample_c_zero`, `lemma_2_1`, `lemma_2_1_mem_nonposSubring`,
  `lemma_2_1_eq_zero_of_const`.
- Theorem 4.1 and Introduction power corollary
  (`main.tex:250`): `mvPolyVarDeg`, `isPoleOrderVal_mvPolyVarDeg`,
  `forall_mvPolyVarDeg_le_zero_iff_mem_range_C`, `theorem_4_1_mvPolynomial`, `theorem_4_1`,
  `theorem_4_1_pow_cor_mvPolynomial`, `theorem_4_1_pow_cor`, `theorem_4_1_pow_cor_counterexample`
  (stated without redundant `2 ≤ t` or `∀ i, 0 < n i`, since
  `∃ i₀ j₀ : Fin t, i₀ ≠ j₀ ∧ ¬ q ∣ n i₀ ∧ ¬ q ∣ n j₀` entails `2 ≤ t` and `0 < n i₀, n j₀`,
  strictly generalizing the remaining exponents).

## Formalization notes

- In Definition 2.1(5), the literal strict inequality
  $d(f) < d(g) \implies d(f + g) = d(f)$ forces $d(x) = 0$ for all $x \in A$
  (`literalDiscreteVal_eq_zero_of_ne_zero`). The repaired condition used throughout the paper's
  proofs is $d(g) < d(f) \implies d(f + g) = d(f)$ (`IsPoleOrderVal`).
- In Lemma 2.2, the conclusion $d(f), d(g) \le d(c)$ fails when $c = 0$
  (`lemma_2_1_counterexample_c_zero`); the repaired statement adds $c \neq 0$.
- In the Introduction polynomial power corollary (`main.tex:250`), the literal text writes
  $X^n = f(X)$ (leaving $Y$ unconstrained) and claims constancy whenever $n > 1$ is not a power
  of $\ell$. Even for $Y^n = f(X)$, over $\mathbb{F}_3[T_0]$ with $f(X) = X^2(X - 1)^2$, every
  $n = 2 \cdot 3^r$ ($r \ge 0$) is not a power of $3$ and admits the non-constant solution
  $(T_0^{3^r}, T_0(T_0 - 1))$ (`theorem_4_1_pow_cor_counterexample`); the sharp repair requires
  a prime factor $q \neq \ell$ of $n$ failing to divide at least two exponents $m_{i_0}, m_{j_0}$
  (`theorem_4_1_pow_cor_mvPolynomial`, `theorem_4_1_pow_cor`).
-/

public section

namespace Papers.arxiv_2207_03080

section LiteralDiscreteVal

/-- The literal discrete-valuation axioms with strict-minimum ultrametric dominance
`d f < d g → d (f + g) = d f`. -/
structure IsLiteralDiscreteVal {A : Type*} [Ring A] (d : A → ℤ) : Prop where
  /-- Values of `d` are non-negative. -/
  nonneg : ∀ f, 0 ≤ d f
  /-- The multiplicative identity has value zero. -/
  map_one : d 1 = 0
  /-- Valuation of a product of nonzero elements is additive. -/
  map_mul : ∀ {f g}, f ≠ 0 → g ≠ 0 → d (f * g) = d f + d g
  /-- Ultrametric inequality for addition. -/
  map_add_le : ∀ f g, d (f + g) ≤ max (d f) (d g)
  /-- Strict-minimum dominance condition (which collapses `d` to zero). -/
  map_add_of_lt : ∀ {f g}, d f < d g → d (f + g) = d f

/-- Characterization of `IsLiteralDiscreteVal` in terms of its five axioms. -/
theorem isLiteralDiscreteVal_iff {A : Type*} [Ring A] {d : A → ℤ} :
    IsLiteralDiscreteVal d ↔
      (∀ f, 0 ≤ d f) ∧ d 1 = 0 ∧ (∀ {f g}, f ≠ 0 → g ≠ 0 → d (f * g) = d f + d g) ∧
        (∀ f g, d (f + g) ≤ max (d f) (d g)) ∧ (∀ {f g}, d f < d g → d (f + g) = d f) :=
  ⟨fun h ↦ ⟨h.nonneg, h.map_one, h.map_mul, h.map_add_le, h.map_add_of_lt⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

private theorem literalDiscreteVal_eq_zero_of_nontrivial {A : Type*} [Ring A] [Nontrivial A]
    {d : A → ℤ} (hd : IsLiteralDiscreteVal d) (g : A) : d g = 0 := by
  have hneg1 : (-1 : A) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hdneg1_mul : d ((-1 : A) * (-1 : A)) = d (-1 : A) + d (-1 : A) :=
    hd.map_mul hneg1 hneg1
  rw [neg_mul_neg, mul_one, hd.map_one] at hdneg1_mul
  have hdneg1 : d (-1 : A) = 0 := by omega
  by_contra hg0
  have hgpos : 0 < d g := lt_of_le_of_ne (hd.nonneg g) (Ne.symm hg0)
  have hlt : d (-1 : A) < d g := hdneg1.symm ▸ hgpos
  have hsub : d (-1 + g) = 0 := (hd.map_add_of_lt hlt).trans hdneg1
  have hle : d g ≤ max (d 1) (d (-1 + g)) := by
    have heq : (1 : A) + (-1 + g) = g := by abel
    simpa [heq] using hd.map_add_le 1 (-1 + g)
  rw [hd.map_one, hsub, max_self] at hle
  omega

/-- Any function satisfying `IsLiteralDiscreteVal` on a ring vanishes on every nonzero element. -/
theorem literalDiscreteVal_eq_zero_of_ne_zero {A : Type*} [Ring A] {d : A → ℤ}
    (hd : IsLiteralDiscreteVal d) {x : A} (hx : x ≠ 0) : d x = 0 := by
  have : Nontrivial A := nontrivial_of_ne x 0 hx
  exact literalDiscreteVal_eq_zero_of_nontrivial hd x

/-- Any function satisfying `IsLiteralDiscreteVal` on a ring vanishes identically. -/
theorem literalDiscreteVal_eq_zero {A : Type*} [Ring A] {d : A → ℤ}
    (hd : IsLiteralDiscreteVal d) (x : A) : d x = 0 := by
  rcases subsingleton_or_nontrivial A with hsub | _
  · rw [Subsingleton.elim x 1, hd.map_one]
  · exact literalDiscreteVal_eq_zero_of_nontrivial hd x

end LiteralDiscreteVal

section PoleOrderVal

/-- Pole-order valuation axioms on a commutative ring, with the corrected strict-maximum
ultrametric equality `d g < d f → d (f + g) = d f`. -/
structure IsPoleOrderVal {A : Type*} [CommRing A] (d : A → ℤ) : Prop where
  /-- Values of `d` are non-negative. -/
  nonneg : ∀ f, 0 ≤ d f
  /-- The multiplicative identity has value zero. -/
  map_one : d 1 = 0
  /-- Valuation of a product of nonzero elements is additive. -/
  map_mul : ∀ {f g}, f ≠ 0 → g ≠ 0 → d (f * g) = d f + d g
  /-- Ultrametric inequality for addition. -/
  map_add_le : ∀ f g, d (f + g) ≤ max (d f) (d g)
  /-- Strict-maximum ultrametric equality. -/
  map_add_of_gt : ∀ {f g}, d g < d f → d (f + g) = d f

/-- Characterization of `IsPoleOrderVal` in terms of its five axioms. -/
theorem isPoleOrderVal_iff {A : Type*} [CommRing A] {d : A → ℤ} :
    IsPoleOrderVal d ↔
      (∀ f, 0 ≤ d f) ∧ d 1 = 0 ∧ (∀ {f g}, f ≠ 0 → g ≠ 0 → d (f * g) = d f + d g) ∧
        (∀ f g, d (f + g) ≤ max (d f) (d g)) ∧ (∀ {f g}, d g < d f → d (f + g) = d f) :=
  ⟨fun h ↦ ⟨h.nonneg, h.map_one, h.map_mul, h.map_add_le, h.map_add_of_gt⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Every pole-order valuation sends `0` to `0`, proved automatically from non-negativity,
`d 1 = 0`, and strict-maximum ultrametric equality. -/
theorem isPoleOrderVal_zero_eq_zero {A : Type*} [CommRing A] {d : A → ℤ}
    (hd : IsPoleOrderVal d) : d 0 = 0 := by
  by_contra h0
  have hpos : d 1 < d 0 := by
    rw [hd.map_one]
    exact lt_of_le_of_ne (hd.nonneg 0) (Ne.symm h0)
  have hadd : d ((0 : A) + 1) = d 0 := hd.map_add_of_gt hpos
  rw [zero_add, hd.map_one] at hadd
  exact h0 hadd.symm

/-- Every pole-order valuation is invariant under negation. -/
theorem isPoleOrderVal_neg_eq {A : Type*} [CommRing A] {d : A → ℤ}
    (hd : IsPoleOrderVal d) (f : A) : d (-f) = d f := by
  by_cases hf : f = 0
  · subst hf; simp
  · have : Nontrivial A := nontrivial_of_ne f 0 hf
    have hneg1 : (-1 : A) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hmul : d ((-1 : A) * (-1 : A)) = d (-1 : A) + d (-1 : A) :=
      hd.map_mul hneg1 hneg1
    rw [neg_mul_neg, mul_one, hd.map_one] at hmul
    have hdneg1 : d (-1 : A) = 0 := by omega
    rw [show -f = (-1 : A) * f by ring, hd.map_mul hneg1 hf, hdneg1, zero_add]

/-- Ultrametric inequality for subtraction under a pole-order valuation. -/
theorem isPoleOrderVal_sub_le {A : Type*} [CommRing A] {d : A → ℤ}
    (hd : IsPoleOrderVal d) (f g : A) : d (f - g) ≤ max (d f) (d g) := by
  rw [sub_eq_add_neg, ← isPoleOrderVal_neg_eq hd g]
  exact hd.map_add_le f (-g)

/-- Valuation of a natural-number power of a nonzero element in a ring without zero divisors. -/
theorem isPoleOrderVal_pow_eq {A : Type*} [CommRing A] [NoZeroDivisors A] {d : A → ℤ}
    (hd : IsPoleOrderVal d) {f : A} (hf : f ≠ 0) (n : ℕ) : d (f ^ n) = (n : ℤ) * d f := by
  induction n with
  | zero => simp [hd.map_one]
  | succ n ih =>
    rw [pow_succ, hd.map_mul (pow_ne_zero n hf) hf, ih, Nat.cast_succ]
    ring

/-- Divisibility into a nonzero element is monotone for a pole-order valuation. -/
theorem dvd_le_of_ne_zero {A : Type*} [CommRing A] {d : A → ℤ} (hd : IsPoleOrderVal d)
    {f g : A} (hg : g ≠ 0) (hfg : f ∣ g) : d f ≤ d g := by
  obtain ⟨h, rfl⟩ := hfg
  have hf : f ≠ 0 := left_ne_zero_of_mul hg
  have hh : h ≠ 0 := right_ne_zero_of_mul hg
  rw [hd.map_mul hf hh]
  have := hd.nonneg h
  omega

/-- The subring `A₀ = {a ∈ A | d a ≤ 0}` of elements of non-positive pole order. -/
def nonposSubring {A : Type*} [CommRing A] (d : A → ℤ) (hd : IsPoleOrderVal d) : Subring A where
  carrier := {a : A | d a ≤ 0}
  zero_mem' := by simp [isPoleOrderVal_zero_eq_zero hd]
  one_mem' := by simp [hd.map_one]
  add_mem' {a b} ha hb := by
    change d a ≤ 0 at ha
    change d b ≤ 0 at hb
    change d (a + b) ≤ 0
    have := hd.map_add_le a b
    omega
  neg_mem' {a} ha := by
    change d a ≤ 0 at ha
    change d (-a) ≤ 0
    simpa [isPoleOrderVal_neg_eq hd] using ha
  mul_mem' {a b} ha hb := by
    change d a ≤ 0 at ha
    change d b ≤ 0 at hb
    change d (a * b) ≤ 0
    by_cases ha0 : a = 0
    · simp [ha0, isPoleOrderVal_zero_eq_zero hd]
    · by_cases hb0 : b = 0
      · simp [hb0, isPoleOrderVal_zero_eq_zero hd]
      · rw [hd.map_mul ha0 hb0]
        omega

/-- Definitional characterization of the carrier of `nonposSubring`. -/
theorem nonposSubring_def {A : Type*} [CommRing A] (d : A → ℤ) (hd : IsPoleOrderVal d) :
    (nonposSubring d hd : Set A) = {a : A | d a ≤ 0} := by
  rfl

/-- Membership characterization for `nonposSubring`. -/
@[simp, grind =]
theorem mem_nonposSubring_iff {A : Type*} [CommRing A] (d : A → ℤ) (hd : IsPoleOrderVal d)
    {a : A} : a ∈ nonposSubring d hd ↔ d a ≤ 0 := by
  rfl

/-- Elements of `nonposSubring` are precisely the elements of valuation zero. -/
theorem mem_nonposSubring_iff_eq_zero {A : Type*} [CommRing A] (d : A → ℤ) (hd : IsPoleOrderVal d)
    {a : A} : a ∈ nonposSubring d hd ↔ d a = 0 := by
  rw [mem_nonposSubring_iff]
  exact ⟨fun h ↦ le_antisymm h (hd.nonneg a), fun h ↦ h.le⟩

/-- Counterexample showing that the bound on `f ^ q - g ^ q = c` fails when `c = 0`:
on `(ZMod 3)[X]` with degree valuation and `q = 2`, `X ^ 2 - X ^ 2 = 0` has `0 ∈ nonposSubring`
but `d X = 1 > 0 = d 0`. -/
theorem lemma_2_1_counterexample_c_zero :
    let d : Polynomial (ZMod 3) → ℤ := fun p ↦ if p = 0 then 0 else (p.natDegree : ℤ)
    ∃ (hd : IsPoleOrderVal d) (q : ℕ) (f g c : Polynomial (ZMod 3)),
      q.Prime ∧ q ≠ 3 ∧ f ^ q - g ^ q = c ∧
        c ∈ nonposSubring d hd ∧ ¬ d f ≤ d c ∧ f ∉ nonposSubring d hd := by
  intro d
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hd_eq : ∀ u : Polynomial (ZMod 3), d u = (u.natDegree : ℤ) := fun u ↦ by
    dsimp [d]
    split_ifs with hu
    · simp [hu]
    · rfl
  have hd : IsPoleOrderVal d :=
    { nonneg := fun p ↦ by rw [hd_eq]; exact Int.natCast_nonneg _
      map_one := by simp [hd_eq]
      map_mul := fun {p r} hp hr ↦ by
        simp only [hd_eq, Polynomial.natDegree_mul hp hr]
        exact Nat.cast_add _ _
      map_add_le := fun p r ↦ by
        simp only [hd_eq]
        exact_mod_cast Polynomial.natDegree_add_le p r
      map_add_of_gt := fun {p r} hlt ↦ by
        simp only [hd_eq, Nat.cast_lt, Nat.cast_inj] at hlt ⊢
        exact Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt }
  refine ⟨hd, 2, Polynomial.X, Polynomial.X, 0, Nat.prime_two, by decide, sub_self _, ?_, ?_, ?_⟩
  · simp
  · simp [hd_eq]
  · simp [hd_eq]

private lemma isPoleOrderVal_natCast_eq_zero {A : Type*} [CommRing A] {d : A → ℤ}
    (hd : IsPoleOrderVal d) (n : ℕ) : d (n : A) = 0 := by
  refine le_antisymm ?_ (hd.nonneg _)
  induction n with
  | zero => simpa using (isPoleOrderVal_zero_eq_zero hd).le
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (hd.map_add_le (n : A) 1).trans (max_le ih hd.map_one.le)

private lemma isPoleOrderVal_sum_lt {ι A : Type*} [CommRing A] {d : A → ℤ}
    (hd : IsPoleOrderVal d) (s : Finset ι) (t : ι → A) {b : ℤ} (hb : 0 < b)
    (ht : ∀ i ∈ s, d (t i) < b) : d (∑ i ∈ s, t i) < b := by
  classical
  induction s using Finset.induction with
  | empty => simpa [isPoleOrderVal_zero_eq_zero hd] using hb
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hlt1 : d (t a) < b := ht a (Finset.mem_insert_self a s)
    have hlt2 : d (∑ i ∈ s, t i) < b :=
      ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
    exact (hd.map_add_le _ _).trans_lt (max_lt hlt1 hlt2)

private lemma lemma_2_1_left {ℓ : ℕ} [Fact ℓ.Prime] {A : Type*} [CommRing A] [IsDomain A]
    [CharP A ℓ] {q : ℕ} (hq : q.Prime) (hqℓ : q ≠ ℓ) {d : A → ℤ} (hd : IsPoleOrderVal d)
    {f g c : A} (hc : c ≠ 0) (heq : f ^ q - g ^ q = c) : d f ≤ d c := by
  by_contra hlt
  push Not at hlt
  set e : A := f - g
  have he_dvd : e ∣ c := by
    rw [← heq]
    exact sub_dvd_pow_sub_pow f g q
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at he_dvd
    exact hc he_dvd
  have hde : d e ≤ d c := dvd_le_of_ne_zero hd hc he_dvd
  have hde_lt_f : d e < d f := lt_of_le_of_lt hde hlt
  have hdg : d g = d f := by
    have heqg : g = f + (-e) := by simp [e]
    have hdnege : d (-e) < d f := by rwa [isPoleOrderVal_neg_eq hd]
    rw [heqg]
    exact hd.map_add_of_gt hdnege
  have hlt_g : d c < d g := hdg.symm ▸ hlt
  have hde_lt_g : d e < d g := lt_of_le_of_lt hde hlt_g
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, isPoleOrderVal_zero_eq_zero hd] at hlt_g
    exact not_lt_of_ge (hd.nonneg c) hlt_g
  have hqA0 : (q : A) ≠ 0 := by
    intro hq0
    rw [CharP.cast_eq_zero_iff A ℓ q] at hq0
    exact hqℓ ((Nat.prime_dvd_prime_iff_eq Fact.out hq).mp hq0).symm
  have hfe : f = e + g := by simp [e]
  have hbin : c = e * g ^ (q - 1) * (q : A) +
      ∑ i ∈ Finset.Ico 2 (q + 1), e ^ i * g ^ (q - i) * ((q.choose i : ℕ) : A) := by
    rw [← heq, hfe, add_pow]
    have hsplit : Finset.range (q + 1) = insert 0 (insert 1 (Finset.Ico 2 (q + 1))) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have hq2 : 2 ≤ q := hq.two_le
      omega
    rw [hsplit, Finset.sum_insert, Finset.sum_insert]
    · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        pow_one, Nat.choose_one_right]
      ring
    · simp
    · simp
  have hmain_ne : e * g ^ (q - 1) * (q : A) ≠ 0 :=
    mul_ne_zero (mul_ne_zero he0 (pow_ne_zero (q - 1) hg0)) hqA0
  have hdmain : d (e * g ^ (q - 1) * (q : A)) = d e + ((q - 1 : ℕ) : ℤ) * d g := by
    rw [hd.map_mul (mul_ne_zero he0 (pow_ne_zero (q - 1) hg0)) hqA0,
      isPoleOrderVal_natCast_eq_zero hd, add_zero,
      hd.map_mul he0 (pow_ne_zero (q - 1) hg0), isPoleOrderVal_pow_eq hd hg0 (q - 1)]
  have hdmain_pos : 0 < d (e * g ^ (q - 1) * (q : A)) := by
    rw [hdmain]
    have hq2 : 1 ≤ q - 1 := by have := hq.two_le; omega
    have h1 : 0 ≤ d e := hd.nonneg e
    have h2 : 0 < d g := lt_of_le_of_lt (hd.nonneg c) hlt_g
    have h3 : (1 : ℤ) ≤ ((q - 1 : ℕ) : ℤ) := by exact_mod_cast hq2
    nlinarith
  have hdsum_lt : d (∑ i ∈ Finset.Ico 2 (q + 1), e ^ i * g ^ (q - i) * ((q.choose i : ℕ) : A)) <
      d (e * g ^ (q - 1) * (q : A)) := by
    refine isPoleOrderVal_sum_lt hd _ _ hdmain_pos fun i hi ↦ ?_
    simp only [Finset.mem_Ico] at hi
    rcases hi with ⟨hi2, hiq⟩
    by_cases hterm0 : e ^ i * g ^ (q - i) * ((q.choose i : ℕ) : A) = 0
    · rwa [hterm0, isPoleOrderVal_zero_eq_zero hd]
    · have hch0 : ((q.choose i : ℕ) : A) ≠ 0 := right_ne_zero_of_mul hterm0
      have hprod0 : e ^ i * g ^ (q - i) ≠ 0 := left_ne_zero_of_mul hterm0
      rw [hd.map_mul hprod0 hch0, isPoleOrderVal_natCast_eq_zero hd, add_zero,
        hd.map_mul (pow_ne_zero i he0) (pow_ne_zero (q - i) hg0),
        isPoleOrderVal_pow_eq hd he0 i, isPoleOrderVal_pow_eq hd hg0 (q - i), hdmain]
      have hi1 : (1 : ℤ) ≤ (i : ℤ) - 1 := by omega
      have hi_le : i ≤ q := by omega
      have hqi : ((q - i : ℕ) : ℤ) = (q : ℤ) - (i : ℤ) := by omega
      have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by have := hq.two_le; omega
      rw [hqi, hq1]
      nlinarith
  have hdc : d c = d (e * g ^ (q - 1) * (q : A)) := by
    rw [hbin]
    exact hd.map_add_of_gt hdsum_lt
  rw [hdmain] at hdc
  have hq2 : 1 ≤ q - 1 := by have := hq.two_le; omega
  have hq1 : (1 : ℤ) ≤ ((q - 1 : ℕ) : ℤ) := by exact_mod_cast hq2
  have hde0 : 0 ≤ d e := hd.nonneg e
  have hdg0 : 0 ≤ d g := hd.nonneg g
  have hge : d g ≤ d c := by
    rw [hdc]
    nlinarith
  exact (not_lt_of_ge hge) hlt_g

/-- Pole-order valuation bound for `f ^ q - g ^ q = c` when `c ≠ 0` and `q ≠ ℓ` is prime:
both `d f` and `d g` are bounded above by `d c`. -/
theorem lemma_2_1 {ℓ : ℕ} [Fact ℓ.Prime] {A : Type*} [CommRing A] [IsDomain A] [CharP A ℓ]
    {q : ℕ} (hq : q.Prime) (hqℓ : q ≠ ℓ) {d : A → ℤ} (hd : IsPoleOrderVal d)
    {f g c : A} (hc : c ≠ 0) (heq : f ^ q - g ^ q = c) : d f ≤ d c ∧ d g ≤ d c := by
  refine ⟨lemma_2_1_left hq hqℓ hd hc heq, ?_⟩
  have heq' : g ^ q - f ^ q = -c := by rw [← heq]; ring
  have hc' : -c ≠ 0 := neg_ne_zero.mpr hc
  have := lemma_2_1_left hq hqℓ hd hc' heq'
  rwa [isPoleOrderVal_neg_eq hd] at this

/-- When `c ≠ 0` lies in `nonposSubring d hd`, any solution `(f, g)` to `f ^ q - g ^ q = c` also
lies in `nonposSubring d hd`. -/
theorem lemma_2_1_mem_nonposSubring {ℓ : ℕ} [Fact ℓ.Prime] {A : Type*} [CommRing A] [IsDomain A]
    [CharP A ℓ] {q : ℕ} (hq : q.Prime) (hqℓ : q ≠ ℓ) {d : A → ℤ} (hd : IsPoleOrderVal d)
    {f g c : A} (hc : c ≠ 0) (heq : f ^ q - g ^ q = c) (hcmem : c ∈ nonposSubring d hd) :
    f ∈ nonposSubring d hd ∧ g ∈ nonposSubring d hd := by
  have ⟨hf, hg⟩ := lemma_2_1 hq hqℓ hd hc heq
  rw [mem_nonposSubring_iff] at hcmem ⊢
  exact ⟨hf.trans hcmem, hg.trans hcmem⟩

/-- When `c ≠ 0` and `d c = 0`, any solution `(f, g)` to `f ^ q - g ^ q = c` satisfies
`d f = 0` and `d g = 0`. -/
theorem lemma_2_1_eq_zero_of_const {ℓ : ℕ} [Fact ℓ.Prime] {A : Type*} [CommRing A] [IsDomain A]
    [CharP A ℓ] {q : ℕ} (hq : q.Prime) (hqℓ : q ≠ ℓ) {d : A → ℤ} (hd : IsPoleOrderVal d)
    {f g c : A} (hc : c ≠ 0) (heq : f ^ q - g ^ q = c) (hdc : d c = 0) :
    d f = 0 ∧ d g = 0 := by
  have ⟨hf, hg⟩ := lemma_2_1 hq hqℓ hd hc heq
  exact ⟨le_antisymm (hf.trans_eq hdc) (hd.nonneg f),
    le_antisymm (hg.trans_eq hdc) (hd.nonneg g)⟩

end PoleOrderVal

section MvPolynomialConstancy

/-- Degree of a multivariate polynomial in variable `i`, cast to `ℤ` as a pole-order valuation. -/
noncomputable def mvPolyVarDeg {K : Type*} [CommRing K] {σ : Type*} (i : σ)
    (g : MvPolynomial σ K) : ℤ :=
  ((g.degreeOf i : ℕ) : ℤ)

/-- Definitional unfolding of `mvPolyVarDeg`. -/
theorem mvPolyVarDeg_def {K : Type*} [CommRing K] {σ : Type*} :
    (mvPolyVarDeg : σ → MvPolynomial σ K → ℤ) = fun i g ↦ ((g.degreeOf i : ℕ) : ℤ) := by
  rfl

/-- Evaluation formula for `mvPolyVarDeg`. -/
@[simp, grind =]
theorem mvPolyVarDeg_apply {K : Type*} [CommRing K] {σ : Type*}
    (i : σ) (g : MvPolynomial σ K) : mvPolyVarDeg i g = ((g.degreeOf i : ℕ) : ℤ) := by
  rfl

/-- On `MvPolynomial σ K` over an integral domain `K`, `mvPolyVarDeg i` is a pole-order valuation
for every variable `i : σ`. -/
theorem isPoleOrderVal_mvPolyVarDeg {K : Type*} [CommRing K] [IsDomain K] {σ : Type*} (i : σ) :
    IsPoleOrderVal (mvPolyVarDeg i : MvPolynomial σ K → ℤ) where
  nonneg g := Int.natCast_nonneg _
  map_one := by simp [mvPolyVarDeg_apply]
  map_mul {f g} hf hg := by
    simp only [mvPolyVarDeg_apply, MvPolynomial.degreeOf_mul_eq hf hg, Nat.cast_add]
  map_add_le f g := by
    simp only [mvPolyVarDeg_apply]
    exact_mod_cast MvPolynomial.degreeOf_add_le i f g
  map_add_of_gt {f g} hlt := by
    simp only [mvPolyVarDeg_apply, Nat.cast_lt, Nat.cast_inj] at hlt ⊢
    exact MvPolynomial.degreeOf_add_eq_of_degreeOf_lt hlt

/-- A multivariate polynomial has non-positive degree in every variable if and only if it is a
constant polynomial. -/
theorem forall_mvPolyVarDeg_le_zero_iff_mem_range_C {K : Type*} [CommRing K] {σ : Type*}
    {g : MvPolynomial σ K} : (∀ i, mvPolyVarDeg i g ≤ 0) ↔ g ∈ Set.range MvPolynomial.C := by
  classical
  constructor
  · intro h
    have hdeg0 : g.degrees = 0 := by
      ext i
      have hi : g.degreeOf i = 0 := by
        have := h i
        simp only [mvPolyVarDeg_apply] at this
        omega
      simpa [MvPolynomial.degreeOf_def] using hi
    have hsup : g.support ⊆ {0} :=
      MvPolynomial.degrees_eq_zero_iff_support_subset_zero.mp hdeg0
    refine ⟨g.coeff 0, ?_⟩
    ext m
    by_cases hm : m = 0
    · subst hm; simp
    · have hnot : m ∉ g.support := fun hmem ↦ hm (Finset.mem_singleton.mp (hsup hmem))
      rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm),
        MvPolynomial.notMem_support_iff.mp hnot]
  · rintro ⟨c, rfl⟩ i
    simp [mvPolyVarDeg_apply]

private lemma exists_nat_mul_eq_mul_add_one {m q : ℕ} (hq : 1 < q) (hmq : Nat.Coprime m q) :
    ∃ a b : ℕ, a * m = b * q + 1 := by
  have : NeZero q := ⟨by omega⟩
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime m hmq
  let a : ℕ := ((u⁻¹ : (ZMod q)ˣ) : ZMod q).val
  have hmod_cast : ((a * m : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]
    change ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((u : (ZMod q)ˣ) : ZMod q) = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hmod : (a * m) % q = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' (a * m) 1 q).mp hmod_cast
    rwa [Nat.mod_eq_of_lt hq] at this
  refine ⟨a, (a * m) / q, ?_⟩
  have hdiv := Nat.div_add_mod (a * m) q
  rw [hmod] at hdiv
  linarith

private lemma exists_unit_mul_pow_of_pow_mul_eq_pow {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {x y c : R} {m q : ℕ} (hq : 1 < q) (hmq : Nat.Coprime m q)
    (hxy : IsCoprime x y) (heq : x ^ m * y = c ^ q) :
    ∃ (v : Rˣ) (f : R), x = (v : R) * f ^ q := by
  by_cases hx0 : x = 0
  · subst hx0
    refine ⟨1, 0, ?_⟩
    simp [show q ≠ 0 by omega]
  let _ : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
  have hcop : IsCoprime (x ^ m) y := hxy.pow_left
  have hgcd : IsUnit (GCDMonoid.gcd (x ^ m) y) := by
    obtain ⟨r, s, hrs⟩ := hcop
    exact isUnit_of_dvd_one
      (hrs ▸ dvd_add (dvd_mul_of_dvd_right (GCDMonoid.gcd_dvd_left _ _) r)
        (dvd_mul_of_dvd_right (GCDMonoid.gcd_dvd_right _ _) s))
  obtain ⟨d, w, hdw⟩ := exists_associated_pow_of_mul_eq_pow hgcd heq
  obtain ⟨a, b, hab⟩ := exists_nat_mul_eq_mul_add_one hq hmq
  have hpow : (x ^ b) ^ q * x = ((w ^ a : Rˣ) : R) * (d ^ a) ^ q := by
    calc
      (x ^ b) ^ q * x = x ^ (b * q + 1) := by rw [← pow_mul, pow_succ]
      _ = x ^ (a * m) := by rw [hab]
      _ = (x ^ m) ^ a := by rw [mul_comm, pow_mul]
      _ = (d ^ q * (w : R)) ^ a := by rw [← hdw]
      _ = ((w ^ a : Rˣ) : R) * (d ^ a) ^ q := by
        rw [mul_pow, mul_comm, ← pow_mul, ← pow_mul, mul_comm q a, Units.val_pow_eq_pow_val]
  have hdvd_pow : (x ^ b) ^ q ∣ (d ^ a) ^ q := by
    refine ⟨x * ((w⁻¹ ^ a : Rˣ) : R), ?_⟩
    calc
      (d ^ a) ^ q = (d ^ a) ^ q * (((w ^ a * w⁻¹ ^ a : Rˣ) : R)) := by
        rw [← mul_pow, mul_inv_cancel, one_pow, Units.val_one, mul_one]
      _ = (((w ^ a : Rˣ) : R) * (d ^ a) ^ q) * ((w⁻¹ ^ a : Rˣ) : R) := by
        rw [Units.val_mul]; ring
      _ = ((x ^ b) ^ q * x) * ((w⁻¹ ^ a : Rˣ) : R) := by rw [hpow]
      _ = (x ^ b) ^ q * (x * ((w⁻¹ ^ a : Rˣ) : R)) := by ring
  have hdvd : x ^ b ∣ d ^ a :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by omega : q ≠ 0)).mp hdvd_pow
  obtain ⟨f, hf⟩ := hdvd
  refine ⟨w ^ a, f, ?_⟩
  have hcancel : (x ^ b) ^ q * x = (x ^ b) ^ q * (((w ^ a : Rˣ) : R) * f ^ q) := by
    calc
      (x ^ b) ^ q * x = ((w ^ a : Rˣ) : R) * (d ^ a) ^ q := hpow
      _ = ((w ^ a : Rˣ) : R) * (x ^ b * f) ^ q := by rw [hf]
      _ = (x ^ b) ^ q * (((w ^ a : Rˣ) : R) * f ^ q) := by rw [mul_pow]; ring
  exact mul_left_cancel₀ (pow_ne_zero q (pow_ne_zero b hx0)) hcancel

private lemma exists_pow_eq_of_algClosed_of_pow_mul_eq_pow {L : Type*} [Field L] [IsAlgClosed L]
    {σ : Type*} {x y c : MvPolynomial σ L} {m q : ℕ} (hq : 1 < q) (hmq : Nat.Coprime m q)
    (hxy : IsCoprime x y) (heq : x ^ m * y = c ^ q) :
    ∃ f : MvPolynomial σ L, x = f ^ q := by
  obtain ⟨v, f₀, hvf⟩ := exists_unit_mul_pow_of_pow_mul_eq_pow hq hmq hxy heq
  obtain ⟨r₀, _, hr₀⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp v.isUnit
  have hdeg : (Polynomial.X ^ q - Polynomial.C r₀ : Polynomial L).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by omega) r₀]
    exact_mod_cast (by omega : q ≠ 0)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ q - Polynomial.C r₀) hdeg
  have hrq : r ^ q = r₀ := sub_eq_zero.mp (by simpa using hr)
  refine ⟨MvPolynomial.C r * f₀, ?_⟩
  rw [hvf, hr₀, ← hrq, map_pow, mul_pow]

/-- Constancy of polynomial solutions to `Y ^ q = f(X)` over any multivariate polynomial ring
`MvPolynomial σ K` in characteristic `ℓ` (generalizing positive exponents away from `i₀, j₀`). -/
theorem theorem_4_1_mvPolynomial {K : Type*} [Field K] {σ : Type*} {ℓ : ℕ} [Fact ℓ.Prime]
    [CharP K ℓ] {q : ℕ} (hq : q.Prime) (hqℓ : q ≠ ℓ) {t : ℕ}
    {a₀ : K} (ha₀ : a₀ ≠ 0) {a : Fin t → K} (ha : Function.Injective a)
    {n : Fin t → ℕ} (hndiv : ∃ i₀ j₀ : Fin t, i₀ ≠ j₀ ∧ ¬ q ∣ n i₀ ∧ ¬ q ∣ n j₀)
    {X₀ Y₀ : MvPolynomial σ K}
    (heq : Y₀ ^ q = Polynomial.aeval X₀
      (Polynomial.C a₀ * ∏ i : Fin t, (Polynomial.X - Polynomial.C (a i)) ^ n i)) :
    X₀ ∈ Set.range MvPolynomial.C ∧ Y₀ ∈ Set.range MvPolynomial.C := by
  obtain ⟨i₀, j₀, hij, hi₀, hj₀⟩ := hndiv
  let L := AlgebraicClosure K
  have hKL_inj : Function.Injective (algebraMap K L) := RingHom.injective (algebraMap K L)
  let φ : MvPolynomial σ K →+* MvPolynomial σ L := MvPolynomial.map (algebraMap K L)
  let X' : MvPolynomial σ L := φ X₀
  let Y' : MvPolynomial σ L := φ Y₀
  let a₀' : L := algebraMap K L a₀
  let a' : Fin t → L := fun i ↦ algebraMap K L (a i)
  have ha'_inj : Function.Injective a' := hKL_inj.comp ha
  have ha₀' : a₀' ≠ 0 := (map_ne_zero_iff (algebraMap K L) hKL_inj).mpr ha₀
  have hY'q : Y' ^ q = MvPolynomial.C a₀' * ∏ i : Fin t, (X' - MvPolynomial.C (a' i)) ^ n i := by
    have heval : Polynomial.aeval X₀
        (Polynomial.C a₀ * ∏ i : Fin t, (Polynomial.X - Polynomial.C (a i)) ^ n i) =
        MvPolynomial.C a₀ * ∏ i : Fin t, (X₀ - MvPolynomial.C (a i)) ^ n i := by
      simp [MvPolynomial.algebraMap_eq]
    rw [heval] at heq
    have hmap := congrArg φ heq
    simpa [φ, X', Y', a₀', a', map_pow, map_mul, map_prod, map_sub, MvPolynomial.map_C] using hmap
  have hdeg_inv : (Polynomial.X ^ q - Polynomial.C a₀'⁻¹ : Polynomial L).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C hq.pos a₀'⁻¹]
    exact_mod_cast hq.ne_zero
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root (Polynomial.X ^ q - Polynomial.C a₀'⁻¹) hdeg_inv
  have huq : u ^ q = a₀'⁻¹ := sub_eq_zero.mp (by simpa using hu)
  have hprod : ∏ i : Fin t, (X' - MvPolynomial.C (a' i)) ^ n i = (MvPolynomial.C u * Y') ^ q := by
    calc
      ∏ i : Fin t, (X' - MvPolynomial.C (a' i)) ^ n i =
          MvPolynomial.C a₀'⁻¹ * (MvPolynomial.C a₀' *
            ∏ i : Fin t, (X' - MvPolynomial.C (a' i)) ^ n i) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha₀', map_one, one_mul]
      _ = MvPolynomial.C (u ^ q) * Y' ^ q := by rw [← hY'q, huq]
      _ = (MvPolynomial.C u * Y') ^ q := by rw [map_pow, mul_pow]
  have hcop : ∀ k : Fin t, IsCoprime (X' - MvPolynomial.C (a' k))
      (∏ i ∈ Finset.univ.erase k, (X' - MvPolynomial.C (a' i)) ^ n i) := by
    intro k
    refine IsCoprime.prod_right fun i hi ↦ ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    have hdiff : a' i - a' k ≠ 0 := sub_ne_zero.mpr fun h ↦ hik (ha'_inj h)
    refine IsCoprime.pow_right
      ⟨MvPolynomial.C (a' i - a' k)⁻¹, -MvPolynomial.C (a' i - a' k)⁻¹, ?_⟩
    calc
      MvPolynomial.C (a' i - a' k)⁻¹ * (X' - MvPolynomial.C (a' k)) +
          -MvPolynomial.C (a' i - a' k)⁻¹ * (X' - MvPolynomial.C (a' i)) =
          MvPolynomial.C (a' i - a' k)⁻¹ * MvPolynomial.C (a' i - a' k) := by
        simp only [map_sub]; ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hdiff, map_one]
  have hfac_eq : ∀ k : Fin t,
      (X' - MvPolynomial.C (a' k)) ^ n k *
        (∏ i ∈ Finset.univ.erase k, (X' - MvPolynomial.C (a' i)) ^ n i) =
      (MvPolynomial.C u * Y') ^ q := by
    intro k
    rw [Finset.mul_prod_erase Finset.univ (fun i ↦ (X' - MvPolynomial.C (a' i)) ^ n i)
      (Finset.mem_univ k), hprod]
  obtain ⟨f₁, hf₁⟩ := exists_pow_eq_of_algClosed_of_pow_mul_eq_pow hq.one_lt
    (hq.coprime_iff_not_dvd.mpr hi₀).symm (hcop i₀) (hfac_eq i₀)
  obtain ⟨f₂, hf₂⟩ := exists_pow_eq_of_algClosed_of_pow_mul_eq_pow hq.one_lt
    (hq.coprime_iff_not_dvd.mpr hj₀).symm (hcop j₀) (hfac_eq j₀)
  have hfg_eq : f₁ ^ q - f₂ ^ q = MvPolynomial.C (a' j₀ - a' i₀) := by
    rw [← hf₁, ← hf₂, map_sub]
    ring
  have hconst_ne : (MvPolynomial.C (a' j₀ - a' i₀) : MvPolynomial σ L) ≠ 0 := by
    rw [ne_eq, MvPolynomial.C_eq_zero, sub_eq_zero]
    exact fun h ↦ hij (ha'_inj h).symm
  have : CharP (MvPolynomial σ L) ℓ := charP_of_injective_ringHom (MvPolynomial.C_injective σ L) ℓ
  have hX₀ : X₀ ∈ Set.range MvPolynomial.C := by
    refine forall_mvPolyVarDeg_le_zero_iff_mem_range_C.mp fun k ↦ ?_
    have hk_val := lemma_2_1_eq_zero_of_const hq hqℓ (isPoleOrderVal_mvPolyVarDeg (K := L) k)
      hconst_ne hfg_eq (by rw [mvPolyVarDeg_apply, MvPolynomial.degreeOf_C, Nat.cast_zero])
    have hpow_deg : (X' - MvPolynomial.C (a' i₀)).degreeOf k = 0 := by
      have hle : (f₁ ^ q).degreeOf k ≤ q * f₁.degreeOf k := MvPolynomial.degreeOf_pow_le k f₁ q
      have hf₁0 : f₁.degreeOf k = 0 := by
        have := hk_val.1
        simpa [mvPolyVarDeg_apply] using this
      rw [← hf₁, hf₁0, mul_zero] at hle
      exact Nat.eq_zero_of_le_zero hle
    have hX'_deg : X'.degreeOf k = 0 := by
      have hle := MvPolynomial.degreeOf_add_le k
        (X' - MvPolynomial.C (a' i₀)) (MvPolynomial.C (a' i₀))
      rw [sub_add_cancel, hpow_deg, MvPolynomial.degreeOf_C, max_self] at hle
      exact Nat.eq_zero_of_le_zero hle
    have hX₀_deg : X₀.degreeOf k = 0 := by
      have hdeg := MvPolynomial.degrees_map_of_injective X₀ hKL_inj
      have : X₀.degreeOf k = X'.degreeOf k := by
        classical
        simp only [X', φ, MvPolynomial.degreeOf_def, hdeg]
      rw [this, hX'_deg]
    simp [mvPolyVarDeg_apply, hX₀_deg]
  refine ⟨hX₀, ?_⟩
  obtain ⟨x₀, rfl⟩ := hX₀
  have hYq_const : ∃ c : K, Y₀ ^ q = MvPolynomial.C c := by
    refine ⟨a₀ * ∏ i : Fin t, (x₀ - a i) ^ n i, ?_⟩
    rw [heq]
    simp [MvPolynomial.algebraMap_eq]
  obtain ⟨c, hc⟩ := hYq_const
  refine forall_mvPolyVarDeg_le_zero_iff_mem_range_C.mp fun k ↦ ?_
  by_cases hY0 : Y₀ = 0
  · subst hY0; simp [mvPolyVarDeg_apply]
  · have hdegY : q * Y₀.degreeOf k = 0 := by
      rw [← MvPolynomial.degreeOf_pow_eq k Y₀ q hY0, hc, MvPolynomial.degreeOf_C]
    have hdeg0 : Y₀.degreeOf k = 0 := (mul_eq_zero.mp hdegY).resolve_left hq.ne_zero
    simp [mvPolyVarDeg_apply, hdeg0]

/-- Constancy of polynomial solutions to `Y ^ q = f(X)` in `K[T₁, ..., Tᵣ]`. -/
theorem theorem_4_1 {K : Type*} [Field K] {r : ℕ} {ℓ : ℕ} [Fact ℓ.Prime] [CharP K ℓ]
    {q : ℕ} (hq : q.Prime) (hqℓ : q ≠ ℓ) {t : ℕ}
    {a₀ : K} (ha₀ : a₀ ≠ 0) {a : Fin t → K} (ha : Function.Injective a)
    {n : Fin t → ℕ} (hndiv : ∃ i₀ j₀ : Fin t, i₀ ≠ j₀ ∧ ¬ q ∣ n i₀ ∧ ¬ q ∣ n j₀)
    {X₀ Y₀ : MvPolynomial (Fin r) K}
    (heq : Y₀ ^ q = Polynomial.aeval X₀
      (Polynomial.C a₀ * ∏ i : Fin t, (Polynomial.X - Polynomial.C (a i)) ^ n i)) :
    X₀ ∈ Set.range MvPolynomial.C ∧ Y₀ ∈ Set.range MvPolynomial.C :=
  theorem_4_1_mvPolynomial hq hqℓ ha₀ ha hndiv heq

/-- Power corollary over `MvPolynomial σ K`: if `n > 0` has a prime factor `q ≠ ℓ` not dividing
at least two exponents `m i₀` and `m j₀`, then every solution `(X₀, Y₀)` to `Y₀ ^ n = f(X₀)`
consists of constants. -/
theorem theorem_4_1_pow_cor_mvPolynomial {K : Type*} [Field K] {σ : Type*} {ℓ : ℕ}
    [Fact ℓ.Prime] [CharP K ℓ] {n q : ℕ} (hn : 0 < n) (hq : q.Prime) (hqℓ : q ≠ ℓ)
    (hqn : q ∣ n) {t : ℕ} {a₀ : K} (ha₀ : a₀ ≠ 0) {a : Fin t → K}
    (ha : Function.Injective a) {m : Fin t → ℕ}
    (hndiv : ∃ i₀ j₀ : Fin t, i₀ ≠ j₀ ∧ ¬ q ∣ m i₀ ∧ ¬ q ∣ m j₀)
    {X₀ Y₀ : MvPolynomial σ K}
    (heq : Y₀ ^ n = Polynomial.aeval X₀
      (Polynomial.C a₀ * ∏ i : Fin t, (Polynomial.X - Polynomial.C (a i)) ^ m i)) :
    X₀ ∈ Set.range MvPolynomial.C ∧ Y₀ ∈ Set.range MvPolynomial.C := by
  obtain ⟨k, rfl⟩ := hqn
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  rw [mul_comm, pow_mul] at heq
  have ⟨hX₀, hYk⟩ := theorem_4_1_mvPolynomial hq hqℓ ha₀ ha hndiv heq
  refine ⟨hX₀, ?_⟩
  obtain ⟨c, hc⟩ := hYk
  refine forall_mvPolyVarDeg_le_zero_iff_mem_range_C.mp fun i ↦ ?_
  by_cases hY0 : Y₀ = 0
  · subst hY0; simp [mvPolyVarDeg_apply]
  · have hdegY : k * Y₀.degreeOf i = 0 := by
      rw [← MvPolynomial.degreeOf_pow_eq i Y₀ k hY0, ← hc, MvPolynomial.degreeOf_C]
    have hdeg0 : Y₀.degreeOf i = 0 := (mul_eq_zero.mp hdegY).resolve_left hk.ne'
    simp [mvPolyVarDeg_apply, hdeg0]

/-- Power corollary in `K[T₁, ..., Tᵣ]`: if `n > 0` has a prime factor `q ≠ ℓ` not dividing at
least two exponents `m i₀` and `m j₀`, then every solution `(X₀, Y₀)` to `Y₀ ^ n = f(X₀)`
lies in `K`. -/
theorem theorem_4_1_pow_cor {K : Type*} [Field K] {r : ℕ} {ℓ : ℕ} [Fact ℓ.Prime] [CharP K ℓ]
    {n q : ℕ} (hn : 0 < n) (hq : q.Prime) (hqℓ : q ≠ ℓ) (hqn : q ∣ n)
    {t : ℕ} {a₀ : K} (ha₀ : a₀ ≠ 0) {a : Fin t → K}
    (ha : Function.Injective a) {m : Fin t → ℕ}
    (hndiv : ∃ i₀ j₀ : Fin t, i₀ ≠ j₀ ∧ ¬ q ∣ m i₀ ∧ ¬ q ∣ m j₀)
    {X₀ Y₀ : MvPolynomial (Fin r) K}
    (heq : Y₀ ^ n = Polynomial.aeval X₀
      (Polynomial.C a₀ * ∏ i : Fin t, (Polynomial.X - Polynomial.C (a i)) ^ m i)) :
    X₀ ∈ Set.range MvPolynomial.C ∧ Y₀ ∈ Set.range MvPolynomial.C :=
  theorem_4_1_pow_cor_mvPolynomial hn hq hqℓ hqn ha₀ ha hndiv heq

/-- Counterexample refuting the unqualified Introduction polynomial power corollary
(`main.tex:250`): the literal text writes `X^n = f(X)` (leaving `Y` unconstrained, witnessed by
`(0, T₀)` for every `n > 0`), and even for `Y^n = f(X)`, over `(ZMod 3)[T₀]` with
`f(X) = X^2 (X - 1)^2` (satisfying Theorem 4.1 for every prime `q ∉ {2, 3}`), every exponent
`n = 2 * 3 ^ r > 1` is not a power of `3` yet admits the non-constant solution
`(T₀ ^ (3 ^ r), T₀ * (T₀ - 1))`. -/
theorem theorem_4_1_pow_cor_counterexample :
    let a : Fin 2 → ZMod 3 := fun i ↦ (i : ZMod 3)
    let m : Fin 2 → ℕ := fun _ ↦ 2
    let f : Polynomial (ZMod 3) :=
      Polynomial.C 1 * ∏ i : Fin 2, (Polynomial.X - Polynomial.C (a i)) ^ m i
    (1 : ZMod 3) ≠ 0 ∧ Function.Injective a ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 3 ∧
        ∃ i₀ j₀ : Fin 2, i₀ ≠ j₀ ∧ ¬ q ∣ m i₀ ∧ ¬ q ∣ m j₀) ∧
      (∀ n : ℕ, 0 < n → ∃ X₀ Y₀ : MvPolynomial (Fin 1) (ZMod 3),
        X₀ ^ n = Polynomial.aeval X₀ f ∧ Y₀ ∉ Set.range MvPolynomial.C) ∧
      (∀ r : ℕ, 1 < 2 * 3 ^ r ∧ (¬ ∃ v : ℕ, 2 * 3 ^ r = 3 ^ v) ∧
        ∃ X₀ Y₀ : MvPolynomial (Fin 1) (ZMod 3),
          Y₀ ^ (2 * 3 ^ r) = Polynomial.aeval X₀ f ∧
          X₀ ∉ Set.range MvPolynomial.C ∧ Y₀ ∉ Set.range MvPolynomial.C) := by
  intro a m f
  have ha_inj : Function.Injective a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [a]
  let T₀ : MvPolynomial (Fin 1) (ZMod 3) := MvPolynomial.X 0
  have hT₀_nc : T₀ ∉ Set.range MvPolynomial.C := by
    rintro ⟨c, hc⟩
    have h0 := congrArg (MvPolynomial.eval (fun _ ↦ 0)) hc
    have h1 := congrArg (MvPolynomial.eval (fun _ ↦ 1)) hc
    simp only [T₀, MvPolynomial.eval_X, MvPolynomial.eval_C] at h0 h1
    exact absurd (h0.symm.trans h1) (by decide)
  have hY₀_nc : T₀ * (T₀ - 1) ∉ Set.range MvPolynomial.C := by
    rintro ⟨c, hc⟩
    have h0 := congrArg (MvPolynomial.eval (fun _ ↦ 0)) hc
    have h2 := congrArg (MvPolynomial.eval (fun _ ↦ 2)) hc
    simp only [T₀, map_mul, map_sub, map_one, MvPolynomial.eval_X, MvPolynomial.eval_C] at h0 h2
    exact absurd (h0.symm.trans h2) (by decide)
  have _ : CharP (MvPolynomial (Fin 1) (ZMod 3)) 3 :=
    charP_of_injective_ringHom (MvPolynomial.C_injective (Fin 1) (ZMod 3)) 3
  have haeval : ∀ X₀ : MvPolynomial (Fin 1) (ZMod 3),
      Polynomial.aeval X₀ f = X₀ ^ 2 * (X₀ - 1) ^ 2 := fun X₀ ↦ by
    simp [f, Fin.prod_univ_two, a, m]
  refine ⟨one_ne_zero, ha_inj, ?_, fun n hn ↦ ?_, fun r ↦ ?_⟩
  · intro q hq hq2 hq3
    exact ⟨hq3, 0, 1, by decide, fun hd ↦ hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd),
      fun hd ↦ hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)⟩
  · refine ⟨0, T₀, ?_, hT₀_nc⟩
    rw [zero_pow hn.ne', haeval]
    ring
  · have h23_gt : 1 < 2 * 3 ^ r := by
      have : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
      omega
    have hnot_pow : ¬ ∃ v : ℕ, 2 * 3 ^ r = 3 ^ v := by
      rintro ⟨v, hv⟩
      have hdvd : 2 ∣ 3 ^ v := hv ▸ dvd_mul_right 2 (3 ^ r)
      exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd) (by decide)
    have hX_nc : T₀ ^ (3 ^ r) ∉ Set.range MvPolynomial.C := by
      rintro ⟨c, hc⟩
      have h0 := congrArg (MvPolynomial.eval (fun _ ↦ 0)) hc
      have h1 := congrArg (MvPolynomial.eval (fun _ ↦ 1)) hc
      simp only [T₀, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C] at h0 h1
      rw [zero_pow (pow_ne_zero r (by decide))] at h0
      rw [one_pow] at h1
      exact absurd (h0.symm.trans h1) (by decide)
    refine ⟨h23_gt, hnot_pow, T₀ ^ (3 ^ r), T₀ * (T₀ - 1), ?_, hX_nc, hY₀_nc⟩
    rw [haeval, mul_comm 2 (3 ^ r), pow_mul, mul_pow, mul_pow, ← pow_mul,
      sub_pow_char_pow, one_pow]

end MvPolynomialConstancy

end Papers.arxiv_2207_03080
