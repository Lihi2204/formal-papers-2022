module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifan Ye, Zhengchun Zhou, Pingzhi Fan,
   Zilong Liu, Xianfu Lei, Xiaohu Tang, "Low Ambiguity Zone: Theoretical Bounds and
   Doppler-Resilient Sequence Design in Integrated Sensing and Communication Systems",
   arXiv:2202.04793 (v1), https://arxiv.org/abs/2202.04793. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GaussSum.Basic
public import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.FieldTheory.Finite.Basic

import PaperLib.NumberTheory.ExponentialSum.ArtinSchreierBound
import PaperLib.NumberTheory.ExponentialSum.MixedSumCore
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Finite-Field Exponential Sums, the Weil Polynomial Bound, and Odd Quadratic Gauss Sums

This module formalizes the character and exponential sum infrastructure from Section V-A,
Section V-B, and Appendix C of Ye, Zhou, Fan, Liu, Lei, and Tang (arXiv:2202.04793v1) under standard
Lean axioms:

1. **Trace additive characters over finite fields**: for a finite field $F$ of prime
   characteristic $p$ and $a \in F$, `Papers.arxiv_2202_04793.fieldAddChar` defines the
   additive character $\chi_a(x) = \omega_p^{\mathrm{Tr}(a x)}$ via
   `(FiniteField.traceAddChar p F).mulShift a`, with triviality characterization
   $\chi_a = 1 \iff a = 0$ and unit-modulus values $\|\chi_a(x)\| = 1$.
2. **Weil bound for univariate polynomial additive character sums**: for any nontrivial additive
   character $\chi$ of a finite field $F$ and any polynomial $f \in F[X]$ of degree $d \ge 1$ with
   $\mathrm{char}(F) \nmid d$ (in particular when $\gcd(d, |F|) = 1$),
   $$
     \left\|\sum_{x \in F} \chi(f(x))\right\| \le (d - 1)\sqrt{|F|},
   $$
   proved from the Bombieri–Weil curve bound
   `ExponentialSum.norm_sum_addChar_placeFieldTraceEval_le` on the rational function field
   $K = F(X)$ with pole locus $S = \{P_\infty\}$, together with the odd-prime cubic specialization
   $\left\|\sum_{t \in \mathbb{Z}/p\mathbb{Z}} \omega_p^{a t^3 + x t^2 + y t}\right\| \le 2\sqrt{p}$
   for $a \ne 0$.
3. **Odd-modulus quadratic exponential sums**: for odd $N \ge 1$ and $x, y \in \mathbb{Z}$, using
   the canonical generalized quadratic Gauss sum
   $$
     G(x, y, N) = \sum_{t \in \mathbb{Z}/N\mathbb{Z}} \omega_N^{x t^2 + y t}
   $$
   (`GaussSum.genQuadGaussSum x y (N : ℤ)`), this module proves $|G(x, y, N)|^2 = N \gcd(x, N)$
   if $\gcd(x, N) \mid y$ and $0$ otherwise via the double-sum and character-orthogonality
   calculation of Appendix C, along with odd-prime specializations over $\mathbb{Z}/p\mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2202_04793.fieldAddChar`,
  `Papers.arxiv_2202_04793.fieldAddChar_def`,
  `Papers.arxiv_2202_04793.fieldAddChar_apply`,
  `Papers.arxiv_2202_04793.fieldAddChar_zero`,
  `Papers.arxiv_2202_04793.fieldAddChar_eq_one_iff`,
  `Papers.arxiv_2202_04793.fieldAddChar_ne_one_iff`,
  `Papers.arxiv_2202_04793.norm_fieldAddChar_apply`
- `Papers.arxiv_2202_04793.norm_sum_addChar_eval_polynomial_le_of_not_char_dvd`,
  `Papers.arxiv_2202_04793.norm_sum_addChar_eval_polynomial_le`,
  `Papers.arxiv_2202_04793.norm_sum_fieldAddChar_eval_polynomial_le`,
  `Papers.arxiv_2202_04793.norm_sum_stdAddChar_cubic_le`
- `Papers.arxiv_2202_04793.norm_genQuadGaussSum_odd_sq`,
  `Papers.arxiv_2202_04793.norm_genQuadGaussSum_odd`,
  `Papers.arxiv_2202_04793.norm_genQuadGaussSum_prime_of_dvd_of_dvd`,
  `Papers.arxiv_2202_04793.norm_genQuadGaussSum_prime_of_dvd_of_not_dvd`,
  `Papers.arxiv_2202_04793.norm_genQuadGaussSum_prime_of_not_dvd`,
  `Papers.arxiv_2202_04793.norm_sum_stdAddChar_quad_eq_of_eq_zero_of_eq_zero`,
  `Papers.arxiv_2202_04793.norm_sum_stdAddChar_quad_eq_zero_of_eq_zero_of_ne_zero`,
  `Papers.arxiv_2202_04793.norm_sum_stdAddChar_quad_eq_sqrt_of_ne_zero`

## Source correspondence

- Section V-A, Eqs. (50)–(51): `fieldAddChar`, `fieldAddChar_apply`, `fieldAddChar_zero`,
  `fieldAddChar_eq_one_iff`, `norm_fieldAddChar_apply`.
- Section V-A, Lemma 2 (Eq. 52) and Section V-B, proof of Theorem 5 (Eq. 59):
  `norm_sum_addChar_eval_polynomial_le_of_not_char_dvd`,
  `norm_sum_addChar_eval_polynomial_le`, `norm_sum_fieldAddChar_eval_polynomial_le`,
  `norm_sum_stdAddChar_cubic_le`.
- Section V-B, Lemma 3 (Eq. 55), proof of Theorem 5 (Eq. 58), and Appendix C (Eqs. 84–86):
  `norm_genQuadGaussSum_odd_sq`, `norm_genQuadGaussSum_odd`, and the odd-prime specializations
  via `GaussSum.genQuadGaussSum`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Polynomial TauCeti
open scoped BigOperators

namespace Papers.arxiv_2202_04793

/-! ### 1. Trace additive characters over finite fields -/

/-- The additive character $\chi_a(x) = \omega_p^{\mathrm{Tr}(a x)}$ on a finite field $F$ of
prime characteristic $p$, defined as the multiplicative shift of `FiniteField.traceAddChar p F`
by $a \in F$. -/
noncomputable def fieldAddChar (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [CharP F p] (a : F) : AddChar F ℂ :=
  (FiniteField.traceAddChar p F).mulShift a

/-- Definitional unfolding of `fieldAddChar`. -/
theorem fieldAddChar_def (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [CharP F p] (a : F) :
    fieldAddChar p a = (FiniteField.traceAddChar p F).mulShift a :=
  rfl

/-- Pointwise evaluation of `fieldAddChar p a` at `x : F`. -/
@[simp, grind =]
theorem fieldAddChar_apply (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [CharP F p] (a x : F) :
    fieldAddChar p a x = FiniteField.traceAddChar p F (a * x) :=
  rfl

/-- When $a = 0$, $\chi_0$ is the trivial additive character of $F$. -/
@[simp, grind =]
theorem fieldAddChar_zero (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [CharP F p] :
    fieldAddChar p (0 : F) = 1 :=
  AddChar.mulShift_zero (FiniteField.traceAddChar p F)

/-- The shifted trace additive character $\chi_a$ is trivial if and only if $a = 0$. -/
@[simp, grind =]
theorem fieldAddChar_eq_one_iff (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F]
    [CharP F p] (a : F) :
    fieldAddChar p a = 1 ↔ a = 0 :=
  ExponentialSum.mulShift_traceAddChar_eq_one_iff p a

/-- The shifted trace additive character $\chi_a$ is nontrivial if and only if $a \ne 0$. -/
theorem fieldAddChar_ne_one_iff (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F]
    [CharP F p] (a : F) :
    fieldAddChar p a ≠ 1 ↔ a ≠ 0 :=
  not_congr (fieldAddChar_eq_one_iff p a)

/-- Every value of `fieldAddChar p a` has unit complex norm. -/
theorem norm_fieldAddChar_apply (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F]
    [CharP F p] (a x : F) :
    ‖(fieldAddChar p a x : ℂ)‖ = 1 :=
  ExponentialSum.norm_addChar_eq_one (fieldAddChar p a) x

/-! ### 2. Weil bound for polynomial additive character sums over finite fields -/

/-- At the degree-one place $X = a$ of $F(X)$, the residue of a polynomial $f \in F[X]$ is
$f(a) \in F$. -/
private lemma residue_algebraMap_polynomial_adicOfIrreducible_X_sub_C
    {F : Type*} [Field F] (f : F[X]) (a : F) :
    have hmem : algebraMap F[X] (RatFunc F) f ∈
        (Place.adicOfIrreducible (irreducible_X_sub_C a)).integers := by
      by_contra hnot
      exact Place.adicOfIrreducible_ne_infty (irreducible_X_sub_C a)
        (Place.exists_algebraMap_notMem_integers_iff_eq_infty.mp ⟨f, hnot⟩)
    IsLocalRing.residue (Place.adicOfIrreducible (irreducible_X_sub_C a)).integers
        ⟨algebraMap F[X] (RatFunc F) f, hmem⟩ =
      algebraMap F (Place.adicOfIrreducible (irreducible_X_sub_C a)).ResidueField (f.eval a) := by
  intro hmem
  set P := Place.adicOfIrreducible (irreducible_X_sub_C a)
  rw [IsScalarTower.algebraMap_apply F P.integers P.ResidueField,
    IsLocalRing.ResidueField.algebraMap_eq, ← sub_eq_zero, ← map_sub,
    Place.residue_adicOfIrreducible_eq_zero_iff]
  have hsub : ((⟨algebraMap F[X] (RatFunc F) f, hmem⟩ -
      algebraMap F P.integers (f.eval a) : P.integers) : RatFunc F) =
      algebraMap F[X] (RatFunc F) (f - C (f.eval a)) := by
    change algebraMap F[X] (RatFunc F) f - algebraMap F (RatFunc F) (f.eval a) = _
    rw [map_sub, RatFunc.algebraMap_eq_C, RatFunc.algebraMap_C]
  rw [hsub, RatFunc.num_algebraMap, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]

/-- At the degree-one place $X = a$ of $F(X)$, `placeFieldTraceEval` of a polynomial $f \in F[X]$
equals $f(a)$. -/
private lemma placeFieldTraceEval_algebraMap_polynomial_adicOfIrreducible_X_sub_C
    {F : Type*} [Field F] (f : F[X]) (a : F) :
    ExponentialSum.placeFieldTraceEval
        (Place.adicOfIrreducible (irreducible_X_sub_C a))
        (algebraMap F[X] (RatFunc F) f) =
      f.eval a := by
  have hmem : algebraMap F[X] (RatFunc F) f ∈
      (Place.adicOfIrreducible (irreducible_X_sub_C a)).integers := by
    by_contra hnot
    exact Place.adicOfIrreducible_ne_infty (irreducible_X_sub_C a)
      (Place.exists_algebraMap_notMem_integers_iff_eq_infty.mp ⟨f, hnot⟩)
  exact ExponentialSum.placeFieldTraceEval_eq_of_degree_eq_one
    (Place.degree_adicOfIrreducible_X_sub_C a) hmem (f.eval a)
    (residue_algebraMap_polynomial_adicOfIrreducible_X_sub_C f a)

/-- **Weil bound for univariate polynomial additive character sums (characteristic-nondivisibility
form)**: for any nontrivial additive character $\chi$ of a finite field $F$ and any polynomial
$f \in F[X]$ of degree $d \ge 1$ not divisible by $\mathrm{char}(F)$,
$$
  \left\|\sum_{x \in F} \chi(f(x))\right\| \le (d - 1)\sqrt{|F|}.
$$ -/
theorem norm_sum_addChar_eval_polynomial_le_of_not_char_dvd
    {F : Type*} [Field F] [Fintype F] {χ : AddChar F ℂ} (hχ : χ ≠ 1)
    (f : Polynomial F) (hd : 1 ≤ f.natDegree) (hndvd : ¬ ringChar F ∣ f.natDegree) :
    ‖∑ x : F, (χ (f.eval x) : ℂ)‖ ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
  classical
  set p := ringChar F
  have _ : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have _ : CharP F p := ringChar.charP F
  have hK : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  set Pinf : Place F (RatFunc F) := Place.infty F
  set S : Finset (Place F (RatFunc F)) := {Pinf}
  set x : RatFunc F := algebraMap F[X] (RatFunc F) f
  have hbound := ExponentialSum.norm_sum_addChar_placeFieldTraceEval_le p hK
    isIntegrallyClosedIn_ratFunc S (fun _ ↦ f.natDegree)
    ⟨Pinf, Finset.mem_singleton_self Pinf⟩ (x := x)
    (fun P hP ↦ by
      rw [Finset.mem_singleton.mp hP, Place.ord_infty, RatFunc.intDegree_polynomial])
    (fun _ _ ↦ hndvd)
    (fun P hPS ↦ by
      by_contra hnot
      exact hPS (Finset.mem_singleton.mpr
        (Place.exists_algebraMap_notMem_integers_iff_eq_infty.mp ⟨f, hnot⟩)))
    hχ
  have hU_eq : (finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S) =
      Finset.univ.image (fun a : F ↦ Place.adicOfIrreducible (irreducible_X_sub_C a)) := by
    ext P
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hdeg, hne⟩
      rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hdeg with rfl | ⟨a, rfl⟩
      · exact (hne rfl).elim
      · exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨Place.degree_adicOfIrreducible_X_sub_C a,
        Place.adicOfIrreducible_ne_infty (irreducible_X_sub_C a)⟩
  have hsum_eq :
      ∑ P ∈ (finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S),
        (χ (ExponentialSum.placeFieldTraceEval P x) : ℂ) =
      ∑ a : F, (χ (f.eval a) : ℂ) := by
    rw [hU_eq, Finset.sum_image (fun a _ b _ hab ↦ Place.adicOfIrreducible_X_sub_C_injective hab)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [placeFieldTraceEval_algebraMap_polynomial_adicOfIrreducible_X_sub_C]
  rw [hsum_eq, genus_ratFunc, Finset.sum_singleton, Place.degree_infty,
    Nat.card_eq_fintype_card] at hbound
  have hdeg_cast :
      ((2 * ((0 : ℕ) : ℤ) - 2 + ((f.natDegree : ℤ) + 1) * ((1 : ℕ) : ℤ) : ℤ) : ℝ) =
        ((f.natDegree - 1 : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hd]
    ring
  rwa [hdeg_cast] at hbound

/-- **Weil bound for univariate polynomial additive character sums over finite fields**: for any
nontrivial additive character $\chi$ of a finite field $F$ and any polynomial $f \in F[X]$ of
degree $d \ge 1$ with $\gcd(d, |F|) = 1$,
$$
  \left\|\sum_{x \in F} \chi(f(x))\right\| \le (d - 1)\sqrt{|F|}.
$$ -/
theorem norm_sum_addChar_eval_polynomial_le
    {F : Type*} [Field F] [Fintype F] {χ : AddChar F ℂ} (hχ : χ ≠ 1)
    (f : Polynomial F) (hd : 1 ≤ f.natDegree)
    (hcop : Nat.Coprime f.natDegree (Fintype.card F)) :
    ‖∑ x : F, (χ (f.eval x) : ℂ)‖ ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
  refine norm_sum_addChar_eval_polynomial_le_of_not_char_dvd hχ f hd fun hdvd ↦ ?_
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have _ : CharP F p := ringChar.charP F
  obtain ⟨n, _, hn⟩ := FiniteField.card F p
  have hp_card : p ∣ Fintype.card F := by
    rw [hn]
    exact dvd_pow_self p n.ne_zero
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hdvd hp_card)

/-- Specialization of the Weil polynomial bound to `fieldAddChar p a` for $a \ne 0$. -/
theorem norm_sum_fieldAddChar_eval_polynomial_le
    (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [CharP F p]
    {a : F} (ha : a ≠ 0) (f : Polynomial F) (hd : 1 ≤ f.natDegree)
    (hcop : Nat.Coprime f.natDegree (Fintype.card F)) :
    ‖∑ x : F, (fieldAddChar p a (f.eval x) : ℂ)‖ ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) :=
  norm_sum_addChar_eval_polynomial_le ((fieldAddChar_ne_one_iff p a).mpr ha) f hd hcop

/-- Helper computing the degree of $a X^3 + x X^2 + y X$ over a ring when $a \ne 0$. -/
private lemma natDegree_cubic_monomial_sum {R : Type*} [Semiring R]
    {a : R} (ha : a ≠ 0) (x y : R) :
    (C a * X ^ 3 + C x * X ^ 2 + C y * X : R[X]).natDegree = 3 := by
  have hd3 : (C a * X ^ 3 : R[X]).natDegree = 3 := natDegree_C_mul_X_pow 3 a ha
  have hd2 : (C x * X ^ 2 : R[X]).natDegree ≤ 2 := natDegree_C_mul_X_pow_le x 2
  have hd1 : (C y * X : R[X]).natDegree ≤ 1 := by
    simpa using natDegree_C_mul_X_pow_le y 1
  have hd32 : (C a * X ^ 3 + C x * X ^ 2 : R[X]).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), hd3]
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega), hd32]

/-- **Weil bound for cubic exponential sums over $\mathbb{Z}/p\mathbb{Z}$**: for any odd prime $p$,
any $a \in (\mathbb{Z}/p\mathbb{Z})^\times$ ($a \ne 0$), and any $x, y \in \mathbb{Z}/p\mathbb{Z}$,
$$
  \left\|\sum_{t \in \mathbb{Z}/p\mathbb{Z}} \omega_p^{a t^3 + x t^2 + y t}\right\| \le 2\sqrt{p}.
$$ -/
theorem norm_sum_stdAddChar_cubic_le
    {p : ℕ} [Fact p.Prime] (hp : Odd p) {a : ZMod p} (ha : a ≠ 0) (x y : ZMod p) :
    ‖∑ t : ZMod p, (ZMod.stdAddChar (a * t ^ 3 + x * t ^ 2 + y * t) : ℂ)‖ ≤
      2 * Real.sqrt p := by
  obtain ⟨k, hk⟩ := hp
  by_cases hp3 : p = 3
  · subst hp3
    calc
      ‖∑ t : ZMod 3, (ZMod.stdAddChar (a * t ^ 3 + x * t ^ 2 + y * t) : ℂ)‖
        ≤ ∑ t : ZMod 3, ‖(ZMod.stdAddChar (a * t ^ 3 + x * t ^ 2 + y * t) : ℂ)‖ :=
          norm_sum_le _ _
      _ = ∑ _t : ZMod 3, (1 : ℝ) :=
          Finset.sum_congr rfl fun t _ ↦ by
            rw [ZMod.stdAddChar_apply, Circle.norm_coe]
      _ = (3 : ℝ) := by simp [ZMod.card]
      _ = Real.sqrt 9 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt 12 := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 * Real.sqrt 3 := by
          rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]
  · set f : (ZMod p)[X] := C a * X ^ 3 + C x * X ^ 2 + C y * X
    have hdeg : f.natDegree = 3 := natDegree_cubic_monomial_sum ha x y
    have hχ : (ZMod.stdAddChar : AddChar (ZMod p) ℂ) ≠ 1 := by
      simpa using ZMod.isPrimitive_stdAddChar p (one_ne_zero : (1 : ZMod p) ≠ 0)
    have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hndvd : ¬ ringChar (ZMod p) ∣ f.natDegree := by
      rw [ZMod.ringChar_zmod_n p, hdeg]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have hle := norm_sum_addChar_eval_polynomial_le_of_not_char_dvd hχ f (by omega) hndvd
    have heval : ∀ t : ZMod p, f.eval t = a * t ^ 3 + x * t ^ 2 + y * t := fun t ↦ by
      simp [f]
    simp_rw [heval, hdeg, ZMod.card] at hle
    simpa using hle

/-! ### 3. Quadratic exponential sums $G(x, y, N)$ over odd moduli $N$ -/

/-- Complex conjugation of `ZMod.stdAddChar` negates its argument. -/
private lemma star_stdAddChar (N : ℕ) [NeZero N] (z : ZMod N) :
    star (ZMod.stdAddChar z : ℂ) = ZMod.stdAddChar (-z) := by
  rw [RCLike.star_def, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply]

/-- Complete character orthogonality for `ZMod.stdAddChar`. -/
private lemma sum_stdAddChar_mul (N : ℕ) [NeZero N] (a : ZMod N) :
    ∑ s : ZMod N, (ZMod.stdAddChar (s * a) : ℂ) = if a = 0 then (N : ℂ) else 0 := by
  simpa [ZMod.card] using AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar N)

/-- For odd $N$, $2 k x = 0$ in $\mathbb{Z}/N\mathbb{Z}$ if and only if $k x = 0$. -/
private lemma two_mul_eq_zero_iff_of_odd {N : ℕ} (hN : Odd N) (z : ZMod N) :
    (2 : ZMod N) * z = 0 ↔ z = 0 := by
  have hcop : Nat.Coprime 2 N := Nat.prime_two.coprime_iff_not_dvd.mpr hN.not_two_dvd_nat
  let u : (ZMod N)ˣ := ZMod.unitOfCoprime 2 hcop
  have hu : (u : ZMod N) = 2 := by simp [u]
  rw [← hu, Units.mul_right_eq_zero]

/-- Characterization of the kernel $\{k \in \mathbb{Z}/N\mathbb{Z} \mid k \cdot x = 0\}$ in terms
of divisibility by $m = N / \gcd(x, N)$. -/
private lemma zmod_mul_intCast_eq_zero_iff (N : ℕ) [NeZero N] (x : ℤ) (k : ZMod N) :
    k * (x : ZMod N) = 0 ↔ (N / Int.gcd x N) ∣ k.val := by
  set g : ℕ := Int.gcd x N
  set m : ℕ := N / g
  have hg_eq : g = Nat.gcd x.natAbs N := by simp [g, Int.gcd]
  have hg_dvd_N : g ∣ N := hg_eq ▸ Nat.gcd_dvd_right x.natAbs N
  have hg_dvd_x : g ∣ x.natAbs := hg_eq ▸ Nat.gcd_dvd_left x.natAbs N
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_N (Nat.pos_of_ne_zero (NeZero.ne N))
  have hm_mul_g : m * g = N := Nat.div_mul_cancel hg_dvd_N
  have hcast : k * (x : ZMod N) = (((k.val : ℤ) * x : ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natAbs_dvd_natAbs,
    Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast]
  have hcop : Nat.Coprime (x.natAbs / g) m := by
    dsimp [m]
    rw [hg_eq]
    exact Nat.coprime_div_gcd_div_gcd (hg_eq ▸ hg_pos)
  have hx_eq : g * (x.natAbs / g) = x.natAbs := Nat.mul_div_cancel' hg_dvd_x
  have hN_eq : g * m = N := (mul_comm g m).trans hm_mul_g
  constructor
  · intro hdvd
    have hdvd' : g * m ∣ g * (k.val * (x.natAbs / g)) := by
      rw [hN_eq, ← mul_assoc, mul_comm g k.val, mul_assoc, hx_eq]
      exact hdvd
    have hm_dvd : m ∣ k.val * (x.natAbs / g) :=
      (Nat.mul_dvd_mul_iff_left hg_pos).mp hdvd'
    exact hcop.symm.dvd_of_dvd_mul_right hm_dvd
  · intro hdvd
    have hmul : g * m ∣ k.val * x.natAbs := by
      rw [← hx_eq, ← mul_assoc, mul_comm k.val g, mul_assoc]
      exact Nat.mul_dvd_mul_left g (dvd_mul_of_dvd_left hdvd _)
    rwa [hN_eq] at hmul

/-- **Squared magnitude of the odd-modulus generalized quadratic Gauss sum $G(x, y, N)$**:
for any odd integer $N \ge 1$ and $x, y \in \mathbb{Z}$ with $g = \gcd(x, N)$,
$$
  |G(x, y, N)|^2 = \begin{cases}
    N g & \text{if } g \mid y, \\
    0 & \text{otherwise.}
  \end{cases}
$$ -/
theorem norm_genQuadGaussSum_odd_sq (N : ℕ) [NeZero N] (hN : Odd N) (x y : ℤ) :
    ‖GaussSum.genQuadGaussSum x y (N : ℤ)‖ ^ 2 =
      if (Int.gcd x N : ℤ) ∣ y then (N : ℝ) * (Int.gcd x N : ℝ) else 0 := by
  set g : ℕ := Int.gcd x N
  set m : ℕ := N / g
  have hg_dvd_N : g ∣ N := Int.ofNat_dvd.mp (Int.gcd_dvd_right x N)
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_N hN_pos
  have _ : NeZero g := ⟨hg_pos.ne'⟩
  have hm_mul_g : m * g = N := Nat.div_mul_cancel hg_dvd_N
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
    rw [hm0, zero_mul] at hm_mul_g
    exact (NeZero.ne N) hm_mul_g.symm
  suffices hC : ((‖GaussSum.genQuadGaussSum x y (N : ℤ)‖ ^ 2 : ℝ) : ℂ) =
      ((if (g : ℤ) ∣ y then (N : ℝ) * (g : ℝ) else 0 : ℝ) : ℂ) from
    Complex.ofReal_injective hC
  have hnorm_mul : ((‖GaussSum.genQuadGaussSum x y (N : ℤ)‖ ^ 2 : ℝ) : ℂ) =
      GaussSum.genQuadGaussSum x y (N : ℤ) * star (GaussSum.genQuadGaussSum x y (N : ℤ)) :=
    (Complex.ofReal_pow ‖GaussSum.genQuadGaussSum x y (N : ℤ)‖ 2).trans
      (Complex.mul_conj' (GaussSum.genQuadGaussSum x y (N : ℤ))).symm
  rw [hnorm_mul, GaussSum.genQuadGaussSum_natCast_eq_sum_zmod, star_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, star_stdAddChar, ← AddChar.map_add_eq_mul]
  rw [Finset.sum_comm]
  have hshift :
      ∑ s : ZMod N, ∑ t : ZMod N,
        (ZMod.stdAddChar
          (((x : ZMod N) * t ^ 2 + (y : ZMod N) * t) +
            -((x : ZMod N) * s ^ 2 + (y : ZMod N) * s)) : ℂ) =
      ∑ s : ZMod N, ∑ k : ZMod N,
        (ZMod.stdAddChar
          (((x : ZMod N) * k ^ 2 + (y : ZMod N) * k) +
            s * ((2 : ZMod N) * (k * (x : ZMod N)))) : ℂ) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    refine Equiv.sum_comp (Equiv.addRight s) _ |>.symm.trans ?_
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (fun z ↦ (ZMod.stdAddChar z : ℂ)) ?_
    change ((x : ZMod N) * (k + s) ^ 2 + (y : ZMod N) * (k + s)) +
        -((x : ZMod N) * s ^ 2 + (y : ZMod N) * s) =
      ((x : ZMod N) * k ^ 2 + (y : ZMod N) * k) + s * ((2 : ZMod N) * (k * (x : ZMod N)))
    ring
  rw [hshift, Finset.sum_comm]
  simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum, sum_stdAddChar_mul,
    two_mul_eq_zero_iff_of_odd hN, mul_ite, mul_zero, ← Finset.sum_filter]
  have hquad_zero :
      ∑ k ∈ Finset.univ.filter (fun k : ZMod N ↦ k * (x : ZMod N) = 0),
        ((ZMod.stdAddChar ((x : ZMod N) * k ^ 2) : ℂ) *
          (ZMod.stdAddChar ((y : ZMod N) * k) : ℂ)) * (N : ℂ) =
      (N : ℂ) * ∑ k ∈ Finset.univ.filter (fun k : ZMod N ↦ k * (x : ZMod N) = 0),
        (ZMod.stdAddChar ((y : ZMod N) * k) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k * (x : ZMod N) = 0 := (Finset.mem_filter.mp hk).2
    have hxk2 : (x : ZMod N) * k ^ 2 = 0 := by
      calc (x : ZMod N) * k ^ 2 = (k * (x : ZMod N)) * k := by ring
        _ = 0 := by rw [hk0, zero_mul]
    rw [hxk2, AddChar.map_zero_eq_one, one_mul, mul_comm]
  rw [hquad_zero]
  have hfilter_eq :
      Finset.univ.filter (fun k : ZMod N ↦ k * (x : ZMod N) = 0) =
        Finset.univ.image (fun e : ZMod g ↦ ((e.val * m : ℕ) : ZMod N)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      zmod_mul_intCast_eq_zero_iff N x k, Finset.mem_image]
    constructor
    · rintro ⟨e, he⟩
      have he_lt : e < g := by
        have hk_lt : k.val < m * g := hm_mul_g.symm ▸ k.val_lt
        rw [he] at hk_lt
        exact Nat.lt_of_mul_lt_mul_left hk_lt
      refine ⟨(e : ZMod g), ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt he_lt, mul_comm e m, ← he, ZMod.natCast_zmod_val]
    · rintro ⟨e, rfl⟩
      have hem_lt : e.val * m < N := by
        rw [← hm_mul_g, mul_comm m g]
        exact Nat.mul_lt_mul_of_pos_right e.val_lt hm_pos
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hem_lt]
      exact ⟨e.val, mul_comm e.val m⟩
  have hinj : Function.Injective (fun e : ZMod g ↦ ((e.val * m : ℕ) : ZMod N)) := by
    intro e₁ e₂ h
    have h₁ : e₁.val * m < N := by
      rw [← hm_mul_g, mul_comm m g]; exact Nat.mul_lt_mul_of_pos_right e₁.val_lt hm_pos
    have h₂ : e₂.val * m < N := by
      rw [← hm_mul_g, mul_comm m g]; exact Nat.mul_lt_mul_of_pos_right e₂.val_lt hm_pos
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h₁, ZMod.val_natCast, Nat.mod_eq_of_lt h₂] at hval
    exact ZMod.val_injective g (Nat.eq_of_mul_eq_mul_right hm_pos hval)
  rw [hfilter_eq, Finset.sum_image (fun e₁ _ e₂ _ h ↦ hinj h)]
  have hterm : ∀ e : ZMod g,
      (ZMod.stdAddChar (N := N) ((y : ZMod N) * ((e.val * m : ℕ) : ZMod N)) : ℂ) =
        (ZMod.stdAddChar (N := g) (e * (y : ZMod g)) : ℂ) := fun e ↦ by
    have h1 : ((y : ZMod N) * ((e.val * m : ℕ) : ZMod N)) =
        (((y * (e.val : ℤ) * (m : ℤ) : ℤ) : ZMod N)) := by push_cast; ring
    have h2 : (e * (y : ZMod g)) = ((((e.val : ℤ) * y : ℤ) : ZMod g)) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [h1, h2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    congr 1
    have hN_cast : (N : ℂ) = (g : ℂ) * (m : ℂ) := by
      exact_mod_cast hm_mul_g.symm.trans (mul_comm m g)
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    rw [hN_cast]
    push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((y : ℂ) * (e.val : ℂ) * (m : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I * ((e.val : ℂ) * (y : ℂ))) * (m : ℂ) by ring,
      mul_div_mul_right _ _ hm_ne]
  simp_rw [hterm, sum_stdAddChar_mul g, ZMod.intCast_zmod_eq_zero_iff_dvd]
  split_ifs <;> push_cast <;> ring

/-- **Magnitude of the odd-modulus generalized quadratic Gauss sum $G(x, y, N)$**:
for any odd integer $N \ge 1$ and $x, y \in \mathbb{Z}$ with $g = \gcd(x, N)$,
$$
  |G(x, y, N)| = \begin{cases}
    \sqrt{N g} & \text{if } g \mid y, \\
    0 & \text{otherwise.}
  \end{cases}
$$ -/
theorem norm_genQuadGaussSum_odd (N : ℕ) [NeZero N] (hN : Odd N) (x y : ℤ) :
    ‖GaussSum.genQuadGaussSum x y (N : ℤ)‖ =
      if (Int.gcd x N : ℤ) ∣ y then Real.sqrt ((N : ℝ) * (Int.gcd x N : ℝ)) else 0 := by
  have hsq := congrArg Real.sqrt (norm_genQuadGaussSum_odd_sq N hN x y)
  rw [Real.sqrt_sq (norm_nonneg _)] at hsq
  rw [hsq]
  split_ifs <;> simp

/-- For an odd prime $p$, if $p \mid x$ and $p \mid y$, then $\|G(x, y, p)\| = p$. -/
theorem norm_genQuadGaussSum_prime_of_dvd_of_dvd
    {p : ℕ} [Fact p.Prime] (hp : Odd p) {x y : ℤ} (hx : (p : ℤ) ∣ x) (hy : (p : ℤ) ∣ y) :
    ‖GaussSum.genQuadGaussSum x y (p : ℤ)‖ = (p : ℝ) := by
  have hgcd : Int.gcd x p = p := by
    have hdvd : p ∣ x.natAbs := by
      rwa [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at hx
    simpa [Int.gcd] using Nat.gcd_eq_right hdvd
  rw [norm_genQuadGaussSum_odd p hp x y, hgcd, ite_eq_left hy, ← sq,
    Real.sqrt_sq (Nat.cast_nonneg p)]

/-- For an odd prime $p$, if $p \mid x$ and $p \nmid y$, then $\|G(x, y, p)\| = 0$. -/
theorem norm_genQuadGaussSum_prime_of_dvd_of_not_dvd
    {p : ℕ} [Fact p.Prime] (hp : Odd p) {x y : ℤ} (hx : (p : ℤ) ∣ x) (hy : ¬ (p : ℤ) ∣ y) :
    ‖GaussSum.genQuadGaussSum x y (p : ℤ)‖ = 0 := by
  have hgcd : Int.gcd x p = p := by
    have hdvd : p ∣ x.natAbs := by
      rwa [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at hx
    simpa [Int.gcd] using Nat.gcd_eq_right hdvd
  rw [norm_genQuadGaussSum_odd p hp x y, hgcd, ite_eq_right hy]

/-- For an odd prime $p$, if $p \nmid x$, then $\|G(x, y, p)\| = \sqrt{p}$. -/
theorem norm_genQuadGaussSum_prime_of_not_dvd
    {p : ℕ} [Fact p.Prime] (hp : Odd p) {x : ℤ} (hx : ¬ (p : ℤ) ∣ x) (y : ℤ) :
    ‖GaussSum.genQuadGaussSum x y (p : ℤ)‖ = Real.sqrt p := by
  have hgcd : Int.gcd x p = 1 := by
    have hdvd : Int.gcd x p ∣ p := Int.ofNat_dvd.mp (Int.gcd_dvd_right x p)
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · exact h1
    · exact (hx (hp_eq ▸ Int.gcd_dvd_left x p)).elim
  rw [norm_genQuadGaussSum_odd p hp x y, hgcd, Nat.cast_one, Nat.cast_one,
    ite_eq_left (one_dvd y), mul_one]

/-- Bridge expressing a quadratic sum over `ZMod N` in terms of `GaussSum.genQuadGaussSum`. -/
private lemma sum_stdAddChar_quad_eq_genQuadGaussSum (N : ℕ) [NeZero N] (x y : ZMod N) :
    ∑ t : ZMod N, (ZMod.stdAddChar (x * t ^ 2 + y * t) : ℂ) =
      GaussSum.genQuadGaussSum (x.val : ℤ) (y.val : ℤ) (N : ℤ) := by
  rw [GaussSum.genQuadGaussSum_natCast_eq_sum_zmod]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Over $\mathbb{Z}/N\mathbb{Z}$, when $x = 0$ and $y = 0$, the quadratic exponential sum has
norm $N$. -/
theorem norm_sum_stdAddChar_quad_eq_of_eq_zero_of_eq_zero
    {N : ℕ} [NeZero N] {x y : ZMod N} (hx : x = 0) (hy : y = 0) :
    ‖∑ t : ZMod N, (ZMod.stdAddChar (x * t ^ 2 + y * t) : ℂ)‖ = (N : ℝ) := by
  subst hx; subst hy
  simp [ZMod.card]

/-- Over $\mathbb{Z}/N\mathbb{Z}$, when $x = 0$ and $y \ne 0$, the quadratic exponential sum
vanishes. -/
theorem norm_sum_stdAddChar_quad_eq_zero_of_eq_zero_of_ne_zero
    {N : ℕ} [NeZero N] {x y : ZMod N} (hx : x = 0) (hy : y ≠ 0) :
    ‖∑ t : ZMod N, (ZMod.stdAddChar (x * t ^ 2 + y * t) : ℂ)‖ = 0 := by
  subst hx
  simp_rw [zero_mul, zero_add, mul_comm y, sum_stdAddChar_mul N y, ite_eq_right hy, norm_zero]

/-- Over $\mathbb{Z}/p\mathbb{Z}$ for an odd prime $p$, when $x \ne 0$, the quadratic exponential
sum has norm $\sqrt{p}$. -/
theorem norm_sum_stdAddChar_quad_eq_sqrt_of_ne_zero
    {p : ℕ} [Fact p.Prime] (hp : Odd p) {x : ZMod p} (hx : x ≠ 0) (y : ZMod p) :
    ‖∑ t : ZMod p, (ZMod.stdAddChar (x * t ^ 2 + y * t) : ℂ)‖ = Real.sqrt p := by
  rw [sum_stdAddChar_quad_eq_genQuadGaussSum]
  refine norm_genQuadGaussSum_prime_of_not_dvd hp (fun hdvd ↦ hx ?_) (y.val : ℤ)
  have h0 : (((x.val : ℤ) : ZMod p)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (x.val : ℤ) p).mpr hdvd
  simpa using h0

end Papers.arxiv_2202_04793
