module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanathat Dechakulkamjorn, Nithi
   Rungtanapirom, "An algebraic approach to count the number of representations of an integer by
   the quadratic form $x^2+ay^2$ for certain values of $a$", arXiv:2208.02454 (v1,
   arXiv:2208.02454v1), https://arxiv.org/abs/2208.02454. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Papers.arxiv_2208_02454.Defs
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Character
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.NumberField.Quadratic.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Splitting
import TauCeti.NumberTheory.NumberField.Quadratic.TotalRamification
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Counting Norm Elements and Quadratic Form Representations for $a \in \{1, 2, 7\}$

Formalizes under standard Lean axioms the splitting laws, multiplicativity and divisor-sum
norm-counting formulas, and representation counts for $x^2 + a y^2 = n$ ($a \in \{1, 2, 7\}$) on
`QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0`.

## Main declarations (`Papers.«arxiv-2208.02454»`)

* Discriminants & splitting: `discr_imagQuadField_of_mod_four_eq_three`,
  `discr_imagQuadField_of_mod_four_ne_three`,
  `kroneckerSym_discr_eq_zero_iff_mem_ramifiedPrimes`,
  `kroneckerSym_discr_eq_one_iff_ncard_primesOver_eq_two`,
  `kroneckerSym_discr_eq_neg_one_iff_inert`,
  `kroneckerSym_neg_eq_kroneckerSym_of_mod_four_eq_three`,
  `kroneckerSym_neg_eight_eq_kroneckerSym_neg_two`.
* Norm & form counts: `normCountDivUnits`, `ncard_normSolutions_mul_of_coprime`,
  `isMultiplicative_normCountDivUnits`, `ncard_normSolutions_prime_pow`,
  `ncard_normSolutions_eq_mul_sum_divisors`,
  `ncard_normSolutions_eq_mul_sum_divisors_of_mod_four_eq_three`,
  `ncard_quadFormSolutions_one`, `ncard_quadFormSolutions_two`,
  `ncard_quadFormSolutions_seven_of_four_dvd`, `ncard_quadFormSolutions_seven_of_odd`,
  `quadFormSolutions_seven_eq_empty_of_even_of_not_four_dvd`, and concrete $a \in \{1, 2, 7\}$
  numerical benchmarks.

## Source correspondence (`main.tex`, `arXiv:2208.02454v1`)

* Sec. 2 (L657–703), Prop. `\label{prop:count-given-norm}`, `\label{eqn:Yan-general}`,
  `\label{eqn:Yan-3mod4}`: Kronecker splitting, `normCountDivUnits` multiplicativity, prime-power
  and divisor-sum formulas (`n ≠ 0`; `n = 0` gives `1`).
* Thm. `\label{thm:Xan-1-2}` (L715–723): `kroneckerSym_neg_eight_eq_kroneckerSym_neg_two`,
  `ncard_quadFormSolutions_one`, `ncard_quadFormSolutions_two` (`n ≠ 0`).
* Thm. `\label{thm:Xan-7}` (L729–749): `ncard_quadFormSolutions_seven_of_four_dvd` (`n ≠ 0`),
  `quadFormSolutions_seven_eq_empty_of_even_of_not_four_dvd`,
  `ncard_quadFormSolutions_seven_of_odd`.
-/

public section
open scoped NumberField
namespace Papers.arxiv_2208_02454
open QuadraticAlgebra

private abbrev ImagQuadField (a : ℕ) : Type := QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0
private abbrev RingInt (a : ℕ) [NeZero a] : Type := 𝓞 (ImagQuadField a)

/-! ### Part 1: Discriminants, Kronecker splitting laws, and reciprocity -/

section DiscriminantAndSplitting
open TauCeti.Multiquadratic

private lemma finrank_imagQuadField (a : ℕ) :
    Module.finrank ℚ (ImagQuadField a) = 2 := QuadraticAlgebra.finrank_eq_two _ _
private lemma exists_gen_imagQuadField (a : ℕ) [NeZero a] :
    ∃ θ : RingInt a, minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C (-(a : ℤ)) ∧
      Algebra.adjoin ℚ {(θ : ImagQuadField a)} = ⊤ :=
  have : Algebra.IsQuadraticExtension ℚ (ImagQuadField a) := ⟨finrank_imagQuadField a⟩
  NumberField.exists_gen_of_sq_eq_intCast (by rw [sq, omega_mul_omega_eq_mk]; ext <;> simp)
    (by rintro ⟨q, hq⟩; have := congrArg QuadraticAlgebra.im hq; simp at this)

/-- For squarefree `a ≠ 0` with `a % 4 = 3`, the discriminant of `ℚ(√(-a))` is `-a`. -/
theorem discr_imagQuadField_of_mod_four_eq_three {a : ℕ} [NeZero a] (hsf : Squarefree a)
    (ha4 : a % 4 = 3) : NumberField.discr (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0) = -(a : ℤ) :=
  have ⟨_, hmin, hgen⟩ := exists_gen_imagQuadField a
  NumberField.discr_eq_of_squarefree_of_mod_four_eq_one hmin hgen
    (Int.squarefree_natCast.mpr hsf).neg (by omega)

/-- For squarefree `a ≠ 0` with `a % 4 ≠ 3`, the discriminant of `ℚ(√(-a))` is `-4 * a`. -/
theorem discr_imagQuadField_of_mod_four_ne_three {a : ℕ} [NeZero a] (hsf : Squarefree a)
    (ha4 : a % 4 ≠ 3) :
    NumberField.discr (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0) = -4 * (a : ℤ) := by
  obtain ⟨_, hmin, hgen⟩ := exists_gen_imagQuadField a
  rw [NumberField.discr_eq_four_mul_of_mod_four_ne_one hmin hgen
    (Int.squarefree_natCast.mpr hsf).neg (by omega)]; ring

private lemma discr_imagQuadField_one :
    NumberField.discr (QuadraticAlgebra ℚ ((-((1 : ℕ) : ℤ)) : ℚ) 0) = -4 := by
  simpa using discr_imagQuadField_of_mod_four_ne_three (a := 1) squarefree_one (by decide)

private lemma discr_imagQuadField_two :
    NumberField.discr (QuadraticAlgebra ℚ ((-((2 : ℕ) : ℤ)) : ℚ) 0) = -8 := by
  simpa using discr_imagQuadField_of_mod_four_ne_three Nat.prime_two.squarefree (by decide)

/-- A rational prime `p` is ramified in `ℚ(√(-a))` iff `(D / p) = 0`. -/
theorem kroneckerSym_discr_eq_zero_iff_mem_ramifiedPrimes {a p : ℕ} [NeZero a] (hp : p.Prime) :
    TauCeti.kroneckerSym (NumberField.discr (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) p = 0 ↔
      p ∈ NumberField.ramifiedPrimes (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0) := by
  have : Fact p.Prime := ⟨hp⟩
  have h := fundamentalDiscriminantChar_discr_eq_zero_iff (finrank_imagQuadField a) p
  rwa [← Int.cast_natCast p, fundamentalDiscriminantChar_intCast] at h

/-- A rational prime `p` splits in `ℚ(√(-a))` iff `(D / p) = 1`. -/
theorem kroneckerSym_discr_eq_one_iff_ncard_primesOver_eq_two {a p : ℕ} [NeZero a]
    (hp : p.Prime) :
    TauCeti.kroneckerSym (NumberField.discr (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) p = 1 ↔
      ((Ideal.span {(p : ℤ)}).primesOver
        (𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0))).ncard = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have h := fundamentalDiscriminantChar_discr_eq_one_iff (finrank_imagQuadField a) p
  rwa [← Int.cast_natCast p, fundamentalDiscriminantChar_intCast] at h

/-- A rational prime `p` is inert in `ℚ(√(-a))` iff `(D / p) = -1`. -/
theorem kroneckerSym_discr_eq_neg_one_iff_inert {a p : ℕ} [NeZero a] (hp : p.Prime) :
    TauCeti.kroneckerSym (NumberField.discr (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) p = -1 ↔
      p ∉ NumberField.ramifiedPrimes (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0) ∧
        ((Ideal.span {(p : ℤ)}).primesOver
          (𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0))).ncard = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h := fundamentalDiscriminantChar_discr_eq_neg_one_iff (finrank_imagQuadField a) p
  rwa [← Int.cast_natCast p, fundamentalDiscriminantChar_intCast] at h

/-- For `a % 4 = 3` and any integer `c`, `kroneckerSym (-a) c = kroneckerSym c a`. -/
theorem kroneckerSym_neg_eq_kroneckerSym_of_mod_four_eq_three {a : ℕ} (ha4 : a % 4 = 3)
    (c : ℤ) : TauCeti.kroneckerSym (-(a : ℤ)) c = TauCeti.kroneckerSym c a := by
  have hmod : (-(a : ℤ)) ≡ 1 [ZMOD 4] := by rw [Int.ModEq]; omega
  rw [TauCeti.kroneckerSym_eq_jacobiSym_natAbs hmod, Int.natAbs_neg, Int.natAbs_natCast,
    TauCeti.kroneckerSym_eq_jacobiSym c (Nat.odd_iff.mpr (by omega))]

/-- For every integer `c`, `kroneckerSym (-8) c = kroneckerSym (-2) c`. -/
theorem kroneckerSym_neg_eight_eq_kroneckerSym_neg_two (c : ℤ) :
    TauCeti.kroneckerSym (-8) c = TauCeti.kroneckerSym (-2) c := by
  rw [show (-8 : ℤ) = (-2 : ℤ) ^ 3 by norm_num, TauCeti.kroneckerSym_pow_left]
  rcases TauCeti.kroneckerSym_trichotomy (-2) c with h | h | h <;> simp [h]

end DiscriminantAndSplitting

/-! ### Part 2: Multiplicativity of the normalized norm-solution count -/

section Multiplicativity

private lemma finite_units_ringOfIntegers_neg (a : ℕ) [NeZero a] : Finite (RingInt a)ˣ :=
  have : Finite (normSolutions 1 a) := (finite_normSolutions 1 a).to_subtype
  Finite.of_equiv _ (unitsEquivNormSolutionsOne a).symm
private lemma natCard_units_pos (a : ℕ) [NeZero a] : 0 < Nat.card (RingInt a)ˣ :=
  have := finite_units_ringOfIntegers_neg a; Nat.card_pos
private lemma ne_zero_of_mem_normSolutionsFinset {a n : ℕ} [NeZero a] (hn : n ≠ 0)
    {z : RingInt a} (hz : z ∈ normSolutionsFinset n a) : z ≠ 0 := by
  intro h0; have h := mem_normSolutionsFinset.mp hz; rw [h0, Algebra.norm_zero] at h
  exact hn (by exact_mod_cast h.symm)
private lemma finset_card_eq_natCard_units_mul {α β : Type*} {a : ℕ} [NeZero a] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (hf : ∀ x ∈ (s : Set α), f x ∈ (t : Set β))
    (hfib : ∀ y ∈ t, Nonempty ((RingInt a)ˣ ≃ (({x ∈ s | f x = y} : Finset α) : Set α))) :
    s.card = Nat.card (RingInt a)ˣ * t.card := by
  have := finite_units_ringOfIntegers_neg a
  rw [Finset.card_eq_sum_card_fiberwise hf, Finset.sum_congr rfl fun y hy ↦ by
    obtain ⟨e⟩ := hfib y hy
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, ← Nat.card_congr e],
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- Normalized norm-solution count sending `0` to `0` and `n ≠ 0` to `|Y(n, a)| / |O^*|`. -/
noncomputable def normCountDivUnits (a : ℕ) [NeZero a] : ArithmeticFunction ℚ where
  toFun n := if n = 0 then 0 else ((normSolutions n a).ncard : ℚ) /
    (Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0))ˣ : ℚ)
  map_zero' := by simp

/-- Definitional unfolding of `normCountDivUnits`. -/
theorem normCountDivUnits_def (a : ℕ) [NeZero a] : normCountDivUnits a =
    { toFun := fun n ↦ if n = 0 then 0 else ((normSolutions n a).ncard : ℚ) /
        (Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0))ˣ : ℚ)
      map_zero' := by simp } := by rfl

/-- Evaluation of `normCountDivUnits a` at `n : ℕ`. -/
@[simp, grind =] theorem normCountDivUnits_apply (a : ℕ) [NeZero a] (n : ℕ) :
    normCountDivUnits a n = if n = 0 then 0 else ((normSolutions n a).ncard : ℚ) /
      (Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0))ˣ : ℚ) := by
  rw [normCountDivUnits_def]; rfl

/-- Evaluation of `normCountDivUnits a` at a nonzero `n : ℕ`. -/
theorem normCountDivUnits_apply_ne (a : ℕ) [NeZero a] {n : ℕ} (hn : n ≠ 0) :
    normCountDivUnits a n = ((normSolutions n a).ncard : ℚ) /
      (Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0))ˣ : ℚ) := by
  rw [normCountDivUnits_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]

/-- The normalized norm-solution count takes value `1` at `n = 1`. -/
theorem normCountDivUnits_one (a : ℕ) [NeZero a] : normCountDivUnits a 1 = 1 := by
  rw [normCountDivUnits_apply_ne a one_ne_zero, ncard_normSolutions_one]
  exact div_self (Nat.cast_ne_zero.mpr (natCard_units_pos a).ne')

private lemma norm_natAbs_multiset_prod {a : ℕ} [NeZero a] (M : Multiset (RingInt a)) :
    (Algebra.norm ℤ M.prod).natAbs = (M.map fun π ↦ (Algebra.norm ℤ π).natAbs).prod := by
  induction M using Multiset.induction_on <;> simp [*, Int.natAbs_mul]
private lemma coprime_multiset_prod_of_forall {n : ℕ} (M : Multiset ℕ)
    (hM : ∀ k ∈ M, k.Coprime n) : M.prod.Coprime n := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x l ih => exact Multiset.prod_cons x l ▸
      (hM x (by simp)).mul_left (ih fun k hk ↦ hM k (by simp [hk]))
private lemma exists_prime_nat_dvd_norm_of_prime {a : ℕ} [NeZero a] {π : RingInt a}
    (hπ : Prime π) :
    ∃ p : ℕ, p.Prime ∧ (Algebra.norm ℤ π).natAbs ∣ p ^ 2 ∧ p ∣ (Algebra.norm ℤ π).natAbs := by
  set Nπ : ℕ := (Algebra.norm ℤ π).natAbs
  have hN0 : Nπ ≠ 0 := by
    have := norm_gt_one_of_not_isUnit_ringOfIntegers_neg hπ.ne_zero hπ.not_isUnit; omega
  have hdvdN : π ∣ (Nat.castRingHom (RingInt a)) Nπ.primeFactorsList.prod := ⟨imagConj a π, by
    rw [Nat.prod_primeFactorsList hN0]; change (Nπ : RingInt a) = π * imagConj a π
    rw [← Int.cast_natCast Nπ, Int.natAbs_of_nonneg (norm_nonneg_ringOfIntegers_neg a π),
      mul_imagConj_eq_norm]⟩
  rw [map_list_prod, hπ.dvd_prod_iff] at hdvdN
  obtain ⟨_, hx, hπp⟩ := hdvdN; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  have hndvd : Algebra.norm ℤ π ∣ (p : ℤ) ^ 2 := by
    have hnp : Algebra.norm ℤ (p : RingInt a) = (p : ℤ) ^ 2 := by
      simpa using norm_intCast_add_intCast_mul_imagSqrt a p 0
    have hm := map_dvd (Algebra.norm ℤ) hπp
    change Algebra.norm ℤ π ∣ Algebra.norm ℤ (p : RingInt a) at hm
    rwa [hnp] at hm
  exact ⟨p, Nat.prime_of_mem_primeFactorsList hp,
    by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hndvd, Nat.dvd_of_mem_primeFactorsList hp⟩
private lemma exists_mul_normSolutions_of_coprime {a m n : ℕ} [NeZero a]
    (ha : a ∈ TauCeti.heegnerNumbers) (hm : m ≠ 0) (hn : n ≠ 0) (hcop : m.Coprime n)
    {z : RingInt a} (hz : z ∈ normSolutionsFinset (m * n) a) :
    ∃ z₁ ∈ normSolutionsFinset m a, ∃ z₂ ∈ normSolutionsFinset n a, z₁ * z₂ = z := by
  open UniqueFactorizationMonoid in
  have : UniqueFactorizationMonoid (RingInt a) :=
    uniqueFactorizationMonoid_of_mem_heegnerNumbers ha
  have hz_norm := mem_normSolutionsFinset.mp hz; set S := factors z
  obtain ⟨u, hu⟩ := factors_prod (ne_zero_of_mem_normSolutionsFinset (mul_ne_zero hm hn) hz)
  let pPred : RingInt a → Prop := fun π ↦ (Algebra.norm ℤ π).natAbs ∣ m
  classical
  let z₁ := (S.filter pPred).prod * (u : RingInt a)
  let z₂ := (S.filter (fun π ↦ ¬ pPred π)).prod
  have hprod : z₁ * z₂ = z := by
    dsimp [z₁, z₂]; rw [mul_right_comm, ← Multiset.prod_add, Multiset.filter_add_not, hu]
  have hcop₁ : (Algebra.norm ℤ z₁).natAbs.Coprime n := by
    rw [show (Algebra.norm ℤ z₁).natAbs =
        ((S.filter pPred).map fun π ↦ (Algebra.norm ℤ π).natAbs).prod by
      simp [z₁, isUnit_iff_norm_eq_one_ringOfIntegers_neg.mp u.isUnit, norm_natAbs_multiset_prod]]
    exact coprime_multiset_prod_of_forall _ fun k hk ↦ by
      obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.mp hk
      exact Nat.Coprime.coprime_dvd_left (Multiset.mem_filter.mp hπ).2 hcop
  have hcop₂ : (Algebra.norm ℤ z₂).natAbs.Coprime m := by
    rw [show z₂ = _ from rfl, norm_natAbs_multiset_prod]
    refine coprime_multiset_prod_of_forall _ fun k hk ↦ ?_
    obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.mp hk
    obtain ⟨hπS, hnot⟩ := Multiset.mem_filter.mp hπ
    obtain ⟨p, hp, hN_sq, _⟩ := exists_prime_nat_dvd_norm_of_prime (prime_of_factor π hπS)
    have hNdvd : (Algebra.norm ℤ π).natAbs ∣ m * n := by
      exact_mod_cast Int.natAbs_dvd_natAbs.mpr (hz_norm ▸ map_dvd (Algebra.norm ℤ)
        (dvd_trans (Multiset.dvd_prod hπS) ⟨(u : _), hu.symm⟩))
    have hpm : ¬ p ∣ m := fun hd ↦ hnot <| (((hp.coprime_iff_not_dvd.mpr fun h ↦
      hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hd h)).pow_left 2).coprime_dvd_left
      hN_sq).dvd_of_dvd_mul_right hNdvd
    exact ((hp.coprime_iff_not_dvd.mpr hpm).pow_left 2).coprime_dvd_left hN_sq
  have hmul : (Algebra.norm ℤ z₁).natAbs * (Algebra.norm ℤ z₂).natAbs = m * n := by
    rw [← Int.natAbs_mul, ← map_mul, hprod, hz_norm, Int.natAbs_natCast]
  have hm_eq : (Algebra.norm ℤ z₁).natAbs = m := Nat.dvd_antisymm
    (hcop₁.dvd_of_dvd_mul_right (hmul ▸ dvd_mul_right _ _))
    (hcop₂.symm.dvd_of_dvd_mul_right (hmul.symm ▸ dvd_mul_right m n))
  have hn_eq : (Algebra.norm ℤ z₂).natAbs = n :=
    Nat.mul_left_cancel (Nat.pos_of_ne_zero hm) (hm_eq ▸ hmul)
  have toMem : ∀ w k, (Algebra.norm ℤ w).natAbs = k → w ∈ normSolutionsFinset k a := fun w k hk ↦
    by rw [mem_normSolutionsFinset, ← Int.natAbs_of_nonneg (norm_nonneg_ringOfIntegers_neg a w),
      hk]
  exact ⟨z₁, toMem z₁ m hm_eq, z₂, toMem z₂ n hn_eq, hprod⟩
private lemma exists_unit_eq_mul_of_mul_eq {a m n : ℕ} [NeZero a] (hm : m ≠ 0)
    (hcop : m.Coprime n) {z₁ w₁ z₂ w₂ : RingInt a} (hz₁ : z₁ ∈ normSolutionsFinset m a)
    (hw₁ : w₁ ∈ normSolutionsFinset m a) (hw₂ : w₂ ∈ normSolutionsFinset n a)
    (heq : w₁ * w₂ = z₁ * z₂) : ∃ u : (RingInt a)ˣ,
      w₁ = z₁ * (u : RingInt a) ∧ w₂ = ((u⁻¹ : (RingInt a)ˣ) : RingInt a) * z₂ := by
  have hz₁_dvd : z₁ ∣ (m : RingInt a) := ⟨imagConj a z₁,
    by rw [mul_imagConj_eq_norm, mem_normSolutionsFinset.mp hz₁, Int.cast_natCast m]⟩
  have hw₂_dvd : w₂ ∣ (n : RingInt a) := ⟨imagConj a w₂,
    by rw [mul_imagConj_eq_norm, mem_normSolutionsFinset.mp hw₂, Int.cast_natCast n]⟩
  have hcop_mn : IsCoprime (m : RingInt a) (n : RingInt a) := by
    simpa using (Nat.isCoprime_iff_coprime.mpr hcop).map (Int.castRingHom (RingInt a))
  obtain ⟨c, hc⟩ := ((hcop_mn.of_isCoprime_of_dvd_left hz₁_dvd).of_isCoprime_of_dvd_right
    hw₂_dvd).dvd_of_dvd_mul_right ⟨z₂, heq⟩
  have hnc : Algebra.norm ℤ c = 1 := mul_left_cancel₀ (Int.natCast_ne_zero.mpr hm) <| by
    have hnorm := congrArg (Algebra.norm ℤ) hc
    rw [map_mul, mem_normSolutionsFinset.mp hz₁, mem_normSolutionsFinset.mp hw₁] at hnorm
    linear_combination -hnorm
  obtain ⟨u, rfl⟩ := isUnit_iff_norm_eq_one_ringOfIntegers_neg.mpr hnc
  have hcancel := mul_left_cancel₀ (ne_zero_of_mem_normSolutionsFinset hm hz₁)
    (show z₁ * ((u : RingInt a) * w₂) = z₁ * z₂ by linear_combination heq - w₂ * hc)
  exact ⟨u, hc, by simpa [← mul_assoc] using congrArg ((u⁻¹ : (RingInt a)ˣ).1 * ·) hcancel⟩

/-- For a Heegner number `a` and coprime `m, n : ℕ`,
`|Y(m, a)| * |Y(n, a)| = |O_{ℚ(√(-a))}^*| * |Y(mn, a)|`. -/
theorem ncard_normSolutions_mul_of_coprime {a m n : ℕ} [NeZero a]
    (ha : a ∈ TauCeti.heegnerNumbers) (hcop : m.Coprime n) :
    (normSolutions m a).ncard * (normSolutions n a).ncard =
      Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0))ˣ *
        (normSolutions (m * n) a).ncard := by
  rcases eq_or_ne m 0 with rfl | hm
  · obtain rfl : n = 1 := (Nat.coprime_zero_left n).mp hcop
    rw [ncard_normSolutions_zero, ncard_normSolutions_one]; ring
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl : m = 1 := (Nat.coprime_zero_right m).mp hcop
    rw [ncard_normSolutions_zero, ncard_normSolutions_one]
  rw [ncard_normSolutions_eq_card, ncard_normSolutions_eq_card, ncard_normSolutions_eq_card,
    ← Finset.card_product]
  classical
  refine finset_card_eq_natCard_units_mul (normSolutionsFinset m a ×ˢ normSolutionsFinset n a)
    (normSolutionsFinset (m * n) a) (fun p ↦ p.1 * p.2) (fun ⟨x, y⟩ hxy ↦ by
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hxy) with ⟨hx, hy⟩
      simp [mem_normSolutionsFinset.mp hx, mem_normSolutionsFinset.mp hy]) (fun z hz ↦ ?_)
  obtain ⟨z₁, hz₁, z₂, hz₂, hprod⟩ := exists_mul_normSolutions_of_coprime ha hm hn hcop hz
  exact ⟨Equiv.ofBijective (fun u : (RingInt a)ˣ ↦
      ⟨(z₁ * (u : _), ((u⁻¹ : (RingInt a)ˣ) : RingInt a) * z₂), by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_normSolutionsFinset,
          map_mul, mem_normSolutionsFinset.mp hz₁, mem_normSolutionsFinset.mp hz₂,
          isUnit_iff_norm_eq_one_ringOfIntegers_neg.mp u.isUnit,
          isUnit_iff_norm_eq_one_ringOfIntegers_neg.mp u⁻¹.isUnit, mul_one, one_mul, true_and]
        rw [mul_assoc z₁, ← mul_assoc (↑u : RingInt a), ← Units.val_mul, mul_inv_cancel,
          Units.val_one, one_mul, hprod]⟩)
    ⟨fun _ _ hu ↦ Units.ext (mul_left_cancel₀ (ne_zero_of_mem_normSolutionsFinset hm hz₁)
        (congrArg (fun x ↦ x.1.1) hu)),
      fun ⟨⟨w₁, w₂⟩, hmem⟩ ↦ by
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hmem
        obtain ⟨u, hu₁, hu₂⟩ := exists_unit_eq_mul_of_mul_eq hm hcop hz₁ hmem.1.1 hmem.1.2
          (hmem.2.trans hprod.symm)
        exact ⟨u, Subtype.ext (Prod.ext hu₁.symm hu₂.symm)⟩⟩⟩

/-- For every Heegner number `a`, `normCountDivUnits a` is a multiplicative arithmetic
function. -/
theorem isMultiplicative_normCountDivUnits {a : ℕ} [NeZero a]
    (ha : a ∈ TauCeti.heegnerNumbers) : (normCountDivUnits a).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
    ⟨normCountDivUnits_one a, fun {m n} hm hn hcop ↦ ?_⟩
  rw [normCountDivUnits_apply_ne a (mul_ne_zero hm hn), normCountDivUnits_apply_ne a hm,
    normCountDivUnits_apply_ne a hn]
  have hu0 : (Nat.card (RingInt a)ˣ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (natCard_units_pos a).ne'
  have hmul : ((normSolutions m a).ncard : ℚ) * ((normSolutions n a).ncard : ℚ) =
      (Nat.card (RingInt a)ˣ : ℚ) * ((normSolutions (m * n) a).ncard : ℚ) := by
    exact_mod_cast ncard_normSolutions_mul_of_coprime ha hcop
  field_simp [hu0]; linarith

end Multiplicativity

/-! ### Part 3: Prime-power norm counts and divisor-sum formulas -/

section PrimePowersAndDivisorSums

private lemma ncard_normSolutions_eq_natCard_units_mul_ncard_absNorm {a n : ℕ} [NeZero a]
    (ha : a ∈ TauCeti.heegnerNumbers) (hn : n ≠ 0) :
    (normSolutions n a).ncard =
      Nat.card (RingInt a)ˣ * {I : Ideal (RingInt a) | I.absNorm = n}.ncard := by
  have := isPrincipalIdealRing_of_mem_heegnerNumbers ha
  let S_ideal : Finset (Ideal (RingInt a)) :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).toFinset
  have hS : (S_ideal : Set (Ideal (RingInt a))).ncard =
      {I : Ideal (RingInt a) | I.absNorm = n}.ncard := by congr 1; simp [S_ideal]
  rw [ncard_normSolutions_eq_card, ← hS, Set.ncard_coe_finset]
  classical
  refine finset_card_eq_natCard_units_mul (normSolutionsFinset n a) S_ideal
    (fun z ↦ Ideal.span ({z} : Set (RingInt a))) (fun z hz ↦ by
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      change Ideal.absNorm (Ideal.span ({z} : Set (RingInt a))) = n
      rw [Ideal.absNorm_span_singleton, mem_normSolutionsFinset.mp (Finset.mem_coe.mp hz),
        Int.natAbs_natCast]) (fun I hI ↦ ?_)
  have hIn : I.absNorm = n := by simpa [S_ideal] using hI
  let z₀ := Submodule.IsPrincipal.generator I
  have hsp : Ideal.span ({z₀} : Set (RingInt a)) = I :=
    Submodule.IsPrincipal.span_singleton_generator I
  have hz₀_norm : Algebra.norm ℤ z₀ = (n : ℤ) := by
    rw [← Int.natAbs_of_nonneg (norm_nonneg_ringOfIntegers_neg a z₀),
      ← Ideal.absNorm_span_singleton, hsp, hIn]
  have hz₀0 : z₀ ≠ 0 := fun h0 ↦ hn (by
    rw [h0, Algebra.norm_zero] at hz₀_norm; exact_mod_cast hz₀_norm.symm)
  exact ⟨Equiv.ofBijective (fun u : (RingInt a)ˣ ↦ ⟨z₀ * (u : _), by
      simp only [Finset.mem_coe, Finset.mem_filter, mem_normSolutionsFinset, map_mul, hz₀_norm,
        isUnit_iff_norm_eq_one_ringOfIntegers_neg.mp u.isUnit, mul_one, ← hsp,
        Ideal.span_singleton_eq_span_singleton, true_and]
      exact ⟨u⁻¹, by simp⟩⟩)
    ⟨fun _ _ hu ↦ Units.ext (mul_left_cancel₀ hz₀0 (congrArg Subtype.val hu)), fun ⟨w, hw⟩ ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hw
      obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton (α := RingInt a)).mp
        (hsp.trans hw.2.symm)
      exact ⟨u, Subtype.ext hu⟩⟩⟩
private lemma exists_primesOver_dvd_of_dvd_absNorm {a p : ℕ} [NeZero a] (hp : p.Prime)
    {I : Ideal (RingInt a)} (hpdvd : p ∣ I.absNorm) :
    ∃ Q ∈ (Ideal.span {(p : ℤ)}).primesOver (RingInt a), Q ∣ I :=
  have ⟨Q, hQmax, hQunder, hQdvd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I hpdvd
  ⟨Q, ⟨hQmax.isPrime, ⟨hQunder.symm⟩⟩, hQdvd⟩
private lemma set_absNorm_eq_pow_ramified {a p : ℕ} [NeZero a] (hp : p.Prime)
    (hram : p ∈ NumberField.ramifiedPrimes (ImagQuadField a)) (k : ℕ) :
    {I : Ideal (RingInt a) | I.absNorm = p ^ k}.ncard = 1 := by
  have : Fact p.Prime := ⟨hp⟩; have hK := finrank_imagQuadField a
  obtain ⟨⟨𝔭, _, _⟩⟩ :=
    (inferInstance : Nonempty ((Ideal.span {(p : ℤ)}).primesOver (RingInt a)))
  have hset_p := NumberField.primesOver_eq_singleton_of_mem_ramifiedPrimes hK hram 𝔭
  have h𝔭_norm := NumberField.absNorm_eq_of_mem_ramifiedPrimes hK hram 𝔭
  suffices h : ∀ m : ℕ, {I : Ideal (RingInt a) | I.absNorm = p ^ m} = {𝔭 ^ m} by
    rw [h k, Set.ncard_singleton]
  intro m; ext I; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hI ↦ ?_, fun hI ↦ by rw [hI, map_pow, h𝔭_norm]⟩
  induction m generalizing I with
  | zero => rw [pow_zero, Ideal.absNorm_eq_one_iff] at hI; simp [hI]
  | succ m ih =>
    obtain ⟨Q, hQ, J, rfl⟩ :=
      exists_primesOver_dvd_of_dvd_absNorm hp (hI ▸ dvd_pow_self p m.succ_ne_zero)
    rw [hset_p, Set.mem_singleton_iff] at hQ; subst hQ
    rw [ih J (Nat.mul_left_cancel hp.pos (by rwa [map_mul, h𝔭_norm, pow_succ'] at hI)), pow_succ']
private lemma set_absNorm_eq_pow_inert {a p : ℕ} [NeZero a] (hp : p.Prime)
    (hnram : p ∉ NumberField.ramifiedPrimes (ImagQuadField a))
    (hcard1 : ((Ideal.span {(p : ℤ)}).primesOver (RingInt a)).ncard = 1) (k : ℕ) :
    {I : Ideal (RingInt a) | I.absNorm = p ^ k}.ncard = if Even k then 1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩; obtain ⟨𝔭, hset_p⟩ := Set.ncard_eq_one.mp hcard1
  have h𝔭_mem : 𝔭 ∈ (Ideal.span {(p : ℤ)}).primesOver (RingInt a) :=
    hset_p ▸ Set.mem_singleton 𝔭
  have ⟨h𝔭_prime, h𝔭_over⟩ := h𝔭_mem
  have he : 𝔭.ramificationIdx ℤ = 1 := Algebra.IsUnramifiedIn.ramificationIdx_eq_one (R := ℤ)
    (by_contra fun h ↦ hnram (NumberField.mem_ramifiedPrimes_iff.mpr ⟨hp, h⟩))
    (𝔓 := 𝔭) h𝔭_over
  have hf : 𝔭.inertiaDeg ℤ = 2 := by
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (RingInt a)
    rw [NumberField.RingOfIntegers.rank, finrank_imagQuadField a, Finset.sum_eq_single ⟨𝔭,
      h𝔭_mem⟩ (fun q _ hne ↦ absurd (Subtype.ext (Set.mem_singleton_iff.mp (hset_p ▸ q.2))) hne)
      (fun h ↦ absurd (Finset.mem_univ _) h), he, one_mul] at hsum; exact hsum
  have h𝔭_norm : 𝔭.absNorm = p ^ 2 := by
    have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    have hne : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by simpa using hp0
    have : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
      ((Ideal.span_singleton_prime hp0).mpr (Nat.prime_iff_prime_int.mp hp)).isMaximal hne
    have : 𝔭.IsMaximal := h𝔭_prime.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hne 𝔭)
    rw [← Ideal.pow_inertiaDeg p 𝔭, hf]
  have hmain : ∀ m : ℕ, ∀ I : Ideal (RingInt a),
      I.absNorm = p ^ m ↔ ∃ t : ℕ, m = 2 * t ∧ I = 𝔭 ^ t := fun m ↦ by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rcases m with _ | _ | m
      · exact fun I ↦ ⟨fun h ↦ ⟨0, rfl, by
            rw [pow_zero, Ideal.absNorm_eq_one_iff] at h; simp [h]⟩,
          fun ⟨t, ht, hI⟩ ↦ by subst hI; rw [show t = 0 by omega, pow_zero, map_one, pow_zero]⟩
      · refine fun I ↦ ⟨fun hI ↦ ?_, fun ⟨t, ht, _⟩ ↦ by omega⟩
        obtain ⟨Q, hQ, J, rfl⟩ := exists_primesOver_dvd_of_dvd_absNorm hp (by rw [hI]; simp)
        rw [hset_p, Set.mem_singleton_iff] at hQ; subst hQ
        rw [zero_add, pow_one, map_mul, h𝔭_norm] at hI
        exact absurd (Nat.le_of_dvd hp.pos ⟨J.absNorm, hI.symm⟩) (by nlinarith [hp.two_le])
      · refine fun I ↦ ⟨fun hI ↦ ?_, fun ⟨t, ht, hI⟩ ↦ by
            rw [hI, map_pow, h𝔭_norm, ← pow_mul, ← ht]⟩
        obtain ⟨Q, hQ, J, rfl⟩ :=
          exists_primesOver_dvd_of_dvd_absNorm hp (hI ▸ dvd_pow_self p (Nat.succ_ne_zero _))
        rw [hset_p, Set.mem_singleton_iff] at hQ; subst hQ; rw [map_mul, h𝔭_norm] at hI
        obtain ⟨t, rfl, rfl⟩ :=
          (ih m (by omega) J).mp (Nat.mul_left_cancel (pow_pos hp.pos 2) (hI.trans (by ring)))
        exact ⟨t + 1, by omega, by rw [pow_succ']⟩
  rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
  · rw [show {I : Ideal (RingInt a) | I.absNorm = p ^ (2 * t)} = {𝔭 ^ t} from by
        ext I; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hmain]
        exact ⟨fun ⟨u, _, hI⟩ ↦ by rwa [show u = t by omega] at hI, fun h ↦ ⟨t, rfl, h⟩⟩,
      Set.ncard_singleton, ite_eq_left_iff.mpr fun h ↦ absurd (even_two_mul t) h]
  · rw [show {I : Ideal (RingInt a) | I.absNorm = p ^ (2 * t + 1)} = ∅ from by
        ext I; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hmain]
        rintro ⟨u, _, _⟩; omega,
      Set.ncard_empty,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨t, rfl⟩)]
private lemma sum_range_neg_one_pow (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j) = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    rcases Nat.even_or_odd k with hk | hk
    · simp [hk, mt Nat.even_add_one.mp (not_not.mpr hk), hk.neg_one_pow]
    · simp [Nat.not_even_iff_odd.mpr hk, hk.add_one, hk.neg_one_pow]
private lemma set_absNorm_eq_pow_split {a p : ℕ} [NeZero a] (ha : a ∈ TauCeti.heegnerNumbers)
    (hp : p.Prime) (hcard2 : ((Ideal.span {(p : ℤ)}).primesOver (RingInt a)).ncard = 2)
    (k : ℕ) : {I : Ideal (RingInt a) | I.absNorm = p ^ k}.ncard = k + 1 := by
  have : Fact p.Prime := ⟨hp⟩; have hK := finrank_imagQuadField a
  have := isPrincipalIdealRing_of_mem_heegnerNumbers ha
  let S := (Ideal.span {(p : ℤ)}).primesOver (RingInt a)
  obtain ⟨𝔭₁, 𝔭₂, hne, hset⟩ := Set.ncard_eq_two.mp hcard2
  have h𝔭₁ : 𝔭₁ ∈ S := by dsimp [S]; rw [hset]; exact Set.mem_insert 𝔭₁ {𝔭₂}
  have h𝔭₂ : 𝔭₂ ∈ S := by dsimp [S]; rw [hset]; exact Set.mem_insert_of_mem _ rfl
  have hnorm_eq : ∀ P ∈ S, P.absNorm = p := fun P hP ↦
    @Ideal.absNorm_eq_of_ncard_primesOver_eq_finrank (ImagQuadField a) _ _ p P hP.1 hP.2
      (hcard2.trans hK.symm)
  have h𝔭₁_norm := hnorm_eq 𝔭₁ h𝔭₁; have h𝔭₂_norm := hnorm_eq 𝔭₂ h𝔭₂
  have hdesc : ∀ m : ℕ, {I : Ideal (RingInt a) | I.absNorm = p ^ m} =
      Set.image (fun j : Fin (m + 1) ↦ 𝔭₁ ^ (j : ℕ) * 𝔭₂ ^ (m - j)) Set.univ := fun m ↦ by
    induction m with
    | zero =>
      ext I; simp only [pow_zero, Set.mem_ofPred_eq, Ideal.absNorm_eq_one_iff, Set.mem_image,
        Set.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨0, by simp [h]⟩, fun ⟨j, h⟩ ↦ by simp [Fin.eq_zero j] at h; exact h.symm⟩
    | succ m ih =>
      ext I; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
      refine ⟨fun hI ↦ ?_, fun ⟨j, hj⟩ ↦ by rw [← hj, map_mul, map_pow, map_pow, h𝔭₁_norm,
        h𝔭₂_norm, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.isLt)]⟩
      obtain ⟨Q, hQ, J, rfl⟩ :=
        exists_primesOver_dvd_of_dvd_absNorm hp (hI ▸ dvd_pow_self p m.succ_ne_zero)
      rw [hset] at hQ; rcases hQ with rfl | rfl
      · obtain ⟨j, _, hj⟩ := ih ▸ (show J ∈ {K : Ideal _ | K.absNorm = p ^ m} from
          Nat.mul_left_cancel hp.pos (by rwa [map_mul, h𝔭₁_norm, pow_succ'] at hI))
        exact ⟨j.succ, by simp [← hj, pow_succ']; ring⟩
      · obtain ⟨j, _, hj⟩ := ih ▸ (show J ∈ {K : Ideal _ | K.absNorm = p ^ m} from
          Nat.mul_left_cancel hp.pos (by rwa [map_mul, h𝔭₂_norm, pow_succ'] at hI))
        exact ⟨j.castSucc, by
          simp [Nat.succ_sub (Nat.lt_succ_iff.mp j.isLt), ← hj, pow_succ]; ring⟩
  have hgen : ∀ P ∈ S, P.absNorm = p → ∃ π : RingInt a,
      π ≠ 0 ∧ Prime π ∧ Ideal.span ({π} : Set (RingInt a)) = P := fun P hP hPn ↦ by
    let π := Submodule.IsPrincipal.generator P
    have hsp : Ideal.span ({π} : Set (RingInt a)) = P :=
      Submodule.IsPrincipal.span_singleton_generator P
    have hπ0 : π ≠ 0 := fun h0 ↦ hp.ne_zero
      (by rw [← hPn, ← hsp, h0, Ideal.span_singleton_zero, Ideal.absNorm_bot])
    exact ⟨π, hπ0, (Ideal.span_singleton_prime hπ0).mp (hsp.symm ▸ hP.1), hsp⟩
  obtain ⟨π₁, hπ₁0, hπ₁p, hsp₁⟩ := hgen 𝔭₁ h𝔭₁ h𝔭₁_norm
  obtain ⟨π₂, _, hπ₂p, hsp₂⟩ := hgen 𝔭₂ h𝔭₂ h𝔭₂_norm
  have hndvd : ¬ π₁ ∣ π₂ := fun hd ↦ hne <| by
    rw [← hsp₁, ← hsp₂, Ideal.span_singleton_eq_span_singleton]
    exact hπ₁p.irreducible.associated_of_dvd hπ₂p.irreducible hd
  have hlt : ∀ {j₁ j₂ : Fin (k + 1)}, j₁ < j₂ →
      𝔭₁ ^ (j₁ : ℕ) * 𝔭₂ ^ (k - j₁) ≠ 𝔭₁ ^ (j₂ : ℕ) * 𝔭₂ ^ (k - j₂) := fun {j₁ j₂} hlt heq ↦ by
    rw [← hsp₁, ← hsp₂] at heq
    simp only [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_span_singleton] at heq
    have hdiv : π₁ ^ (j₁ : ℕ) * π₁ ∣ π₁ ^ (j₂ : ℕ) :=
      pow_succ π₁ (j₁ : ℕ) ▸ pow_dvd_pow π₁ (by omega : (j₁ : ℕ) + 1 ≤ j₂)
    exact hndvd (hπ₁p.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (pow_ne_zero _ hπ₁0)).mp
      (dvd_trans (dvd_mul_of_dvd_left hdiv _) heq.symm.dvd)))
  rw [hdesc k, Set.ncard_image_of_injective _ (fun j₁ j₂ heq ↦ by_contra fun hne' ↦
    (lt_or_gt_of_ne hne').elim (fun h ↦ absurd heq (hlt h)) (fun h ↦ absurd heq.symm (hlt h))),
    Set.ncard_univ, Nat.card_fin]

/-- For a Heegner number `a`, rational prime `p`, and `k : ℕ`,
`|Y(p ^ k, a)| = |O_{ℚ(√(-a))}^*| * ∑_{j=0}^k (D / p) ^ j`. -/
theorem ncard_normSolutions_prime_pow {a p : ℕ} [NeZero a] (ha : a ∈ TauCeti.heegnerNumbers)
    (hp : p.Prime) (k : ℕ) :
    ((normSolutions (p ^ k) a).ncard : ℤ) =
      (Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0))ˣ : ℤ) *
        ∑ j ∈ Finset.range (k + 1),
          TauCeti.kroneckerSym (NumberField.discr (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) p ^
            j := by
  rw [ncard_normSolutions_eq_natCard_units_mul_ncard_absNorm ha (pow_ne_zero k hp.ne_zero),
    Nat.cast_mul]; congr 1
  rcases TauCeti.kroneckerSym_trichotomy (NumberField.discr (ImagQuadField a)) p with h | h | h
  · rw [h, set_absNorm_eq_pow_ramified hp
        ((kroneckerSym_discr_eq_zero_iff_mem_ramifiedPrimes hp).mp h), Nat.cast_one,
      Finset.sum_eq_single 0 (fun j _ hj ↦ zero_pow hj) (by simp), pow_zero]
  · rw [h, set_absNorm_eq_pow_split ha hp
        ((kroneckerSym_discr_eq_one_iff_ncard_primesOver_eq_two hp).mp h)]
    simp [Nat.cast_add]
  · obtain ⟨hnram, hcard1⟩ := (kroneckerSym_discr_eq_neg_one_iff_inert hp).mp h
    rw [h, sum_range_neg_one_pow, set_absNorm_eq_pow_inert hp hnram hcard1]; split_ifs <;> simp

private noncomputable def kronFun (D : ℤ) : ArithmeticFunction ℤ where
  toFun n := if n = 0 then 0 else TauCeti.kroneckerSym D n
  map_zero' := by simp
private lemma isMultiplicative_kronFun {D : ℤ} (hD : D ≠ -1) : (kronFun D).IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨by simp [kronFun], fun hm hn _ ↦ by
    simp [kronFun, hm, hn, TauCeti.kroneckerSym_mul_right_of_ne_neg_one hD]⟩
private lemma zeta_mul_kronFun_apply (D : ℤ) (n : ℕ) :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * kronFun D) n =
      ∑ c ∈ n.divisors, TauCeti.kroneckerSym D c := by
  rw [ArithmeticFunction.coe_zeta_mul_apply]
  exact Finset.sum_congr rfl fun c hc ↦ by simp [kronFun, (Nat.pos_of_mem_divisors hc).ne']
private lemma zeta_mul_kronFun_prime_pow (D : ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * kronFun D) (p ^ k) =
      ∑ j ∈ Finset.range (k + 1), TauCeti.kroneckerSym D p ^ j := by
  rw [zeta_mul_kronFun_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ ↦ by simpa using TauCeti.kroneckerSym_pow_right D p j

/-- For a Heegner number `a` and `n ≠ 0`, `|Y(n, a)| = |O^*| * ∑_{c ∣ n} (D / c)`. -/
theorem ncard_normSolutions_eq_mul_sum_divisors {a n : ℕ} [NeZero a]
    (ha : a ∈ TauCeti.heegnerNumbers) (hn : n ≠ 0) :
    ((normSolutions n a).ncard : ℤ) =
      (Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0))ˣ : ℤ) *
        ∑ c ∈ n.divisors,
          TauCeti.kroneckerSym (NumberField.discr (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) c := by
  let D : ℤ := NumberField.discr (ImagQuadField a)
  have hD_ne : D ≠ -1 := by
    have := (TauCeti.Multiquadratic.isFundamentalDiscr_discr
      (finrank_imagQuadField a)).emod_four_eq_zero_or_one
    omega
  let rhs : ArithmeticFunction ℚ :=
    (((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * kronFun D : ArithmeticFunction ℤ) :
      ArithmeticFunction ℚ)
  have hu0 : (Nat.card (RingInt a)ˣ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (natCard_units_pos a).ne'
  have heq : normCountDivUnits a = rhs := by
    refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers (normCountDivUnits a)
      (isMultiplicative_normCountDivUnits ha) rhs
      ((ArithmeticFunction.isMultiplicative_zeta.natCast).mul
        (isMultiplicative_kronFun hD_ne)).intCast).mpr fun p k hp ↦ ?_
    rw [normCountDivUnits_apply_ne a (pow_ne_zero k hp.ne_zero), ArithmeticFunction.intCoe_apply,
      zeta_mul_kronFun_prime_pow D hp k]
    have hQ : ((normSolutions (p ^ k) a).ncard : ℚ) = (Nat.card (RingInt a)ˣ : ℚ) *
        ((∑ j ∈ Finset.range (k + 1), TauCeti.kroneckerSym D p ^ j : ℤ) : ℚ) := by
      exact_mod_cast ncard_normSolutions_prime_pow ha hp k
    rw [hQ, mul_div_cancel_left₀ _ hu0]
  have hn_eq := congrArg (fun f : ArithmeticFunction ℚ ↦ f n) heq
  rw [normCountDivUnits_apply_ne a hn, ArithmeticFunction.intCoe_apply,
    zeta_mul_kronFun_apply] at hn_eq
  exact_mod_cast (div_eq_iff hu0).mp hn_eq |>.trans (mul_comm _ _)

/-- For a Heegner number `a` with `a % 4 = 3` and `n ≠ 0`,
`|Y(n, a)| = |O^*| * ∑_{c ∣ n} (c / a)`. -/
theorem ncard_normSolutions_eq_mul_sum_divisors_of_mod_four_eq_three {a n : ℕ} [NeZero a]
    (ha : a ∈ TauCeti.heegnerNumbers) (ha4 : a % 4 = 3) (hn : n ≠ 0) :
    ((normSolutions n a).ncard : ℤ) =
      (Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0))ˣ : ℤ) *
        ∑ c ∈ n.divisors, TauCeti.kroneckerSym c a := by
  rw [ncard_normSolutions_eq_mul_sum_divisors ha hn,
    discr_imagQuadField_of_mod_four_eq_three (TauCeti.squarefree_of_mem_heegnerNumbers ha) ha4]
  congr 1; exact Finset.sum_congr rfl fun c _ ↦
    kroneckerSym_neg_eq_kroneckerSym_of_mod_four_eq_three ha4 c

end PrimePowersAndDivisorSums

/-! ### Part 4: Representation counts for $a = 1, 2$ and $a = 7$ -/

section RepresentationsOneTwoSeven

/-- Representation count for `x ^ 2 + y ^ 2 = n` (`n ≠ 0`): `4 * ∑_{c ∣ n} (-4 / c)`. -/
theorem ncard_quadFormSolutions_one {n : ℕ} (hn : n ≠ 0) :
    ((quadFormSolutions n 1).ncard : ℤ) = 4 * ∑ c ∈ n.divisors, TauCeti.kroneckerSym (-4) c := by
  rw [ncard_quadFormSolutions_eq_ncard_normSolutions_of_mod_four_eq_one_or_two n squarefree_one
    (Or.inl rfl), ncard_normSolutions_eq_mul_sum_divisors
    (TauCeti.mem_heegnerNumbers.mpr (Or.inl rfl)) hn,
    natCard_units_ringOfIntegers_neg squarefree_one, discr_imagQuadField_one]; simp

/-- Representation count for `x ^ 2 + 2 * y ^ 2 = n` (`n ≠ 0`): `2 * ∑_{c ∣ n} (-2 / c)`. -/
theorem ncard_quadFormSolutions_two {n : ℕ} (hn : n ≠ 0) :
    ((quadFormSolutions n 2).ncard : ℤ) = 2 * ∑ c ∈ n.divisors, TauCeti.kroneckerSym (-2) c := by
  rw [ncard_quadFormSolutions_eq_ncard_normSolutions_of_mod_four_eq_one_or_two n
    Nat.prime_two.squarefree (Or.inr rfl), ncard_normSolutions_eq_mul_sum_divisors
    (TauCeti.mem_heegnerNumbers.mpr (Or.inr (Or.inl rfl))) hn,
    natCard_units_ringOfIntegers_neg Nat.prime_two.squarefree, discr_imagQuadField_two]
  simp [kroneckerSym_neg_eight_eq_kroneckerSym_neg_two]

private lemma seven_mem_heegnerNumbers : 7 ∈ TauCeti.heegnerNumbers :=
  TauCeti.mem_heegnerNumbers.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
private lemma seven_squarefree : Squarefree 7 :=
  TauCeti.squarefree_of_mem_heegnerNumbers seven_mem_heegnerNumbers
private lemma two_dvd_add_of_even_quadForm_seven {n : ℕ} (heven : Even n)
    {x y : ℤ} (hxy : (x, y) ∈ quadFormSolutions n 7) : 2 ∣ x + y := by
  obtain ⟨k, rfl⟩ := heven; rw [mem_quadFormSolutions] at hxy
  have hkZ : x ^ 2 + 7 * y ^ 2 = 2 * (k : ℤ) := by
    have : x ^ 2 + (7 : ℤ) * y ^ 2 = ((k + k : ℕ) : ℤ) := by exact_mod_cast hxy
    push_cast at this; linarith
  have hev : Even ((x + y) ^ 2) := ⟨k + x * y - 3 * y ^ 2, by linear_combination hkZ⟩
  exact (Int.even_pow.mp hev).1.two_dvd

/-- Representation count for `x ^ 2 + 7 * y ^ 2 = n` (`n ≠ 0`, `4 ∣ n`). -/
theorem ncard_quadFormSolutions_seven_of_four_dvd {n : ℕ} (hn : n ≠ 0) (hn4 : 4 ∣ n) :
    ((quadFormSolutions n 7).ncard : ℤ) =
      2 * ∑ c ∈ (n / 4).divisors, TauCeti.kroneckerSym c 7 := by
  have h7_4 : 7 % 4 = 3 := by decide
  have hev : Even n := by obtain ⟨k, rfl⟩ := hn4; exact ⟨2 * k, by ring⟩
  have hn4Z : (4 : ℤ) * ((n / 4 : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hn4
  have h71 : (((7 + 1) / 4 : ℕ) : ℤ) = 2 := by norm_num
  let f : quadFormSolutions n 7 → normSolutions (n / 4) 7 := fun ⟨⟨x, y⟩, hxy⟩ ↦
    ⟨(((x + y) / 2 : ℤ) : RingInt 7) + y * imagHalfGen 7 h7_4, by
      obtain ⟨b, hb⟩ := two_dvd_add_of_even_quadForm_seven hev hxy
      have hxy' : x ^ 2 + (7 : ℤ) * y ^ 2 = (n : ℤ) := by
        exact_mod_cast mem_quadFormSolutions.mp hxy
      rw [mem_normSolutions, show (x + y) / 2 = b by omega,
        norm_intCast_add_intCast_mul_imagHalfGen 7 h7_4, h71]
      exact mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
        (by rw [hn4Z, ← hxy', show x = 2 * b - y by omega]; ring)⟩
  have hbij : Function.Bijective f := ⟨fun ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ heq ↦ by
      have hv := (intCast_add_intCast_mul_imagHalfGen_eq_iff h7_4).mp (congrArg Subtype.val heq)
      obtain ⟨rfl⟩ := hv.2; obtain ⟨b₁, hb₁⟩ := two_dvd_add_of_even_quadForm_seven hev h₁
      obtain ⟨b₂, hb₂⟩ := two_dvd_add_of_even_quadForm_seven hev h₂
      have : b₁ = b₂ := by have := hv.1; rw [hb₁, hb₂] at this; omega
      exact Subtype.ext (Prod.ext (by linarith) rfl),
    fun ⟨z, hz⟩ ↦ by
      obtain ⟨b, c, rfl⟩ := exists_intCast_add_intCast_mul_imagHalfGen seven_squarefree h7_4 z
      rw [mem_normSolutions, norm_intCast_add_intCast_mul_imagHalfGen 7 h7_4, h71] at hz
      refine ⟨⟨(2 * b - c, c), by rw [mem_quadFormSolutions]; linear_combination 4 * hz + hn4Z⟩,
        Subtype.ext (by dsimp only [f]; rw [show (2 * b - c + c) / 2 = b by omega])⟩⟩
  have hcard : (quadFormSolutions n 7).ncard = (normSolutions (n / 4) 7).ncard := by
    rw [Set.ncard_def, Set.ncard_def]; exact Nat.card_congr (Equiv.ofBijective f hbij)
  rw [hcard, ncard_normSolutions_eq_mul_sum_divisors_of_mod_four_eq_three seven_mem_heegnerNumbers
    h7_4 (Nat.div_ne_zero_iff.mpr ⟨by decide, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hn4⟩),
    natCard_units_ringOfIntegers_neg seven_squarefree]; simp

/-- If `n` is even and `¬ 4 ∣ n`, then `x ^ 2 + 7 * y ^ 2 = n` has no integer solutions. -/
theorem quadFormSolutions_seven_eq_empty_of_even_of_not_four_dvd {n : ℕ} (heven : Even n)
    (hn4 : ¬ 4 ∣ n) : quadFormSolutions n 7 = ∅ := by
  ext ⟨x, y⟩; simp only [mem_quadFormSolutions, Set.mem_empty_iff_false, iff_false]; intro hxy
  obtain ⟨b, hb⟩ := two_dvd_add_of_even_quadForm_seven heven (mem_quadFormSolutions.mpr hxy)
  have hxy' : x ^ 2 + (7 : ℤ) * y ^ 2 = (n : ℤ) := by exact_mod_cast hxy
  rw [show x = 2 * b - y by omega] at hxy'
  exact hn4 (Int.natCast_dvd_natCast.mp ⟨b ^ 2 - b * y + 2 * y ^ 2, by
    push_cast; linear_combination -hxy'⟩)

/-- If `n` is even and `¬ 4 ∣ n`, then `|X(n, 7)| = 0`. -/
theorem ncard_quadFormSolutions_seven_eq_zero_of_even_of_not_four_dvd {n : ℕ} (heven : Even n)
    (hn4 : ¬ 4 ∣ n) : (quadFormSolutions n 7).ncard = 0 := by
  rw [quadFormSolutions_seven_eq_empty_of_even_of_not_four_dvd heven hn4, Set.ncard_empty]

/-- For odd `n`, the connecting map `quadFormToNorm n 7 : X(n, 7) → Y(n, 7)` is bijective. -/
theorem bijective_quadFormToNorm_seven_of_odd {n : ℕ} (hodd : Odd n) :
    Function.Bijective (quadFormToNorm n 7) := by
  have h7_4 : 7 % 4 = 3 := by decide
  refine ⟨injective_quadFormToNorm n 7, fun z ↦ ?_⟩
  rw [← Set.mem_range, mem_range_quadFormToNorm_iff_of_mod_four_eq_three h7_4]
  obtain ⟨b, c, hbc⟩ := exists_intCast_add_intCast_mul_imagHalfGen seven_squarefree h7_4 z.1
  have hnorm : b ^ 2 - b * c + 2 * c ^ 2 = (n : ℤ) := by
    have h := mem_normSolutions.mp z.2
    rwa [hbc, norm_intCast_add_intCast_mul_imagHalfGen 7 h7_4,
      show (((7 + 1) / 4 : ℕ) : ℤ) = 2 by norm_num] at h
  have hc_even : Even c := by
    by_contra hc
    have htot : Even (b ^ 2 - b * c + 2 * c ^ 2) := by
      convert (Int.even_mul.mpr (by rw [Int.even_sub]; tauto) : Even (b * (b - c))).add
        (even_two_mul (c ^ 2)) using 1; ring
    rw [hnorm, Int.even_natCast] at htot; exact (Nat.not_even_iff_odd.mpr hodd) htot
  obtain ⟨y, hy⟩ := hc_even; exact ⟨b, y, by rw [hbc, hy, show y + y = 2 * y by ring]⟩

/-- Representation count for `x ^ 2 + 7 * y ^ 2 = n` (`n` odd): `2 * ∑_{c ∣ n} (c / 7)`. -/
theorem ncard_quadFormSolutions_seven_of_odd {n : ℕ} (hodd : Odd n) :
    ((quadFormSolutions n 7).ncard : ℤ) = 2 * ∑ c ∈ n.divisors, TauCeti.kroneckerSym c 7 := by
  have hcard : (quadFormSolutions n 7).ncard = (normSolutions n 7).ncard := by
    rw [Set.ncard_def, Set.ncard_def]
    exact Nat.card_congr (Equiv.ofBijective _ (bijective_quadFormToNorm_seven_of_odd hodd))
  rw [hcard, ncard_normSolutions_eq_mul_sum_divisors_of_mod_four_eq_three
    seven_mem_heegnerNumbers (by decide) hodd.pos.ne',
    natCard_units_ringOfIntegers_neg seven_squarefree]; simp

end RepresentationsOneTwoSeven

/-! ### Part 5: Concrete numerical verifications for $a = 1, 2, 7$ -/

section ConcreteVerifications
open TauCeti

private lemma kron_sq {d : ℤ} {p : ℕ} (r : ZMod p) (hp : p.Prime := by decide)
    (hp2 : p ≠ 2 := by decide) (hd : (d : ZMod p) ≠ 0 := by decide)
    (hr : r * r = d := by decide) : kroneckerSym d p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [kroneckerSym_eq_legendreSym d p hp2,
    (legendreSym.eq_one_iff p hd).mpr ⟨r, by exact_mod_cast hr.symm⟩]
private lemma kron_nsq {d : ℤ} {p : ℕ} (hp : p.Prime := by decide) (hp2 : p ≠ 2 := by decide)
    (h : ∀ r : ZMod p, r * r ≠ d := by decide) : kroneckerSym d p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [kroneckerSym_eq_legendreSym d p hp2,
    (legendreSym.eq_neg_one_iff p).mpr (fun ⟨r, hr⟩ ↦ h r (by exact_mod_cast hr.symm))]
private lemma sum_div_kron_left (d : ℤ) (p : ℕ) {v : ℤ} (hv : kroneckerSym d p = v)
    (hp : p.Prime := by decide) : ∑ c ∈ p.divisors, kroneckerSym d c = 1 + v := by
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm, Nat.cast_one, kroneckerSym_one_right, hv]
private lemma sum_div_kron_seven (p : ℕ) {v : ℤ} (hv : kroneckerSym p 7 = v)
    (hp : p.Prime := by decide) : ∑ c ∈ p.divisors, kroneckerSym c 7 = 1 + v := by
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm, Nat.cast_one, kroneckerSym_one_left, hv]
private lemma quadFormSolutions_empty_of_ncard {n a : ℕ} [NeZero a]
    (h : ((quadFormSolutions n a).ncard : ℤ) = 0) :
    quadFormSolutions n a = ∅ ∧ (quadFormSolutions n a).ncard = 0 :=
  have hnc : (quadFormSolutions n a).ncard = 0 := by exact_mod_cast h
  ⟨(Set.ncard_eq_zero (finite_quadFormSolutions n a)).mp hnc, hnc⟩
private lemma quadFormSolutions_pos_of_eq {n a m : ℕ} (x y : ℤ)
    (h : ((quadFormSolutions n a).ncard : ℤ) = m)
    (hxy : x ^ 2 + (a : ℤ) * y ^ 2 = (n : ℤ) := by norm_num) :
    (x, y) ∈ quadFormSolutions n a ∧ (quadFormSolutions n a).ncard = m :=
  ⟨mem_quadFormSolutions.mpr hxy, by exact_mod_cast h⟩

/-- Positive benchmark for `a = 1`: `(1, 2) ∈ X(5, 1)` and `|X(5, 1)| = 8`. -/
theorem ncard_quadFormSolutions_five_one :
    (1, 2) ∈ quadFormSolutions 5 1 ∧ (quadFormSolutions 5 1).ncard = 8 :=
  quadFormSolutions_pos_of_eq 1 2 <| by
    have h := ncard_quadFormSolutions_one (n := 5) (by decide)
    rw [sum_div_kron_left (-4) 5 (kron_sq 1)] at h; simpa using h

/-- Empty benchmark for `a = 1`: `X(3, 1) = ∅` and `|X(3, 1)| = 0`. -/
theorem quadFormSolutions_three_one_eq_empty :
    quadFormSolutions 3 1 = ∅ ∧ (quadFormSolutions 3 1).ncard = 0 :=
  quadFormSolutions_empty_of_ncard <| by
    have h := ncard_quadFormSolutions_one (n := 3) (by decide)
    rw [sum_div_kron_left (-4) 3 (kron_nsq)] at h; simpa using h

/-- Positive benchmark for `a = 2`: `(1, 1) ∈ X(3, 2)` and `|X(3, 2)| = 4`. -/
theorem ncard_quadFormSolutions_three_two :
    (1, 1) ∈ quadFormSolutions 3 2 ∧ (quadFormSolutions 3 2).ncard = 4 :=
  quadFormSolutions_pos_of_eq 1 1 <| by
    have h := ncard_quadFormSolutions_two (n := 3) (by decide)
    rw [sum_div_kron_left (-2) 3 (kron_sq 1)] at h; simpa using h

/-- Empty benchmark for `a = 2`: `X(5, 2) = ∅` and `|X(5, 2)| = 0`. -/
theorem quadFormSolutions_five_two_eq_empty :
    quadFormSolutions 5 2 = ∅ ∧ (quadFormSolutions 5 2).ncard = 0 :=
  quadFormSolutions_empty_of_ncard <| by
    have h := ncard_quadFormSolutions_two (n := 5) (by decide)
    rw [sum_div_kron_left (-2) 5 (kron_nsq)] at h; simpa using h

/-- Positive benchmark for `a = 7`, `4 ∣ n`: `(1, 1) ∈ X(8, 7)` and `|X(8, 7)| = 4`. -/
theorem ncard_quadFormSolutions_eight_seven :
    (1, 1) ∈ quadFormSolutions 8 7 ∧ (quadFormSolutions 8 7).ncard = 4 :=
  quadFormSolutions_pos_of_eq 1 1 <| by
    have h := ncard_quadFormSolutions_seven_of_four_dvd (n := 8) (by decide) (by decide)
    rw [show (8 / 4 : ℕ) = 2 by decide, sum_div_kron_seven 2 (kron_sq 3)] at h; simpa using h

/-- Empty benchmark for `a = 7`, `4 ∣ n`: `X(12, 7) = ∅` and `|X(12, 7)| = 0`. -/
theorem quadFormSolutions_twelve_seven_eq_empty :
    quadFormSolutions 12 7 = ∅ ∧ (quadFormSolutions 12 7).ncard = 0 :=
  quadFormSolutions_empty_of_ncard <| by
    have h := ncard_quadFormSolutions_seven_of_four_dvd (n := 12) (by decide) (by decide)
    rw [show (12 / 4 : ℕ) = 3 by decide, sum_div_kron_seven 3 (kron_nsq)] at h; simpa using h

/-- Benchmark for `a = 7`, `Even n ∧ ¬ 4 ∣ n`: `X(2, 7) = ∅` and `|Y(2, 7)| = 4`. -/
theorem quadFormSolutions_two_seven_eq_empty_and_normSolutions :
    quadFormSolutions 2 7 = ∅ ∧ (quadFormSolutions 2 7).ncard = 0 ∧
      (normSolutions 2 7).ncard = 4 := by
  have he := quadFormSolutions_seven_eq_empty_of_even_of_not_four_dvd (n := 2) (by decide)
    (by decide)
  have hY := ncard_normSolutions_eq_mul_sum_divisors_of_mod_four_eq_three
    seven_mem_heegnerNumbers (n := 2) (by decide) (by decide)
  rw [natCard_units_ringOfIntegers_neg seven_squarefree] at hY
  change ((normSolutions 2 7).ncard : ℤ) = _ * ∑ c ∈ (2 : ℕ).divisors, kroneckerSym c 7 at hY
  rw [sum_div_kron_seven 2 (kron_sq 3)] at hY
  norm_num at hY
  exact ⟨he, by rw [he, Set.ncard_empty], by rw [ncard_normSolutions_eq_card]; exact_mod_cast hY⟩

/-- Positive benchmark for `a = 7`, `Odd n`: `(2, 1) ∈ X(11, 7)` and `|X(11, 7)| = 4`. -/
theorem ncard_quadFormSolutions_eleven_seven :
    (2, 1) ∈ quadFormSolutions 11 7 ∧ (quadFormSolutions 11 7).ncard = 4 :=
  quadFormSolutions_pos_of_eq 2 1 <| by
    have h := ncard_quadFormSolutions_seven_of_odd (n := 11) (by decide)
    rw [sum_div_kron_seven 11 (kron_sq 2)] at h; simpa using h

/-- Empty benchmark for `a = 7`, `Odd n`: `X(3, 7) = ∅` and `|X(3, 7)| = 0`. -/
theorem quadFormSolutions_three_seven_eq_empty :
    quadFormSolutions 3 7 = ∅ ∧ (quadFormSolutions 3 7).ncard = 0 :=
  quadFormSolutions_empty_of_ncard <| by
    have h := ncard_quadFormSolutions_seven_of_odd (n := 3) (by decide)
    rw [sum_div_kron_seven 3 (kron_nsq)] at h; simpa using h

end ConcreteVerifications

end Papers.arxiv_2208_02454
