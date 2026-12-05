module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmelo A. Finocchiaro, Amartya Goswami,
   Dario Spirito, "Distinguished classes of ideal spaces and their topological properties",
   arXiv:2209.12960, https://arxiv.org/abs/2209.12960, DOI:
   https://doi.org/10.1080/00927872.2022.2141767. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Papers.arxiv_2209_12960.IdealSpaces

import PaperLib.RingTheory.KrullDimension.Valuation

/-!
# Valuation-Domain Counterexample to Sobriety of the Space of Finitely Generated Ideals

This module constructs for every prime number `p` the two-dimensional valuation domain
`R_p = ℤ_{(p)} + X ℚ[X]_{(X)}` as a subring of the localization `ℚ[X]_{(X)}` and proves that its
space `Papers.arxiv_2209_12960.fgnSet (Papers.arxiv_2209_12960.fgnCounterexampleRing p)` of
proper finitely generated ideals, endowed with the subspace topology induced by the coarse lower
topology on `WithLower (Ideal R_p)`, fails to be quasi-sober:

- The evaluation-at-zero homomorphism
  `Papers.arxiv_2209_12960.ratPolyLocEvalZero : ℚ[X]_{(X)} →+* ℚ` is surjective with kernel
  equal to the maximal ideal of `ℚ[X]_{(X)}`.
- Pulling back the local subring `Papers.arxiv_2209_12960.zLocSubring p ⊆ ℚ` along
  `Papers.arxiv_2209_12960.ratPolyLocEvalZero` defines
  `Papers.arxiv_2209_12960.fgnCounterexampleSubring p`
  (`Papers.arxiv_2209_12960.fgnCounterexampleRing p`), which is a valuation domain
  (`Papers.arxiv_2209_12960.instValuationRingFgnCounterexampleRing`) of Krull dimension `2`
  (`Papers.arxiv_2209_12960.ringKrullDim_fgnCounterexampleRing`) with prime spectrum
  `{⊥, Papers.arxiv_2209_12960.fgnCounterexamplePrime p,
  Papers.arxiv_2209_12960.fgnCounterexampleMaximal p}`.
- The intermediate prime ideal `Papers.arxiv_2209_12960.fgnCounterexamplePrime p = X ℚ[X]_{(X)}`
  is not finitely generated (`Papers.arxiv_2209_12960.not_fg_fgnCounterexamplePrime`), whereas the
  closed upper cone `fgnSet R_p ∩ {fgnCounterexamplePrime p}^↑` is irreducible
  (`Papers.arxiv_2209_12960.isIrreducible_fgnSet_inter_Ici_prime`) and has `fgnSet`-radical
  equal to `fgnCounterexamplePrime p`
  (`Papers.arxiv_2209_12960.specRadical_fgnSet_fgnCounterexamplePrime`).
- Consequently `fgnSet (fgnCounterexampleRing p)` is not quasi-sober
  (`Papers.arxiv_2209_12960.not_quasiSober_fgnSet_fgnCounterexampleRing`,
  `Papers.arxiv_2209_12960.exists_not_quasiSober_fgnSet`).

## Main declarations

- `Papers.arxiv_2209_12960.instIsPrimeSpanXPolynomialRat`
- `Papers.arxiv_2209_12960.ratPolyLocEvalZero`,
  `Papers.arxiv_2209_12960.ratPolyLocEvalZero_def`,
  `Papers.arxiv_2209_12960.ratPolyLocEvalZero_algebraMap`,
  `Papers.arxiv_2209_12960.ratPolyLocEvalZero_surjective`,
  `Papers.arxiv_2209_12960.ker_ratPolyLocEvalZero`
- `Papers.arxiv_2209_12960.zLocSubring`, `Papers.arxiv_2209_12960.fgnCounterexampleSubring`,
  `Papers.arxiv_2209_12960.fgnCounterexampleRing`
- `Papers.arxiv_2209_12960.fgnCounterexamplePrime`,
  `Papers.arxiv_2209_12960.fgnCounterexampleMaximal`
- `Papers.arxiv_2209_12960.instValuationRingFgnCounterexampleRing`
- `Papers.arxiv_2209_12960.instIsPrimeFgnCounterexamplePrime`,
  `Papers.arxiv_2209_12960.maximalIdeal_fgnCounterexampleRing`,
  `Papers.arxiv_2209_12960.instIsMaximalFgnCounterexampleMaximal`
- `Papers.arxiv_2209_12960.bot_lt_fgnCounterexamplePrime`,
  `Papers.arxiv_2209_12960.fgnCounterexamplePrime_lt_fgnCounterexampleMaximal`,
  `Papers.arxiv_2209_12960.setOf_isPrime_fgnCounterexampleRing`,
  `Papers.arxiv_2209_12960.ringKrullDim_fgnCounterexampleRing`
- `Papers.arxiv_2209_12960.not_fg_fgnCounterexamplePrime`
- `Papers.arxiv_2209_12960.isIrreducible_fgnSet_inter_Ici_prime`,
  `Papers.arxiv_2209_12960.specRadical_fgnSet_fgnCounterexamplePrime`
- `Papers.arxiv_2209_12960.not_quasiSober_fgnSet_fgnCounterexampleRing`,
  `Papers.arxiv_2209_12960.exists_not_quasiSober_fgnSet`

## Source correspondence

- `ideal_spectral_spaces.tex` (`arXiv:2209.12960v1`, Section 4.2,
  lines 303–305):
  - Construction and spectrum of `R = ℤ_{(p)} + T ℚ[T]_{(T)}`:
    `Papers.arxiv_2209_12960.fgnCounterexampleSubring`,
    `Papers.arxiv_2209_12960.fgnCounterexampleRing`,
    `Papers.arxiv_2209_12960.instValuationRingFgnCounterexampleRing`,
    `Papers.arxiv_2209_12960.setOf_isPrime_fgnCounterexampleRing`,
    `Papers.arxiv_2209_12960.ringKrullDim_fgnCounterexampleRing`
  - Non-finite generation, irreducibility of `{p}^↑ ∩ Fgn(R)`, `Fgn(R)`-radical calculation, and
    failure of sobriety for `Fgn(R)`: `Papers.arxiv_2209_12960.not_fg_fgnCounterexamplePrime`,
    `Papers.arxiv_2209_12960.isIrreducible_fgnSet_inter_Ici_prime`,
    `Papers.arxiv_2209_12960.specRadical_fgnSet_fgnCounterexamplePrime`,
    `Papers.arxiv_2209_12960.not_quasiSober_fgnSet_fgnCounterexampleRing`,
    `Papers.arxiv_2209_12960.exists_not_quasiSober_fgnSet`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_12960

open Polynomial Set TopologicalSpace Topology
open scoped Papers.arxiv_2209_12960

section AmbientLocalization

/-- The principal ideal `(X)` generated by the indeterminate in `ℚ[X]` is prime. -/
scoped instance instIsPrimeSpanXPolynomialRat :
    (Ideal.span ({Polynomial.X} : Set (Polynomial ℚ))).IsPrime :=
  (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X

private noncomputable abbrev spanXRat : Ideal (Polynomial ℚ) :=
  Ideal.span ({Polynomial.X} : Set (Polynomial ℚ))

private abbrev ratPolyLoc : Type :=
  Localization.AtPrime spanXRat

private lemma mem_spanXRat_iff {f : Polynomial ℚ} : f ∈ spanXRat ↔ f.eval 0 = 0 := by
  rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]

/-- Canonical evaluation-at-zero ring homomorphism `ℚ[X]_{(X)} →+* ℚ` induced on the localization
at `(X)` via `IsLocalization.lift`. -/
noncomputable def ratPolyLocEvalZero :
    Localization.AtPrime (Ideal.span ({Polynomial.X} : Set (Polynomial ℚ))) →+* ℚ :=
  IsLocalization.lift (M := (Ideal.span ({Polynomial.X} : Set (Polynomial ℚ))).primeCompl)
    (g := Polynomial.evalRingHom (0 : ℚ)) fun y ↦ by
      rw [Polynomial.coe_evalRingHom, isUnit_iff_ne_zero]
      intro h
      apply y.2
      rw [SetLike.mem_coe, Ideal.mem_span_singleton, Polynomial.X_dvd_iff,
        Polynomial.coeff_zero_eq_eval_zero]
      exact h

/-- Definitional expansion of `Ideal.ratPolyLocEvalZero` as the localization lift of
`Polynomial.evalRingHom 0`. -/
theorem ratPolyLocEvalZero_def :
    ratPolyLocEvalZero =
      IsLocalization.lift (M := (Ideal.span ({Polynomial.X} : Set (Polynomial ℚ))).primeCompl)
        (g := Polynomial.evalRingHom (0 : ℚ)) fun y ↦ by
          rw [Polynomial.coe_evalRingHom, isUnit_iff_ne_zero]
          intro h
          apply y.2
          rw [SetLike.mem_coe, Ideal.mem_span_singleton, Polynomial.X_dvd_iff,
            Polynomial.coeff_zero_eq_eval_zero]
          exact h :=
  rfl

/-- Evaluating `Ideal.ratPolyLocEvalZero` on an `algebraMap` image evaluates the polynomial at
zero. -/
@[simp, grind =]
theorem ratPolyLocEvalZero_algebraMap (f : Polynomial ℚ) :
    ratPolyLocEvalZero
        (algebraMap (Polynomial ℚ)
          (Localization.AtPrime (Ideal.span ({Polynomial.X} : Set (Polynomial ℚ)))) f) =
      f.eval 0 := by
  rw [ratPolyLocEvalZero_def, IsLocalization.lift_eq, Polynomial.coe_evalRingHom]

/-- Evaluation at zero `Ideal.ratPolyLocEvalZero : ℚ[X]_{(X)} →+* ℚ` is surjective. -/
theorem ratPolyLocEvalZero_surjective : Function.Surjective ratPolyLocEvalZero := fun q ↦
  ⟨algebraMap (Polynomial ℚ) ratPolyLoc (Polynomial.C q), by simp⟩

private noncomputable def ratPolyLocConst : ℚ →+* ratPolyLoc :=
  (algebraMap (Polynomial ℚ) ratPolyLoc).comp Polynomial.C

@[simp]
private lemma ratPolyLocEvalZero_const (q : ℚ) :
    ratPolyLocEvalZero (ratPolyLocConst q) = q := by
  simp [ratPolyLocConst]

private noncomputable def ratPolyLocX : ratPolyLoc :=
  algebraMap (Polynomial ℚ) ratPolyLoc Polynomial.X

@[simp]
private lemma ratPolyLocEvalZero_X : ratPolyLocEvalZero ratPolyLocX = 0 := by
  simp [ratPolyLocX]

private lemma ratPolyLocX_ne_zero : ratPolyLocX ≠ 0 := by
  have hinj : Function.Injective (algebraMap (Polynomial ℚ) ratPolyLoc) :=
    IsLocalization.injective ratPolyLoc spanXRat.primeCompl_le_nonZeroDivisors
  exact fun h ↦ Polynomial.X_ne_zero (hinj (h.trans (map_zero _).symm))

private lemma isUnit_ratPolyLoc_iff {g : ratPolyLoc} :
    IsUnit g ↔ ratPolyLocEvalZero g ≠ 0 := by
  refine ⟨fun hu h0 ↦ ?_, fun hne ↦ ?_⟩
  · exact not_isUnit_zero (h0 ▸ hu.map ratPolyLocEvalZero)
  · obtain ⟨⟨f, s⟩, hs⟩ := IsLocalization.surj spanXRat.primeCompl g
    have hev : ratPolyLocEvalZero g * s.1.eval 0 = f.eval 0 := by
      have h := congrArg ratPolyLocEvalZero hs
      simpa using h
    have hf0 : f.eval 0 ≠ 0 := fun h ↦ by
      rw [h, mul_eq_zero] at hev
      exact hev.elim hne fun hs0 ↦ s.2 (mem_spanXRat_iff.mpr hs0)
    have hf_compl : f ∈ spanXRat.primeCompl := fun h ↦ hf0 (mem_spanXRat_iff.mp h)
    have huf : IsUnit (algebraMap (Polynomial ℚ) ratPolyLoc f) :=
      IsLocalization.map_units ratPolyLoc ⟨f, hf_compl⟩
    exact IsUnit.of_mul_eq_one
      (algebraMap (Polynomial ℚ) ratPolyLoc s.1 * (huf.unit⁻¹ : ratPolyLocˣ))
      (by rw [← mul_assoc, hs, huf.mul_val_inv])

/-- The kernel of `Ideal.ratPolyLocEvalZero` is the unique maximal ideal of `ℚ[X]_{(X)}`. -/
theorem ker_ratPolyLocEvalZero :
    RingHom.ker ratPolyLocEvalZero =
      IsLocalRing.maximalIdeal
        (Localization.AtPrime (Ideal.span ({Polynomial.X} : Set (Polynomial ℚ)))) := by
  ext g
  rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_ratPolyLoc_iff,
    not_not]

private lemma exists_eq_X_pow_mul_eval_zero_ne_zero {f : Polynomial ℚ} (hf : f ≠ 0) :
    ∃ (k : ℕ) (f₀ : Polynomial ℚ), f = Polynomial.X ^ k * f₀ ∧ f₀.eval 0 ≠ 0 := by
  have hsupp : f.support.Nonempty := Polynomial.support_nonempty.mpr hf
  let k : ℕ := f.support.min' hsupp
  have hk_mem : k ∈ f.support := Finset.min'_mem f.support hsupp
  have hk_coeff : f.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk_mem
  let f₀ : Polynomial ℚ := ∑ i ∈ f.support, Polynomial.monomial (i - k) (f.coeff i)
  refine ⟨k, f₀, ?_, ?_⟩
  · conv_lhs => rw [Polynomial.as_sum_support f]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hki : k ≤ i := Finset.min'_le f.support i hi
    rw [Polynomial.X_pow_eq_monomial, Polynomial.monomial_mul_monomial, one_mul,
      Nat.add_sub_of_le hki]
  · rw [← Polynomial.coeff_zero_eq_eval_zero]
    have hsum : f₀.coeff 0 = f.coeff k := by
      change (Polynomial.lcoeff ℚ 0) f₀ = f.coeff k
      rw [map_sum, Finset.sum_eq_single k]
      · simp [Polynomial.lcoeff_apply]
      · intro i hi hik
        have hki : k ≤ i := Finset.min'_le f.support i hi
        have hsub : i - k ≠ 0 := by omega
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hsub]
      · intro hk_not
        exact (hk_not hk_mem).elim
    rw [hsum]
    exact hk_coeff

private lemma exists_eq_ratPolyLocX_pow_mul_unit {g : ratPolyLoc} (hg : g ≠ 0) :
    ∃ (k : ℕ) (u : ratPolyLocˣ), g = ratPolyLocX ^ k * (u : ratPolyLoc) := by
  obtain ⟨⟨f, s⟩, hs⟩ := IsLocalization.surj spanXRat.primeCompl g
  dsimp only at hs
  have hf0 : f ≠ 0 := fun h ↦ hg <| by
    have hus : IsUnit (algebraMap (Polynomial ℚ) ratPolyLoc s.1) :=
      IsLocalization.map_units ratPolyLoc s
    rw [h, map_zero] at hs
    exact hus.mul_left_eq_zero.mp hs
  obtain ⟨k, f₀, rfl, hf₀⟩ := exists_eq_X_pow_mul_eval_zero_ne_zero hf0
  let u_elem : ratPolyLoc := IsLocalization.mk' ratPolyLoc f₀ s
  have hu_eq : u_elem * algebraMap (Polynomial ℚ) ratPolyLoc s.1 =
      algebraMap (Polynomial ℚ) ratPolyLoc f₀ :=
    IsLocalization.mk'_spec ratPolyLoc f₀ s
  have hu_ev : ratPolyLocEvalZero u_elem ≠ 0 := fun h0 ↦ by
    have h := congrArg ratPolyLocEvalZero hu_eq
    simp only [map_mul, ratPolyLocEvalZero_algebraMap, h0, zero_mul] at h
    exact hf₀ h.symm
  obtain ⟨u, hu⟩ := isUnit_ratPolyLoc_iff.mpr hu_ev
  refine ⟨k, u, ?_⟩
  have hus : IsUnit (algebraMap (Polynomial ℚ) ratPolyLoc s.1) :=
    IsLocalization.map_units ratPolyLoc s
  refine hus.mul_right_cancel ?_
  rw [hs, map_mul, map_pow, show algebraMap (Polynomial ℚ) ratPolyLoc Polynomial.X = ratPolyLocX
    from rfl, mul_assoc, hu, hu_eq]

private lemma exists_eq_ratPolyLocX_mul_of_evalZero_eq_zero {g : ratPolyLoc}
    (hg : ratPolyLocEvalZero g = 0) : ∃ h : ratPolyLoc, g = ratPolyLocX * h := by
  rcases eq_or_ne g 0 with rfl | hg0
  · exact ⟨0, by simp⟩
  obtain ⟨k, u, rfl⟩ := exists_eq_ratPolyLocX_pow_mul_unit hg0
  rcases k with _ | k
  · simp only [pow_zero, one_mul] at hg
    exact ((isUnit_ratPolyLoc_iff.mp u.isUnit) hg).elim
  · exact ⟨ratPolyLocX ^ k * (u : ratPolyLoc), by rw [pow_succ', mul_assoc]⟩

end AmbientLocalization

section ZLocSubring

/-- The local subring `ℤ_{(p)}` inside `ℚ` consisting of fractions with denominator not divisible
by the prime `p`. -/
def zLocSubring (p : ℕ) [Fact p.Prime] : Subring ℚ where
  carrier := {q : ℚ | ∃ a : ℤ, ∃ b : ℕ, ¬ p ∣ b ∧ q = (a : ℚ) / (b : ℚ)}
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
    refine ⟨a₁ * a₂, b₁ * b₂, fun h ↦ ?_, by push_cast; rw [div_mul_div_comm]⟩
    exact ((Fact.out : p.Prime).dvd_mul.mp h).elim hb₁ hb₂
  one_mem' := ⟨1, 1, (Fact.out : p.Prime).not_dvd_one, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
    have hb₁0 : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h ↦ hb₁ (h ▸ dvd_zero p)
    have hb₂0 : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h ↦ hb₂ (h ▸ dvd_zero p)
    refine ⟨a₁ * b₂ + b₁ * a₂, b₁ * b₂, fun h ↦ ?_, ?_⟩
    · exact ((Fact.out : p.Prime).dvd_mul.mp h).elim hb₁ hb₂
    · push_cast
      exact div_add_div _ _ hb₁0 hb₂0
  zero_mem' := ⟨0, 1, (Fact.out : p.Prime).not_dvd_one, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, hb, rfl⟩
    exact ⟨-a, b, hb, by push_cast; rw [neg_div]⟩

/-- Definitional expansion of `Ideal.zLocSubring`. -/
theorem zLocSubring_def (p : ℕ) [Fact p.Prime] :
    (zLocSubring p : Set ℚ) = {q : ℚ | ∃ a : ℤ, ∃ b : ℕ, ¬ p ∣ b ∧ q = (a : ℚ) / (b : ℚ)} :=
  rfl

/-- Membership characterization for `Ideal.zLocSubring p`: a rational number belongs to `ℤ_{(p)}`
iff it can be written with denominator not divisible by `p`. -/
@[simp, grind =]
theorem mem_zLocSubring_iff {p : ℕ} [Fact p.Prime] {q : ℚ} :
    q ∈ zLocSubring p ↔ ∃ a : ℤ, ∃ b : ℕ, ¬ p ∣ b ∧ q = (a : ℚ) / (b : ℚ) :=
  Iff.rfl

private lemma nat_exists_eq_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, n ≠ 0 → ∃ k m : ℕ, ¬ p ∣ m ∧ n = p ^ k * m := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn0
    by_cases hdiv : p ∣ n
    · obtain ⟨n', rfl⟩ := hdiv
      have hn'0 : n' ≠ 0 := fun h ↦ hn0 (by simp [h])
      have hn'lt : n' < p * n' := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hn'0) hp.one_lt
      obtain ⟨k, m, hm, rfl⟩ := ih n' hn'lt hn'0
      exact ⟨k + 1, m, hm, by rw [pow_succ', mul_assoc]⟩
    · exact ⟨0, n, hdiv, by simp⟩

private lemma inv_pow_succ_notMem_zLocSubring (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ((p : ℚ) ^ (k + 1))⁻¹ ∉ zLocSubring p := by
  rintro ⟨a, b, hpb, heq⟩
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h ↦ hpb (h ▸ dvd_zero p)
  have hpow0 : (p : ℚ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hp0
  have hq : ((b : ℤ) : ℚ) = ((a * (p : ℤ) ^ (k + 1) : ℤ) : ℚ) := by
    push_cast
    field_simp at heq
    linarith
  have hz : (b : ℤ) = (p : ℤ) * (a * (p : ℤ) ^ k) := by
    have h1 := Int.cast_injective hq
    rw [pow_succ'] at h1
    linarith
  exact hpb (Int.ofNat_dvd.mp ⟨a * (p : ℤ) ^ k, hz⟩)

private lemma inv_natCast_notMem_zLocSubring (p : ℕ) [Fact p.Prime] :
    (p : ℚ)⁻¹ ∉ zLocSubring p := by
  simpa using inv_pow_succ_notMem_zLocSubring p 0

private lemma rat_pow_factorization {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    ∃ (k₁ k₂ : ℕ) (w : ℚ),
      w ∈ zLocSubring p ∧ w⁻¹ ∈ zLocSubring p ∧ w ≠ 0 ∧ (p : ℚ) ^ k₂ * q = (p : ℚ) ^ k₁ * w := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hnum0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  obtain ⟨k₁, m₁, hm₁, hn₁⟩ := nat_exists_eq_pow_mul_not_dvd hp q.num.natAbs hnum0
  obtain ⟨k₂, m₂, hm₂, hn₂⟩ := nat_exists_eq_pow_mul_not_dvd hp q.den q.den_nz
  have hm₁0 : (m₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h ↦ hm₁ (h ▸ dvd_zero p)
  have hm₂0 : (m₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h ↦ hm₂ (h ▸ dvd_zero p)
  rcases Int.natAbs_eq q.num with hnum | hnum
  · let w : ℚ := ((m₁ : ℤ) : ℚ) / (m₂ : ℚ)
    refine ⟨k₁, k₂, w, ⟨m₁, m₂, hm₂, rfl⟩, ⟨m₂, m₁, hm₁, by simp [w, inv_div]⟩, ?_, ?_⟩
    · simp [w, hm₁0, hm₂0]
    · conv_lhs => rw [← Rat.num_div_den q, hnum, hn₁, hn₂]
      simp only [w]
      push_cast
      have hp2 : (p : ℚ) ^ k₂ ≠ 0 := pow_ne_zero _ hp0
      field_simp
  · let w : ℚ := (-(m₁ : ℤ) : ℚ) / (m₂ : ℚ)
    refine ⟨k₁, k₂, w, ⟨-(m₁ : ℤ), m₂, hm₂, rfl⟩, ⟨-(m₂ : ℤ), m₁, hm₁, ?_⟩, ?_, ?_⟩
    · simp only [w, Int.cast_neg, Int.cast_natCast, neg_div, inv_neg, inv_div]
    · simp [w, hm₁0, hm₂0]
    · conv_lhs => rw [← Rat.num_div_den q, hnum, hn₁, hn₂]
      simp only [w]
      push_cast
      have hp2 : (p : ℚ) ^ k₂ ≠ 0 := pow_ne_zero _ hp0
      field_simp

private lemma mem_or_inv_mem_zLocSubring {p : ℕ} [Fact p.Prime] (q : ℚ) :
    q ∈ zLocSubring p ∨ q⁻¹ ∈ zLocSubring p := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact Or.inl (zLocSubring p).zero_mem
  obtain ⟨k₁, k₂, w, hw, hwinv, hw0, heq⟩ := rat_pow_factorization (p := p) hq
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rcases le_total k₂ k₁ with hle | hle
  · left
    have hq_eq : q = (p : ℚ) ^ (k₁ - k₂) * w := by
      have hp2 : (p : ℚ) ^ k₂ ≠ 0 := pow_ne_zero _ hp0
      apply mul_left_cancel₀ hp2
      rw [heq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
    rw [hq_eq]
    exact (zLocSubring p).mul_mem (pow_mem (natCast_mem (zLocSubring p) p) _) hw
  · right
    have hq_inv : q⁻¹ = (p : ℚ) ^ (k₂ - k₁) * w⁻¹ := by
      have h1 : (p : ℚ) ^ (k₂ - k₁) * w⁻¹ * q = 1 := by
        have hp1 : (p : ℚ) ^ k₁ ≠ 0 := pow_ne_zero _ hp0
        apply mul_left_cancel₀ hp1
        calc
          (p : ℚ) ^ k₁ * ((p : ℚ) ^ (k₂ - k₁) * w⁻¹ * q) =
              ((p : ℚ) ^ k₁ * (p : ℚ) ^ (k₂ - k₁)) * q * w⁻¹ := by ring
          _ = ((p : ℚ) ^ k₂ * q) * w⁻¹ := by rw [← pow_add, Nat.add_sub_of_le hle]
          _ = (p : ℚ) ^ k₁ * (w * w⁻¹) := by rw [heq, mul_assoc]
          _ = (p : ℚ) ^ k₁ * 1 := by rw [mul_inv_cancel₀ hw0]
      exact (eq_inv_of_mul_eq_one_left h1).symm
    rw [hq_inv]
    exact (zLocSubring p).mul_mem (pow_mem (natCast_mem (zLocSubring p) p) _) hwinv

private lemma exists_eq_pow_mul_unit_of_mem_zLocSubring {p : ℕ} [Fact p.Prime] {q : ℚ}
    (hq_mem : q ∈ zLocSubring p) (hq0 : q ≠ 0) :
    ∃ (d : ℕ) (w : ℚ),
      w ∈ zLocSubring p ∧ w⁻¹ ∈ zLocSubring p ∧ w ≠ 0 ∧ q = (p : ℚ) ^ d * w := by
  obtain ⟨k₁, k₂, w, hw, hwinv, hw0, heq⟩ := rat_pow_factorization (p := p) hq0
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rcases le_or_gt k₂ k₁ with hle | hlt
  · refine ⟨k₁ - k₂, w, hw, hwinv, hw0, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero k₂ hp0)
    rw [heq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
  · exfalso
    let d := k₂ - k₁ - 1
    have hk : k₂ = k₁ + (d + 1) := by omega
    have hd : (p : ℚ) ^ (d + 1) * q = w := by
      apply mul_left_cancel₀ (pow_ne_zero k₁ hp0)
      calc
        (p : ℚ) ^ k₁ * ((p : ℚ) ^ (d + 1) * q) = (p : ℚ) ^ (k₁ + (d + 1)) * q := by
          rw [← mul_assoc, ← pow_add]
        _ = (p : ℚ) ^ k₂ * q := by rw [← hk]
        _ = (p : ℚ) ^ k₁ * w := heq
    have hinv_eq : ((p : ℚ) ^ (d + 1))⁻¹ = q * w⁻¹ := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← mul_assoc, hd, mul_inv_cancel₀ hw0]
    exact inv_pow_succ_notMem_zLocSubring p d (hinv_eq ▸ (zLocSubring p).mul_mem hq_mem hwinv)

private lemma exists_pow_mul_mem_zLocSubring {p : ℕ} [Fact p.Prime] (q : ℚ) :
    ∃ n : ℕ, (p : ℚ) ^ n * q ∈ zLocSubring p := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, by simp⟩
  obtain ⟨k₁, k₂, w, hw, _, _, heq⟩ := rat_pow_factorization (p := p) hq
  refine ⟨k₂, ?_⟩
  rw [heq]
  exact (zLocSubring p).mul_mem (pow_mem (natCast_mem (zLocSubring p) p) k₁) hw

end ZLocSubring

section CounterexampleRing

/-- The pullback subring `ℤ_{(p)} + X ℚ[X]_{(X)}` inside `ℚ[X]_{(X)}`, defined as the preimage of
`Ideal.zLocSubring p` under `Ideal.ratPolyLocEvalZero`. -/
noncomputable def fgnCounterexampleSubring (p : ℕ) [Fact p.Prime] :
    Subring (Localization.AtPrime (Ideal.span ({Polynomial.X} : Set (Polynomial ℚ)))) :=
  (zLocSubring p).comap ratPolyLocEvalZero

/-- Definitional expansion of `Ideal.fgnCounterexampleSubring`. -/
theorem fgnCounterexampleSubring_def (p : ℕ) [Fact p.Prime] :
    fgnCounterexampleSubring p = (zLocSubring p).comap ratPolyLocEvalZero :=
  rfl

/-- Membership characterization for `Ideal.fgnCounterexampleSubring p`: an element of `ℚ[X]_{(X)}`
lies in the subring iff its image under `Ideal.ratPolyLocEvalZero` lies in `Ideal.zLocSubring p`. -/
@[simp, grind =]
theorem mem_fgnCounterexampleSubring_iff {p : ℕ} [Fact p.Prime]
    {x : Localization.AtPrime (Ideal.span ({Polynomial.X} : Set (Polynomial ℚ)))} :
    x ∈ fgnCounterexampleSubring p ↔ ratPolyLocEvalZero x ∈ zLocSubring p :=
  Iff.rfl

/-- Type carrier for the two-dimensional valuation domain `ℤ_{(p)} + X ℚ[X]_{(X)}`. -/
abbrev fgnCounterexampleRing (p : ℕ) [Fact p.Prime] : Type :=
  fgnCounterexampleSubring p

/-- The intermediate prime ideal `X ℚ[X]_{(X)}` of `Ideal.fgnCounterexampleRing p`, realized as the
kernel of evaluation at zero restricted to `Ideal.fgnCounterexampleRing p`. -/
noncomputable def fgnCounterexamplePrime (p : ℕ) [Fact p.Prime] :
    Ideal (fgnCounterexampleRing p) :=
  RingHom.ker (ratPolyLocEvalZero.comp (fgnCounterexampleSubring p).subtype)

/-- Definitional expansion of `Ideal.fgnCounterexamplePrime`. -/
theorem fgnCounterexamplePrime_def (p : ℕ) [Fact p.Prime] :
    fgnCounterexamplePrime p =
      RingHom.ker (ratPolyLocEvalZero.comp (fgnCounterexampleSubring p).subtype) :=
  rfl

/-- Membership characterization for `Ideal.fgnCounterexamplePrime p`. -/
@[simp, grind =]
theorem mem_fgnCounterexamplePrime_iff {p : ℕ} [Fact p.Prime] {x : fgnCounterexampleRing p} :
    x ∈ fgnCounterexamplePrime p ↔ ratPolyLocEvalZero x.1 = 0 :=
  Iff.rfl

/-- The principal maximal ideal `(p)` of `Ideal.fgnCounterexampleRing p`. -/
noncomputable def fgnCounterexampleMaximal (p : ℕ) [Fact p.Prime] :
    Ideal (fgnCounterexampleRing p) :=
  Ideal.span {(p : fgnCounterexampleRing p)}

/-- Definitional expansion of `Ideal.fgnCounterexampleMaximal`. -/
theorem fgnCounterexampleMaximal_def (p : ℕ) [Fact p.Prime] :
    fgnCounterexampleMaximal p = Ideal.span {(p : fgnCounterexampleRing p)} :=
  rfl

/-- Membership characterization for `Ideal.fgnCounterexampleMaximal p`. -/
@[simp, grind =]
theorem mem_fgnCounterexampleMaximal_iff {p : ℕ} [Fact p.Prime] {x : fgnCounterexampleRing p} :
    x ∈ fgnCounterexampleMaximal p ↔ (p : fgnCounterexampleRing p) ∣ x :=
  Ideal.mem_span_singleton

/-- The ring `Ideal.fgnCounterexampleRing p` is a valuation domain. -/
instance instValuationRingFgnCounterexampleRing (p : ℕ) [Fact p.Prime] :
    ValuationRing (fgnCounterexampleRing p) := by
  refine ValuationRing.iff_dvd_total.mpr ⟨fun x y ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · exact Or.inr (dvd_zero y)
  rcases eq_or_ne y 0 with rfl | hy0
  · exact Or.inl (dvd_zero x)
  have hx1 : x.1 ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
  have hy1 : y.1 ≠ 0 := fun h ↦ hy0 (Subtype.ext h)
  obtain ⟨kx, ux, hux⟩ := exists_eq_ratPolyLocX_pow_mul_unit hx1
  obtain ⟨ky, uy, huy⟩ := exists_eq_ratPolyLocX_pow_mul_unit hy1
  rcases lt_trichotomy kx ky with hlt | rfl | hgt
  · left
    let d : ℕ := ky - kx - 1
    have hky : ky = kx + (d + 1) := by omega
    let cL : ratPolyLoc := ratPolyLocX ^ (d + 1) * ((ux⁻¹ * uy : ratPolyLocˣ) : ratPolyLoc)
    have hc_mem : cL ∈ fgnCounterexampleSubring p := by
      simp [cL]
    refine ⟨⟨cL, hc_mem⟩, Subtype.ext ?_⟩
    change y.1 = x.1 * cL
    rw [hux, huy, hky, pow_add]
    simp only [cL, Units.val_mul]
    calc
      ratPolyLocX ^ kx * ratPolyLocX ^ (d + 1) * (uy : ratPolyLoc) =
          ratPolyLocX ^ kx * ((ux : ratPolyLoc) * (ux⁻¹ : ratPolyLocˣ)) *
            ratPolyLocX ^ (d + 1) * (uy : ratPolyLoc) := by
        rw [ux.mul_inv, mul_one]
      _ = ratPolyLocX ^ kx * (ux : ratPolyLoc) *
            (ratPolyLocX ^ (d + 1) * ((ux⁻¹ : ratPolyLocˣ) * (uy : ratPolyLoc))) := by
        ring
  · have hux0 : ratPolyLocEvalZero (ux : ratPolyLoc) ≠ 0 := isUnit_ratPolyLoc_iff.mp ux.isUnit
    have huy0 : ratPolyLocEvalZero (uy : ratPolyLoc) ≠ 0 := isUnit_ratPolyLoc_iff.mp uy.isUnit
    rcases mem_or_inv_mem_zLocSubring (p := p)
        (ratPolyLocEvalZero (uy : ratPolyLoc) / ratPolyLocEvalZero (ux : ratPolyLoc)) with
      hmem | hmem
    · left
      let cL : ratPolyLoc := ((ux⁻¹ * uy : ratPolyLocˣ) : ratPolyLoc)
      have hc_mem : cL ∈ fgnCounterexampleSubring p := by
        rw [mem_fgnCounterexampleSubring_iff]
        have hev : ratPolyLocEvalZero cL =
            ratPolyLocEvalZero (uy : ratPolyLoc) / ratPolyLocEvalZero (ux : ratPolyLoc) := by
          have h1 : ratPolyLocEvalZero (ux : ratPolyLoc) * ratPolyLocEvalZero (ux⁻¹ : ratPolyLocˣ) =
              1 := by
            rw [← map_mul, ux.mul_inv, map_one]
          simp only [cL, Units.val_mul, map_mul, div_eq_mul_inv]
          rw [mul_comm, eq_inv_of_mul_eq_one_right h1]
        rwa [hev]
      refine ⟨⟨cL, hc_mem⟩, Subtype.ext ?_⟩
      change y.1 = x.1 * cL
      rw [hux, huy]
      simp only [cL, Units.val_mul, mul_assoc]
      rw [← mul_assoc (ux : ratPolyLoc), ux.mul_inv, one_mul]
    · right
      let cL : ratPolyLoc := ((uy⁻¹ * ux : ratPolyLocˣ) : ratPolyLoc)
      have hc_mem : cL ∈ fgnCounterexampleSubring p := by
        rw [mem_fgnCounterexampleSubring_iff]
        have hev : ratPolyLocEvalZero cL =
            (ratPolyLocEvalZero (uy : ratPolyLoc) / ratPolyLocEvalZero (ux : ratPolyLoc))⁻¹ := by
          have h1 : ratPolyLocEvalZero (uy : ratPolyLoc) * ratPolyLocEvalZero (uy⁻¹ : ratPolyLocˣ) =
              1 := by
            rw [← map_mul, uy.mul_inv, map_one]
          rw [inv_div, div_eq_mul_inv]
          simp only [cL, Units.val_mul, map_mul]
          rw [mul_comm, eq_inv_of_mul_eq_one_right h1]
        rwa [hev]
      refine ⟨⟨cL, hc_mem⟩, Subtype.ext ?_⟩
      change x.1 = y.1 * cL
      rw [hux, huy]
      simp only [cL, Units.val_mul, mul_assoc]
      rw [← mul_assoc (uy : ratPolyLoc), uy.mul_inv, one_mul]
  · right
    let d : ℕ := kx - ky - 1
    have hkx : kx = ky + (d + 1) := by omega
    let cL : ratPolyLoc := ratPolyLocX ^ (d + 1) * ((uy⁻¹ * ux : ratPolyLocˣ) : ratPolyLoc)
    have hc_mem : cL ∈ fgnCounterexampleSubring p := by
      simp [cL]
    refine ⟨⟨cL, hc_mem⟩, Subtype.ext ?_⟩
    change x.1 = y.1 * cL
    rw [hux, huy, hkx, pow_add]
    simp only [cL, Units.val_mul]
    calc
      ratPolyLocX ^ ky * ratPolyLocX ^ (d + 1) * (ux : ratPolyLoc) =
          ratPolyLocX ^ ky * ((uy : ratPolyLoc) * (uy⁻¹ : ratPolyLocˣ)) *
            ratPolyLocX ^ (d + 1) * (ux : ratPolyLoc) := by
        rw [uy.mul_inv, mul_one]
      _ = ratPolyLocX ^ ky * (uy : ratPolyLoc) *
            (ratPolyLocX ^ (d + 1) * ((uy⁻¹ : ratPolyLocˣ) * (ux : ratPolyLoc))) := by
        ring

/-- The ideal `Ideal.fgnCounterexamplePrime p` is prime in `Ideal.fgnCounterexampleRing p`. -/
instance instIsPrimeFgnCounterexamplePrime (p : ℕ) [Fact p.Prime] :
    (fgnCounterexamplePrime p).IsPrime :=
  RingHom.ker_isPrime _

private lemma pow_natCast_dvd_of_mem_fgnCounterexamplePrime {p : ℕ} [Fact p.Prime] (n : ℕ)
    {x : fgnCounterexampleRing p} (hx : x ∈ fgnCounterexamplePrime p) :
    (p : fgnCounterexampleRing p) ^ n ∣ x := by
  obtain ⟨h, hxh⟩ := exists_eq_ratPolyLocX_mul_of_evalZero_eq_zero
    (mem_fgnCounterexamplePrime_iff.mp hx)
  have hp0 : (p : ℚ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let zL : ratPolyLoc := ratPolyLocX * (ratPolyLocConst (((p : ℚ) ^ n)⁻¹) * h)
  have hz_mem : zL ∈ fgnCounterexampleSubring p := by simp [zL]
  refine ⟨⟨zL, hz_mem⟩, Subtype.ext ?_⟩
  change x.1 = ((p : ratPolyLoc) ^ n) * zL
  have hp_const : (p : ratPolyLoc) ^ n = ratPolyLocConst ((p : ℚ) ^ n) := by simp
  rw [hxh, hp_const]
  calc
    ratPolyLocX * h = ratPolyLocConst (((p : ℚ) ^ n) * (((p : ℚ) ^ n)⁻¹)) * (ratPolyLocX * h) := by
      rw [mul_inv_cancel₀ hp0, map_one, one_mul]
    _ = ratPolyLocConst ((p : ℚ) ^ n) * zL := by
      simp only [zL, map_mul]
      ring

private lemma fgnCounterexamplePrime_le_fgnCounterexampleMaximal (p : ℕ) [Fact p.Prime] :
    fgnCounterexamplePrime p ≤ fgnCounterexampleMaximal p := fun _ hx ↦
  mem_fgnCounterexampleMaximal_iff.mpr <| by
    simpa using pow_natCast_dvd_of_mem_fgnCounterexamplePrime 1 hx

private lemma isUnit_fgnCounterexampleRing_iff {p : ℕ} [Fact p.Prime]
    {x : fgnCounterexampleRing p} :
    IsUnit x ↔ ratPolyLocEvalZero x.1 ≠ 0 ∧ (ratPolyLocEvalZero x.1)⁻¹ ∈ zLocSubring p := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨hne, hinv⟩ ↦ ?_⟩
  · have hmul : ratPolyLocEvalZero u.1.1 * ratPolyLocEvalZero (u⁻¹).1.1 = 1 := by
      rw [← map_mul, ← Subring.coe_mul, u.mul_inv, Subring.coe_one, map_one]
    rw [hu] at hmul
    have hne : ratPolyLocEvalZero x.1 ≠ 0 := fun h0 ↦ by simp [h0] at hmul
    refine ⟨hne, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right hmul]
    exact (u⁻¹).1.2
  · obtain ⟨uL, huL⟩ := isUnit_ratPolyLoc_iff.mpr hne
    have hinv_ev : ratPolyLocEvalZero (uL⁻¹ : ratPolyLocˣ) = (ratPolyLocEvalZero x.1)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← huL, ← map_mul, uL.mul_inv, map_one]
    have hinv_mem : ((uL⁻¹ : ratPolyLocˣ) : ratPolyLoc) ∈ fgnCounterexampleSubring p := by
      rw [mem_fgnCounterexampleSubring_iff, hinv_ev]
      exact hinv
    refine ⟨⟨x, ⟨(uL⁻¹ : ratPolyLocˣ), hinv_mem⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · change x.1 * (uL⁻¹ : ratPolyLocˣ) = 1
      rw [← huL, uL.mul_inv]
    · change (uL⁻¹ : ratPolyLocˣ) * x.1 = 1
      rw [← huL, uL.inv_mul]

/-- The unique maximal ideal of `Ideal.fgnCounterexampleRing p` is
`Ideal.fgnCounterexampleMaximal p = (p)`. -/
theorem maximalIdeal_fgnCounterexampleRing (p : ℕ) [Fact p.Prime] :
    IsLocalRing.maximalIdeal (fgnCounterexampleRing p) = fgnCounterexampleMaximal p := by
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_fgnCounterexampleMaximal_iff]
  refine ⟨fun hnu ↦ ?_, fun ⟨y, hy⟩ hu ↦ ?_⟩
  · by_cases hx0 : ratPolyLocEvalZero x.1 = 0
    · exact mem_fgnCounterexampleMaximal_iff.mp
        (fgnCounterexamplePrime_le_fgnCounterexampleMaximal p
          (mem_fgnCounterexamplePrime_iff.mpr hx0))
    · have hinv : (ratPolyLocEvalZero x.1)⁻¹ ∉ zLocSubring p := fun hi ↦
        hnu (isUnit_fgnCounterexampleRing_iff.mpr ⟨hx0, hi⟩)
      obtain ⟨d, w, hw, hwinv, _, hxq⟩ :=
        exists_eq_pow_mul_unit_of_mem_zLocSubring x.2 hx0
      rcases d with _ | d
      · simp only [pow_zero, one_mul] at hxq
        exact (hinv (hxq ▸ hwinv)).elim
      · let q' : ℚ := (p : ℚ) ^ d * w
        have hq'_mem : q' ∈ zLocSubring p :=
          (zLocSubring p).mul_mem (pow_mem (natCast_mem (zLocSubring p) p) d) hw
        let c : fgnCounterexampleRing p :=
          ⟨ratPolyLocConst (ratPolyLocEvalZero x.1), by
            rw [mem_fgnCounterexampleSubring_iff, ratPolyLocEvalZero_const]
            exact x.2⟩
        have hdiff : x - c ∈ fgnCounterexamplePrime p := by simp [c]
        have hdvd_diff : (p : fgnCounterexampleRing p) ∣ x - c :=
          mem_fgnCounterexampleMaximal_iff.mp
            (fgnCounterexamplePrime_le_fgnCounterexampleMaximal p hdiff)
        have hdvd_c : (p : fgnCounterexampleRing p) ∣ c := by
          refine ⟨⟨ratPolyLocConst q', by
            rw [mem_fgnCounterexampleSubring_iff, ratPolyLocEvalZero_const]
            exact hq'_mem⟩, Subtype.ext ?_⟩
          change ratPolyLocConst (ratPolyLocEvalZero x.1) = (p : ratPolyLoc) * ratPolyLocConst q'
          rw [hxq, pow_succ', mul_assoc, map_mul, show ratPolyLocConst (p : ℚ) = (p : ratPolyLoc)
            from by simp]
        simpa using dvd_add hdvd_diff hdvd_c
  · have hup : IsUnit (p : fgnCounterexampleRing p) := isUnit_of_dvd_unit ⟨y, hy⟩ hu
    have hinv := (isUnit_fgnCounterexampleRing_iff.mp hup).2
    have hev : ratPolyLocEvalZero ((p : fgnCounterexampleRing p).1) = (p : ℚ) := by simp
    exact inv_natCast_notMem_zLocSubring p (hev ▸ hinv)

/-- The principal ideal `Ideal.fgnCounterexampleMaximal p = (p)` is maximal in
`Ideal.fgnCounterexampleRing p`. -/
instance instIsMaximalFgnCounterexampleMaximal (p : ℕ) [Fact p.Prime] :
    (fgnCounterexampleMaximal p).IsMaximal :=
  maximalIdeal_fgnCounterexampleRing p ▸
    IsLocalRing.maximalIdeal.isMaximal (fgnCounterexampleRing p)

/-- The prime ideal `Ideal.fgnCounterexamplePrime p` strictly contains the zero ideal. -/
theorem bot_lt_fgnCounterexamplePrime (p : ℕ) [Fact p.Prime] :
    (⊥ : Ideal (fgnCounterexampleRing p)) < fgnCounterexamplePrime p := by
  refine bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_
  let xX : fgnCounterexampleRing p := ⟨ratPolyLocX, by simp⟩
  have hx_mem : xX ∈ fgnCounterexamplePrime p := by simp [xX]
  rw [hbot, Ideal.mem_bot] at hx_mem
  exact ratPolyLocX_ne_zero (congrArg Subtype.val hx_mem)

/-- The maximal ideal `Ideal.fgnCounterexampleMaximal p` strictly contains
`Ideal.fgnCounterexamplePrime p`. -/
theorem fgnCounterexamplePrime_lt_fgnCounterexampleMaximal (p : ℕ) [Fact p.Prime] :
    fgnCounterexamplePrime p < fgnCounterexampleMaximal p := by
  refine lt_of_le_of_ne (fgnCounterexamplePrime_le_fgnCounterexampleMaximal p) fun heq ↦ ?_
  have hp_mem : (p : fgnCounterexampleRing p) ∈ fgnCounterexampleMaximal p :=
    Ideal.subset_span (mem_singleton _)
  rw [← heq, mem_fgnCounterexamplePrime_iff] at hp_mem
  have hp_ev : ratPolyLocEvalZero ((p : fgnCounterexampleRing p).1) = (p : ℚ) := by simp
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) (hp_ev ▸ hp_mem)

/-- The prime ideals of `Ideal.fgnCounterexampleRing p` are precisely `⊥`,
`Ideal.fgnCounterexamplePrime p`, and `Ideal.fgnCounterexampleMaximal p`. -/
theorem setOf_isPrime_fgnCounterexampleRing (p : ℕ) [Fact p.Prime] :
    {q : Ideal (fgnCounterexampleRing p) | q.IsPrime} =
      {⊥, fgnCounterexamplePrime p, fgnCounterexampleMaximal p} := by
  ext q
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun hq ↦ ?_, ?_⟩
  · rcases (PreValuationRing.le_total_ideal (fgnCounterexampleRing p)).total q
        (fgnCounterexamplePrime p) with hle | hge
    · by_cases hbot : q = ⊥
      · exact Or.inl hbot
      · right
        left
        refine le_antisymm hle fun y hy ↦ ?_
        obtain ⟨x, hxq, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        have hx1 : x.1 ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
        obtain ⟨k, u, hxu⟩ := exists_eq_ratPolyLocX_pow_mul_unit hx1
        obtain ⟨g, hyg⟩ := exists_eq_ratPolyLocX_mul_of_evalZero_eq_zero
          (mem_fgnCounterexamplePrime_iff.mp hy)
        let zL : ratPolyLoc := ratPolyLocX * ((u⁻¹ : ratPolyLocˣ) : ratPolyLoc) * g ^ (k + 1)
        have hz_mem : zL ∈ fgnCounterexampleSubring p := by simp [zL]
        have hypow : y ^ (k + 1) = x * ⟨zL, hz_mem⟩ := Subtype.ext <| by
          change y.1 ^ (k + 1) = x.1 * zL
          rw [hyg, mul_pow, hxu]
          simp only [zL]
          calc
            ratPolyLocX ^ (k + 1) * g ^ (k + 1) =
                ratPolyLocX ^ k * ((u : ratPolyLoc) * (u⁻¹ : ratPolyLocˣ)) *
                  ratPolyLocX * g ^ (k + 1) := by
              rw [u.mul_inv, mul_one, pow_succ]
            _ = ratPolyLocX ^ k * (u : ratPolyLoc) *
                  (ratPolyLocX * (u⁻¹ : ratPolyLocˣ) * g ^ (k + 1)) := by
              ring
        exact hq.mem_of_pow_mem (k + 1) (hypow ▸ q.mul_mem_right _ hxq)
    · rcases hge.eq_or_lt with rfl | hlt
      · exact Or.inr (Or.inl rfl)
      · right
        right
        refine le_antisymm
          (maximalIdeal_fgnCounterexampleRing p ▸ IsLocalRing.le_maximalIdeal hq.ne_top) ?_
        rw [fgnCounterexampleMaximal_def, Ideal.span_singleton_le_iff_mem]
        have hnot : ¬ q ≤ fgnCounterexamplePrime p := not_le_of_gt hlt
        rw [IsConcreteLE.not_le_iff_exists] at hnot
        obtain ⟨x, hxq, hxnot⟩ := hnot
        have hx_ev : ratPolyLocEvalZero x.1 ≠ 0 := by
          rwa [mem_fgnCounterexamplePrime_iff] at hxnot
        let r : ℚ := ratPolyLocEvalZero x.1
        let c : fgnCounterexampleRing p :=
          ⟨ratPolyLocConst r, by
            rw [mem_fgnCounterexampleSubring_iff, ratPolyLocEvalZero_const]
            exact x.2⟩
        have hdiff : x - c ∈ fgnCounterexamplePrime p := by simp [c, r]
        have hc_mem : c ∈ q := by
          have h := q.sub_mem hxq (hlt.le hdiff)
          simpa using h
        obtain ⟨d, w, _, hwinv, hw0, hrw⟩ := exists_eq_pow_mul_unit_of_mem_zLocSubring x.2 hx_ev
        let uwInv : fgnCounterexampleRing p :=
          ⟨ratPolyLocConst w⁻¹, by
            rw [mem_fgnCounterexampleSubring_iff, ratPolyLocEvalZero_const]
            exact hwinv⟩
        have hcw : c * uwInv = (p : fgnCounterexampleRing p) ^ d := Subtype.ext <| by
          change ratPolyLocConst r * ratPolyLocConst w⁻¹ = (p : ratPolyLoc) ^ d
          dsimp only [r]
          rw [← map_mul, hrw, mul_assoc, mul_inv_cancel₀ hw0, mul_one, map_pow,
            show ratPolyLocConst (p : ℚ) = (p : ratPolyLoc) from by simp]
        have hpow_mem : (p : fgnCounterexampleRing p) ^ d ∈ q := hcw ▸ q.mul_mem_right uwInv hc_mem
        rcases d with _ | d
        · simp only [pow_zero] at hpow_mem
          exact (hq.ne_top (Ideal.eq_top_iff_one _ |>.mpr hpow_mem)).elim
        · exact hq.mem_of_pow_mem (d + 1) hpow_mem
  · rintro (rfl | rfl | rfl)
    · exact Ideal.isPrime_bot
    · exact inferInstance
    · exact (instIsMaximalFgnCounterexampleMaximal p).isPrime

/-- The valuation domain `Ideal.fgnCounterexampleRing p` has Krull dimension `2`. -/
theorem ringKrullDim_fgnCounterexampleRing (p : ℕ) [Fact p.Prime] :
    ringKrullDim (fgnCounterexampleRing p) = 2 := by
  have hkrull := (PreValuationRing.ringKrullDim_eq_natCast_iff_finite_and_natCard_eq
    (fgnCounterexampleRing p) 2).mpr
  let q₀ : PrimeSpectrum (fgnCounterexampleRing p) := ⟨⊥, Ideal.isPrime_bot⟩
  let q₁ : PrimeSpectrum (fgnCounterexampleRing p) := ⟨fgnCounterexamplePrime p, inferInstance⟩
  let q₂ : PrimeSpectrum (fgnCounterexampleRing p) :=
    ⟨fgnCounterexampleMaximal p, (instIsMaximalFgnCounterexampleMaximal p).isPrime⟩
  have hlt01 : q₀ < q₁ := bot_lt_fgnCounterexamplePrime p
  have hlt12 : q₁ < q₂ := fgnCounterexamplePrime_lt_fgnCounterexampleMaximal p
  let f : Fin 3 → PrimeSpectrum (fgnCounterexampleRing p) := ![q₀, q₁, q₂]
  have hf_strict : StrictMono f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f] at *
    · exact (lt_irrefl 0 hij).elim
    · exact hlt01
    · exact hlt01.trans hlt12
    · exact (Nat.not_lt_zero _ hij).elim
    · exact (lt_irrefl 1 hij).elim
    · exact hlt12
    · exact (Nat.not_lt_zero _ hij).elim
    · exact absurd hij (by decide)
    · exact (lt_irrefl 2 hij).elim
  have hf_surj : Function.Surjective f := by
    intro q
    have hmem : q.asIdeal ∈ {q : Ideal (fgnCounterexampleRing p) | q.IsPrime} := q.isPrime
    rw [setOf_isPrime_fgnCounterexampleRing p] at hmem
    rcases hmem with h | h | h
    · exact ⟨0, PrimeSpectrum.ext h.symm⟩
    · exact ⟨1, PrimeSpectrum.ext h.symm⟩
    · exact ⟨2, PrimeSpectrum.ext h.symm⟩
  let e : Fin 3 ≃ PrimeSpectrum (fgnCounterexampleRing p) :=
    Equiv.ofBijective f ⟨hf_strict.injective, hf_surj⟩
  have hfin : Finite (PrimeSpectrum (fgnCounterexampleRing p)) := Finite.of_equiv (Fin 3) e
  have hcard : Nat.card (PrimeSpectrum (fgnCounterexampleRing p)) = 3 := by
    rw [← Nat.card_congr e, Nat.card_fin]
  simpa using hkrull ⟨hfin, hcard⟩

end CounterexampleRing

section NonSobriety

/-- The intermediate prime ideal `Ideal.fgnCounterexamplePrime p` is not finitely generated. -/
theorem not_fg_fgnCounterexamplePrime (p : ℕ) [Fact p.Prime] :
    ¬ (fgnCounterexamplePrime p).FG := by
  rintro ⟨S, hS⟩
  have hex : ∀ s : fgnCounterexampleRing p,
      ∃ g : ratPolyLoc, (s ∈ fgnCounterexamplePrime p → s.1 = ratPolyLocX * g) := by
    intro s
    by_cases hs : s ∈ fgnCounterexamplePrime p
    · obtain ⟨g, hg⟩ := exists_eq_ratPolyLocX_mul_of_evalZero_eq_zero
        (mem_fgnCounterexamplePrime_iff.mp hs)
      exact ⟨g, fun _ ↦ hg⟩
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose g hg using hex
  choose n hn using fun s : fgnCounterexampleRing p ↦
    exists_pow_mul_mem_zLocSubring (p := p) (ratPolyLocEvalZero (g s))
  let N : ℕ := S.sup n
  have hN_mem : ∀ s ∈ S, (p : ℚ) ^ N * ratPolyLocEvalZero (g s) ∈ zLocSubring p := by
    intro s hsS
    have hle : n s ≤ N := Finset.le_sup hsS
    have heq : (p : ℚ) ^ N * ratPolyLocEvalZero (g s) =
        (p : ℚ) ^ (N - n s) * ((p : ℚ) ^ n s * ratPolyLocEvalZero (g s)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [heq]
    exact (zLocSubring p).mul_mem (pow_mem (natCast_mem (zLocSubring p) p) _) (hn s)
  let wL : ratPolyLoc := ratPolyLocX * ratPolyLocConst (((p : ℚ) ^ (N + 1))⁻¹)
  let w : fgnCounterexampleRing p := ⟨wL, by simp [wL]⟩
  have hw_prime : w ∈ fgnCounterexamplePrime p := by simp [w, wL]
  rw [← hS, Submodule.mem_span_finset] at hw_prime
  obtain ⟨c, _, hcw⟩ := hw_prime
  have hsumL : (∑ s ∈ S, (c s).1 * (ratPolyLocX * g s)) = wL := by
    have h1 := congrArg (fgnCounterexampleSubring p).subtype hcw
    simp only [smul_eq_mul, map_sum, map_mul] at h1
    change (∑ s ∈ S, (c s).1 * s.1) = wL at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun s hsS ↦ ?_
    have hsP : s ∈ fgnCounterexamplePrime p := hS ▸ Ideal.subset_span hsS
    rw [hg s hsP]
  have hcancel : (∑ s ∈ S, (c s).1 * g s) = ratPolyLocConst (((p : ℚ) ^ (N + 1))⁻¹) := by
    apply mul_left_cancel₀ ratPolyLocX_ne_zero
    rw [Finset.mul_sum]
    calc
      ∑ x ∈ S, ratPolyLocX * ((c x).1 * g x) = ∑ x ∈ S, (c x).1 * (ratPolyLocX * g x) :=
        Finset.sum_congr rfl fun x _ ↦ by ring
      _ = wL := hsumL
  have hev := congrArg ratPolyLocEvalZero hcancel
  simp only [map_sum, map_mul, ratPolyLocEvalZero_const] at hev
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpN0 : (p : ℚ) ^ N ≠ 0 := pow_ne_zero N hp0
  have hpinv : (p : ℚ)⁻¹ =
      ∑ s ∈ S, ratPolyLocEvalZero (c s).1 * ((p : ℚ) ^ N * ratPolyLocEvalZero (g s)) := by
    calc
      (p : ℚ)⁻¹ = (p : ℚ) ^ N * (((p : ℚ) ^ (N + 1))⁻¹) := by
        rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ hpN0, one_mul]
      _ = (p : ℚ) ^ N * ∑ s ∈ S, ratPolyLocEvalZero (c s).1 * ratPolyLocEvalZero (g s) := by
        rw [hev]
      _ = ∑ s ∈ S, ratPolyLocEvalZero (c s).1 * ((p : ℚ) ^ N * ratPolyLocEvalZero (g s)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hpinv_mem : (p : ℚ)⁻¹ ∈ zLocSubring p := by
    rw [hpinv]
    exact (zLocSubring p).sum_mem fun s hsS ↦ (zLocSubring p).mul_mem (c s).2 (hN_mem s hsS)
  exact inv_natCast_notMem_zLocSubring p hpinv_mem

/-- The closed subset `Ideal.fgnSet (Ideal.fgnCounterexampleRing p) ∩ {fgnCounterexamplePrime p}^↑`
of proper finitely generated ideals containing `Ideal.fgnCounterexamplePrime p` is irreducible. -/
theorem isIrreducible_fgnSet_inter_Ici_prime (p : ℕ) [Fact p.Prime] :
    IsIrreducible
      (((↑) : fgnSet (fgnCounterexampleRing p) →
          WithLower (Ideal (fgnCounterexampleRing p))) ⁻¹'
        Ici (WithLower.toLower (fgnCounterexamplePrime p))) := by
  let R := fgnCounterexampleRing p
  have hm_fgn : WithLower.toLower (fgnCounterexampleMaximal p) ∈ fgnSet R := by
    rw [mem_fgnSet_iff]
    exact ⟨(instIsMaximalFgnCounterexampleMaximal p).ne_top,
      fgnCounterexampleMaximal_def p ▸ Submodule.fg_span_singleton (p : R)⟩
  refine ⟨⟨⟨WithLower.toLower (fgnCounterexampleMaximal p), hm_fgn⟩,
    fgnCounterexamplePrime_le_fgnCounterexampleMaximal p⟩, ?_⟩
  intro U V hU hV ⟨x, hxC, hxU⟩ ⟨y, hyC, hyV⟩
  rcases (PreValuationRing.le_total_ideal R).total
      (WithLower.ofLower x.1) (WithLower.ofLower y.1) with hxy | hyx
  · have hspec : x ⤳ y := (subtype_specializes_iff x y).mpr (withLower_specializes_iff.mpr hxy)
    exact ⟨x, hxC, hxU, hspec.mem_open hV hyV⟩
  · have hspec : y ⤳ x := (subtype_specializes_iff y x).mpr (withLower_specializes_iff.mpr hyx)
    exact ⟨y, hyC, hspec.mem_open hU hxU, hyV⟩

/-- The `Ideal.fgnSet`-radical of `Ideal.fgnCounterexamplePrime p` equals
`Ideal.fgnCounterexamplePrime p`. -/
theorem specRadical_fgnSet_fgnCounterexamplePrime (p : ℕ) [Fact p.Prime] :
    specRadical (fgnSet (fgnCounterexampleRing p)) (fgnCounterexamplePrime p) =
      fgnCounterexamplePrime p := by
  let R := fgnCounterexampleRing p
  refine le_antisymm (fun y hy ↦ ?_) (le_specRadical (fgnCounterexamplePrime p))
  by_contra hynot
  have hy_ev : ratPolyLocEvalZero y.1 ≠ 0 := by
    rwa [mem_fgnCounterexamplePrime_iff] at hynot
  obtain ⟨m, w, _, hwinv, hw0, hyw⟩ := exists_eq_pow_mul_unit_of_mem_zLocSubring y.2 hy_ev
  let J : Ideal R := Ideal.span {(p : R) ^ (m + 1)}
  have hJ_le_max : J ≤ fgnCounterexampleMaximal p := by
    rw [Ideal.span_singleton_le_iff_mem, mem_fgnCounterexampleMaximal_iff, pow_succ']
    exact dvd_mul_right (p : R) ((p : R) ^ m)
  have hJ_fgn : WithLower.toLower J ∈ fgnSet R := by
    rw [mem_fgnSet_iff]
    exact ⟨fun htop ↦ (instIsMaximalFgnCounterexampleMaximal p).ne_top
      (top_unique (htop ▸ hJ_le_max)), Submodule.fg_span_singleton _⟩
  have hPJ : WithLower.toLower (fgnCounterexamplePrime p) ≤ WithLower.toLower J :=
    fun x hx ↦ Ideal.mem_span_singleton.mpr
      (pow_natCast_dvd_of_mem_fgnCounterexamplePrime (m + 1) hx)
  have hyJ : y ∈ J := mem_specRadical_iff.mp hy (WithLower.toLower J) hJ_fgn hPJ
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hyJ
  have hev : ratPolyLocEvalZero (((p : R) ^ (m + 1) * t).1) =
      (p : ℚ) ^ (m + 1) * ratPolyLocEvalZero t.1 := by
    rw [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast, map_mul, map_pow, map_natCast]
  rw [hev] at hyw
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hw_eq : (p : ℚ) * ratPolyLocEvalZero t.1 = w := by
    apply mul_left_cancel₀ (pow_ne_zero m hp0)
    calc
      (p : ℚ) ^ m * ((p : ℚ) * ratPolyLocEvalZero t.1) =
          (p : ℚ) ^ (m + 1) * ratPolyLocEvalZero t.1 := by rw [← mul_assoc, ← pow_succ]
      _ = (p : ℚ) ^ m * w := hyw
  have hpinv : (p : ℚ)⁻¹ = ratPolyLocEvalZero t.1 * w⁻¹ := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← mul_assoc, hw_eq, mul_inv_cancel₀ hw0]
  exact inv_natCast_notMem_zLocSubring p (hpinv ▸ (zLocSubring p).mul_mem t.2 hwinv)

/-- For every prime number `p`, the space `Ideal.fgnSet (Ideal.fgnCounterexampleRing p)` of proper
finitely generated ideals of `Ideal.fgnCounterexampleRing p` is not quasi-sober. -/
theorem not_quasiSober_fgnSet_fgnCounterexampleRing (p : ℕ) [Fact p.Prime] :
    ¬ QuasiSober (fgnSet (fgnCounterexampleRing p)) := by
  intro hsob
  have hmem := quasiSober_iff_specRadical_mem.mp hsob (fgnCounterexamplePrime p)
    (isIrreducible_fgnSet_inter_Ici_prime p)
  rw [specRadical_fgnSet_fgnCounterexamplePrime p, mem_fgnSet_iff] at hmem
  exact not_fg_fgnCounterexamplePrime p hmem.2

/-- There exists a commutative ring whose space `Ideal.fgnSet` of proper finitely generated ideals
fails to be quasi-sober. -/
theorem exists_not_quasiSober_fgnSet :
    ∃ (R : Type) (_ : CommRing R), ¬ QuasiSober (fgnSet R) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨fgnCounterexampleRing 2, inferInstance, not_quasiSober_fgnSet_fgnCounterexampleRing 2⟩

end NonSobriety

end Papers.arxiv_2209_12960
