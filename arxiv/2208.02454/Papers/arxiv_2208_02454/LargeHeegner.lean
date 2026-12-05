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

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Papers.arxiv_2208_02454.Defs
public import Papers.arxiv_2208_02454.ModThreeBox
public import Papers.arxiv_2208_02454.NormCount

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Quadratic Form Representations for Large Heegner Numbers ($a \ge 11$)

Formalizes Section 3.2 of `arXiv:2208.02454v1` under standard Lean axioms on
`QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0`: Lemma 3.3, Example 3.4 (`a = 11, p = 5`),
Theorem 3.6 (`thm:Xan-11`), and Example 3.7 (`a = 11, n = 437805`) with its coordinate-swap
disproof and exact solution set.

## Main declarations (`Papers.«arxiv-2208.02454»`)

* `exists_sq_add_mul_sq_iff_prime_dvd_sub_one`,
  `exists_sq_add_mul_sq_iff_prime_dvd_sub_one_of_kroneckerSym`, `nonRepresentableQRPart`,
  `sigma_zero_nonRepresentableQRPart`,
  `ncard_quadFormSolutions_eq_ncard_normSolutions_of_heegner_ge_eleven_of_even`,
  `ncard_quadFormSolutions_of_heegner_ge_eleven_of_odd`, `five_ne_sq_add_eleven_mul_sq`,
  `ncard_quadFormSolutions_437805_11`, `not_mem_quadFormSolutions_437805_11_78_609`, and
  `quadFormSolutions_437805_11_eq`.

## Source correspondence (`main.tex`, `arXiv:2208.02454v1`)

* Sec. 3.2 (L751–793): Lemma 3.3 (L753–758), Example 3.4 (L759–762),
  `\label{thm:Xan-11}` (L770–781, L795–837), and Example 3.7 (L784–793; the six pairs listed
  for $X(437805, 11)$ swap $(x, y)$, see `not_mem_quadFormSolutions_437805_11_78_609` and
  `quadFormSolutions_437805_11_eq`).
-/

public section

open scoped NumberField
namespace Papers.arxiv_2208_02454
open QuadraticAlgebra

private abbrev ImagQuadField (a : ℕ) : Type := QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0
private abbrev RingInt (a : ℕ) [NeZero a] : Type := 𝓞 (ImagQuadField a)

/-! ### Part 1: Large Heegner arithmetic and Lemma 3.3 -/
section Lemma33

private lemma heegner_ge_eleven_cases {a : ℕ} (ha : a ∈ TauCeti.heegnerNumbers)
    (ha11 : 11 ≤ a) : a = 11 ∨ a = 19 ∨ a = 43 ∨ a = 67 ∨ a = 163 := by
  rw [TauCeti.mem_heegnerNumbers] at ha; rcases ha with rfl | rfl | rfl | rfl | h <;> omega
private lemma prime_of_heegner_ge_eleven {a : ℕ} (ha : a ∈ TauCeti.heegnerNumbers)
    (ha11 : 11 ≤ a) : a.Prime := by
  rcases heegner_ge_eleven_cases ha ha11 with rfl | rfl | rfl | rfl | rfl <;> decide
private lemma mod_eight_of_heegner_ge_eleven {a : ℕ} (ha : a ∈ TauCeti.heegnerNumbers)
    (ha11 : 11 ≤ a) : a % 8 = 3 := by
  rcases heegner_ge_eleven_cases ha ha11 with rfl | rfl | rfl | rfl | rfl <;> decide
private lemma mod_four_of_heegner_ge_eleven {a : ℕ} (ha : a ∈ TauCeti.heegnerNumbers)
    (ha11 : 11 ≤ a) : a % 4 = 3 := by have := mod_eight_of_heegner_ge_eleven ha ha11; omega
private lemma prime_of_norm_prime_ringOfIntegers {a : ℕ} [NeZero a]
    (ha : a ∈ TauCeti.heegnerNumbers) {z : RingInt a} {p : ℕ} (hp : p.Prime)
    (hN : Algebra.norm ℤ z = p) : Prime z := by
  have := uniqueFactorizationMonoid_of_mem_heegnerNumbers ha; rw [← irreducible_iff_prime]
  refine ⟨fun hu ↦ hp.ne_one
    (by have := isUnit_iff_norm_eq_one_ringOfIntegers_neg.mp hu; omega), fun u v huv ↦ ?_⟩
  have hm : (Algebra.norm ℤ u).natAbs * (Algebra.norm ℤ v).natAbs = p := by
    rw [← Int.natAbs_mul, ← map_mul, ← huv, hN]; rfl
  have h1 {w : RingInt a} (h : (Algebra.norm ℤ w).natAbs = 1) : IsUnit w :=
    isUnit_iff_norm_eq_one_ringOfIntegers_neg.mpr
      (by have := norm_nonneg_ringOfIntegers_neg a w; omega)
  rcases (Nat.dvd_prime hp).mp ⟨_, hm.symm⟩ with h | h
  exacts [Or.inl (h1 h), Or.inr (h1 (by rw [h] at hm; nlinarith [hp.two_le]))]
private lemma exists_prime_pair_of_ncard_primesOver_eq_two {a p : ℕ} [NeZero a]
    (ha : a ∈ TauCeti.heegnerNumbers) (hp : p.Prime)
    (hsplit : ((Ideal.span {(p : ℤ)}).primesOver (RingInt a)).ncard = 2) :
    ∃ π : RingInt a, Prime π ∧ Algebra.norm ℤ π = p ∧ π ∣ (p : RingInt a) ∧
      ¬ Associated π (imagConj a π) := by
  have : Fact p.Prime := ⟨hp⟩; have := isPrincipalIdealRing_of_mem_heegnerNumbers ha
  obtain ⟨𝔭₁, 𝔭₂, hne, hset⟩ := Set.ncard_eq_two.mp hsplit
  have hgen {P} (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (RingInt a)) : ∃ π : RingInt a,
      Prime π ∧ Algebra.norm ℤ π = p ∧ Ideal.span {π} = P ∧ (p : RingInt a) ∈ P := by
    set π := Submodule.IsPrincipal.generator P
    have hsp : Ideal.span ({π} : Set (RingInt a)) = P :=
      Submodule.IsPrincipal.span_singleton_generator P
    have hN : Algebra.norm ℤ π = p := by
      have hPn := @Ideal.absNorm_eq_of_ncard_primesOver_eq_finrank (ImagQuadField a) _ _ p P
        hP.1 hP.2 (hsplit.trans (QuadraticAlgebra.finrank_eq_two _ _).symm)
      rw [← hsp, Ideal.absNorm_span_singleton] at hPn
      have := norm_nonneg_ringOfIntegers_neg a π; omega
    exact ⟨π, prime_of_norm_prime_ringOfIntegers ha hp hN, hN, hsp, by
      have hpP := (Ideal.mem_under ℤ P).mp (hP.2.over ▸ Ideal.mem_span_singleton_self (p : ℤ))
      simpa using hpP⟩
  have h𝔭₂ := hset.symm ▸ Set.mem_insert_of_mem _ rfl
  obtain ⟨π₁, hπ₁, hN₁, hsp₁, _⟩ := hgen (hset.symm ▸ Set.mem_insert _ _)
  obtain ⟨π₂, hπ₂, _, hsp₂, hp₂⟩ := hgen h𝔭₂
  have hassoc {x} (hx : Prime x) (hm : x ∈ 𝔭₂) : Associated π₂ x :=
    hπ₂.irreducible.associated_of_dvd hx.irreducible
      (Ideal.mem_span_singleton.mp (hsp₂.symm ▸ hm))
  have hnot : π₁ ∉ 𝔭₂ := fun hm ↦ hne <| by
    rw [← hsp₁, ← hsp₂, Ideal.span_singleton_eq_span_singleton]; exact (hassoc hπ₁ hm).symm
  refine ⟨π₁, hπ₁, hN₁, by rwa [← Ideal.mem_span_singleton, hsp₁], fun ha' ↦ hne ?_⟩
  rw [← hsp₁, ← hsp₂, Ideal.span_singleton_eq_span_singleton]
  exact ha'.trans (hassoc (prime_imagConj_iff.mpr hπ₁) ((h𝔭₂.1.mem_or_mem (by
    rw [mul_imagConj_eq_norm, hN₁, Int.cast_natCast p]; exact hp₂)).resolve_left hnot)).symm
private lemma two_dvd_add_mul_imagSqrt_sub_one {a p : ℕ} [NeZero a] (hsf : Squarefree a)
    (ha4 : a % 4 = 3) (hp : p.Prime) {x y : ℤ} (hxy : (p : ℤ) = x ^ 2 + (a : ℤ) * y ^ 2) :
    (2 : RingInt a) ∣ (x : RingInt a) + y * imagSqrt a - 1 := by
  rw [show (x : RingInt a) + y * imagSqrt a - 1 = ((x + y - 1 : ℤ) : RingInt a) + (2 * y : ℤ) *
      imagHalfGen a ha4 by rw [← one_add_two_mul_imagHalfGen a ha4]; push_cast; ring,
    ← Int.cast_two, intCast_dvd_intCast_add_intCast_mul_imagHalfGen_iff hsf ha4]
  refine ⟨⟨(x + y - 1) / 2, ?_⟩, ⟨y, rfl⟩⟩
  have hodd : ¬ (2 : ℤ) ∣ x + y := by
    rintro ⟨k, hk⟩; rcases hp.eq_two_or_odd with rfl | hp_odd
    · have : (3 : ℤ) ≤ a := by omega
      norm_num at hxy; rcases eq_or_ne y 0 with rfl | hy
      · rw [show x = 2 * k by omega] at hxy; ring_nf at hxy; omega
      · nlinarith [sq_nonneg x, Int.add_one_le_iff.mpr (sq_pos_iff.mpr hy)]
    · have ha_eq : (a : ℤ) + 1 = 4 * (((a + 1) / 4 : ℕ) : ℤ) := by omega
      have h2 : (2 * k - y) ^ 2 + (a : ℤ) * y ^ 2 = 2 * (2 * k ^ 2 - 2 * k * y +
          (((a + 1) / 4 : ℕ) : ℤ) * 2 * y ^ 2) := by linear_combination y ^ 2 * ha_eq
      rw [show x = 2 * k - y by omega] at hxy; omega
  omega
private lemma norm_add_two_mul_imagHalfGen {a : ℕ} [NeZero a] (ha4 : a % 4 = 3) (b v : ℤ) :
    Algebra.norm ℤ ((b : RingInt a) + (2 * v : ℤ) * imagHalfGen a ha4) =
      (b - v) ^ 2 + (a : ℤ) * v ^ 2 := by
  rw [← norm_intCast_add_intCast_mul_imagSqrt a (b - v) v,
    show ((b - v : ℤ) : RingInt a) + v * imagSqrt a =
      (b : RingInt a) + (2 * v : ℤ) * imagHalfGen a ha4 by
    rw [← one_add_two_mul_imagHalfGen a ha4]; push_cast; ring]
private lemma primesOver_eq_two_of_kroneckerSym {a p : ℕ} [NeZero a] (hsf : Squarefree a)
    (ha4 : a % 4 = 3) (hp : p.Prime) (hkron : TauCeti.kroneckerSym (p : ℤ) a = 1) :
    ((Ideal.span {(p : ℤ)}).primesOver (RingInt a)).ncard = 2 := by
  rw [← kroneckerSym_discr_eq_one_iff_ncard_primesOver_eq_two hp,
    discr_imagQuadField_of_mod_four_eq_three hsf ha4,
    kroneckerSym_neg_eq_kroneckerSym_of_mod_four_eq_three ha4, hkron]

/-- Lemma 3.3 (`primesOver` form): for a Heegner number `a ≥ 11` and a rational prime `p`
splitting completely in `ℚ(√(-a))`, `p = x ^ 2 + a * y ^ 2` over `ℤ` iff every prime element
`π ∣ p` in `𝓞 (ℚ(√(-a)))` satisfies `2 ∣ π - 1`. -/
theorem exists_sq_add_mul_sq_iff_prime_dvd_sub_one {a p : ℕ} [NeZero a]
    (ha : a ∈ TauCeti.heegnerNumbers) (ha11 : 11 ≤ a) (hp : p.Prime)
    (hsplit : ((Ideal.span {(p : ℤ)}).primesOver
      (𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0))).ncard = 2) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + (a : ℤ) * y ^ 2) ↔
      ∀ π : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0),
        Prime π → π ∣ (p : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) →
          (2 : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) ∣ π - 1 := by
  have hsf := TauCeti.squarefree_of_mem_heegnerNumbers ha
  have ha4 := mod_four_of_heegner_ge_eleven ha ha11
  refine ⟨fun ⟨x, y, hxy⟩ π hπ hdvd ↦ ?_, fun hall ↦ ?_⟩
  · let z : RingInt a := (x : RingInt a) + y * imagSqrt a
    have hNz : Algebra.norm ℤ z = p := by
      dsimp [z]; rw [norm_intCast_add_intCast_mul_imagSqrt, hxy]
    have hdiv := hπ.dvd_or_dvd (by
      rw [mul_imagConj_eq_norm, hNz, Int.cast_natCast p]; exact hdvd)
    have hπ_norm : Algebra.norm ℤ π = p := by
      have hnd : (Algebra.norm ℤ π).natAbs ∣ p := Int.natCast_dvd_natCast.mp <| by
        rw [Int.natAbs_of_nonneg (norm_nonneg_ringOfIntegers_neg a π)]
        rcases hdiv with h | h <;> simpa [norm_imagConj, hNz] using map_dvd (Algebra.norm ℤ) h
      have hπ1 := norm_gt_one_of_not_isUnit_ringOfIntegers_neg hπ.ne_zero hπ.not_isUnit
      rcases (Nat.dvd_prime hp).mp hnd with h1 | hp' <;> omega
    have h2_of_dvd {w : RingInt a} (hNw : Algebra.norm ℤ w = p) (hw : π ∣ w)
        (hw2 : (2 : RingInt a) ∣ w - 1) : (2 : RingInt a) ∣ π - 1 := by
      obtain ⟨u, hu⟩ := hw
      have hNu : Algebra.norm ℤ u = 1 := mul_left_cancel₀ (by exact_mod_cast hp.ne_zero :
          (p : ℤ) ≠ 0) <| by
        have hn := congrArg (Algebra.norm ℤ) hu; rw [map_mul, hNw, hπ_norm] at hn
        linear_combination -hn
      obtain ⟨u', rfl⟩ := isUnit_iff_norm_eq_one_ringOfIntegers_neg.mpr hNu
      rcases eq_one_or_neg_one_of_unit_ringOfIntegers_neg hsf (by omega) (by omega) u' with
        h1 | h1
      · rwa [hu, h1, mul_one] at hw2
      · obtain ⟨k, hk⟩ := hw2; rw [hu, h1, mul_neg_one] at hk
        exact ⟨-k - 1, by linear_combination -hk⟩
    have hz2 := two_dvd_add_mul_imagSqrt_sub_one hsf ha4 hp hxy
    exact hdiv.elim (fun h1 ↦ h2_of_dvd hNz h1 hz2) fun h2 ↦ h2_of_dvd (by simpa using hNz) h2
      (by simpa only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_one, map_ofNat]
        using map_dvd (imagConj a).toRingHom hz2)
  · obtain ⟨π, hπ, hNπ, hdvd, -⟩ := exists_prime_pair_of_ncard_primesOver_eq_two ha hp hsplit
    have h2 := hall π hπ hdvd
    obtain ⟨b, c, rfl⟩ := exists_intCast_add_intCast_mul_imagHalfGen hsf ha4 π
    rw [show (b : RingInt a) + c * imagHalfGen a ha4 - 1 = ((b - 1 : ℤ) : RingInt a) +
      c * imagHalfGen a ha4 by push_cast; ring, ← Int.cast_two,
      intCast_dvd_intCast_add_intCast_mul_imagHalfGen_iff hsf ha4] at h2
    obtain ⟨v, rfl⟩ := h2.2
    exact ⟨b - v, v, by rw [← norm_add_two_mul_imagHalfGen ha4 b v, hNπ]⟩

/-- Lemma 3.3 (`kroneckerSym` form): for a Heegner number `a ≥ 11` and a rational prime `p` with
`kroneckerSym p a = 1`, `p = x ^ 2 + a * y ^ 2` over `ℤ` iff every prime element `π ∣ p` in
`𝓞 (ℚ(√(-a)))` satisfies `2 ∣ π - 1`. -/
theorem exists_sq_add_mul_sq_iff_prime_dvd_sub_one_of_kroneckerSym {a p : ℕ} [NeZero a]
    (ha : a ∈ TauCeti.heegnerNumbers) (ha11 : 11 ≤ a) (hp : p.Prime)
    (hkron : TauCeti.kroneckerSym p a = 1) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + (a : ℤ) * y ^ 2) ↔
      ∀ π : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0),
        Prime π → π ∣ (p : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) →
          (2 : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) ∣ π - 1 :=
  exists_sq_add_mul_sq_iff_prime_dvd_sub_one ha ha11 hp
    (primesOver_eq_two_of_kroneckerSym (TauCeti.squarefree_of_mem_heegnerNumbers ha)
      (mod_four_of_heegner_ge_eleven ha ha11) hp hkron)

end Lemma33

/-! ### Part 2: Example 3.4 ($a = 11$, $p = 5$) -/
section Example34

private lemma eleven_mem_heegnerNumbers : 11 ∈ TauCeti.heegnerNumbers :=
  TauCeti.mem_heegnerNumbers.mpr (by decide)
private lemma kroneckerSym_mod_eleven_eq_one (q : ℕ) (r : ZMod 11)
    (hq : ((q : ℤ) : ZMod 11) ≠ 0) (hr : r * r = ((q : ℤ) : ZMod 11)) :
    TauCeti.kroneckerSym q 11 = 1 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩; change TauCeti.kroneckerSym q (11 : ℕ) = 1
  rw [TauCeti.kroneckerSym_eq_legendreSym q 11 (by decide),
    (legendreSym.eq_one_iff 11 hq).mpr ⟨r, hr.symm⟩]
private lemma norm_two_add_halfGen_eleven :
    Algebra.norm ℤ (2 + imagHalfGen 11 (by decide)) = 5 := by
  simpa [show (((11 + 1) / 4 : ℕ) : ℤ) = 3 by norm_num] using
    norm_intCast_add_intCast_mul_imagHalfGen 11 (by decide) 2 1
private lemma conj_two_add_halfGen_eleven : 2 + imagConj 11 (imagHalfGen 11 (by decide)) =
    imagConj 11 (2 + imagHalfGen 11 (by decide)) := by simp only [map_add, map_ofNat]

/-- `TauCeti.kroneckerSym 5 11 = 1`. -/
theorem kroneckerSym_five_eleven : TauCeti.kroneckerSym 5 11 = 1 :=
  kroneckerSym_mod_eleven_eq_one 5 4 (by decide) (by decide)
/-- `5` splits completely in `𝓞 (QuadraticAlgebra ℚ ((-(11 : ℕ) : ℤ) : ℚ) 0)`. -/
theorem ncard_primesOver_five_eleven :
    ((Ideal.span {(5 : ℤ)}).primesOver
      (𝓞 (QuadraticAlgebra ℚ ((-(11 : ℕ) : ℤ) : ℚ) 0))).ncard = 2 :=
  primesOver_eq_two_of_kroneckerSym (TauCeti.squarefree_of_mem_heegnerNumbers
    eleven_mem_heegnerNumbers) (by decide) (by decide) kroneckerSym_five_eleven
/-- Factorization `5 = (2 + λ_{11}) * (2 + \overline{λ_{11}})` in `𝓞 (ℚ(√(-11)))`. -/
theorem five_eq_mul_halfGen_eleven :
    (2 + imagHalfGen 11 (by decide)) * (2 + imagConj 11 (imagHalfGen 11 (by decide))) = 5 := by
  rw [conj_two_add_halfGen_eleven, mul_imagConj_eq_norm, norm_two_add_halfGen_eleven]; norm_num
/-- Both `2 + λ_{11}` and `2 + \overline{λ_{11}}` are prime in `𝓞 (ℚ(√(-11)))`. -/
theorem prime_factors_five_eleven : Prime (2 + imagHalfGen 11 (by decide)) ∧
    Prime (2 + imagConj 11 (imagHalfGen 11 (by decide))) :=
  have hp1 := prime_of_norm_prime_ringOfIntegers eleven_mem_heegnerNumbers (by decide)
    norm_two_add_halfGen_eleven
  ⟨hp1, by rw [conj_two_add_halfGen_eleven, prime_imagConj_iff]; exact hp1⟩
/-- Neither `2 + λ_{11}` nor `2 + \overline{λ_{11}}` is congruent to `1` modulo `2`. -/
theorem not_two_dvd_factors_five_eleven_sub_one :
    ¬ (2 : _) ∣ (2 + imagHalfGen 11 (by decide)) - 1 ∧
      ¬ (2 : _) ∣ (2 + imagConj 11 (imagHalfGen 11 (by decide))) - 1 := by
  have hsf := TauCeti.squarefree_of_mem_heegnerNumbers eleven_mem_heegnerNumbers
  refine ⟨?_, ?_⟩ <;> [rw [show (2 + imagHalfGen 11 (by decide)) - 1 = ((1 : ℤ) : RingInt 11) +
      (1 : ℤ) * imagHalfGen 11 (by decide) by push_cast; ring]; rw [imagConj_imagHalfGen,
    show 2 + (-1 - imagHalfGen 11 (by decide)) - 1 = ((0 : ℤ) : RingInt 11) +
      (-1 : ℤ) * imagHalfGen 11 (by decide) by push_cast; ring]] <;>
    · rw [← Int.cast_two, intCast_dvd_intCast_add_intCast_mul_imagHalfGen_iff hsf (by decide)]
      decide
/-- `5` is not representable as `x ^ 2 + 11 * y ^ 2` for any integers `x, y`. -/
theorem five_ne_sq_add_eleven_mul_sq (x y : ℤ) : (5 : ℤ) ≠ x ^ 2 + 11 * y ^ 2 := fun h ↦
  not_two_dvd_factors_five_eleven_sub_one.1 <|
    (exists_sq_add_mul_sq_iff_prime_dvd_sub_one eleven_mem_heegnerNumbers (by decide) (by decide)
      ncard_primesOver_five_eleven).mp ⟨x, y, h⟩ _ prime_factors_five_eleven.1
      ⟨2 + imagConj 11 (imagHalfGen 11 (by decide)), five_eq_mul_halfGen_eleven.symm⟩

end Example34

/-! ### Part 3: Non-representable split part and Theorem 3.6 (`thm:Xan-11`) -/
section Theorem36

/-- Product `n_q` of prime-power factors of `n` whose primes satisfy `(q / a) = 1` and are not of
the form `x ^ 2 + a * y ^ 2` over `ℤ`. -/
noncomputable def nonRepresentableQRPart (n a : ℕ) : ℕ :=
  ∏ q ∈ @Finset.filter ℕ (fun q : ℕ ↦ TauCeti.kroneckerSym (q : ℤ) a = 1 ∧
      ¬ (∃ x y : ℤ, (q : ℤ) = x ^ 2 + (a : ℤ) * y ^ 2)) (Classical.decPred _) n.primeFactors,
    q ^ n.factorization q
/-- Definitional unfolding of `nonRepresentableQRPart`. -/
theorem nonRepresentableQRPart_def (n a : ℕ) :
    nonRepresentableQRPart n a = ∏ q ∈ @Finset.filter ℕ (fun q : ℕ ↦
        TauCeti.kroneckerSym (q : ℤ) a = 1 ∧ ¬ (∃ x y : ℤ, (q : ℤ) = x ^ 2 + (a : ℤ) * y ^ 2))
        (Classical.decPred _) n.primeFactors, q ^ n.factorization q := by rfl
/-- Filter-rewriting form of `nonRepresentableQRPart` for any `DecidablePred`. -/
theorem nonRepresentableQRPart_eq_prod (n a : ℕ)
    [DecidablePred (fun q : ℕ ↦ TauCeti.kroneckerSym (q : ℤ) a = 1 ∧
      ¬ (∃ x y : ℤ, (q : ℤ) = x ^ 2 + (a : ℤ) * y ^ 2))] :
    nonRepresentableQRPart n a = ∏ q ∈ n.primeFactors.filter (fun q : ℕ ↦
      TauCeti.kroneckerSym (q : ℤ) a = 1 ∧ ¬ (∃ x y : ℤ, (q : ℤ) = x ^ 2 + (a : ℤ) * y ^ 2)),
      q ^ n.factorization q := by rw [nonRepresentableQRPart_def]; congr 1; ext q; simp
@[simp] theorem nonRepresentableQRPart_pos (n a : ℕ) : 0 < nonRepresentableQRPart n a := by
  classical
  rw [nonRepresentableQRPart_eq_prod]; exact Finset.prod_pos fun q hq ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _
@[simp] theorem nonRepresentableQRPart_ne_zero (n a : ℕ) : nonRepresentableQRPart n a ≠ 0 :=
  (nonRepresentableQRPart_pos n a).ne'
@[simp] theorem nonRepresentableQRPart_zero_left (a : ℕ) : nonRepresentableQRPart 0 a = 1 := by
  simp [nonRepresentableQRPart_def]
@[simp] theorem nonRepresentableQRPart_one_left (a : ℕ) : nonRepresentableQRPart 1 a = 1 := by
  simp [nonRepresentableQRPart_def]
/-- `nonRepresentableQRPart n a` divides `n`. -/
theorem nonRepresentableQRPart_dvd (n a : ℕ) : nonRepresentableQRPart n a ∣ n := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0; · exact dvd_zero _
  rw [nonRepresentableQRPart_eq_prod]
  exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
    (Nat.prod_primeFactors_pow_factorization hn0).symm.dvd
private lemma sigma_zero_prod_prime_pow (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (v : ℕ → ℕ) :
    ArithmeticFunction.sigma 0 (∏ p ∈ s, p ^ v p) = ∏ p ∈ s, (v p + 1) := by
  rw [(ArithmeticFunction.isMultiplicative_sigma (k := 0)).map_prod _ s fun p hp q hq hne ↦
    ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne).pow _ _]
  exact Finset.prod_congr rfl fun p hp ↦ ArithmeticFunction.sigma_zero_apply_prime_pow (hs p hp)
/-- Divisor-count formula for `nonRepresentableQRPart n a`. -/
theorem sigma_zero_nonRepresentableQRPart (n a : ℕ)
    [DecidablePred (fun q : ℕ ↦ TauCeti.kroneckerSym (q : ℤ) a = 1 ∧
      ¬ (∃ x y : ℤ, (q : ℤ) = x ^ 2 + (a : ℤ) * y ^ 2))] :
    ArithmeticFunction.sigma 0 (nonRepresentableQRPart n a) =
      ∏ q ∈ n.primeFactors.filter (fun q : ℕ ↦ TauCeti.kroneckerSym (q : ℤ) a = 1 ∧
        ¬ (∃ x y : ℤ, (q : ℤ) = x ^ 2 + (a : ℤ) * y ^ 2)), (n.factorization q + 1) := by
  rw [nonRepresentableQRPart_eq_prod]; exact sigma_zero_prod_prime_pow _
    (fun q hq ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) _
/-- Theorem 3.6(a) (`thm:Xan-11`): for every Heegner number `a ≥ 11` and every even `n : ℕ`,
`|X(n, a)| = |Y(n, a)|`. -/
theorem ncard_quadFormSolutions_eq_ncard_normSolutions_of_heegner_ge_eleven_of_even
    {n a : ℕ} [NeZero a] (ha : a ∈ TauCeti.heegnerNumbers) (ha11 : 11 ≤ a) (heven : Even n) :
    (quadFormSolutions n a).ncard = (normSolutions n a).ncard :=
  ncard_quadFormSolutions_eq_ncard_normSolutions_of_mod_eight_eq_three_of_even
    (TauCeti.squarefree_of_mem_heegnerNumbers ha) (mod_eight_of_heegner_ge_eleven ha ha11) heven

private lemma natCard_units_ge_eleven {a : ℕ} [NeZero a] (ha : a ∈ TauCeti.heegnerNumbers)
    (ha11 : 11 ≤ a) : Nat.card (RingInt a)ˣ = 2 := by
  rw [natCard_units_ringOfIntegers_neg (TauCeti.squarefree_of_mem_heegnerNumbers ha)]
  simp [show a ≠ 1 by omega, show a ≠ 3 by omega]
private lemma ncard_normSolutions_prime_pow_ge_eleven {a p : ℕ} [NeZero a]
    (ha : a ∈ TauCeti.heegnerNumbers) (ha11 : 11 ≤ a) (hp : p.Prime) (k : ℕ) :
    ((normSolutions (p ^ k) a).ncard : ℤ) =
      2 * ∑ j ∈ Finset.range (k + 1), (TauCeti.kroneckerSym p a) ^ j := by
  have ha4 := mod_four_of_heegner_ge_eleven ha ha11
  have hsf := TauCeti.squarefree_of_mem_heegnerNumbers ha
  simpa [discr_imagQuadField_of_mod_four_eq_three hsf ha4,
    kroneckerSym_neg_eq_kroneckerSym_of_mod_four_eq_three ha4, natCard_units_ge_eleven ha ha11]
    using ncard_normSolutions_prime_pow ha hp k
private lemma sum_range_neg_one_pow_eq (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j) = if Even k then 1 else 0 := by
  induction k with | zero => simp | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    rcases Nat.even_or_odd k with hk | hk <;>
      simp [Nat.even_add_one, hk, Nat.not_even_iff_odd, hk.neg_one_pow]
private lemma ncard_normSolutions_eq_zero_of_inert_odd {n a r : ℕ} [NeZero a]
    (ha : a ∈ TauCeti.heegnerNumbers) (ha11 : 11 ≤ a) (hn0 : n ≠ 0) (hr : r.Prime)
    (hkron : TauCeti.kroneckerSym r a = -1) (hodd : Odd (n.factorization r)) :
    (normSolutions n a).ncard = 0 := by
  have hprod := ncard_normSolutions_mul_of_coprime ha
    (Nat.Coprime.pow_left (n.factorization r) (Nat.coprime_ordCompl hr hn0))
  have hpk := ncard_normSolutions_prime_pow_ge_eleven ha ha11 hr (n.factorization r)
  rw [hkron, sum_range_neg_one_pow_eq,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hodd), mul_zero] at hpk
  simpa [Nat.ordProj_mul_ordCompl_eq_self n r, natCard_units_ge_eleven ha ha11,
    show (normSolutions (r ^ n.factorization r) a).ncard = 0 by exact_mod_cast hpk]
    using hprod.symm
private noncomputable def modTwoMk (a : ℕ) [NeZero a] :
    RingInt a →+* RingInt a ⧸ Ideal.span {(2 : RingInt a)} := Ideal.Quotient.mk _
private lemma modTwoMk_eq_iff {a : ℕ} [NeZero a] (z w : RingInt a) :
    modTwoMk a z = modTwoMk a w ↔ (2 : RingInt a) ∣ z - w :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton
private lemma modTwoMk_eq_one_iff {a : ℕ} [NeZero a] (z : RingInt a) :
    modTwoMk a z = 1 ↔ (2 : RingInt a) ∣ z - 1 := by
  simpa only [map_one] using modTwoMk_eq_iff z 1
private lemma modTwoMk_imagHalfGen_sq {a : ℕ} [NeZero a] (ha : a ∈ TauCeti.heegnerNumbers)
    (ha11 : 11 ≤ a) : modTwoMk a (imagHalfGen a (mod_four_of_heegner_ge_eleven ha ha11)) ^ 2 =
      1 + modTwoMk a (imagHalfGen a (mod_four_of_heegner_ge_eleven ha ha11)) := by
  obtain ⟨m, hm⟩ : Odd ((a + 1) / 4) := ⟨a / 8, by
    have := mod_eight_of_heegner_ge_eleven ha ha11; omega⟩
  have hcast : (((a + 1) / 4 : ℕ) : RingInt a) = 2 * (m : RingInt a) + 1 := by exact_mod_cast hm
  rw [← map_pow, ← map_one (modTwoMk a), ← map_add, modTwoMk_eq_iff]
  exact ⟨-(imagHalfGen a _ + m + 1), by linear_combination imagHalfGen_sq_add_self a _ - hcast⟩
private lemma modTwoMk_imagHalfGen_pow_eq_one_iff {a k : ℕ} [NeZero a]
    (ha : a ∈ TauCeti.heegnerNumbers) (ha11 : 11 ≤ a) :
    modTwoMk a (imagHalfGen a (mod_four_of_heegner_ge_eleven ha ha11)) ^ k = 1 ↔ 3 ∣ k := by
  have ha4 := mod_four_of_heegner_ge_eleven ha ha11
  have hsq := modTwoMk_imagHalfGen_sq ha ha11; set x := modTwoMk a (imagHalfGen a ha4)
  have h3 : x ^ 3 = 1 := by
    have h20 : (2 : RingInt a ⧸ Ideal.span {(2 : RingInt a)}) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
    linear_combination (x + 1) * hsq + x * h20
  rw [show x ^ k = x ^ (k % 3) by conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, h3,
    one_pow, one_mul], Nat.dvd_iff_mod_eq_zero]
  have hnot (u : ℤ) : ¬ (2 : RingInt a) ∣ (u : RingInt a) + (1 : ℤ) * imagHalfGen a ha4 := by
    rw [← Int.cast_two, intCast_dvd_intCast_add_intCast_mul_imagHalfGen_iff
      (TauCeti.squarefree_of_mem_heegnerNumbers ha) ha4]; norm_num
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
  · simp [h]
  · refine ⟨fun hx ↦ absurd ((modTwoMk_eq_one_iff _).mp (by simpa [h] using hx))
      (by simpa [sub_eq_add_neg, add_comm] using hnot (-1)), by omega⟩
  · refine ⟨fun hx ↦ absurd (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by
      change x = 0; rw [h, hsq] at hx; linear_combination hx))) (by simpa using hnot 0),
      by omega⟩
private lemma exists_prime_split_choice {a q : ℕ} [NeZero a] (ha : a ∈ TauCeti.heegnerNumbers)
    (ha11 : 11 ≤ a) (hq : q.Prime) (hkron : TauCeti.kroneckerSym q a = 1) :
    ∃ ρ : RingInt a, Prime ρ ∧ Algebra.norm ℤ ρ = q ∧ ¬ Associated ρ (imagConj a ρ) ∧
      ((∃ x y : ℤ, (q : ℤ) = x ^ 2 + (a : ℤ) * y ^ 2) →
        modTwoMk a ρ = 1 ∧ modTwoMk a (imagConj a ρ) = 1) ∧
      ((¬ ∃ x y : ℤ, (q : ℤ) = x ^ 2 + (a : ℤ) * y ^ 2) →
        modTwoMk a ρ = modTwoMk a (imagHalfGen a (mod_four_of_heegner_ge_eleven ha ha11)) ^ 2 ∧
        modTwoMk a (imagConj a ρ) =
          modTwoMk a (imagHalfGen a (mod_four_of_heegner_ge_eleven ha ha11))) := by
  have hsf := TauCeti.squarefree_of_mem_heegnerNumbers ha
  have ha4 := mod_four_of_heegner_ge_eleven ha ha11
  have hsplit := primesOver_eq_two_of_kroneckerSym hsf ha4 hq hkron
  obtain ⟨ρ₀, hρ₀, hNρ₀, hdvd, hna₀⟩ := exists_prime_pair_of_ncard_primesOver_eq_two ha hq hsplit
  by_cases hrep : ∃ x y : ℤ, (q : ℤ) = x ^ 2 + (a : ℤ) * y ^ 2
  · have hall := (exists_sq_add_mul_sq_iff_prime_dvd_sub_one ha ha11 hq hsplit).mp hrep
    exact ⟨ρ₀, hρ₀, hNρ₀, hna₀, fun _ ↦ ⟨(modTwoMk_eq_one_iff ρ₀).mpr (hall ρ₀ hρ₀ hdvd),
      (modTwoMk_eq_one_iff _).mpr (hall _ (prime_imagConj_iff.mpr hρ₀)
        ⟨ρ₀, by rw [mul_comm, mul_imagConj_eq_norm, hNρ₀]; exact Int.cast_natCast q⟩)⟩,
      fun hn ↦ absurd hrep hn⟩
  · obtain ⟨b, c, hρ₀_eq⟩ := exists_intCast_add_intCast_mul_imagHalfGen hsf ha4 ρ₀
    have hc_odd : Odd c := by
      by_contra hev; obtain ⟨v, rfl⟩ := (Int.not_odd_iff_even.mp hev).two_dvd
      exact hrep ⟨b - v, v, by rw [← norm_add_two_mul_imagHalfGen ha4 b v, ← hρ₀_eq, hNρ₀]⟩
    have hcong (u v : ℤ) (hu : Odd u) (hv : Odd v) :
        modTwoMk a ((u : RingInt a) + v * imagHalfGen a ha4) =
          modTwoMk a (imagHalfGen a ha4) ^ 2 ∧ modTwoMk a (imagConj a
          ((u : RingInt a) + v * imagHalfGen a ha4)) = modTwoMk a (imagHalfGen a ha4) := by
      obtain ⟨m, rfl⟩ := hu; obtain ⟨k, rfl⟩ := hv; refine ⟨?_, ?_⟩
      · rw [modTwoMk_imagHalfGen_sq ha ha11, ← map_one (modTwoMk a), ← map_add, modTwoMk_eq_iff]
        exact ⟨m + k * imagHalfGen a ha4, by push_cast; ring⟩
      · rw [modTwoMk_eq_iff]; simp only [map_add, map_mul, map_intCast, imagConj_imagHalfGen]
        exact ⟨m - k - (k + 1) * imagHalfGen a ha4, by push_cast; ring⟩
    obtain ⟨ρ, hρ, hNρ, hna, u, v, hu, hv, hρ_eq⟩ : ∃ ρ : RingInt a, Prime ρ ∧
        Algebra.norm ℤ ρ = q ∧ ¬ Associated ρ (imagConj a ρ) ∧ ∃ u v : ℤ, Odd u ∧ Odd v ∧
          ρ = (u : RingInt a) + v * imagHalfGen a ha4 := by
      rcases Int.even_or_odd b with hb | hb
      · exact ⟨imagConj a ρ₀, prime_imagConj_iff.mpr hρ₀, by simpa using hNρ₀,
          fun h ↦ hna₀ (by simpa [imagConj_imagConj] using h.symm), b - c, -c,
          hb.sub_odd hc_odd, hc_odd.neg, by rw [hρ₀_eq]; simp only [map_add, map_mul,
            map_intCast, imagConj_imagHalfGen]; push_cast; ring⟩
      · exact ⟨ρ₀, hρ₀, hNρ₀, hna₀, b, c, hb, hc_odd, hρ₀_eq⟩
    exact ⟨ρ, hρ, hNρ, hna, fun hr ↦ absurd hr hrep, fun _ ↦ hρ_eq ▸ hcong u v hu hv⟩
private lemma eq_of_conj_pair_mul_eq {a : ℕ} [NeZero a] {π : RingInt a} (hπ : Prime π)
    (hna : ¬ Associated π (imagConj a π)) {v k₁ k₂ : ℕ} {r₁ r₂ : RingInt a} (hr₁ : ¬ π ∣ r₁)
    (hr₂ : ¬ π ∣ r₂) (heq : π ^ k₁ * (imagConj a π ^ (v - k₁) * r₁) =
      π ^ k₂ * (imagConj a π ^ (v - k₂) * r₂)) : k₁ = k₂ := by
  by_contra hne; wlog hlt : k₁ < k₂
  · exact this hπ hna hr₂ hr₁ heq.symm (Ne.symm hne)
      (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  obtain ⟨d, rfl⟩ : ∃ d, k₂ = k₁ + (d + 1) := ⟨k₂ - k₁ - 1, by omega⟩
  rw [pow_add, pow_succ', mul_assoc, mul_assoc] at heq
  exact (hπ.dvd_or_dvd ⟨π ^ d * _, mul_left_cancel₀ (pow_ne_zero k₁ hπ.ne_zero) heq⟩).elim
    (fun hd ↦ hna (hπ.irreducible.associated_of_dvd
      (prime_imagConj_iff.mpr hπ).irreducible (hπ.dvd_of_dvd_pow hd))) hr₁
private lemma ncard_normSolutions_eq_two_mul_of_even_inert {n a : ℕ} [NeZero a]
    (ha : a ∈ TauCeti.heegnerNumbers) (ha11 : 11 ≤ a) (hn0 : n ≠ 0)
    (hinert : ∀ r ∈ n.primeFactors, TauCeti.kroneckerSym (r : ℤ) a = -1 →
      Even (n.factorization r))
    [DecidablePred (fun p : ℕ ↦ TauCeti.kroneckerSym (p : ℤ) a = 1)] :
    (normSolutions n a).ncard =
      2 * ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ TauCeti.kroneckerSym (p : ℤ) a = 1),
        (n.factorization p + 1) := by
  have hu : (Nat.card (RingInt a)ˣ : ℚ) = 2 := by exact_mod_cast natCard_units_ge_eleven ha ha11
  have hmult := ArithmeticFunction.IsMultiplicative.multiplicative_factorization
    (normCountDivUnits a) (isMultiplicative_normCountDivUnits ha) hn0
  rw [Nat.prod_factorization_eq_prod_primeFactors] at hmult
  have hfactor : ∀ p ∈ n.primeFactors, normCountDivUnits a (p ^ n.factorization p) =
      if TauCeti.kroneckerSym (p : ℤ) a = 1 then ((n.factorization p : ℚ) + 1) else 1 := by
    intro p hp; have hpp := Nat.prime_of_mem_primeFactors hp
    rw [normCountDivUnits_apply_ne a (pow_ne_zero _ hpp.ne_zero), show ((normSolutions
      (p ^ n.factorization p) a).ncard : ℚ) = 2 * ∑ j ∈ Finset.range (n.factorization p + 1),
        (TauCeti.kroneckerSym p a : ℚ) ^ j from by
        exact_mod_cast ncard_normSolutions_prime_pow_ge_eleven ha ha11 hpp _,
      hu, mul_div_cancel_left₀ _ (by norm_num)]
    rcases TauCeti.kroneckerSym_trichotomy p a with h | h | h
    · rw [ite_eq_right_iff.mpr (fun hc ↦ by rw [h] at hc; exact absurd hc (by decide)), h,
        Finset.sum_eq_single 0 (fun _ _ hj ↦ zero_pow hj) (by simp), pow_zero]
    · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd h hc), h]; simp [Nat.cast_add]
    · rw [ite_eq_right_iff.mpr (fun hc ↦ by rw [h] at hc; exact absurd hc (by decide)), h]
      exact_mod_cast show (∑ j ∈ Finset.range (n.factorization p + 1), (-1 : ℤ) ^ j) = 1 from by
        rw [sum_range_neg_one_pow_eq, ite_eq_left_iff.mpr fun hc ↦ absurd (hinert p hp h) hc]
  rw [normCountDivUnits_apply_ne a hn0, hu, Finset.prod_congr rfl hfactor,
    ← Finset.prod_filter_mul_prod_filter_not n.primeFactors
      (fun p : ℕ ↦ TauCeti.kroneckerSym (p : ℤ) a = 1), Finset.prod_congr rfl fun p hp ↦
      ite_eq_left_iff.mpr fun hc ↦ absurd (Finset.mem_filter.mp hp).2 hc, Finset.prod_eq_one
      fun p hp ↦ ite_eq_right_iff.mpr fun hc ↦ absurd hc (Finset.mem_filter.mp hp).2,
    mul_one] at hmult
  rw [← @Nat.cast_inj ℚ]; push_cast; linarith

/-- Theorem 3.6(b) (`thm:Xan-11`): for every Heegner number `a ≥ 11` and every odd `n : ℕ`,
`|X(n, a)| = (1 / 3) * (1 + 2 * (τ(n_q) / 3) / τ(n_q)) * |Y(n, a)|`. -/
theorem ncard_quadFormSolutions_of_heegner_ge_eleven_of_odd {n a : ℕ} [NeZero a]
    (ha : a ∈ TauCeti.heegnerNumbers) (ha11 : 11 ≤ a) (hodd : Odd n) :
    ((quadFormSolutions n a).ncard : ℚ) =
      (1 / 3 : ℚ) *
        (1 + 2 * ((TauCeti.kroneckerSym
            (ArithmeticFunction.sigma 0 (nonRepresentableQRPart n a)) 3 : ℚ) /
          (ArithmeticFunction.sigma 0 (nonRepresentableQRPart n a) : ℚ))) *
        ((normSolutions n a).ncard : ℚ) := by
  have ha_prime := prime_of_heegner_ge_eleven ha ha11
  classical
  have hn0 : n ≠ 0 := hodd.pos.ne'
  by_cases ho : ∃ r ∈ n.primeFactors, TauCeti.kroneckerSym r a = -1 ∧ Odd (n.factorization r)
  · obtain ⟨r, hr, hk, hro⟩ := ho; have hY0 : normSolutions n a = ∅ :=
      (Set.ncard_eq_zero (finite_normSolutions n a)).mp (ncard_normSolutions_eq_zero_of_inert_odd
        ha ha11 hn0 (Nat.prime_of_mem_primeFactors hr) hk hro)
    rw [Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ Set.eq_empty_iff_forall_notMem.mp
      hY0 _ (quadFormToNorm n a ⟨p, hp⟩).2, hY0, Set.ncard_empty]; simp
  have hinert : ∀ r ∈ n.primeFactors, TauCeti.kroneckerSym (r : ℤ) a = -1 →
      Even (n.factorization r) := fun r hr hk ↦
    Nat.not_odd_iff_even.mp fun hro ↦ ho ⟨r, hr, hk, hro⟩
  have ha4 := mod_four_of_heegner_ge_eleven ha ha11
  have hsf := TauCeti.squarefree_of_mem_heegnerNumbers ha
  let rep (p : ℕ) : Prop := ∃ x y : ℤ, (p : ℤ) = x ^ 2 + (a : ℤ) * y ^ 2
  let S := n.primeFactors.filter (fun p : ℕ ↦ TauCeti.kroneckerSym (p : ℤ) a = 1)
  let R := n.primeFactors.filter (fun r : ℕ ↦ TauCeti.kroneckerSym (r : ℤ) a = -1)
  let Pattach := S.attach.filter (fun p : S ↦ rep p.1)
  let Qattach := S.attach.filter (fun p : S ↦ ¬ rep p.1)
  have hp_prime (p : S) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp p.2).1
  let hch (p : S) := exists_prime_split_choice ha ha11 (hp_prime p) (Finset.mem_filter.mp p.2).2
  let π (p : S) := (hch p).choose; have hπ (p : S) := (hch p).choose_spec
  let sgn (b : Bool) : ℤ := if b then 1 else -1
  let Idx := Bool × (Π p : S, Fin (n.factorization p.1 + 1))
  let pFactor (p : S) (k : ℕ) := π p ^ k * imagConj a (π p) ^ (n.factorization p.1 - k)
  let rProd : RingInt a := ∏ r ∈ R.attach, (r.1 : RingInt a) ^ (n.factorization r.1 / 2)
  let evalRaw (x : Idx) : RingInt a := (sgn x.1 : RingInt a) * imagSqrt a ^ n.factorization a *
    (∏ p ∈ S.attach, pFactor p (x.2 p)) * rProd
  have hNpf (p : S) {k : ℕ} (hk : k ≤ n.factorization p.1) :
      Algebra.norm ℤ (pFactor p k) = (p.1 : ℤ) ^ n.factorization p.1 := by
    dsimp [pFactor]; rw [map_mul, map_pow, map_pow, norm_imagConj, (hπ p).2.1, ← pow_add,
      Nat.add_sub_of_le hk]
  have hNr : Algebra.norm ℤ rProd = ∏ r ∈ R.attach, (r.1 : ℤ) ^ n.factorization r.1 :=
    (map_prod _ _ _).trans <| Finset.prod_congr rfl fun r _ ↦ by
      rw [map_pow, show Algebra.norm ℤ (r.1 : RingInt a) = (r.1 : ℤ) ^ 2 from
        (by simpa using norm_intCast_add_intCast_mul_imagSqrt a r.1 0), ← pow_mul,
        Nat.two_mul_div_two_of_even
          (hinert _ (Finset.mem_filter.mp r.2).1 (Finset.mem_filter.mp r.2).2)]
  have heval_mem (x : Idx) : evalRaw x ∈ normSolutionsFinset n a := by
    rw [mem_normSolutionsFinset]; dsimp [evalRaw]
    rw [map_mul, map_mul, map_mul, map_pow,
      show Algebra.norm ℤ (sgn x.1 : RingInt a) = 1 from by cases x.1 <;>
        [simpa [sgn] using norm_intCast_add_intCast_mul_imagSqrt a (-1) 0; simp [sgn]],
      show Algebra.norm ℤ (imagSqrt a) = a from
        (by simpa using norm_intCast_add_intCast_mul_imagSqrt a 0 1), one_mul, map_prod,
      Finset.prod_congr rfl (fun p _ ↦ hNpf p (Nat.lt_succ_iff.mp (x.2 p).isLt)), hNr]
    have ha_prod : ∏ p ∈ n.primeFactors \ (S ∪ R), p ^ n.factorization p =
        a ^ n.factorization a := Finset.prod_eq_single a (fun p hp hne ↦ absurd (by
      have hm := (Finset.mem_sdiff.mp hp).1
      rcases TauCeti.kroneckerSym_trichotomy p a with h0 | h1 | hm1
      · exact absurd ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hm) ha_prime).not_left.mp
          (by simpa using TauCeti.kroneckerSym_eq_zero_iff.mp h0)) hne
      exacts [Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h1⟩),
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hm1⟩)])
      (Finset.mem_sdiff.mp hp).2) fun hna ↦ by
      rw [Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hna (Finset.mem_sdiff.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨ha_prime, hd, hn0⟩, by
          have ha0k : TauCeti.kroneckerSym (a : ℤ) a = 0 :=
            TauCeti.kroneckerSym_eq_zero_iff.mpr (by simpa using (by omega : a ≠ 1))
          simp only [S, R, Finset.mem_union, Finset.mem_filter, ha0k]; omega⟩), pow_zero]
    exact_mod_cast show a ^ n.factorization a * (∏ p ∈ S.attach, p.1 ^ n.factorization p.1) *
        (∏ r ∈ R.attach, r.1 ^ n.factorization r.1) = n by
      rw [Finset.prod_attach S (fun p ↦ p ^ n.factorization p),
        Finset.prod_attach R (fun r ↦ r ^ n.factorization r)]
      have hSR : S ∪ R ⊆ n.primeFactors := fun _ hx ↦ by
        rcases Finset.mem_union.mp hx with h | h <;> exact (Finset.mem_filter.mp h).1
      conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn0, ← Finset.prod_sdiff hSR,
        ha_prod, Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]; ring
  let evalMap : Idx → normSolutionsFinset n a := fun x ↦ ⟨evalRaw x, heval_mem x⟩
  have heval_inj : Function.Injective evalMap := fun x y hxy ↦ by
    have heq : evalRaw x = evalRaw y := congrArg Subtype.val hxy
    have hα : x.2 = y.2 := funext fun p₀ ↦ by
      let rest (z : Idx) : RingInt a := (sgn z.1 : RingInt a) * imagSqrt a ^ n.factorization a *
        (∏ p ∈ S.attach.erase p₀, pFactor p (z.2 p)) * rProd
      have hsplit (z : Idx) : evalRaw z = π p₀ ^ (z.2 p₀ : ℕ) * (imagConj a (π p₀) ^
          (n.factorization p₀.1 - z.2 p₀) * rest z) := by
        dsimp [evalRaw, rest]
        rw [← Finset.mul_prod_erase S.attach _ (Finset.mem_attach _ p₀)]; dsimp [pFactor]; ring
      have hnd (z : Idx) : ¬ π p₀ ∣ rest z := fun hd ↦
        Nat.not_dvd_ordCompl (hp_prime p₀) hn0 <| Int.ofNat_dvd.mp <| by
          have hn_eq : (p₀.1 : ℤ) ^ n.factorization p₀.1 * Algebra.norm ℤ (rest z) =
              (p₀.1 : ℤ) ^ n.factorization p₀.1 * (n / p₀.1 ^ n.factorization p₀.1 : ℕ) := by
            conv_lhs => rw [← hNpf p₀ (Nat.lt_succ_iff.mp (z.2 p₀).isLt), ← map_mul,
              show pFactor p₀ (z.2 p₀) * rest z = evalRaw z from by
                rw [hsplit z]; dsimp [pFactor]; ring, mem_normSolutionsFinset.mp (heval_mem z)]
            exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self n p₀.1).symm
          rw [← (hπ p₀).2.1, ← mul_left_cancel₀ (pow_ne_zero _
            (by exact_mod_cast (hp_prime p₀).ne_zero)) hn_eq]
          exact map_dvd (Algebra.norm ℤ) hd
      exact Fin.ext (eq_of_conj_pair_mul_eq (hπ p₀).1 (hπ p₀).2.2.1 (hnd x) (hnd y)
        (by rw [← hsplit x, ← hsplit y, heq]))
    have htail0 : imagSqrt a ^ n.factorization a * (∏ p ∈ S.attach, pFactor p (y.2 p)) *
        rProd ≠ 0 := fun h0 ↦ hn0 <| by
      have hm := mem_normSolutionsFinset.mp (heval_mem y)
      rw [show evalRaw y = 0 by dsimp [evalRaw]; linear_combination (sgn y.1 : RingInt a) * h0,
        Algebra.norm_zero] at hm; exact_mod_cast hm.symm
    have heps : sgn x.1 = sgn y.1 := Int.cast_injective <| mul_right_cancel₀ htail0 <| by
      dsimp [evalRaw] at heq; rw [hα] at heq; linear_combination (norm := ring) heq
    exact Prod.ext (by cases hx : x.1 <;> cases hy : y.1 <;> simp_all [sgn]) hα
  have hcard_idx : Fintype.card Idx = (normSolutionsFinset n a).card := by
    rw [← ncard_normSolutions_eq_card, ncard_normSolutions_eq_two_mul_of_even_inert ha ha11 hn0
      hinert, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi]
    simp only [Fintype.card_fin]; rw [Finset.prod_coe_sort S (fun p ↦ n.factorization p + 1)]
  let eIdx : Idx ≃ normSolutions n a := (Equiv.ofBijective evalMap
    ((Fintype.bijective_iff_injective_and_card evalMap).mpr ⟨heval_inj, by rw [hcard_idx,
      Fintype.card_coe]⟩)).trans (Equiv.subtypeEquivRight fun _ ↦ by simp)
  have hmod_eval (x : Idx) : (2 : RingInt a) ∣ evalRaw x - 1 ↔
      3 ∣ ∑ q ∈ Qattach, (n.factorization q.1 + (x.2 q : ℕ)) := by
    rw [← modTwoMk_eq_one_iff, ← modTwoMk_imagHalfGen_pow_eq_one_iff ha ha11]
    have hx1 : modTwoMk a (sgn x.1 : RingInt a) = 1 := by
      cases x.1 <;> [exact (modTwoMk_eq_one_iff _).mpr ⟨-1, by simp [sgn]; ring⟩; simp [sgn]]
    have hmsq : modTwoMk a (imagSqrt a) = 1 := (modTwoMk_eq_one_iff _).mpr
      ⟨imagHalfGen a ha4, by rw [← one_add_two_mul_imagHalfGen a ha4]; ring⟩
    have hmr : modTwoMk a rProd = 1 := (map_prod _ _ _).trans <| Finset.prod_eq_one fun r _ ↦ by
      obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp r.2).1)
      rw [map_pow, (modTwoMk_eq_one_iff _).mpr ⟨k, by push_cast [hk]; ring⟩, one_pow]
    have hp1 : ∏ p ∈ Pattach, modTwoMk a (pFactor p (x.2 p)) = 1 := Finset.prod_eq_one fun p hp ↦
      by have hrp := (hπ p).2.2.2.1 (Finset.mem_filter.mp hp).2; dsimp [pFactor]; rw [map_mul,
        map_pow, map_pow, hrp.1, hrp.2, one_pow, one_pow, mul_one]
    have hp2 : ∏ p ∈ Qattach, modTwoMk a (pFactor p (x.2 p)) = ∏ q ∈ Qattach, modTwoMk a
        (imagHalfGen a ha4) ^ (n.factorization q.1 + (x.2 q : ℕ)) :=
      Finset.prod_congr rfl fun q hq ↦ by
        have hnr := (hπ q).2.2.2.2 (Finset.mem_filter.mp hq).2; dsimp [pFactor]
        rw [map_mul, map_pow, map_pow, hnr.1, hnr.2, ← pow_mul, ← pow_add]; congr 1
        have := Nat.lt_succ_iff.mp (x.2 q).isLt; omega
    dsimp [evalRaw]; rw [map_mul, map_mul, map_mul, map_pow, hx1, hmsq, one_pow, hmr,
      one_mul, one_mul, mul_one, map_prod, ← Finset.prod_filter_mul_prod_filter_not
        S.attach (fun p : S ↦ rep p.1), hp1, one_mul, hp2, Finset.prod_pow_eq_pow_sum]
  let e12 := (Equiv.ofInjective (quadFormToNorm n a) (injective_quadFormToNorm n a)).trans
    (Equiv.subtypeEquivRight (mem_range_quadFormToNorm_iff_two_dvd_sub_one_of_odd hsf ha4 hodd))
  let e3 : {z : normSolutions n a | (2 : RingInt a) ∣ z.1 - 1} ≃
      {x : Idx | 3 ∣ ∑ q ∈ Qattach, (n.factorization q.1 + (x.2 q : ℕ))} :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨eIdx.symm z, (hmod_eval _).mp
        (by change (2 : RingInt a) ∣ (eIdx (eIdx.symm z)).1 - 1; rwa [eIdx.apply_symm_apply])⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨eIdx x, (hmod_eval x).mpr hx⟩
      left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (eIdx.apply_symm_apply z)
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (eIdx.symm_apply_apply x) }
  let e4 : {x : Idx | 3 ∣ ∑ q ∈ Qattach, (n.factorization q.1 + (x.2 q : ℕ))} ≃
      Bool × (Π p : Pattach, Fin (n.factorization p.1.1 + 1)) ×
        ↥(modThreeBoxFinset (fun q : Qattach ↦ n.factorization q.1.1)) :=
    { toFun := fun ⟨⟨ε, α⟩, h3⟩ ↦ (ε, fun p ↦ α p.1, ⟨fun q ↦ (α q.1 : ℕ),
        mem_modThreeBoxFinset.mpr ⟨fun q ↦ Nat.lt_succ_iff.mp (α q.1).isLt, by
          dsimp; rwa [Finset.sum_attach Qattach (fun q ↦ n.factorization q.1 + (α q : ℕ))]⟩⟩)
      invFun := fun ⟨ε, α, ⟨b, hb⟩⟩ ↦ ⟨(ε, fun p ↦ if hp : rep p.1 then α ⟨p,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hp⟩⟩ else ⟨b ⟨p,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hp⟩⟩, Nat.lt_succ_of_le
          ((mem_modThreeBoxFinset.mp hb).1 _)⟩), by
        change 3 ∣ _; dsimp only; rw [← Finset.sum_coe_sort Qattach]
        convert (mem_modThreeBoxFinset.mp hb).2 using 2; rename_i q _
        rw [dite_eq_right (Finset.mem_filter.mp q.2).2]⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext <| Prod.ext rfl <| funext fun _ ↦ by
        dsimp; split_ifs <;> rfl
      right_inv := fun ⟨_, _, ⟨_, _⟩⟩ ↦ Prod.ext rfl <| Prod.ext (funext fun p ↦ Fin.ext <|
        by dsimp; rw [dite_eq_left (Finset.mem_filter.mp p.2).2]) (Subtype.ext <| funext fun q
        ↦ by dsimp; rw [dite_eq_right (Finset.mem_filter.mp q.2).2]) }
  have hX_card : (quadFormSolutions n a).ncard = 2 * (∏ p ∈ Pattach, (n.factorization p.1 + 1)) *
      (modThreeBoxFinset (fun q : Qattach ↦ n.factorization q.1.1)).card := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr (e12.trans (e3.trans e4)), Nat.card_prod,
      Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_eq_fintype_card,
      Fintype.card_pi, Nat.card_eq_fintype_card, Fintype.card_coe]
    simp only [Fintype.card_fin, mul_assoc]
    rw [Finset.prod_coe_sort Pattach (fun p ↦ n.factorization p.1 + 1)]
  have hQ_eq : ∏ q ∈ Qattach, (n.factorization q.1 + 1) =
      ArithmeticFunction.sigma 0 (nonRepresentableQRPart n a) := by
    rw [sigma_zero_nonRepresentableQRPart, ← Finset.filter_filter]
    exact Finset.prod_bij (fun q _ ↦ q.1) (fun q hq ↦ Finset.mem_filter.mpr
      ⟨q.2, (Finset.mem_filter.mp hq).2⟩) (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦
      ⟨⟨x, (Finset.mem_filter.mp hx).1⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩) fun _ _ ↦ rfl
  have hY_card : (normSolutions n a).ncard = 2 * (∏ p ∈ Pattach, (n.factorization p.1 + 1)) *
      ArithmeticFunction.sigma 0 (nonRepresentableQRPart n a) := by
    rw [ncard_normSolutions_eq_two_mul_of_even_inert ha ha11 hn0 hinert, ← hQ_eq, mul_assoc,
      ← Finset.prod_attach S (fun p ↦ n.factorization p + 1),
      ← Finset.prod_filter_mul_prod_filter_not S.attach (fun p : S ↦ rep p.1)]
  rw [hX_card, hY_card, ← hQ_eq]; push_cast
  rw [card_modThreeBoxFinset_subtype_rat Qattach (fun q ↦ n.factorization q.1)]
  have hQ0 : (∏ q ∈ Qattach, ((n.factorization q.1 : ℚ) + 1)) ≠ 0 :=
    (Finset.prod_pos fun _ _ ↦ by positivity).ne'; field_simp

end Theorem36

/-! ### Part 4: Example 3.7 ($a = 11$, $n = 437805$) and erratum verification -/
section Example37

private lemma small_ne_sq_add_eleven_mul_sq {q : ℤ} (hq : q = 3 ∨ q = 23) (x y : ℤ) :
    q ≠ x ^ 2 + 11 * y ^ 2 := fun h ↦ by
  rcases hq with rfl | rfl <;>
    · have ⟨_, _⟩ : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith [sq_nonneg x]
      have ⟨_, _⟩ : -5 ≤ x ∧ x ≤ 5 := by constructor <;> nlinarith [sq_nonneg y]
      interval_cases y <;> interval_cases x <;> omega
private lemma factorization_437805_eq : (437805 : ℕ).factorization =
    4 • Finsupp.single 3 1 + Finsupp.single 5 1 + Finsupp.single 23 1 + Finsupp.single 47 1 := by
  rw [show (437805 : ℕ) = 3 ^ 4 * 5 * 23 * 47 by norm_num, Nat.factorization_mul (by norm_num)
    (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul
    (by norm_num) (by norm_num), Nat.factorization_pow, (by decide : Nat.Prime 3).factorization,
    (by decide : Nat.Prime 5).factorization, (by decide : Nat.Prime 23).factorization,
    (by decide : Nat.Prime 47).factorization]
private lemma primeFactors_437805 : (437805 : ℕ).primeFactors = {3, 5, 23, 47} := by
  rw [← Nat.support_factorization, factorization_437805_eq]; ext q
  simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> omega
private lemma kronecker_437805_prime {p : ℕ} (hp : p ∈ ({3, 5, 23, 47} : Finset ℕ)) :
    TauCeti.kroneckerSym (p : ℤ) ((11 : ℕ) : ℤ) = 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl
  exacts [kroneckerSym_mod_eleven_eq_one 3 5 (by decide) (by decide), kroneckerSym_five_eleven,
    kroneckerSym_mod_eleven_eq_one 23 1 (by decide) (by decide),
    kroneckerSym_mod_eleven_eq_one 47 5 (by decide) (by decide)]

/-- Example 3.7: `nonRepresentableQRPart 437805 11 = 9315` (`3 ^ 4 * 5 * 23`). -/
theorem nonRepresentableQRPart_437805_11 : nonRepresentableQRPart 437805 11 = 9315 := by
  classical
  rw [nonRepresentableQRPart_eq_prod, show ((11 : ℕ) : ℤ) = 11 by rfl, show
    (437805 : ℕ).primeFactors.filter (fun q : ℕ ↦ TauCeti.kroneckerSym (q : ℤ) 11 = 1 ∧
      ¬ (∃ x y : ℤ, (q : ℤ) = x ^ 2 + (11 : ℤ) * y ^ 2)) = {3, 5, 23} from by
    rw [primeFactors_437805]; ext q
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl | rfl, _, h⟩
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), absurd ⟨6, 1, by norm_num⟩ h]
    · rintro (rfl | rfl | rfl) <;> refine ⟨by decide, kronecker_437805_prime (by decide), ?_⟩
      exacts [fun ⟨x, y, h⟩ ↦ small_ne_sq_add_eleven_mul_sq (Or.inl rfl) x y h,
        fun ⟨x, y, h⟩ ↦ five_ne_sq_add_eleven_mul_sq x y h,
        fun ⟨x, y, h⟩ ↦ small_ne_sq_add_eleven_mul_sq (Or.inr rfl) x y h]]
  norm_num [Finset.prod_insert, factorization_437805_eq]

/-- Example 3.7: `ArithmeticFunction.sigma 0 9315 = 20`. -/
theorem sigma_zero_9315 : ArithmeticFunction.sigma 0 9315 = 20 := by
  have h := sigma_zero_prod_prime_pow {3, 5, 23} (by decide) (fun p ↦ if p = 3 then 4 else 1)
  norm_num [Finset.prod_insert] at h; exact h

/-- Example 3.7: `|Y(437805, 11)| = 80`. -/
theorem ncard_normSolutions_437805_11 : (normSolutions 437805 11).ncard = 80 := by
  classical
  have hnc := ncard_normSolutions_eq_two_mul_of_even_inert eleven_mem_heegnerNumbers
    (by decide) (by decide : 437805 ≠ 0) fun r hr hk ↦ by
      rw [primeFactors_437805] at hr; rw [kronecker_437805_prime hr] at hk; norm_num at hk
  rw [primeFactors_437805, Finset.filter_true_of_mem fun _ ↦ kronecker_437805_prime] at hnc
  rw [ncard_normSolutions_eq_card] at hnc ⊢
  norm_num [Finset.prod_insert, factorization_437805_eq] at hnc; exact hnc

/-- Example 3.7: `|X(437805, 11)| = 24`. -/
theorem ncard_quadFormSolutions_437805_11 : (quadFormSolutions 437805 11).ncard = 24 := by
  have h := ncard_quadFormSolutions_of_heegner_ge_eleven_of_odd (n := 437805) (a := 11)
    eleven_mem_heegnerNumbers (by decide) (by decide)
  have hk20 : TauCeti.kroneckerSym 20 3 = -1 := by
    change TauCeti.kroneckerSym 20 (3 : ℕ) = -1
    rw [TauCeti.kroneckerSym_eq_jacobiSym 20 (by decide), jacobiSym.mod_left 20 3,
      show (20 : ℤ) % (3 : ℕ) = 2 by norm_num, jacobiSym.at_two (by decide)]
    decide
  rw [nonRepresentableQRPart_437805_11, sigma_zero_9315, ncard_normSolutions_437805_11,
    show ((20 : ℕ) : ℤ) = 20 by rfl, hk20] at h
  exact Nat.cast_injective (R := ℚ) (by norm_num at h ⊢; linarith)

/-- Explicit erratum disproof for Example 3.7 (`arXiv:2208.02454v1`, line 791): `(78, 609)` is not
a solution to `x ^ 2 + 11 * y ^ 2 = 437805`. -/
theorem not_mem_quadFormSolutions_437805_11_78_609 : (78, 609) ∉ quadFormSolutions 437805 11 := by
  rw [mem_quadFormSolutions]; norm_num

private def binSqrt (n : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k + 1, a => if (a + 2 ^ k) ^ 2 ≤ n then binSqrt n k (a + 2 ^ k) else binSqrt n k a
private lemma binSqrt_eq_of_sq {k a u n : ℕ} (ha : a ≤ u) (hu : u < a + 2 ^ k) (hsq : u ^ 2 = n) :
    binSqrt n k a = u := by
  induction k generalizing a with | zero => rw [binSqrt]; omega | succ k ih =>
    rw [binSqrt]; split_ifs with hle
    · exact ih (by nlinarith) (by rw [pow_succ'] at hu; omega)
    · exact ih ha (Nat.lt_of_not_ge fun hge ↦ hle (hsq ▸ Nat.pow_le_pow_left hge 2))
private def okEvenK (k : ℕ) : Bool :=
  let v := 2 * k; if binSqrt (437805 - 11 * v ^ 2) 10 0 ^ 2 + 11 * v ^ 2 == 437805 then
    v == 78 || v == 114 || v == 126 || v == 166 || v == 182 || v == 198 else true

/-- Exact characterization of all 24 integer solutions in `X(437805, 11)`. -/
theorem quadFormSolutions_437805_11_eq :
    quadFormSolutions 437805 11 =
      {p : ℤ × ℤ |
        (p.1.natAbs = 609 ∧ p.2.natAbs = 78) ∨ (p.1.natAbs = 543 ∧ p.2.natAbs = 114) ∨
        (p.1.natAbs = 513 ∧ p.2.natAbs = 126) ∨ (p.1.natAbs = 367 ∧ p.2.natAbs = 166) ∨
        (p.1.natAbs = 271 ∧ p.2.natAbs = 182) ∨ (p.1.natAbs = 81 ∧ p.2.natAbs = 198)} := by
  ext ⟨x, y⟩; simp only [mem_quadFormSolutions, Set.mem_ofPred_eq]
  refine ⟨fun hxy ↦ ?_, fun h ↦ ?_⟩
  · have hnat : x.natAbs ^ 2 + 11 * y.natAbs ^ 2 = 437805 := by
      rw [← Int.natAbs_sq x, ← Int.natAbs_sq y] at hxy; exact_mod_cast hxy
    have hy2 : 2 * (y.natAbs / 2) = y.natAbs := by
      have := (by decide : ∀ a b : ZMod 4, a ^ 2 + 11 * b ^ 2 = (437805 : ZMod 4) →
        b.val % 2 = 0) x.natAbs y.natAbs
        (by simpa using congrArg (Nat.cast : ℕ → ZMod 4) hnat)
      rw [ZMod.val_natCast] at this; omega
    have hx_eq : binSqrt (437805 - 11 * y.natAbs ^ 2) 10 0 = x.natAbs :=
      binSqrt_eq_of_sq (Nat.zero_le _) (by nlinarith) (by omega)
    have hvalid := List.all_eq_true.mp (by decide : (List.range 100).all okEvenK = true)
      (y.natAbs / 2) (List.mem_range.mpr (Nat.div_lt_of_lt_mul (by by_contra h; nlinarith)))
    dsimp [okEvenK] at hvalid; rw [hy2, hx_eq, hnat, beq_self_eq_true] at hvalid
    simp only [ite_true, Bool.or_eq_true, beq_iff_eq, or_assoc] at hvalid
    rcases hvalid with hv | hv | hv | hv | hv | hv <;> rw [← hx_eq, hv] <;> decide
  · rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      · rw [← Int.natAbs_sq x, ← Int.natAbs_sq y, hx, hy]; norm_num

end Example37

end Papers.arxiv_2208_02454
