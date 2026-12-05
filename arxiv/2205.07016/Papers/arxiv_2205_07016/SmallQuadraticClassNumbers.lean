module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Prakash, "A note on class number of
   certain real cyclotomic field", arXiv:2205.07016 (v1), https://arxiv.org/abs/2205.07016.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.NumberField.IntegralSqrt
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import Papers.arxiv_2205_07016.CyclotomicClassNumberTools
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.NumberTheory.NumberField.ClassNumber.Minkowski
import TauCeti.NumberTheory.NumberField.ClassNumber.SmallDiscriminant
import TauCeti.NumberTheory.NumberField.Quadratic.PrimeDecomposition
import TauCeti.RingTheory.ClassGroup.Basic

/-!
# Small Real Quadratic Class Numbers and Legendre Symbol Witness

This module formalizes in Lean with standard Lean axioms the concrete real quadratic class
number computations and Legendre symbol counterexample for Om Prakash, *"A note on the class number
of certain real cyclotomic fields"* (`arXiv:2205.07016v1`):

- `legendreSym_five_three_eq_neg_one`: `(3 / 5) = -1` for `p = 5 ≡ 1 (mod 4)` and
  `d = 3 ≡ 3 (mod 4)`.
- `classNumber_quadraticAlgebra_three`: `h(ℚ(√3)) = 1` via the discriminant bound `Δ = 12 ≤ 15`.
- `classNumber_quadraticAlgebra_seven`: `h(ℚ(√7)) = 1` via Minkowski's bound (`< 3`) and
  `(3 + √7)(3 - √7) = 2`.
- `not_isPrincipal_span_two_integralSqrt_fifteen_sub_one`: non-principality of `(2, √15 - 1)` in
  `𝓞 ℚ(√15)` via `x² - 15y² = ±2` reduced modulo `5`.
- `classNumber_quadraticAlgebra_fifteen`: `h(ℚ(√15)) = 2` via Minkowski's bound (`< 4`) and
  `𝔭₂ 𝔭₃ = (3 + √15)`.
-/

@[expose] public section

namespace Papers.arxiv_2205_07016

open IsDedekindDomain NumberField QuadraticAlgebra TauCeti
open TauCeti.NumberField
  (isPrincipalIdealRing_of_finrank_eq_two_of_nrComplexPlaces_eq_zero_of_natAbs_discr_le_fifteen)
open scoped NumberField nonZeroDivisors

/-! ### 1. Legendre Symbol Counterexample -/

/-- The Legendre symbol `(3 / 5)` equals `-1`. -/
theorem legendreSym_five_three_eq_neg_one : @legendreSym 5 ⟨Nat.prime_five⟩ 3 = -1 := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hne : ((3 : ℤ) : ZMod 5) ≠ 0 := by decide
  have hpow := legendreSym.eq_pow 5 3
  rcases legendreSym.eq_one_or_neg_one 5 hne with h1 | h1
  · exfalso
    rw [h1] at hpow
    have hpow' : (1 : ZMod 5) = (3 : ZMod 5) ^ (5 / 2) := by simpa using hpow
    exact absurd hpow' (by decide)
  · exact h1

/-! ### 2. Nonsquareness and Squarefreeness Helpers (`d = 3, 7, 15`) -/

/-- No integer `d ≡ 3 (mod 4)` is a square in `ℤ`. -/
theorem not_isSquare_of_emod_four_eq_three {d : ℤ} (hd : d % 4 = 3) : ¬ IsSquare d := by
  rintro ⟨k, rfl⟩
  have h0 : (k * k) % 4 = 0 ∨ (k * k) % 4 = 1 := by
    have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hk with h | h | h | h <;> simp [Int.mul_emod, h]
  omega

/-- Scoped nonsquareness witness for `(3 : ℚ)` used in `QuadraticAlgebra ℚ 3 0`. -/
scoped instance instFactNotIsSquareRatThree : Fact (¬ IsSquare (3 : ℚ)) :=
  ⟨by
    have h := (Rat.isSquare_intCast_iff (z := 3)).not.mpr
      (not_isSquare_of_emod_four_eq_three (d := 3) (by decide))
    simpa using h⟩

/-- Scoped nonsquareness witness for `(7 : ℚ)` used in `QuadraticAlgebra ℚ 7 0`. -/
scoped instance instFactNotIsSquareRatSeven : Fact (¬ IsSquare (7 : ℚ)) :=
  ⟨by
    have h := (Rat.isSquare_intCast_iff (z := 7)).not.mpr
      (not_isSquare_of_emod_four_eq_three (d := 7) (by decide))
    simpa using h⟩

/-- Scoped nonsquareness witness for `(15 : ℚ)` used in `QuadraticAlgebra ℚ 15 0`. -/
scoped instance instFactNotIsSquareRatFifteen : Fact (¬ IsSquare (15 : ℚ)) :=
  ⟨by
    have h := (Rat.isSquare_intCast_iff (z := 15)).not.mpr
      (not_isSquare_of_emod_four_eq_three (d := 15) (by decide))
    simpa using h⟩

/-- `3 : ℤ` is squarefree. -/
theorem squarefree_int_three : Squarefree (3 : ℤ) :=
  (Int.squarefree_natAbs (n := 3)).mp Nat.prime_three.squarefree

/-- `7 : ℤ` is squarefree. -/
theorem squarefree_int_seven : Squarefree (7 : ℤ) :=
  (Int.squarefree_natAbs (n := 7)).mp (by decide : Nat.Prime 7).squarefree

/-- `15 : ℤ` is squarefree. -/
theorem squarefree_int_fifteen : Squarefree (15 : ℤ) := by
  rw [← Int.squarefree_natAbs]
  have h15 : (15 : ℤ).natAbs = 3 * 5 := by decide
  rw [h15]
  exact (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr
    ⟨Nat.prime_three.squarefree, Nat.prime_five.squarefree⟩

/-! ### 3. Real Quadratic Class Numbers (`d = 3, 7, 15`) -/

/-- The class number of `ℚ(√3)` is `1`. -/
theorem classNumber_quadraticAlgebra_three :
    NumberField.classNumber (QuadraticAlgebra ℚ 3 0) = 1 := by
  let _ : Fact (¬ IsSquare (3 : ℤ)) := ⟨not_isSquare_of_emod_four_eq_three (by decide)⟩
  change NumberField.classNumber (QuadraticAlgebra ℚ ((3 : ℤ) : ℚ) 0) = 1
  have hpid : IsPrincipalIdealRing (𝓞 (QuadraticAlgebra ℚ ((3 : ℤ) : ℚ) 0)) := by
    refine
      isPrincipalIdealRing_of_finrank_eq_two_of_nrComplexPlaces_eq_zero_of_natAbs_discr_le_fifteen
        (QuadraticAlgebra.finrank_eq_two _ _)
        (nrComplexPlaces_quadraticAlgebra_of_nonneg (by decide)) ?_
    rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one squarefree_int_three (by decide)]
    decide
  exact NumberField.classNumber_eq_one_iff.mpr hpid

/-- The class number of `ℚ(√7)` is `1`. -/
theorem classNumber_quadraticAlgebra_seven :
    NumberField.classNumber (QuadraticAlgebra ℚ 7 0) = 1 := by
  let _ : Fact (¬ IsSquare (7 : ℤ)) := ⟨not_isSquare_of_emod_four_eq_three (by decide)⟩
  change NumberField.classNumber (QuadraticAlgebra ℚ ((7 : ℤ) : ℚ) 0) = 1
  let K7 := QuadraticAlgebra ℚ ((7 : ℤ) : ℚ) 0
  have hfin : Module.finrank ℚ K7 = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hrc : NumberField.InfinitePlace.nrComplexPlaces K7 = 0 :=
    nrComplexPlaces_quadraticAlgebra_of_nonneg (by decide)
  have hdisc : NumberField.discr K7 = 28 := by
    rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one squarefree_int_seven (by decide)]
    norm_num
  have hB : (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K7 *
      ((Nat.factorial (Module.finrank ℚ K7) : ℝ) /
        (Module.finrank ℚ K7) ^ (Module.finrank ℚ K7) *
        Real.sqrt |NumberField.discr K7|) ≤ 11 / 4 := by
    rw [hfin, hrc, hdisc]
    have hsq : Real.sqrt |(28 : ℤ)| ≤ 11 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    norm_num [Nat.factorial]
    linarith
  refine classNumber_eq_one_of_forall_norm_le (L := K7) hB fun v hvb ↦ ?_
  have hvn : Ideal.absNorm v.asIdeal ≤ 2 := by
    have hvb' : (Ideal.absNorm v.asIdeal : ℝ) < 3 := lt_of_le_of_lt hvb (by norm_num)
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hvb')
  obtain ⟨hp_prime, -, -, -, hle, hmem⟩ := prime_under_int_spec v
  have hp2 : Ideal.absNorm (v.asIdeal.under ℤ) = 2 := by
    have := hp_prime.two_le
    omega
  rw [hp2] at hmem
  let θ : 𝓞 K7 := integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := 7))
  let 𝔭₂ : Ideal (𝓞 K7) := Ideal.span {2, θ - 1}
  have h𝔭₂_max : 𝔭₂.IsMaximal := by
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact QuadraticAlgebra.isMaximal_span_natCast_integralSqrt_sub
      (d := 7) (p := 2) (r := 1) squarefree_int_seven (by decide) (by norm_num)
  have h𝔭₂_sq : 𝔭₂ ^ 2 = Ideal.span {2} :=
    QuadraticAlgebra.span_two_integralSqrt_sub_one_sq_eq_span_two (d := 7) (by decide)
  have hle_v : 𝔭₂ ≤ v.asIdeal := by
    intro y hy
    refine v.isPrime.mem_of_pow_mem 2 ?_
    have hy2 : y ^ 2 ∈ Ideal.span {(2 : 𝓞 K7)} := by
      rw [← h𝔭₂_sq]
      exact Ideal.pow_mem_pow hy 2
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem) hy2
  have heq_v : 𝔭₂ = v.asIdeal := h𝔭₂_max.eq_of_le v.isPrime.ne_top hle_v
  have hθsq : θ ^ 2 = 7 := NumberField.gen_sq (QuadraticAlgebra.minpoly_integralSqrt_omega (d := 7))
  have hspan : 𝔭₂ = Ideal.span {3 + θ} := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · change (2 : 𝓞 K7) ∈ Ideal.span {3 + θ}
        rw [Ideal.mem_span_singleton]
        refine ⟨3 - θ, ?_⟩
        linear_combination hθsq
      · change θ - 1 ∈ Ideal.span {3 + θ}
        rw [Ideal.mem_span_singleton]
        refine ⟨2 * θ - 5, ?_⟩
        linear_combination (-2) * hθsq
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have h2m : (2 : 𝓞 K7) ∈ 𝔭₂ := Ideal.subset_span (by simp)
      have h1m : θ - 1 ∈ 𝔭₂ := Ideal.subset_span (by simp)
      have hadd : 2 * (2 : 𝓞 K7) + (θ - 1) ∈ 𝔭₂ := add_mem (Ideal.mul_mem_left 𝔭₂ 2 h2m) h1m
      simpa [show (2 : 𝓞 K7) * 2 + (θ - 1) = 3 + θ by ring] using hadd
  rw [HeightOneSpectrum.classGroupMk_eq_mk0, ClassGroup.mk0_eq_one_iff]
  exact ⟨⟨3 + θ, by rw [← heq_v, hspan]⟩⟩

/-- The prime ideal `(2, √15 - 1)` in `𝓞 ℚ(√15)` is not principal, because `x² - 15y² = ±2` has
no integer solutions (seen modulo `5`). -/
theorem not_isPrincipal_span_two_integralSqrt_fifteen_sub_one :
    ¬ (Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ 15 0)),
      integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := 15)) - 1}).IsPrincipal := by
  let _ : Fact (¬ IsSquare (15 : ℤ)) := ⟨not_isSquare_of_emod_four_eq_three (by decide)⟩
  rintro ⟨α, hα⟩
  rw [Ideal.submodule_span_eq] at hα
  let e := QuadraticAlgebra.ringOfIntegersEquiv squarefree_int_fifteen (by decide)
  let z : QuadraticAlgebra ℤ 15 0 := e α
  have hz_span : Ideal.span {(2 : QuadraticAlgebra ℤ 15 0), ω - 1} = Ideal.span {z} := by
    have hmap := congrArg (Ideal.map e) hα
    rw [Ideal.map_span, Set.image_pair, map_ofNat, map_sub, map_one,
      ← QuadraticAlgebra.ringOfIntegersEquiv_symm_omega squarefree_int_fifteen (by decide),
      AlgEquiv.apply_symm_apply, Ideal.map_span, Set.image_singleton] at hmap
    exact hmap
  have hmax : (Ideal.span {(2 : QuadraticAlgebra ℤ 15 0), ω - 1}).IsMaximal := by
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simpa using QuadraticAlgebra.isMaximal_span_natCast_omega_sub
      (p := 2) (a := 15) (b := 0) (r := 1) (by norm_num)
  have hdvd : ∀ w ∈ Ideal.span {(2 : QuadraticAlgebra ℤ 15 0), ω - 1}, z.norm ∣ w.norm := by
    intro w hw
    rw [hz_span, Ideal.mem_span_singleton] at hw
    exact map_dvd QuadraticAlgebra.norm hw
  have h2 : z.norm ∣ 4 := by
    have h := hdvd 2 (Ideal.subset_span (by simp))
    simpa [QuadraticAlgebra.norm_def] using h
  have hω : z.norm ∣ -14 := by
    have h := hdvd (ω - 1) (Ideal.subset_span (by simp))
    simpa [QuadraticAlgebra.norm_def] using h
  have hdiv2 : z.norm ∣ 2 := by
    have hsub := dvd_sub (dvd_mul_of_dvd_right h2 4) (dvd_neg.mpr hω)
    simpa using hsub
  have hnorm_eq : z.norm = z.re ^ 2 - 15 * z.im ^ 2 := by
    simp [QuadraticAlgebra.norm_def, sq]
    ring
  have hne_one : z.norm ≠ 1 := by
    intro h1
    have hmul : z * star z = 1 := by
      ext <;> simp [QuadraticAlgebra.norm_def] at h1 ⊢ <;> linarith
    have hzu : IsUnit z := isUnit_iff_exists_inv.mpr ⟨star z, hmul⟩
    apply hmax.ne_top
    rw [hz_span, Ideal.span_singleton_eq_top]
    exact hzu
  have hne_neg_one : z.norm ≠ -1 := by
    intro h1
    have hmul : z * (-star z) = 1 := by
      ext <;> simp [QuadraticAlgebra.norm_def] at h1 ⊢ <;> linarith
    have hzu : IsUnit z := isUnit_iff_exists_inv.mpr ⟨-star z, hmul⟩
    apply hmax.ne_top
    rw [hz_span, Ideal.span_singleton_eq_top]
    exact hzu
  have hpm2 : z.norm = 2 ∨ z.norm = -2 := by
    rcases hdiv2 with ⟨k, hk⟩
    have hk_ne : k ≠ 0 := by rintro rfl; simp at hk
    have hzn_ne : z.norm ≠ 0 := by rintro h; rw [h, zero_mul] at hk; omega
    have hle : z.norm.natAbs ≤ 2 := Nat.le_of_dvd (by decide) ⟨k.natAbs, by
      have := congrArg Int.natAbs hk
      simpa [Int.natAbs_mul] using this⟩
    have : z.norm = 1 ∨ z.norm = -1 ∨ z.norm = 2 ∨ z.norm = -2 := by omega
    rcases this with h | h | h | h
    · exact absurd h hne_one
    · exact absurd h hne_neg_one
    · exact .inl h
    · exact .inr h
  rw [hnorm_eq] at hpm2
  have hmod5 : (z.re : ZMod 5) ^ 2 = 2 ∨ (z.re : ZMod 5) ^ 2 = -2 := by
    rcases hpm2 with h | h
    · left
      have := congrArg (Int.cast (R := ZMod 5)) h
      push_cast at this
      have h15 : (15 : ZMod 5) = 0 := by decide
      rw [h15, zero_mul, sub_zero] at this
      exact this
    · right
      have := congrArg (Int.cast (R := ZMod 5)) h
      push_cast at this
      have h15 : (15 : ZMod 5) = 0 := by decide
      rw [h15, zero_mul, sub_zero] at this
      exact this
  have h5 : ∀ r : ZMod 5, r ^ 2 ≠ 2 ∧ r ^ 2 ≠ -2 := by decide
  rcases hmod5 with h | h
  · exact (h5 (z.re : ZMod 5)).1 h
  · exact (h5 (z.re : ZMod 5)).2 h

/-- The class number of `ℚ(√15)` is `2`. -/
theorem classNumber_quadraticAlgebra_fifteen :
    NumberField.classNumber (QuadraticAlgebra ℚ 15 0) = 2 := by
  let _ : Fact (¬ IsSquare (15 : ℤ)) := ⟨not_isSquare_of_emod_four_eq_three (by decide)⟩
  change NumberField.classNumber (QuadraticAlgebra ℚ ((15 : ℤ) : ℚ) 0) = 2
  let K15 := QuadraticAlgebra ℚ ((15 : ℤ) : ℚ) 0
  have hfin : Module.finrank ℚ K15 = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hrc : NumberField.InfinitePlace.nrComplexPlaces K15 = 0 :=
    nrComplexPlaces_quadraticAlgebra_of_nonneg (by decide)
  have hdisc : NumberField.discr K15 = 60 := by
    rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one squarefree_int_fifteen (by decide)]
    norm_num
  have hB : (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K15 *
      ((Nat.factorial (Module.finrank ℚ K15) : ℝ) /
        (Module.finrank ℚ K15) ^ (Module.finrank ℚ K15) *
        Real.sqrt |NumberField.discr K15|) ≤ 39 / 10 := by
    rw [hfin, hrc, hdisc]
    have hsq : Real.sqrt |(60 : ℤ)| ≤ 39 / 5 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    norm_num [Nat.factorial]
    linarith
  let θ : 𝓞 K15 := integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := 15))
  let 𝔭₂ : Ideal (𝓞 K15) := Ideal.span {2, θ - 1}
  let 𝔭₃ : Ideal (𝓞 K15) := Ideal.span {3, θ}
  have h𝔭₂_max : 𝔭₂.IsMaximal := by
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact QuadraticAlgebra.isMaximal_span_natCast_integralSqrt_sub
      (d := 15) (p := 2) (r := 1) squarefree_int_fifteen (by decide) (by norm_num)
  have h𝔭₃_max : 𝔭₃.IsMaximal := by
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h := QuadraticAlgebra.isMaximal_span_natCast_integralSqrt_sub
      (d := 15) (p := 3) (r := 0) squarefree_int_fifteen (by decide) (by norm_num)
    simpa [𝔭₃, θ, K15] using h
  have h𝔭₂_sq : 𝔭₂ ^ 2 = Ideal.span {2} :=
    QuadraticAlgebra.span_two_integralSqrt_sub_one_sq_eq_span_two (d := 15) (by decide)
  have h𝔭₃_sq : 𝔭₃ ^ 2 = Ideal.span {3} := by
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h := (QuadraticAlgebra.span_natCast_integralSqrt_sub_sq_eq_iff
      (d := 15) (p := 3) (r := 0) squarefree_int_fifteen (by decide) (by norm_num)).mpr
      (by rw [hdisc]; decide)
    simpa [𝔭₃, θ, K15] using h
  have h𝔭₂_ne : 𝔭₂ ≠ ⊥ := by
    rintro h
    rw [h, sq, Ideal.bot_mul, eq_comm, Ideal.span_singleton_eq_bot] at h𝔭₂_sq
    exact two_ne_zero h𝔭₂_sq
  have h𝔭₃_ne : 𝔭₃ ≠ ⊥ := by
    rintro h
    rw [h, sq, Ideal.bot_mul, eq_comm, Ideal.span_singleton_eq_bot] at h𝔭₃_sq
    exact OfNat.ofNat_ne_zero 3 h𝔭₃_sq
  have hθsq : θ ^ 2 = 15 :=
    NumberField.gen_sq (QuadraticAlgebra.minpoly_integralSqrt_omega (d := 15))
  have hprod : 𝔭₂ * 𝔭₃ = Ideal.span {θ + 3} := by
    apply le_antisymm
    · rw [Ideal.mul_le]
      intro x hx y hy
      rw [Ideal.mem_span_pair] at hx hy
      rcases hx with ⟨a, b, rfl⟩
      rcases hy with ⟨c, d, rfl⟩
      rw [Ideal.mem_span_singleton]
      refine ⟨a * c * (θ - 3) + a * d * (5 - θ) + b * c * (9 - 2 * θ) + b * d * (3 * θ - 10), ?_⟩
      linear_combination (-a * c + a * d + 2 * b * c - 2 * b * d) * hθsq
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have h2m : (2 : 𝓞 K15) ∈ 𝔭₂ := Ideal.subset_span (by simp)
      have h1m : θ - 1 ∈ 𝔭₂ := Ideal.subset_span (by simp)
      have h3m : (3 : 𝓞 K15) ∈ 𝔭₃ := Ideal.subset_span (by simp)
      have hθm : θ ∈ 𝔭₃ := Ideal.subset_span (by simp)
      have hmem : (θ - 1) * 3 - 2 * θ + 2 * 3 ∈ 𝔭₂ * 𝔭₃ :=
        add_mem (sub_mem (Ideal.mul_mem_mul h1m h3m) (Ideal.mul_mem_mul h2m hθm))
          (Ideal.mul_mem_mul h2m h3m)
      simpa [show (θ - 1) * 3 - 2 * θ + 2 * 3 = θ + 3 by ring] using hmem
  have h𝔭₂_zero : 𝔭₂ ∈ (Ideal (𝓞 K15))⁰ := mem_nonZeroDivisors_of_ne_zero h𝔭₂_ne
  have h𝔭₃_zero : 𝔭₃ ∈ (Ideal (𝓞 K15))⁰ := mem_nonZeroDivisors_of_ne_zero h𝔭₃_ne
  let c₂ := ClassGroup.mk0 ⟨𝔭₂, h𝔭₂_zero⟩
  let c₃ := ClassGroup.mk0 ⟨𝔭₃, h𝔭₃_zero⟩
  have hc₂_sq : c₂ ^ 2 = 1 := by
    rw [← map_pow, ClassGroup.mk0_eq_one_iff, SubmonoidClass.mk_pow]
    exact ⟨⟨2, h𝔭₂_sq⟩⟩
  have hc₂_ne : c₂ ≠ 1 := fun h ↦ by
    have hnp : ¬ (Ideal.span {(2 : 𝓞 K15), θ - 1}).IsPrincipal :=
      not_isPrincipal_span_two_integralSqrt_fifteen_sub_one
    exact hnp ((ClassGroup.mk0_eq_one_iff h𝔭₂_zero).mp h)
  have hc₃_eq : c₃ = c₂ := by
    have hmul1 : c₂ * c₃ = 1 := by
      rw [← map_mul, ClassGroup.mk0_eq_one_iff]
      exact ⟨⟨θ + 3, by simp [hprod]⟩⟩
    calc
      c₃ = 1 * c₃ := (one_mul c₃).symm
      _ = (c₂ * c₂) * c₃ := by rw [← sq, hc₂_sq]
      _ = c₂ * (c₂ * c₃) := mul_assoc c₂ c₂ c₃
      _ = c₂ := by rw [hmul1, mul_one]
  have htop := TauCeti.NumberField.closure_classGroupMk_image_absNorm_le_eq_top K15 hB
  have hgen : Subgroup.closure ({c₂} : Set (ClassGroup (𝓞 K15))) = ⊤ := by
    refine top_unique ?_
    rw [← htop, Subgroup.closure_le]
    rintro _ ⟨v, hvb, rfl⟩
    have hvn : Ideal.absNorm v.asIdeal ≤ 3 := by
      have hvb' : (Ideal.absNorm v.asIdeal : ℝ) < 4 := lt_of_le_of_lt hvb (by norm_num)
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hvb')
    obtain ⟨hp_prime, -, -, -, hle, hmem⟩ := prime_under_int_spec v
    have hp23 : Ideal.absNorm (v.asIdeal.under ℤ) = 2 ∨ Ideal.absNorm (v.asIdeal.under ℤ) = 3 := by
      have := hp_prime.two_le
      omega
    rcases hp23 with hp2 | hp3
    · rw [hp2] at hmem
      have hle_v : 𝔭₂ ≤ v.asIdeal := fun y hy ↦ v.isPrime.mem_of_pow_mem 2 <|
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem) (h𝔭₂_sq ▸ Ideal.pow_mem_pow hy 2)
      have heq : 𝔭₂ = v.asIdeal := h𝔭₂_max.eq_of_le v.isPrime.ne_top hle_v
      have hmk : v.classGroupMk = c₂ := by
        rw [HeightOneSpectrum.classGroupMk_eq_mk0]
        congr 1
        exact Subtype.ext heq.symm
      rw [hmk]
      exact Subgroup.subset_closure (Set.mem_singleton c₂)
    · rw [hp3] at hmem
      have hle_v : 𝔭₃ ≤ v.asIdeal := fun y hy ↦ v.isPrime.mem_of_pow_mem 2 <|
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem) (h𝔭₃_sq ▸ Ideal.pow_mem_pow hy 2)
      have heq : 𝔭₃ = v.asIdeal := h𝔭₃_max.eq_of_le v.isPrime.ne_top hle_v
      have hmk : v.classGroupMk = c₃ := by
        rw [HeightOneSpectrum.classGroupMk_eq_mk0]
        congr 1
        exact Subtype.ext heq.symm
      rw [hmk, hc₃_eq]
      exact Subgroup.subset_closure (Set.mem_singleton c₂)
  rw [NumberField.classNumber, ← Nat.card_eq_fintype_card, ← Subgroup.card_top, ← hgen,
    ← Subgroup.zpowers_eq_closure, Nat.card_zpowers]
  exact orderOf_eq_prime hc₂_sq hc₂_ne

end Papers.arxiv_2205_07016
