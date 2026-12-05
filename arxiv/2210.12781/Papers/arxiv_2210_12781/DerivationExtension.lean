module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhyt Aitzhanova, Ualbai Umirbaev,
   "Automorphisms of affine Veronese surfaces", arXiv:2210.12781,
   https://arxiv.org/abs/2210.12781. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LocallyNilpotent
public import Papers.arxiv_2210_12781.CoordinateRing

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.FinCases
import TauCeti.RingTheory.Derivation.TaylorExp

/-!
# Extension of Derivations from Affine Veronese Surfaces

This module formalizes Section 4 of Bakhyt Aitzhanova and Ualbai Umirbaev,
"Automorphisms of affine Veronese surfaces" (`arXiv:2210.12781`).

## Main declarations

- `Papers.«arxiv-2210.12781».existsUnique_nGradedDerivation_restrict_eq`: every `K`-derivation
  of `veroneseSubalgebra n K` (`n ≥ 2`, `CharZero K`) extends uniquely to an `n`-graded
  `K`-derivation of `K[X_0, X_1]`.
- `Papers.«arxiv-2210.12781».existsUnique_derivation_restrict_eq` and
  `Papers.«arxiv-2210.12781».isNGradedDerivation_of_mapsTo_veroneseSubalgebra`: uniqueness holds
  among all `K`-derivations of `K[X_0, X_1]`, and any `K`-derivation preserving
  `veroneseSubalgebra n K` is automatically `n`-graded.
- `Papers.«arxiv-2210.12781».extendVeroneseDerivation`: the canonical extension operator sending a
  derivation of `veroneseSubalgebra n K` to an `n`-graded derivation of `K[X_0, X_1]`, together
  with `isNGradedDerivation_extendVeroneseDerivation`, `extendVeroneseDerivation_apply_coe`,
  `restrictVeroneseDerivation_extendVeroneseDerivation`, and
  `extendVeroneseDerivation_eq_of_restrict_eq`.
- `Papers.«arxiv-2210.12781».isLocallyNilpotent_extendVeroneseDerivation` and
  `Papers.«arxiv-2210.12781».isLocallyNilpotent_extendVeroneseDerivation_iff`: `D` is locally
  nilpotent on `veroneseSubalgebra n K` if and only if `extendVeroneseDerivation n hn D` is
  locally nilpotent on `K[X_0, X_1]`.

## Source correspondence

- Section 4, Lemma 2 (`\label{l1}`): `existsUnique_nGradedDerivation_restrict_eq`,
  `existsUnique_derivation_restrict_eq`, `extendVeroneseDerivation`.
- Section 4, Lemma 3 (`\label{l2}`): `isLocallyNilpotent_extendVeroneseDerivation`,
  `isLocallyNilpotent_extendVeroneseDerivation_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2210_12781

open MvPolynomial

open scoped Nat

/-! ### Section 4: Extension of derivations from V_n to K[x, y] -/

section DerivationExtension

private noncomputable def veroneseGen (n : ℕ) (K : Type*) [Field K] (i : ℕ) (hi : i ≤ n) :
    veroneseSubalgebra n K :=
  ⟨(X 0 : MvPolynomial (Fin 2) K) ^ (n - i) * X 1 ^ i,
    Algebra.subset_adjoin ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩⟩

private lemma veroneseGen_coe (n : ℕ) (K : Type*) [Field K] (i : ℕ) (hi : i ≤ n) :
    (veroneseGen n K i hi : MvPolynomial (Fin 2) K) =
      (X 0 : MvPolynomial (Fin 2) K) ^ (n - i) * X 1 ^ i :=
  rfl

private lemma veroneseGen_zero_coe (n : ℕ) (K : Type*) [Field K] :
    (veroneseGen n K 0 (Nat.zero_le n) : MvPolynomial (Fin 2) K) =
      (X 0 : MvPolynomial (Fin 2) K) ^ n := by
  simp [veroneseGen]

private lemma veroneseGen_self_coe (n : ℕ) (K : Type*) [Field K] :
    (veroneseGen n K n le_rfl : MvPolynomial (Fin 2) K) =
      (X 1 : MvPolynomial (Fin 2) K) ^ n := by
  simp [veroneseGen]

private lemma veroneseGen_pow_eq (n : ℕ) (K : Type*) [Field K] (i : ℕ) (hi : i ≤ n) :
    veroneseGen n K i hi ^ n =
      veroneseGen n K 0 (Nat.zero_le n) ^ (n - i) * veroneseGen n K n le_rfl ^ i := by
  ext1
  simp only [SubmonoidClass.coe_pow, Subalgebra.coe_mul, veroneseGen_coe,
    Nat.sub_zero, Nat.sub_self]
  ring

private lemma eq_of_apply_veroneseGen_eq {K : Type*} [Field K] (n : ℕ)
    {D₁ D₂ : Derivation K (veroneseSubalgebra n K) (veroneseSubalgebra n K)}
    (h : ∀ (i : ℕ) (hi : i ≤ n), D₁ (veroneseGen n K i hi) = D₂ (veroneseGen n K i hi)) :
    D₁ = D₂ := by
  let E : Subalgebra K (veroneseSubalgebra n K) :=
    { carrier := { x | D₁ x = D₂ x }
      mul_mem' := fun {a b} ha hb ↦ by
        change D₁ (a * b) = D₂ (a * b)
        rw [D₁.leibniz, D₂.leibniz, ha, hb]
      one_mem' := by change D₁ 1 = D₂ 1; rw [D₁.map_one_eq_zero, D₂.map_one_eq_zero]
      add_mem' := fun {a b} ha hb ↦ by
        change D₁ (a + b) = D₂ (a + b)
        rw [map_add, map_add, ha, hb]
      zero_mem' := by change D₁ 0 = D₂ 0; rw [map_zero, map_zero]
      algebraMap_mem' := fun c ↦ by
        change D₁ (algebraMap K _ c) = D₂ (algebraMap K _ c)
        rw [D₁.map_algebraMap, D₂.map_algebraMap] }
  have hle : veroneseSubalgebra n K ≤ E.map (veroneseSubalgebra n K).val := by
    refine Algebra.adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hi : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
    exact ⟨veroneseGen n K i.1 hi, h i.1 hi, rfl⟩
  ext1 x
  obtain ⟨y, hyE, hyx⟩ := hle x.2
  have hy_eq : y = x := Subtype.ext hyx
  rw [← hy_eq]
  exact hyE

private lemma isUnit_mvPolynomial_fin2_iff {K : Type*} [Field K]
    (r : MvPolynomial (Fin 2) K) :
    IsUnit r ↔ ∃ c : K, c ≠ 0 ∧ C c = r := by
  refine ⟨fun hr ↦ ?_, fun ⟨c, hc, hcr⟩ ↦ hcr ▸ RingHom.isUnit_map C hc.isUnit⟩
  obtain ⟨s, hrs⟩ := hr.exists_right_inv
  have hr0 : r ≠ 0 := hr.ne_zero
  have hs0 : s ≠ 0 := right_ne_zero_of_mul_eq_one hrs
  have hdeg : r.totalDegree + s.totalDegree = 0 := by
    rw [← totalDegree_mul_of_isDomain hr0 hs0, hrs, totalDegree_one]
  have hrdeg : r.totalDegree = 0 := Nat.eq_zero_of_add_eq_zero_right hdeg
  have hrc : r = C (r.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hrdeg
  refine ⟨r.coeff 0, ?_, hrc.symm⟩
  intro h0
  rw [h0, map_zero] at hrc
  exact hr0 hrc

private lemma irreducible_X_fin2 {K : Type*} [Field K] (k : Fin 2) :
    Irreducible (X k : MvPolynomial (Fin 2) K) := by
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨c, _, hc⟩ := (isUnit_mvPolynomial_fin2_iff (X k : MvPolynomial (Fin 2) K)).mp hu
    have h1 := congr_arg totalDegree hc
    simp at h1
  · have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ X_ne_zero k)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ X_ne_zero k)
    have hdeg : a.totalDegree + b.totalDegree = 1 := by
      rw [← totalDegree_mul_of_isDomain ha0 hb0, ← hab, totalDegree_X]
    rcases Nat.add_eq_one_iff.mp hdeg with ⟨ha, _⟩ | ⟨_, hb⟩
    · left
      have hac : a = C (a.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp ha
      rw [hac]
      exact RingHom.isUnit_map C
        (Ne.isUnit fun hc0 ↦ by rw [hac, hc0, map_zero] at ha0; exact ha0 rfl)
    · right
      have hbc : b = C (b.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hb
      rw [hbc]
      exact RingHom.isUnit_map C
        (Ne.isUnit fun hc0 ↦ by rw [hbc, hc0, map_zero] at hb0; exact hb0 rfl)

private lemma isRelPrime_X_zero_X_one {K : Type*} [Field K] :
    IsRelPrime (X 0 : MvPolynomial (Fin 2) K) (X 1 : MvPolynomial (Fin 2) K) := by
  refine (irreducible_X_fin2 (K := K) 0).isRelPrime_iff_not_dvd.mpr ?_
  rintro ⟨q, hq⟩
  have hev := congr_arg (eval ![0, 1]) hq
  simp at hev

private lemma derivation_eq_zero_of_veroneseGen {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (hn : 2 ≤ n)
    (Dtilde : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (h0 : Dtilde (X 0 ^ n) = 0) (h1 : Dtilde (X 1 ^ n) = 0) :
    Dtilde = 0 := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hX0 : Dtilde (X 0) = 0 := by
    rw [Dtilde.leibniz_pow, smul_eq_mul, nsmul_eq_mul, ← map_natCast C, ← mul_assoc] at h0
    have hne : C (n : K) * (X 0 : MvPolynomial (Fin 2) K) ^ (n - 1) ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr hn0) (pow_ne_zero _ (X_ne_zero 0))
    exact (mul_eq_zero.mp h0).resolve_left hne
  have hX1 : Dtilde (X 1) = 0 := by
    rw [Dtilde.leibniz_pow, smul_eq_mul, nsmul_eq_mul, ← map_natCast C, ← mul_assoc] at h1
    have hne : C (n : K) * (X 1 : MvPolynomial (Fin 2) K) ^ (n - 1) ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr hn0) (pow_ne_zero _ (X_ne_zero 1))
    exact (mul_eq_zero.mp h1).resolve_left hne
  apply MvPolynomial.derivation_ext
  intro k
  fin_cases k
  · simp [hX0]
  · simp [hX1]

private lemma exists_nGradedDerivation_restrict_eq {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (hn : 2 ≤ n)
    (D : Derivation K (veroneseSubalgebra n K) (veroneseSubalgebra n K)) :
    ∃ (Dtilde : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
      (h : IsNGradedDerivation n Dtilde), restrictVeroneseDerivation n K Dtilde h = D := by
  let R := MvPolynomial (Fin 2) K
  let L := FractionRing R
  let ι : R →+* L := algebraMap R L
  have hι_inj : Function.Injective ι := IsFractionRing.injective R L
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hX0_ne : (X 0 : R) ≠ 0 := X_ne_zero 0
  have hX1_ne : (X 1 : R) ≠ 0 := X_ne_zero 1
  have hden0_ne : ι (C (n : K) * (X 0 : R) ^ (n - 1)) ≠ 0 :=
    (map_ne_zero_iff ι hι_inj).mpr (mul_ne_zero (C_ne_zero.mpr hn0) (pow_ne_zero _ hX0_ne))
  have hden1_ne : ι (C (n : K) * (X 1 : R) ^ (n - 1)) ≠ 0 :=
    (map_ne_zero_iff ι hι_inj).mpr (mul_ne_zero (C_ne_zero.mpr hn0) (pow_ne_zero _ hX1_ne))
  let u : L := ι (D (veroneseGen n K 0 (Nat.zero_le n))).1 / ι (C (n : K) * (X 0 : R) ^ (n - 1))
  let v : L := ι (D (veroneseGen n K n le_rfl)).1 / ι (C (n : K) * (X 1 : R) ^ (n - 1))
  have hu_spec : ι (C (n : K) * (X 0 : R) ^ (n - 1)) * u =
      ι (D (veroneseGen n K 0 (Nat.zero_le n))).1 :=
    mul_div_cancel₀ _ hden0_ne
  have hv_spec : ι (C (n : K) * (X 1 : R) ^ (n - 1)) * v =
      ι (D (veroneseGen n K n le_rfl)).1 :=
    mul_div_cancel₀ _ hden1_ne
  have hgen_formula : ∀ (i : ℕ) (hi : i ≤ n),
      ι (D (veroneseGen n K i hi)).1 =
        ι (C ((n - i : ℕ) : K) * ((X 0 : R) ^ (n - i - 1) * X 1 ^ i)) * u +
          ι (C (i : K) * ((X 0 : R) ^ (n - i) * X 1 ^ (i - 1))) * v := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | hi0
    · simp only [Nat.sub_zero, pow_zero, mul_one, Nat.cast_zero, zero_mul, map_zero, add_zero]
      exact hu_spec.symm
    · rcases eq_or_ne i n with rfl | hin
      · simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_zero, zero_mul, map_zero, zero_add]
        exact hv_spec.symm
      · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
        have hin1 : i ≤ n - 1 := by omega
        have hpow_eq := congr_arg (fun z : veroneseSubalgebra n K ↦ ι (D z).1)
          (veroneseGen_pow_eq n K i hi)
        have hlhs : ι (D (veroneseGen n K i hi ^ n)).1 =
            ι (C (n : K) * ((X 0 : R) ^ (n - i) * X 1 ^ i) ^ (n - 1)) *
              ι (D (veroneseGen n K i hi)).1 := by
          rw [D.leibniz_pow, smul_eq_mul]
          change ι (n • (veroneseGen n K i hi ^ (n - 1) * D (veroneseGen n K i hi)).1) = _
          rw [nsmul_eq_mul, Subalgebra.coe_mul, SubmonoidClass.coe_pow, veroneseGen_coe,
            ← map_natCast C, ← mul_assoc, map_mul]
        have hrhs :
            ι (D (veroneseGen n K 0 (Nat.zero_le n) ^ (n - i) *
              veroneseGen n K n le_rfl ^ i)).1 =
            ι (C (n : K) * ((X 0 : R) ^ (n - i) * X 1 ^ i) ^ (n - 1)) *
              (ι (C ((n - i : ℕ) : K) * ((X 0 : R) ^ (n - i - 1) * X 1 ^ i)) * u +
                ι (C (i : K) * ((X 0 : R) ^ (n - i) * X 1 ^ (i - 1))) * v) := by
          rw [D.leibniz, smul_eq_mul, smul_eq_mul, D.leibniz_pow, D.leibniz_pow,
            smul_eq_mul, smul_eq_mul]
          change ι ((veroneseGen n K 0 (Nat.zero_le n)).1 ^ (n - i) *
              (i • ((veroneseGen n K n le_rfl).1 ^ (i - 1) * (D (veroneseGen n K n le_rfl)).1)) +
            (veroneseGen n K n le_rfl).1 ^ i *
              ((n - i) • ((veroneseGen n K 0 (Nat.zero_le n)).1 ^ (n - i - 1) *
                (D (veroneseGen n K 0 (Nat.zero_le n))).1))) = _
          rw [veroneseGen_zero_coe, veroneseGen_self_coe, nsmul_eq_mul, nsmul_eq_mul,
            ← map_natCast C, ← map_natCast C]
          simp only [map_add, map_mul]
          rw [← hu_spec, ← hv_spec]
          have hC_cast : ∀ m : ℕ, ι (C (m : K)) = (m : L) := fun m ↦ by
            rw [map_natCast C, map_natCast]
          simp only [map_mul, map_pow, hC_cast]
          have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
          have he1 : (n - i) * (n - 1) + (n - i - 1) = n * (n - i - 1) + (n - 1) := by
            set a := n - i - 1
            set b := n - 1
            rw [show n - i = a + 1 by omega, show n = b + 1 by omega]
            ring
          have he2 : i * (n - 1) + i = n * i := by
            calc
              i * (n - 1) + i = i * ((n - 1) + 1) := by ring
              _ = n * i := by rw [← hn1, mul_comm]
          have he3 : (n - i) * (n - 1) + (n - i) = n * (n - i) := by
            calc
              (n - i) * (n - 1) + (n - i) = (n - i) * ((n - 1) + 1) := by ring
              _ = n * (n - i) := by rw [← hn1, mul_comm]
          have he4 : i * (n - 1) + (i - 1) = n * (i - 1) + (n - 1) := by
            set a := i - 1
            set b := n - 1
            rw [show i = a + 1 by omega, show n = b + 1 by omega]
            ring
          have hpow0 : ∀ a b : ℕ, ι (X 0) ^ a * ι (X 0) ^ b = ι (X 0) ^ (a + b) :=
            fun a b ↦ (pow_add _ a b).symm
          have hpow1 : ∀ a b : ℕ, ι (X 1) ^ a * ι (X 1) ^ b = ι (X 1) ^ (a + b) :=
            fun a b ↦ (pow_add _ a b).symm
          have hmul_pow : ∀ a b c : ℕ,
              (ι (X 0) ^ a * ι (X 1) ^ b) ^ c = ι (X 0) ^ (a * c) * ι (X 1) ^ (b * c) :=
            fun a b c ↦ by rw [mul_pow, ← pow_mul, ← pow_mul]
          rw [mul_add, add_comm ((n : L) * (ι (X 0) ^ (n - i) * ι (X 1) ^ i) ^ (n - 1) *
            (((n - i : ℕ) : L) * (ι (X 0) ^ (n - i - 1) * ι (X 1) ^ i) * u))]
          congr 1
          · calc
              (ι (X 0) ^ n) ^ (n - i) *
                  ((i : L) * ((ι (X 1) ^ n) ^ (i - 1) * ((n : L) * ι (X 1) ^ (n - 1) * v)))
                = (n : L) * (i : L) * ι (X 0) ^ (n * (n - i)) *
                    (ι (X 1) ^ (n * (i - 1)) * ι (X 1) ^ (n - 1)) * v := by
                  rw [← pow_mul, ← pow_mul]
                  ring
              _ = (n : L) * (i : L) * ι (X 0) ^ ((n - i) * (n - 1) + (n - i)) *
                    ι (X 1) ^ (i * (n - 1) + (i - 1)) * v := by
                  rw [hpow1, he3, he4]
              _ = (n : L) * (ι (X 0) ^ (n - i) * ι (X 1) ^ i) ^ (n - 1) *
                    ((i : L) * (ι (X 0) ^ (n - i) * ι (X 1) ^ (i - 1)) * v) := by
                  rw [hmul_pow, ← hpow0, ← hpow1]
                  ring
          · calc
              (ι (X 1) ^ n) ^ i *
                  (((n - i : ℕ) : L) * ((ι (X 0) ^ n) ^ (n - i - 1) *
                    ((n : L) * ι (X 0) ^ (n - 1) * u)))
                = (n : L) * ((n - i : ℕ) : L) *
                    (ι (X 0) ^ (n * (n - i - 1)) * ι (X 0) ^ (n - 1)) *
                    ι (X 1) ^ (n * i) * u := by
                  rw [← pow_mul, ← pow_mul]
                  ring
              _ = (n : L) * ((n - i : ℕ) : L) *
                    ι (X 0) ^ ((n - i) * (n - 1) + (n - i - 1)) *
                    ι (X 1) ^ (i * (n - 1) + i) * u := by
                  rw [hpow0, he1, he2]
              _ = (n : L) * (ι (X 0) ^ (n - i) * ι (X 1) ^ i) ^ (n - 1) *
                    (((n - i : ℕ) : L) * (ι (X 0) ^ (n - i - 1) * ι (X 1) ^ i) * u) := by
                  rw [hmul_pow, ← hpow0, ← hpow1]
                  ring
        have hcancel_ne : ι (C (n : K) * ((X 0 : R) ^ (n - i) * X 1 ^ i) ^ (n - 1)) ≠ 0 :=
          (map_ne_zero_iff ι hι_inj).mpr
            (mul_ne_zero (C_ne_zero.mpr hn0) (pow_ne_zero _ (mul_ne_zero
              (pow_ne_zero _ hX0_ne) (pow_ne_zero _ hX1_ne))))
        exact mul_left_cancel₀ hcancel_ne (hlhs.symm.trans (hpow_eq.trans hrhs))
  obtain ⟨f₁, g₁, hfg₁, hu_mk⟩ := IsFractionRing.exists_reduced_fraction R u
  obtain ⟨f₂, g₂, hfg₂, hv_mk⟩ := IsFractionRing.exists_reduced_fraction R v
  have hg₁_ne : (g₁ : R) ≠ 0 := nonZeroDivisors.coe_ne_zero g₁
  have hg₂_ne : (g₂ : R) ≠ 0 := nonZeroDivisors.coe_ne_zero g₂
  have hιg₁_ne : ι (g₁ : R) ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hg₁_ne
  have hιg₂_ne : ι (g₂ : R) ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hg₂_ne
  have hu_div : u = ι f₁ / ι (g₁ : R) := by
    rw [← hu_mk, IsFractionRing.mk'_eq_div]
  have hv_div : v = ι f₂ / ι (g₂ : R) := by
    rw [← hv_mk, IsFractionRing.mk'_eq_div]
  have hg₁_dvd_X0 : (g₁ : R) ∣ (X 0 : R) ^ (n - 1) := by
    have hmul : ι (f₁ * (C (n : K) * (X 0 : R) ^ (n - 1))) =
        ι ((D (veroneseGen n K 0 (Nat.zero_le n))).1 * (g₁ : R)) := by
      rw [RingHom.map_mul ι f₁, RingHom.map_mul ι (D (veroneseGen n K 0 (Nat.zero_le n))).1,
        ← hu_spec, hu_div, mul_assoc, div_mul_cancel₀ _ hιg₁_ne, mul_comm]
    have hmulR : f₁ * (C (n : K) * (X 0 : R) ^ (n - 1)) =
        (D (veroneseGen n K 0 (Nat.zero_le n))).1 * (g₁ : R) :=
      hι_inj hmul
    have hdvd : (g₁ : R) ∣ f₁ * (C (n : K) * (X 0 : R) ^ (n - 1)) :=
      ⟨(D (veroneseGen n K 0 (Nat.zero_le n))).1, by rw [hmulR, mul_comm]⟩
    have hdvd2 : (g₁ : R) ∣ C (n : K) * (X 0 : R) ^ (n - 1) :=
      hfg₁.symm.dvd_of_dvd_mul_left hdvd
    exact (RingHom.isUnit_map C hn0.isUnit).dvd_mul_left.mp hdvd2
  have hg₂_dvd_X1 : (g₂ : R) ∣ (X 1 : R) ^ (n - 1) := by
    have hmul : ι (f₂ * (C (n : K) * (X 1 : R) ^ (n - 1))) =
        ι ((D (veroneseGen n K n le_rfl)).1 * (g₂ : R)) := by
      rw [RingHom.map_mul ι f₂, RingHom.map_mul ι (D (veroneseGen n K n le_rfl)).1,
        ← hv_spec, hv_div, mul_assoc, div_mul_cancel₀ _ hιg₂_ne, mul_comm]
    have hmulR : f₂ * (C (n : K) * (X 1 : R) ^ (n - 1)) =
        (D (veroneseGen n K n le_rfl)).1 * (g₂ : R) :=
      hι_inj hmul
    have hdvd : (g₂ : R) ∣ f₂ * (C (n : K) * (X 1 : R) ^ (n - 1)) :=
      ⟨(D (veroneseGen n K n le_rfl)).1, by rw [hmulR, mul_comm]⟩
    have hdvd2 : (g₂ : R) ∣ C (n : K) * (X 1 : R) ^ (n - 1) :=
      hfg₂.symm.dvd_of_dvd_mul_left hdvd
    exact (RingHom.isUnit_map C hn0.isUnit).dvd_mul_left.mp hdvd2
  have hrel_pow : IsRelPrime ((X 0 : R) ^ (n - 1)) ((X 1 : R) ^ (n - 1)) :=
    IsRelPrime.pow isRelPrime_X_zero_X_one
  have hrel_g : IsRelPrime (g₁ : R) (g₂ : R) :=
    (hrel_pow.of_dvd_left hg₁_dvd_X0).of_dvd_right hg₂_dvd_X1
  have hg₁_dvd_X1 : (g₁ : R) ∣ (X 1 : R) ^ (n - 1) := by
    have hform := hgen_formula (n - 1) (Nat.sub_le n 1)
    rw [hu_div, hv_div] at hform
    have hsub1 : n - (n - 1) = 1 := by omega
    rw [hsub1] at hform
    simp only [Nat.sub_self, pow_zero, map_one, one_mul, Nat.cast_one, pow_one] at hform
    have hmulL : ι ((D (veroneseGen n K (n - 1) (Nat.sub_le n 1))).1 * (g₁ : R) * (g₂ : R)) =
        ι ((X 1 : R) ^ (n - 1) * f₁ * (g₂ : R) +
          C ((n - 1 : ℕ) : K) * (X 0 * (X 1 : R) ^ (n - 1 - 1)) * f₂ * (g₁ : R)) := by
      simp only [map_add, map_mul] at hform ⊢
      rw [hform]
      field_simp
    have hmulR := hι_inj hmulL
    have hdvd_sum : (g₁ : R) ∣ (X 1 : R) ^ (n - 1) * f₁ * (g₂ : R) +
        C ((n - 1 : ℕ) : K) * (X 0 * (X 1 : R) ^ (n - 1 - 1)) * f₂ * (g₁ : R) :=
      ⟨(D (veroneseGen n K (n - 1) (Nat.sub_le n 1))).1 * (g₂ : R), by rw [← hmulR]; ring⟩
    have hdvd_prod : (g₁ : R) ∣ (X 1 : R) ^ (n - 1) * f₁ * (g₂ : R) :=
      (dvd_add_left (dvd_mul_left (g₁ : R) _)).mp hdvd_sum
    exact hfg₁.symm.dvd_of_dvd_mul_right (hrel_g.dvd_of_dvd_mul_right hdvd_prod)
  have hg₂_dvd_X0 : (g₂ : R) ∣ (X 0 : R) ^ (n - 1) := by
    have hform := hgen_formula 1 (by omega)
    rw [hu_div, hv_div] at hform
    simp only [Nat.sub_self, pow_zero, map_one, mul_one, Nat.cast_one, pow_one] at hform
    have hmulL : ι ((D (veroneseGen n K 1 (by omega))).1 * (g₁ : R) * (g₂ : R)) =
        ι (C ((n - 1 : ℕ) : K) * ((X 0 : R) ^ (n - 1 - 1) * X 1) * f₁ * (g₂ : R) +
          (X 0 : R) ^ (n - 1) * f₂ * (g₁ : R)) := by
      simp only [map_add, map_mul, map_one] at hform ⊢
      rw [hform]
      field_simp
    have hmulR := hι_inj hmulL
    have hdvd_sum : (g₂ : R) ∣
        C ((n - 1 : ℕ) : K) * ((X 0 : R) ^ (n - 1 - 1) * X 1) * f₁ * (g₂ : R) +
          (X 0 : R) ^ (n - 1) * f₂ * (g₁ : R) :=
      ⟨(D (veroneseGen n K 1 (by omega))).1 * (g₁ : R), by rw [← hmulR]; ring⟩
    have hdvd_prod : (g₂ : R) ∣ (X 0 : R) ^ (n - 1) * f₂ * (g₁ : R) :=
      (dvd_add_right (dvd_mul_left (g₂ : R) _)).mp hdvd_sum
    exact hfg₂.symm.dvd_of_dvd_mul_right (hrel_g.symm.dvd_of_dvd_mul_right hdvd_prod)
  have hg₁_unit : IsUnit (g₁ : R) := (hrel_pow.of_dvd_left hg₁_dvd_X0).isUnit_of_dvd hg₁_dvd_X1
  have hg₂_unit : IsUnit (g₂ : R) := (hrel_pow.of_dvd_left hg₂_dvd_X0).isUnit_of_dvd hg₂_dvd_X1
  let fx : R := f₁ * ((hg₁_unit.unit⁻¹ : Rˣ) : R)
  let fy : R := f₂ * ((hg₂_unit.unit⁻¹ : Rˣ) : R)
  have hfx_eq : ι fx = u := by
    have hinv : ((hg₁_unit.unit⁻¹ : Rˣ) : R) * (g₁ : R) = 1 := by
      have h := Units.inv_mul hg₁_unit.unit
      rwa [hg₁_unit.unit_spec] at h
    rw [hu_div, map_mul, eq_div_iff hιg₁_ne, mul_assoc,
      ← RingHom.map_mul ι ((hg₁_unit.unit⁻¹ : Rˣ) : R) (g₁ : R), hinv, map_one, mul_one]
  have hfy_eq : ι fy = v := by
    have hinv : ((hg₂_unit.unit⁻¹ : Rˣ) : R) * (g₂ : R) = 1 := by
      have h := Units.inv_mul hg₂_unit.unit
      rwa [hg₂_unit.unit_spec] at h
    rw [hv_div, map_mul, eq_div_iff hιg₂_ne, mul_assoc,
      ← RingHom.map_mul ι ((hg₂_unit.unit⁻¹ : Rˣ) : R) (g₂ : R), hinv, map_one, mul_one]
  have hfx_mem : fx ∈ nGradedPiece n K 1 := by
    have h0_mem : (D (veroneseGen n K 0 (Nat.zero_le n))).1 ∈ nGradedPiece n K 0 :=
      (mem_nGradedPiece_zero_iff_mem_veroneseSubalgebra n K _).mpr
        (D (veroneseGen n K 0 (Nat.zero_le n))).2
    have h0_eq : (D (veroneseGen n K 0 (Nat.zero_le n))).1 =
        C (n : K) * (X 0 : R) ^ (n - 1) * fx := by
      apply hι_inj
      rw [map_mul, hfx_eq, hu_spec]
    rw [h0_eq] at h0_mem
    rw [mem_nGradedPiece_iff]
    intro d hd
    let e : Fin 2 →₀ ℕ := Finsupp.single 0 (n - 1)
    have hed_mem : e + d ∈ (C (n : K) * (X 0 : R) ^ (n - 1) * fx).support := by
      rw [mem_support_iff] at hd ⊢
      have hpow0 : (X 0 : R) ^ (n - 1) = monomial e 1 := by
        rw [X_pow_eq_monomial]
      rw [mul_assoc, hpow0, ← smul_eq_C_mul, coeff_smul, coeff_monomial_mul, one_mul,
        smul_eq_mul]
      exact mul_ne_zero hn0 hd
    have hed_deg : ((e + d).degree : ZMod n) = 0 := h0_mem (e + d) hed_mem
    rw [map_add, Finsupp.degree_single, Nat.cast_add] at hed_deg
    have h1n : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by
      have hn1 : ((n - 1 : ℕ) : ZMod n) + ((1 : ℕ) : ZMod n) = ((n : ℕ) : ZMod n) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
      simpa using hn1
    calc
      (d.degree : ZMod n) = 0 + (d.degree : ZMod n) := (zero_add _).symm
      _ = (((n - 1 : ℕ) : ZMod n) + 1) + (d.degree : ZMod n) := by rw [h1n]
      _ = (((n - 1 : ℕ) : ZMod n) + (d.degree : ZMod n)) + 1 := by ring
      _ = 1 := by rw [hed_deg, zero_add]
  have hfy_mem : fy ∈ nGradedPiece n K 1 := by
    have hn_mem : (D (veroneseGen n K n le_rfl)).1 ∈ nGradedPiece n K 0 :=
      (mem_nGradedPiece_zero_iff_mem_veroneseSubalgebra n K _).mpr
        (D (veroneseGen n K n le_rfl)).2
    have hn_eq : (D (veroneseGen n K n le_rfl)).1 =
        C (n : K) * (X 1 : R) ^ (n - 1) * fy := by
      apply hι_inj
      rw [map_mul, hfy_eq, hv_spec]
    rw [hn_eq] at hn_mem
    rw [mem_nGradedPiece_iff]
    intro d hd
    let e : Fin 2 →₀ ℕ := Finsupp.single 1 (n - 1)
    have hed_mem : e + d ∈ (C (n : K) * (X 1 : R) ^ (n - 1) * fy).support := by
      rw [mem_support_iff] at hd ⊢
      have hpow1 : (X 1 : R) ^ (n - 1) = monomial e 1 := by
        rw [X_pow_eq_monomial]
      rw [mul_assoc, hpow1, ← smul_eq_C_mul, coeff_smul, coeff_monomial_mul, one_mul,
        smul_eq_mul]
      exact mul_ne_zero hn0 hd
    have hed_deg : ((e + d).degree : ZMod n) = 0 := hn_mem (e + d) hed_mem
    rw [map_add, Finsupp.degree_single, Nat.cast_add] at hed_deg
    have h1n : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by
      have hn1 : ((n - 1 : ℕ) : ZMod n) + ((1 : ℕ) : ZMod n) = ((n : ℕ) : ZMod n) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
      simpa using hn1
    calc
      (d.degree : ZMod n) = 0 + (d.degree : ZMod n) := (zero_add _).symm
      _ = (((n - 1 : ℕ) : ZMod n) + 1) + (d.degree : ZMod n) := by rw [h1n]
      _ = (((n - 1 : ℕ) : ZMod n) + (d.degree : ZMod n)) + 1 := by ring
      _ = 1 := by rw [hed_deg, zero_add]
  let Dtilde : Derivation K R R := fx • pderiv 0 + fy • pderiv 1
  have hDtilde : IsNGradedDerivation n Dtilde := by
    rw [isNGradedDerivation_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Dtilde (X 0) = fx := by
        change fx * pderiv 0 (X 0) + fy * pderiv 1 (X 0) = fx
        simp
      rw [h0]
      exact hfx_mem
    · have h1 : Dtilde (X 1) = fy := by
        change fx * pderiv 0 (X 1) + fy * pderiv 1 (X 1) = fy
        simp
      rw [h1]
      exact hfy_mem
  refine ⟨Dtilde, hDtilde, ?_⟩
  apply eq_of_apply_veroneseGen_eq
  intro i hi
  ext1
  rw [restrictVeroneseDerivation_apply_coe, veroneseGen_coe]
  have hDt_gen : Dtilde ((X 0 : R) ^ (n - i) * X 1 ^ i) =
      C ((n - i : ℕ) : K) * ((X 0 : R) ^ (n - i - 1) * X 1 ^ i) * fx +
        C (i : K) * ((X 0 : R) ^ (n - i) * X 1 ^ (i - 1)) * fy := by
    rw [Dtilde.leibniz, smul_eq_mul, smul_eq_mul, Dtilde.leibniz_pow, Dtilde.leibniz_pow,
      smul_eq_mul, smul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, ← map_natCast C, ← map_natCast C]
    have hDt0 : Dtilde (X 0) = fx := by
      change fx * pderiv 0 (X 0) + fy * pderiv 1 (X 0) = fx
      simp
    have hDt1 : Dtilde (X 1) = fy := by
      change fx * pderiv 0 (X 1) + fy * pderiv 1 (X 1) = fy
      simp
    rw [hDt0, hDt1]
    ring
  rw [hDt_gen]
  apply hι_inj
  rw [hgen_formula i hi, ← hfx_eq, ← hfy_eq]
  simp only [map_add, map_mul]

/-- Every `K`-derivation of `veroneseSubalgebra n K` (`n ≥ 2`, `CharZero K`) extends uniquely to
an `n`-graded `K`-derivation of `K[X_0, X_1]`. -/
theorem existsUnique_nGradedDerivation_restrict_eq {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (hn : 2 ≤ n)
    (D : Derivation K (veroneseSubalgebra n K) (veroneseSubalgebra n K)) :
    ∃! Dtilde : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K),
      ∃ h : IsNGradedDerivation n Dtilde, restrictVeroneseDerivation n K Dtilde h = D := by
  obtain ⟨Dtilde₀, hDtilde₀, hres₀⟩ := exists_nGradedDerivation_restrict_eq n hn D
  refine ⟨Dtilde₀, ⟨hDtilde₀, hres₀⟩, ?_⟩
  rintro Dtilde ⟨hDtilde, rfl⟩
  have hsub : Dtilde - Dtilde₀ = 0 := by
    refine derivation_eq_zero_of_veroneseGen n hn (Dtilde - Dtilde₀) ?_ ?_
    · have h0 := congr_arg Subtype.val
        (DFunLike.congr_fun hres₀ (veroneseGen n K 0 (Nat.zero_le n)))
      simp only [sub_apply, restrictVeroneseDerivation_apply_coe,
        veroneseGen_zero_coe] at h0 ⊢
      exact sub_eq_zero.mpr h0.symm
    · have h1 := congr_arg Subtype.val
        (DFunLike.congr_fun hres₀ (veroneseGen n K n le_rfl))
      simp only [sub_apply, restrictVeroneseDerivation_apply_coe,
        veroneseGen_self_coe] at h1 ⊢
      exact sub_eq_zero.mpr h1.symm
  exact sub_eq_zero.mp hsub

/-- Every `K`-derivation of `veroneseSubalgebra n K` (`n ≥ 2`, `CharZero K`) extends uniquely among
all `K`-derivations of `K[X_0, X_1]` (without assuming `n`-gradedness in advance). -/
theorem existsUnique_derivation_restrict_eq {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (hn : 2 ≤ n)
    (D : Derivation K (veroneseSubalgebra n K) (veroneseSubalgebra n K)) :
    ∃! Dtilde : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K),
      ∀ x : veroneseSubalgebra n K, Dtilde x.1 = (D x).1 := by
  obtain ⟨Dtilde₀, hDtilde₀, hres₀⟩ := exists_nGradedDerivation_restrict_eq n hn D
  refine ⟨Dtilde₀, fun x ↦ ?_, fun Dtilde hDtilde ↦ ?_⟩
  · simp [← hres₀]
  · have hsub : Dtilde - Dtilde₀ = 0 := by
      refine derivation_eq_zero_of_veroneseGen n hn (Dtilde - Dtilde₀) ?_ ?_
      · have h0 := hDtilde (veroneseGen n K 0 (Nat.zero_le n))
        have h0' := congr_arg Subtype.val
          (DFunLike.congr_fun hres₀ (veroneseGen n K 0 (Nat.zero_le n)))
        simp only [sub_apply, restrictVeroneseDerivation_apply_coe,
          veroneseGen_zero_coe] at h0 h0' ⊢
        exact sub_eq_zero.mpr (h0.trans h0'.symm)
      · have h1 := hDtilde (veroneseGen n K n le_rfl)
        have h1' := congr_arg Subtype.val
          (DFunLike.congr_fun hres₀ (veroneseGen n K n le_rfl))
        simp only [sub_apply, restrictVeroneseDerivation_apply_coe,
          veroneseGen_self_coe] at h1 h1' ⊢
        exact sub_eq_zero.mpr (h1.trans h1'.symm)
    exact sub_eq_zero.mp hsub

/-- Any `K`-derivation of `K[X_0, X_1]` that maps `veroneseSubalgebra n K` into itself (`n ≥ 2`,
`CharZero K`) is automatically `n`-graded. -/
theorem isNGradedDerivation_of_mapsTo_veroneseSubalgebra {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (hn : 2 ≤ n)
    (Dtilde : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (hmap : ∀ x : veroneseSubalgebra n K, Dtilde x.1 ∈ veroneseSubalgebra n K) :
    IsNGradedDerivation n Dtilde := by
  let D : Derivation K (veroneseSubalgebra n K) (veroneseSubalgebra n K) :=
    { toFun := fun x ↦ ⟨Dtilde x.1, hmap x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add Dtilde x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (Dtilde.map_smul r x.1)
      map_one_eq_zero' := Subtype.ext Dtilde.map_one_eq_zero
      leibniz' := fun x y ↦ Subtype.ext (Dtilde.leibniz x.1 y.1) }
  obtain ⟨Dtilde₀, hDtilde₀, hres₀⟩ := exists_nGradedDerivation_restrict_eq n hn D
  have heq : Dtilde = Dtilde₀ :=
    (existsUnique_derivation_restrict_eq n hn D).unique
      (fun _ ↦ rfl)
      (fun x ↦ by simp [← hres₀])
  rwa [heq]

/-- Any `K`-derivation of `K[X_0, X_1]` agreeing with a `K`-derivation of `veroneseSubalgebra n K`
on `veroneseSubalgebra n K` is automatically `n`-graded. -/
theorem isNGradedDerivation_of_apply_coe_eq {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (hn : 2 ≤ n)
    (D : Derivation K (veroneseSubalgebra n K) (veroneseSubalgebra n K))
    (Dtilde : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (hDtilde : ∀ x : veroneseSubalgebra n K, Dtilde x.1 = (D x).1) :
    IsNGradedDerivation n Dtilde :=
  isNGradedDerivation_of_mapsTo_veroneseSubalgebra n hn Dtilde fun x ↦
    (hDtilde x).symm ▸ (D x).2

/-- The unique `n`-graded `K`-derivation of `K[X_0, X_1]` extending a `K`-derivation of
`veroneseSubalgebra n K` (`n ≥ 2`, `CharZero K`). -/
noncomputable def extendVeroneseDerivation {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (hn : 2 ≤ n)
    (D : Derivation K (veroneseSubalgebra n K) (veroneseSubalgebra n K)) :
    Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  Classical.choose (existsUnique_nGradedDerivation_restrict_eq n hn D).exists

/-- The extended derivation `extendVeroneseDerivation n hn D` is `n`-graded. -/
theorem isNGradedDerivation_extendVeroneseDerivation {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (hn : 2 ≤ n)
    (D : Derivation K (veroneseSubalgebra n K) (veroneseSubalgebra n K)) :
    IsNGradedDerivation n (extendVeroneseDerivation n hn D) :=
  (Classical.choose_spec (existsUnique_nGradedDerivation_restrict_eq n hn D).exists).1

/-- Restricting `extendVeroneseDerivation n hn D` back to `veroneseSubalgebra n K` recovers `D`. -/
@[simp]
theorem restrictVeroneseDerivation_extendVeroneseDerivation {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (hn : 2 ≤ n)
    (D : Derivation K (veroneseSubalgebra n K) (veroneseSubalgebra n K)) :
    restrictVeroneseDerivation n K (extendVeroneseDerivation n hn D)
      (isNGradedDerivation_extendVeroneseDerivation n hn D) = D :=
  (Classical.choose_spec (existsUnique_nGradedDerivation_restrict_eq n hn D).exists).2

/-- On elements of `veroneseSubalgebra n K`, `extendVeroneseDerivation n hn D` agrees with `D`. -/
@[simp]
theorem extendVeroneseDerivation_apply_coe {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (hn : 2 ≤ n)
    (D : Derivation K (veroneseSubalgebra n K) (veroneseSubalgebra n K))
    (x : veroneseSubalgebra n K) :
    extendVeroneseDerivation n hn D x.1 = (D x).1 :=
  congr_arg Subtype.val
    (DFunLike.congr_fun (restrictVeroneseDerivation_extendVeroneseDerivation n hn D) x)

/-- Uniqueness characterization of `extendVeroneseDerivation` via restriction. -/
theorem extendVeroneseDerivation_eq_of_restrict_eq {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (hn : 2 ≤ n)
    (D : Derivation K (veroneseSubalgebra n K) (veroneseSubalgebra n K))
    (Dtilde : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (h : IsNGradedDerivation n Dtilde)
    (hr : restrictVeroneseDerivation n K Dtilde h = D) :
    Dtilde = extendVeroneseDerivation n hn D :=
  (existsUnique_nGradedDerivation_restrict_eq n hn D).unique ⟨h, hr⟩
    ⟨isNGradedDerivation_extendVeroneseDerivation n hn D,
      restrictVeroneseDerivation_extendVeroneseDerivation n hn D⟩

/-- Uniqueness characterization of `extendVeroneseDerivation` via pointwise values on
`veroneseSubalgebra n K`. -/
theorem extendVeroneseDerivation_eq_of_apply_coe_eq {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (hn : 2 ≤ n)
    (D : Derivation K (veroneseSubalgebra n K) (veroneseSubalgebra n K))
    (Dtilde : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (hr : ∀ x : veroneseSubalgebra n K, Dtilde x.1 = (D x).1) :
    Dtilde = extendVeroneseDerivation n hn D :=
  (existsUnique_derivation_restrict_eq n hn D).unique hr
    (extendVeroneseDerivation_apply_coe n hn D)

end DerivationExtension

/-! ### Section 4 (cont.): Preservation of local nilpotency -/

section LocallyNilpotentExtension

private noncomputable def coeffWiseDerivFun {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) (p : Polynomial A) : Polynomial A :=
  ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (D (p.coeff i)) * Polynomial.X ^ i

private lemma coeff_coeffWiseDerivFun {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) (p : Polynomial A) (k : ℕ) :
    (coeffWiseDerivFun D p).coeff k = D (p.coeff k) := by
  unfold coeffWiseDerivFun
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (p.natDegree + 1),
      (Polynomial.C (D (p.coeff i)) * Polynomial.X ^ i).coeff k =
        if i = k then D (p.coeff i) else 0 := by
    intro i _
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : i = k
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hk : k ∈ Finset.range (p.natDegree + 1)
  · simp [hk]
  · have hlt : p.natDegree < k := by
      rw [Finset.mem_range] at hk
      omega
    simp [hk, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

private noncomputable def coeffWiseDeriv {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) : Derivation K (Polynomial A) (Polynomial A) where
  toFun := coeffWiseDerivFun D
  map_add' p q := by
    ext k
    rw [coeff_coeffWiseDerivFun, Polynomial.coeff_add, Polynomial.coeff_add,
      coeff_coeffWiseDerivFun, coeff_coeffWiseDerivFun, map_add]
  map_smul' c p := by
    ext k
    have hsmul : ∀ q : Polynomial A, (c • q).coeff k = c • q.coeff k := fun q ↦ by
      rw [Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, ← Algebra.smul_def]
    rw [RingHom.id_apply, coeff_coeffWiseDerivFun, hsmul, hsmul,
      coeff_coeffWiseDerivFun, D.map_smul]
  map_one_eq_zero' := by
    ext k
    change (coeffWiseDerivFun D 1).coeff k = (0 : Polynomial A).coeff k
    rw [coeff_coeffWiseDerivFun]
    rcases k with _ | k <;> simp [Polynomial.coeff_one]
  leibniz' p q := by
    ext k
    change (coeffWiseDerivFun D (p * q)).coeff k =
      (p • coeffWiseDerivFun D q + q • coeffWiseDerivFun D p).coeff k
    rw [smul_eq_mul, smul_eq_mul, mul_comm q, coeff_coeffWiseDerivFun, Polynomial.coeff_add,
      Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [coeff_coeffWiseDerivFun, coeff_coeffWiseDerivFun, D.leibniz, smul_eq_mul, smul_eq_mul,
      mul_comm (q.coeff ij.2)]

private lemma coeff_coeffWiseDeriv {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) (p : Polynomial A) (k : ℕ) :
    (coeffWiseDeriv D p).coeff k = D (p.coeff k) :=
  coeff_coeffWiseDerivFun D p k

private lemma iterate_polyTDeriv_C {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) (m : ℕ) (a : A) :
    (⇑((Polynomial.X : Polynomial A) • coeffWiseDeriv D))^[m] (Polynomial.C a) =
      Polynomial.C ((⇑D)^[m] a) * Polynomial.X ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, smul_apply, smul_eq_mul,
      (coeffWiseDeriv D).leibniz, smul_eq_mul, smul_eq_mul]
    have hXm : coeffWiseDeriv D (Polynomial.X ^ m : Polynomial A) = 0 := by
      ext k
      rw [coeff_coeffWiseDeriv, Polynomial.coeff_X_pow, Polynomial.coeff_zero]
      split_ifs <;> simp
    have hCa : coeffWiseDeriv D (Polynomial.C ((⇑D)^[m] a)) =
        Polynomial.C ((⇑D)^[m + 1] a) := by
      ext k
      rcases k with _ | k
      · simp [coeff_coeffWiseDeriv, Function.iterate_succ_apply']
      · simp [coeff_coeffWiseDeriv]
    rw [hXm, hCa, mul_zero, zero_add]
    ring

private lemma polyTDeriv_isLocallyNilpotent {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) (hD : ∀ a : A, ∃ m : ℕ, (⇑D)^[m] a = 0) :
    ∀ p : Polynomial A, ∃ m : ℕ,
      (⇑((Polynomial.X : Polynomial A) • coeffWiseDeriv D))^[m] p = 0 := by
  let DT : Derivation K (Polynomial A) (Polynomial A) :=
    (Polynomial.X : Polynomial A) • coeffWiseDeriv D
  have hX : (⇑DT)^[1] Polynomial.X = 0 := by
    change Polynomial.X * coeffWiseDeriv D (Polynomial.X : Polynomial A) = 0
    have hDX : coeffWiseDeriv D (Polynomial.X : Polynomial A) = 0 := by
      ext k
      rw [coeff_coeffWiseDeriv, Polynomial.coeff_X]
      split_ifs <;> simp
    rw [hDX, mul_zero]
  intro p
  change p ∈ DT.locallyNilpotentSubalgebra
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact DT.locallyNilpotentSubalgebra.add_mem hp hq
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    refine DT.locallyNilpotentSubalgebra.mul_mem ?_
      (DT.locallyNilpotentSubalgebra.pow_mem ⟨1, hX⟩ k)
    obtain ⟨m, hm⟩ := hD a
    exact ⟨m, by rw [iterate_polyTDeriv_C, hm, Polynomial.C_0, zero_mul]⟩

private noncomputable def swapPolyVar (K : Type*) [Field K] (k : Fin 2) :
    Polynomial (MvPolynomial (Fin 2) K) ≃ₐ[K] Polynomial (MvPolynomial (Fin 2) K) :=
  (MvPolynomial.optionEquivLeft K (Fin 2)).symm.trans
    ((MvPolynomial.renameEquiv K (Equiv.swap none (some k))).trans
      (MvPolynomial.optionEquivLeft K (Fin 2)))

private lemma swapPolyVar_X (K : Type*) [Field K] (k : Fin 2) :
    swapPolyVar K k Polynomial.X = Polynomial.C (X k) := by
  simp [swapPolyVar]

private lemma swapPolyVar_C_X_self (K : Type*) [Field K] (k : Fin 2) :
    swapPolyVar K k (Polynomial.C (X k)) = Polynomial.X := by
  simp [swapPolyVar]

private lemma swapPolyVar_C_X_of_ne (K : Type*) [Field K] {k k' : Fin 2} (hne : k' ≠ k) :
    swapPolyVar K k (Polynomial.C (X k')) = Polynomial.C (X k') := by
  have hswap : Equiv.swap (none : Option (Fin 2)) (some k) (some k') = some k' :=
    Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none k') (fun h ↦ hne (Option.some.inj h))
  simp [swapPolyVar, hswap]

private lemma swapPolyVar_map_algebraMap (K : Type*) [Field K] (k : Fin 2) (c : Polynomial K) :
    swapPolyVar K k (c.map (algebraMap K (MvPolynomial (Fin 2) K))) =
      Polynomial.C (Polynomial.aeval (X k) c) := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, swapPolyVar_X]
    have hc : swapPolyVar K k (Polynomial.C (algebraMap K (MvPolynomial (Fin 2) K) a)) =
        Polynomial.C (algebraMap K (MvPolynomial (Fin 2) K) a) :=
      (swapPolyVar K k).commutes a
    rw [hc, ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.aeval_mul, Polynomial.aeval_C,
      map_pow, Polynomial.aeval_X]

private lemma coeff_aeval_X_eq_zero {K : Type*} [Field K] {k k' : Fin 2} (hne : k ≠ k')
    {n : ℕ} (hn : n ≠ 0) (d : Polynomial K) :
    (Polynomial.aeval (X k : MvPolynomial (Fin 2) K) d).coeff (Finsupp.single k' n) = 0 := by
  induction d using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hp, hq, add_zero]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, algebraMap_eq, X_pow_eq_monomial, C_mul_monomial, mul_one,
      coeff_monomial, ite_eq_right_iff]
    intro h
    have h0 := DFunLike.congr_fun h k'
    simp [hne] at h0
    exact absurd h0.symm hn

private lemma isUnit_polynomial_iff {R : Type*} [CommRing R] [IsDomain R] (a : Polynomial R) :
    IsUnit a ↔ ∃ r : R, IsUnit r ∧ Polynomial.C r = a := by
  refine ⟨fun ha ↦ ?_, fun ⟨r, hr, hra⟩ ↦ hra ▸ Polynomial.isUnit_C.mpr hr⟩
  obtain ⟨b, hab⟩ := ha.exists_right_inv
  have ha0 : a ≠ 0 := ha.ne_zero
  have hb0 : b ≠ 0 := right_ne_zero_of_mul_eq_one hab
  have hdeg : a.natDegree + b.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, hab, Polynomial.natDegree_one]
  have hadeg : a.natDegree = 0 := Nat.eq_zero_of_add_eq_zero_right hdeg
  have hac : a = Polynomial.C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hadeg
  exact ⟨a.coeff 0, Polynomial.isUnit_C.mp (hac ▸ ha), hac.symm⟩

private lemma exists_unit_mul_pow_of_dvd_multiplicity {S : Type*} [CommRing S] [IsDomain S]
    [UniqueFactorizationMonoid S] {P : S} (hP0 : P ≠ 0) (n : ℕ)
    (hdvd : ∀ p : S, Irreducible p → p ∣ P → n ∣ multiplicity p P) :
    ∃ (α : Sˣ) (w : S), P = ↑α * w ^ n := by
  classical
  let : StrongNormalizationMonoid S := UniqueFactorizationMonoid.strongNormalizationMonoid
  let nf := UniqueFactorizationMonoid.normalizedFactors P
  let w : S := ∏ p ∈ nf.toFinset, p ^ (multiplicity p P / n)
  have hwn : w ^ n = nf.prod := by
    dsimp only [w]
    rw [← Finset.prod_pow, Finset.prod_multiset_count nf]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_mem : p ∈ nf := Multiset.mem_toFinset.mp hp
    have hp_prime : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hp_mem
    have hp_dvd : p ∣ P := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp_mem
    have hp_norm : normalize p = p := UniqueFactorizationMonoid.normalize_normalized_factor p hp_mem
    have hmult := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
      hp_prime.irreducible hP0
    rw [hp_norm, (FiniteMultiplicity.of_prime_left hp_prime hP0).emultiplicity_eq_multiplicity,
      ENat.natCast_inj] at hmult
    rw [← pow_mul, Nat.div_mul_cancel (hdvd p hp_prime.irreducible hp_dvd), hmult]
  have hassoc : Associated (w ^ n) P := by
    rw [hwn]
    exact UniqueFactorizationMonoid.prod_normalizedFactors hP0
  obtain ⟨α, hα⟩ := hassoc
  exact ⟨α, w, by rw [← hα, mul_comm]⟩

private lemma poly_pow_coeff_zero {R : Type*} [CommRing R] (p : Polynomial R) (r : ℕ) :
    (p ^ r).coeff 0 = p.coeff 0 ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, Polynomial.mul_coeff_zero, ih, pow_succ]

private lemma diff_pow_coeff_eq_zero {R : Type*} [CommRing R] (f g : Polynomial R) (x : R)
    (hf0 : f.coeff 0 = x) (hg0 : g.coeff 0 = x) (n m : ℕ)
    (hjm : ∀ j < m, f.coeff j = g.coeff j) :
    (f ^ n).coeff m - (g ^ n).coeff m =
      (f.coeff m - g.coeff m) * ((n : R) * x ^ (n - 1)) := by
  let H : Polynomial R := ∑ r ∈ Finset.range n, f ^ r * g ^ (n - 1 - r)
  have hpow : f ^ n - g ^ n = (f - g) * H :=
    ((Commute.all f g).mul_geom_sum₂ n).symm
  have hcoeff : (f ^ n).coeff m - (g ^ n).coeff m = ((f - g) * H).coeff m := by
    rw [← Polynomial.coeff_sub, hpow]
  rw [hcoeff, Polynomial.coeff_mul, Finset.sum_eq_single (m, 0)]
  · rw [Polynomial.coeff_sub]
    congr 1
    simp only [H, Polynomial.finsetSum_coeff]
    have hterm : ∀ r ∈ Finset.range n,
        (f ^ r * g ^ (n - 1 - r)).coeff 0 = x ^ (n - 1) := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [Polynomial.mul_coeff_zero, poly_pow_coeff_zero, poly_pow_coeff_zero,
        hf0, hg0, ← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro ij hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hij1 : ij.1 ≠ m := fun h ↦ hne (Prod.ext h (by omega))
    have hlt : ij.1 < m := by omega
    rw [Polynomial.coeff_sub, hjm ij.1 hlt, sub_self, zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))

private lemma coeff_map_taylorExp_C {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (hn : 2 ≤ n) [Algebra ℚ (veroneseSubalgebra n K)]
    (D : Derivation K (veroneseSubalgebra n K) (veroneseSubalgebra n K))
    (hD : ∀ a : veroneseSubalgebra n K, ∃ m : ℕ, (⇑D)^[m] a = 0)
    (a : veroneseSubalgebra n K) (m : ℕ) :
    ((Derivation.taylorExp ((Polynomial.X : Polynomial (veroneseSubalgebra n K)) •
        coeffWiseDeriv D)
      (polyTDeriv_isLocallyNilpotent D hD) (Polynomial.C a)).map
        (veroneseSubalgebra n K).val.toRingHom).coeff m =
      (m ! : ℚ)⁻¹ • (⇑(extendVeroneseDerivation n hn D))^[m] a.1 := by
  let DT : Derivation K (Polynomial (veroneseSubalgebra n K))
      (Polynomial (veroneseSubalgebra n K)) :=
    (Polynomial.X : Polynomial (veroneseSubalgebra n K)) • coeffWiseDeriv D
  have hDT := polyTDeriv_isLocallyNilpotent D hD
  obtain ⟨N₀, hN₀⟩ := hDT (Polynomial.C a)
  let N := max N₀ (m + 1)
  have hN : (⇑DT)^[N] (Polynomial.C a) = 0 := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (le_max_left N₀ (m + 1))
    rw [show N = N₀ + t from ht, Nat.add_comm, Function.iterate_add_apply, hN₀, iterate_map_zero]
  have hsum : Derivation.taylorExp DT hDT (Polynomial.C a) =
      ∑ j ∈ Finset.range N, Polynomial.C ((j ! : ℚ)⁻¹ • (⇑D)^[j] a) * Polynomial.X ^ j := by
    rw [Derivation.taylorExp_apply_eq_sum DT hDT hN]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [DT]
    rw [iterate_polyTDeriv_C, Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_apply,
      Polynomial.C_mul, mul_assoc]
  have hmN : m ∈ Finset.range N :=
    Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right N₀ (m + 1)))
  have hmap_eq :
      (Derivation.taylorExp DT hDT (Polynomial.C a)).map
          (veroneseSubalgebra n K).val.toRingHom =
        ∑ j ∈ Finset.range N,
          Polynomial.C ((j ! : ℚ)⁻¹ • ((⇑D)^[j] a).1) * Polynomial.X ^ j := by
    rw [hsum, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    congr 2
    exact map_rat_smul (veroneseSubalgebra n K).val.toRingHom (j ! : ℚ)⁻¹ ((⇑D)^[j] a)
  change ((Derivation.taylorExp DT hDT (Polynomial.C a)).map
      (veroneseSubalgebra n K).val.toRingHom).coeff m =
    (m ! : ℚ)⁻¹ • (⇑(extendVeroneseDerivation n hn D))^[m] a.1
  rw [hmap_eq, Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range N,
      (Polynomial.C ((j ! : ℚ)⁻¹ • ((⇑D)^[j] a).1) * Polynomial.X ^ j).coeff m =
        if j = m then (j ! : ℚ)⁻¹ • ((⇑D)^[j] a).1 else 0 := by
    intro j _
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : j = m
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hmN]
  have hiter : ∀ j : ℕ, ((⇑D)^[j] a).1 = (⇑(extendVeroneseDerivation n hn D))^[j] a.1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ← extendVeroneseDerivation_apply_coe n hn D ((⇑D)^[j] a), ih]
  rw [hiter m]

private lemma exists_iterate_X_eq_zero {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (hn : 2 ≤ n)
    (D : Derivation K (veroneseSubalgebra n K) (veroneseSubalgebra n K))
    (hD : ∀ a : veroneseSubalgebra n K, ∃ m : ℕ, (⇑D)^[m] a = 0) (k : Fin 2) :
    ∃ m : ℕ, (⇑(extendVeroneseDerivation n hn D))^[m] (X k) = 0 := by
  let A := veroneseSubalgebra n K
  let R := MvPolynomial (Fin 2) K
  let S := Polynomial R
  let Dtilde := extendVeroneseDerivation n hn D
  let : Algebra ℚ A := ((algebraMap K A).comp (algebraMap ℚ K)).toAlgebra
  let : Algebra (Polynomial K) S := (Polynomial.mapRingHom (algebraMap K R)).toAlgebra
  let DT : Derivation K (Polynomial A) (Polynomial A) :=
    (Polynomial.X : Polynomial A) • coeffWiseDeriv D
  have hDT : ∀ p : Polynomial A, ∃ m : ℕ, (⇑DT)^[m] p = 0 :=
    polyTDeriv_isLocallyNilpotent D hD
  let σT : Polynomial A →ₐ[K] Polynomial A := Derivation.taylorExp DT hDT
  have hσT_surj : Function.Surjective σT := by
    have hDT_nil : ∀ p : Polynomial A, ∃ m : ℕ, (DT.toLinearMap ^ m) p = 0 := by
      intro p
      obtain ⟨m, hm⟩ := hDT p
      exact ⟨m, by simpa [pow_apply_eq_iterate] using hm⟩
    have hlin : (σT : Polynomial A → Polynomial A) =
        Module.End.locallyNilpotentExp DT.toLinearMap hDT_nil := by
      ext1 p
      exact Derivation.taylorExp_apply_eq_locallyNilpotentExp DT hDT p
    rw [hlin]
    exact (Module.End.locallyNilpotentExp DT.toLinearMap hDT_nil).surjective
  have hσT_X : σT Polynomial.X = Polynomial.X := by
    refine Derivation.taylorExp_apply_of_apply_eq_zero DT hDT ?_
    change Polynomial.X * coeffWiseDeriv D (Polynomial.X : Polynomial A) = 0
    have hDX : coeffWiseDeriv D (Polynomial.X : Polynomial A) = 0 := by
      ext m
      rw [coeff_coeffWiseDeriv, Polynomial.coeff_X]
      split_ifs <;> simp
    rw [hDX, mul_zero]
  let k' : Fin 2 := 1 - k
  have hk_ne : k ≠ k' := by fin_cases k <;> decide
  let g : (i : ℕ) → i ≤ n → A := fun i hi ↦
    if k = 0 then veroneseGen n K i hi else veroneseGen n K (n - i) (Nat.sub_le n i)
  have hg0 : (g 0 (Nat.zero_le n)).1 = (X k : R) ^ n := by
    fin_cases k
    · simp [g, veroneseGen_zero_coe]
    · simp [g, veroneseGen_self_coe]
  have hgn : (g n le_rfl).1 = (X k' : R) ^ n := by
    fin_cases k
    · simp [g, k', veroneseGen_self_coe]
    · simp [g, k', veroneseGen_zero_coe]
  have hg_pow : ∀ (i : ℕ) (hi : i ≤ n),
      g i hi ^ n = g 0 (Nat.zero_le n) ^ (n - i) * g n le_rfl ^ i := by
    intro i hi
    ext1
    fin_cases k
    · simpa [g] using congr_arg Subtype.val (veroneseGen_pow_eq n K i hi)
    · dsimp only [g]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      simp only [Nat.sub_zero, Nat.sub_self, SubmonoidClass.coe_pow, Subalgebra.coe_mul,
        veroneseGen_coe]
      rw [Nat.sub_sub_self hi]
      ring
  have hgen_in_g : ∀ i : Fin (n + 1), ∃ (j : ℕ) (hj : j ≤ n),
      veroneseGen n K i.1 (Nat.lt_succ_iff.mp i.2) = g j hj := by
    intro i
    have hi : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
    fin_cases k
    · exact ⟨i.1, hi, rfl⟩
    · refine ⟨n - i.1, Nat.sub_le n i.1, ?_⟩
      ext1
      dsimp only [g]
      rw [ite_eq_right (by decide)]
      simp only [veroneseGen_coe, Nat.sub_sub_self hi]
  let ιS : Polynomial A →+* S := Polynomial.mapRingHom A.val.toRingHom
  let Rpoly : (i : ℕ) → i ≤ n → S := fun i hi ↦ ιS (σT (Polynomial.C (g i hi)))
  let P : S := Rpoly 0 (Nat.zero_le n)
  let Q : S := Rpoly n le_rfl
  have hRpoly_pow : ∀ (i : ℕ) (hi : i ≤ n), Rpoly i hi ^ n = P ^ (n - i) * Q ^ i := by
    intro i hi
    dsimp only [Rpoly, P, Q]
    simp only [← map_pow]
    rw [hg_pow i hi]
    simp only [map_mul, map_pow]
  have hP_coeff : ∀ m : ℕ, P.coeff m = (m ! : ℚ)⁻¹ • (⇑Dtilde)^[m] ((X k : R) ^ n) := by
    intro m
    dsimp only [P, Rpoly, ιS, σT, DT]
    rw [Polynomial.coe_mapRingHom, coeff_map_taylorExp_C n hn D hD (g 0 (Nat.zero_le n)) m, hg0]
  have hP_eval0 : P.eval 0 = (X k : R) ^ n := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hP_coeff 0]
    simp
  have hQ_eval0 : Q.eval 0 = (X k' : R) ^ n := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [Q, Rpoly, ιS, σT, DT]
    rw [Polynomial.coe_mapRingHom, coeff_map_taylorExp_C n hn D hD (g n le_rfl) 0, hgn]
    simp
  have hP_ne0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hP_eval0
    exact pow_ne_zero n (X_ne_zero k) hP_eval0.symm
  have hno_common : ∀ p : S, (∀ (i : ℕ) (hi : i ≤ n), p ∣ Rpoly i hi) → IsUnit p := by
    intro p hp
    let B : Subalgebra (Polynomial K) S :=
      Algebra.adjoin (Polynomial K)
        (Set.range fun i : Fin (n + 1) ↦ Rpoly i.1 (Nat.lt_succ_iff.mp i.2))
    have hadj_top : ∀ y : Polynomial A, ιS y ∈ B := by
      intro y
      obtain ⟨z, rfl⟩ := hσT_surj y
      have hz_mem : ∀ w : Polynomial A, ιS (σT w) ∈ B := by
        intro w
        induction w using Polynomial.induction_on' with
        | add w₁ w₂ hw₁ hw₂ => rw [map_add, map_add]; exact B.add_mem hw₁ hw₂
        | monomial m a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hσT_X, map_mul, map_pow]
          have hXm : ιS (Polynomial.X : Polynomial A) ^ m ∈ B := by
            have hX_eq : ιS (Polynomial.X : Polynomial A) =
                algebraMap (Polynomial K) S Polynomial.X := by
              change (Polynomial.X : Polynomial A).map A.val.toRingHom =
                Polynomial.X.map (algebraMap K R)
              simp
            rw [hX_eq]
            exact B.pow_mem (B.algebraMap_mem Polynomial.X) m
          refine B.mul_mem ?_ hXm
          suffices h : ∀ x : R, (hx : x ∈ veroneseSubalgebra n K) →
              ιS (σT (Polynomial.C ⟨x, hx⟩)) ∈ B from h a.1 a.2
          intro x hx
          induction hx using Algebra.adjoin_induction with
          | mem x hx =>
            rcases hx with ⟨i, rfl⟩
            obtain ⟨j, hj, hij⟩ := hgen_in_g i
            have ha_eq : (⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : A) = g j hj := hij
            rw [ha_eq]
            exact Algebra.subset_adjoin ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
          | algebraMap c =>
            have hC_eq : σT (Polynomial.C ⟨algebraMap K R c,
                (veroneseSubalgebra n K).algebraMap_mem c⟩) =
                Polynomial.C (algebraMap K A c) :=
              σT.commutes c
            rw [hC_eq]
            have hC_map : ιS (Polynomial.C (algebraMap K A c)) =
                algebraMap (Polynomial K) S (Polynomial.C c) := by
              change (Polynomial.C (algebraMap K A c)).map A.val.toRingHom =
                (Polynomial.C c).map (algebraMap K R)
              rw [Polynomial.map_C, Polynomial.map_C]
              rfl
            rw [hC_map]
            exact B.algebraMap_mem (Polynomial.C c)
          | add x y hx hy hix hiy =>
            have ha_eq : (⟨x + y, add_mem hx hy⟩ : A) = ⟨x, hx⟩ + ⟨y, hy⟩ := Subtype.ext rfl
            rw [ha_eq, Polynomial.C_add, map_add, map_add]
            exact B.add_mem hix hiy
          | mul x y hx hy hix hiy =>
            have ha_eq : (⟨x * y, mul_mem hx hy⟩ : A) = ⟨x, hx⟩ * ⟨y, hy⟩ := Subtype.ext rfl
            rw [ha_eq, Polynomial.C_mul, map_mul, map_mul]
            exact B.mul_mem hix hiy
      exact hz_mem z
    let M : Subalgebra (Polynomial K) S :=
      { carrier := { s : S | ∃ c : Polynomial K, p ∣ s - algebraMap (Polynomial K) S c }
        mul_mem' := fun {s₁ s₂} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ by
          refine ⟨c₁ * c₂, ?_⟩
          rw [map_mul]
          have hid : s₁ * s₂ - algebraMap (Polynomial K) S c₁ * algebraMap (Polynomial K) S c₂ =
              (s₁ - algebraMap (Polynomial K) S c₁) * s₂ +
                algebraMap (Polynomial K) S c₁ * (s₂ - algebraMap (Polynomial K) S c₂) := by
            ring
          rw [hid]
          exact dvd_add (dvd_mul_of_dvd_left h₁ s₂) (dvd_mul_of_dvd_right h₂ _)
        one_mem' := ⟨1, by simp⟩
        add_mem' := fun {s₁ s₂} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ by
          refine ⟨c₁ + c₂, ?_⟩
          rw [map_add, add_sub_add_comm]
          exact dvd_add h₁ h₂
        zero_mem' := ⟨0, by simp⟩
        algebraMap_mem' := fun c ↦ ⟨c, by simp⟩ }
    have hBM : B ≤ M := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨0, by simpa using hp i.1 (Nat.lt_succ_iff.mp i.2)⟩
    have hC0_mem : Polynomial.C ((X k : R) ^ n) ∈ M := by
      have h0_eq : ιS (Polynomial.C (g 0 (Nat.zero_le n))) = Polynomial.C ((X k : R) ^ n) := by
        rw [Polynomial.coe_mapRingHom, Polynomial.map_C]
        exact congr_arg Polynomial.C hg0
      rw [← h0_eq]
      exact hBM (hadj_top (Polynomial.C (g 0 (Nat.zero_le n))))
    have hCn_mem : Polynomial.C ((X k' : R) ^ n) ∈ M := by
      have hn_eq : ιS (Polynomial.C (g n le_rfl)) = Polynomial.C ((X k' : R) ^ n) := by
        rw [Polynomial.coe_mapRingHom, Polynomial.map_C]
        exact congr_arg Polynomial.C hgn
      rw [← hn_eq]
      exact hBM (hadj_top (Polynomial.C (g n le_rfl)))
    obtain ⟨c₀, hc₀⟩ := hC0_mem
    obtain ⟨d₀, hd₀⟩ := hCn_mem
    let ψ := swapPolyVar K k
    let q := ψ p
    have hq0 : q ∣ Polynomial.X ^ n - Polynomial.C (Polynomial.aeval (X k : R) c₀) := by
      have hmap : q ∣ ψ (Polynomial.C ((X k : R) ^ n) - algebraMap (Polynomial K) S c₀) :=
        map_dvd ψ.toRingHom hc₀
      have hmap_c₀ : ψ (algebraMap (Polynomial K) S c₀) =
          Polynomial.C (Polynomial.aeval (X k : R) c₀) :=
        swapPolyVar_map_algebraMap K k c₀
      rwa [map_sub, Polynomial.C_pow, map_pow, swapPolyVar_C_X_self, hmap_c₀] at hmap
    have hq1 : q ∣ Polynomial.C ((X k' : R) ^ n - Polynomial.aeval (X k : R) d₀) := by
      have hmap : q ∣ ψ (Polynomial.C ((X k' : R) ^ n) - algebraMap (Polynomial K) S d₀) :=
        map_dvd ψ.toRingHom hd₀
      have hmap_d₀ : ψ (algebraMap (Polynomial K) S d₀) =
          Polynomial.C (Polynomial.aeval (X k : R) d₀) :=
        swapPolyVar_map_algebraMap K k d₀
      rwa [map_sub, Polynomial.C_pow, map_pow, swapPolyVar_C_X_of_ne K hk_ne.symm, hmap_d₀,
        ← Polynomial.C_pow, ← Polynomial.C_sub] at hmap
    let r : R := (X k' : R) ^ n - Polynomial.aeval (X k : R) d₀
    have hr0 : r ≠ 0 := by
      intro hr
      have hcoeff := congr_arg (fun f : R ↦ f.coeff (Finsupp.single k' n)) hr
      rw [coeff_sub, X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl,
        coeff_aeval_X_eq_zero hk_ne (by omega : n ≠ 0) d₀, sub_zero,
        AddMonoidAlgebra.coeff_zero] at hcoeff
      exact one_ne_zero hcoeff
    obtain ⟨h, hh⟩ := hq1
    have hq_ne0 : q ≠ 0 := left_ne_zero_of_mul (hh ▸ Polynomial.C_ne_zero.mpr hr0)
    have hh_ne0 : h ≠ 0 := right_ne_zero_of_mul (hh ▸ Polynomial.C_ne_zero.mpr hr0)
    have hdeg : q.natDegree + h.natDegree = 0 := by
      rw [← Polynomial.natDegree_mul hq_ne0 hh_ne0, ← hh, Polynomial.natDegree_C]
    have hq_deg : q.natDegree = 0 := Nat.eq_zero_of_add_eq_zero_right hdeg
    have hq₀ : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
    have hmonic : (Polynomial.X ^ n - Polynomial.C (Polynomial.aeval (X k : R) c₀)).Monic :=
      Polynomial.monic_X_pow_sub_C _ (by omega)
    have hdvd_lc : q.coeff 0 ∣ 1 := by
      have hdvd_c : Polynomial.C (q.coeff 0) ∣
          Polynomial.X ^ n - Polynomial.C (Polynomial.aeval (X k : R) c₀) :=
        hq₀ ▸ hq0
      have hlc := Polynomial.leadingCoeff_dvd_leadingCoeff hdvd_c
      rwa [Polynomial.leadingCoeff_C, hmonic.leadingCoeff] at hlc
    have hq_unit : IsUnit q := by
      rw [hq₀]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_dvd_one.mpr hdvd_lc)
    exact (MulEquiv.isUnit_map ψ.toMulEquiv).mp hq_unit
  have hP_mult : ∀ p : S, Irreducible p → p ∣ P → n ∣ multiplicity p P := by
    intro p hp hpP
    have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
    have hp_not_Q : ¬ (p ∣ Q) := by
      intro hpQ
      apply hp.not_isUnit
      refine hno_common p fun i hi ↦ ?_
      have hpow := hRpoly_pow i hi
      rcases eq_or_lt_of_le hi with hin_eq | hin
      · have hp_dvd_pow : p ∣ Rpoly i hi ^ n := by
          rw [hpow, hin_eq]
          exact dvd_mul_of_dvd_right (dvd_pow hpQ (by omega)) _
        exact hp_prime.dvd_of_dvd_pow hp_dvd_pow
      · have hp_dvd_pow : p ∣ Rpoly i hi ^ n := by
          rw [hpow]
          exact dvd_mul_of_dvd_left (dvd_pow hpP (by omega)) _
        exact hp_prime.dvd_of_dvd_pow hp_dvd_pow
    have hR1_ne0 : Rpoly 1 (by omega) ≠ 0 := by
      intro h0
      have hpow1 := hRpoly_pow 1 (by omega)
      rw [h0, zero_pow (by omega)] at hpow1
      have hev := congr_arg (Polynomial.eval 0) hpow1.symm
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow, hP_eval0,
        hQ_eval0, Polynomial.eval_zero] at hev
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero n (X_ne_zero k)))
        (pow_ne_zero 1 (pow_ne_zero n (X_ne_zero k'))) hev
    have hQ_ne0 : Q ≠ 0 := fun h0 ↦ hp_not_Q (h0 ▸ dvd_zero p)
    have hem : emultiplicity p (Rpoly 1 (by omega) ^ n) =
        emultiplicity p (P ^ (n - 1) * Q ^ 1) :=
      congr_arg (emultiplicity p) (hRpoly_pow 1 (by omega))
    rw [emultiplicity_pow hp_prime, emultiplicity_mul hp_prime, emultiplicity_pow hp_prime,
      pow_one, emultiplicity_eq_zero.mpr hp_not_Q, add_zero,
      (FiniteMultiplicity.of_prime_left hp_prime hR1_ne0).emultiplicity_eq_multiplicity,
      (FiniteMultiplicity.of_prime_left hp_prime hP_ne0).emultiplicity_eq_multiplicity] at hem
    norm_cast at hem
    have hdiv : multiplicity p P =
        n * (multiplicity p P - multiplicity p (Rpoly 1 (by omega))) := by
      rw [Nat.mul_sub_left_distrib, hem]
      have hle : (n - 1) * multiplicity p P ≤ n * multiplicity p P :=
        Nat.mul_le_mul_right _ (Nat.sub_le n 1)
      zify [hle, (by omega : 1 ≤ n)]
      ring
    exact ⟨multiplicity p P - multiplicity p (Rpoly 1 (by omega)), hdiv⟩
  obtain ⟨α, w, hPw⟩ := exists_unit_mul_pow_of_dvd_multiplicity hP_ne0 n hP_mult
  obtain ⟨rα, hrα_unit, hrα⟩ := (isUnit_polynomial_iff (α : S)).mp α.isUnit
  obtain ⟨u, hu0, rfl⟩ := (isUnit_mvPolynomial_fin2_iff rα).mp hrα_unit
  rw [← hrα] at hPw
  have hev0 := congr_arg (Polynomial.eval 0) hPw
  rw [hP_eval0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow] at hev0
  set w₀ := w.eval 0
  have hw₀_dvd : w₀ ∣ (X k : R) ^ n := by
    refine ⟨C u * w₀ ^ (n - 1), ?_⟩
    have hn1 : (n - 1) + 1 = n := by omega
    calc
      (X k : R) ^ n = C u * w₀ ^ n := hev0
      _ = C u * w₀ ^ ((n - 1) + 1) := by rw [hn1]
      _ = w₀ * (C u * w₀ ^ (n - 1)) := by rw [pow_succ]; ring
  obtain ⟨m, _, hm_assoc⟩ := (dvd_prime_pow (irreducible_X_fin2 (K := K) k).prime n).mp hw₀_dvd
  obtain ⟨β_poly, hβ_eq⟩ := hm_assoc
  obtain ⟨β, hβ0, hβ_coe⟩ := (isUnit_mvPolynomial_fin2_iff (β_poly : R)).mp β_poly.isUnit
  have hw₀_eq : w₀ = (X k : R) ^ m * C β⁻¹ := by
    rw [← hβ_eq, ← hβ_coe, mul_assoc, ← map_mul, mul_inv_cancel₀ hβ0, C_1, mul_one]
  have hm_eq : m = 1 := by
    have hdeg := congr_arg totalDegree hev0
    have hpow_w₀ : C u * w₀ ^ n = C (u * β⁻¹ ^ n) * (X k : R) ^ (m * n) := by
      rw [hw₀_eq, mul_pow, ← pow_mul, ← map_pow, mul_left_comm, ← map_mul, mul_comm]
    have hub_ne0 : u * β⁻¹ ^ n ≠ 0 := mul_ne_zero hu0 (pow_ne_zero n (inv_ne_zero hβ0))
    rw [hpow_w₀, totalDegree_X_pow, totalDegree_mul_of_isDomain (C_ne_zero.mpr hub_ne0)
      (pow_ne_zero (m * n) (X_ne_zero k)), totalDegree_C, zero_add, totalDegree_X_pow] at hdeg
    nlinarith
  have hw₀_eq' : w₀ = C β⁻¹ * X k := by
    rw [hw₀_eq, hm_eq, pow_one, mul_comm]
  have hub_eq : u * β⁻¹ ^ n = 1 := by
    rw [hw₀_eq', mul_pow, ← map_pow, ← mul_assoc, ← map_mul] at hev0
    have hcancel := mul_right_cancel₀ (pow_ne_zero n (X_ne_zero k))
      (hev0.symm.trans (one_mul ((X k : R) ^ n)).symm)
    rw [← C_1] at hcancel
    exact MvPolynomial.C_injective (Fin 2) K hcancel
  let what : S := Polynomial.C (C β) * w
  have hwhat_pow : what ^ n = P := by
    dsimp only [what]
    rw [mul_pow, ← Polynomial.C_pow, ← map_pow]
    have hbn_u : β ^ n = u := by
      calc
        β ^ n = 1 * β ^ n := (one_mul _).symm
        _ = (u * β⁻¹ ^ n) * β ^ n := by rw [hub_eq]
        _ = u * (β⁻¹ * β) ^ n := by rw [mul_pow, mul_assoc]
        _ = u := by rw [inv_mul_cancel₀ hβ0, one_pow, mul_one]
    rw [hbn_u, ← hPw]
  have hwhat_coeff0 : what.coeff 0 = X k := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [what]
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    change C β * w₀ = X k
    rw [hw₀_eq', ← mul_assoc, ← map_mul, mul_inv_cancel₀ hβ0, C_1, one_mul]
  have hcoeff_eq : ∀ m : ℕ, (m ! : ℚ)⁻¹ • (⇑Dtilde)^[m] (X k : R) = what.coeff m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [hwhat_coeff0]
      · let U : S := ∑ j ∈ Finset.range (m + 1),
          Polynomial.C ((j ! : ℚ)⁻¹ • (⇑Dtilde)^[j] (X k : R)) * Polynomial.X ^ j
        have hU_coeff : ∀ j ≤ m, U.coeff j = (j ! : ℚ)⁻¹ • (⇑Dtilde)^[j] (X k : R) := by
          intro j hj
          rw [Polynomial.finsetSum_coeff]
          have hterm : ∀ r ∈ Finset.range (m + 1),
              (Polynomial.C ((r ! : ℚ)⁻¹ • (⇑Dtilde)^[r] (X k : R)) *
                Polynomial.X ^ r).coeff j =
                if r = j then (r ! : ℚ)⁻¹ • (⇑Dtilde)^[r] (X k : R) else 0 := by
            intro r _
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            by_cases h : r = j
            · subst h; simp
            · simp [h, Ne.symm h]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
        have hU_pow : ∀ r : ℕ, ∀ j ≤ m,
            (U ^ r).coeff j = (j ! : ℚ)⁻¹ • (⇑Dtilde)^[j] ((X k : R) ^ r) := by
          intro r
          induction r with
          | zero =>
            intro j hj
            rcases eq_or_ne j 0 with rfl | hj0
            · simp
            · rw [pow_zero, pow_zero, Polynomial.coeff_one, ite_eq_right hj0]
              obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
              rw [Function.iterate_succ_apply, Dtilde.map_one_eq_zero, iterate_map_zero, smul_zero]
          | succ r ihr =>
            intro j hj
            rw [pow_succ, pow_succ, Polynomial.coeff_mul,
              Derivation.inv_factorial_smul_iterate_apply_mul]
            refine Finset.sum_congr rfl fun ij hij ↦ ?_
            rw [Finset.mem_antidiagonal] at hij
            rw [ihr ij.1 (by omega), hU_coeff ij.2 (by omega)]
        have hUn : (U ^ n).coeff m = (what ^ n).coeff m := by
          rw [hU_pow n m le_rfl, ← hP_coeff m, hwhat_pow]
        have hU0 : U.coeff 0 = X k := by
          simpa using hU_coeff 0 (Nat.zero_le m)
        have hdiff := diff_pow_coeff_eq_zero U what (X k : R) hU0 hwhat_coeff0 n m
          (fun j hj ↦ (hU_coeff j hj.le).trans (ih j hj))
        rw [hUn, sub_self, eq_comm, mul_eq_zero] at hdiff
        have hne : (n : R) * (X k : R) ^ (n - 1) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ (X_ne_zero k))
        have hsub0 := hdiff.resolve_right hne
        rw [hU_coeff m le_rfl] at hsub0
        exact sub_eq_zero.mp hsub0
  let m := what.natDegree + 1
  have hm_coeff : (m ! : ℚ)⁻¹ • (⇑Dtilde)^[m] (X k : R) = 0 := by
    rw [hcoeff_eq m]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
  refine ⟨m, ?_⟩
  have hfac : (m ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hsmul := congr_arg ((m ! : ℚ) • ·) hm_coeff
  rwa [smul_smul, mul_inv_cancel₀ hfac, one_smul, smul_zero] at hsmul

/-- If a `K`-derivation `D` of `veroneseSubalgebra n K` (`n ≥ 2`, `CharZero K`) is locally
nilpotent, then its unique extension `extendVeroneseDerivation n hn D` to `K[X_0, X_1]` is also
locally nilpotent. -/
theorem isLocallyNilpotent_extendVeroneseDerivation {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (hn : 2 ≤ n)
    (D : Derivation K (veroneseSubalgebra n K) (veroneseSubalgebra n K))
    (hD : ∀ a : veroneseSubalgebra n K, ∃ m : ℕ, (⇑D)^[m] a = 0) :
    (extendVeroneseDerivation n hn D).IsLocallyNilpotent := by
  rw [MvPolynomial.isLocallyNilpotent_iff_forall_X]
  exact exists_iterate_X_eq_zero n hn D hD

/-- Restricting a locally nilpotent `n`-graded derivation of `K[X_0, X_1]` to
`veroneseSubalgebra n K` yields a locally nilpotent derivation. -/
theorem isLocallyNilpotent_restrictVeroneseDerivation {K : Type*} [Field K] (n : ℕ)
    (Dtilde : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (h : IsNGradedDerivation n Dtilde)
    (hDtilde : Dtilde.IsLocallyNilpotent) :
    (restrictVeroneseDerivation n K Dtilde h).IsLocallyNilpotent := by
  intro a
  obtain ⟨m, hm⟩ := hDtilde a.1
  refine ⟨m, Subtype.ext ?_⟩
  have hiter : ∀ j : ℕ,
      ((⇑(restrictVeroneseDerivation n K Dtilde h))^[j] a : MvPolynomial (Fin 2) K) =
        (⇑Dtilde)^[j] a.1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        restrictVeroneseDerivation_apply_coe, ih]
  rw [hiter m, hm, ZeroMemClass.coe_zero]

/-- A `K`-derivation `D` of `veroneseSubalgebra n K` (`n ≥ 2`, `CharZero K`) is locally nilpotent
if and only if `extendVeroneseDerivation n hn D` is locally nilpotent on `K[X_0, X_1]`. -/
theorem isLocallyNilpotent_extendVeroneseDerivation_iff {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (hn : 2 ≤ n)
    (D : Derivation K (veroneseSubalgebra n K) (veroneseSubalgebra n K)) :
    (extendVeroneseDerivation n hn D).IsLocallyNilpotent ↔ D.IsLocallyNilpotent := by
  refine ⟨fun h a ↦ ?_, fun h ↦ isLocallyNilpotent_extendVeroneseDerivation n hn D h⟩
  have hres := isLocallyNilpotent_restrictVeroneseDerivation n (extendVeroneseDerivation n hn D)
    (isNGradedDerivation_extendVeroneseDerivation n hn D) h
  rw [restrictVeroneseDerivation_extendVeroneseDerivation] at hres
  exact hres a

end LocallyNilpotentExtension

/-! ### Non-vacuity benchmark witnesses on V_2 over Q -/

section BenchmarkWitnesses

private noncomputable def cubicShearingRat :
    Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) :=
  (X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 • pderiv (R := ℚ) (σ := Fin 2) 0

private lemma isNGradedDerivation_cubicShearingRat :
    IsNGradedDerivation 2 cubicShearingRat := by
  rw [isNGradedDerivation_iff]
  refine ⟨?_, ?_⟩
  · have heq : cubicShearingRat (X 0) = (X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 := by
      change (X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 * pderiv 0 (X 0) = X 1 ^ 3
      simp
    have h1 : (X 1 : MvPolynomial (Fin 2) ℚ) ∈ nGradedPiece 2 ℚ 1 :=
      X_one_mem_nGradedPiece_one 2 ℚ
    have h2 : (X 1 : MvPolynomial (Fin 2) ℚ) ^ 2 ∈ nGradedPiece 2 ℚ (1 + 1) := by
      rw [sq]
      exact nGradedPiece_mul 2 ℚ 1 1 h1 h1
    have hpow : (X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 ∈ nGradedPiece 2 ℚ 1 := by
      have h3 : (X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 ∈ nGradedPiece 2 ℚ (1 + (1 + 1)) := by
        rw [pow_succ']
        exact nGradedPiece_mul 2 ℚ 1 (1 + 1) h1 h2
      have hid : (1 + (1 + 1) : ZMod 2) = 1 := by decide
      rwa [hid] at h3
    rwa [heq]
  · have heq : cubicShearingRat (X 1) = 0 := by
      change (X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 * pderiv 0 (X 1) = 0
      simp
    rw [heq]
    exact (nGradedPiece 2 ℚ 1).zero_mem

/-- Non-vacuity witness: the locally nilpotent `2`-graded derivation `X_1^3 ∂_{X_0}` on
`ℚ[X_0, X_1]` restricts to a nonzero locally nilpotent derivation of `veroneseSubalgebra 2 ℚ`
whose unique extension recovers `X_1^3 ∂_{X_0}`. -/
theorem exists_nontrivial_locallyNilpotent_veroneseDerivation :
    ∃ D : Derivation ℚ (veroneseSubalgebra 2 ℚ) (veroneseSubalgebra 2 ℚ),
      D ≠ 0 ∧ D.IsLocallyNilpotent ∧
        extendVeroneseDerivation 2 le_rfl D =
          ((X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 • pderiv (R := ℚ) (σ := Fin 2) 0) ∧
        (extendVeroneseDerivation 2 le_rfl D).IsLocallyNilpotent := by
  let D := restrictVeroneseDerivation 2 ℚ cubicShearingRat isNGradedDerivation_cubicShearingRat
  have hlnp : cubicShearingRat.IsLocallyNilpotent := by
    rw [MvPolynomial.isLocallyNilpotent_iff_forall_X]
    intro k
    fin_cases k
    · refine ⟨2, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_one]
      change (X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 *
        pderiv 0 ((X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 * pderiv 0 (X 0)) = 0
      simp
    · refine ⟨1, ?_⟩
      change (X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 * pderiv 0 (X 1) = 0
      simp
  have hD_lnp : D.IsLocallyNilpotent :=
    isLocallyNilpotent_restrictVeroneseDerivation 2 cubicShearingRat
      isNGradedDerivation_cubicShearingRat hlnp
  have hext : extendVeroneseDerivation 2 le_rfl D = cubicShearingRat :=
    (extendVeroneseDerivation_eq_of_restrict_eq 2 le_rfl D cubicShearingRat
      isNGradedDerivation_cubicShearingRat rfl).symm
  refine ⟨D, ?_, hD_lnp, hext, ?_⟩
  · intro h0
    have hX02 := congr_arg Subtype.val
      (DFunLike.congr_fun h0 (veroneseGen 2 ℚ 0 (Nat.zero_le 2)))
    rw [restrictVeroneseDerivation_apply_coe, veroneseGen_zero_coe] at hX02
    have hval : cubicShearingRat ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 2) =
        2 • ((X 0 : MvPolynomial (Fin 2) ℚ) * X 1 ^ 3) := by
      rw [cubicShearingRat.leibniz_pow, smul_eq_mul]
      have h1 : cubicShearingRat (X 0) = (X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 := by
        change (X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 * pderiv 0 (X 0) = X 1 ^ 3
        simp
      rw [h1]
      simp [nsmul_eq_mul]
    rw [hval] at hX02
    have hev := congr_arg (eval ![1, 1]) hX02
    simp at hev
  · rwa [hext]

end BenchmarkWitnesses

end Papers.arxiv_2210_12781
