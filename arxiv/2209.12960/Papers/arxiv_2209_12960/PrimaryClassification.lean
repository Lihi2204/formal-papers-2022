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

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2209_12960.CompactnessNoetherian
public import Papers.arxiv_2209_12960.PrimarySobriety

import PaperLib.RingTheory.Localization.TotalFractions
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Classification of Noetherian Rings with Spectral Primary Ideal Space

This module proves the full Noetherian classification theorem for the space
`Papers.arxiv_2209_12960.prmSet R` of primary ideals endowed with the subspace coarse lower
topology, together with concrete positive and negative benchmarks on Noetherian rings:

- Equivalence of quasi-sobriety of `Papers.arxiv_2209_12960.prmSet R`, spectrality of `prmSet R`,
  and direct product decompositions of `R` into finitely many zero-dimensional commutative rings
  and one-dimensional integral domains (`Papers.arxiv_2209_12960.prmSet_noetherian_tfae`,
  `Papers.arxiv_2209_12960.quasiSober_prmSet_iff_spectralSpace_prmSet`,
  `Papers.arxiv_2209_12960.spectralSpace_prmSet_iff_exists_ringEquiv_pi`).
- Concrete positive witness on the mixed Noetherian product `ℤ × ZMod 4` of a one-dimensional
  integral domain and a non-reduced zero-dimensional ring
  (`Papers.arxiv_2209_12960.quasiSober_prmSet_int_prod_zmod_four`,
  `Papers.arxiv_2209_12960.spectralSpace_prmSet_int_prod_zmod_four`).
- Concrete negative sharpness witnesses refuting sobriety and spectrality of `prmSet R` on the
  two-dimensional Noetherian domain `ℤ[X]`
  (`Papers.arxiv_2209_12960.not_quasiSober_prmSet_polynomial_int`,
  `Papers.arxiv_2209_12960.not_spectralSpace_prmSet_polynomial_int`) and on the one-dimensional
  non-reduced ring `ℤ[X] ⧸ (X ^ 2)` with a unique minimal prime ideal
  (`Papers.arxiv_2209_12960.not_quasiSober_prmSet_int_dual_numbers`,
  `Papers.arxiv_2209_12960.not_spectralSpace_prmSet_int_dual_numbers`).

## Main declarations

- `Papers.arxiv_2209_12960.prmSet_noetherian_tfae`
- `Papers.arxiv_2209_12960.quasiSober_prmSet_iff_spectralSpace_prmSet`
- `Papers.arxiv_2209_12960.spectralSpace_prmSet_iff_exists_ringEquiv_pi`
- `Papers.arxiv_2209_12960.quasiSober_prmSet_int_prod_zmod_four`,
  `Papers.arxiv_2209_12960.spectralSpace_prmSet_int_prod_zmod_four`
- `Papers.arxiv_2209_12960.not_quasiSober_prmSet_polynomial_int`,
  `Papers.arxiv_2209_12960.not_spectralSpace_prmSet_polynomial_int`
- `Papers.arxiv_2209_12960.not_quasiSober_prmSet_int_dual_numbers`,
  `Papers.arxiv_2209_12960.not_spectralSpace_prmSet_int_dual_numbers`

## Source correspondence

- `ideal_spectral_spaces.tex` (`arXiv:2209.12960v2`, Section 4.5):
  - Final classification theorem (`(1) ↔ (2) ↔ (3)`):
    `Papers.arxiv_2209_12960.prmSet_noetherian_tfae`,
    `Papers.arxiv_2209_12960.quasiSober_prmSet_iff_spectralSpace_prmSet`,
    `Papers.arxiv_2209_12960.spectralSpace_prmSet_iff_exists_ringEquiv_pi`
-/

@[expose] public section

universe u

namespace Papers.arxiv_2209_12960

open scoped Papers.arxiv_2209_12960

section Classification

/-- Over a Noetherian commutative ring `R`, the following three conditions are equivalent:
1. the space `prmSet R` of primary ideals is quasi-sober;
2. the space `prmSet R` of primary ideals is a spectral space;
3. `R` is isomorphic to a finite direct product of zero-dimensional commutative rings and
   one-dimensional integral domains. -/
theorem prmSet_noetherian_tfae (R : Type u) [CommRing R] [IsNoetherianRing R] :
    List.TFAE
      [QuasiSober (prmSet R),
        SpectralSpace (prmSet R),
        ∃ (n : ℕ) (S : Fin n → Type u) (_ : ∀ i, CommRing (S i)),
          Nonempty (R ≃+* ∀ i, S i) ∧
            ∀ i, ringKrullDim (S i) = 0 ∨ (IsDomain (S i) ∧ ringKrullDim (S i) = 1)] := by
  tfae_have 1 ↔ 2 := (spectralSpace_iff_quasiSober (prmSet R)).symm
  tfae_have 1 ↔ 3 := quasiSober_prmSet_iff_exists_ringEquiv_pi
  tfae_finish

/-- Over a Noetherian commutative ring `R`, the space `prmSet R` of primary ideals is
quasi-sober if and only if it is a spectral space. -/
theorem quasiSober_prmSet_iff_spectralSpace_prmSet {R : Type u} [CommRing R] [IsNoetherianRing R] :
    QuasiSober (prmSet R) ↔ SpectralSpace (prmSet R) :=
  (prmSet_noetherian_tfae R).out 1 2

/-- Over a Noetherian commutative ring `R`, the space `prmSet R` of primary ideals is a
spectral space if and only if `R` is isomorphic to a finite direct product of zero-dimensional
commutative rings and one-dimensional integral domains. -/
theorem spectralSpace_prmSet_iff_exists_ringEquiv_pi {R : Type u} [CommRing R]
    [IsNoetherianRing R] :
    SpectralSpace (prmSet R) ↔
      ∃ (n : ℕ) (S : Fin n → Type u) (_ : ∀ i, CommRing (S i)),
        Nonempty (R ≃+* ∀ i, S i) ∧
          ∀ i, ringKrullDim (S i) = 0 ∨ (IsDomain (S i) ∧ ringKrullDim (S i) = 1) :=
  (prmSet_noetherian_tfae R).out 2 3

end Classification

section Benchmarks

private lemma ringKrullDim_int_eq_one : ringKrullDim ℤ = 1 :=
  IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField

private lemma ringKrullDim_zmod_four_eq_zero : ringKrullDim (ZMod 4) = 0 := by
  have : Fact (1 < 4) := ⟨by decide⟩
  have h0 : Ring.KrullDimLE 0 (ZMod 4) := inferInstance
  exact ringKrullDimZero_iff_ringKrullDim_eq_zero.mp h0

private def intProdZModFourFactor : Fin 2 → Type
  | 0 => ℤ
  | 1 => ZMod 4

private instance instCommRingIntProdZModFourFactor : ∀ i : Fin 2, CommRing (intProdZModFourFactor i)
  | 0 => inferInstanceAs (CommRing ℤ)
  | 1 => inferInstanceAs (CommRing (ZMod 4))

/-- The space `prmSet (ℤ × ZMod 4)` of primary ideals of the mixed Noetherian product
`ℤ × ZMod 4` is quasi-sober. -/
theorem quasiSober_prmSet_int_prod_zmod_four : QuasiSober (prmSet (ℤ × ZMod 4)) := by
  rw [quasiSober_prmSet_iff_exists_ringEquiv_pi]
  refine ⟨2, intProdZModFourFactor, inferInstance,
    ⟨(RingEquiv.piFinTwo intProdZModFourFactor).symm⟩, ?_⟩
  intro i
  fin_cases i
  · exact Or.inr ⟨inferInstanceAs (IsDomain ℤ), ringKrullDim_int_eq_one⟩
  · exact Or.inl ringKrullDim_zmod_four_eq_zero

/-- The space `prmSet (ℤ × ZMod 4)` of primary ideals of the mixed Noetherian product
`ℤ × ZMod 4` is a spectral space. -/
theorem spectralSpace_prmSet_int_prod_zmod_four : SpectralSpace (prmSet (ℤ × ZMod 4)) :=
  quasiSober_prmSet_iff_spectralSpace_prmSet.mp quasiSober_prmSet_int_prod_zmod_four

/-- Sharpness of the Krull-dimension bound: the space `prmSet (Polynomial ℤ)` of primary
ideals of the two-dimensional Noetherian integral domain `ℤ[X]` is not quasi-sober. -/
theorem not_quasiSober_prmSet_polynomial_int : ¬ QuasiSober (prmSet (Polynomial ℤ)) := by
  intro hsober
  have hle : ringKrullDim (Polynomial ℤ) ≤ 1 := ringKrullDim_le_one_of_quasiSober_prmSet hsober
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_int_eq_one] at hle
  exact absurd hle (by decide)

/-- Sharpness of the Krull-dimension bound: the space `prmSet (Polynomial ℤ)` of primary
ideals of the two-dimensional Noetherian integral domain `ℤ[X]` is not a spectral space. -/
theorem not_spectralSpace_prmSet_polynomial_int : ¬ SpectralSpace (prmSet (Polynomial ℤ)) :=
  mt quasiSober_prmSet_iff_spectralSpace_prmSet.mpr not_quasiSober_prmSet_polynomial_int

private lemma isPrime_span_X_polynomial_int :
    (Ideal.span ({(Polynomial.X : Polynomial ℤ)} : Set (Polynomial ℤ))).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨fun htop ↦ ?_, fun {f g} hfg ↦ ?_⟩
  · have h1 := Ideal.mem_span_singleton.mp ((Ideal.eq_top_iff_one _).mp htop)
    have hdeg := Polynomial.natDegree_le_of_dvd h1 one_ne_zero
    simp at hdeg
  · rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff] at hfg ⊢
    rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
    rw [Polynomial.mul_coeff_zero] at hfg
    exact mul_eq_zero.mp hfg

/-- Sharpness of the integral-domain requirement in dimension `1`: for the one-dimensional
Noetherian ring `ℤ[X] ⧸ (X ^ 2)` with a unique minimal prime ideal and nonzero nilpotents, the
space of primary ideals is not quasi-sober. -/
theorem not_quasiSober_prmSet_int_dual_numbers :
    ¬ QuasiSober (prmSet (Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2})) := by
  intro hsober
  let p : Ideal (Polynomial ℤ) := Ideal.span {(Polynomial.X : Polynomial ℤ)}
  let I : Ideal (Polynomial ℤ) := Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2}
  have hIp : I = p ^ 2 := (Ideal.span_singleton_pow (Polynomial.X : Polynomial ℤ) 2).symm
  have hp_prime : p.IsPrime := isPrime_span_X_polynomial_int
  have hdim : ringKrullDim (Polynomial ℤ ⧸ I) = 1 := by
    rw [hIp, Ideal.ringKrullDim_quotient_pow p (by decide)]
    have hX : p = Ideal.span {Polynomial.X - Polynomial.C (0 : ℤ)} := by simp [p]
    rw [hX,
      ringKrullDim_eq_of_ringEquiv
        (Polynomial.quotientSpanXSubCAlgEquiv (0 : ℤ)).toRingEquiv]
    exact ringKrullDim_int_eq_one
  have hmin_I : I.minimalPrimes = {p} := by
    ext q
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hq
      have hp_le_q : p ≤ q := by
        rw [Ideal.span_singleton_le_iff_mem]
        exact hq.1.1.mem_of_pow_mem 2 (hq.1.2 (Ideal.mem_span_singleton_self _))
      exact le_antisymm
        (hq.2 ⟨hp_prime, hIp ▸ Ideal.pow_le_self (by decide)⟩ hp_le_q) hp_le_q
    · rintro rfl
      refine ⟨⟨hp_prime, hIp ▸ Ideal.pow_le_self (by decide)⟩, fun q hq _ ↦ ?_⟩
      rw [Ideal.span_singleton_le_iff_mem]
      exact hq.1.mem_of_pow_mem 2 (hq.2 (Ideal.mem_span_singleton_self _))
  have huniq : ∃! q : Ideal (Polynomial ℤ ⧸ I), q ∈ minimalPrimes (Polynomial ℤ ⧸ I) := by
    have hp_mem : p ∈ I.minimalPrimes := by simp [hmin_I]
    rw [Ideal.minimalPrimes_eq_comap] at hp_mem
    obtain ⟨q₁, hq₁, hq₁_eq⟩ := hp_mem
    refine ⟨q₁, hq₁, fun q₂ hq₂ ↦ ?_⟩
    apply Ideal.comap_injective_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have hmem₂ : Ideal.comap (Ideal.Quotient.mk I) q₂ ∈ I.minimalPrimes := by
      rw [Ideal.minimalPrimes_eq_comap]
      exact ⟨q₂, hq₂, rfl⟩
    rw [hmin_I, Set.mem_singleton_iff] at hmem₂
    exact hmem₂.trans hq₁_eq.symm
  have hdom : IsDomain (Polynomial ℤ ⧸ I) :=
    isDomain_of_quasiSober_prmSet_of_existsUnique_minimalPrimes hdim huniq hsober
  let xbar : Polynomial ℤ ⧸ I := Ideal.Quotient.mk I Polynomial.X
  have hx_sq : xbar * xbar = 0 := by
    change Ideal.Quotient.mk I (Polynomial.X * Polynomial.X) = 0
    rw [← sq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hx_zero : xbar = 0 := (mul_self_eq_zero (M₀ := Polynomial ℤ ⧸ I)).mp hx_sq
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx_zero
  have hdeg := Polynomial.natDegree_le_of_dvd hx_zero Polynomial.X_ne_zero
  simp at hdeg

/-- Sharpness of the integral-domain requirement in dimension `1`: for the one-dimensional
Noetherian ring `ℤ[X] ⧸ (X ^ 2)`, the space of primary ideals is not a spectral space. -/
theorem not_spectralSpace_prmSet_int_dual_numbers :
    ¬ SpectralSpace (prmSet (Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2})) :=
  mt quasiSober_prmSet_iff_spectralSpace_prmSet.mpr not_quasiSober_prmSet_int_dual_numbers

end Benchmarks

end Papers.arxiv_2209_12960
