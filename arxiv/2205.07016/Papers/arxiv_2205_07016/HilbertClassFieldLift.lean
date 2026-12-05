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
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Papers.arxiv_2205_07016.HilbertClassFieldTower
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.NumberTheory.NumberField.Inertia
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.RingTheory.Unramified.AlgEquiv

/-!
# Sharp Real Cyclotomic Class-Number Divisibility

This module builds on `Papers.«arxiv-2205.07016».HilbertClassFieldTower` to formalize in Lean
with standard Lean axioms the sharp repaired version of Section 1 (`Lemma \ref{l2}`) of Om
Prakash, *"A note on the class number of certain real cyclotomic fields"* (`arXiv:2205.07016v1`).

## Main declarations

- `Papers.«arxiv-2205.07016».classNumber_quadraticAlgebra_dvd_two_pow_mul_realCyclotomic`: for any
  squarefree `d > 1` with `d ≡ 3 (mod 4)` and `ω(d)` distinct prime factors,
  `classNumber (ℚ(√d)) ∣ 2 ^ (ω(d) - 1) * classNumber (ℚ(ζ_{4d})⁺)`.
- `Papers.«arxiv-2205.07016».classNumber_quadraticAlgebra_dvd_realCyclotomic_of_prime` and
  `Papers.«arxiv-2205.07016».one_lt_classNumber_realCyclotomic_of_lt`: when `d` is prime
  (`ω(d) = 1`), `classNumber (ℚ(√d)) ∣ classNumber (ℚ(ζ_{4d})⁺)`; in general,
  `2 ^ (ω(d) - 1) < classNumber (ℚ(√d))` forces `1 < classNumber (ℚ(ζ_{4d})⁺)`.

## Source correspondence

- `main.tex` (`arXiv:2205.07016v1`):
  - Section 1 (`Lemma \ref{l2}` and its genus-field lift):
    `classNumber_quadraticAlgebra_dvd_two_pow_mul_realCyclotomic`,
    `classNumber_quadraticAlgebra_dvd_realCyclotomic_of_prime`,
    `one_lt_classNumber_realCyclotomic_of_lt`.

## Formalization notes

- Section 1 (`Lemma \ref{l2}` of `arXiv:2205.07016v1`) asserts that `h(ℚ(√d)) ∣ h_{4d}^+` for
  every integer `d > 0` with `φ(d) > 4`, omitting the genus-field intersection factor
  `[H_K ⊓ ℚ(ζ_{4d})⁺ : K] ∣ 2 ^ (ω(d) - 1)` when `d` has multiple prime factors (for example,
  at `d = 15` where `φ(15) = 8 > 4`, `h(ℚ(√15)) = 2`, and `h_{60}^+ = 1`). The sharp repaired
  statement `classNumber_quadraticAlgebra_dvd_two_pow_mul_realCyclotomic` includes the factor
  `2 ^ (ω(d) - 1)` and recovers `h(ℚ(√d)) ∣ h_{4d}^+` whenever `d` is prime.
-/

@[expose] public section

namespace Papers.arxiv_2205_07016

open IntermediateField IsDedekindDomain NumberField
open scoped NumberField

/-! ### Sharp Repaired Cyclotomic Divisibility and Corollaries -/

private noncomputable def primeOverNat
    (F : Type) [Field F] [NumberField F] (p : ℕ) (hp : p.Prime) : Ideal (𝓞 F) :=
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hp_int.ne_zero).mpr hp_int
  (Classical.arbitrary ((Ideal.span {(p : ℤ)}).primesOver (B := 𝓞 F))).1

private theorem primeOverNat_isPrime
    (F : Type) [Field F] [NumberField F] (p : ℕ) (hp : p.Prime) :
    (primeOverNat F p hp).IsPrime := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hp_int.ne_zero).mpr hp_int
  exact (Classical.arbitrary ((Ideal.span {(p : ℤ)}).primesOver (B := 𝓞 F))).2.1

private theorem primeOverNat_liesOver
    (F : Type) [Field F] [NumberField F] (p : ℕ) (hp : p.Prime) :
    (primeOverNat F p hp).LiesOver (Ideal.span {(p : ℤ)}) := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hp_int.ne_zero).mpr hp_int
  exact (Classical.arbitrary ((Ideal.span {(p : ℤ)}).primesOver (B := 𝓞 F))).2.2

private noncomputable def inertiaOverNat
    (F : Type) [Field F] [NumberField F] (p : ℕ) : Subgroup (F ≃ₐ[ℚ] F) :=
  if hp : p.Prime then (primeOverNat F p hp).inertia (F ≃ₐ[ℚ] F) else ⊥

private theorem inertiaOverNat_eq_of_prime
    (F : Type) [Field F] [NumberField F] (p : ℕ) (hp : p.Prime) :
    inertiaOverNat F p = (primeOverNat F p hp).inertia (F ≃ₐ[ℚ] F) := by
  dsimp only [inertiaOverNat]
  split_ifs
  rfl

private theorem card_dvd_two_pow_of_biSup_eq_top
    {G : Type*} [Group G] [IsMulCommutative G]
    (S : Finset ℕ) (H : ℕ → Subgroup G)
    (htop : ⨆ p ∈ S, H p = ⊤) (hcard : ∀ p ∈ S, Nat.card (H p) ∣ 2) :
    Nat.card G ∣ 2 ^ S.card := by
  classical
  have hgen : ∀ T : Finset ℕ, (∀ p ∈ T, Nat.card (H p) ∣ 2) →
      Nat.card ↥(⨆ p ∈ T, H p) ∣ 2 ^ T.card := by
    intro T
    induction T using Finset.induction with
    | empty => intro _; simp
    | insert p T hp ih =>
      intro hT
      rw [Finset.iSup_insert, Finset.card_insert_of_notMem hp, pow_succ']
      let K_T := ⨆ q ∈ T, H q
      have hcard_mul :
          K_T.relIndex (H p ⊔ K_T) * Nat.card K_T = Nat.card ↥(H p ⊔ K_T) := by
        have h := Subgroup.relIndex_mul_card K_T (H p ⊔ K_T)
        rwa [inf_of_le_left le_sup_right] at h
      have hrel_dvd : K_T.relIndex (H p ⊔ K_T) ∣ 2 := by
        rw [Subgroup.relIndex_sup_right]
        exact dvd_trans (Subgroup.relIndex_dvd_card K_T (H p))
          (hT p (Finset.mem_insert_self p T))
      have ih_dvd := ih fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
      rw [← hcard_mul]
      exact mul_dvd_mul hrel_dvd ih_dvd
  have htop_card : Nat.card ↥(⨆ p ∈ S, H p) = Nat.card G := by
    rw [htop]
    exact Nat.card_congr (Equiv.Set.univ G)
  rw [← htop_card]
  exact hgen S hcard

private theorem isCyclotomicExtension_top_over_four
    (d : ℕ) (hd1 : 1 < d) (hd4 : d % 4 = 3)
    (F : Type) [Field F] [Algebra ℚ F] [IsCyclotomicExtension {4 * d} ℚ F] :
    have : NeZero (4 * d) := ⟨by omega⟩
    let ζ := IsCyclotomicExtension.zeta (4 * d) ℚ F
    let F₄ : IntermediateField ℚ F := IntermediateField.adjoin ℚ {ζ ^ d}
    IsCyclotomicExtension {d} F₄ F := by
  intro hne4d ζ F₄
  have : NeZero d := ⟨by omega⟩
  let _ : IsScalarTower ℚ F₄ F := IsScalarTower.of_algebraMap_eq fun _ ↦ by simp
  have hζ := IsCyclotomicExtension.zeta_spec (4 * d) ℚ F
  have hζd : IsPrimitiveRoot (ζ ^ 4) d := hζ.pow (by omega) rfl
  refine ⟨fun {n} hn _ ↦ ?_, fun x ↦ ?_⟩
  · rw [Set.mem_singleton_iff] at hn
    subst hn
    exact ⟨ζ ^ 4, hζd⟩
  · let S := Algebra.adjoin F₄ {b : F | ∃ n : ℕ, n ∈ ({d} : Set ℕ) ∧ n ≠ 0 ∧ b ^ n = 1}
    have hζd_mem : ζ ^ 4 ∈ S :=
      Algebra.subset_adjoin ⟨d, Set.mem_singleton d, by omega, hζd.pow_eq_one⟩
    have hζ4_mem : ζ ^ d ∈ S :=
      Subalgebra.algebraMap_mem S
        ⟨ζ ^ d, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
    have hcop : Nat.Coprime 4 d := by
      rw [Nat.Coprime, Nat.gcd_rec, hd4]
      decide
    let a : ℕ := ((4 : ZMod d)⁻¹).val
    have ha_mod : (4 * a) % d = 1 := by
      have hu : IsUnit (4 : ZMod d) := (ZMod.unitOfCoprime 4 hcop).isUnit
      have hmulZ : (4 : ZMod d) * (a : ZMod d) = 1 := by
        simpa [a] using ZMod.mul_inv_of_unit 4 hu
      have hcast : ((4 * a : ℕ) : ZMod d) = ((1 : ℕ) : ZMod d) := by
        simpa [Nat.cast_mul] using hmulZ
      rw [ZMod.natCast_eq_natCast_iff'] at hcast
      simpa [Nat.mod_eq_of_lt hd1] using hcast
    let b : ℕ := (4 * a) / d
    have hab : 4 * a = 1 + d * b := by
      have hdiv := Nat.div_add_mod (4 * a) d
      rw [ha_mod] at hdiv
      dsimp only [b]
      omega
    have hζ_eq : ζ = (ζ ^ 4) ^ a * (ζ ^ d) ^ (3 * b) := by
      calc
        ζ = ζ * (ζ ^ (4 * d)) ^ b := by rw [hζ.pow_eq_one, one_pow, mul_one]
        _ = ζ ^ (1 + 4 * d * b) := by ring
        _ = ζ ^ (4 * a + d * (3 * b)) := by rw [hab]; ring_nf
        _ = (ζ ^ 4) ^ a * (ζ ^ d) ^ (3 * b) := by ring
    have hζ_mem : ζ ∈ S := by
      rw [hζ_eq]
      exact S.mul_mem (S.pow_mem hζd_mem a) (S.pow_mem hζ4_mem (3 * b))
    have htopQ : Algebra.adjoin ℚ {ζ} = ⊤ :=
      IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
    have hleQ : Algebra.adjoin ℚ {ζ} ≤ S.restrictScalars ℚ :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr hζ_mem)
    exact hleQ (htopQ ▸ Algebra.mem_top)

private theorem iSup_inertia_odd_primeFactors_sup_conj_eq_top
    (d : ℕ) (hd1 : 1 < d) (hd4 : d % 4 = 3)
    (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {4 * d} ℚ F] :
    have : NeZero (4 * d) := ⟨by omega⟩
    let c := (IsCyclotomicExtension.Rat.galEquivZMod (4 * d) F).symm (-1)
    Subgroup.zpowers c ⊔ ⨆ p ∈ d.primeFactors, inertiaOverNat F p = ⊤ := by
  classical
  intro hne4d c
  have : IsAbelianGalois ℚ F := IsCyclotomicExtension.isAbelianGalois {4 * d} ℚ F
  let Γ := (F ≃ₐ[ℚ] F)
  let J : Subgroup Γ := ⨆ p ∈ d.primeFactors, inertiaOverNat F p
  let ζ := IsCyclotomicExtension.zeta (4 * d) ℚ F
  have hζ := IsCyclotomicExtension.zeta_spec (4 * d) ℚ F
  have hζ4 : IsPrimitiveRoot (ζ ^ d) 4 := hζ.pow (by omega) (mul_comm 4 d)
  let F₄ : IntermediateField ℚ F := IntermediateField.adjoin ℚ {ζ ^ d}
  have : IsCyclotomicExtension {4} ℚ F₄ :=
    hζ4.intermediateField_adjoin_isCyclotomicExtension (K := ℚ)
  have : NumberField F₄ := NumberField.of_module_finite ℚ F₄
  let _ : IsScalarTower ℚ F₄ F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hJ_le_F4 : J ≤ F₄.fixingSubgroup := by
    refine iSup₂_le fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [inertiaOverNat_eq_of_prime F p hp_prime]
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    let _ : (Ideal.span {(p : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime hp_int.ne_zero).mpr hp_int
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h2d : 2 ∣ d := Nat.dvd_of_mem_primeFactors hp
      omega
    let Qp := primeOverNat F p hp_prime
    have : Qp.IsPrime := primeOverNat_isPrime F p hp_prime
    have : Qp.LiesOver (Ideal.span {(p : ℤ)}) := primeOverNat_liesOver F p hp_prime
    set p_rat : Ideal (𝓞 ℚ) := Qp.under (𝓞 ℚ)
    have : p_rat.IsPrime := Ideal.IsPrime.under (𝓞 ℚ) Qp
    have : (Qp.under (𝓞 F₄)).LiesOver p_rat := ⟨rfl⟩
    have hnot4 : (4 : 𝓞 ℚ) ∉ p_rat := by
      intro hmem
      have hZ : (4 : ℤ) ∈ Qp.under ℤ := by
        have h1 : (algebraMap ℤ (𝓞 ℚ) 4 : 𝓞 ℚ) = (4 : 𝓞 ℚ) := rfl
        have h2 : (algebraMap ℤ (𝓞 ℚ) 4) ∈ p_rat := h1 ▸ hmem
        rw [Ideal.mem_comap, ← IsScalarTower.algebraMap_apply ℤ (𝓞 ℚ) (𝓞 F)] at h2
        exact h2
      rw [← Ideal.LiesOver.over (P := Qp) (p := Ideal.span {(p : ℤ)}),
        Ideal.mem_span_singleton] at hZ
      have hdvdN : p ∣ 4 := Int.natCast_dvd.mp hZ
      rcases (Nat.dvd_prime Nat.prime_two).mp (hp_prime.dvd_of_dvd_pow (n := 2) hdvdN) with
        h1 | rfl
      · exact absurd h1 hp_prime.ne_one
      · exact hp2 rfl
    have hunr_under : Algebra.IsUnramifiedAt (𝓞 ℚ) (Qp.under (𝓞 F₄)) :=
      IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem F₄ 4 hnot4 (Qp.under (𝓞 F₄))
    have hfix4 : fixedField F₄.fixingSubgroup = F₄ := IsGalois.fixedField_fixingSubgroup F₄
    have hram_fix :
        (Qp.under (𝓞 (fixedField F₄.fixingSubgroup))).ramificationIdx (𝓞 ℚ) = 1 := by
      let E_4 := fixedField F₄.fixingSubgroup
      have : FiniteDimensional ℚ E_4 :=
        Module.Finite.of_injective E_4.val.toLinearMap E_4.val.injective
      have : NumberField E_4 := NumberField.of_module_finite ℚ E_4
      let e4 : E_4 ≃ₐ[ℚ] F₄ := IntermediateField.equivOfEq hfix4
      let ψ4 := NumberField.RingOfIntegers.mapRingEquiv e4.toRingEquiv
      have hmap : (Qp.under (𝓞 E_4)).map ψ4 = Qp.under (𝓞 F₄) := by
        rw [← Ideal.comap_symm]
        ext x
        simp only [Ideal.mem_comap]
        rfl
      have hunr_fix : Algebra.IsUnramifiedAt (𝓞 ℚ) (Qp.under (𝓞 E_4)) :=
        ((NumberField.RingOfIntegers.mapAlgEquiv e4).isUnramifiedAt_iff_of_eq_comap
          (hmap ▸ Ideal.comap_map_of_bijective _
            (NumberField.RingOfIntegers.mapAlgEquiv e4).bijective).symm).mpr hunr_under
      exact Ideal.ramificationIdx_eq_one (Qp.under (𝓞 E_4)) (𝓞 ℚ)
    exact (Ideal.ramificationIdx_under_fixedField_eq_one_iff Qp F₄.fixingSubgroup).mp hram_fix
  let F_J : IntermediateField ℚ F := IntermediateField.fixedField J
  have hF4_le_FJ : F₄ ≤ F_J :=
    (IntermediateField.le_fixedField_iff_le_fixingSubgroup (K := F₄) (H := J)).mpr hJ_le_F4
  let E_J : IntermediateField F₄ F :=
    { carrier := F_J
      mul_mem' := fun hx hy ↦ F_J.mul_mem hx hy
      one_mem' := F_J.one_mem
      add_mem' := fun hx hy ↦ F_J.add_mem hx hy
      zero_mem' := F_J.zero_mem
      inv_mem' := fun hx ↦ F_J.inv_mem' hx
      algebraMap_mem' := fun x ↦ hF4_le_FJ x.2 }
  have : FiniteDimensional ℚ E_J :=
    Module.Finite.of_injective (E_J.val.restrictScalars ℚ).toLinearMap
      (E_J.val.restrictScalars ℚ).injective
  have : NumberField E_J := NumberField.of_module_finite ℚ E_J
  have : IsAbelianGalois F₄ F := inferInstance
  have : IsAbelianGalois F₄ E_J := inferInstance
  have hcyc_d : IsCyclotomicExtension {d} F₄ F :=
    isCyclotomicExtension_top_over_four d hd1 hd4 F
  have hfin_EJ : ∀ w : HeightOneSpectrum (𝓞 E_J), Algebra.IsUnramifiedAt (𝓞 F₄) w.asIdeal := by
    intro w
    obtain ⟨⟨Q, hQprime, hQw⟩⟩ := w.asIdeal.nonempty_primesOver (S := 𝓞 F)
    have : Q.IsPrime := hQprime
    have : Q.LiesOver w.asIdeal := hQw
    have hQne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q
    have hQmax : Q.IsMaximal := hQprime.isMaximal hQne
    let q := Ideal.absNorm (Q.under ℤ)
    have hq_prime : q.Prime := by
      rw [Int.prime_absNorm, Ideal.prime_iff_isPrime (Ideal.IsIntegral.under_ne_bot ℤ hQne)]
      infer_instance
    have hq_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
    let _ : (Ideal.span {(q : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime hq_int.ne_zero).mpr hq_int
    have hQ_over : Q.LiesOver (Ideal.span {(q : ℤ)}) :=
      ⟨by rw [Int.ideal_span_absNorm_eq_self]⟩
    by_cases hq2 : q = 2
    · have hnotd : (d : 𝓞 F₄) ∉ Q.under (𝓞 F₄) := by
        intro hdmem
        have hdZ : (d : ℤ) ∈ Q.under ℤ := by
          have h1 : (algebraMap ℤ (𝓞 F₄) (d : ℤ) : 𝓞 F₄) = (d : 𝓞 F₄) :=
            map_natCast (algebraMap ℤ (𝓞 F₄)) d
          have h2 : algebraMap ℤ (𝓞 F₄) (d : ℤ) ∈ Q.under (𝓞 F₄) := h1 ▸ hdmem
          rw [Ideal.mem_comap, ← IsScalarTower.algebraMap_apply ℤ (𝓞 F₄) (𝓞 F)] at h2
          exact h2
        rw [← Ideal.LiesOver.over (P := Q) (p := Ideal.span {(q : ℤ)}), Ideal.mem_span_singleton,
          hq2] at hdZ
        have : 2 ∣ d := Int.natCast_dvd.mp hdZ
        omega
      have hunrQ : Algebra.IsUnramifiedAt (𝓞 F₄) Q :=
        IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem (K := F₄) F d hnotd Q
      have hramQ : Q.ramificationIdx (𝓞 F₄) = 1 := Ideal.ramificationIdx_eq_one Q (𝓞 F₄)
      have htower := Ideal.ramificationIdx_tower (R := 𝓞 F₄) w.asIdeal Q
      rw [hramQ] at htower
      exact Ideal.ramificationIdx_eq_one_iff.mp (Nat.eq_one_of_mul_eq_one_right htower.symm)
    · have hQ_inertia : Q.inertia Γ ≤ J := by
        by_cases hqd : q ∣ d
        · have hqmem : q ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hqd, by omega⟩
          have : (primeOverNat F q hq_prime).IsPrime := primeOverNat_isPrime F q hq_prime
          have : (primeOverNat F q hq_prime).LiesOver (Ideal.span {(q : ℤ)}) :=
            primeOverNat_liesOver F q hq_prime
          rw [Ideal.inertia_eq_of_liesOver (Ideal.span {(q : ℤ)}) Q (primeOverNat F q hq_prime) Γ,
            ← inertiaOverNat_eq_of_prime F q hq_prime]
          exact le_iSup_of_le q (le_iSup_of_le hqmem le_rfl)
        · have hnot4d : ((4 * d : ℕ) : 𝓞 ℚ) ∉ Q.under (𝓞 ℚ) := by
            intro hmem
            have hZ : ((4 * d : ℕ) : ℤ) ∈ Q.under ℤ := by
              have h1 :
                  (algebraMap ℤ (𝓞 ℚ) ((4 * d : ℕ) : ℤ) : 𝓞 ℚ) = ((4 * d : ℕ) : 𝓞 ℚ) :=
                map_natCast (algebraMap ℤ (𝓞 ℚ)) (4 * d)
              have h2 : algebraMap ℤ (𝓞 ℚ) ((4 * d : ℕ) : ℤ) ∈ Q.under (𝓞 ℚ) := h1 ▸ hmem
              rw [Ideal.mem_comap, ← IsScalarTower.algebraMap_apply ℤ (𝓞 ℚ) (𝓞 F)] at h2
              exact h2
            rw [← Ideal.LiesOver.over (P := Q) (p := Ideal.span {(q : ℤ)}),
              Ideal.mem_span_singleton] at hZ
            have hdvdN : q ∣ 4 * d := Int.natCast_dvd.mp hZ
            rcases hq_prime.dvd_mul.mp hdvdN with hq4 | hqd'
            · rcases (Nat.dvd_prime Nat.prime_two).mp
                (hq_prime.dvd_of_dvd_pow (n := 2) hq4) with h1 | h2
              · exact absurd h1 hq_prime.ne_one
              · exact hq2 h2
            · exact hqd hqd'
          have : Q.LiesOver (Q.under (𝓞 ℚ)) := ⟨rfl⟩
          have hunrQ : Algebra.IsUnramifiedAt (𝓞 ℚ) Q :=
            IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem (K := ℚ) F (4 * d) hnot4d Q
          rw [(Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := ℚ) Q).mp hunrQ]
          exact bot_le
      have hram_FJ : (Q.under (𝓞 F_J)).ramificationIdx (𝓞 ℚ) = 1 :=
        (Ideal.ramificationIdx_under_fixedField_eq_one_iff Q J).mpr hQ_inertia
      have hram_w : w.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
        have : NumberField F_J := NumberField.of_module_finite ℚ F_J
        let eEF : E_J ≃ₐ[ℚ] F_J :=
          { toFun := fun x ↦ ⟨x.1, x.2⟩
            invFun := fun x ↦ ⟨x.1, x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            commutes' := fun _ ↦ rfl }
        have hunr_FJ : Algebra.IsUnramifiedAt (𝓞 ℚ) (Q.under (𝓞 F_J)) :=
          Ideal.ramificationIdx_eq_one_iff.mp hram_FJ
        have hmap : w.asIdeal.map (NumberField.RingOfIntegers.mapAlgEquiv eEF) =
            Q.under (𝓞 F_J) := by
          have hw_over : Q.under (𝓞 E_J) = w.asIdeal := Ideal.LiesOver.over.symm
          ext y
          rw [Ideal.mem_map_iff_of_surjective _
            (NumberField.RingOfIntegers.mapAlgEquiv eEF).surjective]
          simp only [Ideal.mem_comap]
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hx' : algebraMap (𝓞 E_J) (𝓞 F) x ∈ Q := by
              have hmem : x ∈ Q.under (𝓞 E_J) := hw_over ▸ hx
              exact hmem
            have halg :
                algebraMap (𝓞 F_J) (𝓞 F) (NumberField.RingOfIntegers.mapAlgEquiv eEF x) =
                  algebraMap (𝓞 E_J) (𝓞 F) x := RingOfIntegers.ext rfl
            rwa [halg]
          · intro hy
            refine ⟨(NumberField.RingOfIntegers.mapAlgEquiv eEF).symm y, ?_,
              (NumberField.RingOfIntegers.mapAlgEquiv eEF).apply_symm_apply y⟩
            rw [← hw_over, Ideal.mem_comap]
            have halg : algebraMap (𝓞 E_J) (𝓞 F)
                ((NumberField.RingOfIntegers.mapAlgEquiv eEF).symm y) =
                algebraMap (𝓞 F_J) (𝓞 F) y := RingOfIntegers.ext rfl
            rwa [halg]
        have hcom : w.asIdeal =
            (Q.under (𝓞 F_J)).comap (NumberField.RingOfIntegers.mapAlgEquiv eEF) := by
          rw [← hmap, Ideal.comap_map_of_bijective _
            (NumberField.RingOfIntegers.mapAlgEquiv eEF).bijective]
        have hunr_w : Algebra.IsUnramifiedAt (𝓞 ℚ) w.asIdeal :=
          ((NumberField.RingOfIntegers.mapAlgEquiv eEF).isUnramifiedAt_iff_of_eq_comap
            hcom).mpr hunr_FJ
        exact Ideal.ramificationIdx_eq_one w.asIdeal (𝓞 ℚ)
      have htower := Ideal.ramificationIdx_tower (R := 𝓞 ℚ) (w.asIdeal.under (𝓞 F₄)) w.asIdeal
      rw [hram_w] at htower
      exact Ideal.ramificationIdx_eq_one_iff.mp (Nat.eq_one_of_mul_eq_one_left htower.symm)
  have htotC : IsTotallyComplex F₄ :=
    IsCyclotomicExtension.Rat.isTotallyComplex F₄ (by decide : 2 < 4)
  have hinf_EJ : IsUnramifiedAtInfinitePlaces F₄ E_J :=
    ⟨fun w ↦ InfinitePlace.isUnramified_iff.mpr (.inr (IsTotallyComplex.isComplex _))⟩
  let κ : E_J →ₐ[F₄] SeparableClosure F₄ := IsSepClosed.lift
  have hle_H4 : κ.fieldRange ≤ TauCeti.ClassFieldTheory.hilbertClassField F₄ :=
    (TauCeti.ClassFieldTheory.fieldRange_le_hilbertClassField_iff κ).mpr ⟨hfin_EJ, hinf_EJ⟩
  have : IsPrincipalIdealRing (𝓞 F₄) := TauCeti.isPrincipalIdealRing_ringOfIntegers_four F₄
  have hcl4 : NumberField.classNumber F₄ = 1 := NumberField.classNumber_eq_one_iff.mpr inferInstance
  have hdeg_EJ : Module.finrank F₄ E_J = 1 := by
    have hfin : Module.finrank F₄ E_J = Module.finrank F₄ κ.fieldRange :=
      κ.equivFieldRange.toLinearEquiv.finrank_eq
    have hdvd : Module.finrank F₄ E_J ∣ 1 := by
      rw [← hcl4, ← TauCeti.ClassFieldTheory.finrank_hilbertClassField F₄, hfin]
      exact IntermediateField.finrank_dvd_of_le_right hle_H4
    exact Nat.eq_one_of_dvd_one hdvd
  have hdeg_eq : Module.finrank ℚ F_J = Module.finrank ℚ F₄ := by
    have h1 : Module.finrank ℚ F_J = Module.finrank ℚ E_J := rfl
    rw [h1, ← Module.finrank_mul_finrank ℚ F₄ E_J, hdeg_EJ, mul_one]
  have hFJ_eq : F_J = F₄ :=
    (IntermediateField.eq_of_le_of_finrank_eq hF4_le_FJ hdeg_eq.symm).symm
  have hJ_eq : J = F₄.fixingSubgroup := by
    rw [← IntermediateField.fixingSubgroup_fixedField J]
    exact congrArg IntermediateField.fixingSubgroup hFJ_eq
  change Subgroup.zpowers c ⊔ J = ⊤
  rw [hJ_eq]
  have hc_not_mem : c ∉ F₄.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro hc
    have hpow : (ζ ^ d) ^ (4 * d) = 1 := by
      rw [← pow_mul, mul_comm d (4 * d), pow_mul, hζ.pow_eq_one, one_pow]
    have hact :=
      IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq (4 * d) F c hpow
    have hmem4 : ζ ^ d ∈ F₄ := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
    have hfix := hc (ζ ^ d) hmem4
    rw [hact, MulEquiv.apply_symm_apply] at hfix
    have : Fact (1 < 4 * d) := ⟨by omega⟩
    have hval : ((-1 : (ZMod (4 * d))ˣ) : ZMod (4 * d)).val = 4 * d - 1 := by
      rw [Units.val_neg, Units.val_one, ZMod.neg_val, ZMod.val_one]
      simp
    rw [hval] at hfix
    have hsq : (ζ ^ d) ^ 2 = 1 := by
      calc
        (ζ ^ d) ^ 2 = (ζ ^ d) ^ (4 * d - 1) * (ζ ^ d) := by rw [hfix, ← pow_two]
        _ = (ζ ^ d) ^ (4 * d) := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ = 1 := hpow
    have hdvd4 : 4 ∣ 2 := (hζ4.pow_eq_one_iff_dvd 2).mp hsq
    exact absurd hdvd4 (by decide)
  have hlt : F₄.fixingSubgroup < Subgroup.zpowers c ⊔ F₄.fixingSubgroup :=
    lt_of_le_of_ne le_sup_right fun heq ↦
      hc_not_mem
        (heq ▸ (le_sup_left : Subgroup.zpowers c ≤ Subgroup.zpowers c ⊔ F₄.fixingSubgroup)
          (Subgroup.mem_zpowers c))
  have hidx4 : F₄.fixingSubgroup.index = 2 := by
    have hidx := IntermediateField.finrank_eq_fixingSubgroup_index (F := ℚ) (E' := F) F₄
    have hirr : Irreducible (Polynomial.cyclotomic 4 ℚ) :=
      Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 4)
    rw [← hidx, IsCyclotomicExtension.finrank (n := 4) F₄ hirr]
    decide
  have hdvd2 : (Subgroup.zpowers c ⊔ F₄.fixingSubgroup).index ∣ 2 :=
    hidx4 ▸ Subgroup.index_dvd_of_le le_sup_right
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
  · exact Subgroup.index_eq_one.mp h1
  · exfalso
    have hrel := Subgroup.relIndex_mul_index
      (le_sup_right : F₄.fixingSubgroup ≤ Subgroup.zpowers c ⊔ F₄.fixingSubgroup)
    rw [h2, hidx4] at hrel
    have hrel1 :
        F₄.fixingSubgroup.relIndex (Subgroup.zpowers c ⊔ F₄.fixingSubgroup) = 1 := by
      omega
    exact hlt.not_ge (Subgroup.relIndex_eq_one.mp hrel1)

private theorem finrank_intermediateField_realCyclotomic_dvd
    (d : ℕ) (hd1 : 1 < d) (hd4 : d % 4 = 3)
    (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {4 * d} ℚ F]
    (E' : IntermediateField ℚ F)
    (hreal : ∀ x : E', (x : F) ∈ NumberField.maximalRealSubfield F)
    (K' : IntermediateField ℚ E') (hfinK' : Module.finrank ℚ K' = 2)
    (hunrE' : ∀ w : HeightOneSpectrum (𝓞 E'), Algebra.IsUnramifiedAt (𝓞 K') w.asIdeal) :
    Module.finrank ℚ E' ∣ 2 ^ d.primeFactors.card := by
  classical
  have : NeZero (4 * d) := ⟨by omega⟩
  have : NumberField E' := NumberField.of_module_finite ℚ E'
  have : NumberField K' := NumberField.of_module_finite ℚ K'
  have : IsAbelianGalois ℚ F := IsCyclotomicExtension.isAbelianGalois {4 * d} ℚ F
  have hgalE' : IsAbelianGalois ℚ E' := inferInstance
  let Γ := (F ≃ₐ[ℚ] F)
  let G := (E' ≃ₐ[ℚ] E')
  let res : Γ →* G := AlgEquiv.restrictNormalHom E'
  let c := (IsCyclotomicExtension.Rat.galEquivZMod (4 * d) F).symm (-1)
  have hsupΓ : Subgroup.zpowers c ⊔ ⨆ p ∈ d.primeFactors, inertiaOverNat F p = ⊤ :=
    iSup_inertia_odd_primeFactors_sup_conj_eq_top d hd1 hd4 F
  have hres_c : res c = 1 := by
    ext x
    have hfix : c (x : F) = (x : F) :=
      (TauCeti.IsCyclotomicExtension.Rat.galEquivZMod_symm_neg_one_apply_eq_self_iff
        (4 * d) (x : F)).mpr (hreal x)
    change ((AlgEquiv.restrictNormalHom E' c x : E') : F) = (x : F)
    rw [AlgEquiv.restrictNormalHom_apply E' c x, hfix]
  have hsupG : ⨆ p ∈ d.primeFactors, Subgroup.map res (inertiaOverNat F p) = ⊤ := by
    have hsurj : Function.Surjective res :=
      AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := ↥E') (E := F)
    have htop : Subgroup.map res ⊤ = (⊤ : Subgroup G) :=
      Subgroup.map_top_of_surjective res hsurj
    rw [← htop, ← hsupΓ, Subgroup.map_sup, MonoidHom.map_zpowers, hres_c,
      Subgroup.zpowers_one_eq_bot, bot_sup_eq, Subgroup.map_iSup]
    exact iSup_congr fun p ↦ (Subgroup.map_iSup res _).symm
  have hcardG : ∀ p ∈ d.primeFactors, Nat.card ↥(Subgroup.map res (inertiaOverNat F p)) ∣ 2 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [inertiaOverNat_eq_of_prime F p hp_prime]
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    let _ : (Ideal.span {(p : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime hp_int.ne_zero).mpr hp_int
    let Qp := primeOverNat F p hp_prime
    have : Qp.IsPrime := primeOverNat_isPrime F p hp_prime
    have : Qp.LiesOver (Ideal.span {(p : ℤ)}) := primeOverNat_liesOver F p hp_prime
    let P_p : Ideal (𝓞 E') := Qp.under (𝓞 E')
    have hP_prime : P_p.IsPrime := Ideal.IsPrime.under (𝓞 E') Qp
    have hP_ne : P_p ≠ ⊥ := by
      have hQ_ne : Qp ≠ ⊥ := by
        have hp0 : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
          simpa using hp_prime.ne_zero
        exact Ideal.ne_bot_of_liesOver_of_ne_bot hp0 Qp
      exact Ideal.IsIntegral.under_ne_bot (𝓞 E') hQ_ne
    have hle_inertia : Subgroup.map res (Qp.inertia Γ) ≤ P_p.inertia G := by
      rintro _ ⟨σ, hσ, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_inertia] at hσ ⊢
      intro x
      rw [Ideal.mem_comap]
      have hx_eq :
          (algebraMap (𝓞 E') (𝓞 F) (res σ • x - x) : F) =
            (σ • (algebraMap (𝓞 E') (𝓞 F) x) - algebraMap (𝓞 E') (𝓞 F) x : F) := by
        simp only [map_sub, ← IsScalarTower.algebraMap_apply]
        change
          ((AlgEquiv.restrictNormalHom E' σ x : E') : F) - (x : F) = σ (x : F) - (x : F)
        rw [AlgEquiv.restrictNormalHom_apply E' σ x]
      have hmemQ := hσ (algebraMap (𝓞 E') (𝓞 F) x)
      convert hmemQ using 1
      exact RingOfIntegers.ext hx_eq
    have hunrP : Algebra.IsUnramifiedAt (𝓞 K') P_p := hunrE' ⟨P_p, hP_prime, hP_ne⟩
    have hfixK : fixedField K'.fixingSubgroup = K' := IsGalois.fixedField_fixingSubgroup K'
    have hramP : P_p.ramificationIdx (𝓞 (fixedField K'.fixingSubgroup)) = 1 := by
      rw [hfixK]
      exact Ideal.ramificationIdx_eq_one P_p (𝓞 K')
    have hdisj : Disjoint (P_p.inertia G) K'.fixingSubgroup :=
      NumberField.disjoint_inertia_of_ramificationIdx_eq_one
        K'.fixingSubgroup P_p hP_prime hramP
    have hdisjH : Disjoint (Subgroup.map res (Qp.inertia Γ)) K'.fixingSubgroup :=
      Disjoint.mono_left hle_inertia hdisj
    let H_p := Subgroup.map res (Qp.inertia Γ)
    let qmap : H_p →* G ⧸ K'.fixingSubgroup :=
      (QuotientGroup.mk' K'.fixingSubgroup).comp H_p.subtype
    have hqinj : Function.Injective qmap := by
      rw [injective_iff_map_eq_one]
      intro ⟨x, hxH⟩ hx1
      rw [MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff] at hx1
      have hbot : x ∈ (⊥ : Subgroup G) := hdisjH.le_bot ⟨hxH, hx1⟩
      exact Subtype.ext (Subgroup.mem_bot.mp hbot)
    have hdvd_quot : Nat.card H_p ∣ Nat.card (G ⧸ K'.fixingSubgroup) :=
      Subgroup.card_dvd_of_injective qmap hqinj
    have hquot_card : Nat.card (G ⧸ K'.fixingSubgroup) = 2 := by
      have hidx := IntermediateField.finrank_eq_fixingSubgroup_index (F := ℚ) (E' := E') K'
      rw [← Subgroup.index_eq_card, ← hidx, hfinK']
    exact hquot_card ▸ hdvd_quot
  have hG_dvd : Nat.card G ∣ 2 ^ d.primeFactors.card :=
    card_dvd_two_pow_of_biSup_eq_top (G := E' ≃ₐ[ℚ] E') d.primeFactors
      (fun p ↦ Subgroup.map res (inertiaOverNat F p)) hsupG hcardG
  rw [← IsGalois.card_aut_eq_finrank ℚ E']
  exact hG_dvd

private theorem finrank_realCyclotomic_subfield_dvd_of_unramified
    (d : ℕ) (hd1 : 1 < d) (hdsf : Squarefree d) (hd4 : d % 4 = 3)
    (K E F : Type) [Field K] [NumberField K] (hfinK : Module.finrank ℚ K = 2)
    [Field E] [NumberField E] [Algebra K E] [IsScalarTower ℚ K E]
    [Field F] [NumberField F] [IsCyclotomicExtension {4 * d} ℚ F]
    (ψ : E →ₐ[ℚ] F)
    (hreal : ∀ x : E, ψ x ∈ NumberField.maximalRealSubfield F)
    (hunrE : ∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    Module.finrank K E ∣ 2 ^ (d.primeFactors.card - 1) := by
  let E' : IntermediateField ℚ F := ψ.fieldRange
  have : FiniteDimensional ℚ E' := LinearEquiv.finiteDimensional ψ.equivFieldRange.toLinearEquiv
  have : NumberField E' := NumberField.of_module_finite ℚ E'
  let K' : IntermediateField ℚ E' :=
    (IsScalarTower.toAlgHom ℚ K E).fieldRange.map ψ.equivFieldRange.toAlgHom
  have : FiniteDimensional ℚ K' :=
    LinearEquiv.finiteDimensional
      ((IsScalarTower.toAlgHom ℚ K E).equivFieldRange.trans
        (IntermediateField.equivMap _ ψ.equivFieldRange.toAlgHom)).toLinearEquiv
  have : NumberField K' := NumberField.of_module_finite ℚ K'
  have hfinK' : Module.finrank ℚ K' = 2 := by
    have h1 :
        Module.finrank ℚ K' =
          Module.finrank ℚ (IsScalarTower.toAlgHom ℚ K E).fieldRange :=
      (IntermediateField.equivMap _ ψ.equivFieldRange.toAlgHom).symm.toLinearEquiv.finrank_eq
    have h2 :
        Module.finrank ℚ (IsScalarTower.toAlgHom ℚ K E).fieldRange = Module.finrank ℚ K :=
      (IsScalarTower.toAlgHom ℚ K E).equivFieldRange.symm.toLinearEquiv.finrank_eq
    rw [h1, h2, hfinK]
  have hunrE' : ∀ w : HeightOneSpectrum (𝓞 E'), Algebra.IsUnramifiedAt (𝓞 K') w.asIdeal := by
    intro w
    let eK : K ≃ₐ[ℚ] K' :=
      (IsScalarTower.toAlgHom ℚ K E).equivFieldRange.trans
        (IntermediateField.equivMap _ ψ.equivFieldRange.toAlgHom)
    let eE : E ≃ₐ[ℚ] E' := ψ.equivFieldRange
    have hcomm : ∀ x : K, eE (algebraMap K E x) = algebraMap K' E' (eK x) := fun _ ↦ rfl
    let ψE := NumberField.RingOfIntegers.mapRingEquiv eE.toRingEquiv
    let w₀_ideal : Ideal (𝓞 E) := w.asIdeal.comap ψE
    have hw₀_prime : w₀_ideal.IsPrime := Ideal.comap_isPrime ψE w.asIdeal
    have hw₀_ne : w₀_ideal ≠ ⊥ :=
      (Ideal.comap_mapRingEquiv_eq_bot_iff w.asIdeal eE.toRingEquiv).not.mpr w.ne_bot
    have hunr0 : Algebra.IsUnramifiedAt (𝓞 K) w₀_ideal :=
      hunrE ⟨w₀_ideal, hw₀_prime, hw₀_ne⟩
    have hw_eq : w₀_ideal.map ψE = w.asIdeal :=
      Ideal.map_comap_of_surjective ψE ψE.surjective w.asIdeal
    have hunr_map := isUnramifiedAt_of_algEquiv_base eK eE hcomm w₀_ideal
    convert hunr_map using 1
    exact hw_eq.symm
  have hreal' : ∀ x : E', (x : F) ∈ NumberField.maximalRealSubfield F := by
    rintro ⟨_, y, rfl⟩
    exact hreal y
  have hfinE'_dvd : Module.finrank ℚ E' ∣ 2 ^ d.primeFactors.card :=
    finrank_intermediateField_realCyclotomic_dvd d hd1 hd4 F E' hreal' K' hfinK' hunrE'
  have hfinE_eq : Module.finrank ℚ E' = 2 * Module.finrank K E := by
    have h1 : Module.finrank ℚ E' = Module.finrank ℚ E :=
      ψ.equivFieldRange.symm.toLinearEquiv.finrank_eq
    rw [h1, ← Module.finrank_mul_finrank ℚ K E, hfinK]
  have hpf_pos : 0 < d.primeFactors.card := by
    by_contra! h0
    have hemp : d.primeFactors = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
    have hprod := Nat.prod_primeFactors_of_squarefree hdsf
    rw [hemp, Finset.prod_empty] at hprod
    omega
  have hpow_eq : 2 ^ d.primeFactors.card = 2 * 2 ^ (d.primeFactors.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpf_pos, pow_succ']
  rw [hfinE_eq, hpow_eq] at hfinE'_dvd
  exact Nat.dvd_of_mul_dvd_mul_left (by decide) hfinE'_dvd

/-- For any squarefree integer `d > 1` with `d ≡ 3 (mod 4)`, the class number of `ℚ(√d)` divides
`2 ^ (ω(d) - 1) * classNumber (ℚ(ζ_{4d})⁺)`, where `ω(d) = d.primeFactors.card`. -/
theorem classNumber_quadraticAlgebra_dvd_two_pow_mul_realCyclotomic
    (d : ℕ) [Fact (¬ IsSquare (d : ℚ))] (hd1 : 1 < d) (hdsf : Squarefree d)
    (hd4 : d % 4 = 3) :
    NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) ∣
      2 ^ (d.primeFactors.card - 1) *
        NumberField.classNumber
          (NumberField.maximalRealSubfield (CyclotomicField (4 * d) ℚ)) := by
  have : NeZero (4 * d) := ⟨by omega⟩
  have : IsCyclotomicExtension {4 * d} ℚ (CyclotomicField (4 * d) ℚ) :=
    @CyclotomicField.isCyclotomicExtension (4 * d) ⟨by omega⟩ ℚ _ ⟨by positivity⟩
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  let L := NumberField.maximalRealSubfield (CyclotomicField (4 * d) ℚ)
  obtain ⟨φ⟩ := nonempty_algHom_quadraticAlgebra_realCyclotomic d (by omega)
  let _ : Algebra K L := RingHom.toAlgebra φ.toRingHom
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  have hmain := classNumber_dvd_finrank_inf_mul_classNumber ι
  let H := TauCeti.ClassFieldTheory.hilbertClassField K
  let E := H ⊓ ι.fieldRange
  suffices hE : Module.finrank K E ∣ 2 ^ (d.primeFactors.card - 1) from
    dvd_trans hmain (mul_dvd_mul_right hE _)
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have : FiniteDimensional K ι.fieldRange :=
    LinearEquiv.finiteDimensional ι.equivFieldRange.toLinearEquiv
  have : FiniteDimensional K E :=
    FiniteDimensional.of_injective (IntermediateField.inclusion inf_le_right).toLinearMap
      (IntermediateField.inclusion inf_le_right).injective
  have : FiniteDimensional ℚ E := Module.Finite.trans K E
  have : NumberField E := NumberField.of_module_finite ℚ E
  let inclLF : L →ₐ[ℚ] CyclotomicField (4 * d) ℚ :=
    { toRingHom := L.subtype
      commutes' := fun _ ↦ rfl }
  let ψ : E →ₐ[ℚ] CyclotomicField (4 * d) ℚ :=
    inclLF.comp
      ((ι.equivFieldRange.symm.toAlgHom.restrictScalars ℚ).comp
        ((IntermediateField.inclusion inf_le_right).restrictScalars ℚ))
  have hreal : ∀ x : E, ψ x ∈ L := by
    intro x
    exact
      (ι.equivFieldRange.symm ⟨x.1, (inf_le_right : E ≤ ι.fieldRange) x.2⟩).2
  have hunrE : ∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
    intro w
    let _ : Algebra E H := (IntermediateField.inclusion inf_le_left).toRingHom.toAlgebra
    have : IsScalarTower K E H :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    obtain ⟨⟨Q, hQprime, hQw⟩⟩ := w.asIdeal.nonempty_primesOver (S := 𝓞 H)
    have : Q.IsPrime := hQprime
    have : Q.LiesOver w.asIdeal := hQw
    have hQne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q
    have hunrQ : Algebra.IsUnramifiedAt (𝓞 K) Q :=
      TauCeti.ClassFieldTheory.isUnramifiedAt_hilbertClassField K ⟨Q, hQprime, hQne⟩
    exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 K) w.asIdeal Q
  exact finrank_realCyclotomic_subfield_dvd_of_unramified d hd1 hdsf hd4
    K E (CyclotomicField (4 * d) ℚ) (QuadraticAlgebra.finrank_eq_two (R := ℚ) (a := (d : ℚ)) 0)
    ψ hreal hunrE

/-- When `d` is prime and `d ≡ 3 (mod 4)`, `d` has a single prime factor so
`2 ^ (ω(d) - 1) = 1`, yielding `classNumber (ℚ(√d)) ∣ classNumber (ℚ(ζ_{4d})⁺)`. -/
theorem classNumber_quadraticAlgebra_dvd_realCyclotomic_of_prime
    (d : ℕ) [Fact (¬ IsSquare (d : ℚ))] (hd : d.Prime) (hd4 : d % 4 = 3) :
    NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) ∣
      NumberField.classNumber
        (NumberField.maximalRealSubfield (CyclotomicField (4 * d) ℚ)) := by
  have hdvd := classNumber_quadraticAlgebra_dvd_two_pow_mul_realCyclotomic d hd.one_lt
    hd.squarefree hd4
  rw [hd.primeFactors, Finset.card_singleton, Nat.sub_self, pow_zero, one_mul] at hdvd
  exact hdvd

/-- **Nontriviality criterion for `h_{4d}^+`.** For any squarefree `d > 1` with `d ≡ 3 (mod 4)`,
if `2 ^ (ω(d) - 1) < classNumber (ℚ(√d))`, then `1 < classNumber (ℚ(ζ_{4d})⁺)`. -/
theorem one_lt_classNumber_realCyclotomic_of_lt
    (d : ℕ) [Fact (¬ IsSquare (d : ℚ))] (hd1 : 1 < d) (hdsf : Squarefree d)
    (hd4 : d % 4 = 3)
    (hlt : 2 ^ (d.primeFactors.card - 1) <
      NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0)) :
    1 < NumberField.classNumber
      (NumberField.maximalRealSubfield (CyclotomicField (4 * d) ℚ)) := by
  have hdvd := classNumber_quadraticAlgebra_dvd_two_pow_mul_realCyclotomic d hd1 hdsf hd4
  by_contra! hle
  have hpos : 0 < NumberField.classNumber
      (NumberField.maximalRealSubfield (CyclotomicField (4 * d) ℚ)) :=
    NumberField.classNumber_pos _
  have heq1 : NumberField.classNumber
      (NumberField.maximalRealSubfield (CyclotomicField (4 * d) ℚ)) = 1 := by omega
  rw [heq1, mul_one] at hdvd
  have hle' := Nat.le_of_dvd (by positivity) hdvd
  omega

end Papers.arxiv_2205_07016
