module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andriyan Bilyk, Javad Doliskani, Zhiyong
   Gong, "Cryptanalysis of Three Quantum Money Schemes", arXiv:2205.10488,
   https://arxiv.org/abs/2205.10488. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10488.Preliminaries
public import CslibFrontier.Foundations.Algebra.Quaternion.BpInfinity
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors

/-!
# Section 5 (Part 1): Quaternion Algebras, Formal Hecke Operators, and Brandt Modules

This module formalizes the quaternion-algebra, formal `q`-expansion Hecke-operator, and Brandt
module foundations of Section 5 (`main.tex:574-715`) of Bilyk, Doliskani, and Gong
(`arXiv:2205.10488`):

* **Quaternion algebra background (`main.tex:600-611`)**: built on `Cslib.BpInfinity`, defining
  `QuaternionFractionalIdeal`, `leftOrder`, `rightOrder`, `RightClassEquiv`, and
  `equivalence_rightClassEquiv`.
* **Formal `q`-expansions and Hecke operators (`main.tex:615-645`)**: `sigmaPrime`,
  `heckePowerSeriesOp`, `coeff_heckePowerSeriesOp_prime`, `heckePowerSeriesOp_mul`,
  `heckePowerSeriesOp_prime_pow` (`equ:hecke-rec`), and `eigenform_coeff_identities`
  (`equ:eigenform-coeff`).
* **Brandt–Hecke module and Petersson inner product (`main.tex:650-670`)**: `brandtInner`,
  `eisensteinForm`, `brandtInner_eisenstein_eq_sum`, `BrandtHeckeModule`,
  `eigenvalue_im_eq_zero`, and `sum_eq_zero_of_eigenvalue_ne_sigmaPrime`.

The Eichler–Brandt theta pairing, Lemma 5.2, linear-system reduction, and quantum state-preparation
Main Theorem live in `Papers.arxiv_2205_10488.QuaternionReduction`.
-/

public section

namespace Papers.arxiv_2205_10488

open Finset PowerSeries
open scoped BigOperators

/-! ### Quaternion algebra `ℬ_{p,∞}`, fractional ideals, and orders (`main.tex:600-611`) -/

section QuaternionBackground

/-- A fractional ideal in `ℬ_{p,∞}` is a `ℤ`-submodule of rank `4` (`main.tex:604`). -/
abbrev QuaternionFractionalIdeal (p : ℚ) :=
  { I : Submodule ℤ (Cslib.BpInfinity p) // Module.finrank ℤ I = 4 }

/-- Left order `𝒪_L(I) = { α ∈ ℬ_{p,∞} | α I ⊆ I }` of a `ℤ`-submodule `I ⊆ ℬ_{p,∞}`
(`main.tex:605`). -/
def leftOrder {p : ℚ} (I : Submodule ℤ (Cslib.BpInfinity p)) : Subring (Cslib.BpInfinity p) where
  carrier := { α | ∀ x ∈ I, α * x ∈ I }
  mul_mem' {α β} hα hβ x hx := by rw [mul_assoc]; exact hα _ (hβ x hx)
  one_mem' x hx := by simpa using hx
  add_mem' {α β} hα hβ x hx := by rw [add_mul]; exact I.add_mem (hα x hx) (hβ x hx)
  zero_mem' x _ := by simp
  neg_mem' {α} hα x hx := by rw [neg_mul]; exact I.neg_mem (hα x hx)

/-- Right order `𝒪_R(I) = { α ∈ ℬ_{p,∞} | I α ⊆ I }` of a `ℤ`-submodule `I ⊆ ℬ_{p,∞}`
(`main.tex:606`). -/
def rightOrder {p : ℚ} (I : Submodule ℤ (Cslib.BpInfinity p)) : Subring (Cslib.BpInfinity p) where
  carrier := { α | ∀ x ∈ I, x * α ∈ I }
  mul_mem' {α β} hα hβ x hx := by rw [← mul_assoc]; exact hβ _ (hα x hx)
  one_mem' x hx := by simpa using hx
  add_mem' {α β} hα hβ x hx := by rw [mul_add]; exact I.add_mem (hα x hx) (hβ x hx)
  zero_mem' x _ := by simp
  neg_mem' {α} hα x hx := by rw [mul_neg]; exact I.neg_mem (hα x hx)

/-- Right ideal class equivalence `I ~_R J` iff `I = α J` for some `α ∈ ℬ_{p,∞}ˣ`
(`main.tex:608`). -/
def RightClassEquiv {p : ℚ} (I J : Submodule ℤ (Cslib.BpInfinity p)) : Prop :=
  ∃ α : (Cslib.BpInfinity p)ˣ,
    ∀ x : Cslib.BpInfinity p, x ∈ I ↔ ((α⁻¹ : (Cslib.BpInfinity p)ˣ) : Cslib.BpInfinity p) * x ∈ J

theorem equivalence_rightClassEquiv (p : ℚ) :
    Equivalence (RightClassEquiv (p := p)) where
  refl I := ⟨1, fun x ↦ by simp⟩
  symm {I J} := by
    rintro ⟨α, hα⟩
    refine ⟨α⁻¹, fun x ↦ ?_⟩
    have h := hα ((α : Cslib.BpInfinity p) * x)
    rw [← mul_assoc, Units.inv_mul, one_mul] at h
    simpa using h.symm
  trans {I J K} := by
    rintro ⟨α, hα⟩ ⟨β, hβ⟩
    refine ⟨α * β, fun x ↦ ?_⟩
    rw [hα x, hβ (((α⁻¹ : (Cslib.BpInfinity p)ˣ) : Cslib.BpInfinity p) * x), mul_inv_rev,
      Units.val_mul, mul_assoc]

end QuaternionBackground

/-! ### Hecke operators on formal `q`-expansions (`main.tex:615-645`) -/

section FormalHeckeOperators

/-- Coprime divisor sum `σ'(n) = ∑_{d ∣ n, (p, d) = 1} d` (`main.tex:669`). -/
def sigmaPrime (p n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, if Nat.Coprime d p then d else 0

theorem sigmaPrime_zero (p : ℕ) : sigmaPrime p 0 = 0 := by
  simp [sigmaPrime]

theorem sigmaPrime_one (p : ℕ) : sigmaPrime p 1 = 1 := by
  simp [sigmaPrime]

theorem sigmaPrime_pos (p : ℕ) {n : ℕ} (hn : 1 ≤ n) : 0 < sigmaPrime p n := by
  have hmem : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hle : (if Nat.Coprime 1 p then 1 else 0) ≤ sigmaPrime p n :=
    Finset.single_le_sum (f := fun d ↦ if Nat.Coprime d p then d else 0)
      (fun _ _ ↦ Nat.zero_le _) hmem
  have hle1 : 1 ≤ sigmaPrime p n := by simpa using hle
  omega

theorem sigmaPrime_prime {p ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) :
    sigmaPrime p ℓ = ℓ + 1 := by
  rw [sigmaPrime, hℓ.divisors, Finset.sum_pair hℓ.ne_one.symm,
    ite_eq_left_iff.mpr fun hc ↦ absurd (Nat.coprime_one_left p) hc,
    ite_eq_left_iff.mpr fun hc ↦ absurd hℓp hc, add_comm]

theorem sigmaPrime_mul (p : ℕ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    sigmaPrime p (m * n) = sigmaPrime p m * sigmaPrime p n := by
  simp only [sigmaPrime]
  rw [Nat.divisors_mul m n, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun ab _ ↦ ab.1 * ab.2) ?_ ?_ ?_ ?_
  · intro ⟨a, b⟩ hab
    exact Finset.mem_mul.mpr
      ⟨a, (Finset.mem_product.mp hab).1, b, (Finset.mem_product.mp hab).2, rfl⟩
  · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hmul
    have ha₁ : a₁ ∣ m := (Nat.mem_divisors.mp (Finset.mem_product.mp h₁).1).1
    have hb₁ : b₁ ∣ n := (Nat.mem_divisors.mp (Finset.mem_product.mp h₁).2).1
    have ha₂ : a₂ ∣ m := (Nat.mem_divisors.mp (Finset.mem_product.mp h₂).1).1
    have hb₂ : b₂ ∣ n := (Nat.mem_divisors.mp (Finset.mem_product.mp h₂).2).1
    have hcop12 : Nat.Coprime a₁ b₂ := hmn.coprime_dvd_left ha₁ |>.coprime_dvd_right hb₂
    have hcop21 : Nat.Coprime a₂ b₁ := hmn.coprime_dvd_left ha₂ |>.coprime_dvd_right hb₁
    have ha : a₁ = a₂ := Nat.dvd_antisymm
      (hcop12.dvd_of_dvd_mul_right (hmul ▸ dvd_mul_right a₁ b₁))
      (hcop21.dvd_of_dvd_mul_right (hmul.symm ▸ dvd_mul_right a₂ b₂))
    have hb : b₁ = b₂ := Nat.dvd_antisymm
      (hcop21.symm.dvd_of_dvd_mul_left (hmul ▸ dvd_mul_left b₁ a₁))
      (hcop12.symm.dvd_of_dvd_mul_left (hmul.symm ▸ dvd_mul_left b₂ a₂))
    exact Prod.ext ha hb
  · intro d hd
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hd
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  · intro ⟨a, b⟩ _
    by_cases hap : Nat.Coprime a p <;> by_cases hbp : Nat.Coprime b p
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hap hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd hbp hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd (hap.mul_left hbp) hc]
    · have hnot : ¬ Nat.Coprime (a * b) p := fun hc ↦
        hbp (Nat.Coprime.coprime_dvd_left (dvd_mul_left b a) hc)
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hbp,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot, mul_zero]
    · have hnot : ¬ Nat.Coprime (a * b) p := fun hc ↦
        hap (Nat.Coprime.coprime_dvd_left (dvd_mul_right a b) hc)
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hap,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot, zero_mul]
    · have hnot : ¬ Nat.Coprime (a * b) p := fun hc ↦
        hap (Nat.Coprime.coprime_dvd_left (dvd_mul_right a b) hc)
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hap,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot, zero_mul]

theorem sigmaPrime_prime_pow_succ {p ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (r : ℕ) :
    sigmaPrime p (ℓ ^ (r + 1)) = ℓ * sigmaPrime p (ℓ ^ r) + 1 := by
  have hdiv : ∀ k : ℕ, sigmaPrime p (ℓ ^ k) = ∑ i ∈ Finset.range (k + 1), ℓ ^ i := fun k ↦ by
    rw [sigmaPrime, Nat.divisors_prime_pow hℓ, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hℓp.pow_left i]
  rw [hdiv (r + 1), hdiv r, Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ']

theorem sigmaPrime_prime_pow_rec {p ℓ r : ℕ} (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hr : 1 ≤ r) :
    (sigmaPrime p (ℓ ^ (r + 1)) : ℂ) =
      (sigmaPrime p (ℓ ^ r) : ℂ) * (sigmaPrime p ℓ : ℂ) -
        (ℓ : ℂ) * (sigmaPrime p (ℓ ^ (r - 1)) : ℂ) := by
  have h1 := sigmaPrime_prime_pow_succ hℓ hℓp r
  have h2 := sigmaPrime_prime_pow_succ hℓ hℓp (r - 1)
  rw [Nat.sub_add_cancel hr] at h2
  have h3 := sigmaPrime_prime hℓ hℓp
  have h1C : (sigmaPrime p (ℓ ^ (r + 1)) : ℂ) = (ℓ : ℂ) * (sigmaPrime p (ℓ ^ r) : ℂ) + 1 := by
    exact_mod_cast h1
  have h2C : (sigmaPrime p (ℓ ^ r) : ℂ) = (ℓ : ℂ) * (sigmaPrime p (ℓ ^ (r - 1)) : ℂ) + 1 := by
    exact_mod_cast h2
  have h3C : (sigmaPrime p ℓ : ℂ) = (ℓ : ℂ) + 1 := by exact_mod_cast h3
  rw [h1C, h3C]
  linear_combination -h2C

/-- The weight-`k` level-`p` Hecke operator `T_n` acting on formal `q`-expansions `PowerSeries ℂ`
(`main.tex:623-637`):
`a_m(T_n f) = ∑_{d ∣ gcd(n, m), (d, p) = 1} d^(k - 1) a_{n m / d²}(f)`. -/
noncomputable def heckePowerSeriesOp (k p n : ℕ) : PowerSeries ℂ →ₗ[ℂ] PowerSeries ℂ where
  toFun f := PowerSeries.mk fun m ↦
    ∑ d ∈ (Nat.gcd n m).divisors,
      if Nat.Coprime d p then ((d : ℂ) ^ (k - 1)) * f.coeff (n * m / d ^ 2) else 0
  map_add' f g := by
    ext m
    simp only [PowerSeries.coeff_mk, map_add, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ by split_ifs <;> simp
  map_smul' c f := by
    ext m
    simp only [PowerSeries.coeff_mk, map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ by split_ifs <;> ring

@[simp]
theorem coeff_heckePowerSeriesOp (k p n : ℕ) (f : PowerSeries ℂ) (m : ℕ) :
    (heckePowerSeriesOp k p n f).coeff m =
      ∑ d ∈ (Nat.gcd n m).divisors,
        if Nat.Coprime d p then ((d : ℂ) ^ (k - 1)) * f.coeff (n * m / d ^ 2) else 0 := by
  simp [heckePowerSeriesOp]

theorem heckePowerSeriesOp_one (k p : ℕ) :
    heckePowerSeriesOp k p 1 = LinearMap.id := by
  ext f m
  simp

theorem coeff_zero_heckePowerSeriesOp (p n : ℕ) (f : PowerSeries ℂ) :
    (heckePowerSeriesOp 2 p n f).coeff 0 = (sigmaPrime p n : ℂ) * f.coeff 0 := by
  simp only [coeff_heckePowerSeriesOp, Nat.gcd_zero_right, mul_zero, Nat.zero_div,
    show 2 - 1 = 1 from rfl, pow_one, sigmaPrime, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> simp

theorem coeff_heckePowerSeriesOp_of_coprime (k p : ℕ) {n m : ℕ} (hnm : Nat.Coprime n m)
    (f : PowerSeries ℂ) :
    (heckePowerSeriesOp k p n f).coeff m = f.coeff (n * m) := by
  simp [hnm.gcd_eq_one]

theorem coeff_one_heckePowerSeriesOp (k p n : ℕ) (f : PowerSeries ℂ) :
    (heckePowerSeriesOp k p n f).coeff 1 = f.coeff n := by
  rw [coeff_heckePowerSeriesOp_of_coprime k p (Nat.coprime_one_right n) f, mul_one]

/-- Prime Hecke action on `q`-expansions (`main.tex:631-637`):
`a_m(T_ℓ f) = a_{ℓ m}(f) + ℓ^(k-1) a_{m / ℓ}(f)` if `ℓ ∣ m`, else `a_{ℓ m}(f)`. -/
theorem coeff_heckePowerSeriesOp_prime (k p : ℕ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p)
    (f : PowerSeries ℂ) (m : ℕ) :
    (heckePowerSeriesOp k p ℓ f).coeff m =
      if ℓ ∣ m then
        f.coeff (m * ℓ) + ((ℓ : ℂ) ^ (k - 1)) * f.coeff (m / ℓ)
      else f.coeff (m * ℓ) := by
  rw [coeff_heckePowerSeriesOp]
  by_cases hdiv : ℓ ∣ m
  · have hgcd : Nat.gcd ℓ m = ℓ := Nat.gcd_eq_left hdiv
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hdiv hc, hgcd, hℓ.divisors,
      Finset.sum_pair hℓ.ne_one.symm]
    obtain ⟨q, rfl⟩ := hdiv
    have hq1 : ℓ * (ℓ * q) / ℓ ^ 2 = q := by
      rw [show ℓ * (ℓ * q) = ℓ ^ 2 * q by ring, Nat.mul_div_cancel_left q (pow_pos hℓ.pos 2)]
    have hq2 : ℓ * q / ℓ = q := Nat.mul_div_cancel_left q hℓ.pos
    rw [hq1, hq2, mul_comm ℓ (ℓ * q),
      ite_eq_left_iff.mpr fun hc ↦ absurd (Nat.coprime_one_left p) hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd hℓp hc]
    simp only [Nat.cast_one, one_pow, one_mul, Nat.div_one]
  · have hcop : Nat.Coprime ℓ m := (hℓ.coprime_iff_not_dvd).mpr hdiv
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hdiv, hcop.gcd_eq_one]
    simp [mul_comm]

/-- Multiplicativity of formal Hecke operators `T_{m n} = T_m ∘ T_n` for `gcd(m, n) = 1`
(`equ:hecke-rec`, `main.tex:626`). -/
theorem heckePowerSeriesOp_mul (k p : ℕ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    heckePowerSeriesOp k p (m * n) =
      (heckePowerSeriesOp k p m).comp (heckePowerSeriesOp k p n) := by
  ext f r
  simp only [LinearMap.comp_apply, coeff_heckePowerSeriesOp]
  have hgcd : Nat.gcd (m * n) r = Nat.gcd m r * Nat.gcd n r := by
    rw [Nat.gcd_comm (m * n), Nat.gcd_comm m, Nat.gcd_comm n]
    exact hmn.gcd_mul r
  rw [hgcd]
  have hgcd_cop : Nat.Coprime (Nat.gcd m r) (Nat.gcd n r) :=
    (hmn.coprime_dvd_left (Nat.gcd_dvd_left m r)).coprime_dvd_right (Nat.gcd_dvd_left n r)
  rw [Nat.divisors_mul (Nat.gcd m r) (Nat.gcd n r)]
  have hrhs :
      ∑ d₁ ∈ (Nat.gcd m r).divisors,
        (if Nat.Coprime d₁ p then
          (d₁ : ℂ) ^ (k - 1) *
            ∑ d₂ ∈ (Nat.gcd n (m * r / d₁ ^ 2)).divisors,
              if Nat.Coprime d₂ p then
                (d₂ : ℂ) ^ (k - 1) * f.coeff (n * (m * r / d₁ ^ 2) / d₂ ^ 2)
              else 0
        else 0) =
      ∑ ab ∈ (Nat.gcd m r).divisors ×ˢ (Nat.gcd n r).divisors,
        if Nat.Coprime (ab.1 * ab.2) p then
          ((ab.1 * ab.2 : ℕ) : ℂ) ^ (k - 1) * f.coeff (m * n * r / (ab.1 * ab.2) ^ 2)
        else 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
    have hd₁_dvd_m : d₁ ∣ m := (Nat.mem_divisors.mp hd₁).1.trans (Nat.gcd_dvd_left m r)
    have hd₁_dvd_r : d₁ ∣ r := (Nat.mem_divisors.mp hd₁).1.trans (Nat.gcd_dvd_right m r)
    have hcop_d₁n : Nat.Coprime d₁ n := hmn.coprime_dvd_left hd₁_dvd_m
    have hgcd_eq : Nat.gcd n (m * r / d₁ ^ 2) = Nat.gcd n r := by
      have hm1 : d₁ ^ 2 ∣ m * r := by
        rw [sq]; exact mul_dvd_mul hd₁_dvd_m hd₁_dvd_r
      have h1 : Nat.gcd n (m * r) = Nat.gcd n r :=
        hmn.gcd_mul_left_cancel_right r
      have hcop_d₁2n : Nat.Coprime (d₁ ^ 2) n := hcop_d₁n.pow_left 2
      have h2 : Nat.gcd n (d₁ ^ 2 * (m * r / d₁ ^ 2)) = Nat.gcd n (m * r / d₁ ^ 2) :=
        hcop_d₁2n.gcd_mul_left_cancel_right _
      rw [Nat.mul_div_cancel' hm1] at h2
      exact h2.symm.trans h1
    rw [hgcd_eq]
    by_cases h1p : Nat.Coprime d₁ p
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1p hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
      have hdiv_eq : n * (m * r / d₁ ^ 2) / d₂ ^ 2 = m * n * r / (d₁ * d₂) ^ 2 := by
        have hm1 : d₁ ^ 2 ∣ m * r := by rw [sq]; exact mul_dvd_mul hd₁_dvd_m hd₁_dvd_r
        have hpos1 : 0 < d₁ ^ 2 := pow_pos (Nat.pos_of_mem_divisors hd₁) 2
        have hmul : n * (m * r / d₁ ^ 2) = m * n * r / d₁ ^ 2 := by
          obtain ⟨q, hq⟩ := hm1
          rw [hq, Nat.mul_div_cancel_left q hpos1,
            show m * n * r = n * (m * r) by ring, hq,
            show n * (d₁ ^ 2 * q) = d₁ ^ 2 * (n * q) by ring,
            Nat.mul_div_cancel_left (n * q) hpos1]
        rw [hmul, Nat.div_div_eq_div_mul, mul_pow]
      by_cases h2p : Nat.Coprime d₂ p
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h2p hc,
          ite_eq_left_iff.mpr fun hc ↦ absurd (h1p.mul_left h2p) hc, hdiv_eq, Nat.cast_mul, mul_pow]
        ring
      · have hnot : ¬ Nat.Coprime (d₁ * d₂) p := fun hc ↦
          h2p (Nat.Coprime.coprime_dvd_left (dvd_mul_left d₂ d₁) hc)
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h2p,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot, mul_zero]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1p]
      symm
      refine Finset.sum_eq_zero fun d₂ _ ↦ ?_
      have hnot : ¬ Nat.Coprime (d₁ * d₂) p := fun hc ↦
        h1p (Nat.Coprime.coprime_dvd_left (dvd_mul_right d₁ d₂) hc)
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot]
  rw [hrhs]
  symm
  refine Finset.sum_bij (fun ab _ ↦ ab.1 * ab.2) ?_ ?_ ?_ ?_
  · intro ⟨a, b⟩ hab
    exact Finset.mem_mul.mpr
      ⟨a, (Finset.mem_product.mp hab).1, b, (Finset.mem_product.mp hab).2, rfl⟩
  · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hmul
    have ha₁ : a₁ ∣ Nat.gcd m r := (Nat.mem_divisors.mp (Finset.mem_product.mp h₁).1).1
    have hb₁ : b₁ ∣ Nat.gcd n r := (Nat.mem_divisors.mp (Finset.mem_product.mp h₁).2).1
    have ha₂ : a₂ ∣ Nat.gcd m r := (Nat.mem_divisors.mp (Finset.mem_product.mp h₂).1).1
    have hb₂ : b₂ ∣ Nat.gcd n r := (Nat.mem_divisors.mp (Finset.mem_product.mp h₂).2).1
    have hcop12 : Nat.Coprime a₁ b₂ := hgcd_cop.coprime_dvd_left ha₁ |>.coprime_dvd_right hb₂
    have hcop21 : Nat.Coprime a₂ b₁ := hgcd_cop.coprime_dvd_left ha₂ |>.coprime_dvd_right hb₁
    exact Prod.ext
      (Nat.dvd_antisymm
        (hcop12.dvd_of_dvd_mul_right (hmul ▸ dvd_mul_right a₁ b₁))
        (hcop21.dvd_of_dvd_mul_right (hmul.symm ▸ dvd_mul_right a₂ b₂)))
      (Nat.dvd_antisymm
        (hcop21.symm.dvd_of_dvd_mul_left (hmul ▸ dvd_mul_left b₁ a₁))
        (hcop12.symm.dvd_of_dvd_mul_left (hmul.symm ▸ dvd_mul_left b₂ a₂)))
  · intro d hd
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hd
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  · intro _ _; rfl

/-- Prime-power Hecke recurrence `T_{ℓ^(r+1)} = T_{ℓ^r} ∘ T_ℓ - ℓ^(k-1) T_{ℓ^(r-1)}` for primes
`ℓ ∤ p` and `r ≥ 1` (`equ:hecke-rec`, `main.tex:627`). -/
theorem heckePowerSeriesOp_prime_pow (k p : ℕ) {ℓ r : ℕ} (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p)
    (hr : 1 ≤ r) :
    heckePowerSeriesOp k p (ℓ ^ (r + 1)) =
      (heckePowerSeriesOp k p (ℓ ^ r)).comp (heckePowerSeriesOp k p ℓ) -
        ((ℓ : ℂ) ^ (k - 1)) • heckePowerSeriesOp k p (ℓ ^ (r - 1)) := by
  ext f m
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_sub, map_smul,
    smul_eq_mul]
  rw [coeff_heckePowerSeriesOp, coeff_heckePowerSeriesOp, coeff_heckePowerSeriesOp]
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Nat.gcd_zero_right, mul_zero, Nat.zero_div]
    have hsum : ∀ (t : ℕ) (g : PowerSeries ℂ),
        ∑ d ∈ (ℓ ^ t).divisors, (if Nat.Coprime d p then (d : ℂ) ^ (k - 1) * g.coeff 0 else 0) =
          (∑ i ∈ Finset.range (t + 1), ((ℓ : ℂ) ^ (k - 1)) ^ i) * g.coeff 0 := fun t g ↦ by
      rw [Nat.divisors_prime_pow hℓ, Finset.sum_map, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Function.Embedding.coeFn_mk]
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd (hℓp.pow_left i) hc, Nat.cast_pow, ← pow_mul,
        mul_comm i (k - 1), pow_mul]
    rw [hsum (r + 1) f, hsum r (heckePowerSeriesOp k p ℓ f), hsum (r - 1) f]
    have hmid : (heckePowerSeriesOp k p ℓ f).coeff 0 =
        (1 + (ℓ : ℂ) ^ (k - 1)) * f.coeff 0 := by
      rw [coeff_heckePowerSeriesOp_prime k p hℓ hℓp]
      simp only [dvd_zero, ↓reduceIte, zero_mul, Nat.zero_div]
      ring
    rw [hmid]
    set x : ℂ := (ℓ : ℂ) ^ (k - 1)
    have hsplit1 : ∑ i ∈ Finset.range (r + 1 + 1), x ^ i =
        1 + x * ∑ i ∈ Finset.range (r + 1), x ^ i := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']
    have hsplit2 : ∑ i ∈ Finset.range (r + 1), x ^ i =
        1 + x * ∑ i ∈ Finset.range ((r - 1) + 1), x ^ i := by
      rw [Nat.sub_add_cancel hr, Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']
    rw [hsplit1]
    linear_combination -hsplit2 * f.coeff 0
  · set v := m.factorization ℓ
    have hv_dvd : ℓ ^ v ∣ m := Nat.ordProj_dvd m ℓ
    obtain ⟨q, hq⟩ := hv_dvd
    have hq_not_dvd : ¬ ℓ ∣ q := by
      intro hd
      have hpow : ℓ ^ (v + 1) ∣ m := by
        rw [hq, pow_succ]
        obtain ⟨u, rfl⟩ := hd
        exact ⟨u, by ring⟩
      have hle := (hℓ.pow_dvd_iff_le_factorization hm0).mp hpow
      omega
    have hgcd_pow : ∀ t : ℕ, Nat.gcd (ℓ ^ t) m = ℓ ^ min t v := fun t ↦ by
      rw [hq]
      have hcop : Nat.Coprime q (ℓ ^ t) := (hℓ.coprime_iff_not_dvd.mpr hq_not_dvd).symm.pow_right t
      rw [mul_comm (ℓ ^ v) q, hcop.gcd_mul_left_cancel_right (ℓ ^ v)]
      rcases le_total t v with htv | hvt
      · rw [min_eq_left htv, Nat.gcd_eq_left (pow_dvd_pow ℓ htv)]
      · rw [min_eq_right hvt, Nat.gcd_eq_right (pow_dvd_pow ℓ hvt)]
    have hsum_gen : ∀ (t : ℕ) (g : PowerSeries ℂ),
        ∑ d ∈ (Nat.gcd (ℓ ^ t) m).divisors,
          (if Nat.Coprime d p then (d : ℂ) ^ (k - 1) * g.coeff (ℓ ^ t * m / d ^ 2) else 0) =
        ∑ i ∈ Finset.range (min t v + 1),
          ((ℓ : ℂ) ^ (k - 1)) ^ i * g.coeff (ℓ ^ (t + v - 2 * i) * q) := fun t g ↦ by
      rw [hgcd_pow t, Nat.divisors_prime_pow hℓ, Finset.sum_map]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ min t v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h2i : 2 * i ≤ t + v := by omega
      have hdiv_eq : ℓ ^ t * m / (ℓ ^ i) ^ 2 = ℓ ^ (t + v - 2 * i) * q := by
        rw [hq, ← pow_mul, mul_comm i 2, show ℓ ^ t * (ℓ ^ v * q) = ℓ ^ (t + v) * q by
          rw [pow_add, mul_assoc]]
        have hsplit : ℓ ^ (t + v) = ℓ ^ (2 * i) * ℓ ^ (t + v - 2 * i) := by
          rw [← pow_add, Nat.add_sub_of_le h2i]
        rw [hsplit, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hℓ.pos (2 * i))]
      simp only [Function.Embedding.coeFn_mk]
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd (hℓp.pow_left i) hc, hdiv_eq, Nat.cast_pow,
        ← pow_mul, mul_comm i (k - 1), pow_mul]
    rw [hsum_gen (r + 1) f, hsum_gen r (heckePowerSeriesOp k p ℓ f), hsum_gen (r - 1) f]
    set x : ℂ := (ℓ : ℂ) ^ (k - 1)
    have hexpand : ∀ i ∈ Finset.range (min r v + 1),
        x ^ i * (heckePowerSeriesOp k p ℓ f).coeff (ℓ ^ (r + v - 2 * i) * q) =
          x ^ i * f.coeff (ℓ ^ (r + 1 + v - 2 * i) * q) +
            if i < r + v - i then
              x ^ (i + 1) * f.coeff (ℓ ^ (r - 1 + v - 2 * i) * q)
            else 0 := by
      intro i hi
      have hi_le : i ≤ min r v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [coeff_heckePowerSeriesOp_prime k p hℓ hℓp]
      have hmul_eq : ℓ ^ (r + v - 2 * i) * q * ℓ = ℓ ^ (r + 1 + v - 2 * i) * q := by
        have he : r + v - 2 * i + 1 = r + 1 + v - 2 * i := by omega
        rw [mul_right_comm, ← pow_succ, he]
      by_cases hpos : 0 < r + v - 2 * i
      · have hlt : i < r + v - i := by omega
        have hdvd : ℓ ∣ ℓ ^ (r + v - 2 * i) * q :=
          dvd_mul_of_dvd_left (dvd_pow_self ℓ (by omega)) q
        have hquot : ℓ ^ (r + v - 2 * i) * q / ℓ = ℓ ^ (r - 1 + v - 2 * i) * q := by
          have he : r + v - 2 * i = (r - 1 + v - 2 * i) + 1 := by omega
          rw [he, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hℓ.pos]
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd hdvd hc,
          ite_eq_left_iff.mpr fun hc ↦ absurd hlt hc, hmul_eq, hquot, mul_add]
        congr 1
        rw [pow_succ]
        ring
      · have hnotlt : ¬ i < r + v - i := by omega
        have hzero : r + v - 2 * i = 0 := by omega
        have hnotdvd : ¬ ℓ ∣ ℓ ^ (r + v - 2 * i) * q := by
          rw [hzero, pow_zero, one_mul]; exact hq_not_dvd
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnotdvd,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc hnotlt, hmul_eq, add_zero]
    rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib]
    by_cases hrv : r ≤ v
    · have hm2 : min r v = r := min_eq_left hrv
      have hm3 : min (r - 1) v = r - 1 := min_eq_left (by omega)
      rw [hm2, hm3]
      by_cases heq : r = v
      · have hmin1 : min (r + 1) v = r := by rw [heq]; exact min_eq_right (Nat.le_succ v)
        rw [hmin1, ← heq]
        have hcond :
            ∑ i ∈ Finset.range (r + 1),
              (if i < r + r - i then x ^ (i + 1) * f.coeff (ℓ ^ (r - 1 + r - 2 * i) * q)
               else 0) =
            x * ∑ i ∈ Finset.range ((r - 1) + 1),
              x ^ i * f.coeff (ℓ ^ (r - 1 + r - 2 * i) * q) := by
          rw [Nat.sub_add_cancel hr, Finset.sum_range_succ,
            ite_eq_right_iff.mpr (by omega), add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hilt : i < r := Finset.mem_range.mp hi
          rw [ite_eq_left_iff.mpr (by omega), pow_succ']
          ring
        rw [hcond]
        ring
      · have hlt : r < v := by omega
        have hmin1 : min (r + 1) v = r + 1 := min_eq_left hlt
        rw [hmin1]
        have hcond :
            ∑ i ∈ Finset.range (r + 1),
              (if i < r + v - i then x ^ (i + 1) * f.coeff (ℓ ^ (r - 1 + v - 2 * i) * q)
               else 0) =
            x * ∑ i ∈ Finset.range ((r - 1) + 1),
              x ^ i * f.coeff (ℓ ^ (r - 1 + v - 2 * i) * q) +
            x ^ (r + 1) * f.coeff (ℓ ^ (r + 1 + v - 2 * (r + 1)) * q) := by
          rw [Nat.sub_add_cancel hr, Finset.sum_range_succ,
            ite_eq_left_iff.mpr (by omega), Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hilt : i < r := Finset.mem_range.mp hi
            rw [ite_eq_left_iff.mpr (by omega), pow_succ']
            ring
          · rw [show r - 1 + v - 2 * r = r + 1 + v - 2 * (r + 1) by omega]
        rw [hcond, Finset.sum_range_succ (n := r + 1)]
        ring
    · have hvr : v < r := by omega
      have hm1 : min (r + 1) v = v := min_eq_right (by omega)
      have hm2 : min r v = v := min_eq_right (by omega)
      have hm3 : min (r - 1) v = v := min_eq_right (by omega)
      rw [hm1, hm2, hm3]
      have hcond :
          ∑ i ∈ Finset.range (v + 1),
            (if i < r + v - i then x ^ (i + 1) * f.coeff (ℓ ^ (r - 1 + v - 2 * i) * q)
             else 0) =
          x * ∑ i ∈ Finset.range (v + 1),
            x ^ i * f.coeff (ℓ ^ (r - 1 + v - 2 * i) * q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hile : i ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [ite_eq_left_iff.mpr (by omega), pow_succ']
        ring
      rw [hcond]
      ring

/-- **Eigenform coefficient identities (`equ:eigenform-coeff`, `main.tex:638-645`)**: if
`f ∈ ℂ⟦q⟧` is a normalized (`a₁ = 1`) simultaneous eigenform of `heckePowerSeriesOp k p n`
for all `n` coprime to `p`, then `a_n = λ_n`, `a_{m n} = a_m a_n` for `gcd(m, n) = 1`, and
`a_{ℓ^(r+1)} = a_{ℓ^r} a_ℓ - ℓ^(k-1) a_{ℓ^(r-1)}`. -/
theorem eigenform_coeff_identities {k p : ℕ} {f : PowerSeries ℂ} {lam : ℕ → ℂ}
    (h1 : f.coeff 1 = 1)
    (heig : ∀ n : ℕ, 1 ≤ n → Nat.Coprime n p → heckePowerSeriesOp k p n f = lam n • f) :
    (∀ n : ℕ, 1 ≤ n → Nat.Coprime n p → f.coeff n = lam n) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m p → Nat.Coprime n p → Nat.Coprime m n →
      f.coeff (m * n) = f.coeff m * f.coeff n) ∧
    (∀ ℓ r : ℕ, ℓ.Prime → Nat.Coprime ℓ p → 1 ≤ r →
      f.coeff (ℓ ^ (r + 1)) =
        f.coeff (ℓ ^ r) * f.coeff ℓ - ((ℓ : ℂ) ^ (k - 1)) * f.coeff (ℓ ^ (r - 1))) := by
  have hlam : ∀ n : ℕ, 1 ≤ n → Nat.Coprime n p → f.coeff n = lam n := fun n hn hnp ↦ by
    have h := congrArg (PowerSeries.coeff 1) (heig n hn hnp)
    simpa [coeff_one_heckePowerSeriesOp, h1] using h
  refine ⟨hlam, ?_, ?_⟩
  · intro m n hm hn _ hnp hmn
    have hcomp := congrArg (fun L : PowerSeries ℂ →ₗ[ℂ] PowerSeries ℂ ↦ (L f).coeff 1)
      (heckePowerSeriesOp_mul k p hmn)
    simp only [LinearMap.comp_apply, coeff_one_heckePowerSeriesOp] at hcomp
    rw [heig n hn hnp, map_smul, smul_eq_mul] at hcomp
    rw [hcomp, hlam n hn hnp, mul_comm]
  · intro ℓ r hℓ hℓp hr
    have hrec := congrArg (fun L : PowerSeries ℂ →ₗ[ℂ] PowerSeries ℂ ↦ (L f).coeff 1)
      (heckePowerSeriesOp_prime_pow k p hℓ hℓp hr)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_sub,
      map_smul, smul_eq_mul, coeff_one_heckePowerSeriesOp] at hrec
    rw [heig ℓ hℓ.one_lt.le hℓp, map_smul, smul_eq_mul] at hrec
    rw [hrec, hlam ℓ hℓ.one_lt.le hℓp, mul_comm (lam ℓ)]

end FormalHeckeOperators

/-! ### Brandt module and Petersson inner product (`main.tex:650-670`) -/

section BrandtModuleCore

/-- Weighted Petersson inner product `⟨u, v⟩_w = ∑_j (w_j / 2) ū_j v_j` on `M_ℂ = ℂ^d`
(`main.tex:667`, conjugate-linear in the first slot and `ℂ`-linear in the second). -/
noncomputable def brandtInner {d : ℕ} (w : Fin d → ℕ) (u v : Fin d → ℂ) : ℂ :=
  ∑ j : Fin d, ((w j : ℂ) / 2) * star (u j) * v j

theorem brandtInner_eq_sum {d : ℕ} (w : Fin d → ℕ) (u v : Fin d → ℂ) :
    brandtInner w u v = ∑ j : Fin d, ((w j : ℂ) / 2) * star (u j) * v j := by
  rw [brandtInner]

theorem brandtInner_zero_right {d : ℕ} (w : Fin d → ℕ) (u : Fin d → ℂ) :
    brandtInner w u 0 = 0 := by
  simp [brandtInner]

theorem brandtInner_smul_left {d : ℕ} (w : Fin d → ℕ) (c : ℂ) (u v : Fin d → ℂ) :
    brandtInner w (c • u) v = star c * brandtInner w u v := by
  simp only [brandtInner, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem brandtInner_sub_left {d : ℕ} (w : Fin d → ℕ) (u₁ u₂ v : Fin d → ℂ) :
    brandtInner w (u₁ - u₂) v = brandtInner w u₁ v - brandtInner w u₂ v := by
  simp only [brandtInner, Pi.sub_apply, star_sub, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem brandtInner_basis {d : ℕ} (w : Fin d → ℕ) (i j : Fin d) :
    brandtInner w (Pi.single i 1) (Pi.single j 1) = if i = j then (w i : ℂ) / 2 else 0 := by
  simp only [brandtInner]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem brandtInner_basis_right {d : ℕ} (w : Fin d → ℕ) (k : Fin d) (φ : Fin d → ℂ) :
    brandtInner w (Pi.single k 1) φ = ((w k : ℂ) / 2) * φ k := by
  simp only [brandtInner]
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hl; simp [Pi.single_eq_of_ne hl]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem brandtInner_add_right {d : ℕ} (w : Fin d → ℕ) (u v₁ v₂ : Fin d → ℂ) :
    brandtInner w u (v₁ + v₂) = brandtInner w u v₁ + brandtInner w u v₂ := by
  simp only [brandtInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem brandtInner_smul_right {d : ℕ} (w : Fin d → ℕ) (c : ℂ) (u v : Fin d → ℂ) :
    brandtInner w u (c • v) = c * brandtInner w u v := by
  simp only [brandtInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem brandtInner_conj_symm {d : ℕ} (w : Fin d → ℕ) (u v : Fin d → ℂ) :
    star (brandtInner w u v) = brandtInner w v u := by
  simp only [brandtInner, star_sum, star_mul, star_div₀, star_star]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, Complex.conj_natCast, Complex.conj_ofNat]
  ring

theorem brandtInner_self_ne_zero {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    {φ : Fin d → ℂ} (hφ : φ ≠ 0) : brandtInner w φ φ ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [brandtInner, Complex.re_sum, Complex.zero_re] at hre
  have hterm : ∀ j : Fin d, (((w j : ℂ) / 2) * star (φ j) * φ j).re =
      ((w j : ℝ) / 2) * ‖φ j‖ ^ 2 := fun j ↦ by
    have hmul : star (φ j) * φ j = ((‖φ j‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    rw [mul_assoc, hmul]
    have hcast : ((w j : ℂ) / 2) * ((‖φ j‖ ^ 2 : ℝ) : ℂ) =
        (((w j : ℝ) / 2 * ‖φ j‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_re]
  simp_rw [hterm] at hre
  apply hφ
  ext j
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ ((w i : ℝ) / 2) * ‖φ i‖ ^ 2 :=
    fun i _ ↦ by positivity
  have hj := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre j (Finset.mem_univ j)
  have hwpos : (0 : ℝ) < (w j : ℝ) / 2 := by
    have : (0 : ℝ) < (w j : ℝ) := Nat.cast_pos.mpr (hw j)
    linarith
  have hnorm0 : ‖φ j‖ ^ 2 = 0 := (mul_eq_zero.mp hj).resolve_left hwpos.ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

/-- The Eisenstein eigenform `φ_E = ∑_{j=1}^d 2 w_j⁻¹ [I_j]` (`main.tex:668`). -/
noncomputable def eisensteinForm {d : ℕ} (w : Fin d → ℕ) : Fin d → ℂ :=
  fun j ↦ 2 / (w j : ℂ)

theorem eisensteinForm_apply {d : ℕ} (w : Fin d → ℕ) (j : Fin d) :
    eisensteinForm w j = 2 / (w j : ℂ) := by
  rw [eisensteinForm]

/-- Orthogonality criterion for cuspforms (`main.tex:669`):
`⟨φ_E, φ⟩_w = ∑_j φ_j`, so `φ ⊥ φ_E ↔ ∑_j φ_j = 0`. -/
theorem brandtInner_eisenstein_eq_sum {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (φ : Fin d → ℂ) :
    brandtInner w (eisensteinForm w) φ = ∑ j : Fin d, φ j := by
  simp only [brandtInner, eisensteinForm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hwne : (w j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hw j).ne'
  simp only [star_div₀, Complex.star_def, Complex.conj_ofNat, Complex.conj_natCast]
  field_simp [hwne]

/-- A Brandt–Hecke module of prime level `p` and class number `d` (`main.tex:650-670`),
capturing the finite-dimensional ideal-class module `M_ℂ`, its unit counts `w_i`, and its
Hermitian Hecke operators `T_n` satisfying `equ:hecke-rec` and `T_n φ_E = σ'(n) φ_E`. -/
@[ext]
structure BrandtHeckeModule (p d : ℕ) where
  /-- Unit counts `w_i = #𝒪_iˣ` for each ideal class representative. -/
  unitCount : Fin d → ℕ
  /-- Every left order has at least one unit (`±1 ∈ 𝒪_iˣ`). -/
  unitCount_pos : ∀ i : Fin d, 0 < unitCount i
  /-- Hecke operators `T_n` on `M_ℂ = ℂ^d` for `n ≥ 1`. -/
  hecke : ℕ → Module.End ℂ (Fin d → ℂ)
  /-- `T_1 = id`. -/
  hecke_one : hecke 1 = LinearMap.id
  /-- Hermiticity `⟨T_n u, v⟩_w = ⟨u, T_n v⟩_w` with respect to the Petersson inner product. -/
  hecke_hermitian : ∀ (n : ℕ) (u v : Fin d → ℂ),
    brandtInner unitCount (hecke n u) v = brandtInner unitCount u (hecke n v)
  /-- Multiplicativity `T_{m n} = T_m ∘ T_n` for coprime `m, n` (`equ:hecke-rec`). -/
  hecke_mul : ∀ {m n : ℕ}, Nat.Coprime m n → hecke (m * n) = (hecke m).comp (hecke n)
  /-- Prime-power recurrence `T_{ℓ^(r+1)} = T_{ℓ^r} T_ℓ - ℓ T_{ℓ^(r-1)}` for primes `ℓ ∤ p`
  and `r ≥ 1` (`equ:hecke-rec`, weight `k = 2`). -/
  hecke_prime_pow : ∀ {ℓ r : ℕ}, ℓ.Prime → Nat.Coprime ℓ p → 1 ≤ r →
    hecke (ℓ ^ (r + 1)) = (hecke (ℓ ^ r)).comp (hecke ℓ) - (ℓ : ℂ) • hecke (ℓ ^ (r - 1))
  /-- Action on the Eisenstein eigenform: `T_n φ_E = σ'(n) φ_E` for `n ≥ 1` (`main.tex:669`). -/
  hecke_eisenstein : ∀ (n : ℕ), 1 ≤ n →
    hecke n (eisensteinForm unitCount) = (sigmaPrime p n : ℂ) • eisensteinForm unitCount

/-- Every nonzero Hecke eigenvector of a `BrandtHeckeModule` has real eigenvalues. -/
theorem eigenvalue_im_eq_zero {p d : ℕ} (B : BrandtHeckeModule p d) {φ : Fin d → ℂ}
    (hφ : φ ≠ 0) {n : ℕ} {c : ℂ} (hc : B.hecke n φ = c • φ) : c.im = 0 := by
  have h1 : brandtInner B.unitCount (B.hecke n φ) φ = star c * brandtInner B.unitCount φ φ := by
    rw [hc]
    simp only [brandtInner, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : brandtInner B.unitCount φ (B.hecke n φ) = c * brandtInner B.unitCount φ φ := by
    rw [hc, brandtInner_smul_right]
  have heq : star c * brandtInner B.unitCount φ φ = c * brandtInner B.unitCount φ φ := by
    rw [← h1, ← h2, B.hecke_hermitian]
  have hne : brandtInner B.unitCount φ φ ≠ 0 := brandtInner_self_ne_zero B.unitCount_pos hφ
  have hstar : star c = c := mul_right_cancel₀ hne heq
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Any eigenform whose `n`-th eigenvalue differs from `σ'(n)` is orthogonal to `φ_E`, hence a
cuspform (`∑_j φ_j = 0`). -/
theorem sum_eq_zero_of_eigenvalue_ne_sigmaPrime {p d : ℕ} (B : BrandtHeckeModule p d)
    {φ : Fin d → ℂ} {n : ℕ} (hn : 1 ≤ n) {c : ℂ} (hc : B.hecke n φ = c • φ)
    (hne : c ≠ (sigmaPrime p n : ℂ)) : ∑ j : Fin d, φ j = 0 := by
  have h1 : brandtInner B.unitCount (B.hecke n (eisensteinForm B.unitCount)) φ =
      (sigmaPrime p n : ℂ) * ∑ j : Fin d, φ j := by
    rw [B.hecke_eisenstein n hn, ← brandtInner_eisenstein_eq_sum B.unitCount_pos φ]
    simp only [brandtInner, Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def,
      Complex.conj_natCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : brandtInner B.unitCount (eisensteinForm B.unitCount) (B.hecke n φ) =
      c * ∑ j : Fin d, φ j := by
    rw [hc, brandtInner_smul_right, brandtInner_eisenstein_eq_sum B.unitCount_pos]
  have hsub : (c - (sigmaPrime p n : ℂ)) * ∑ j : Fin d, φ j = 0 := by
    have heq : c * ∑ j : Fin d, φ j = (sigmaPrime p n : ℂ) * ∑ j : Fin d, φ j := by
      rw [← h1, ← h2, B.hecke_hermitian]
    linear_combination heq
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

end BrandtModuleCore

end Papers.arxiv_2205_10488
