/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simran Tinani, "Cryptanalysis of a System
   based on Twisted Dihedral Group Algebras", arXiv:2207.10979 (v1),
   https://arxiv.org/abs/2207.10979. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Prod
public import Papers.arxiv_2207_10979.Platform
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Cocycle Construction, Key Exchange Protocol, and Commutative Semigroup Action

Formalizes Section 2.1 (Lemmas 3–5) and Section 3 (Protocol 1, Correctness, DPD Problem,
Semigroup Action Problem, Proposition 1, and Lemma 6) of Simran Tinani, "Cryptanalysis of a
System based on Twisted Dihedral Group Algebras" (`arXiv:2207.10979v1`).

## Main declarations

* `Papers.arxiv_2207_10979.cocycleAlpha`: the 2-cocycle `α_λ` with `α_λ (sr i) (sr j) = λ`
  and `1` elsewhere (Equation `\eqref{cocycle}`).
* `Papers.arxiv_2207_10979.instIsFactorSetCocycleAlpha`,
  `Papers.arxiv_2207_10979.cocycleAlpha_cond1`,
  `Papers.arxiv_2207_10979.cocycleAlpha_cond2`: proof that `α_λ` is a normalized 2-cocycle
  satisfying conditions (1) and (2) (Lemma 3).
* `Papers.arxiv_2207_10979.algEquiv_untwisted_iff_isSquare`,
  `Papers.arxiv_2207_10979.algEquiv_untwisted_iff_pow_div_two`:
  `F_q[D_{2n}] ≃ₐ[F_q] F_q^{α_λ}[D_{2n}]` iff `λ` is a square in `F_q` (i.e. `λ^((q-1)/2) = 1`
  for odd `q`) (Lemma 4).
* `Papers.arxiv_2207_10979.algEquiv_of_ratio_isSquare`,
  `Papers.arxiv_2207_10979.nonempty_algEquiv_of_not_isSquare`: any two non-squares
  `λ₁, λ₂ ∈ F_qˣ` yield isomorphic twisted dihedral group algebras
  `F_q^{α_{λ₁}}[D_{2n}] ≃ₐ[F_q] F_q^{α_{λ₂}}[D_{2n}]` (Lemma 5).
* `Papers.arxiv_2207_10979.keyExchangePK`, `Papers.arxiv_2207_10979.keyExchangeShared`,
  `Papers.arxiv_2207_10979.keyExchange_correctness`: Protocol 1 and key-agreement correctness.
* `Papers.arxiv_2207_10979.IsDPDSolution`, `Papers.arxiv_2207_10979.IsSAPSolution`:
  the Dihedral Product Decomposition Problem and Semigroup Action Problem (Definitions 6 and 8).
* `Papers.arxiv_2207_10979.ReversibleSemigroup`,
  `Papers.arxiv_2207_10979.instCommMonoidReversibleSemigroup`,
  `Papers.arxiv_2207_10979.instMulActionDPD`,
  `Papers.arxiv_2207_10979.isDPDSolution_iff_isSAPSolution`: commutative semigroup/monoid
  structure on `F^α C_n × ψ(Γ_α)` acting on `F^α D_{2n}` and equivalence with the DPD problem
  (Proposition 1 and Lemma 6).

## Source correspondence

* `main.tex` (lines 263–394).

## Formalization Notes

See `README.md#formalization-notes` for Lemma 4 in characteristic 2 (`q` even) and the
parity/scalar factor in Proposition 1's `ψ(t) ⋆ ψ(t')` action.
-/

public section

namespace Papers.arxiv_2207_10979

open TauCeti
open scoped Papers.arxiv_2207_10979

section Cocycle

/-- The twisted dihedral 2-cocycle `α_λ : D_{2n} × D_{2n} → Fˣ` taking the value `λ` when both
arguments are reflections `sr _` and `1` otherwise (Equation `\eqref{cocycle}`). -/
@[expose] def cocycleAlpha {F : Type*} [CommRing F] (n : ℕ) (lam : Fˣ) :
    DihedralGroup n → DihedralGroup n → Fˣ
  | DihedralGroup.sr _, DihedralGroup.sr _ => lam
  | _, _ => 1

@[simp]
theorem cocycleAlpha_r_left {F : Type*} [CommRing F] {n : ℕ} (lam : Fˣ) (i : ZMod n)
    (h : DihedralGroup n) :
    cocycleAlpha n lam (DihedralGroup.r i) h = 1 := rfl

@[simp]
theorem cocycleAlpha_r_right {F : Type*} [CommRing F] {n : ℕ} (lam : Fˣ)
    (g : DihedralGroup n) (j : ZMod n) :
    cocycleAlpha n lam g (DihedralGroup.r j) = 1 := by
  cases g <;> rfl

@[simp]
theorem cocycleAlpha_sr_sr {F : Type*} [CommRing F] {n : ℕ} (lam : Fˣ) (i j : ZMod n) :
    cocycleAlpha n lam (DihedralGroup.sr i) (DihedralGroup.sr j) = lam := rfl

/-- `cocycleAlpha n lam` is a normalized factor set / 2-cocycle (Lemma 3). -/
instance instIsFactorSetCocycleAlpha {F : Type*} [CommRing F] (n : ℕ) (lam : Fˣ) :
    IsFactorSet (cocycleAlpha n lam) where
  cocycle g h k := by
    cases g <;> cases h <;> cases k <;> simp
  one_left g := by
    change cocycleAlpha n lam (DihedralGroup.r 0) g = 1
    exact cocycleAlpha_r_left lam 0 g

/-- Condition (1) of Lemma 2 holds for `cocycleAlpha n lam` (Lemma 3). -/
theorem cocycleAlpha_cond1 {F : Type*} [CommRing F] (n : ℕ) (lam : Fˣ) (i j : ZMod n) :
    cocycleAlpha n lam (DihedralGroup.r i) (DihedralGroup.r (j - i)) =
      cocycleAlpha n lam (DihedralGroup.r (j - i)) (DihedralGroup.r i) := by
  simp

/-- Condition (2) of Lemma 2 holds for `cocycleAlpha n lam` (Lemma 3). -/
theorem cocycleAlpha_cond2 {F : Type*} [CommRing F] (n : ℕ) (lam : Fˣ) (i j : ZMod n) :
    cocycleAlpha n lam (DihedralGroup.sr (i + j)) (DihedralGroup.sr (i + j)) *
        cocycleAlpha n lam (DihedralGroup.sr i) (DihedralGroup.sr (i + j)) =
      cocycleAlpha n lam (DihedralGroup.sr (-i)) (DihedralGroup.sr (-i)) *
        cocycleAlpha n lam (DihedralGroup.sr (-(i + j))) (DihedralGroup.sr (-i)) := by
  simp

/-- For `α_λ`, multiplication inside `F^{α_λ} C_n` is commutative (Lemma 2(1) + Lemma 3). -/
theorem mul_comm_rotation_cocycleAlpha {F : Type*} [CommRing F] {n : ℕ} (lam : Fˣ)
    {a b : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)}
    (ha : a ∈ rotationSubmodule (cocycleAlpha n lam))
    (hb : b ∈ rotationSubmodule (cocycleAlpha n lam)) :
    a * b = b * a :=
  mul_comm_rotation_of_cocycleCond (cocycleAlpha n lam) (cocycleAlpha_cond1 n lam) ha hb

/-- For `α_λ`, `a * adjunct b = b * adjunct a` for all `a, b ∈ Γ_{α_λ}`
(Lemma 2(2) + Lemma 3). -/
theorem mul_adjunct_comm_reversible_cocycleAlpha {F : Type*} [CommRing F] {n : ℕ} [NeZero n]
    (lam : Fˣ) {a b : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)}
    (ha : a ∈ reversibleSubmodule (cocycleAlpha n lam))
    (hb : b ∈ reversibleSubmodule (cocycleAlpha n lam)) :
    a * adjunct (cocycleAlpha n lam) b = b * adjunct (cocycleAlpha n lam) a :=
  mul_adjunct_comm_reversible_of_cocycleCond (cocycleAlpha n lam)
    (cocycleAlpha_cond2 n lam) ha hb

end Cocycle

section Isomorphisms

/-- If `lam = μ ^ 2` is a square in `Fˣ`, then `F[D_{2n}]` and `F^{α_λ} D_{2n}` are isomorphic as
`F`-algebras via the diagonal rescaling `r i ↦ r i`, `sr i ↦ μ⁻¹ • sr i`
(Lemma 4, "if" direction). -/
noncomputable def algEquiv_untwisted_of_isSquare {F : Type*} [CommRing F] (n : ℕ)
    (lam μ : Fˣ) (hsq : μ ^ 2 = lam) :
    twistedMonoidAlgebra F (DihedralGroup n) (1 : DihedralGroup n → DihedralGroup n → Fˣ) ≃ₐ[F]
      twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam) :=
  TwistedMonoidAlgebra.equivOfCoboundary (cocycleAlpha n lam) 1
    (fun g ↦ match g with
      | DihedralGroup.r _ => 1
      | DihedralGroup.sr _ => μ⁻¹)
    (fun g h ↦ by
      cases g <;> cases h <;>
        simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
          DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, ← hsq, sq, mul_assoc])

/-- `F[D_{2n}]` and `F^{α_λ} D_{2n}` are isomorphic as `F`-algebras if and only if `λ` is a square
in `F` (Lemma 4). -/
theorem algEquiv_untwisted_iff_isSquare {F : Type*} [CommRing F]
    (n : ℕ) (lam : Fˣ) :
    Nonempty (twistedMonoidAlgebra F (DihedralGroup n)
        (1 : DihedralGroup n → DihedralGroup n → Fˣ) ≃ₐ[F]
      twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) ↔
      IsSquare (lam : F) := by
  constructor
  · rintro ⟨e⟩
    let aug : twistedMonoidAlgebra F (DihedralGroup n)
        (1 : DihedralGroup n → DihedralGroup n → Fˣ) →ₐ[F] F :=
      TwistedMonoidAlgebra.lift (fun _ : DihedralGroup n ↦ (1 : F)) rfl (fun _ _ ↦ by simp)
    let χ : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam) →ₐ[F] F :=
      aug.comp e.symm.toAlgHom
    let y : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam) :=
      basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0)
    have hy2 : y * y = (lam : F) • (1 : twistedMonoidAlgebra F (DihedralGroup n)
        (cocycleAlpha n lam)) := by
      simp only [y, basisElem_mul, DihedralGroup.sr_mul_sr, sub_self, cocycleAlpha_sr_sr,
        DihedralGroup.r_zero, basisElem_one]
    have hχy2 : χ (y * y) = (lam : F) := by
      rw [hy2, map_smul, map_one, smul_eq_mul, mul_one]
    rw [map_mul] at hχy2
    exact ⟨χ y, hχy2.symm⟩
  · rintro ⟨u, hu⟩
    have hu0 : IsUnit u := by
      rw [isUnit_iff_exists_inv]
      refine ⟨u * ((lam⁻¹ : Fˣ) : F), ?_⟩
      calc
        u * (u * ((lam⁻¹ : Fˣ) : F)) = (u * u) * ((lam⁻¹ : Fˣ) : F) := by ring
        _ = (lam : F) * ((lam⁻¹ : Fˣ) : F) := by rw [← hu]
        _ = 1 := by simp
    let μ : Fˣ := hu0.unit
    have hμ : μ ^ 2 = lam := by
      ext
      simpa [μ, sq] using hu.symm
    exact ⟨algEquiv_untwisted_of_isSquare n lam μ hμ⟩

private theorem ringChar_ne_two_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) : ringChar F ≠ 2 := by
  intro hchar
  have : CharP F 2 := hchar ▸ ringChar.charP F
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hord : addOrderOf (1 : F) = 2 := by
    rw [addOrderOf_eq_iff (by decide)]
    refine ⟨by simpa [two_nsmul] using h2, fun m hm0 hm2 hm_eq ↦ ?_⟩
    interval_cases m
    simp at hm_eq
  have hdvd : 2 ∣ Fintype.card F := hord ▸ addOrderOf_dvd_card (x := (1 : F))
  rcases hdvd with ⟨k, hk⟩
  rcases hq with ⟨m, hm⟩
  omega

/-- Over a finite field `F` of odd cardinality `q = Fintype.card F`, `F[D_{2n}]` and
`F^{α_λ} D_{2n}` are isomorphic as `F`-algebras if and only if `λ ^ ((q - 1) / 2) = 1`
(Lemma 4). -/
theorem algEquiv_untwisted_iff_pow_div_two {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) (n : ℕ) (lam : Fˣ) :
    Nonempty (twistedMonoidAlgebra F (DihedralGroup n)
        (1 : DihedralGroup n → DihedralGroup n → Fˣ) ≃ₐ[F]
      twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) ↔
      (lam : F) ^ ((Fintype.card F - 1) / 2) = 1 := by
  rw [algEquiv_untwisted_iff_isSquare n lam,
    FiniteField.isSquare_iff (ringChar_ne_two_of_odd_card hq) (Units.ne_zero lam)]
  have hdiv : Fintype.card F / 2 = (Fintype.card F - 1) / 2 := by
    rcases hq with ⟨k, hk⟩
    omega
  rw [hdiv]

/-- If `lam₁` and `lam₂` satisfy `lam₂ = μ ^ 2 * lam₁` (which holds whenever both are non-squares
in a finite field `F_q` of odd characteristic), then `F^{α_{λ₁}} D_{2n} ≃ₐ[F] F^{α_{λ₂}} D_{2n}`
(Lemma 5). -/
noncomputable def algEquiv_of_ratio_isSquare {F : Type*} [CommRing F] (n : ℕ)
    (lam₁ lam₂ μ : Fˣ) (hsq : μ ^ 2 * lam₁ = lam₂) :
    twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam₁) ≃ₐ[F]
      twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam₂) :=
  TwistedMonoidAlgebra.equivOfCoboundary (cocycleAlpha n lam₂) (cocycleAlpha n lam₁)
    (fun g ↦ match g with
      | DihedralGroup.r _ => 1
      | DihedralGroup.sr _ => μ⁻¹)
    (fun g h ↦ by
      have hsq' : lam₂ * (μ⁻¹ * μ⁻¹) = lam₁ := by
        rw [← hsq, sq, mul_comm (μ * μ) lam₁, mul_assoc lam₁, mul_assoc μ,
          ← mul_assoc μ μ⁻¹, mul_inv_cancel, one_mul, mul_inv_cancel, mul_one]
      cases g <;> cases h <;>
        simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
          DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, hsq'])

/-- In a finite field `F`, any two non-squares `lam₁, lam₂ : Fˣ` have a square ratio
`lam₂ = μ ^ 2 * lam₁`, hence yield isomorphic twisted dihedral group algebras
`F^{α_{λ₁}} D_{2n} ≃ₐ[F] F^{α_{λ₂}} D_{2n}` (Lemma 5; vacuous in characteristic `2` where every
element of `F` is a square). -/
theorem nonempty_algEquiv_of_not_isSquare {F : Type*} [Field F] [Finite F]
    (n : ℕ) (lam₁ lam₂ : Fˣ)
    (h₁ : ¬ IsSquare (lam₁ : F)) (h₂ : ¬ IsSquare (lam₂ : F)) :
    Nonempty (twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam₁) ≃ₐ[F]
      twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam₂)) := by
  let _instF : Fintype F := Fintype.ofFinite F
  rcases Nat.even_or_odd (Fintype.card F) with heven | hq
  · obtain ⟨m, hp, hcard⟩ := FiniteField.card F (ringChar F)
    have h2dvd : 2 ∣ (ringChar F) ^ (m : ℕ) := hcard ▸ even_iff_two_dvd.mp heven
    have hchar2 : ringChar F = 2 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd)).symm
    exact absurd (FiniteField.isSquare_of_char_two hchar2 (lam₁ : F)) h₁
  · have hchar := ringChar_ne_two_of_odd_card hq
    have hp1 : (lam₁ : F) ^ (Fintype.card F / 2) ≠ 1 :=
      fun h ↦ h₁ ((FiniteField.isSquare_iff hchar (Units.ne_zero lam₁)).mpr h)
    have hp2 : (lam₂ : F) ^ (Fintype.card F / 2) ≠ 1 :=
      fun h ↦ h₂ ((FiniteField.isSquare_iff hchar (Units.ne_zero lam₂)).mpr h)
    have h2mul : 2 * (Fintype.card F / 2) = Fintype.card F - 1 := by
      rcases hq with ⟨k, hk⟩
      omega
    have heuler1 : (lam₁ : F) ^ (Fintype.card F / 2) = -1 := by
      have hsq1 : ((lam₁ : F) ^ (Fintype.card F / 2)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, h2mul]
        exact FiniteField.pow_card_sub_one_eq_one (a := (lam₁ : F)) (Units.ne_zero lam₁)
      rcases sq_eq_one_iff.mp hsq1 with h | h
      · exact absurd h hp1
      · exact h
    have heuler2 : (lam₂ : F) ^ (Fintype.card F / 2) = -1 := by
      have hsq2 : ((lam₂ : F) ^ (Fintype.card F / 2)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, h2mul]
        exact FiniteField.pow_card_sub_one_eq_one (a := (lam₂ : F)) (Units.ne_zero lam₂)
      rcases sq_eq_one_iff.mp hsq2 with h | h
      · exact absurd h hp2
      · exact h
    have hsq : IsSquare ((lam₂ * lam₁⁻¹ : Fˣ) : F) := by
      rw [FiniteField.isSquare_iff hchar (Units.ne_zero (lam₂ * lam₁⁻¹)), Units.val_mul, mul_pow,
        heuler2, Units.val_inv_eq_inv_val, inv_pow, heuler1]
      ring
    rcases hsq with ⟨u, hu⟩
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hu
      exact Units.ne_zero (lam₂ * lam₁⁻¹) hu
    let μ : Fˣ := Units.mk0 u hu0
    have hratio : μ ^ 2 * lam₁ = lam₂ := by
      ext
      have hu' : (μ : F) * (μ : F) = (lam₂ : F) * (lam₁⁻¹ : Fˣ) := by simpa [μ] using hu.symm
      calc
        ((μ ^ 2 * lam₁ : Fˣ) : F) = (μ : F) * (μ : F) * (lam₁ : F) := by
          simp [sq, mul_assoc]
        _ = ((lam₂ : F) * (lam₁⁻¹ : Fˣ)) * (lam₁ : F) := by rw [hu']
        _ = (lam₂ : F) := by simp
    exact ⟨algEquiv_of_ratio_isSquare n lam₁ lam₂ μ hratio⟩

end Isomorphisms

section KeyExchangeAndSemigroupAction

variable {F : Type*} [CommRing F] {n : ℕ} [NeZero n] (lam : Fˣ)

/-- Public key `pk = s * h * t` in `F^{α_λ} D_{2n}` (Protocol 1). -/
noncomputable def keyExchangePK
    (h : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam))
    (s t : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) :
    twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam) :=
  s * h * t

/-- Shared key `s₁ * pk_B * t₁^` computed by Alice or Bob in Protocol 1. -/
noncomputable def keyExchangeShared
    (pk s t : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) :
    twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam) :=
  s * pk * adjunct (cocycleAlpha n lam) t

/-- Correctness of Protocol 1: for `s₁, s₂ ∈ F^{α_λ} C_n` and `t₁, t₂ ∈ Γ_{α_λ}`, Alice and Bob
derive the exact same shared key `K_A = K_B` (Section 3.2). -/
theorem keyExchange_correctness
    (h s₁ s₂ t₁ t₂ : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam))
    (hs₁ : s₁ ∈ rotationSubmodule (cocycleAlpha n lam))
    (hs₂ : s₂ ∈ rotationSubmodule (cocycleAlpha n lam))
    (ht₁ : t₁ ∈ reversibleSubmodule (cocycleAlpha n lam))
    (ht₂ : t₂ ∈ reversibleSubmodule (cocycleAlpha n lam)) :
    keyExchangeShared lam (keyExchangePK lam h s₂ t₂) s₁ t₁ =
      keyExchangeShared lam (keyExchangePK lam h s₁ t₁) s₂ t₂ := by
  simp only [keyExchangeShared, keyExchangePK]
  have hs : s₁ * s₂ = s₂ * s₁ := mul_comm_rotation_cocycleAlpha lam hs₁ hs₂
  have ht : t₂ * adjunct (cocycleAlpha n lam) t₁ =
      t₁ * adjunct (cocycleAlpha n lam) t₂ :=
    mul_adjunct_comm_reversible_cocycleAlpha lam ht₂ ht₁
  calc
    s₁ * (s₂ * h * t₂) * adjunct (cocycleAlpha n lam) t₁
        = (s₁ * s₂) * h * (t₂ * adjunct (cocycleAlpha n lam) t₁) := by simp only [mul_assoc]
    _ = (s₂ * s₁) * h * (t₁ * adjunct (cocycleAlpha n lam) t₂) := by rw [hs, ht]
    _ = s₂ * (s₁ * h * t₁) * adjunct (cocycleAlpha n lam) t₂ := by simp only [mul_assoc]

/-- The Dihedral Product Decomposition (DPD) Problem predicate: given `h` and `pk`, `(s̃, t̃)`
is a valid solution iff `s̃ ∈ F^{α_λ} C_n`, `t̃ ∈ Γ_{α_λ}`, and `s̃ * h * t̃ = pk`
(Definition 6). -/
@[expose] def IsDPDSolution
    (h pk s' t' : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) : Prop :=
  s' ∈ rotationSubmodule (cocycleAlpha n lam) ∧
    t' ∈ reversibleSubmodule (cocycleAlpha n lam) ∧
    s' * h * t' = pk

/-- General Semigroup Action Problem predicate: given `x, y : X`, `s' : S` is a valid solution
iff `s' • x = y` (Definition 8). -/
@[expose] def IsSAPSolution {S X : Type*} [Monoid S] [MulAction S X] (x y : X) (s' : S) : Prop :=
  s' • x = y

/-- For `t ∈ F^{α_λ} C_n y`, `adjunct (cocycleAlpha n lam) t = λ • t`. -/
private theorem adjunct_eq_smul_of_mem_reflection
    {t : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)}
    (ht : t ∈ reflectionSubmodule (cocycleAlpha n lam)) :
    adjunct (cocycleAlpha n lam) t = (lam : F) • t := by
  have ht' : t = ∑ i : ZMod n,
      coord (cocycleAlpha n lam) t (DihedralGroup.sr i) •
        basisElem (cocycleAlpha n lam) (DihedralGroup.sr i) := by
    conv_lhs => rw [eq_sum_r_add_sum_sr (cocycleAlpha n lam) t]
    simp [coord_r_eq_zero_of_mem_reflection (cocycleAlpha n lam) ht]
  conv_lhs => rw [ht']
  conv_rhs => rw [ht']
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, adjunct_basisElem, DihedralGroup.inv_sr, cocycleAlpha_sr_sr, smul_comm]

/-- For `t ∈ Γ_{α_λ}`, multiplying `t` on the right by `y = basisElem (sr 0)` gives
`t * y = λ • ψ(t)`. -/
private theorem reversible_mul_y
    {t : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)}
    (ht : t ∈ reversibleSubmodule (cocycleAlpha n lam)) :
    t * basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0) =
      (lam : F) • (psi (cocycleAlpha n lam)
        ⟨t, ((mem_reversibleSubmodule_iff (cocycleAlpha n lam) t).mp ht).1⟩).1 := by
  have ht_mem := (mem_reversibleSubmodule_iff (cocycleAlpha n lam) t).mp ht
  have ht' : t = ∑ i : ZMod n,
      coord (cocycleAlpha n lam) t (DihedralGroup.sr i) •
        basisElem (cocycleAlpha n lam) (DihedralGroup.sr i) := by
    conv_lhs => rw [eq_sum_r_add_sum_sr (cocycleAlpha n lam) t]
    simp [coord_r_eq_zero_of_mem_reflection (cocycleAlpha n lam) ht_mem.1]
  calc
    t * basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0) =
        (∑ i : ZMod n, coord (cocycleAlpha n lam) t (DihedralGroup.sr i) •
          basisElem (cocycleAlpha n lam) (DihedralGroup.sr i)) *
          basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0) := by
      rw [← ht']
    _ = ∑ i : ZMod n,
          (lam : F) • (coord (cocycleAlpha n lam) t (DihedralGroup.sr (-i)) •
            basisElem (cocycleAlpha n lam) (DihedralGroup.r (-i))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_mul_assoc, basisElem_mul, DihedralGroup.sr_mul_sr, cocycleAlpha_sr_sr,
        zero_sub, ht_mem.2 i, smul_smul, smul_smul, mul_comm]
    _ = (lam : F) • ∑ i : ZMod n,
          coord (cocycleAlpha n lam) t (DihedralGroup.sr (-i)) •
            basisElem (cocycleAlpha n lam) (DihedralGroup.r (-i)) := by
      rw [← Finset.smul_sum]
    _ = (lam : F) • (psi (cocycleAlpha n lam) ⟨t, ht_mem.1⟩).1 := by
      congr 1
      have hcomp := Equiv.sum_comp (Equiv.neg (ZMod n)) fun i ↦
        coord (cocycleAlpha n lam) t (DihedralGroup.sr i) •
          basisElem (cocycleAlpha n lam) (DihedralGroup.r i)
      ext g
      rcases g with j | j
      · have hcoord := congrArg (fun x ↦ coord (cocycleAlpha n lam) x (DihedralGroup.r j)) hcomp
        simpa [coord_psi, ht_mem.2 j] using hcoord
      · rw [coord_sr_eq_zero_of_mem_rotation (cocycleAlpha n lam)
          (psi (cocycleAlpha n lam) ⟨t, ht_mem.1⟩).2 j]
        classical
        simp [coord_sum, coord_smul, coord_basisElem]

/-- For `t₁, t₂ ∈ Γ_{α_λ}`, `((psi (cocycleAlpha n lam)).symm (⟨t₁ * t₂, ...⟩)).1 ∈ Γ_{α_λ}`. -/
private theorem psi_symm_mul_mem_reversible
    {t₁ t₂ : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)}
    (ht₁ : t₁ ∈ reversibleSubmodule (cocycleAlpha n lam))
    (ht₂ : t₂ ∈ reversibleSubmodule (cocycleAlpha n lam)) :
    ((psi (cocycleAlpha n lam)).symm
      ⟨t₁ * t₂, mul_mem_rotation_of_mem_reflection (cocycleAlpha n lam)
        ((mem_reversibleSubmodule_iff (cocycleAlpha n lam) t₁).mp ht₁).1
        ((mem_reversibleSubmodule_iff (cocycleAlpha n lam) t₂).mp ht₂).1⟩).1 ∈
      reversibleSubmodule (cocycleAlpha n lam) := by
  classical
  have ht₁_mem := (mem_reversibleSubmodule_iff (cocycleAlpha n lam) t₁).mp ht₁
  have ht₂_mem := (mem_reversibleSubmodule_iff (cocycleAlpha n lam) t₂).mp ht₂
  have hprod : ∀ i : ZMod n,
      coord (cocycleAlpha n lam) (t₁ * t₂) (DihedralGroup.r i) =
        (lam : F) * ∑ k : ZMod n,
          coord (cocycleAlpha n lam) t₁ (DihedralGroup.sr k) *
            coord (cocycleAlpha n lam) t₂ (DihedralGroup.sr (k + i)) := by
    intro i
    have ht₁' : t₁ = ∑ k : ZMod n,
        coord (cocycleAlpha n lam) t₁ (DihedralGroup.sr k) •
          basisElem (cocycleAlpha n lam) (DihedralGroup.sr k) := by
      conv_lhs => rw [eq_sum_r_add_sum_sr (cocycleAlpha n lam) t₁]
      simp [coord_r_eq_zero_of_mem_reflection (cocycleAlpha n lam) ht₁_mem.1]
    have ht₂' : t₂ = ∑ m : ZMod n,
        coord (cocycleAlpha n lam) t₂ (DihedralGroup.sr m) •
          basisElem (cocycleAlpha n lam) (DihedralGroup.sr m) := by
      conv_lhs => rw [eq_sum_r_add_sum_sr (cocycleAlpha n lam) t₂]
      simp [coord_r_eq_zero_of_mem_reflection (cocycleAlpha n lam) ht₂_mem.1]
    calc
      coord (cocycleAlpha n lam) (t₁ * t₂) (DihedralGroup.r i) =
          coord (cocycleAlpha n lam)
            ((∑ k : ZMod n, coord (cocycleAlpha n lam) t₁ (DihedralGroup.sr k) •
                basisElem (cocycleAlpha n lam) (DihedralGroup.sr k)) *
              (∑ m : ZMod n, coord (cocycleAlpha n lam) t₂ (DihedralGroup.sr m) •
                basisElem (cocycleAlpha n lam) (DihedralGroup.sr m)))
            (DihedralGroup.r i) := by
        rw [← ht₁', ← ht₂']
      _ = ∑ k : ZMod n, ∑ m : ZMod n,
            coord (cocycleAlpha n lam) t₁ (DihedralGroup.sr k) *
              coord (cocycleAlpha n lam) t₂ (DihedralGroup.sr m) *
              ((lam : F) *
                coord (cocycleAlpha n lam)
                  (basisElem (cocycleAlpha n lam) (DihedralGroup.r (m - k)))
                  (DihedralGroup.r i)) := by
        rw [Finset.sum_mul, coord_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_mul_assoc, Finset.mul_sum, Finset.smul_sum, coord_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_smul_comm, basisElem_mul, DihedralGroup.sr_mul_sr, cocycleAlpha_sr_sr,
          smul_smul, smul_smul, coord_smul]
        ring
      _ = ∑ k : ZMod n,
            coord (cocycleAlpha n lam) t₁ (DihedralGroup.sr k) *
              coord (cocycleAlpha n lam) t₂ (DihedralGroup.sr (k + i)) * (lam : F) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsub : ∀ m : ZMod n,
            (DihedralGroup.r (m - k) = DihedralGroup.r i) ↔ m = k + i := by
          intro m
          rw [DihedralGroup.r.injEq, sub_eq_iff_eq_add', add_comm]
        simp only [coord_basisElem, mul_ite, mul_one, mul_zero, hsub, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      _ = (lam : F) * ∑ k : ZMod n,
            coord (cocycleAlpha n lam) t₁ (DihedralGroup.sr k) *
              coord (cocycleAlpha n lam) t₂ (DihedralGroup.sr (k + i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
  rw [mem_reversibleSubmodule_iff]
  refine ⟨((psi (cocycleAlpha n lam)).symm _).2, fun i ↦ ?_⟩
  conv_lhs => rw [← neg_neg i]
  rw [coord_psi_symm, coord_psi_symm, hprod (-i), hprod i]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ -k)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun k₁ _ k₂ _ (h : -k₁ = -k₂) ↦ neg_injective h)
    (fun m _ ↦ ⟨-m, Finset.mem_univ _, neg_neg m⟩)
    (fun k _ ↦ ?_)
  have h1 := ht₁_mem.2 k
  have h2 := ht₂_mem.2 (k + -i)
  have hneg : -(k + -i) = -k + i := by ring
  rw [h1, h2, hneg]

end KeyExchangeAndSemigroupAction

/-- The image `ψ(Γ_{α_λ}) ⊆ F^{α_λ} C_n` of the reversible subspace under `ψ`, forming a
commutative submonoid of `F^{α_λ} C_n` where `u * v = λ⁻² • (ψ⁻¹(u) * (ψ⁻¹(v))^)`
(Section 3.3.1). -/
noncomputable abbrev ReversibleSemigroup (F : Type*) [CommRing F] (n : ℕ) [NeZero n]
    (lam : Fˣ) : Type _ :=
  {u : rotationSubmodule (cocycleAlpha n lam) //
    ((psi (cocycleAlpha n lam)).symm u).1 ∈ reversibleSubmodule (cocycleAlpha n lam)}

section SemigroupAction

variable {F : Type*} [CommRing F] {n : ℕ} [NeZero n] (lam : Fˣ)

/-- Map a reversible element `t ∈ Γ_{α_λ}` into `ReversibleSemigroup F n lam`. -/
noncomputable def psiReversible {t : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)}
    (ht : t ∈ reversibleSubmodule (cocycleAlpha n lam)) :
    ReversibleSemigroup F n lam :=
  ⟨psi (cocycleAlpha n lam)
      ⟨t, ((mem_reversibleSubmodule_iff (cocycleAlpha n lam) t).mp ht).1⟩, by
    simpa only [LinearEquiv.symm_apply_apply] using ht⟩

@[simp]
theorem psiReversible_coe_symm
    {t : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)}
    (ht : t ∈ reversibleSubmodule (cocycleAlpha n lam)) :
    ((psi (cocycleAlpha n lam)).symm (psiReversible lam ht).1).1 = t := by
  simp [psiReversible]

/-- Multiplication on `ReversibleSemigroup F n lam` induced by `F^{α_λ} C_n`
(`u * v = λ⁻² • (ψ⁻¹(u) * (ψ⁻¹(v))^)`). -/
noncomputable def reversibleMul (u v : ReversibleSemigroup F n lam) :
    ReversibleSemigroup F n lam :=
  ⟨⟨((lam⁻¹ : Fˣ) : F) ^ 2 •
      (((psi (cocycleAlpha n lam)).symm u.1).1 *
        adjunct (cocycleAlpha n lam) ((psi (cocycleAlpha n lam)).symm v.1).1),
    Submodule.smul_mem _ _
      (mul_mem_rotation_of_mem_reflection (cocycleAlpha n lam)
        ((mem_reversibleSubmodule_iff (cocycleAlpha n lam) _).mp u.2).1
        (adjunct_mem_reflection (cocycleAlpha n lam)
          ((mem_reversibleSubmodule_iff (cocycleAlpha n lam) _).mp v.2).1))⟩, by
    have hu_refl := ((mem_reversibleSubmodule_iff (cocycleAlpha n lam) _).mp u.2).1
    have hv_refl := ((mem_reversibleSubmodule_iff (cocycleAlpha n lam) _).mp v.2).1
    have hadj : adjunct (cocycleAlpha n lam) ((psi (cocycleAlpha n lam)).symm v.1).1 =
        (lam : F) • ((psi (cocycleAlpha n lam)).symm v.1).1 :=
      adjunct_eq_smul_of_mem_reflection lam hv_refl
    have hsimp : ((lam⁻¹ : Fˣ) : F) ^ 2 •
        (((psi (cocycleAlpha n lam)).symm u.1).1 *
          adjunct (cocycleAlpha n lam) ((psi (cocycleAlpha n lam)).symm v.1).1) =
        ((lam⁻¹ : Fˣ) : F) •
          (((psi (cocycleAlpha n lam)).symm u.1).1 *
            ((psi (cocycleAlpha n lam)).symm v.1).1) := by
      rw [hadj, mul_smul_comm, sq, mul_smul, ← Units.smul_def, ← Units.smul_def,
        ← Units.smul_def, smul_smul, smul_smul, inv_mul_cancel_right, Units.smul_def]
    have hsub : (⟨((lam⁻¹ : Fˣ) : F) ^ 2 •
        (((psi (cocycleAlpha n lam)).symm u.1).1 *
          adjunct (cocycleAlpha n lam) ((psi (cocycleAlpha n lam)).symm v.1).1),
        Submodule.smul_mem _ _
          (mul_mem_rotation_of_mem_reflection (cocycleAlpha n lam) hu_refl
            (adjunct_mem_reflection (cocycleAlpha n lam) hv_refl))⟩ :
          rotationSubmodule (cocycleAlpha n lam)) =
        ((lam⁻¹ : Fˣ) : F) •
          ⟨((psi (cocycleAlpha n lam)).symm u.1).1 *
            ((psi (cocycleAlpha n lam)).symm v.1).1,
            mul_mem_rotation_of_mem_reflection (cocycleAlpha n lam) hu_refl hv_refl⟩ :=
      Subtype.ext hsimp
    rw [hsub, (psi (cocycleAlpha n lam)).symm.map_smul]
    exact Submodule.smul_mem _ _ (psi_symm_mul_mem_reversible lam u.2 v.2)⟩

private theorem psi_symm_mul_psi_symm
    (u v : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam))
    (hu : u ∈ rotationSubmodule (cocycleAlpha n lam))
    (hv : v ∈ rotationSubmodule (cocycleAlpha n lam))
    (hv_sym : ∀ j : ZMod n,
      coord (cocycleAlpha n lam) v (DihedralGroup.r j) =
        coord (cocycleAlpha n lam) v (DihedralGroup.r (-j))) :
    ((psi (cocycleAlpha n lam)).symm ⟨u, hu⟩).1 *
      ((psi (cocycleAlpha n lam)).symm ⟨v, hv⟩).1 =
      (lam : F) • (u * v) := by
  have hu_psi : ((psi (cocycleAlpha n lam)).symm ⟨u, hu⟩).1 = ∑ i : ZMod n,
      coord (cocycleAlpha n lam) u (DihedralGroup.r i) •
        basisElem (cocycleAlpha n lam) (DihedralGroup.sr (-i)) := by
    conv_lhs =>
      rw [eq_sum_r_add_sum_sr (cocycleAlpha n lam) ((psi (cocycleAlpha n lam)).symm ⟨u, hu⟩).1]
    simp only [coord_r_eq_zero_of_mem_reflection (cocycleAlpha n lam)
      ((psi (cocycleAlpha n lam)).symm ⟨u, hu⟩).2, zero_smul, Finset.sum_const_zero, zero_add]
    refine (Equiv.sum_comp (Equiv.neg (ZMod n)) fun i ↦
      coord (cocycleAlpha n lam) ((psi (cocycleAlpha n lam)).symm ⟨u, hu⟩).1
        (DihedralGroup.sr i) • basisElem (cocycleAlpha n lam) (DihedralGroup.sr i)).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [coord_psi_symm]
  have hv_psi : ((psi (cocycleAlpha n lam)).symm ⟨v, hv⟩).1 = ∑ j : ZMod n,
      coord (cocycleAlpha n lam) v (DihedralGroup.r j) •
        basisElem (cocycleAlpha n lam) (DihedralGroup.sr (-j)) := by
    conv_lhs =>
      rw [eq_sum_r_add_sum_sr (cocycleAlpha n lam) ((psi (cocycleAlpha n lam)).symm ⟨v, hv⟩).1]
    simp only [coord_r_eq_zero_of_mem_reflection (cocycleAlpha n lam)
      ((psi (cocycleAlpha n lam)).symm ⟨v, hv⟩).2, zero_smul, Finset.sum_const_zero, zero_add]
    refine (Equiv.sum_comp (Equiv.neg (ZMod n)) fun j ↦
      coord (cocycleAlpha n lam) ((psi (cocycleAlpha n lam)).symm ⟨v, hv⟩).1
        (DihedralGroup.sr j) • basisElem (cocycleAlpha n lam) (DihedralGroup.sr j)).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [coord_psi_symm]
  have hu' : u = ∑ i : ZMod n,
      coord (cocycleAlpha n lam) u (DihedralGroup.r i) •
        basisElem (cocycleAlpha n lam) (DihedralGroup.r i) := by
    conv_lhs => rw [eq_sum_r_add_sum_sr (cocycleAlpha n lam) u]
    simp [coord_sr_eq_zero_of_mem_rotation (cocycleAlpha n lam) hu]
  have hv' : v = ∑ j : ZMod n,
      coord (cocycleAlpha n lam) v (DihedralGroup.r j) •
        basisElem (cocycleAlpha n lam) (DihedralGroup.r j) := by
    conv_lhs => rw [eq_sum_r_add_sum_sr (cocycleAlpha n lam) v]
    simp [coord_sr_eq_zero_of_mem_rotation (cocycleAlpha n lam) hv]
  calc
    ((psi (cocycleAlpha n lam)).symm ⟨u, hu⟩).1 * ((psi (cocycleAlpha n lam)).symm ⟨v, hv⟩).1 =
        (∑ i : ZMod n, coord (cocycleAlpha n lam) u (DihedralGroup.r i) •
          basisElem (cocycleAlpha n lam) (DihedralGroup.sr (-i))) *
        (∑ j : ZMod n, coord (cocycleAlpha n lam) v (DihedralGroup.r j) •
          basisElem (cocycleAlpha n lam) (DihedralGroup.sr (-j))) := by
      rw [← hu_psi, ← hv_psi]
    _ = (lam : F) • ∑ i : ZMod n, ∑ j : ZMod n,
          (coord (cocycleAlpha n lam) u (DihedralGroup.r i) *
            coord (cocycleAlpha n lam) v (DihedralGroup.r j)) •
            basisElem (cocycleAlpha n lam) (DihedralGroup.r (i - j)) := by
      rw [Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_mul_assoc, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul_comm, basisElem_mul, DihedralGroup.sr_mul_sr, cocycleAlpha_sr_sr,
        smul_smul, smul_smul, smul_smul, sub_neg_eq_add, add_comm (-j) i, ← sub_eq_add_neg]
      congr 1
      ring
    _ = (lam : F) • ∑ i : ZMod n, ∑ j : ZMod n,
          (coord (cocycleAlpha n lam) u (DihedralGroup.r i) *
            coord (cocycleAlpha n lam) v (DihedralGroup.r j)) •
            basisElem (cocycleAlpha n lam) (DihedralGroup.r (i + j)) := by
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine (Equiv.sum_comp (Equiv.neg (ZMod n)) fun j ↦
        (coord (cocycleAlpha n lam) u (DihedralGroup.r i) *
          coord (cocycleAlpha n lam) v (DihedralGroup.r j)) •
          basisElem (cocycleAlpha n lam) (DihedralGroup.r (i - j))).symm.trans ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Equiv.neg_apply, ← hv_sym j, sub_neg_eq_add]
    _ = (lam : F) • (u * v) := by
      congr 1
      conv_rhs => rw [hu', hv']
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_mul_assoc, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul_comm, basisElem_mul, DihedralGroup.r_mul_r, cocycleAlpha_r_left,
        Units.val_one, one_smul, smul_smul]

private theorem reversibleMul_val (u v : ReversibleSemigroup F n lam) :
    (reversibleMul lam u v).1.1 = u.1.1 * v.1.1 := by
  have hv_sym : ∀ j : ZMod n,
      coord (cocycleAlpha n lam) v.1.1 (DihedralGroup.r j) =
        coord (cocycleAlpha n lam) v.1.1 (DihedralGroup.r (-j)) := by
    intro j
    have h := ((mem_reversibleSubmodule_iff (cocycleAlpha n lam) _).mp v.2).2 (-j)
    rw [coord_psi_symm, coord_psi_symm] at h
    exact h
  have hv_refl := ((mem_reversibleSubmodule_iff (cocycleAlpha n lam) _).mp v.2).1
  have hprod := psi_symm_mul_psi_symm lam u.1.1 v.1.1 u.1.2 v.1.2 hv_sym
  change ((lam⁻¹ : Fˣ) : F) ^ 2 •
      (((psi (cocycleAlpha n lam)).symm u.1).1 *
        adjunct (cocycleAlpha n lam) ((psi (cocycleAlpha n lam)).symm v.1).1) = _
  rw [adjunct_eq_smul_of_mem_reflection lam hv_refl, mul_smul_comm, hprod, sq,
    mul_smul, ← Units.smul_def, ← Units.smul_def, ← Units.smul_def, ← Units.smul_def,
    smul_smul, smul_smul, smul_smul, inv_mul_cancel_right, inv_mul_cancel, one_smul]

/-- Commutative monoid (and semigroup) structure on `ψ(Γ_{α_λ})` with multiplication
`u ⋆ v := λ⁻² • (ψ⁻¹(u) * (ψ⁻¹(v))^) = u * v ∈ F^{α_λ} C_n` (Section 3.3.1). -/
noncomputable instance instCommMonoidReversibleSemigroup :
    CommMonoid (ReversibleSemigroup F n lam) where
  mul := reversibleMul lam
  mul_assoc u v w := by
    apply Subtype.ext
    apply Subtype.ext
    change (reversibleMul lam (reversibleMul lam u v) w).1.1 =
      (reversibleMul lam u (reversibleMul lam v w)).1.1
    simp only [reversibleMul_val, mul_assoc]
  one := ⟨⟨1, (mem_rotationSubalgebra_iff (cocycleAlpha n lam)).mp
      (one_mem (rotationSubalgebra (cocycleAlpha n lam)))⟩, by
    rw [mem_reversibleSubmodule_iff]
    refine ⟨((psi (cocycleAlpha n lam)).symm _).2, fun i ↦ ?_⟩
    conv_lhs => rw [← neg_neg i]
    rw [coord_psi_symm, coord_psi_symm]
    dsimp only
    rw [← basisElem_one (cocycleAlpha n lam), ← DihedralGroup.r_zero]
    simp only [coord_basisElem, DihedralGroup.r.injEq, eq_comm (a := (0 : ZMod n)), neg_eq_zero]⟩
  one_mul u := by
    apply Subtype.ext
    apply Subtype.ext
    change (reversibleMul lam ⟨⟨1, _⟩, _⟩ u).1.1 = u.1.1
    rw [reversibleMul_val]
    exact one_mul u.1.1
  mul_one u := by
    apply Subtype.ext
    apply Subtype.ext
    change (reversibleMul lam u ⟨⟨1, _⟩, _⟩).1.1 = u.1.1
    rw [reversibleMul_val]
    exact mul_one u.1.1
  mul_comm u v := by
    apply Subtype.ext
    apply Subtype.ext
    change (reversibleMul lam u v).1.1 = (reversibleMul lam v u).1.1
    rw [reversibleMul_val, reversibleMul_val]
    exact mul_comm_rotation_cocycleAlpha lam u.1.2 v.1.2

/-- `rotationSubalgebra (cocycleAlpha n lam)` is commutative (from Lemma 2(1) and Lemma 3). -/
noncomputable instance instCommRingRotationSubalgebra :
    CommRing (rotationSubalgebra (cocycleAlpha n lam)) :=
  { (inferInstance : Ring (rotationSubalgebra (cocycleAlpha n lam))) with
    mul_comm := fun a b ↦ Subtype.ext <|
      mul_comm_rotation_cocycleAlpha lam
        ((mem_rotationSubalgebra_iff (cocycleAlpha n lam)).mp a.2)
        ((mem_rotationSubalgebra_iff (cocycleAlpha n lam)).mp b.2) }

/-- Commutative semigroup action of `F^{α_λ} C_n × ψ(Γ_{α_λ})` on `F^{α_λ} D_{2n}` defined by
`(s, u) • h = s * h * u` (Proposition 1, parity-consistent formulation). -/
noncomputable instance instMulActionDPD :
    MulAction (rotationSubalgebra (cocycleAlpha n lam) × ReversibleSemigroup F n lam)
      (twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) where
  smul p h := p.1.1 * h * p.2.1.1
  one_smul h := by
    change (1 : rotationSubalgebra (cocycleAlpha n lam)).1 * h *
      (1 : ReversibleSemigroup F n lam).1.1 = h
    change (1 : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) * h * 1 = h
    rw [one_mul, mul_one]
  mul_smul p q h := by
    change (p.1 * q.1).1 * h * (p.2 * q.2).1.1 = p.1.1 * (q.1.1 * h * q.2.1.1) * p.2.1.1
    change (p.1.1 * q.1.1) * h * (reversibleMul lam p.2 q.2).1.1 =
      p.1.1 * (q.1.1 * h * q.2.1.1) * p.2.1.1
    rw [reversibleMul_val, mul_comm_rotation_cocycleAlpha lam p.2.1.2 q.2.1.2]
    simp only [mul_assoc]

/-- Equivalence between the DPD problem and the Semigroup Action Problem for the commutative
semigroup `F^{α_λ} C_n × ψ(Γ_{α_λ})` acting on `F^{α_λ} D_{2n}`: `(s', t')` solves
`s' * h * t' = pk` iff `(s', ψ(t')) • h = λ⁻¹ • (pk * y)` (Lemma 6). -/
theorem isDPDSolution_iff_isSAPSolution
    (h pk s' t' : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) :
    IsDPDSolution lam h pk s' t' ↔
      ∃ (hs' : s' ∈ rotationSubalgebra (cocycleAlpha n lam))
        (ht' : t' ∈ reversibleSubmodule (cocycleAlpha n lam)),
        IsSAPSolution h
          (((lam⁻¹ : Fˣ) : F) • (pk * basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0)))
          ((⟨s', hs'⟩ : rotationSubalgebra (cocycleAlpha n lam)), psiReversible lam ht') := by
  have hy_inv : basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0) *
      basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0) =
      (lam : F) • (1 : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) := by
    simp only [basisElem_mul, DihedralGroup.sr_mul_sr, sub_self, cocycleAlpha_sr_sr,
      DihedralGroup.r_zero, basisElem_one]
  constructor
  · rintro ⟨hs', ht', heq⟩
    refine ⟨(mem_rotationSubalgebra_iff (cocycleAlpha n lam)).mpr hs', ht', ?_⟩
    change s' * h * (psiReversible lam ht').1.1 =
      ((lam⁻¹ : Fˣ) : F) • (pk * basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0))
    have hty := reversible_mul_y lam ht'
    calc
      s' * h * (psiReversible lam ht').1.1 =
          ((lam⁻¹ : Fˣ) : F) • ((lam : F) • (s' * h * (psiReversible lam ht').1.1)) := by
        rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      _ = ((lam⁻¹ : Fˣ) : F) • (s' * h * ((lam : F) • (psiReversible lam ht').1.1)) := by
        rw [mul_smul_comm]
      _ = ((lam⁻¹ : Fˣ) : F) •
            (s' * h * (t' * basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0))) := by
        congr 2
        exact hty.symm
      _ = ((lam⁻¹ : Fˣ) : F) • (pk * basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0)) := by
        rw [← mul_assoc, heq]
  · rintro ⟨hs', ht', hsap⟩
    refine ⟨(mem_rotationSubalgebra_iff (cocycleAlpha n lam)).mp hs', ht', ?_⟩
    change s' * h * (psiReversible lam ht').1.1 =
      ((lam⁻¹ : Fˣ) : F) • (pk * basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0)) at hsap
    have h1 := congrArg
      (fun x ↦ ((lam : F) • x) * basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0)) hsap
    have hlhs : ((lam : F) • (s' * h * (psiReversible lam ht').1.1)) *
        basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0) =
        (lam : F) • (s' * h * t') := by
      have hty := reversible_mul_y lam ht'
      calc
        ((lam : F) • (s' * h * (psiReversible lam ht').1.1)) *
            basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0) =
            s' * h * (((lam : F) • (psiReversible lam ht').1.1) *
              basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0)) := by
          rw [smul_mul_assoc, ← mul_smul_comm, mul_assoc, mul_smul_comm, smul_mul_assoc]
        _ = s' * h * ((t' * basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0)) *
              basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0)) := by
          congr 2
          exact hty.symm
        _ = s' * h * (t' * (basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0) *
              basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0))) := by
          rw [mul_assoc t']
        _ = (lam : F) • (s' * h * t') := by
          rw [hy_inv, mul_smul_comm, mul_one, mul_smul_comm]
    have hrhs : ((lam : F) •
        (((lam⁻¹ : Fˣ) : F) • (pk * basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0)))) *
        basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0) =
        (lam : F) • pk := by
      rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul, mul_assoc, hy_inv,
        mul_smul_comm, mul_one]
    rw [hlhs, hrhs] at h1
    have h2 := congrArg (fun x ↦ ((lam⁻¹ : Fˣ) : F) • x) h1
    simpa [smul_smul, ← Units.val_mul] using h2

end SemigroupAction

end Papers.arxiv_2207_10979

end
