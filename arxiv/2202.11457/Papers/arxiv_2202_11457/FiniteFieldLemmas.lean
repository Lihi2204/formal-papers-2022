module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanmin Guo, Ruihu Li, Yang Liu, Hao Song,
   "Duality of generalized twisted Reed-Solomon codes and Hermitian self-dual MDS or NMDS
   codes", arXiv:2202.11457 (v1), https://arxiv.org/abs/2202.11457. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.Coding.HermitianDual
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import TauCeti.FieldTheory.Finite.PowAddSelf
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Finite Field Lemmas and Twisted-Polynomial Identities

Formalizes Lemmas 4 and 5 of Section 3.4 of Guo–Li–Liu–Song (`arXiv:2202.11457v1`), plus
quadratic-field root counting, `{1, β}` linear independence over `𝔽_q`, Frobenius polynomial
evaluation, affine-substitution twisted-polynomial identities, and MDS/NMDS algebraic bridges,
under standard Lean axioms.

## Main declarations

* **Lemma 4 & sign**: `add_q_pow_fixed_of_natCard_eq_sq`,
  `add_q_pow_eq_pow_succ_of_natCard_eq_sq`, `add_q_pow_eq_pow_succ_of_primitive`,
  `add_q_pow_eq_pow_succ_of_isPrimitiveRoot`, `add_q_pow_eq_pow_succ_of_pow_q_ne`,
  `neg_one_pow_q_of_natCard_eq_sq`.
* **Lemma 5 & root counts**: `natCard_pow_add_pow_pred_add_one_eq`,
  `card_filter_pow_add_pow_pred_add_one_eq`, `exists_pow_add_pow_pred_add_one_eq_zero_ne`,
  `exists_pow_add_pow_pred_add_one_eq_zero_ne_two`,
  `exists_scaled_pow_add_pow_pred_add_one_eq_zero_ne`,
  `exists_scaled_pow_add_pow_pred_add_one_eq_zero_ne_two`, `natCard_pow_pred_eq_neg_one`,
  `two_le_natCard_pow_pred_eq_neg_one_of_three_le`, `exists_pow_pred_eq_neg_one_ne`,
  `exists_pow_pred_eq_neg_one_ne_two`, `exists_scaled_pow_pred_eq_neg_one_ne`,
  `exists_scaled_pow_pred_eq_neg_one_ne_two`.
* **Independence & Frobenius / affine**: `pow_q_ne_of_primitive`,
  `exists_primitive_not_fixed_of_natCard_eq_sq`, `eq_zero_of_mul_add_eq_zero_of_pow_q_eq`,
  `eval_pow_q_eq_eval_map_qFrobeniusEquiv`, `twistedPlusPoly_frobenius_eval`,
  `comp_affine_mem_degreeLT`, `coeff_X_pow_comp_affine_self`, `coeff_X_pow_comp_affine_pred`,
  `twistedPlusPoly_comp_affine`, `twistedPlusPoly_comp_affine_div`.
* **MDS / NMDS bridges**: `not_mul_eq_neg_one_of_pow_q_eq_neg_and_fixed`,
  `two_mul_sum_eq_of_twisted_eq_zero`.
-/

public section

namespace Papers.arxiv_2202_11457

open Polynomial

/-! ### Shared arithmetic and finite-field helpers -/

section Helpers

private lemma exists_prime_pow_of_natCard_eq_sq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) :
    ∃ (p m : ℕ), Nat.Prime p ∧ CharP F p ∧ 0 < m ∧ q = p ^ m := by
  let := Fintype.ofFinite F
  obtain ⟨k, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have hcard' : Nat.card F = ringChar F ^ (k : ℕ) := Nat.card_eq_fintype_card.trans hcard
  obtain ⟨m, _, hqm⟩ := (Nat.dvd_prime_pow hp).mp ⟨q, by rw [← hcard', hq, sq]⟩
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
    have h1 := FiniteField.one_lt_of_natCard_eq_sq hq; simp [hm0, hqm] at h1
  exact ⟨ringChar F, m, hp, ringChar.charP F, hm0, hqm⟩

private lemma sq_sub_one_eq {q : ℕ} (hq1 : 1 < q) : q ^ 2 - 1 = (q + 1) * (q - 1) := by
  zify [hq1.le, show 1 ≤ q ^ 2 by nlinarith]; ring

private lemma orderOf_eq_of_primitive {F : Type*} [Field F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) {ω : Fˣ} (hω : ∀ x : Fˣ, x ∈ Subgroup.zpowers ω) :
    orderOf ω = q ^ 2 - 1 := by
  have htop : Subgroup.zpowers ω = ⊤ := eq_top_iff.mpr fun x _ ↦ hω x
  rw [← Nat.card_zpowers, htop, Subgroup.card_top, Nat.card_units, hq]

private lemma exists_ne_of_two_le_natCard {α : Type*} (p : α → Prop) [Finite {x : α // p x}]
    (hcard : 2 ≤ Nat.card {x : α // p x}) (c : α) :
    ∃ x : α, p x ∧ x ≠ c := by
  classical
  have h1 : 1 < Nat.card {x : α // p x} := lt_of_lt_of_le Nat.one_lt_two hcard
  have _ : Nontrivial {x : α // p x} := Finite.one_lt_card_iff_nontrivial.mp h1
  by_cases hc : p c
  · obtain ⟨⟨x, hx⟩, hne⟩ := exists_ne (⟨c, hc⟩ : {x : α // p x})
    exact ⟨x, hx, fun h ↦ hne (Subtype.ext h)⟩
  · obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.mp (lt_trans Nat.zero_lt_one h1)).1
    exact ⟨x, hx, fun h ↦ hc (h ▸ hx)⟩

private lemma exists_ne_two_of_three_le_natCard {α : Type*} (p : α → Prop)
    (hcard : 3 ≤ Nat.card {x : α // p x}) (c₁ c₂ : α) :
    ∃ x : α, p x ∧ x ≠ c₁ ∧ x ≠ c₂ := by
  classical
  by_contra! hall
  let f : {x : α // p x} → Bool := fun y ↦ decide ((y : α) = c₁)
  have hf : Function.Injective f := fun a b hab ↦ Subtype.ext <| by
    by_cases ha : (a : α) = c₁
    · exact ha.trans (by simpa [f, ha] using hab : (b : α) = c₁).symm
    · have hb : (b : α) ≠ c₁ := by simpa [f, ha] using hab
      exact (hall a.1 a.2 ha).trans (hall b.1 b.2 hb).symm
  have hle : Nat.card {x : α // p x} ≤ Nat.card Bool :=
    Finite.card_le_of_injective' hf (by simp)
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
  omega

end Helpers

/-! ### Lemma 4 and quadratic Frobenius sign -/

section Lemma4

/-- Over a finite field `F` of cardinality `q ^ 2`, `ω ^ q + ω` is fixed by `x ↦ x ^ q`
for every `ω : F`. -/
theorem add_q_pow_fixed_of_natCard_eq_sq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (ω : F) :
    (ω ^ q + ω) ^ q = ω ^ q + ω := by
  rw [← FiniteField.qFrobeniusEquiv_apply hq (ω ^ q + ω),
    ← FiniteField.qFrobeniusEquiv_apply hq ω, map_add,
    FiniteField.qFrobeniusEquiv_involutive hq ω, FiniteField.qFrobeniusEquiv_apply, add_comm]

/-- Over a finite field `F` of cardinality `q ^ 2`, for every `ω : F` there exists `ξ : F` with
`ω ^ q + ω = ξ ^ (q + 1)`. -/
theorem add_q_pow_eq_pow_succ_of_natCard_eq_sq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (ω : F) :
    ∃ ξ : F, ω ^ q + ω = ξ ^ (q + 1) := by
  obtain ⟨ξ, hξ⟩ :=
    FiniteField.exists_pow_succ_eq_of_pow_eq hq (add_q_pow_fixed_of_natCard_eq_sq hq ω)
  exact ⟨ξ, hξ.symm⟩

private lemma add_q_pow_eq_pow_succ_of_orderOf_eq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) {ω : Fˣ} (hord : orderOf ω = q ^ 2 - 1) :
    ((ω : F) ^ q + (ω : F)) ^ q = (ω : F) ^ q + (ω : F) ∧
      (ω : F) ^ q + (ω : F) ≠ 0 ∧
      ∃ ξ : F, ξ ≠ 0 ∧ (ω : F) ^ q + (ω : F) = ξ ^ (q + 1) := by
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hne : (ω : F) ^ q + (ω : F) ≠ 0 := by
    intro hzero
    have hpred : (ω : F) ^ (q - 1) = -1 := mul_right_cancel₀ ω.ne_zero (by
      rw [← pow_succ, Nat.sub_add_cancel hq1.le, add_eq_zero_iff_eq_neg.mp hzero, neg_one_mul])
    have hsq : ω ^ (2 * (q - 1)) = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, mul_comm 2 (q - 1), pow_mul, hpred]; norm_num)
    have hdvd : (q + 1) * (q - 1) ∣ 2 * (q - 1) := by
      rw [← sq_sub_one_eq hq1, ← hord]; exact orderOf_dvd_of_pow_eq_one hsq
    have hle : q + 1 ≤ 2 :=
      Nat.le_of_dvd (by decide) ((Nat.mul_dvd_mul_iff_right (by omega)).mp hdvd)
    omega
  have hfix := add_q_pow_fixed_of_natCard_eq_sq hq (ω : F)
  obtain ⟨ξ, hξ0, hξ⟩ := FiniteField.exists_pow_succ_eq_of_pow_eq_ne_zero hq hfix hne
  exact ⟨hfix, hne, ξ, hξ0, hξ.symm⟩

/-- Cyclic generator form of norm-trace representation: if `ω : Fˣ` generates `Fˣ` in a finite
field `F` of cardinality `q ^ 2`, then `(ω : F) ^ q + ω` is fixed by `x ↦ x ^ q`, is nonzero, and
equals `ξ ^ (q + 1)` for some nonzero `ξ : F`. -/
theorem add_q_pow_eq_pow_succ_of_primitive {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) {ω : Fˣ} (hω : ∀ x : Fˣ, x ∈ Subgroup.zpowers ω) :
    ((ω : F) ^ q + (ω : F)) ^ q = (ω : F) ^ q + (ω : F) ∧
      (ω : F) ^ q + (ω : F) ≠ 0 ∧
      ∃ ξ : F, ξ ≠ 0 ∧ (ω : F) ^ q + (ω : F) = ξ ^ (q + 1) :=
  add_q_pow_eq_pow_succ_of_orderOf_eq hq (orderOf_eq_of_primitive hq hω)

/-- `IsPrimitiveRoot` form of norm-trace representation: if `ω : F` is a primitive
`(Nat.card F - 1)`-th root of unity in a finite field `F` of cardinality `q ^ 2`, then
`ω ^ q + ω` is fixed by `x ↦ x ^ q`, is nonzero, and equals `ξ ^ (q + 1)` for some nonzero
`ξ : F`. -/
theorem add_q_pow_eq_pow_succ_of_isPrimitiveRoot {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) {ω : F} (hω : IsPrimitiveRoot ω (Nat.card F - 1)) :
    (ω ^ q + ω) ^ q = ω ^ q + ω ∧ ω ^ q + ω ≠ 0 ∧
      ∃ ξ : F, ξ ≠ 0 ∧ ω ^ q + ω = ξ ^ (q + 1) := by
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hω0 : ω ≠ 0 := hω.ne_zero (Nat.sub_pos_of_lt (by rw [hq]; nlinarith)).ne'
  have hord : orderOf (Units.mk0 ω hω0) = q ^ 2 - 1 := by
    rw [← hq]; exact (IsPrimitiveRoot.coe_units_iff.mp hω).eq_orderOf.symm
  simpa using add_q_pow_eq_pow_succ_of_orderOf_eq hq hord

/-- For any `β : F` with `β ^ q ≠ β`, `β ^ q + β` is fixed by `x ↦ x ^ q` and equals `ξ ^ (q + 1)`
for some `ξ : F`. Note that in odd characteristic `β ^ q + β = 0` is possible (when `β ^ q = -β`),
in which case `ξ = 0`. -/
theorem add_q_pow_eq_pow_succ_of_pow_q_ne {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) {β : F} (_hβ : β ^ q ≠ β) :
    (β ^ q + β) ^ q = β ^ q + β ∧ ∃ ξ : F, β ^ q + β = ξ ^ (q + 1) :=
  ⟨add_q_pow_fixed_of_natCard_eq_sq hq β, add_q_pow_eq_pow_succ_of_natCard_eq_sq hq β⟩

/-- Over a finite field `F` of cardinality `q ^ 2`, `(-1 : F) ^ q = -1` (both in characteristic
`2` and when `q` is odd). -/
theorem neg_one_pow_q_of_natCard_eq_sq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) :
    (-1 : F) ^ q = -1 := by
  rw [← FiniteField.qFrobeniusEquiv_apply hq (-1), map_neg, map_one]

end Lemma4

/-! ### Root counting for `ζ ^ q + ζ ^ (q - 1) + 1 = 0` -/

section Lemma5

/-- Over a finite field `F` of cardinality `q ^ 2`, the equation `ζ ^ q + ζ ^ (q - 1) + 1 = 0`
has exactly `q` distinct nonzero roots in `F`. -/
theorem natCard_pow_add_pow_pred_add_one_eq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) :
    Nat.card {ζ : F // ζ ≠ 0 ∧ ζ ^ q + ζ ^ (q - 1) + 1 = 0} = q := by
  obtain ⟨p, m, hp, hchar, _, hqm⟩ := exists_prime_pow_of_natCard_eq_sq hq
  let _ : ExpChar F p := @ExpChar.prime F _ p hp hchar
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hK : Nat.card F = (p ^ m) ^ 2 := by rw [← hqm, hq]
  have hneg1 : (-1 : F) ^ (p ^ m) = -1 := hqm ▸ neg_one_pow_q_of_natCard_eq_sq hq
  have hcount : Nat.card {z : F // z ^ q + z = -1} = q := by
    simpa [hqm] using TauCeti.FiniteField.natCard_pow_add_self_eq hK hneg1
  have hz_ne : ∀ z : F, z ^ q + z = -1 → z ≠ 0 := by
    rintro z hz rfl; rw [zero_pow (Nat.ne_zero_of_lt hq1), zero_add] at hz
    exact zero_ne_one (neg_eq_zero.mp hz.symm).symm
  let e : {z : F // z ^ q + z = -1} ≃ {ζ : F // ζ ≠ 0 ∧ ζ ^ q + ζ ^ (q - 1) + 1 = 0} :=
    { toFun := fun ⟨z, hz⟩ ↦
        ⟨z⁻¹, inv_ne_zero (hz_ne z hz), by
          have hz0 := hz_ne z hz
          have h1 : z ^ q * (z⁻¹) ^ q = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
          have h2 : z ^ q * (z⁻¹) ^ (q - 1) = z := by
            nth_rw 1 [← Nat.sub_add_cancel hq1.le]
            rw [pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ hz0, one_pow, mul_one]
          exact (mul_eq_zero.mp (by linear_combination h1 + h2 + hz :
            z ^ q * ((z⁻¹) ^ q + (z⁻¹) ^ (q - 1) + 1) = 0)).resolve_left (pow_ne_zero q hz0)⟩
      invFun := fun ⟨ζ, hζ0, hζ⟩ ↦
        ⟨ζ⁻¹, by
          have h1 : ζ ^ q * (ζ⁻¹) ^ q = 1 := by rw [← mul_pow, mul_inv_cancel₀ hζ0, one_pow]
          have h2 : ζ ^ q * ζ⁻¹ = ζ ^ (q - 1) := by
            nth_rw 1 [← Nat.sub_add_cancel hq1.le]
            rw [pow_succ, mul_assoc, mul_inv_cancel₀ hζ0, mul_one]
          exact mul_left_cancel₀ (pow_ne_zero q hζ0)
            (by linear_combination h1 + h2 + hζ : ζ ^ q * ((ζ⁻¹) ^ q + ζ⁻¹) = ζ ^ q * (-1))⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (inv_inv _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (inv_inv _) }
  rw [← Nat.card_congr e, hcount]

/-- `Finset.card` version of `natCard_pow_add_pow_pred_add_one_eq`. -/
theorem card_filter_pow_add_pow_pred_add_one_eq {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {q : ℕ} (hq : Nat.card F = q ^ 2) :
    (Finset.univ.filter fun ζ : F ↦ ζ ≠ 0 ∧ ζ ^ q + ζ ^ (q - 1) + 1 = 0).card = q := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact natCard_pow_add_pow_pred_add_one_eq hq

/-- Root avoidance for `ζ ^ q + ζ ^ (q - 1) + 1 = 0`: for any `c : F`, there exists `ζ ≠ 0`
satisfying `ζ ^ q + ζ ^ (q - 1) + 1 = 0` and `ζ ≠ c`. -/
theorem exists_pow_add_pow_pred_add_one_eq_zero_ne {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (c : F) :
    ∃ ζ : F, ζ ≠ 0 ∧ ζ ^ q + ζ ^ (q - 1) + 1 = 0 ∧ ζ ≠ c := by
  have hcard : 2 ≤ Nat.card {ζ : F // ζ ≠ 0 ∧ ζ ^ q + ζ ^ (q - 1) + 1 = 0} := by
    rw [natCard_pow_add_pow_pred_add_one_eq hq]; exact FiniteField.one_lt_of_natCard_eq_sq hq
  obtain ⟨ζ, ⟨hζ0, hζ⟩, hne⟩ := exists_ne_of_two_le_natCard _ hcard c
  exact ⟨ζ, hζ0, hζ, hne⟩

/-- Two-value root avoidance for `ζ ^ q + ζ ^ (q - 1) + 1 = 0` when `3 ≤ q`: for any
`c₁ c₂ : F`, there exists `ζ ≠ 0` satisfying `ζ ^ q + ζ ^ (q - 1) + 1 = 0`, `ζ ≠ c₁`, and
`ζ ≠ c₂`. -/
theorem exists_pow_add_pow_pred_add_one_eq_zero_ne_two {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q) (c₁ c₂ : F) :
    ∃ ζ : F, ζ ≠ 0 ∧ ζ ^ q + ζ ^ (q - 1) + 1 = 0 ∧ ζ ≠ c₁ ∧ ζ ≠ c₂ := by
  have hcard : 3 ≤ Nat.card {ζ : F // ζ ≠ 0 ∧ ζ ^ q + ζ ^ (q - 1) + 1 = 0} := by
    rw [natCard_pow_add_pow_pred_add_one_eq hq]; exact hq3
  obtain ⟨ζ, ⟨hζ0, hζ⟩, hne₁, hne₂⟩ := exists_ne_two_of_three_le_natCard _ hcard c₁ c₂
  exact ⟨ζ, hζ0, hζ, hne₁, hne₂⟩

private lemma scaled_pow_add_pow_pred_add_one_eq_zero {F : Type*} [Field F] [Finite F]
    {q : ℕ} (hq : Nat.card F = q ^ 2) {β B b ζ : F} (hβ : β ≠ 0) (hb : b = β ^ (q - 1))
    (hB0 : B ≠ 0) (hBfix : (B * β⁻¹) ^ q = B * β⁻¹) (hζ : ζ ^ q + ζ ^ (q - 1) + 1 = 0) :
    B * b * (B⁻¹ * ζ) ^ q + b * (B⁻¹ * ζ) ^ (q - 1) + 1 = 0 := by
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hBβ_pred : (B * β⁻¹) ^ (q - 1) = 1 :=
    mul_right_cancel₀ (mul_ne_zero hB0 (inv_ne_zero hβ))
      (by rw [← pow_succ, Nat.sub_add_cancel hq1.le, hBfix, one_mul])
  have hBpred : B ^ (q - 1) = b := by
    rw [← mul_one B, ← inv_mul_cancel₀ hβ, ← mul_assoc, mul_pow, hBβ_pred, one_mul, hb]
  have hBq : B * b = B ^ q := by rw [← hBpred, ← pow_succ', Nat.sub_add_cancel hq1.le]
  have h1 : B ^ q * (B⁻¹) ^ q = 1 := by rw [← mul_pow, mul_inv_cancel₀ hB0, one_pow]
  have h2 : B ^ (q - 1) * (B⁻¹) ^ (q - 1) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hB0, one_pow]
  rw [hBq, ← hBpred, mul_pow, mul_pow]
  linear_combination ζ ^ q * h1 + ζ ^ (q - 1) * h2 + hζ

/-- Scaled root avoidance: given `β ≠ 0`, `b = β ^ (q - 1)`, and `B ≠ 0` with
`(B * β⁻¹) ^ q = B * β⁻¹`, for any `c : F` there exists `η ≠ 0` with
`B * b * η ^ q + b * η ^ (q - 1) + 1 = 0` and `η ≠ c`. -/
theorem exists_scaled_pow_add_pow_pred_add_one_eq_zero_ne {F : Type*} [Field F] [Finite F]
    {q : ℕ} (hq : Nat.card F = q ^ 2) {β B b : F} (hβ : β ≠ 0) (hb : b = β ^ (q - 1))
    (hB0 : B ≠ 0) (hBfix : (B * β⁻¹) ^ q = B * β⁻¹) (c : F) :
    ∃ η : F, η ≠ 0 ∧ B * b * η ^ q + b * η ^ (q - 1) + 1 = 0 ∧ η ≠ c := by
  obtain ⟨ζ, hζ0, hζ, hne⟩ := exists_pow_add_pow_pred_add_one_eq_zero_ne hq (B * c)
  refine ⟨B⁻¹ * ζ, mul_ne_zero (inv_ne_zero hB0) hζ0,
    scaled_pow_add_pow_pred_add_one_eq_zero hq hβ hb hB0 hBfix hζ, fun heq ↦ hne ?_⟩
  rw [← heq, ← mul_assoc, mul_inv_cancel₀ hB0, one_mul]

/-- Two-value scaled root avoidance: given `3 ≤ q`, `β ≠ 0`, `b = β ^ (q - 1)`, and `B ≠ 0`
with `(B * β⁻¹) ^ q = B * β⁻¹`, for any `c₁ c₂ : F` there exists `η ≠ 0` with
`B * b * η ^ q + b * η ^ (q - 1) + 1 = 0`, `η ≠ c₁`, and `η ≠ c₂`. -/
theorem exists_scaled_pow_add_pow_pred_add_one_eq_zero_ne_two {F : Type*} [Field F] [Finite F]
    {q : ℕ} (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q) {β B b : F} (hβ : β ≠ 0)
    (hb : b = β ^ (q - 1)) (hB0 : B ≠ 0) (hBfix : (B * β⁻¹) ^ q = B * β⁻¹) (c₁ c₂ : F) :
    ∃ η : F, η ≠ 0 ∧ B * b * η ^ q + b * η ^ (q - 1) + 1 = 0 ∧ η ≠ c₁ ∧ η ≠ c₂ := by
  obtain ⟨ζ, hζ0, hζ, hne₁, hne₂⟩ :=
    exists_pow_add_pow_pred_add_one_eq_zero_ne_two hq hq3 (B * c₁) (B * c₂)
  refine ⟨B⁻¹ * ζ, mul_ne_zero (inv_ne_zero hB0) hζ0,
    scaled_pow_add_pow_pred_add_one_eq_zero hq hβ hb hB0 hBfix hζ,
    fun heq ↦ hne₁ (by rw [← heq, ← mul_assoc, mul_inv_cancel₀ hB0, one_mul]),
    fun heq ↦ hne₂ (by rw [← heq, ← mul_assoc, mul_inv_cancel₀ hB0, one_mul])⟩

/-- Over `F` with `|F| = q ^ 2`, `ζ ^ (q - 1) = -1` has `q - 1` nonzero solutions. -/
theorem natCard_pow_pred_eq_neg_one {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) :
    Nat.card {ζ : F // ζ ≠ 0 ∧ ζ ^ (q - 1) = -1} = q - 1 := by
  obtain ⟨p, m, hp, hchar, _, hqm⟩ := exists_prime_pow_of_natCard_eq_sq hq
  let _ : ExpChar F p := @ExpChar.prime F _ p hp hchar
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hK : Nat.card F = (p ^ m) ^ 2 := by rw [← hqm, hq]
  obtain ⟨η₀, hη₀0, hη₀_sum⟩ :=
    TauCeti.FiniteField.exists_ne_zero_add_neg_one_pow_mul_pow_eq_zero hK 0
  have hη₀ : η₀ ^ (q - 1) = -1 := mul_right_cancel₀ hη₀0 (by
    rw [pow_zero, one_mul, ← hqm] at hη₀_sum
    rw [← pow_succ, Nat.sub_add_cancel hq1.le, eq_neg_of_add_eq_zero_right hη₀_sum, neg_one_mul])
  let u₀ : Fˣ := Units.mk0 η₀ hη₀0
  let K := (powMonoidHom (q - 1) : Fˣ →* Fˣ).ker
  let e : {ζ : F // ζ ≠ 0 ∧ ζ ^ (q - 1) = -1} ≃ K :=
    { toFun := fun ⟨ζ, hζ0, hζ⟩ ↦ ⟨Units.mk0 ζ hζ0 / u₀, by
        rw [MonoidHom.mem_ker, powMonoidHom_apply, div_pow, div_eq_one]
        exact Units.ext (by simp [u₀, hζ, hη₀])⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨((v * u₀ : Fˣ) : F), Units.ne_zero _, by
        rw [MonoidHom.mem_ker, powMonoidHom_apply] at hv
        simpa [u₀, hη₀] using congrArg Units.val (by rw [mul_pow, hv, one_mul] :
          (v * u₀) ^ (q - 1) = u₀ ^ (q - 1))⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp [u₀])
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Units.ext (by simp [u₀])) }
  have hdvd : q - 1 ∣ Nat.card Fˣ :=
    ⟨q + 1, by rw [Nat.card_units, hq, sq_sub_one_eq hq1, mul_comm]⟩
  rw [Nat.card_congr e, IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right hdvd]

/-- When `3 ≤ q`, `ζ ^ (q - 1) = -1` has at least `2` nonzero solutions in `F`. -/
theorem two_le_natCard_pow_pred_eq_neg_one_of_three_le {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q) :
    2 ≤ Nat.card {ζ : F // ζ ≠ 0 ∧ ζ ^ (q - 1) = -1} := by
  rw [natCard_pow_pred_eq_neg_one hq]; omega

/-- When `Nat.card F = q ^ 2` and `3 ≤ q`, for any forbidden element `c : F` there exists
`ζ ≠ 0` such that `ζ ^ (q - 1) = -1` and `ζ ≠ c`. -/
theorem exists_pow_pred_eq_neg_one_ne {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q) (c : F) :
    ∃ ζ : F, ζ ≠ 0 ∧ ζ ^ (q - 1) = -1 ∧ ζ ≠ c := by
  obtain ⟨ζ, ⟨hζ0, hζ⟩, hne⟩ :=
    exists_ne_of_two_le_natCard _ (two_le_natCard_pow_pred_eq_neg_one_of_three_le hq hq3) c
  exact ⟨ζ, hζ0, hζ, hne⟩

/-- When `Nat.card F = q ^ 2` and `5 ≤ q`, for any two forbidden elements `c₁ c₂ : F` there
exists `ζ ≠ 0` such that `ζ ^ (q - 1) = -1`, `ζ ≠ c₁`, and `ζ ≠ c₂`. -/
theorem exists_pow_pred_eq_neg_one_ne_two {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (hq5 : 5 ≤ q) (c₁ c₂ : F) :
    ∃ ζ : F, ζ ≠ 0 ∧ ζ ^ (q - 1) = -1 ∧ ζ ≠ c₁ ∧ ζ ≠ c₂ := by
  have hcard : 3 ≤ Nat.card {ζ : F // ζ ≠ 0 ∧ ζ ^ (q - 1) = -1} := by
    rw [natCard_pow_pred_eq_neg_one hq]; omega
  obtain ⟨ζ, ⟨hζ0, hζ⟩, hne₁, hne₂⟩ := exists_ne_two_of_three_le_natCard _ hcard c₁ c₂
  exact ⟨ζ, hζ0, hζ, hne₁, hne₂⟩

private lemma scaled_pow_pred_add_one_eq_zero {F : Type*} [Field F] {q : ℕ} {β b ζ : F}
    (hβ : β ≠ 0) (hb : b = β ^ (q - 1)) (hζ : ζ ^ (q - 1) = -1) :
    b * (β⁻¹ * ζ) ^ (q - 1) + 1 = 0 := by
  have h1 : β ^ (q - 1) * (β⁻¹) ^ (q - 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hβ, one_pow]
  rw [hb, mul_pow, ← mul_assoc, h1, one_mul, hζ, neg_add_cancel]

/-- Scaled `B = 0` root avoidance: given `3 ≤ q`, `β ≠ 0`, and `b = β ^ (q - 1)`, for any
`c : F` there exists `η ≠ 0` such that `b * η ^ (q - 1) + 1 = 0` and `η ≠ c`. -/
theorem exists_scaled_pow_pred_eq_neg_one_ne {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q) {β b : F} (hβ : β ≠ 0) (hb : b = β ^ (q - 1))
    (c : F) :
    ∃ η : F, η ≠ 0 ∧ b * η ^ (q - 1) + 1 = 0 ∧ η ≠ c := by
  obtain ⟨ζ, hζ0, hζ, hne⟩ := exists_pow_pred_eq_neg_one_ne hq hq3 (β * c)
  refine ⟨β⁻¹ * ζ, mul_ne_zero (inv_ne_zero hβ) hζ0,
    scaled_pow_pred_add_one_eq_zero hβ hb hζ,
    fun heq ↦ hne (by rw [← heq, ← mul_assoc, mul_inv_cancel₀ hβ, one_mul])⟩

/-- Two-value scaled `B = 0` root avoidance: given `5 ≤ q`, `β ≠ 0`, and `b = β ^ (q - 1)`,
for any `c₁ c₂ : F` there exists `η ≠ 0` such that `b * η ^ (q - 1) + 1 = 0`, `η ≠ c₁`, and
`η ≠ c₂`. -/
theorem exists_scaled_pow_pred_eq_neg_one_ne_two {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (hq5 : 5 ≤ q) {β b : F} (hβ : β ≠ 0) (hb : b = β ^ (q - 1))
    (c₁ c₂ : F) :
    ∃ η : F, η ≠ 0 ∧ b * η ^ (q - 1) + 1 = 0 ∧ η ≠ c₁ ∧ η ≠ c₂ := by
  obtain ⟨ζ, hζ0, hζ, hne₁, hne₂⟩ := exists_pow_pred_eq_neg_one_ne_two hq hq5 (β * c₁) (β * c₂)
  refine ⟨β⁻¹ * ζ, mul_ne_zero (inv_ne_zero hβ) hζ0,
    scaled_pow_pred_add_one_eq_zero hβ hb hζ,
    fun heq ↦ hne₁ (by rw [← heq, ← mul_assoc, mul_inv_cancel₀ hβ, one_mul]),
    fun heq ↦ hne₂ (by rw [← heq, ← mul_assoc, mul_inv_cancel₀ hβ, one_mul])⟩

end Lemma5

/-! ### Primitive elements and `{1, β}` linear independence over `𝔽_q` -/

section PrimitiveAndLinearIndep

/-- For a generator `ω : Fˣ` of `Fˣ` and `1 ≤ m ≤ q`, `((ω : F) ^ m) ^ q ≠ (ω : F) ^ m`. -/
theorem pow_q_ne_of_primitive_pow {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) {ω : Fˣ} (hω : ∀ x : Fˣ, x ∈ Subgroup.zpowers ω)
    {m : ℕ} (hm1 : 1 ≤ m) (hmq : m ≤ q) :
    ((ω : F) ^ m) ^ q ≠ (ω : F) ^ m := by
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  intro hfix
  have hmul_eq : ((ω : F) ^ m) ^ (q - 1) * (ω : F) ^ m = 1 * (ω : F) ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel hq1.le, hfix, one_mul]
  have hpred : ω ^ (m * (q - 1)) = 1 := Units.ext (by
    simpa [pow_mul] using mul_right_cancel₀ (pow_ne_zero m ω.ne_zero) hmul_eq)
  have hdvd : (q + 1) * (q - 1) ∣ m * (q - 1) := by
    rw [← sq_sub_one_eq hq1, ← orderOf_eq_of_primitive hq hω]; exact orderOf_dvd_of_pow_eq_one hpred
  have hle : q + 1 ≤ m :=
    Nat.le_of_dvd hm1 ((Nat.mul_dvd_mul_iff_right (Nat.sub_pos_of_lt hq1)).mp hdvd)
  omega

/-- Any generator `ω : Fˣ` of `Fˣ` in a finite field `F` of cardinality `q ^ 2` is not fixed
by `x ↦ x ^ q`. -/
theorem pow_q_ne_of_primitive {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) {ω : Fˣ} (hω : ∀ x : Fˣ, x ∈ Subgroup.zpowers ω) :
    (ω : F) ^ q ≠ (ω : F) := by
  simpa using pow_q_ne_of_primitive_pow hq hω le_rfl (FiniteField.one_lt_of_natCard_eq_sq hq).le

/-- Every finite field `F` of cardinality `q ^ 2` admits a cyclic generator `ω : Fˣ` that is
not fixed by `x ↦ x ^ q`. -/
theorem exists_primitive_not_fixed_of_natCard_eq_sq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) :
    ∃ ω : Fˣ, (∀ x : Fˣ, x ∈ Subgroup.zpowers ω) ∧ (ω : F) ^ q ≠ (ω : F) := by
  obtain ⟨ω, hω⟩ := IsCyclic.exists_generator (α := Fˣ)
  exact ⟨ω, hω, pow_q_ne_of_primitive hq hω⟩

/-- Linear independence of `{1, β}` over `𝔽_q` when `β ^ q ≠ β`: if `c₁ ^ q = c₁`,
`c₂ ^ q = c₂`, and `c₁ * β + c₂ = 0`, then `c₁ = 0 ∧ c₂ = 0`. -/
theorem eq_zero_of_mul_add_eq_zero_of_pow_q_eq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) {β : F} (hβ : β ^ q ≠ β) {c₁ c₂ : F}
    (hc₁ : c₁ ^ q = c₁) (hc₂ : c₂ ^ q = c₂) (h : c₁ * β + c₂ = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  let σ := FiniteField.qFrobeniusEquiv F q hq
  have hσ : c₁ * β ^ q + c₂ = 0 := by
    have hmap := congrArg σ h
    rw [map_zero, map_add, map_mul] at hmap
    simpa [σ, FiniteField.qFrobeniusEquiv_apply, hc₁, hc₂] using hmap
  have hc₁0 : c₁ = 0 :=
    (mul_eq_zero.mp (by linear_combination hσ - h : c₁ * (β ^ q - β) = 0)).resolve_right
      (sub_ne_zero.mpr hβ)
  exact ⟨hc₁0, by simpa [hc₁0] using h⟩

private lemma sub_pow_q_eq {F : Type*} [Field F] [Finite F] {q : ℕ} (hq : Nat.card F = q ^ 2)
    {a b : F} (ha : a ^ q = a) (hb : b ^ q = b) : (a - b) ^ q = a - b := by
  rw [← FiniteField.qFrobeniusEquiv_apply hq, map_sub,
    FiniteField.qFrobeniusEquiv_apply, FiniteField.qFrobeniusEquiv_apply, ha, hb]

/-- Coordinate uniqueness in `a * β + x` (`a, x ∈ 𝔽_q`) when `β ^ q ≠ β`. -/
theorem eq_of_mul_add_eq_mul_add_of_pow_q_eq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) {β : F} (hβ : β ^ q ≠ β) {c₁ c₂ d₁ d₂ : F}
    (hc₁ : c₁ ^ q = c₁) (hc₂ : c₂ ^ q = c₂) (hd₁ : d₁ ^ q = d₁) (hd₂ : d₂ ^ q = d₂)
    (h : c₁ * β + c₂ = d₁ * β + d₂) :
    c₁ = d₁ ∧ c₂ = d₂ := by
  obtain ⟨h1, h2⟩ := eq_zero_of_mul_add_eq_zero_of_pow_q_eq hq hβ
    (sub_pow_q_eq hq hc₁ hd₁) (sub_pow_q_eq hq hc₂ hd₂) (by linear_combination h)
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

/-- Coordinate uniqueness in `a + β * x` (`a, x ∈ 𝔽_q`) when `β ^ q ≠ β`. -/
theorem eq_of_add_mul_eq_add_mul_of_pow_q_eq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) {β : F} (hβ : β ^ q ≠ β) {a₁ x₁ a₂ x₂ : F}
    (ha₁ : a₁ ^ q = a₁) (hx₁ : x₁ ^ q = x₁) (ha₂ : a₂ ^ q = a₂) (hx₂ : x₂ ^ q = x₂)
    (h : a₁ + β * x₁ = a₂ + β * x₂) :
    a₁ = a₂ ∧ x₁ = x₂ := by
  obtain ⟨hx, ha⟩ := eq_of_mul_add_eq_mul_add_of_pow_q_eq hq hβ hx₁ ha₁ hx₂ ha₂
    (by linear_combination h)
  exact ⟨ha, hx⟩

end PrimitiveAndLinearIndep

/-! ### Frobenius polynomial evaluation and affine substitution -/

section FrobeniusAndAffine

/-- Applying the `q`-th power map to `p.eval x` equals evaluating `p.map qFrobeniusEquiv` at
`x ^ q`. -/
theorem eval_pow_q_eq_eval_map_qFrobeniusEquiv {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (p : F[X]) (x : F) :
    (p.eval x) ^ q =
      (p.map (FiniteField.qFrobeniusEquiv F q hq : F →+* F)).eval (x ^ q) := by
  rw [← FiniteField.qFrobeniusEquiv_apply hq (p.eval x), ← FiniteField.qFrobeniusEquiv_apply hq x]
  exact (Polynomial.eval_map_apply (FiniteField.qFrobeniusEquiv F q hq : F →+* F) x).symm

/-- Mapping by `qFrobeniusEquiv` preserves `Polynomial.degreeLT F k`. -/
theorem map_qFrobeniusEquiv_mem_degreeLT {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) {k : ℕ} {f : F[X]} (hf : f ∈ Polynomial.degreeLT F k) :
    f.map (FiniteField.qFrobeniusEquiv F q hq : F →+* F) ∈ Polynomial.degreeLT F k := by
  rw [Polynomial.mem_degreeLT] at hf ⊢
  exact Polynomial.degree_map_le.trans_lt hf

/-- Coefficients of `f.map (qFrobeniusEquiv F q hq)` are `q`-th powers of the coefficients of
`f`. -/
theorem coeff_map_qFrobeniusEquiv {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (f : F[X]) (i : ℕ) :
    (f.map (FiniteField.qFrobeniusEquiv F q hq : F →+* F)).coeff i = (f.coeff i) ^ q := by
  rw [Polynomial.coeff_map, RingHom.coe_coe, FiniteField.qFrobeniusEquiv_apply]

/-- Frobenius transform of a `(+)`-twisted polynomial `f + C (η * f.coeff (k - 1)) * X ^ k`. -/
theorem twistedPlusPoly_frobenius_eval {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) {k : ℕ} {f : F[X]} (hf : f ∈ Polynomial.degreeLT F k)
    (η x : F) :
    let h_low := f.map (FiniteField.qFrobeniusEquiv F q hq : F →+* F)
    h_low ∈ Polynomial.degreeLT F k ∧
      h_low.coeff (k - 1) = (f.coeff (k - 1)) ^ q ∧
      ((f + C (η * f.coeff (k - 1)) * X ^ k).eval x) ^ q =
        (h_low + C (η ^ q * h_low.coeff (k - 1)) * X ^ k).eval (x ^ q) := by
  let σ : F →+* F := FiniteField.qFrobeniusEquiv F q hq
  let h_low := f.map σ
  refine ⟨map_qFrobeniusEquiv_mem_degreeLT hq hf, coeff_map_qFrobeniusEquiv hq f (k - 1), ?_⟩
  rw [eval_pow_q_eq_eval_map_qFrobeniusEquiv hq]
  have hcoeff : σ (η * f.coeff (k - 1)) = η ^ q * h_low.coeff (k - 1) := by
    rw [map_mul, coeff_map_qFrobeniusEquiv hq f (k - 1)]
    simp only [σ, RingHom.coe_coe, FiniteField.qFrobeniusEquiv_apply]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X]
  rw [hcoeff]

private lemma mem_degreeLT_of_degree_le_of_coeff_eq_zero {F : Type*} [CommRing F] {k : ℕ}
    {p : F[X]} (hdeg : p.degree ≤ (k : WithBot ℕ)) (hcoeff : p.coeff k = 0) :
    p ∈ Polynomial.degreeLT F k := by
  rw [Polynomial.mem_degreeLT]
  by_cases hp0 : p = 0
  · rw [hp0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe k
  · have hp_lt : p.natDegree < k :=
      lt_of_le_of_ne (Polynomial.natDegree_le_of_degree_le hdeg) fun heq ↦
        Polynomial.leadingCoeff_ne_zero.mpr hp0 (by rw [Polynomial.leadingCoeff, heq, hcoeff])
    exact (Polynomial.natDegree_lt_iff_degree_lt hp0).mp hp_lt

/-- Affine substitution `X ↦ C r * X + C c` preserves `Polynomial.degreeLT F k`. -/
theorem comp_affine_mem_degreeLT {F : Type*} [CommRing F] {k : ℕ} {f : F[X]}
    (hf : f ∈ Polynomial.degreeLT F k) (r c : F) :
    f.comp (C r * X + C c) ∈ Polynomial.degreeLT F k := by
  rw [Polynomial.mem_degreeLT] at hf ⊢
  by_cases hfc : f.comp (C r * X + C c) = 0
  · rw [hfc, Polynomial.degree_zero]; exact WithBot.bot_lt_coe k
  · have hf0 : f ≠ 0 := by rintro rfl; exact hfc Polynomial.zero_comp
    have hq_deg : (C r * X + C c).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
          (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1))
    exact (Polynomial.natDegree_lt_iff_degree_lt hfc).mp (Polynomial.natDegree_comp_le.trans_lt
      (((Nat.mul_le_mul_left _ hq_deg).trans_eq (mul_one _)).trans_lt
        ((Polynomial.natDegree_lt_iff_degree_lt hf0).mpr hf)))

private lemma coeff_C_mul_X_add_C_pow {F : Type*} [CommRing F] {k i : ℕ} (hi : i ≤ k)
    (r c : F) :
    ((C r * X + C c) ^ k).coeff i = (k.choose i : F) * r ^ i * c ^ (k - i) := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ m ∈ Finset.range (k + 1),
      ((C r * X) ^ m * (C c) ^ (k - m) * (k.choose m : F[X])).coeff i =
        if m = i then (k.choose i : F) * r ^ i * c ^ (k - i) else 0 := by
    intro m _
    have hrew : (C r * X) ^ m * (C c) ^ (k - m) * (k.choose m : F[X]) =
        C ((k.choose m : F) * r ^ m * c ^ (k - m)) * X ^ m := by
      rw [mul_pow, ← C_pow, ← C_pow, ← map_natCast (C : F →+* F[X]), map_mul, map_mul]; ring
    rw [hrew, Polynomial.coeff_C_mul_X_pow]
    simp only [eq_comm (a := i)]
    split_ifs with h <;> [subst h; skip] <;> rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [Nat.lt_succ_of_le hi]

/-- The `k`-th coefficient of `(X ^ k).comp (C r * X + C c)` is `r ^ k`. -/
theorem coeff_X_pow_comp_affine_self {F : Type*} [CommRing F] (k : ℕ) (r c : F) :
    ((X ^ k : F[X]).comp (C r * X + C c)).coeff k = r ^ k := by
  rw [Polynomial.pow_comp, Polynomial.X_comp, coeff_C_mul_X_add_C_pow le_rfl]; simp

/-- For `1 ≤ k`, the `(k - 1)`-th coefficient of `(X ^ k).comp (C r * X + C c)` is
`k * r ^ (k - 1) * c`. -/
theorem coeff_X_pow_comp_affine_pred {F : Type*} [CommRing F] {k : ℕ} (hk : 1 ≤ k) (r c : F) :
    ((X ^ k : F[X]).comp (C r * X + C c)).coeff (k - 1) = (k : F) * r ^ (k - 1) * c := by
  rw [Polynomial.pow_comp, Polynomial.X_comp, coeff_C_mul_X_add_C_pow (Nat.sub_le k 1),
    Nat.choose_symm hk, Nat.sub_sub_self hk, Nat.choose_one_right, pow_one]

/-- For `1 ≤ k` and `f ∈ Polynomial.degreeLT F k`, the `(k - 1)`-th coefficient of
`f.comp (C r * X + C c)` is `f.coeff (k - 1) * r ^ (k - 1)`. -/
theorem coeff_pred_comp_affine_of_mem_degreeLT {F : Type*} [CommRing F] {k : ℕ} (hk : 1 ≤ k)
    {f : F[X]} (hf : f ∈ Polynomial.degreeLT F k) (r c : F) :
    (f.comp (C r * X + C c)).coeff (k - 1) = f.coeff (k - 1) * r ^ (k - 1) := by
  let f₀ : F[X] := f - C (f.coeff (k - 1)) * X ^ (k - 1)
  have hf_le : f.degree ≤ ((k - 1 : ℕ) : WithBot ℕ) := by
    by_cases hf0 : f = 0
    · rw [hf0, Polynomial.degree_zero]; exact bot_le
    · have hlt := (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf)
      rw [Polynomial.degree_eq_natDegree hf0]; exact Nat.cast_le.mpr (by omega)
  have hf₀_deg : f₀ ∈ Polynomial.degreeLT F (k - 1) :=
    mem_degreeLT_of_degree_le_of_coeff_eq_zero
      ((Polynomial.degree_sub_le _ _).trans (max_le hf_le (Polynomial.degree_C_mul_X_pow_le _ _)))
      (by simp [f₀])
  have hcomp0 : (f₀.comp (C r * X + C c)).coeff (k - 1) = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt
      (Polynomial.mem_degreeLT.mp (comp_affine_mem_degreeLT hf₀_deg r c))
  conv_lhs => rw [(sub_add_cancel f (C (f.coeff (k - 1)) * X ^ (k - 1))).symm]
  rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.coeff_C_mul, show f - C (f.coeff (k - 1)) * X ^ (k - 1) = f₀ from rfl, hcomp0,
    zero_add, coeff_X_pow_comp_affine_self]

private lemma degree_C_mul_le {F : Type*} [CommRing F] (a : F) (p : F[X]) :
    (C a * p).degree ≤ p.degree := by
  have h := add_le_add (Polynomial.degree_C_le (a := a)) (le_refl p.degree)
  rw [zero_add] at h; exact (Polynomial.degree_mul_le (C a) p).trans h

/-- **Affine substitution of a `(+)`-twisted polynomial**: for `1 ≤ k`, `f ∈ degreeLT F k`,
and scalars `γ r c η' lam` satisfying `γ * r = η' * (1 + k * c * γ)`, the scaled affine
substitution `C lam * ((f + C (γ * f.coeff (k - 1)) * X ^ k).comp (C r * X + C c))` has the
form `g + C (η' * g.coeff (k - 1)) * X ^ k` for some `g ∈ Polynomial.degreeLT F k`. -/
theorem twistedPlusPoly_comp_affine {F : Type*} [CommRing F] {k : ℕ} (hk : 1 ≤ k)
    {f : F[X]} (hf : f ∈ Polynomial.degreeLT F k) (γ r c η' lam : F)
    (hrel : γ * r = η' * (1 + (k : F) * c * γ)) :
    ∃ g ∈ Polynomial.degreeLT F k,
      C lam * ((f + C (γ * f.coeff (k - 1)) * X ^ k).comp (C r * X + C c)) =
        g + C (η' * g.coeff (k - 1)) * X ^ k := by
  let qPoly : F[X] := C lam * ((f + C (γ * f.coeff (k - 1)) * X ^ k).comp (C r * X + C c))
  let g : F[X] := qPoly - C (qPoly.coeff k) * X ^ k
  have hfc_mem := comp_affine_mem_degreeLT hf r c
  have haff : (C r * X + C c).degree ≤ (1 : WithBot ℕ) :=
    (Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_C_mul_X_le r)
      (Polynomial.degree_C_le.trans (Nat.cast_le.mpr (Nat.zero_le 1))))
  have hpow_le : ((C r * X + C c) ^ k).degree ≤ (k : WithBot ℕ) :=
    (Polynomial.degree_pow_le _ _).trans ((nsmul_le_nsmul_right haff k).trans_eq (by simp))
  have hq_le : qPoly.degree ≤ (k : WithBot ℕ) := by
    dsimp only [qPoly]; refine (degree_C_mul_le _ _).trans ?_
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp]
    exact (Polynomial.degree_add_le _ _).trans
      (max_le (Polynomial.mem_degreeLT.mp hfc_mem).le ((degree_C_mul_le _ _).trans hpow_le))
  have hg_mem : g ∈ Polynomial.degreeLT F k := mem_degreeLT_of_degree_le_of_coeff_eq_zero
    ((Polynomial.degree_sub_le _ _).trans (max_le hq_le (Polynomial.degree_C_mul_X_pow_le _ _)))
    (by simp [g])
  have hq_k : qPoly.coeff k = lam * γ * f.coeff (k - 1) * r ^ k := by
    have hfc_k : (f.comp (C r * X + C c)).coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp hfc_mem)
    dsimp only [qPoly]
    rw [Polynomial.coeff_C_mul, Polynomial.add_comp, Polynomial.coeff_add, hfc_k, zero_add,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.coeff_C_mul,
      coeff_X_pow_comp_affine_self]; ring
  have hq_pred :
      qPoly.coeff (k - 1) = lam * f.coeff (k - 1) * r ^ (k - 1) * (1 + (k : F) * c * γ) := by
    dsimp only [qPoly]
    rw [Polynomial.coeff_C_mul, Polynomial.add_comp, Polynomial.coeff_add,
      coeff_pred_comp_affine_of_mem_degreeLT hk hf r c, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.coeff_C_mul, coeff_X_pow_comp_affine_pred hk]; ring
  have hg_pred : g.coeff (k - 1) = qPoly.coeff (k - 1) := by
    dsimp only [g]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), sub_zero]
  have hrk : r ^ k = r ^ (k - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have hcoeff_match : η' * g.coeff (k - 1) = qPoly.coeff k := by
    rw [hg_pred, hq_pred, hq_k, hrk]
    linear_combination -lam * f.coeff (k - 1) * r ^ (k - 1) * hrel
  exact ⟨g, hg_mem, by rw [hcoeff_match]; exact (sub_add_cancel _ _).symm⟩

/-- Division form of `twistedPlusPoly_comp_affine` over a field `F`. -/
theorem twistedPlusPoly_comp_affine_div {F : Type*} [Field F] {k : ℕ} (hk : 1 ≤ k)
    {f : F[X]} (hf : f ∈ Polynomial.degreeLT F k) (γ r c η' lam : F)
    (hden : 1 + (k : F) * c * γ ≠ 0) (hdiv : γ * r / (1 + (k : F) * c * γ) = η') :
    ∃ g ∈ Polynomial.degreeLT F k,
      C lam * ((f + C (γ * f.coeff (k - 1)) * X ^ k).comp (C r * X + C c)) =
        g + C (η' * g.coeff (k - 1)) * X ^ k :=
  twistedPlusPoly_comp_affine hk hf γ r c η' lam (by rw [← hdiv, div_mul_cancel₀ _ hden])

end FrobeniusAndAffine

/-! ### Algebraic bridges for Corollaries 7 and 8 -/

section MDSAlgebra

/-- If `γ ^ q = -γ`, `X ^ q = X`, `(-1 : F) ^ q = -1`, and `(2 : F) ≠ 0`, then `γ * X ≠ -1`. -/
theorem not_mul_eq_neg_one_of_pow_q_eq_neg_and_fixed {F : Type*} [Field F] {q : ℕ}
    (hneg1 : (-1 : F) ^ q = -1) (htwo : (2 : F) ≠ 0) {γ X : F}
    (hγ : γ ^ q = -γ) (hX : X ^ q = X) :
    γ * X ≠ -1 := by
  intro hmul
  have hpow : (γ * X) ^ q = 1 := by rw [mul_pow, hγ, hX, neg_mul, hmul, neg_neg]
  have hneg : (γ * X) ^ q = -1 := by rw [hmul, hneg1]
  exact htwo (by linear_combination hpow.symm.trans hneg)

/-- If `1 ≤ q`, `(-1 : F) ^ q = -1`, `b ≠ 0`, `C * η ^ q + b * η ^ (q - 1) + 1 = 0`, `η * S = -1`,
and `S ^ q - b * S = C - a * b`, then `2 * S = a` and `a * η + 2 = 0`. -/
theorem two_mul_sum_eq_of_twisted_eq_zero {F : Type*} [Field F] {q : ℕ} (hq1 : 1 ≤ q)
    (hneg1 : (-1 : F) ^ q = -1) {a b C η S : F} (hb : b ≠ 0)
    (hηeq : C * η ^ q + b * η ^ (q - 1) + 1 = 0) (hS : η * S = -1)
    (hdiff : S ^ q - b * S = C - a * b) :
    2 * S = a ∧ a * η + 2 = 0 := by
  have hneg1_pred : (-1 : F) ^ (q - 1) = 1 := mul_right_cancel₀ (neg_ne_zero.mpr one_ne_zero)
    (by rw [← pow_succ, Nat.sub_add_cancel hq1, hneg1, one_mul])
  have hmul_eq : C * (-1) + b * S + S ^ q = 0 := by
    have h1 : C * (-1) + b * S + S ^ q = C * (η * S) ^ q + b * ((η * S) ^ (q - 1) * S) + S ^ q :=
      by rw [hS, hneg1, hneg1_pred, one_mul]
    rw [h1, mul_pow, mul_pow, mul_assoc (η ^ (q - 1)), ← pow_succ, Nat.sub_add_cancel hq1]
    linear_combination S ^ q * hηeq
  have h2S : 2 * S = a := mul_right_cancel₀ hb (by linear_combination hmul_eq - hdiff)
  exact ⟨h2S, by linear_combination -η * h2S + 2 * hS⟩

end MDSAlgebra

end Papers.arxiv_2202_11457
