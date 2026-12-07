module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipak K. Bhunia, Cristina
   Fernández-Córdoba, Mercè Villanueva, "Construction and Linearity of Z_pZ_{p^2}-Linear
   Generalized Hadamard Codes", arXiv:2203.15657 (v1), https://arxiv.org/abs/2203.15657.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.GeneralizedHadamard.Basic
public import PaperLib.InformationTheory.Coding.GeneralizedHadamard.GrayMap
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Ring

/-!
# Parameters, Mixed-Alphabet Codes, and Generator Tuples for $\mathbb{Z}_p\mathbb{Z}_{p^2}$ Codes

This module defines the parameter formulas $(\alpha_1, \alpha_2; t_1, t_2)$, mixed-alphabet
additive codes, GH code predicates, and valid generator tuples used throughout the construction,
equivalence, and linearity analysis of $\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear generalized Hadamard
codes with $\alpha_1 \neq 0$:

1. **Dimensions & parameter formulas**: `alpha1`, `alpha2`, base values (`alpha1_one_one`,
   `alpha2_one_one`), recurrences (`alpha1_succ_right`, `alpha2_succ_right`, `alpha1_succ_left`,
   `alpha2_succ_left`), closed form `alpha2_eq_sub`, length identity `alpha1_add_p_mul_alpha2`,
   positivity `alpha1_pos` and `alpha2_pos`, and parameter recovery `params_of_length_eq_pow`.
2. **Mixed-alphabet codes & additive type**: `MixedWord`, `ZpZp2AdditiveCode`, `HasCodeType`,
   `card_eq_of_hasCodeType`, `IsZpZp2AdditiveGHCode`, `IsZpZp2AdditiveGHCodePerm`, and
   `IsZpZp2AdditiveGHCodeOfType`.
3. **Generator tuples**: `standardGenTuple`, `IsValidGenTuple`, `isValidGenTuple_standardGenTuple`,
   `IsValidGenTuple.inj_mul_p`, `IsValidGenTuple.not_dvd_entry`, `IsValidGenTuple.inj_low`, and
   `IsValidGenTuple.isUnit_entry`.

## Main declarations

* `alpha1`, `alpha2`, `alpha2_eq_sub`, `alpha1_add_p_mul_alpha2`, `alpha1_pos`, `alpha2_pos`,
  `params_of_length_eq_pow`.
* `MixedWord`, `ZpZp2AdditiveCode`, `HasCodeType`, `card_eq_of_hasCodeType`,
  `IsZpZp2AdditiveGHCode`, `IsZpZp2AdditiveGHCodePerm`, `IsZpZp2AdditiveGHCodeOfType`.
* `standardGenTuple`, `IsValidGenTuple`, `isValidGenTuple_standardGenTuple`,
  `IsValidGenTuple.inj_mul_p`, `IsValidGenTuple.not_dvd_entry`, `IsValidGenTuple.inj_low`,
  `IsValidGenTuple.isUnit_entry`.

## Source correspondence

* `arXiv:2203.15657v1`:
  * Section 1: `MixedWord`, `ZpZp2AdditiveCode`, `HasCodeType`,
    `card_eq_of_hasCodeType`, `IsZpZp2AdditiveGHCode`, `IsZpZp2AdditiveGHCodePerm`,
    `IsZpZp2AdditiveGHCodeOfType`.
  * Section 3 (Propositions 3.1 and 3.2):
    `alpha1`, `alpha2`, `alpha2_eq_sub`, `alpha1_add_p_mul_alpha2`, `alpha2_pos`,
    `params_of_length_eq_pow`.
  * Section 4: `standardGenTuple`,
    `IsValidGenTuple`, `isValidGenTuple_standardGenTuple`, `IsValidGenTuple.not_dvd_entry`,
    `IsValidGenTuple.inj_low`, `IsValidGenTuple.isUnit_entry`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_15657

open Finset Function

/-! ### 1. Dimensions and parameter formulas -/

section Parameters

/-- The number of $\mathbb{Z}_p$-coordinates $\alpha_1(p, t_1, t_2) = p^{t_1 + t_2 - 1}$. -/
def alpha1 (p t₁ t₂ : ℕ) : ℕ :=
  p ^ (t₁ + t₂ - 1)

/-- Definitional expansion of `alpha1`. -/
theorem alpha1_def (p t₁ t₂ : ℕ) : alpha1 p t₁ t₂ = p ^ (t₁ + t₂ - 1) :=
  (rfl)

/-- The number of $\mathbb{Z}_{p^2}$-coordinates
$\alpha_2(p, t_1, t_2) = (p - 1) \sum_{i = 1}^{t_1} p^{t_1 + t_2 + i - 3}$. -/
def alpha2 (p t₁ t₂ : ℕ) : ℕ :=
  (p - 1) * ∑ i ∈ Finset.Icc 1 t₁, p ^ (t₁ + t₂ + i - 3)

/-- Definitional expansion of `alpha2`. -/
theorem alpha2_def (p t₁ t₂ : ℕ) :
    alpha2 p t₁ t₂ = (p - 1) * ∑ i ∈ Finset.Icc 1 t₁, p ^ (t₁ + t₂ + i - 3) :=
  (rfl)

@[simp, grind =]
theorem alpha1_one_one (p : ℕ) : alpha1 p 1 1 = p := by
  simp [alpha1_def]

@[simp, grind =]
theorem alpha2_one_one (p : ℕ) : alpha2 p 1 1 = p - 1 := by
  simp [alpha2_def]

/-- Recurrence for `alpha1` upon incrementing $t_2 \mapsto t_2 + 1$ ($t_1, t_2 \ge 1$). -/
theorem alpha1_succ_right (p t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    alpha1 p t₁ (t₂ + 1) = p * alpha1 p t₁ t₂ := by
  have hexp : t₁ + (t₂ + 1) - 1 = (t₁ + t₂ - 1) + 1 := by omega
  rw [alpha1_def, alpha1_def, hexp, pow_succ']

/-- Recurrence for `alpha2` upon incrementing $t_2 \mapsto t_2 + 1$ ($t_1, t_2 \ge 1$). -/
theorem alpha2_succ_right (p t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    alpha2 p t₁ (t₂ + 1) = p * alpha2 p t₁ t₂ := by
  rw [alpha2_def, alpha2_def]
  have hsum : ∑ i ∈ Finset.Icc 1 t₁, p ^ (t₁ + (t₂ + 1) + i - 3) =
      p * ∑ i ∈ Finset.Icc 1 t₁, p ^ (t₁ + t₂ + i - 3) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hexp : t₁ + (t₂ + 1) + i - 3 = (t₁ + t₂ + i - 3) + 1 := by omega
    rw [hexp, pow_succ']
  rw [hsum, mul_left_comm]

/-- Recurrence for `alpha1` upon incrementing $t_1 \mapsto t_1 + 1$ ($t_1, t_2 \ge 1$). -/
theorem alpha1_succ_left (p t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    alpha1 p (t₁ + 1) t₂ = p * alpha1 p t₁ t₂ := by
  have hexp : (t₁ + 1) + t₂ - 1 = (t₁ + t₂ - 1) + 1 := by omega
  rw [alpha1_def, alpha1_def, hexp, pow_succ']

/-- Recurrence for `alpha2` upon incrementing $t_1 \mapsto t_1 + 1$ ($t_1, t_2 \ge 1$). -/
theorem alpha2_succ_left (p t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    alpha2 p (t₁ + 1) t₂ = (p - 1) * alpha1 p t₁ t₂ + p ^ 2 * alpha2 p t₁ t₂ := by
  rw [alpha2_def, alpha1_def, alpha2_def]
  have hIcc : Finset.Icc 1 (t₁ + 1) = insert 1 (Finset.Icc 2 (t₁ + 1)) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hfirst : p ^ ((t₁ + 1) + t₂ + 1 - 3) = p ^ (t₁ + t₂ - 1) := by
    congr 1; omega
  have hrest : ∑ i ∈ Finset.Icc 2 (t₁ + 1), p ^ ((t₁ + 1) + t₂ + i - 3) =
      p ^ 2 * ∑ j ∈ Finset.Icc 1 t₁, p ^ (t₁ + t₂ + j - 3) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi ⊢
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      omega
    · intro j _
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      have hexp : (t₁ + 1) + t₂ + i - 3 = 2 + (t₁ + t₂ + (i - 1) - 3) := by omega
      rw [hexp, pow_add]
  rw [hfirst, hrest]
  ring

private lemma alpha2_add_pow (p t₁ t₂ : ℕ) (hp : 1 ≤ p) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    alpha2 p t₁ t₂ + p ^ (t₁ + t₂ - 2) = p ^ (2 * t₁ + t₂ - 2) := by
  induction t₁, ht₁ using Nat.le_induction with
  | base =>
    rw [alpha2_def]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have h1 : 1 + t₂ + 1 - 3 = t₂ - 1 := by omega
    have h2 : 1 + t₂ - 2 = t₂ - 1 := by omega
    have h3 : 2 * 1 + t₂ - 2 = (t₂ - 1) + 1 := by omega
    rw [h1, h2, h3, pow_succ']
    calc (p - 1) * p ^ (t₂ - 1) + p ^ (t₂ - 1)
        = ((p - 1) + 1) * p ^ (t₂ - 1) := by ring
      _ = p * p ^ (t₂ - 1) := by rw [Nat.sub_add_cancel hp]
  | succ k hk ih =>
    rw [alpha2_succ_left p k t₂ hk ht₂, alpha1_def]
    have h1 : k + 1 + t₂ - 2 = k + t₂ - 1 := by omega
    have h2 : k + t₂ - 1 = (k + t₂ - 2) + 1 := by omega
    have h3 : 2 * (k + 1) + t₂ - 2 = 2 + (2 * k + t₂ - 2) := by omega
    rw [h1]
    calc (p - 1) * p ^ (k + t₂ - 1) + p ^ 2 * alpha2 p k t₂ + p ^ (k + t₂ - 1)
        = ((p - 1) + 1) * p ^ (k + t₂ - 1) + p ^ 2 * alpha2 p k t₂ := by ring
      _ = p * p ^ ((k + t₂ - 2) + 1) + p ^ 2 * alpha2 p k t₂ := by
          rw [Nat.sub_add_cancel hp, h2]
      _ = p ^ 2 * (alpha2 p k t₂ + p ^ (k + t₂ - 2)) := by
          rw [pow_succ']; ring
      _ = p ^ 2 * p ^ (2 * k + t₂ - 2) := by rw [ih]
      _ = p ^ (2 * (k + 1) + t₂ - 2) := by rw [h3, pow_add]

/-- Closed-form expression $\alpha_2(p, t_1, t_2) = p^{2t_1 + t_2 - 2} - p^{t_1 + t_2 - 2}$ for
$1 \le p$ and $t_1, t_2 \ge 1$. -/
theorem alpha2_eq_sub (p t₁ t₂ : ℕ) (hp : 1 ≤ p) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    alpha2 p t₁ t₂ = p ^ (2 * t₁ + t₂ - 2) - p ^ (t₁ + t₂ - 2) :=
  Nat.eq_sub_of_add_eq (alpha2_add_pow p t₁ t₂ hp ht₁ ht₂)

/-- Code length identity $\alpha_1(p, t_1, t_2) + p \alpha_2(p, t_1, t_2) = p^{2t_1 + t_2 - 1}$ for
$t_1, t_2 \ge 1$. -/
theorem alpha1_add_p_mul_alpha2 (p t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂ = p ^ (2 * t₁ + t₂ - 1) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have h1 : t₁ + t₂ - 1 ≠ 0 := by omega
    have h2 : 2 * t₁ + t₂ - 1 ≠ 0 := by omega
    rw [alpha1_def, zero_pow h1, zero_mul, add_zero, zero_pow h2]
  · have h1 : t₁ + t₂ - 1 = (t₁ + t₂ - 2) + 1 := by omega
    have h2 : 2 * t₁ + t₂ - 1 = (2 * t₁ + t₂ - 2) + 1 := by omega
    rw [alpha1_def, h1, pow_succ']
    calc p * p ^ (t₁ + t₂ - 2) + p * alpha2 p t₁ t₂
        = p * (alpha2 p t₁ t₂ + p ^ (t₁ + t₂ - 2)) := by ring
      _ = p * p ^ (2 * t₁ + t₂ - 2) := by rw [alpha2_add_pow p t₁ t₂ hp ht₁ ht₂]
      _ = p ^ (2 * t₁ + t₂ - 1) := by rw [h2, pow_succ']

/-- For $2 \le p$, $\alpha_1(p, t_1, t_2)$ is strictly positive. -/
theorem alpha1_pos (p t₁ t₂ : ℕ) (hp : 2 ≤ p) : 0 < alpha1 p t₁ t₂ :=
  Nat.pow_pos (by omega)

/-- For $2 \le p$ and $t_1, t_2 \ge 1$, $\alpha_2(p, t_1, t_2)$ is strictly positive. -/
theorem alpha2_pos (p t₁ t₂ : ℕ) (hp : 2 ≤ p) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    0 < alpha2 p t₁ t₂ := by
  have hadd := alpha2_add_pow p t₁ t₂ (by omega) ht₁ ht₂
  have hlt : p ^ (t₁ + t₂ - 2) < p ^ (2 * t₁ + t₂ - 2) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-- Parameter recovery from code length $p^t$: if $\alpha_1 + p\alpha_2 = p^t$ with $p$ prime,
$t_1, t_2 \ge 1$, and $t \ge 2$, then $t = 2t_1 + t_2 - 1$, $\alpha_1 = p^{t - t_1}$, and
$\alpha_2 = p^{t - 1} - p^{t - t_1 - 1}$. -/
theorem params_of_length_eq_pow (p t₁ t₂ t : ℕ) [Fact p.Prime]
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (ht : 2 ≤ t)
    (hlen : alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂ = p ^ t) :
    t = 2 * t₁ + t₂ - 1 ∧
      alpha1 p t₁ t₂ = p ^ (t - t₁) ∧
      alpha2 p t₁ t₂ = p ^ (t - 1) - p ^ (t - t₁ - 1) := by
  have hp : p.Prime := Fact.out
  rw [alpha1_add_p_mul_alpha2 p t₁ t₂ ht₁ ht₂] at hlen
  have ht_eq : t = 2 * t₁ + t₂ - 1 := (Nat.pow_right_injective hp.one_lt hlen).symm
  have ha1 : t - t₁ = t₁ + t₂ - 1 := by omega
  have ha2a : t - 1 = 2 * t₁ + t₂ - 2 := by omega
  have ha2b : t - t₁ - 1 = t₁ + t₂ - 2 := by omega
  have h2 : 2 ≤ t := ht
  refine ⟨ht_eq, ?_, ?_⟩
  · rw [alpha1_def, ha1]
  · rw [alpha2_eq_sub p t₁ t₂ hp.pos ht₁ ht₂, ha2a, ha2b]

end Parameters

/-! ### 2. Mixed-alphabet codes and additive type -/

section MixedCodes

/-- Mixed-alphabet word space $\mathbb{Z}_p^{\alpha_1} \times \mathbb{Z}_{p^2}^{\alpha_2}$. -/
abbrev MixedWord (p α₁ α₂ : ℕ) : Type :=
  (Fin α₁ → ZMod p) × (Fin α₂ → ZMod (p ^ 2))

/-- A $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code is an additive subgroup of
$\mathbb{Z}_p^{\alpha_1} \times \mathbb{Z}_{p^2}^{\alpha_2}$. -/
abbrev ZpZp2AdditiveCode (p α₁ α₂ : ℕ) : Type :=
  AddSubgroup (MixedWord p α₁ α₂)

/-- A $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code `C` has *type* $(\alpha_1, \alpha_2; t_1, t_2)$
if it is additively isomorphic to $\mathbb{Z}_{p^2}^{t_1} \times \mathbb{Z}_p^{t_2}$. -/
def HasCodeType (p α₁ α₂ t₁ t₂ : ℕ) (C : ZpZp2AdditiveCode p α₁ α₂) : Prop :=
  Nonempty (C ≃+ (Fin t₁ → ZMod (p ^ 2)) × (Fin t₂ → ZMod p))

/-- Definitional unfolding of `HasCodeType`. -/
theorem hasCodeType_def (p α₁ α₂ t₁ t₂ : ℕ) (C : ZpZp2AdditiveCode p α₁ α₂) :
    HasCodeType p α₁ α₂ t₁ t₂ C =
      Nonempty (C ≃+ (Fin t₁ → ZMod (p ^ 2)) × (Fin t₂ → ZMod p)) :=
  (rfl)

private lemma natCard_fun_zmod (t n : ℕ) : Nat.card (Fin t → ZMod n) = n ^ t := by
  rcases eq_or_ne n 0 with rfl | hn
  · rcases eq_or_ne t 0 with rfl | ht
    · simp
    · have : NeZero t := ⟨ht⟩
      have hinf : Infinite (Fin t → ZMod 0) :=
        Infinite.of_injective (fun (z : ℤ) (_ : Fin t) ↦ (z : ZMod 0))
          fun a b h ↦ by simpa using congrFun h 0
      rw [Nat.card_eq_zero_of_infinite, zero_pow ht]
  · have : NeZero n := ⟨hn⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Any $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code of type $(\alpha_1, \alpha_2; t_1, t_2)$ has
cardinality $p^{2t_1 + t_2}$. -/
theorem card_eq_of_hasCodeType {p α₁ α₂ t₁ t₂ : ℕ} {C : ZpZp2AdditiveCode p α₁ α₂}
    (hC : HasCodeType p α₁ α₂ t₁ t₂ C) :
    Nat.card C = p ^ (2 * t₁ + t₂) := by
  obtain ⟨e⟩ := hC
  rw [Nat.card_congr e.toEquiv, Nat.card_prod, natCard_fun_zmod, natCard_fun_zmod,
    ← pow_mul, ← pow_add]

/-- A $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code is a *$\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive
generalized Hadamard (GH) code* if its mixed-alphabet Gray image is a generalized Hadamard code over
$\mathbb{Z}_p$. -/
def IsZpZp2AdditiveGHCode (p α₁ α₂ : ℕ) (C : ZpZp2AdditiveCode p α₁ α₂) : Prop :=
  Coding.IsGenHadamardCode p
    (Coding.mixedGrayMap p α₁ α₂ '' (C : Set (MixedWord p α₁ α₂)))

/-- Definitional unfolding of `IsZpZp2AdditiveGHCode`. -/
theorem isZpZp2AdditiveGHCode_def (p α₁ α₂ : ℕ) (C : ZpZp2AdditiveCode p α₁ α₂) :
    IsZpZp2AdditiveGHCode p α₁ α₂ C =
      Coding.IsGenHadamardCode p
        (Coding.mixedGrayMap p α₁ α₂ '' (C : Set (MixedWord p α₁ α₂))) :=
  (rfl)

/-- A $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code is *permutation-equivalent to a
$\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive GH code* if its mixed-alphabet Gray image is
permutation-equivalent to a generalized Hadamard code over $\mathbb{Z}_p$. -/
def IsZpZp2AdditiveGHCodePerm (p α₁ α₂ : ℕ) (C : ZpZp2AdditiveCode p α₁ α₂) : Prop :=
  Coding.IsPermEquivGenHadamardCode p
    (Coding.mixedGrayMap p α₁ α₂ '' (C : Set (MixedWord p α₁ α₂)))

/-- Definitional unfolding of `IsZpZp2AdditiveGHCodePerm`. -/
theorem isZpZp2AdditiveGHCodePerm_def (p α₁ α₂ : ℕ) (C : ZpZp2AdditiveCode p α₁ α₂) :
    IsZpZp2AdditiveGHCodePerm p α₁ α₂ C =
      Coding.IsPermEquivGenHadamardCode p
        (Coding.mixedGrayMap p α₁ α₂ '' (C : Set (MixedWord p α₁ α₂))) :=
  (rfl)

/-- Every $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive GH code is permutation-equivalent to a GH code. -/
theorem IsZpZp2AdditiveGHCode.isZpZp2AdditiveGHCodePerm {p α₁ α₂ : ℕ}
    {C : ZpZp2AdditiveCode p α₁ α₂} (hC : IsZpZp2AdditiveGHCode p α₁ α₂ C) :
    IsZpZp2AdditiveGHCodePerm p α₁ α₂ C :=
  Coding.IsGenHadamardCode.isPermEquivGenHadamardCode hC

/-- Combined predicate stating that `C` is a $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive GH code of
type $(\alpha_1, \alpha_2; t_1, t_2)$. -/
def IsZpZp2AdditiveGHCodeOfType (p α₁ α₂ t₁ t₂ : ℕ) (C : ZpZp2AdditiveCode p α₁ α₂) : Prop :=
  HasCodeType p α₁ α₂ t₁ t₂ C ∧ IsZpZp2AdditiveGHCode p α₁ α₂ C

/-- Definitional unfolding of `IsZpZp2AdditiveGHCodeOfType`. -/
theorem isZpZp2AdditiveGHCodeOfType_def (p α₁ α₂ t₁ t₂ : ℕ) (C : ZpZp2AdditiveCode p α₁ α₂) :
    IsZpZp2AdditiveGHCodeOfType p α₁ α₂ t₁ t₂ C =
      (HasCodeType p α₁ α₂ t₁ t₂ C ∧ IsZpZp2AdditiveGHCode p α₁ α₂ C) :=
  (rfl)

end MixedCodes

/-! ### 3. Parametric and standard generator tuples -/

section GeneratorTuples

/-- The standard generator tuple $a = (1, 2, \dots, p - 1) \in \mathbb{Z}_{p^2}^{p - 1}$. -/
def standardGenTuple (p : ℕ) : Fin (p - 1) → ZMod (p ^ 2) :=
  fun k ↦ ((k.val + 1 : ℕ) : ZMod (p ^ 2))

/-- Definitional unfolding of `standardGenTuple`. -/
theorem standardGenTuple_def (p : ℕ) :
    standardGenTuple p = fun k : Fin (p - 1) ↦ ((k.val + 1 : ℕ) : ZMod (p ^ 2)) :=
  (rfl)

@[simp, grind =]
theorem standardGenTuple_apply (p : ℕ) (k : Fin (p - 1)) :
    standardGenTuple p k = ((k.val + 1 : ℕ) : ZMod (p ^ 2)) :=
  (rfl)

/-- A tuple $a \in \mathbb{Z}_{p^2}^{p - 1}$ is a valid generator tuple if
$\{p a_0, \dots, p a_{p - 2}\} = p\mathbb{Z}_{p^2} \setminus \{0\}$. -/
def IsValidGenTuple (p : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2)) : Prop :=
  Set.range (fun k ↦ (p : ZMod (p ^ 2)) * a k) =
    {z : ZMod (p ^ 2) | (∃ y : ZMod (p ^ 2), z = (p : ZMod (p ^ 2)) * y) ∧ z ≠ 0}

/-- Definitional unfolding of `IsValidGenTuple`. -/
theorem isValidGenTuple_def (p : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2)) :
    IsValidGenTuple p a =
      (Set.range (fun k ↦ (p : ZMod (p ^ 2)) * a k) =
        {z : ZMod (p ^ 2) | (∃ y : ZMod (p ^ 2), z = (p : ZMod (p ^ 2)) * y) ∧ z ≠ 0}) :=
  (rfl)

private lemma mul_p_eq_mul_mod (p : ℕ) (y : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) * y = (p : ZMod (p ^ 2)) * ((y.val % p : ℕ) : ZMod (p ^ 2)) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne'⟩
    have hdiv : y.val = p * (y.val / p) + y.val % p := (Nat.div_add_mod y.val p).symm
    have hy : y = ((p * (y.val / p) + y.val % p : ℕ) : ZMod (p ^ 2)) := by
      rw [← hdiv, ZMod.natCast_zmod_val]
    have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      have h := ZMod.natCast_self (p ^ 2)
      push_cast at h
      simpa [sq] using h
    conv_lhs => rw [hy]
    push_cast
    calc (p : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * ((y.val / p : ℕ) : ZMod (p ^ 2)) +
          ((y.val % p : ℕ) : ZMod (p ^ 2)))
        = ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * ((y.val / p : ℕ) : ZMod (p ^ 2)) +
            (p : ZMod (p ^ 2)) * ((y.val % p : ℕ) : ZMod (p ^ 2)) := by ring
      _ = (p : ZMod (p ^ 2)) * ((y.val % p : ℕ) : ZMod (p ^ 2)) := by
          rw [hp2, zero_mul, zero_add]

private lemma mul_p_nat_injective {p : ℕ} (hp : 2 ≤ p) :
    Function.Injective (fun r : Fin p ↦ (p : ZMod (p ^ 2)) * (r.val : ZMod (p ^ 2))) := by
  intro r₁ r₂ hr
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (by omega)⟩
  have h1 : p * r₁.val < p ^ 2 := by
    rw [sq]; exact Nat.mul_lt_mul_of_pos_left r₁.isLt (by omega)
  have h2 : p * r₂.val < p ^ 2 := by
    rw [sq]; exact Nat.mul_lt_mul_of_pos_left r₂.isLt (by omega)
  have hcast : ((p * r₁.val : ℕ) : ZMod (p ^ 2)) = ((p * r₂.val : ℕ) : ZMod (p ^ 2)) := by
    push_cast; exact hr
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) hval)

/-- For $p$ prime, `standardGenTuple p` is a valid generator tuple. -/
theorem isValidGenTuple_standardGenTuple (p : ℕ) [Fact p.Prime] :
    IsValidGenTuple p (standardGenTuple p) := by
  have hp : p.Prime := Fact.out
  have hinj := mul_p_nat_injective hp.two_le
  rw [isValidGenTuple_def]
  ext z
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨⟨standardGenTuple p k, rfl⟩, ?_⟩
    let r : Fin p := ⟨k.val + 1, by omega⟩
    let z0 : Fin p := ⟨0, hp.pos⟩
    have hne : r ≠ z0 := fun h ↦ by have hv := congrArg Fin.val h; simp [r, z0] at hv
    have hne' := hinj.ne hne
    simpa [r, z0, standardGenTuple_apply] using hne'
  · rintro ⟨⟨y, rfl⟩, hnz⟩
    rw [mul_p_eq_mul_mod] at hnz ⊢
    let m : ℕ := y.val % p
    have hm_lt : m < p := Nat.mod_lt y.val hp.pos
    have hm0 : m ≠ 0 := by
      intro hm0
      apply hnz
      change (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) = 0
      simp [hm0]
    refine ⟨⟨m - 1, by omega⟩, ?_⟩
    simp only [standardGenTuple_apply]
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1]

/-- For $p$ prime and a valid generator tuple `a`, the map `k ↦ p * a k` is injective. -/
theorem IsValidGenTuple.inj_mul_p {p : ℕ} [Fact p.Prime]
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) :
    Function.Injective (fun k ↦ (p : ZMod (p ^ 2)) * a k) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hs := isValidGenTuple_standardGenTuple p
  rw [isValidGenTuple_def] at ha hs
  have hsurj : ∀ k' : Fin (p - 1),
      ∃ k : Fin (p - 1), (p : ZMod (p ^ 2)) * a k =
        (p : ZMod (p ^ 2)) * standardGenTuple p k' := by
    intro k'
    have hmem : (p : ZMod (p ^ 2)) * standardGenTuple p k' ∈
        Set.range (fun k ↦ (p : ZMod (p ^ 2)) * a k) := by
      rw [ha, ← hs]
      exact ⟨k', rfl⟩
    exact hmem
  choose g hg using hsurj
  have hinj_std : Function.Injective (fun k : Fin (p - 1) ↦
      (p : ZMod (p ^ 2)) * standardGenTuple p k) := by
    intro k₁ k₂ hk
    have h1 := mul_p_nat_injective hp.two_le
      (a₁ := ⟨k₁.val + 1, by omega⟩) (a₂ := ⟨k₂.val + 1, by omega⟩) (by simpa using hk)
    exact Fin.ext (by have hv := congrArg Fin.val h1; simp at hv; omega)
  have hginj : Function.Injective g := fun k₁ k₂ hgk ↦
    hinj_std (by dsimp only; rw [← hg k₁, ← hg k₂, hgk])
  have hgsurj : Function.Surjective g := Fintype.bijective_iff_injective_and_card g |>.mpr
    ⟨hginj, rfl⟩ |>.surjective
  intro k₁ k₂ hk
  obtain ⟨j₁, rfl⟩ := hgsurj k₁
  obtain ⟨j₂, rfl⟩ := hgsurj k₂
  have hj : j₁ = j₂ := hinj_std (by dsimp only at hk ⊢; rw [← hg j₁, ← hg j₂]; exact hk)
  rw [hj]

/-- For a valid generator tuple `a`, no entry `a k` is divisible by `p`. -/
theorem IsValidGenTuple.not_dvd_entry {p : ℕ}
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) (k : Fin (p - 1)) :
    (a k).val % p ≠ 0 := by
  intro hmod
  have hzero : (p : ZMod (p ^ 2)) * a k = 0 := by
    rw [mul_p_eq_mul_mod, hmod, Nat.cast_zero, mul_zero]
  have hmem : (0 : ZMod (p ^ 2)) ∈ Set.range fun j ↦ (p : ZMod (p ^ 2)) * a j := ⟨k, hzero⟩
  rw [isValidGenTuple_def] at ha
  rw [ha] at hmem
  exact hmem.2 rfl

/-- For $p$ prime and a valid generator tuple `a`, the low $p$-ary digits `k ↦ (a k).val % p` are
pairwise distinct. -/
theorem IsValidGenTuple.inj_low {p : ℕ} [Fact p.Prime]
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) :
    Function.Injective (fun k ↦ (a k).val % p) := by
  intro k₁ k₂ hmod
  have hmod' : (a k₁).val % p = (a k₂).val % p := hmod
  apply ha.inj_mul_p
  dsimp only
  rw [mul_p_eq_mul_mod p (a k₁), mul_p_eq_mul_mod p (a k₂), hmod']

/-- For $p$ prime and a valid generator tuple `a`, every entry `a k` is a unit in
$\mathbb{Z}_{p^2}$. -/
theorem IsValidGenTuple.isUnit_entry {p : ℕ} [Fact p.Prime]
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) (k : Fin (p - 1)) :
    IsUnit (a k) := by
  have hp : p.Prime := Fact.out
  have hndvd : ¬ p ∣ (a k).val := Nat.dvd_iff_mod_eq_zero.not.mpr (ha.not_dvd_entry k)
  have hcop : Nat.Coprime (a k).val (p ^ 2) :=
    (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right 2
  simpa using (ZMod.isUnit_iff_coprime (a k).val (p ^ 2)).mpr hcop

end GeneratorTuples

end Papers.arxiv_2203_15657
