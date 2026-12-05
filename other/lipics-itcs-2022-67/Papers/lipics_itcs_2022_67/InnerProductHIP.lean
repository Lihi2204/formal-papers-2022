module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ezra and Ron D. Rothblum, "Small
   Circuits Imply Efficient Arthur-Merlin Protocols", lipics-itcs-2022-67, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.67. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_67.DNFPruning

import CslibFrontier.Foundations.BooleanAnalysis.InnerProduct
import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AM[2]-HIP, AM[2]-DS, and AM[2]-CC Protocols for Inner Product (Lemma 5 and Corollary 6)

This module formalizes Lemma 5 and Corollary 6 of *Small Circuits Imply Efficient Arthur-Merlin
Protocols* (`lipics-itcs-2022-67`, DOI: `10.4230/LIPIcs.ITCS.2022.67`):

- **3-Shift Quadratic Self-Correction (`ip2_self_correct`)**: for any `z = (x, y)` and shifts
  `a = (u₁, v₁)`, `b = (u₂, v₂)` in `{0, 1}^{2n}`,
  `IP₂(x, y) = IP₂(z + a) ⊕ IP₂(z + b) ⊕ IP₂(z + a + b) ⊕ IP₂(u₁, v₂) ⊕ IP₂(u₂, v₁)`.
  Each of the three queried points is a pure linear shift of `z`, so evaluating `T(z + w) = T(z) +
  T(w)` requires only oracle access to `T(z)` and keeps the exact 3-query threshold `5 / 6 + ε`.
- **Lemma 5 (`lemma5_am2hip_langIP_with_error`, `lemma5_am2hip_langIP`)**: if a size-`S` circuit
  `C = DNF ∘ T` computes `IP₂` on a `5 / 6 + ε` fraction of inputs, then `L_IP` admits an
  `AM[2]-HIP` with oracle access to `T(x, y)`, randomness `O(log(n / δ))` (hence `O(log S)` at
  constant error), proof length `O((log S + 1) · log(1 / δ) / ε²)`, and query complexity
  `O(log(S / ε) · log(1 / δ) / ε²)`.
- **Corollary 6 (`corollary6_am2ds_langIP`, `corollary6_am2cc_langIP`)**: compiling Lemma 5 via
  the generic linear-code compilers yields `AM[2]-DS` and `AM[2]-CC` protocols for `IP₂`.
- **Padding Lemma (`am2hip_langIP_pad`)**: any `AM[2]-HIP` for `L_IP` on `M` bits restricts to
  `L_IP` on any `m ≤ M` bits via zero-padding.
-/

public section

namespace Papers.lipics_itcs_2022_67

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Probability Finset
open scoped BigOperators

/-! ### 3-Shift Quadratic Self-Correction for `IP₂` -/

private theorem fstBits_add {a b : ℕ} (u v : BitString (a + b)) :
    fstBits (u + v) = fstBits u + fstBits v :=
  rfl

private theorem sndBits_add {a b : ℕ} (u v : BitString (a + b)) :
    sndBits (u + v) = sndBits u + sndBits v :=
  rfl

private theorem ip2_add_left {n : ℕ} (x₁ x₂ y : BitString n) :
    ip2 (x₁ + x₂) y = ip2 x₁ y + ip2 x₂ y :=
  add_dotProduct x₁ x₂ y

private theorem ip2_add_right {n : ℕ} (x y₁ y₂ : BitString n) :
    ip2 x (y₁ + y₂) = ip2 x y₁ + ip2 x y₂ :=
  dotProduct_add x y₁ y₂

/-- The correction bit `IP₂(u₁, v₂) ⊕ IP₂(u₂, v₁)` for 3-shift quadratic self-correction. -/
def selfCorrectBit {n : ℕ} (a b : BitString (n + n)) : Bool :=
  ip2 (fstBits a) (sndBits b) + ip2 (fstBits b) (sndBits a)

/-- **3-shift quadratic self-correction for `IP₂`**: for any `z, a, b ∈ {0, 1}^{2n}`,
`IP₂(z) = IP₂(z + a) ⊕ IP₂(z + b) ⊕ IP₂(z + a + b) ⊕ selfCorrectBit a b`. -/
theorem ip2_self_correct {n : ℕ} (z a b : BitString (n + n)) :
    ip2 (fstBits z) (sndBits z) =
      ip2 (fstBits (z + a)) (sndBits (z + a)) +
      ip2 (fstBits (z + b)) (sndBits (z + b)) +
      ip2 (fstBits (z + a + b)) (sndBits (z + a + b)) +
      selfCorrectBit a b := by
  have hcancel (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : Bool) :
      a₁ =
        ((a₁ + a₃) + (a₂ + a₄)) +
        ((a₁ + a₆) + (a₅ + a₇)) +
        (((a₁ + a₃) + a₆) + ((a₂ + a₄) + a₉) + ((a₅ + a₈) + a₇)) +
        (a₈ + a₉) := by
    have h2 (x : Bool) : x + x = 0 := by cases x <;> rfl
    have hring :
        ((a₁ + a₃) + (a₂ + a₄)) +
        ((a₁ + a₆) + (a₅ + a₇)) +
        (((a₁ + a₃) + a₆) + ((a₂ + a₄) + a₉) + ((a₅ + a₈) + a₇)) +
        (a₈ + a₉) =
        a₁ + (a₁ + a₁) + (a₂ + a₂) + (a₃ + a₃) + (a₄ + a₄) +
        (a₅ + a₅) + (a₆ + a₆) + (a₇ + a₇) + (a₈ + a₈) + (a₉ + a₉) := by ring
    rw [hring]
    simp [h2]
  simp only [selfCorrectBit, fstBits_add, sndBits_add, ip2_add_left, ip2_add_right]
  exact hcancel
    (ip2 (fstBits z) (sndBits z)) (ip2 (fstBits z) (sndBits a))
    (ip2 (fstBits a) (sndBits z)) (ip2 (fstBits a) (sndBits a))
    (ip2 (fstBits z) (sndBits b)) (ip2 (fstBits b) (sndBits z))
    (ip2 (fstBits b) (sndBits b)) (ip2 (fstBits a) (sndBits b))
    (ip2 (fstBits b) (sndBits a))

/-! ### Exact One-Sided Trial Score Identity -/

/-- Single-trial score for claimed values `(y₁, y₂, y₃)` given target bit `b` and correction `c`.
-/
def trialScore (b c y₁ y₂ y₃ : Bool) : ℤ :=
  if y₁ + y₂ + y₃ + c = b then (y₁.toNat + y₂.toNat + y₃.toNat : ℤ) else -1

/-- Exact maximum achievable score over all valid `y ≤ g`: equals `(g₁ + g₂ + g₃) - 1_{p ≠ b}`. -/
def optTrialScore (b c g₁ g₂ g₃ : Bool) : ℤ :=
  (g₁.toNat + g₂.toNat + g₃.toNat : ℤ) - if g₁ + g₂ + g₃ + c = b then 0 else 1

private theorem bool_toNat_le_of_imp {y g : Bool} (h : y = true → g = true) :
    (y.toNat : ℤ) ≤ (g.toNat : ℤ) := by
  cases y <;> cases g <;> simp_all

theorem optTrialScore_bounds (b c g₁ g₂ g₃ : Bool) :
    -1 ≤ optTrialScore b c g₁ g₂ g₃ ∧ optTrialScore b c g₁ g₂ g₃ ≤ 3 := by
  unfold optTrialScore
  have h1 : (0 : ℤ) ≤ g₁.toNat ∧ (g₁.toNat : ℤ) ≤ 1 := by cases g₁ <;> norm_num
  have h2 : (0 : ℤ) ≤ g₂.toNat ∧ (g₂.toNat : ℤ) ≤ 1 := by cases g₂ <;> norm_num
  have h3 : (0 : ℤ) ≤ g₃.toNat ∧ (g₃.toNat : ℤ) ≤ 1 := by cases g₃ <;> norm_num
  split_ifs <;> omega

/-- Any valid claim `y ≤ g` achieves score at most `optTrialScore b c g₁ g₂ g₃`. -/
theorem trialScore_le_optTrialScore (b c g₁ g₂ g₃ y₁ y₂ y₃ : Bool)
    (h1 : y₁ = true → g₁ = true) (h2 : y₂ = true → g₂ = true) (h3 : y₃ = true → g₃ = true) :
    trialScore b c y₁ y₂ y₃ ≤ optTrialScore b c g₁ g₂ g₃ := by
  have hb := (optTrialScore_bounds b c g₁ g₂ g₃).1
  unfold trialScore
  split_ifs with hy
  · unfold optTrialScore
    have le1 := bool_toNat_le_of_imp h1
    have le2 := bool_toNat_le_of_imp h2
    have le3 := bool_toNat_le_of_imp h3
    split_ifs with hg
    · omega
    · have hne : y₁ ≠ g₁ ∨ y₂ ≠ g₂ ∨ y₃ ≠ g₃ := by
        by_contra hall
        push Not at hall
        obtain ⟨rfl, rfl, rfl⟩ := hall
        exact hg hy
      rcases hne with hne1 | hne2 | hne3
      · have : y₁ = false ∧ g₁ = true := by cases y₁ <;> cases g₁ <;> simp_all
        simp [this.1, this.2]; omega
      · have : y₂ = false ∧ g₂ = true := by cases y₂ <;> cases g₂ <;> simp_all
        simp [this.1, this.2]; omega
      · have : y₃ = false ∧ g₃ = true := by cases y₃ <;> cases g₃ <;> simp_all
        simp [this.1, this.2]; omega
  · exact hb

/-- There always exists a valid claim `y ≤ g` achieving `optTrialScore b c g₁ g₂ g₃` with equality.
-/
theorem exists_trialScore_eq_optTrialScore (b c g₁ g₂ g₃ : Bool) :
    ∃ y₁ y₂ y₃ : Bool,
      (y₁ = true → g₁ = true) ∧ (y₂ = true → g₂ = true) ∧ (y₃ = true → g₃ = true) ∧
      trialScore b c y₁ y₂ y₃ = optTrialScore b c g₁ g₂ g₃ := by
  revert b c g₁ g₂ g₃
  decide

/-! ### Non-Constancy of `IP₂` for `n ≥ 1` -/

/-- For `n ≥ 1`, any constant Boolean function agrees with `IP₂` on at most `3 / 4` of inputs. -/
private theorem card_const_agree_ip2_le {n : ℕ} (hn : 1 ≤ n) (c : Bool) :
    ((univ.filter fun z : BitString (n + n) ↦ c = ip2 (fstBits z) (sndBits z)).card : ℝ) ≤
      (3 / 4 : ℝ) * (2 ^ (n + n) : ℝ) := by
  have hexp : (𝔼 z : BitString (n + n), signVal (ip2 (fstBits z) (sndBits z))) =
      1 / (2 : ℝ) ^ n := by
    have h := fourierCoeff_signVal_dotProduct_fstBits_sndBits (n := n) ∅
    have hff : (false : Bool) * false = 0 := rfl
    have h0 : signVal ((n : Bool) * (false * false)) = 1 := by
      rw [hff, mul_zero]; rfl
    simpa [fourierCoeff, ip2_eq, chi_empty, dotProduct, h0] using h
  have hsum_sign : (∑ z : BitString (n + n), signVal (ip2 (fstBits z) (sndBits z))) =
      (2 ^ (n + n) : ℝ) / (2 : ℝ) ^ n := by
    rw [Fintype.expect_eq_sum_div_card] at hexp
    have hcard : (Fintype.card (BitString (n + n)) : ℝ) = 2 ^ (n + n) := by simp
    rw [hcard] at hexp
    have hpos : (0 : ℝ) < 2 ^ (n + n) := by positivity
    rw [div_eq_iff hpos.ne'] at hexp
    rw [hexp]; ring
  have hsum_split : (∑ z : BitString (n + n), signVal (ip2 (fstBits z) (sndBits z))) =
      ((univ.filter fun z : BitString (n + n) ↦ ip2 (fstBits z) (sndBits z) = false).card : ℝ) -
      ((univ.filter fun z : BitString (n + n) ↦ ip2 (fstBits z) (sndBits z) = true).card : ℝ) := by
    have hpt (z : BitString (n + n)) : signVal (ip2 (fstBits z) (sndBits z)) =
        (if ip2 (fstBits z) (sndBits z) = false then (1 : ℝ) else 0) -
        (if ip2 (fstBits z) (sndBits z) = true then (1 : ℝ) else 0) := by
      cases ip2 (fstBits z) (sndBits z) <;> norm_num [signVal]
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
      mul_one, mul_zero, add_zero]
  have htot :
      ((univ.filter fun z : BitString (n + n) ↦ ip2 (fstBits z) (sndBits z) = false).card : ℝ) +
      ((univ.filter fun z : BitString (n + n) ↦ ip2 (fstBits z) (sndBits z) = true).card : ℝ) =
      (2 ^ (n + n) : ℝ) := by
    have hnat := card_filter_add_card_filter_not (s := (univ : Finset (BitString (n + n))))
      fun z ↦ ip2 (fstBits z) (sndBits z) = true
    have hfl : (univ.filter fun z : BitString (n + n) ↦ ¬ip2 (fstBits z) (sndBits z) = true) =
        univ.filter fun z ↦ ip2 (fstBits z) (sndBits z) = false := by
      refine Finset.filter_congr fun z _ ↦ ?_
      cases ip2 (fstBits z) (sndBits z) <;> simp
    rw [hfl] at hnat
    exact_mod_cast (by
      rw [add_comm]
      simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hnat)
  have hpow : (2 : ℝ) ^ (n + n) / (2 : ℝ) ^ n ≤ (1 / 2 : ℝ) * (2 ^ (n + n) : ℝ) := by
    have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) ≤ 2 ^ (n + n) by positivity]
  have hpos_div : (0 : ℝ) ≤ (2 ^ (n + n) : ℝ) / (2 : ℝ) ^ n := by positivity
  cases c
  · have heq : (univ.filter fun z : BitString (n + n) ↦ false = ip2 (fstBits z) (sndBits z)) =
        univ.filter fun z ↦ ip2 (fstBits z) (sndBits z) = false :=
      Finset.filter_congr fun _ _ ↦ eq_comm
    rw [heq]
    linarith
  · have heq : (univ.filter fun z : BitString (n + n) ↦ true = ip2 (fstBits z) (sndBits z)) =
        univ.filter fun z ↦ ip2 (fstBits z) (sndBits z) = true :=
      Finset.filter_congr fun _ _ ↦ eq_comm
    rw [heq]
    linarith

/-! ### Expectation Bounds for 3-Shift Self-Correction -/

private theorem sum_shift_fst {n : ℕ} (f : BitString (n + n) → ℝ) (z : BitString (n + n)) :
    ∑ p : BitString ((n + n) + (n + n)), f (z + fstBits p) =
      (2 ^ (n + n) : ℝ) * ∑ u : BitString (n + n), f u := by
  have heq : ∑ p : BitString ((n + n) + (n + n)), f (z + fstBits p) =
      ∑ a : BitString (n + n), ∑ _b : BitString (n + n), f (z + a) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.appendEquiv (n + n) (n + n)).symm _ _ fun p ↦ ?_
    simp [Fin.appendEquiv, fstBits]
  rw [heq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.addLeft z) _ _ fun _ ↦ rfl

private theorem sum_shift_snd {n : ℕ} (f : BitString (n + n) → ℝ) (z : BitString (n + n)) :
    ∑ p : BitString ((n + n) + (n + n)), f (z + sndBits p) =
      (2 ^ (n + n) : ℝ) * ∑ u : BitString (n + n), f u := by
  have heq : ∑ p : BitString ((n + n) + (n + n)), f (z + sndBits p) =
      ∑ _a : BitString (n + n), ∑ b : BitString (n + n), f (z + b) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.appendEquiv (n + n) (n + n)).symm _ _ fun p ↦ ?_
    simp [Fin.appendEquiv, sndBits]
  rw [heq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  exact Fintype.sum_equiv (Equiv.addLeft z) _ _ fun _ ↦ rfl

private theorem sum_shift_add {n : ℕ} (f : BitString (n + n) → ℝ) (z : BitString (n + n)) :
    ∑ p : BitString ((n + n) + (n + n)), f (z + fstBits p + sndBits p) =
      (2 ^ (n + n) : ℝ) * ∑ u : BitString (n + n), f u := by
  have heq : ∑ p : BitString ((n + n) + (n + n)), f (z + fstBits p + sndBits p) =
      ∑ a : BitString (n + n), ∑ b : BitString (n + n), f (z + a + b) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.appendEquiv (n + n) (n + n)).symm _ _ fun p ↦ ?_
    simp [Fin.appendEquiv, fstBits, sndBits]
  rw [heq]
  have hinner (a : BitString (n + n)) :
      ∑ b : BitString (n + n), f (z + a + b) = ∑ u : BitString (n + n), f u :=
    Fintype.sum_equiv (Equiv.addLeft (z + a)) _ _ fun _ ↦ rfl
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Expectation of the shifted optimal trial score `optTrialScore + 1` under uniform random shifts
`(a, b) ∈ {0, 1}^{4n}`: at least `3 μ_g + 1/2 + 3ε/2` when `IP₂(z) = b`, and at most
`3 μ_g + 1/2 - 3ε/2` when `IP₂(z) ≠ b`. -/
private theorem expect_optTrialScore_bounds {n : ℕ} (g : BitString (n + n) → Bool)
    {ε : ℝ}
    (herr : ((univ.filter fun u : BitString (n + n) ↦
        g u ≠ ip2 (fstBits u) (sndBits u)).card : ℝ) / (2 ^ (n + n) : ℝ) ≤ 1 / 6 - ε / 2)
    (b : Bool) (z : BitString (n + n)) :
    let μ_g : ℝ := (∑ u : BitString (n + n), ((g u).toNat : ℝ)) / (2 ^ (n + n) : ℝ)
    let score (p : BitString ((n + n) + (n + n))) : ℝ :=
      (optTrialScore b (selfCorrectBit (fstBits p) (sndBits p))
        (g (z + fstBits p)) (g (z + sndBits p)) (g (z + fstBits p + sndBits p)) : ℝ) + 1
    let μ_pair : PMF (BitString ((n + n) + (n + n))) :=
      PMF.uniformOfFintype (BitString ((n + n) + (n + n)))
    (ip2 (fstBits z) (sndBits z) = b →
      3 * μ_g + 1 / 2 + 3 * ε / 2 ≤ ∑ p, (μ_pair p).toReal * score p) ∧
    (ip2 (fstBits z) (sndBits z) ≠ b →
      ∑ p, (μ_pair p).toReal * score p ≤ 3 * μ_g + 1 / 2 - 3 * ε / 2) := by
  classical
  intro μ_g score μ_pair
  have hpos2n : (0 : ℝ) < 2 ^ (n + n) := by positivity
  have hcard4n : (Fintype.card (BitString ((n + n) + (n + n))) : ℝ) =
      (2 ^ (n + n) : ℝ) * (2 ^ (n + n) : ℝ) := by
    simp [pow_add]
  have hμ_apply (p : BitString ((n + n) + (n + n))) :
      (μ_pair p).toReal = ((2 ^ (n + n) : ℝ) * (2 ^ (n + n) : ℝ))⁻¹ := by
    simp only [μ_pair, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      hcard4n]
  let badP (p : BitString ((n + n) + (n + n))) : Prop :=
    g (z + fstBits p) ≠ ip2 (fstBits (z + fstBits p)) (sndBits (z + fstBits p)) ∨
    g (z + sndBits p) ≠ ip2 (fstBits (z + sndBits p)) (sndBits (z + sndBits p)) ∨
    g (z + fstBits p + sndBits p) ≠
      ip2 (fstBits (z + fstBits p + sndBits p)) (sndBits (z + fstBits p + sndBits p))
  let pen (p : BitString ((n + n) + (n + n))) : ℝ :=
    if g (z + fstBits p) + g (z + sndBits p) + g (z + fstBits p + sndBits p) +
        selfCorrectBit (fstBits p) (sndBits p) = b then 0 else 1
  have hscore_eq (p : BitString ((n + n) + (n + n))) :
      score p =
        ((g (z + fstBits p)).toNat : ℝ) + ((g (z + sndBits p)).toNat : ℝ) +
        ((g (z + fstBits p + sndBits p)).toNat : ℝ) + 1 - pen p := by
    simp only [score, optTrialScore, pen]
    split_ifs <;> push_cast <;> ring
  have hsum_score : ∑ p, (μ_pair p).toReal * score p =
      3 * μ_g + 1 - (∑ p, pen p) / ((2 ^ (n + n) : ℝ) * (2 ^ (n + n) : ℝ)) := by
    simp_rw [hμ_apply, ← Finset.mul_sum, hscore_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [sum_shift_fst (fun u ↦ ((g u).toNat : ℝ)) z,
        sum_shift_snd (fun u ↦ ((g u).toNat : ℝ)) z,
        sum_shift_add (fun u ↦ ((g u).toNat : ℝ)) z]
    have hsum1 : (∑ _p : BitString ((n + n) + (n + n)), (1 : ℝ)) =
        (2 ^ (n + n) : ℝ) * (2 ^ (n + n) : ℝ) := by
      simp [pow_add]
    rw [hsum1]
    dsimp only [μ_g]
    field_simp
    ring
  have hbad_bound : (∑ p : BitString ((n + n) + (n + n)), if badP p then (1 : ℝ) else 0) /
      ((2 ^ (n + n) : ℝ) * (2 ^ (n + n) : ℝ)) ≤ 1 / 2 - 3 * ε / 2 := by
    have hle_pt (p : BitString ((n + n) + (n + n))) :
        (if badP p then (1 : ℝ) else 0) ≤
          (if g (z + fstBits p) ≠
            ip2 (fstBits (z + fstBits p)) (sndBits (z + fstBits p)) then (1 : ℝ) else 0) +
          (if g (z + sndBits p) ≠
            ip2 (fstBits (z + sndBits p)) (sndBits (z + sndBits p)) then (1 : ℝ) else 0) +
          (if g (z + fstBits p + sndBits p) ≠
            ip2 (fstBits (z + fstBits p + sndBits p)) (sndBits (z + fstBits p + sndBits p))
            then (1 : ℝ) else 0) := by
      dsimp only [badP]
      split_ifs <;> simp_all
    have hsum_ind :
        (∑ u : BitString (n + n),
          if g u ≠ ip2 (fstBits u) (sndBits u) then (1 : ℝ) else 0) =
        ((univ.filter fun u : BitString (n + n) ↦
          g u ≠ ip2 (fstBits u) (sndBits u)).card : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    have hsum_le :
        (∑ p : BitString ((n + n) + (n + n)), if badP p then (1 : ℝ) else 0) ≤
        3 * ((2 ^ (n + n) : ℝ) * ((univ.filter fun u : BitString (n + n) ↦
          g u ≠ ip2 (fstBits u) (sndBits u)).card : ℝ)) := by
      calc ∑ p : BitString ((n + n) + (n + n)), (if badP p then (1 : ℝ) else 0)
          ≤ ∑ p : BitString ((n + n) + (n + n)),
              ((if g (z + fstBits p) ≠
                  ip2 (fstBits (z + fstBits p)) (sndBits (z + fstBits p)) then (1 : ℝ) else 0) +
               (if g (z + sndBits p) ≠
                  ip2 (fstBits (z + sndBits p)) (sndBits (z + sndBits p)) then (1 : ℝ) else 0) +
               (if g (z + fstBits p + sndBits p) ≠
                  ip2 (fstBits (z + fstBits p + sndBits p)) (sndBits (z + fstBits p + sndBits p))
                  then (1 : ℝ) else 0)) := Finset.sum_le_sum fun p _ ↦ hle_pt p
        _ = 3 * ((2 ^ (n + n) : ℝ) * ((univ.filter fun u : BitString (n + n) ↦
              g u ≠ ip2 (fstBits u) (sndBits u)).card : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
                sum_shift_fst (fun u ↦ if g u ≠ ip2 (fstBits u) (sndBits u) then (1 : ℝ) else 0) z,
                sum_shift_snd (fun u ↦ if g u ≠ ip2 (fstBits u) (sndBits u) then (1 : ℝ) else 0) z,
                sum_shift_add (fun u ↦ if g u ≠ ip2 (fstBits u) (sndBits u) then (1 : ℝ) else 0) z,
                hsum_ind]
            ring
    have hdiv :
        (3 * ((2 ^ (n + n) : ℝ) * ((univ.filter fun u : BitString (n + n) ↦
          g u ≠ ip2 (fstBits u) (sndBits u)).card : ℝ))) /
        ((2 ^ (n + n) : ℝ) * (2 ^ (n + n) : ℝ)) =
        3 * (((univ.filter fun u : BitString (n + n) ↦
          g u ≠ ip2 (fstBits u) (sndBits u)).card : ℝ) / (2 ^ (n + n) : ℝ)) := by
      field_simp
    calc (∑ p : BitString ((n + n) + (n + n)), if badP p then (1 : ℝ) else 0) /
          ((2 ^ (n + n) : ℝ) * (2 ^ (n + n) : ℝ))
        ≤ (3 * ((2 ^ (n + n) : ℝ) * ((univ.filter fun u : BitString (n + n) ↦
            g u ≠ ip2 (fstBits u) (sndBits u)).card : ℝ))) /
          ((2 ^ (n + n) : ℝ) * (2 ^ (n + n) : ℝ)) := by gcongr
      _ = 3 * (((univ.filter fun u : BitString (n + n) ↦
            g u ≠ ip2 (fstBits u) (sndBits u)).card : ℝ) / (2 ^ (n + n) : ℝ)) := hdiv
      _ ≤ 3 * (1 / 6 - ε / 2) := by linarith
      _ = 1 / 2 - 3 * ε / 2 := by ring
  constructor
  · intro hmem
    have hpen_le (p : BitString ((n + n) + (n + n))) :
        pen p ≤ if badP p then (1 : ℝ) else 0 := by
      dsimp only [pen]
      by_cases h1 : g (z + fstBits p) + g (z + sndBits p) +
          g (z + fstBits p + sndBits p) + selfCorrectBit (fstBits p) (sndBits p) = b
      · simp only [h1, ↓reduceIte]
        split_ifs <;> norm_num
      · simp only [h1, ↓reduceIte]
        by_cases h2 : badP p
        · simp [h2]
        · exfalso
          simp only [badP, not_or, not_ne_iff] at h2
          obtain ⟨hg1, hg2, hg3⟩ := h2
          have hsc := ip2_self_correct z (fstBits p) (sndBits p)
          rw [hmem, ← hg1, ← hg2, ← hg3] at hsc
          exact h1 hsc.symm
    have hsum_pen : (∑ p, pen p) / ((2 ^ (n + n) : ℝ) * (2 ^ (n + n) : ℝ)) ≤
        1 / 2 - 3 * ε / 2 := by
      calc (∑ p, pen p) / ((2 ^ (n + n) : ℝ) * (2 ^ (n + n) : ℝ))
          ≤ (∑ p, if badP p then (1 : ℝ) else 0) / ((2 ^ (n + n) : ℝ) * (2 ^ (n + n) : ℝ)) := by
            gcongr with p
            exact hpen_le p
        _ ≤ 1 / 2 - 3 * ε / 2 := hbad_bound
    rw [hsum_score]
    linarith
  · intro hnmem
    have hpen_ge (p : BitString ((n + n) + (n + n))) :
        1 - (if badP p then (1 : ℝ) else 0) ≤ pen p := by
      dsimp only [pen]
      by_cases h1 : g (z + fstBits p) + g (z + sndBits p) +
          g (z + fstBits p + sndBits p) + selfCorrectBit (fstBits p) (sndBits p) = b
      · simp only [h1, ↓reduceIte]
        by_cases h2 : badP p
        · simp [h2]
        · exfalso
          simp only [badP, not_or, not_ne_iff] at h2
          obtain ⟨hg1, hg2, hg3⟩ := h2
          have hsc := ip2_self_correct z (fstBits p) (sndBits p)
          rw [← hg1, ← hg2, ← hg3, h1] at hsc
          exact hnmem hsc
      · simp only [h1, ↓reduceIte]
        split_ifs <;> norm_num
    have hsum1 : (∑ _p : BitString ((n + n) + (n + n)), (1 : ℝ)) =
        (2 ^ (n + n) : ℝ) * (2 ^ (n + n) : ℝ) := by
      simp [pow_add]
    have hsum_pen : 1 - (1 / 2 - 3 * ε / 2) ≤
        (∑ p, pen p) / ((2 ^ (n + n) : ℝ) * (2 ^ (n + n) : ℝ)) := by
      have hge : (2 ^ (n + n) : ℝ) * (2 ^ (n + n) : ℝ) -
          (∑ p, if badP p then (1 : ℝ) else 0) ≤ ∑ p, pen p := by
        calc (2 ^ (n + n) : ℝ) * (2 ^ (n + n) : ℝ) - (∑ p, if badP p then (1 : ℝ) else 0)
            = ∑ p : BitString ((n + n) + (n + n)), (1 - if badP p then (1 : ℝ) else 0) := by
              rw [Finset.sum_sub_distrib, hsum1]
          _ ≤ ∑ p, pen p := Finset.sum_le_sum fun p _ ↦ hpen_ge p
      have hdiv_ge : 1 - (∑ p, if badP p then (1 : ℝ) else 0) /
          ((2 ^ (n + n) : ℝ) * (2 ^ (n + n) : ℝ)) ≤
          (∑ p, pen p) / ((2 ^ (n + n) : ℝ) * (2 ^ (n + n) : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul : (1 - (∑ p, if badP p then (1 : ℝ) else 0) /
            ((2 ^ (n + n) : ℝ) * (2 ^ (n + n) : ℝ))) *
            ((2 ^ (n + n) : ℝ) * (2 ^ (n + n) : ℝ)) =
            (2 ^ (n + n) : ℝ) * (2 ^ (n + n) : ℝ) - (∑ p, if badP p then (1 : ℝ) else 0) := by
          field_simp
        linarith
      linarith
    rw [hsum_score]
    linarith

/-! ### Lemma 5: AM[2]-HIP for `L_IP` -/

/-- **Parametric Lemma 5 (`AM[2]-HIP` for `L_IP` with arbitrary target error `δ ∈ (0, 1/2)`)**:
if a size-`S` circuit `C = DNF ∘ T` approximates `IP₂` on at least a `5 / 6 + ε` fraction of inputs,
then for any `0 < δ < 1 / 2`, `L_IP` admits an `AM[2]-HIP` with oracle access to `T(x, y)` deciding
`L_IP` with error at most `δ`, using:
- randomness `r ≤ Nat.clog 2 ⌈((2 * n + 2 : ℕ) : ℝ) / (δ ^ 2 / 2)⌉₊`,
- proof length `≤ (⌈(32 / 9) * log (2 / δ) / ε²⌉₊ + 1) * (3 * (Nat.clog 2 C.size + 1))`,
- query complexity `≤ (⌈(32 / 9) * log (2 / δ) / ε²⌉₊ + 1) * (3 * Nat.clog 2 ⌈2 * C.size / ε⌉₊)`.
-/
theorem lemma5_am2hip_langIP_with_error {n n' : ℕ} (C : DNFCompLinear (n + n) n')
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (happrox : C.ApproximatesIP2 (5 / 6 + ε)) :
    ∃ P : AM2HIP Bool n',
      P.randBits ≤ Nat.clog 2 ⌈((2 * n + 2 : ℕ) : ℝ) / (δ ^ 2 / 2)⌉₊ ∧
      P.proofBits ≤
        (⌈(32 / 9 : ℝ) * Real.log (2 / δ) / ε ^ 2⌉₊ + 1) * (3 * (Nat.clog 2 C.size + 1)) ∧
      P.queryCount ≤
        (⌈(32 / 9 : ℝ) * Real.log (2 / δ) / ε ^ 2⌉₊ + 1) *
          (3 * Nat.clog 2 ⌈(C.size : ℝ) / (ε / 2)⌉₊) ∧
      P.DecidesWithError δ (fun p : BitString n × BitString n ↦
        evalLinearCode C.linear (Fin.append p.1 p.2)) (langIP n) := by
  classical
  -- Degenerate case `n = 0`: `IP₂` is identically `false`.
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let P0 : AM2HIP Bool n' :=
      ⟨0, 0, 0, fun _ _ _ t ↦ Fin.elim0 t, fun b _ _ _ ↦ !b⟩
    refine ⟨P0, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun b p ↦ ?_⟩
    have hip0 : ip2 p.1 p.2 = false := rfl
    have hprob : P0.acceptProb b (evalLinearCode C.linear (Fin.append p.1 p.2)) =
        if b = false then 1 else 0 := by
      simp only [AM2HIP.acceptProb_eq, AM2HIP.accepts_eq, P0, pow_zero, div_one]
      cases b <;> simp
    dsimp only
    rw [hprob]
    constructor
    · intro hmem
      have hb : b = false := by simpa [mem_langIP, hip0] using hmem.symm
      rw [ite_eq_left hb]
      linarith
    · intro hnmem
      have hb : b ≠ false := fun h ↦ hnmem (by simp [mem_langIP, hip0, h])
      rw [ite_eq_right hb]
      linarith
  -- Main case `n ≥ 1`: apply width pruning with `δ_prune = ε / 2`.
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨φ', hlen_le, hwidth_le, _honesided, hdiff⟩ := exists_narrow_dnf_comp_linear C hε2
  let w : ℕ := Nat.clog 2 ⌈(C.size : ℝ) / (ε / 2)⌉₊
  let g : BitString (n + n) → Bool := fun z ↦ φ'.eval (evalLinearCode C.linear z)
  -- Error rate of `g` vs `IP₂` is at most `1 / 6 - ε / 2`.
  have herr_g : ((univ.filter fun z : BitString (n + n) ↦
      g z ≠ ip2 (fstBits z) (sndBits z)).card : ℝ) / (2 ^ (n + n) : ℝ) ≤ 1 / 6 - ε / 2 := by
    have hC_err : ((univ.filter fun z : BitString (n + n) ↦
        C.eval z ≠ ip2 (fstBits z) (sndBits z)).card : ℝ) / (2 ^ (n + n) : ℝ) ≤ 1 / 6 - ε := by
      have hpos : (0 : ℝ) < 2 ^ (n + n) := by positivity
      have htot :
          ((univ.filter fun z : BitString (n + n) ↦
            C.eval z = ip2 (fstBits z) (sndBits z)).card : ℝ) +
          ((univ.filter fun z : BitString (n + n) ↦
            C.eval z ≠ ip2 (fstBits z) (sndBits z)).card : ℝ) = (2 ^ (n + n) : ℝ) := by
        have hnat := card_filter_add_card_filter_not (s := (univ : Finset (BitString (n + n))))
          fun z ↦ C.eval z = ip2 (fstBits z) (sndBits z)
        exact_mod_cast (by
          simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin] using hnat)
      rw [div_le_iff₀ hpos]
      have happrox' := (DNFCompLinear.approximatesIP2_iff C (5 / 6 + ε)).mp happrox
      linarith
    have hsub : (univ.filter fun z : BitString (n + n) ↦ g z ≠ ip2 (fstBits z) (sndBits z)) ⊆
        (univ.filter fun z : BitString (n + n) ↦ g z ≠ C.eval z) ∪
        (univ.filter fun z : BitString (n + n) ↦ C.eval z ≠ ip2 (fstBits z) (sndBits z)) := by
      intro z hz
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      by_cases h : g z = C.eval z
      · exact Or.inr (h ▸ hz)
      · exact Or.inl h
    have hcard_le : ((univ.filter fun z : BitString (n + n) ↦
        g z ≠ ip2 (fstBits z) (sndBits z)).card : ℝ) ≤
        ((univ.filter fun z : BitString (n + n) ↦ g z ≠ C.eval z).card : ℝ) +
        ((univ.filter fun z : BitString (n + n) ↦
          C.eval z ≠ ip2 (fstBits z) (sndBits z)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hpos : (0 : ℝ) < 2 ^ (n + n) := by positivity
    rw [div_le_iff₀ hpos] at hdiff hC_err ⊢
    linarith
  -- Deduce `0 < φ'.length` and `0 < n'` from non-constancy of `IP₂` for `n ≥ 1`.
  have hS'_pos : 0 < φ'.length := by
    by_contra h0
    have hlen0 : φ'.length = 0 := Nat.eq_zero_of_not_pos h0
    have hnil : φ' = [] := List.eq_nil_of_length_eq_zero hlen0
    have hg0 : ∀ z, g z = false := fun z ↦ by simp [g, hnil, DNF.eval]
    have h34 := card_const_agree_ip2_le hn false
    have htot :
        ((univ.filter fun z : BitString (n + n) ↦
          false = ip2 (fstBits z) (sndBits z)).card : ℝ) +
        ((univ.filter fun z : BitString (n + n) ↦
          g z ≠ ip2 (fstBits z) (sndBits z)).card : ℝ) = (2 ^ (n + n) : ℝ) := by
      have hnat := card_filter_add_card_filter_not (s := (univ : Finset (BitString (n + n))))
        fun z ↦ false = ip2 (fstBits z) (sndBits z)
      have hfl : (univ.filter fun z : BitString (n + n) ↦ ¬false = ip2 (fstBits z) (sndBits z)) =
          univ.filter fun z ↦ g z ≠ ip2 (fstBits z) (sndBits z) :=
        Finset.filter_congr fun z _ ↦ by simp [hg0 z]
      rw [hfl] at hnat
      exact_mod_cast (by
        simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hnat)
    have hpos : (0 : ℝ) < 2 ^ (n + n) := by positivity
    rw [div_le_iff₀ hpos] at herr_g
    nlinarith
  have hn'_pos : 0 < n' := by
    by_contra h0
    have hn'0 : n' = 0 := Nat.eq_zero_of_not_pos h0
    subst hn'0
    have hconst : ∀ z : BitString (n + n), C.eval z = C.eval 0 := fun z ↦ by
      rw [DNFCompLinear.eval_eq, DNFCompLinear.eval_eq]
      congr 1
      funext j
      exact Fin.elim0 j
    have h34 := card_const_agree_ip2_le hn (C.eval 0)
    have happrox' := (DNFCompLinear.approximatesIP2_iff C (5 / 6 + ε)).mp happrox
    have heq : (univ.filter fun z : BitString (n + n) ↦ C.eval z = ip2 (fstBits z) (sndBits z)) =
        univ.filter fun z ↦ C.eval 0 = ip2 (fstBits z) (sndBits z) :=
      Finset.filter_congr fun z _ ↦ by rw [hconst z]
    rw [heq] at happrox'
    have hpos : (0 : ℝ) < 2 ^ (n + n) := by positivity
    nlinarith
  -- Index decoding `BitString k_idx → Fin φ'.length` (surjective).
  let k_idx : ℕ := Nat.clog 2 φ'.length
  let eIdx : BitString k_idx ≃ Fin (2 ^ k_idx) :=
    (Fintype.equivFin (BitString k_idx)).trans
      (finCongr (by simp [Fintype.card_bool, Fintype.card_fin]))
  let decodeIdx : BitString k_idx → Fin φ'.length := fun bits ↦
    ⟨min (eIdx bits).val (φ'.length - 1), by omega⟩
  have hdecode_surj : Function.Surjective decodeIdx := by
    intro j
    have hj : j.val < 2 ^ k_idx := lt_of_lt_of_le j.2 (Nat.le_pow_clog one_lt_two φ'.length)
    refine ⟨eIdx.symm ⟨j.val, hj⟩, ?_⟩
    ext
    simp only [decodeIdx, Equiv.apply_symm_apply]
    omega
  -- Number of parallel self-correction trials `m`.
  let m : ℕ := ⌈(32 / 9 : ℝ) * Real.log (2 / δ) / ε ^ 2⌉₊ + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  -- Helper unpacking functions for `r`, `π`, and query answers.
  let shiftAt (r_i : BitString ((n + n) + (n + n))) : Fin 3 → BitString (n + n) :=
    ![fstBits r_i, sndBits r_i, fstBits r_i + sndBits r_i]
  let parseClaim (π : BitString (m * (3 * (1 + k_idx)))) (i : Fin m) (k : Fin 3) :
      Bool × Fin φ'.length :=
    let chunk : BitString (1 + k_idx) := block (block π i) k
    (fstBits chunk 0, decodeIdx (sndBits chunk))
  let queryCoord (π : BitString (m * (3 * (1 + k_idx)))) (t : Fin (m * (3 * w))) : Fin n' :=
    let i : Fin m := (finProdFinEquiv.symm t).1
    let s : Fin (3 * w) := (finProdFinEquiv.symm t).2
    let k : Fin 3 := (finProdFinEquiv.symm s).1
    let j : Fin w := (finProdFinEquiv.symm s).2
    let term : Term (Fin n') := φ'[(parseClaim π i k).2]
    if h : j.val < term.length then (term[j.val]).1 else ⟨0, hn'_pos⟩
  let μ_g : ℝ := (∑ u : BitString (n + n), ((g u).toNat : ℝ)) / (2 ^ (n + n) : ℝ)
  let checkTerm (r : BitString (m * ((n + n) + (n + n))))
      (π : BitString (m * (3 * (1 + k_idx)))) (ans : BitString (m * (3 * w)))
      (i : Fin m) (k : Fin 3) : Prop :=
    let cl := parseClaim π i k
    let term : Term (Fin n') := φ'[cl.2]
    let sh := shiftAt (block r i) k
    cl.1 = true → ∀ (j : Fin w) (hj : j.val < term.length),
      ans (finProdFinEquiv (i, finProdFinEquiv (k, j))) +
        evalLinearCode C.linear sh (term[j.val]).1 = (term[j.val]).2
  -- Build the unreduced AM[2]-HIP `P₀`.
  let P₀ : AM2HIP Bool n' :=
    { randBits := m * ((n + n) + (n + n))
      proofBits := m * (3 * (1 + k_idx))
      queryCount := m * (3 * w)
      queries := fun _ _ π t ↦ queryCoord π t
      decide := fun b r π ans ↦
        if (∀ i k, checkTerm r π ans i k) ∧
          (m : ℝ) * (3 * μ_g - 1 / 2) ≤
            ∑ i : Fin m,
              (trialScore b (selfCorrectBit (fstBits (block r i)) (sndBits (block r i)))
                (parseClaim π i 0).1 (parseClaim π i 1).1 (parseClaim π i 2).1 : ℝ)
        then true else false }
  -- Exact characterization of when Merlin has an accepting proof on `(b, z, r)`.
  have hcheck_iff (z : BitString (n + n)) (r : BitString (m * ((n + n) + (n + n))))
      (π : BitString (m * (3 * (1 + k_idx)))) (i : Fin m) (k : Fin 3) :
      checkTerm r π (fun t ↦ evalLinearCode C.linear z (queryCoord π t)) i k ↔
        ((parseClaim π i k).1 = true →
          φ'[(parseClaim π i k).2].eval
            (evalLinearCode C.linear (z + shiftAt (block r i) k)) = true) := by
    dsimp only [checkTerm]
    refine imp_congr_right fun _ ↦ ?_
    rw [Term.eval_eq_true_iff]
    constructor
    · intro h l hl
      obtain ⟨jval, hj, rfl⟩ := List.getElem_of_mem hl
      have hjw : jval < w := lt_of_lt_of_le hj (hwidth_le _ (List.getElem_mem _))
      have hspec := h ⟨jval, hjw⟩ hj
      have hq : queryCoord π (finProdFinEquiv (i, finProdFinEquiv (k, ⟨jval, hjw⟩))) =
          (φ'[(parseClaim π i k).2][jval]).1 := by
        dsimp only [queryCoord]
        simp only [Equiv.symm_apply_apply, hj, ↓reduceDIte]
      rw [hq] at hspec
      simpa [evalLinearCode_add] using hspec
    · intro h j hj
      have hq : queryCoord π (finProdFinEquiv (i, finProdFinEquiv (k, j))) =
          (φ'[(parseClaim π i k).2][j.val]).1 := by
        dsimp only [queryCoord]
        simp only [Equiv.symm_apply_apply, hj, ↓reduceDIte]
      rw [hq]
      simpa [evalLinearCode_add] using h _ (List.getElem_mem hj)
  have haccepts_iff (b : Bool) (z : BitString (n + n))
      (r : BitString (m * ((n + n) + (n + n)))) :
      (∃ π : BitString P₀.proofBits,
        P₀.accepts b (evalLinearCode C.linear z) r π = true) ↔
      (m : ℝ) * (3 * μ_g - 1 / 2) ≤
        ∑ i : Fin m,
          (optTrialScore b (selfCorrectBit (fstBits (block r i)) (sndBits (block r i)))
            (g (z + fstBits (block r i)))
            (g (z + sndBits (block r i)))
            (g (z + fstBits (block r i) + sndBits (block r i))) : ℝ) := by
    constructor
    · rintro ⟨π, hπ⟩
      simp only [AM2HIP.accepts_eq, P₀, ite_eq_left_iff, Bool.false_eq_true, imp_false,
        not_not] at hπ
      obtain ⟨hchk, hsum⟩ := hπ
      refine hsum.trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have himp (k : Fin 3) :
          (parseClaim π i k).1 = true → g (z + shiftAt (block r i) k) = true := fun hy ↦
        (DNF.eval_eq_true_iff _ _).mpr ⟨φ'[(parseClaim π i k).2], List.getElem_mem _,
          (hcheck_iff z r π i k).mp (hchk i k) hy⟩
      have h0 : (parseClaim π i 0).1 = true → g (z + fstBits (block r i)) = true := himp 0
      have h1 : (parseClaim π i 1).1 = true → g (z + sndBits (block r i)) = true := himp 1
      have h2 : (parseClaim π i 2).1 = true →
          g (z + fstBits (block r i) + sndBits (block r i)) = true := by
        simpa [shiftAt, add_assoc] using himp 2
      exact_mod_cast trialScore_le_optTrialScore b
        (selfCorrectBit (fstBits (block r i)) (sndBits (block r i)))
        (g (z + fstBits (block r i)))
        (g (z + sndBits (block r i)))
        (g (z + fstBits (block r i) + sndBits (block r i)))
        (parseClaim π i 0).1 (parseClaim π i 1).1 (parseClaim π i 2).1 h0 h1 h2
    · intro hsum
      have hex_i (i : Fin m) : ∃ (y : Fin 3 → Bool) (idx : Fin 3 → Fin φ'.length),
          (∀ k : Fin 3, y k = true →
            φ'[idx k].eval (evalLinearCode C.linear (z + shiftAt (block r i) k)) = true) ∧
          trialScore b (selfCorrectBit (fstBits (block r i)) (sndBits (block r i)))
              (y 0) (y 1) (y 2) =
            optTrialScore b (selfCorrectBit (fstBits (block r i)) (sndBits (block r i)))
              (g (z + fstBits (block r i)))
              (g (z + sndBits (block r i)))
              (g (z + fstBits (block r i) + sndBits (block r i))) := by
        obtain ⟨y₀, y₁, y₂, h0, h1, h2, hscore⟩ := exists_trialScore_eq_optTrialScore b
          (selfCorrectBit (fstBits (block r i)) (sndBits (block r i)))
          (g (z + fstBits (block r i)))
          (g (z + sndBits (block r i)))
          (g (z + fstBits (block r i) + sndBits (block r i)))
        let y : Fin 3 → Bool := ![y₀, y₁, y₂]
        have hy_imp (k : Fin 3) : y k = true → g (z + shiftAt (block r i) k) = true := by
          fin_cases k
          · exact h0
          · exact h1
          · simpa [y, shiftAt, add_assoc] using h2
        have hex_idx (k : Fin 3) : ∃ idx : Fin φ'.length,
            y k = true →
              φ'[idx].eval (evalLinearCode C.linear (z + shiftAt (block r i) k)) = true := by
          by_cases hyk : y k = true
          · obtain ⟨t, ht, hteval⟩ := (DNF.eval_eq_true_iff _ _).mp (hy_imp k hyk)
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
            exact ⟨⟨j, hj⟩, fun _ ↦ hteval⟩
          · exact ⟨⟨0, hS'_pos⟩, fun h ↦ absurd h hyk⟩
        choose idx hidx using hex_idx
        exact ⟨y, idx, hidx, hscore⟩
      choose y idx hidx hscore using hex_i
      let encIdx (c : Fin φ'.length) : BitString k_idx := (hdecode_surj c).choose
      have henc (c : Fin φ'.length) : decodeIdx (encIdx c) = c := (hdecode_surj c).choose_spec
      let π : BitString (m * (3 * (1 + k_idx))) :=
        blocksEquiv.symm fun i ↦ blocksEquiv.symm fun k ↦
          Fin.append (fun _ : Fin 1 ↦ y i k) (encIdx (idx i k))
      have hparse (i : Fin m) (k : Fin 3) : parseClaim π i k = (y i k, idx i k) := by
        simp only [parseClaim, π, block_blocksEquiv_symm, fstBits_append, sndBits_append, henc]
      refine ⟨π, ?_⟩
      simp only [AM2HIP.accepts_eq, P₀, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
      constructor
      · intro i k
        rw [hcheck_iff]
        have hp1 : (parseClaim π i k).1 = y i k := congrArg Prod.fst (hparse i k)
        have hp2 : φ'[(parseClaim π i k).2] = φ'[idx i k] :=
          congrArg (fun c : Fin φ'.length ↦ φ'[c]) (congrArg Prod.snd (hparse i k))
        rw [hp1, hp2]
        exact hidx i k
      · refine hsum.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
        simp only [hparse, hscore]
  -- Prove `P₀.DecidesWithError (δ / 2)` via Hoeffding (`PMF.pi_sum_le_mean_sub`/`_ge_mean_add`).
  have hexp_le : Real.exp (-2 * ((m : ℝ) * (3 * ε / 2)) ^ 2 / ((m : ℝ) * (4 : ℝ) ^ 2)) ≤ δ / 2 := by
    have hlog_le : Real.log (2 / δ) ≤ (9 * (m : ℝ) * ε ^ 2) / 32 := by
      have hm_ge : (32 / 9 : ℝ) * Real.log (2 / δ) / ε ^ 2 ≤ (m : ℝ) := by
        have hc : (32 / 9 : ℝ) * Real.log (2 / δ) / ε ^ 2 ≤
            (⌈(32 / 9 : ℝ) * Real.log (2 / δ) / ε ^ 2⌉₊ : ℝ) := Nat.le_ceil _
        have hm1 : (⌈(32 / 9 : ℝ) * Real.log (2 / δ) / ε ^ 2⌉₊ : ℝ) ≤ (m : ℝ) := by
          dsimp only [m]; push_cast; linarith
        exact hc.trans hm1
      have hε2pos : (0 : ℝ) < ε ^ 2 := by positivity
      have hmul := (div_le_iff₀ hε2pos).mp hm_ge
      linarith
    have hrew : -2 * ((m : ℝ) * (3 * ε / 2)) ^ 2 / ((m : ℝ) * (4 : ℝ) ^ 2) =
        -((9 * (m : ℝ) * ε ^ 2) / 32) := by
      have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      field_simp
      ring
    rw [hrew]
    calc Real.exp (-((9 * (m : ℝ) * ε ^ 2) / 32))
        ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (2 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / 2 := by field_simp
  have hP₀ : P₀.DecidesWithError (δ / 2)
      (fun p : BitString n × BitString n ↦ evalLinearCode C.linear (Fin.append p.1 p.2))
      (langIP n) := by
    intro b ⟨x, y⟩
    let z : BitString (n + n) := Fin.append x y
    let μ_pair : PMF (BitString ((n + n) + (n + n))) :=
      PMF.uniformOfFintype (BitString ((n + n) + (n + n)))
    let S_pmf : PMF (Fin m → BitString ((n + n) + (n + n))) := PMF.pi fun _ ↦ μ_pair
    let sc (p : BitString ((n + n) + (n + n))) : ℝ :=
      (optTrialScore b (selfCorrectBit (fstBits p) (sndBits p))
        (g (z + fstBits p)) (g (z + sndBits p)) (g (z + fstBits p + sndBits p)) : ℝ) + 1
    have hsc_mem : ∀ (_i : Fin m) (p : BitString ((n + n) + (n + n))),
        p ∈ μ_pair.support → sc p ∈ Set.Icc (0 : ℝ) 4 := fun _ p _ ↦ by
      have hb := optTrialScore_bounds b (selfCorrectBit (fstBits p) (sndBits p))
        (g (z + fstBits p)) (g (z + sndBits p)) (g (z + fstBits p + sndBits p))
      exact ⟨by dsimp only [sc]; exact_mod_cast (by omega : (0 : ℤ) ≤ _),
        by dsimp only [sc]; exact_mod_cast (by omega : _ ≤ (4 : ℤ))⟩
    have hS_uniform (E : Set (Fin m → BitString ((n + n) + (n + n)))) :
        (S_pmf.toOuterMeasure E).toReal =
          ((univ.filter fun ω : Fin m → BitString ((n + n) + (n + n)) ↦ ω ∈ E).card : ℝ) /
            (2 ^ (m * ((n + n) + (n + n))) : ℝ) := by
      have hcard : (Fintype.card (Fin m → BitString ((n + n) + (n + n))) : ℝ) =
          (2 ^ (m * ((n + n) + (n + n))) : ℝ) := by
        simp [pow_mul, mul_comm]
      have hS_apply (ω : Fin m → BitString ((n + n) + (n + n))) :
          S_pmf ω = ((Fintype.card (Fin m → BitString ((n + n) + (n + n))) : ENNReal))⁻¹ := by
        simp only [S_pmf, μ_pair, PMF.pi_apply, PMF.uniformOfFintype_apply, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, Fintype.card_fun, ENNReal.inv_pow, Nat.cast_pow]
      rw [PMF.toOuterMeasure_apply, tsum_fintype]
      have hsum_ind :
          (∑ ω : Fin m → BitString ((n + n) + (n + n)), E.indicator S_pmf ω) =
          ((univ.filter fun ω : Fin m → BitString ((n + n) + (n + n)) ↦ ω ∈ E).card : ENNReal) *
            ((Fintype.card (Fin m → BitString ((n + n) + (n + n))) : ENNReal))⁻¹ := by
        have hpt (ω : Fin m → BitString ((n + n) + (n + n))) :
            E.indicator S_pmf ω = if ω ∈ E then
              ((Fintype.card (Fin m → BitString ((n + n) + (n + n))) : ENNReal))⁻¹ else 0 := by
          by_cases hω : ω ∈ E <;> simp [Set.indicator, hω, hS_apply]
        simp only [hpt, Finset.sum_ite, Finset.sum_const, smul_zero, add_zero, nsmul_eq_mul]
      rw [hsum_ind, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, hcard, div_eq_mul_inv]
    have hmean_bounds := expect_optTrialScore_bounds g herr_g b z
    have hcard_blocks (Ppred : (Fin m → BitString ((n + n) + (n + n))) → Prop) :
        (univ.filter fun r : BitString (m * ((n + n) + (n + n))) ↦ Ppred (block r)).card =
          (univ.filter fun ω : Fin m → BitString ((n + n) + (n + n)) ↦ Ppred ω).card := by
      refine Finset.card_bij (fun r _ ↦ block r)
        (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
        (fun r₁ _ r₂ _ h ↦ blocksEquiv.injective h)
        (fun ω hω ↦ ⟨blocksEquiv.symm ω, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hω).2⟩, by simp⟩)
    have hshift_sum (ω : Fin m → BitString ((n + n) + (n + n))) :
        (∑ i : Fin m, sc (ω i)) =
          (∑ i : Fin m, (optTrialScore b (selfCorrectBit (fstBits (ω i)) (sndBits (ω i)))
            (g (z + fstBits (ω i))) (g (z + sndBits (ω i)))
            (g (z + fstBits (ω i) + sndBits (ω i))) : ℝ)) + (m : ℝ) := by
      simp only [sc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    constructor
    · intro hmem
      have hip : ip2 (fstBits z) (sndBits z) = b := by
        simpa [mem_langIP, z, fstBits_append, sndBits_append] using hmem
      have hmean_ge : 3 * μ_g + 1 / 2 + 3 * ε / 2 ≤ ∑ p, (μ_pair p).toReal * sc p :=
        hmean_bounds.1 hip
      let Bad : Set (Fin m → BitString ((n + n) + (n + n))) :=
        {ω | ∑ i : Fin m, sc (ω i) ≤ (m : ℝ) * (3 * μ_g + 1 / 2)}
      have hhoeff := PMF.pi_sum_le_mean_sub (fun _ : Fin m ↦ μ_pair) (fun _ p ↦ sc p)
        (bound := 4) (ε := (m : ℝ) * (3 * ε / 2)) (by norm_num) hsc_mem (by positivity)
      rw [Fintype.card_fin] at hhoeff
      have hBad_le : (S_pmf.toOuterMeasure Bad).toReal ≤ δ / 2 := by
        refine (PMF.toOuterMeasure_toReal_mono S_pmf fun ω hω ↦ ?_).trans (hhoeff.trans hexp_le)
        simp only [Bad, Set.mem_ofPred_eq] at hω ⊢
        have hsum_mean : (m : ℝ) * (3 * μ_g + 1 / 2 + 3 * ε / 2) ≤
            ∑ _i : Fin m, ∑ p, (μ_pair p).toReal * sc p := by
          simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
            mul_le_mul_of_nonneg_left hmean_ge (by positivity : (0 : ℝ) ≤ m)
        linarith
      rw [hS_uniform Bad] at hBad_le
      have hposR : (0 : ℝ) < 2 ^ P₀.randBits := by positivity
      have hcomp :
          ((univ.filter fun r : BitString P₀.randBits ↦
            ∃ π : BitString P₀.proofBits,
              P₀.accepts b (evalLinearCode C.linear z) r π = true).card : ℝ) +
          ((univ.filter fun r : BitString P₀.randBits ↦
            ¬∃ π : BitString P₀.proofBits,
              P₀.accepts b (evalLinearCode C.linear z) r π = true).card : ℝ) =
          (2 ^ P₀.randBits : ℝ) := by
        have hnat := card_filter_add_card_filter_not (s := (univ : Finset (BitString P₀.randBits)))
          fun r ↦ ∃ π : BitString P₀.proofBits,
            P₀.accepts b (evalLinearCode C.linear z) r π = true
        exact_mod_cast (by
          simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin] using hnat)
      have hfail_le :
          ((univ.filter fun r : BitString P₀.randBits ↦
            ¬∃ π : BitString P₀.proofBits,
              P₀.accepts b (evalLinearCode C.linear z) r π = true).card : ℝ) ≤
          ((univ.filter fun ω : Fin m → BitString ((n + n) + (n + n)) ↦ ω ∈ Bad).card : ℝ) := by
        rw [← hcard_blocks (fun ω ↦ ω ∈ Bad)]
        exact_mod_cast Finset.card_le_card fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, haccepts_iff, Bad,
            Set.mem_ofPred_eq, hshift_sum] at hr ⊢
          linarith
      change 1 - δ / 2 ≤ P₀.acceptProb b (evalLinearCode C.linear z)
      rw [AM2HIP.acceptProb_eq, le_div_iff₀ hposR]
      change ((univ.filter fun ω ↦ ω ∈ Bad).card : ℝ) / (2 ^ P₀.randBits : ℝ) ≤ δ / 2 at hBad_le
      rw [div_le_iff₀ hposR] at hBad_le
      linarith
    · intro hnmem
      have hip : ip2 (fstBits z) (sndBits z) ≠ b := by
        simpa [mem_langIP, z, fstBits_append, sndBits_append] using hnmem
      have hmean_le : ∑ p, (μ_pair p).toReal * sc p ≤ 3 * μ_g + 1 / 2 - 3 * ε / 2 :=
        hmean_bounds.2 hip
      let Bad : Set (Fin m → BitString ((n + n) + (n + n))) :=
        {ω | (m : ℝ) * (3 * μ_g + 1 / 2) ≤ ∑ i : Fin m, sc (ω i)}
      have hhoeff := PMF.pi_sum_ge_mean_add (fun _ : Fin m ↦ μ_pair) (fun _ p ↦ sc p)
        (bound := 4) (ε := (m : ℝ) * (3 * ε / 2)) (by norm_num) hsc_mem (by positivity)
      rw [Fintype.card_fin] at hhoeff
      have hBad_le : (S_pmf.toOuterMeasure Bad).toReal ≤ δ / 2 := by
        refine (PMF.toOuterMeasure_toReal_mono S_pmf fun ω hω ↦ ?_).trans (hhoeff.trans hexp_le)
        simp only [Bad, Set.mem_ofPred_eq] at hω ⊢
        have hsum_mean : (∑ _i : Fin m, ∑ p, (μ_pair p).toReal * sc p) ≤
            (m : ℝ) * (3 * μ_g + 1 / 2 - 3 * ε / 2) := by
          simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
            mul_le_mul_of_nonneg_left hmean_le (by positivity : (0 : ℝ) ≤ m)
        linarith
      rw [hS_uniform Bad] at hBad_le
      have hacc_eq :
          (univ.filter fun r : BitString P₀.randBits ↦
            ∃ π : BitString P₀.proofBits,
              P₀.accepts b (evalLinearCode C.linear z) r π = true).card =
          (univ.filter fun ω : Fin m → BitString ((n + n) + (n + n)) ↦ ω ∈ Bad).card := by
        rw [← hcard_blocks (fun ω ↦ ω ∈ Bad)]
        congr 1
        refine Finset.filter_congr fun r _ ↦ ?_
        rw [haccepts_iff]
        simp only [Bad, Set.mem_ofPred_eq, hshift_sum]
        constructor <;> intro h <;> linarith
      change P₀.acceptProb b (evalLinearCode C.linear z) ≤ δ / 2
      rw [AM2HIP.acceptProb_eq, hacc_eq]
      exact hBad_le
  -- Apply Newman's randomness reduction with `ε_newman = δ / 2`, `δ_newman = δ / 2`.
  let r : ℕ := Nat.clog 2 ⌈((2 * n + 2 : ℕ) : ℝ) / (δ ^ 2 / 2)⌉₊
  have hr : (Fintype.card (Bool × (BitString n × BitString n)) : ℝ) *
      Real.exp (-2 * (δ / 2) ^ 2 * (2 ^ r : ℝ)) < 1 := by
    have hcard : (Fintype.card (Bool × (BitString n × BitString n)) : ℝ) =
        (2 ^ (2 * n + 1) : ℝ) := by
      simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      ring
    rw [hcard]
    refine two_pow_mul_exp_lt_one (half_pos hδ0) ?_
    have hrew : ((2 * n + 1 + 1 : ℕ) : ℝ) / (2 * (δ / 2) ^ 2) =
        ((2 * n + 2 : ℕ) : ℝ) / (δ ^ 2 / 2) := by
      congr 1; ring
    rw [hrew]
    exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two _)
  obtain ⟨Q, hQr, hQp, hQq, hQdec⟩ := P₀.newman_reduce (half_pos hδ0).le hP₀ hr
  refine ⟨Q, le_of_eq hQr, ?_, ?_, ?_⟩
  · have hP₀p : P₀.proofBits = m * (3 * (1 + k_idx)) := rfl
    rw [hQp, hP₀p]
    have hk_le : k_idx ≤ Nat.clog 2 C.size := Nat.clog_mono_right 2 hlen_le
    have h1 : 1 + k_idx ≤ Nat.clog 2 C.size + 1 := by omega
    exact Nat.mul_le_mul_left m (Nat.mul_le_mul_left 3 h1)
  · exact le_of_eq hQq
  · simpa [add_halves] using hQdec

/-- **Lemma 5 (`AM[2]-HIP` for `L_IP` at standard error `1 / 3`)**: if a size-`S` circuit
`C = DNF ∘ T` computes `IP₂` on a `5 / 6 + ε` fraction of inputs, then `L_IP` admits an
`AM[2]-HIP` with oracle access to `T(x, y)` deciding `L_IP` with error `1 / 3`, randomness
`≤ Nat.clog 2 (C.size + 2) + 6` (`O(log S)`), proof length
`≤ (⌈7 / ε²⌉₊ + 1) * (3 * (Nat.clog 2 C.size + 1))`, and query complexity
`≤ (⌈7 / ε²⌉₊ + 1) * (3 * Nat.clog 2 ⌈(C.size : ℝ) / (ε / 2)⌉₊)`. -/
theorem lemma5_am2hip_langIP {n n' : ℕ} (C : DNFCompLinear (n + n) n')
    {ε : ℝ} (hε : 0 < ε) (happrox : C.ApproximatesIP2 (5 / 6 + ε)) :
    ∃ P : AM2HIP Bool n',
      P.randBits ≤ Nat.clog 2 (C.size + 2) + 6 ∧
      P.proofBits ≤ (⌈(7 : ℝ) / ε ^ 2⌉₊ + 1) * (3 * (Nat.clog 2 C.size + 1)) ∧
      P.queryCount ≤
        (⌈(7 : ℝ) / ε ^ 2⌉₊ + 1) * (3 * Nat.clog 2 ⌈(C.size : ℝ) / (ε / 2)⌉₊) ∧
      P.Decides (fun p : BitString n × BitString n ↦
        evalLinearCode C.linear (Fin.append p.1 p.2)) (langIP n) := by
  obtain ⟨P, hr, hp, hq, hdec⟩ := lemma5_am2hip_langIP_with_error C hε
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1 / 2) happrox
  have hn_le : n ≤ C.size + 1 := le_size_add_one_of_approximatesIP2 C hε happrox
  have hr_bound : P.randBits ≤ Nat.clog 2 (C.size + 2) + 6 := by
    have hceil : ⌈((2 * n + 2 : ℕ) : ℝ) / ((1 / 3 : ℝ) ^ 2 / 2)⌉₊ ≤ 64 * (C.size + 2) := by
      refine Nat.ceil_le.mpr ?_
      have hnR : (n : ℝ) ≤ C.size + 1 := by exact_mod_cast hn_le
      have hdiv : ((2 * n + 2 : ℕ) : ℝ) / ((1 / 3 : ℝ) ^ 2 / 2) = 18 * (2 * (n : ℝ) + 2) := by
        push_cast; ring
      rw [hdiv]
      push_cast
      linarith
    have hclog_mul : Nat.clog 2 (64 * (C.size + 2)) ≤ Nat.clog 2 (C.size + 2) + 6 := by
      rw [Nat.clog_le_iff_le_pow one_lt_two, pow_add]
      have := Nat.le_pow_clog one_lt_two (C.size + 2)
      nlinarith
    exact hr.trans ((Nat.clog_mono_right 2 hceil).trans hclog_mul)
  have hlog6 : (32 / 9 : ℝ) * Real.log (2 / (1 / 3 : ℝ)) ≤ 7 := by
    have h6 : (2 : ℝ) / (1 / 3 : ℝ) = 6 := by norm_num
    rw [h6]
    have hle : Real.log 6 ≤ 63 / 32 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 63 / 32 by norm_num) 5
      have hnum : (6 : ℝ) ≤ ∑ i ∈ Finset.range 5, (63 / 32 : ℝ) ^ i / i.factorial := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    linarith
  have hm_le : ⌈(32 / 9 : ℝ) * Real.log (2 / (1 / 3 : ℝ)) / ε ^ 2⌉₊ ≤ ⌈(7 : ℝ) / ε ^ 2⌉₊ :=
    Nat.ceil_mono (by gcongr)
  exact ⟨P, hr_bound, hp.trans (by gcongr), hq.trans (by gcongr), hdec⟩

/-! ### Fixing the Explicit Statement and Corollary 6 -/

/-- Specialize an `AM2HIP Bool n'` to a fixed target bit `b : Bool` as an `AM2HIP Unit n'`. -/
@[expose] def AM2HIP.fixStmt {n' : ℕ} (P : AM2HIP Bool n') (b : Bool) : AM2HIP Unit n' where
  randBits := P.randBits
  proofBits := P.proofBits
  queryCount := P.queryCount
  queries _ r π t := P.queries b r π t
  decide _ r π ans := P.decide b r π ans

theorem AM2HIP.fixStmt_acceptProb {n' : ℕ} (P : AM2HIP Bool n') (b : Bool) (o : BitString n') :
    (P.fixStmt b).acceptProb () o = P.acceptProb b o :=
  rfl

/-- **Corollary 6, Part 1 (`AM[2]-DS` for `IP₂`)**: under the hypothesis of Lemma 5, for either
target bit `b : Bool`, the language `{z ∈ {0,1}^{2n} | IP₂(fst z, snd z) = b}` admits an
`AM[2]-DS` protocol with randomness `≤ Nat.clog 2 (C.size + 2) + 6`, proof length
`≤ (⌈7 / ε²⌉₊ + 1) * (3 * (Nat.clog 2 C.size + 1))`, and space complexity
`≤ (⌈7 / ε²⌉₊ + 1) * (3 * Nat.clog 2 ⌈(C.size : ℝ) / (ε / 2)⌉₊)`. -/
theorem corollary6_am2ds_langIP {n n' : ℕ} (C : DNFCompLinear (n + n) n')
    {ε : ℝ} (hε : 0 < ε) (happrox : C.ApproximatesIP2 (5 / 6 + ε)) (b : Bool) :
    ∃ P : AMDS (Fin (n + n) × Bool),
      P.IsAMk 2 ∧
      P.randBits ≤ Nat.clog 2 (C.size + 2) + 6 ∧
      P.proofBits ≤ (⌈(7 : ℝ) / ε ^ 2⌉₊ + 1) * (3 * (Nat.clog 2 C.size + 1)) ∧
      P.spaceBits ≤
        (⌈(7 : ℝ) / ε ^ 2⌉₊ + 1) * (3 * Nat.clog 2 ⌈(C.size : ℝ) / (ε / 2)⌉₊) ∧
      P.DecidesBits {z : BitString (n + n) | ip2 (fstBits z) (sndBits z) = b} := by
  obtain ⟨H, hr, hp, hq, hdec⟩ := lemma5_am2hip_langIP C hε happrox
  let H' : AM2HIP Unit n' := H.fixStmt b
  refine ⟨H'.toAM2DS C.linear, H'.toAM2DS_isAM2 C.linear,
    by rw [H'.toAM2DS_randBits]; exact hr,
    by rw [H'.toAM2DS_proofBits]; exact hp,
    by rw [H'.toAM2DS_spaceBits]; exact hq, ?_⟩
  refine H'.toAM2DS_decidesWithError C.linear (δ := 1 / 3) fun u z ↦ ?_
  cases u
  have h := hdec b (fstBits z, sndBits z)
  dsimp only at h
  rw [append_fstBits_sndBits] at h
  simpa [H', AM2HIP.fixStmt_acceptProb, mem_langIP] using h

/-- **Corollary 6, Part 2 (`AM[2]-CC` for `IP₂`)**: under the hypothesis of Lemma 5, for either
target bit `b : Bool`, the two-party language `{(x, y) | IP₂(x, y) = b}` admits an `AM[2]-CC`
protocol with randomness `≤ Nat.clog 2 (C.size + 2) + 6` and communication
`≤ (⌈7 / ε²⌉₊ + 1) * (3 * (Nat.clog 2 C.size + 1) + 6 * Nat.clog 2 ⌈(C.size : ℝ) / (ε / 2)⌉₊)`.
-/
theorem corollary6_am2cc_langIP {n n' : ℕ} (C : DNFCompLinear (n + n) n')
    {ε : ℝ} (hε : 0 < ε) (happrox : C.ApproximatesIP2 (5 / 6 + ε)) (b : Bool) :
    ∃ P : AM2CC (BitString n) (BitString n),
      P.randBits ≤ Nat.clog 2 (C.size + 2) + 6 ∧
      P.commBits ≤
        (⌈(7 : ℝ) / ε ^ 2⌉₊ + 1) *
          (3 * (Nat.clog 2 C.size + 1) + 6 * Nat.clog 2 ⌈(C.size : ℝ) / (ε / 2)⌉₊) ∧
      P.Decides {p : BitString n × BitString n | ip2 p.1 p.2 = b} := by
  obtain ⟨H, hr, hp, hq, hdec⟩ := lemma5_am2hip_langIP C hε happrox
  let H' : AM2HIP Unit n' := H.fixStmt b
  refine ⟨H'.toAM2CC C.linear, by rw [H'.toAM2CC_randBits]; exact hr, ?_, ?_⟩
  · rw [H'.toAM2CC_commBits]
    change H.proofBits + 2 * H.queryCount ≤ _
    linarith
  · refine H'.toAM2CC_decidesWithError C.linear fun u p ↦ ?_
    cases u
    simpa [H', AM2HIP.fixStmt_acceptProb, mem_langIP] using hdec b p

/-! ### Padding Lemma for `AM[2]-HIP` of `L_IP` -/

/-- Zero-pad an `m`-bit string to an `M`-bit string when `m ≤ M`. -/
@[expose] def padBitString {m M : ℕ} (_h : m ≤ M) (x : BitString m) : BitString M :=
  fun i ↦ if hi : i.val < m then x ⟨i.val, hi⟩ else false

/-- Linear zero-padding map `GF(2)^m → GF(2)^M` for `m ≤ M`. -/
@[expose] def padLinearMap {m M : ℕ} (_h : m ≤ M) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2) where
  toFun v i := if hi : i.val < m then v ⟨i.val, hi⟩ else 0
  map_add' u v := by
    funext i
    by_cases hi : i.val < m <;> simp [hi]
  map_smul' c v := by
    funext i
    by_cases hi : i.val < m <;> simp [hi]

/-- Linear zero-padding map on pairs `GF(2)^{m + m} → GF(2)^{M + M}` for `m ≤ M`. -/
@[expose] def padPairLinearMap {m M : ℕ} (h : m ≤ M) :
    (Fin (m + m) → ZMod 2) →ₗ[ZMod 2] (Fin (M + M) → ZMod 2) where
  toFun v :=
    Fin.append (padLinearMap h (fun i ↦ v (Fin.castAdd m i)))
      (padLinearMap h (fun i ↦ v (Fin.natAdd m i)))
  map_add' u v := by
    have h1 : (fun i : Fin m ↦ (u + v) (Fin.castAdd m i)) =
        (fun i ↦ u (Fin.castAdd m i)) + (fun i ↦ v (Fin.castAdd m i)) := rfl
    have h2 : (fun i : Fin m ↦ (u + v) (Fin.natAdd m i)) =
        (fun i ↦ u (Fin.natAdd m i)) + (fun i ↦ v (Fin.natAdd m i)) := rfl
    rw [h1, h2, map_add, map_add]
    funext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simp only [Fin.append_left, Pi.add_apply]
    · simp only [Fin.append_right, Pi.add_apply]
  map_smul' c v := by
    have h1 : (fun i : Fin m ↦ (c • v) (Fin.castAdd m i)) =
        c • (fun i ↦ v (Fin.castAdd m i)) := rfl
    have h2 : (fun i : Fin m ↦ (c • v) (Fin.natAdd m i)) =
        c • (fun i ↦ v (Fin.natAdd m i)) := rfl
    rw [h1, h2, map_smul, map_smul]
    funext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simp only [Fin.append_left, Pi.smul_apply, RingHom.id_apply]
    · simp only [Fin.append_right, Pi.smul_apply, RingHom.id_apply]

theorem ip2_padBitString {m M : ℕ} (h : m ≤ M) (x y : BitString m) :
    ip2 (padBitString h x) (padBitString h y) = ip2 x y := by
  simp only [ip2_eq, dotProduct, padBitString]
  have hsplit : (∑ i : Fin M,
      (if hi : i.val < m then x ⟨i.val, hi⟩ else false) *
      (if hi : i.val < m then y ⟨i.val, hi⟩ else false)) =
      ∑ i ∈ univ.filter (fun i : Fin M ↦ i.val < m),
        (if hi : i.val < m then x ⟨i.val, hi⟩ else false) *
        (if hi : i.val < m then y ⟨i.val, hi⟩ else false) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.val < m
    · simp only [hi, ↓reduceIte, ↓reduceDIte]
    · simp only [hi, ↓reduceIte, ↓reduceDIte]
      rfl
  rw [hsplit]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ _ i₂ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
    (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.2 h⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
    (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2])

/-- **Padding Lemma**: any `AM[2]-HIP` for `L_IP` on `M`-bit inputs with linear code `T` yields an
`AM[2]-HIP` with identical parameters for `L_IP` on `m`-bit inputs (`m ≤ M`) using the restricted
linear code `T ∘ padPairLinearMap`. -/
theorem am2hip_langIP_pad {m M n' : ℕ} (h : m ≤ M) (T : LinearCode (M + M) n')
    (P : AM2HIP Bool n') {δ : ℝ}
    (hP : P.DecidesWithError δ (fun p : BitString M × BitString M ↦
      evalLinearCode T (Fin.append p.1 p.2)) (langIP M)) :
    P.DecidesWithError δ (fun p : BitString m × BitString m ↦
      evalLinearCode (T.comp (padPairLinearMap h)) (Fin.append p.1 p.2)) (langIP m) := by
  intro b ⟨x, y⟩
  have hcode : evalLinearCode (T.comp (padPairLinearMap h)) (Fin.append x y) =
      evalLinearCode T (Fin.append (padBitString h x) (padBitString h y)) := by
    funext j
    rw [evalLinearCode_apply, evalLinearCode_apply, LinearMap.comp_apply]
    refine congrArg (fun v ↦ bitEquiv (T v j)) ?_
    funext i
    refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
    · simp only [padPairLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left, padLinearMap,
        toZMod2_apply, padBitString]
      split_ifs with ha
      · rfl
      · simp
    · simp only [padPairLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_right, padLinearMap,
        toZMod2_apply, padBitString]
      split_ifs with ha
      · rfl
      · simp
  dsimp only
  rw [hcode]
  have hmem : (b, (x, y)) ∈ langIP m ↔
      (b, (padBitString h x, padBitString h y)) ∈ langIP M := by
    simp only [mem_langIP, ip2_padBitString]
  have hspec := hP b (padBitString h x, padBitString h y)
  exact ⟨fun hm ↦ hspec.1 (hmem.mp hm), fun hnm ↦ hspec.2 (fun hm ↦ hnm (hmem.mpr hm))⟩

end Papers.lipics_itcs_2022_67
