module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayato Motohashi, "Differentiation
   identities for hypergeometric functions", arXiv:2212.04271 (v1),
   https://arxiv.org/abs/2212.04271, DOI: https://doi.org/10.1016/j.exmath.2022.07.005. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Dougall

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Preliminaries for Hypergeometric Differentiation Identities

This module formalizes the foundational definitions, Pochhammer identities, convergence regimes,
terminating polynomial limits, and parameter-cancellation rules from Sections 1, 2, and 4 of
Hayato Motohashi, *Differentiation identities for hypergeometric functions*, Expo. Math. 40 (2022)
894–909 (`arXiv:2212.04271v1`):

1. **Pochhammer symbols and algebraic shift identities**:
   - Gamma-ratio and finite-product descriptions of the rising Pochhammer symbol `(a)_k`, plus
     bilateral extensions `Hypergeometric.bilateralPochhammer` at positive integers;
   - shift ratios `(a + k)_n / (a)_n = (a + n)_k / (a)_k` and `(a)_{k + m} / (a)_m = (a + m)_k`.
2. **Generalized, Gauss, and Kummer hypergeometric functions**:
   - series expansions for `{}_pF_q`, `{}_2F_1`, and `{}_1F_1`;
   - permutation invariance in upper and lower parameters.
3. **Convergence trichotomy, terminating polynomials, double limits, and cancellation**:
   - entire convergence (`p < q + 1`), non-terminating divergence (`p > q + 1`, `z ≠ 0`), unit-disk
     convergence (`p = q + 1`, `‖z‖ < 1`), and boundary convergence at `z = 1` and `z = -1`;
   - polynomial truncation when an upper parameter lies in `-ℕ`, the iterated limit when a lower
     parameter lies at `-m - ℓ`, and upper-lower parameter cancellation.

## Main declarations

* `Papers.«arxiv-2212.04271».pochhammer_eq_gamma_div_gamma`,
  `Papers.«arxiv-2212.04271».pochhammer_eq_prod_range`,
  `Papers.«arxiv-2212.04271».bilateralPochhammer_eq_gamma_div_gamma_of_nonresonant`,
  `Papers.«arxiv-2212.04271».bilateralPochhammer_pos_nat_eq_factorial_div`,
  `Papers.«arxiv-2212.04271».bilateralPochhammer_pos_nat_eq_gamma_div_gamma`,
  `Papers.«arxiv-2212.04271».bilateralPochhammer_pos_nat_ne_zero`,
  `Papers.«arxiv-2212.04271».pochhammer_shift_mul`,
  `Papers.«arxiv-2212.04271».pochhammer_shift_div`,
  `Papers.«arxiv-2212.04271».pochhammer_add_div`,
  `Papers.«arxiv-2212.04271».descPochhammer_add_sub_one_eq_ascPochhammer`.
* `Papers.«arxiv-2212.04271».generalized_eq_tsum_coeff`,
  `Papers.«arxiv-2212.04271».generalized_two_one_eq`,
  `Papers.«arxiv-2212.04271».generalized_one_one_eq`,
  `Papers.«arxiv-2212.04271».generalized_perm_upper`,
  `Papers.«arxiv-2212.04271».generalized_perm_lower`.
* `Papers.«arxiv-2212.04271».generalized_converges_of_lt`,
  `Papers.«arxiv-2212.04271».generalized_diverges_of_gt`,
  `Papers.«arxiv-2212.04271».generalized_converges_ball`,
  `Papers.«arxiv-2212.04271».generalized_converges_one`,
  `Papers.«arxiv-2212.04271».generalized_converges_neg_one`.
* `Papers.«arxiv-2212.04271».generalized_neg_natCast_eq_sum`,
  `Papers.«arxiv-2212.04271».generalized_neg_natCast_coeff_eq_zero_of_gt`,
  `Papers.«arxiv-2212.04271».tendsto_generalized_upper_neg_natCast`,
  `Papers.«arxiv-2212.04271».tendsto_terminatingGeneralized_lower_neg_natCast`,
  `Papers.«arxiv-2212.04271».generalized_double_limit_inter`,
  `Papers.«arxiv-2212.04271».generalized_cancel_nonresonant`,
  `Papers.«arxiv-2212.04271».generalized_cancel_terminating`.

## Source correspondence

* `draft_arXiv.tex` (`arXiv:2212.04271v1`):
  - `\eqref{2F1def}`, line 172: `Papers.«arxiv-2212.04271».generalized_two_one_eq`,
    `Papers.«arxiv-2212.04271».generalized_one_one_eq`.
  - `\eqref{Pdef}`: `Papers.«arxiv-2212.04271».pochhammer_eq_gamma_div_gamma`,
    `Papers.«arxiv-2212.04271».pochhammer_eq_prod_range`,
    `Papers.«arxiv-2212.04271».bilateralPochhammer_eq_gamma_div_gamma_of_nonresonant`,
    `Papers.«arxiv-2212.04271».bilateralPochhammer_pos_nat_eq_gamma_div_gamma`.
  - `\eqref{pFqdef}`, `\eqref{ckdef}`, lines 179–181:
    `Papers.«arxiv-2212.04271».generalized_eq_tsum_coeff`,
    `Papers.«arxiv-2212.04271».generalized_perm_upper`,
    `Papers.«arxiv-2212.04271».generalized_perm_lower`.
  - Section 2 convergence criteria (lines 183–191):
    `Papers.«arxiv-2212.04271».generalized_converges_of_lt`,
    `Papers.«arxiv-2212.04271».generalized_diverges_of_gt`,
    `Papers.«arxiv-2212.04271».generalized_converges_ball`,
    `Papers.«arxiv-2212.04271».generalized_converges_one`,
    `Papers.«arxiv-2212.04271».generalized_converges_neg_one`.
  - `\eqref{negative}`, `\eqref{inter}`, line 196:
    `Papers.«arxiv-2212.04271».generalized_neg_natCast_eq_sum`,
    `Papers.«arxiv-2212.04271».generalized_neg_natCast_coeff_eq_zero_of_gt`,
    `Papers.«arxiv-2212.04271».tendsto_generalized_upper_neg_natCast`,
    `Papers.«arxiv-2212.04271».tendsto_terminatingGeneralized_lower_neg_natCast`,
    `Papers.«arxiv-2212.04271».generalized_double_limit_inter`.
  - `\eqref{cancel}`: `Papers.«arxiv-2212.04271».generalized_cancel_nonresonant`,
    `Papers.«arxiv-2212.04271».generalized_cancel_terminating`.
  - `\eqref{id1}`, `\eqref{id2}`: `Papers.«arxiv-2212.04271».pochhammer_shift_mul`,
    `Papers.«arxiv-2212.04271».pochhammer_shift_div`,
    `Papers.«arxiv-2212.04271».pochhammer_add_div`.

-/

public section

noncomputable section

namespace Papers.arxiv_2212_04271

open Hypergeometric
open Filter Finset Polynomial
open scoped Asymptotics Nat Topology

/-! ### 1. Pochhammer Symbols and Algebraic Shift Identities -/

/-- For `a ∉ ℤ_{≤ 0}` and `k : ℕ`, the rising Pochhammer symbol `(a)_k` equals
`Complex.Gamma (a + k) / Complex.Gamma a`. -/
theorem pochhammer_eq_gamma_div_gamma {a : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) (k : ℕ) :
    (ascPochhammer ℂ k).eval a = Complex.Gamma (a + k) / Complex.Gamma a :=
  (Complex.Gamma_add_nat_div_Gamma_eq a ha).symm

/-- Product representation `(a)_k = ∏ j ∈ range k, (a + j)` of the rising Pochhammer symbol. -/
theorem pochhammer_eq_prod_range {R : Type*} [CommSemiring R] (a : R) (k : ℕ) :
    (ascPochhammer R k).eval a = ∏ j ∈ range k, (a + j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

/-- For `a ∉ ℤ` and `k : ℤ`, `bilateralPochhammer a k = Complex.Gamma (a + k) / Complex.Gamma a`. -/
theorem bilateralPochhammer_eq_gamma_div_gamma_of_nonresonant {a : ℂ} (ha : ∀ m : ℤ, a + m ≠ 0)
    (k : ℤ) :
    bilateralPochhammer a k = Complex.Gamma (a + k) / Complex.Gamma a :=
  bilateralPochhammer_eq_Gamma_div_Gamma ha k

private lemma ascPochhammer_one_sub_nat_eq (c m : ℕ) (hm : m < c) :
    (ascPochhammer ℂ m).eval (1 - (c : ℂ)) * (((c - 1 - m)! : ℂ)) =
      (-1 : ℂ) ^ m * ((c - 1)! : ℂ) := by
  induction m with
  | zero =>
    have hsub : c - 1 - 0 = c - 1 := by omega
    simp [hsub]
  | succ m ih =>
    have hm' : m < c := by omega
    have hcm : (c - 1 - m : ℕ) = (c - 1 - (m + 1)) + 1 := by omega
    have hfac : ((c - 1 - m)! : ℂ) = ((c - 1 - m : ℕ) : ℂ) * ((c - 1 - (m + 1))! : ℂ) := by
      have hnat_fac : (c - 1 - m)! = (c - 1 - m) * (c - 1 - (m + 1))! := by
        conv_lhs => rw [hcm, Nat.factorial_succ]
        rw [← hcm]
      exact_mod_cast hnat_fac
    have hstep : (1 - (c : ℂ) + (m : ℂ)) = -((c - 1 - m : ℕ) : ℂ) := by
      have hnat : c - 1 - m + m + 1 = c := by omega
      have hc_eq : (c : ℂ) = ((c - 1 - m : ℕ) : ℂ) + (m : ℂ) + 1 := by exact_mod_cast hnat.symm
      rw [hc_eq]; ring
    have ih' := ih hm'
    rw [ascPochhammer_succ_eval, hstep, pow_succ]
    calc ((ascPochhammer ℂ m).eval (1 - (c : ℂ)) * -((c - 1 - m : ℕ) : ℂ)) *
          ((c - 1 - (m + 1))! : ℂ)
        = -((ascPochhammer ℂ m).eval (1 - (c : ℂ)) * ((c - 1 - m)! : ℂ)) := by
            rw [hfac]; ring
      _ = -((-1 : ℂ) ^ m * ((c - 1)! : ℂ)) := by rw [ih']
      _ = (-1 : ℂ) ^ m * (-1 : ℂ) * ((c - 1)! : ℂ) := by ring

private lemma ascPochhammer_pos_nat_eq (c k : ℕ) (hc : 1 ≤ c) :
    (ascPochhammer ℂ k).eval (c : ℂ) * ((c - 1)! : ℂ) = ((c + k - 1)! : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : c + (k + 1) - 1 = (c + k - 1) + 1 := by omega
    have hfac : ((c + (k + 1) - 1)! : ℂ) = ((c + k : ℕ) : ℂ) * ((c + k - 1)! : ℂ) := by
      rw [hadd, Nat.factorial_succ, show (c + k - 1) + 1 = c + k by omega]
      push_cast; rfl
    rw [ascPochhammer_succ_eval, mul_right_comm, ih, hfac]
    push_cast; ring

/-- Factorial quotient evaluation of `bilateralPochhammer (c : ℂ) k` for positive integers `1 ≤ c`
whenever `1 ≤ (c : ℤ) + k` (including negative `k` such that `c + k ≥ 1`). -/
theorem bilateralPochhammer_pos_nat_eq_factorial_div {c : ℕ} (hc : 1 ≤ c) {k : ℤ}
    (hck : 1 ≤ (c : ℤ) + k) :
    bilateralPochhammer (c : ℂ) k =
      (((((c : ℤ) + k).toNat - 1)! : ℂ) / ((c - 1)! : ℂ)) := by
  have hc1_ne : ((c - 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  cases k with
  | ofNat n =>
    have htoNat : ((c : ℤ) + (n : ℤ)).toNat = c + n := by omega
    rw [Int.ofNat_eq_natCast, bilateralPochhammer_natCast, htoNat, eq_div_iff hc1_ne]
    exact ascPochhammer_pos_nat_eq c n hc
  | negSucc m =>
    have hm : m + 1 < c := by omega
    have htoNat : ((c : ℤ) + Int.negSucc m).toNat = c - (m + 1) := by omega
    have hpoch := ascPochhammer_one_sub_nat_eq c (m + 1) hm
    have hpoch_ne : (ascPochhammer ℂ (m + 1)).eval (1 - (c : ℂ)) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hpoch
      have hrhs : (-1 : ℂ) ^ (m + 1) * ((c - 1)! : ℂ) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num)) hc1_ne
      exact hrhs hpoch.symm
    rw [bilateralPochhammer_negSucc, htoNat, show c - (m + 1) - 1 = c - 1 - (m + 1) by omega,
      div_eq_div_iff hpoch_ne hc1_ne]
    calc (-1 : ℂ) ^ (m + 1) * ((c - 1)! : ℂ)
        = (ascPochhammer ℂ (m + 1)).eval (1 - (c : ℂ)) * ((c - 1 - (m + 1))! : ℂ) := hpoch.symm
      _ = ((c - 1 - (m + 1))! : ℂ) * (ascPochhammer ℂ (m + 1)).eval (1 - (c : ℂ)) := by ring

/-- Nonvanishing of `bilateralPochhammer (c : ℂ) k` when `1 ≤ c` and `1 ≤ (c : ℤ) + k`. -/
theorem bilateralPochhammer_pos_nat_ne_zero {c : ℕ} (hc : 1 ≤ c) {k : ℤ}
    (hck : 1 ≤ (c : ℤ) + k) :
    bilateralPochhammer (c : ℂ) k ≠ 0 := by
  rw [bilateralPochhammer_pos_nat_eq_factorial_div hc hck]
  exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- Gamma ratio form of `bilateralPochhammer (c : ℂ) k` when `1 ≤ c` and `1 ≤ (c : ℤ) + k`. -/
theorem bilateralPochhammer_pos_nat_eq_gamma_div_gamma {c : ℕ} (hc : 1 ≤ c) {k : ℤ}
    (hck : 1 ≤ (c : ℤ) + k) :
    bilateralPochhammer (c : ℂ) k = Complex.Gamma ((c : ℂ) + k) / Complex.Gamma (c : ℂ) := by
  have hc_pos : ((c - 1) + 1 : ℕ) = c := Nat.sub_add_cancel hc
  have hck_pos : ((((c : ℤ) + k).toNat - 1) + 1 : ℕ) = ((c : ℤ) + k).toNat := by omega
  have hGc : Complex.Gamma (c : ℂ) = ((c - 1)! : ℂ) := by
    conv_lhs => rw [← hc_pos, Nat.cast_succ, Complex.Gamma_nat_eq_factorial]
  have hGck : Complex.Gamma ((c : ℂ) + k) = ((((c : ℤ) + k).toNat - 1)! : ℂ) := by
    have hcast : (c : ℂ) + (k : ℂ) = (((((c : ℤ) + k).toNat - 1 : ℕ) : ℂ) + 1) := by
      have h1 : (c : ℤ) + k = (((((c : ℤ) + k).toNat - 1 : ℕ) : ℤ) + 1) := by omega
      exact_mod_cast h1
    rw [hcast, Complex.Gamma_nat_eq_factorial]
  rw [bilateralPochhammer_pos_nat_eq_factorial_div hc hck, hGc, hGck]

/-- Pole-free cross-multiplied Pochhammer shift identity `(a + k)_n * (a)_k = (a + n)_k * (a)_n`. -/
theorem pochhammer_shift_mul {R : Type*} [CommSemiring R] (a : R) (k n : ℕ) :
    (ascPochhammer R n).eval (a + k) * (ascPochhammer R k).eval a =
      (ascPochhammer R k).eval (a + n) * (ascPochhammer R n).eval a := by
  rw [mul_comm _ ((ascPochhammer R k).eval a), ← ascPochhammer_eval_add k n a, Nat.add_comm k n,
    ascPochhammer_eval_add n k a, mul_comm ((ascPochhammer R n).eval a)]

/-- Quotient Pochhammer shift identity `(a + k)_n / (a)_n = (a + n)_k / (a)_k`. -/
theorem pochhammer_shift_div {K : Type*} [Field K] (a : K) (k n : ℕ)
    (han : (ascPochhammer K n).eval a ≠ 0) (hak : (ascPochhammer K k).eval a ≠ 0) :
    (ascPochhammer K n).eval (a + k) / (ascPochhammer K n).eval a =
      (ascPochhammer K k).eval (a + n) / (ascPochhammer K k).eval a := by
  rw [div_eq_div_iff han hak, pochhammer_shift_mul]

/-- Shifted Pochhammer quotient `(a)_{k + m} / (a)_m = (a + m)_k`. -/
theorem pochhammer_add_div {K : Type*} [Field K] (a : K) (k m : ℕ)
    (ham : (ascPochhammer K m).eval a ≠ 0) :
    (ascPochhammer K (k + m)).eval a / (ascPochhammer K m).eval a =
      (ascPochhammer K k).eval (a + m) := by
  rw [Nat.add_comm k m, ascPochhammer_eval_add m k a, mul_div_cancel_left₀ _ ham]

/-- Equivalence between falling Pochhammer at `x + n - 1` and rising Pochhammer at `x`. -/
theorem descPochhammer_add_sub_one_eq_ascPochhammer {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (descPochhammer R n).eval (x + (n : R) - 1) = (ascPochhammer R n).eval x := by
  rw [descPochhammer_eval_eq_ascPochhammer]
  congr 2; ring

/-! ### 2. Generalized, Gauss, and Kummer Hypergeometric Functions -/

/-- Series expansion `{}_pF_q(a; b; z) = ∑' k, c_k z^k` where `c_k = generalizedCoeff a b 1 k`. -/
theorem generalized_eq_tsum_coeff {K : Type*} [Field K] [TopologicalSpace K] {p q : ℕ}
    (a : Fin p → K) (b : Fin q → K) (z : K) :
    generalized a b z = ∑' k : ℕ, generalizedCoeff a b 1 k * z ^ k := by
  rw [generalized_def]
  exact tsum_congr fun k ↦ generalizedCoeff_eq_mul_pow a b z k

/-- Bridge between `generalized ![a, b] ![c] z` and Mathlib's `ordinaryHypergeometric a b c z`. -/
theorem generalized_two_one_eq (a b c z : ℂ) :
    generalized ![a, b] ![c] z = ordinaryHypergeometric a b c z :=
  generalized_two_one_eq_ordinaryHypergeometric a b c z

/-- Bridge between `generalized ![a] ![c] z` and `Complex.kummerM a c z`. -/
theorem generalized_one_one_eq (a c z : ℂ) :
    generalized ![a] ![c] z = Complex.kummerM a c z :=
  generalized_one_one_eq_kummerM a c z

/-- Permutation invariance of `Hypergeometric.generalized` in the upper parameters. -/
theorem generalized_perm_upper {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (z : ℂ)
    (σ : Equiv.Perm (Fin p)) :
    generalized (a ∘ σ) b z = generalized a b z :=
  generalized_comp_perm_upper a b z σ

/-- Permutation invariance of `Hypergeometric.generalized` in the lower parameters. -/
theorem generalized_perm_lower {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (z : ℂ)
    (τ : Equiv.Perm (Fin q)) :
    generalized a (b ∘ τ) z = generalized a b z :=
  generalized_comp_perm_lower a b z τ

/-! ### 3. Convergence Regimes, Terminating Series, Double Limits, and Cancellation -/

/-- When `p < q + 1` and `NonResonantLower b`, `{}_pF_q(a; b; z)` converges for all `z : ℂ`. -/
theorem generalized_converges_of_lt {p q : ℕ} (hpq : p < q + 1) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b) (z : ℂ) :
    HasSum (fun k : ℕ ↦ generalizedCoeff a b 1 k * z ^ k) (generalized a b z) :=
  hasSum_generalized_of_lt hpq a hb z

/-- When `p > q + 1`, no upper parameter lies in `-ℕ`, `NonResonantLower b`, and `z ≠ 0`, the
generalized hypergeometric series diverges. -/
theorem generalized_diverges_of_gt {p q : ℕ} (hpq : q + 1 < p) {a : Fin p → ℂ}
    (ha : ∀ i : Fin p, ∀ m : ℕ, a i ≠ -(m : ℂ)) {b : Fin q → ℂ} (hb : NonResonantLower b)
    {z : ℂ} (hz : z ≠ 0) :
    ¬ Summable (generalizedCoeff a b z) :=
  not_summable_generalizedCoeff_of_gt hpq ha hb hz

/-- When `p = q + 1` and `NonResonantLower b`, `{}_pF_q(a; b; z)` converges for `‖z‖ < 1`. -/
theorem generalized_converges_ball {p q : ℕ} (hpq : p = q + 1) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ generalizedCoeff a b 1 k * z ^ k) (generalized a b z) :=
  hasSum_generalized_of_norm_lt_one hpq.le a hb hz

/-- When `p = q + 1`, `NonResonantLower b`, and `0 < (∑ j, b j - ∑ i, a i).re`, `{}_pF_q(a; b; 1)`
converges absolutely. -/
theorem generalized_converges_one {p q : ℕ} (hpq : p = q + 1) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b)
    (hre : 0 < ((∑ j : Fin q, b j) - ∑ i : Fin p, a i).re) :
    Summable (fun k : ℕ ↦ ‖generalizedCoeff a b 1 k‖) ∧
      HasSum (generalizedCoeff a b 1) (generalized a b 1) := by
  have hs := summable_norm_generalizedCoeff_one hpq a hb hre
  exact ⟨hs, hs.of_norm.hasSum⟩

/-- When `p = q + 1`, `NonResonantLower b`, and `0 < (∑ j, b j - ∑ i, a i).re + 1`, the partial
sums of `{}_pF_q(a; b; -1)` converge in `ℂ`. -/
theorem generalized_converges_neg_one {p q : ℕ} (hpq : p = q + 1) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b)
    (hre : 0 < ((∑ j : Fin q, b j) - ∑ i : Fin p, a i).re + 1) :
    ∃ L : ℂ, Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, generalizedCoeff a b (-1) k) atTop (𝓝 L) :=
  tendsto_sum_range_generalizedCoeff_neg_one hpq a hb hre

/-- Vanishing of `generalizedCoeff` past the truncation bound `m` when the first upper parameter
is `-(m : ℂ)`. -/
theorem generalized_neg_natCast_coeff_eq_zero_of_gt {p q : ℕ} (m : ℕ) (aRest : Fin p → ℂ)
    (b : Fin q → ℂ) (z : ℂ) {k : ℕ} (hk : m < k) :
    generalizedCoeff (Fin.cons (-(m : ℂ)) aRest) b z k = 0 :=
  generalizedCoeff_neg_natCast_eq_zero_of_lt b z (i₀ := 0) (by simp) hk

/-- When the first upper parameter is `-(m : ℂ)`, `{}_pF_q(-m, â; b; z)` reduces to the finite
polynomial `∑ k ∈ range (m + 1), generalizedCoeff (Fin.cons (-m) â) b z k`. -/
theorem generalized_neg_natCast_eq_sum {p q : ℕ} (m : ℕ) (aRest : Fin p → ℂ)
    (b : Fin q → ℂ) (z : ℂ) :
    generalized (Fin.cons (-(m : ℂ)) aRest) b z =
      ∑ k ∈ range (m + 1), generalizedCoeff (Fin.cons (-(m : ℂ)) aRest) b z k := by
  rw [← terminatingGeneralized_eq_generalized b z (i₀ := 0) (m := m) (by simp),
    terminatingGeneralized_def]

private lemma norm_ascPochhammer_le_of_norm_le {x : ℂ} {B : ℝ} (hx : ‖x‖ ≤ B) (k : ℕ) :
    ‖(ascPochhammer ℂ k).eval x‖ ≤ (ascPochhammer ℝ k).eval B := by
  have hB : 0 ≤ B := (norm_nonneg x).trans hx
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have hstep : ‖x + (k : ℂ)‖ ≤ B + (k : ℝ) := by
      calc ‖x + (k : ℂ)‖ ≤ ‖x‖ + ‖(k : ℂ)‖ := norm_add_le _ _
        _ = ‖x‖ + (k : ℝ) := by rw [Complex.norm_natCast]
        _ ≤ B + (k : ℝ) := add_le_add_left hx _
    have hpos : 0 ≤ (ascPochhammer ℝ k).eval B := by
      clear ih hstep
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [ascPochhammer_succ_eval]
        exact mul_nonneg ihm (by linarith [Nat.cast_nonneg (α := ℝ) m])
    exact mul_le_mul ih hstep (norm_nonneg _) hpos

private lemma isEquivalent_norm_add_natCast (c : ℂ) :
    (fun k : ℕ ↦ ‖c + (k : ℂ)‖) ~[atTop] fun k : ℕ ↦ (k : ℝ) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hq : Tendsto (fun k : ℕ ↦ c / (k : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact ((tendsto_const_nhds (x := ‖c‖)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr fun k ↦ by simp
  have hlim : Tendsto (fun k : ℕ ↦ ‖(1 : ℂ) + c / (k : ℂ)‖) atTop (𝓝 1) := by
    simpa only [add_zero, norm_one] using ((tendsto_const_nhds (x := (1 : ℂ))).add hq).norm
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  simp only [Pi.div_apply]
  rw [show (1 : ℂ) + c / (k : ℂ) = (c + k) / k by field_simp [hk_ne]; ring,
    norm_div, Complex.norm_natCast]

private lemma isEquivalent_real_add_natCast (r : ℝ) :
    (fun k : ℕ ↦ r + (k : ℝ)) ~[atTop] fun k : ℕ ↦ (k : ℝ) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hq : Tendsto (fun k : ℕ ↦ r / (k : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := r)).div_atTop tendsto_natCast_atTop_atTop
  have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add hq
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  simp only [Pi.div_apply]; field_simp [hk_ne]; ring

private lemma summable_upper_limit_majorant {p q m : ℕ} (hpq : p ≤ q + 1)
    (aRest : Fin p → ℂ) {b₁ : ℂ} (hb₁ : ∀ k : ℕ, b₁ + k ≠ 0)
    {bRest : Fin q → ℂ} (hbRest : NonResonantLower bRest) {z : ℂ}
    (hz : p < q + 1 ∨ ‖z‖ < 1) :
    Summable fun k : ℕ ↦
      ((ascPochhammer ℝ k).eval ((m : ℝ) + 1) *
          (∏ i : Fin p, (ascPochhammer ℝ k).eval (‖aRest i‖ + 1))) * ‖z‖ ^ k /
        ((k ! : ℝ) * ‖(ascPochhammer ℂ k).eval b₁‖ *
          (∏ j : Fin q, ‖(ascPochhammer ℂ k).eval (bRest j)‖)) := by
  by_cases hz0 : z = 0
  · refine summable_of_ne_finset_zero (s := range 1) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by rw [mem_range, not_lt] at hk; omega
    simp [hz0, zero_pow hk0]
  set bound : ℕ → ℝ := fun k ↦
    ((ascPochhammer ℝ k).eval ((m : ℝ) + 1) *
        (∏ i : Fin p, (ascPochhammer ℝ k).eval (‖aRest i‖ + 1))) * ‖z‖ ^ k /
      ((k ! : ℝ) * ‖(ascPochhammer ℂ k).eval b₁‖ *
        (∏ j : Fin q, ‖(ascPochhammer ℂ k).eval (bRest j)‖))
  have h1 : ∀ k : ℕ, (ascPochhammer ℝ k).eval ((m : ℝ) + 1) ≠ 0 := fun k ↦
    (ascPochhammer_pos k ((m : ℝ) + 1) (by positivity)).ne'
  have h2 : ∀ k : ℕ, (∏ i : Fin p, (ascPochhammer ℝ k).eval (‖aRest i‖ + 1)) ≠ 0 := fun k ↦
    prod_ne_zero_iff.mpr fun i _ ↦ (ascPochhammer_pos k (‖aRest i‖ + 1) (by positivity)).ne'
  have h3 : ∀ k : ℕ, ‖z‖ ^ k ≠ 0 := fun k ↦ pow_ne_zero k (norm_ne_zero_iff.mpr hz0)
  have h4 : ∀ k : ℕ, (k ! : ℝ) ≠ 0 := fun k ↦ Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have h5 : ∀ k : ℕ, ‖(ascPochhammer ℂ k).eval b₁‖ ≠ 0 := fun k ↦ by
    rw [norm_ne_zero_iff, Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, _, hj⟩
    exact hb₁ j (by linear_combination hj)
  have h6 : ∀ k : ℕ, (∏ j : Fin q, ‖(ascPochhammer ℂ k).eval (bRest j)‖) ≠ 0 := fun k ↦
    prod_ne_zero_iff.mpr fun j _ ↦ by
      rw [norm_ne_zero_iff, Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨r, _, hr⟩
      exact hbRest j r (by linear_combination hr)
  have hne : ∀ k : ℕ, bound k ≠ 0 := fun k ↦
    div_ne_zero (mul_ne_zero (mul_ne_zero (h1 k) (h2 k)) (h3 k))
      (mul_ne_zero (mul_ne_zero (h4 k) (h5 k)) (h6 k))
  have hnonneg : ∀ k : ℕ, 0 ≤ bound k := fun k ↦ by
    dsimp only [bound]
    refine div_nonneg (mul_nonneg (mul_nonneg
      (ascPochhammer_pos k ((m : ℝ) + 1) (by positivity)).le
      (prod_nonneg fun i _ ↦ (ascPochhammer_pos k _ (by positivity)).le))
      (pow_nonneg (norm_nonneg z) k))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
        (prod_nonneg fun _ _ ↦ norm_nonneg _))
  have hratio_eq : ∀ k : ℕ, ‖bound (k + 1)‖ / ‖bound k‖ =
      (((m : ℝ) + 1 + k) * (∏ i : Fin p, (‖aRest i‖ + 1 + k)) * ‖z‖) /
        (((k : ℝ) + 1) * ‖b₁ + k‖ * (∏ j : Fin q, ‖bRest j + k‖)) := fun k ↦ by
    rw [Real.norm_of_nonneg (hnonneg (k + 1)), Real.norm_of_nonneg (hnonneg k)]
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hb1_ne : ‖b₁ + k‖ ≠ 0 := norm_ne_zero_iff.mpr (hb₁ k)
    have hbr_ne : (∏ j : Fin q, ‖bRest j + k‖) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j _ ↦ norm_ne_zero_iff.mpr (hbRest j k)
    dsimp only [bound]
    simp only [ascPochhammer_succ_eval, norm_mul, prod_mul_distrib, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [h1 k, h2 k, h3 k, h4 k, h5 k, h6 k, hk1_ne, hb1_ne, hbr_ne]
  have hnum_equiv : (fun k : ℕ ↦ ((m : ℝ) + 1 + k) * ∏ i : Fin p, (‖aRest i‖ + 1 + k)) ~[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (p + 1) := by
    have h1 := isEquivalent_real_add_natCast ((m : ℝ) + 1)
    have h2 : (fun k : ℕ ↦ ∏ i : Fin p, (‖aRest i‖ + 1 + k)) ~[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ p := by
      simpa [prod_const, card_fin] using
        Asymptotics.IsEquivalent.finsetProd (s := (univ : Finset (Fin p)))
          fun i _ ↦ isEquivalent_real_add_natCast (‖aRest i‖ + 1)
    exact ((h1.mul h2).congr_left (Eventually.of_forall fun _ ↦ rfl)).congr_right
      (Eventually.of_forall fun k ↦ by simp [Pi.mul_apply, pow_succ'])
  have hden_equiv : (fun k : ℕ ↦ ((k : ℝ) + 1) * ‖b₁ + k‖ * ∏ j : Fin q, ‖bRest j + k‖) ~[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (q + 2) := by
    have h1 : (fun k : ℕ ↦ (k : ℝ) + 1) ~[atTop] fun k : ℕ ↦ (k : ℝ) := by
      simpa [add_comm] using isEquivalent_real_add_natCast 1
    have h2 := isEquivalent_norm_add_natCast b₁
    have h3 : (fun k : ℕ ↦ ∏ j : Fin q, ‖bRest j + k‖) ~[atTop] fun k : ℕ ↦ (k : ℝ) ^ q := by
      simpa [prod_const, card_fin] using
        Asymptotics.IsEquivalent.finsetProd (s := (univ : Finset (Fin q)))
          fun j _ ↦ isEquivalent_norm_add_natCast (bRest j)
    exact (((h1.mul h2).mul h3).congr_left (Eventually.of_forall fun _ ↦ rfl)).congr_right
      (Eventually.of_forall fun k ↦ by simp only [Pi.mul_apply, pow_add, pow_two]; ring)
  by_cases hpq_lt : p < q + 1
  · have hq_lim : Tendsto (fun k : ℕ ↦ ‖bound (k + 1)‖ / ‖bound k‖) atTop (𝓝 0) := by
      have heq := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ ‖z‖)).mul
        (hnum_equiv.div hden_equiv)
      have hrhs0 : Tendsto (fun k : ℕ ↦ ‖z‖ * ((k : ℝ) ^ (p + 1) / (k : ℝ) ^ (q + 2)))
          atTop (𝓝 0) := by
        have hpow0 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (p + 1) / (k : ℝ) ^ (q + 2)) atTop (𝓝 0) := by
          have hinv := (tendsto_pow_atTop (by omega : q + 2 - (p + 1) ≠ 0)).comp
            (tendsto_natCast_atTop_atTop (R := ℝ))
          refine (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hinv |>.congr' ?_
          filter_upwards [eventually_ne_atTop 0] with k hk
          have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
          have hs : (k : ℝ) ^ (q + 2) = (k : ℝ) ^ (p + 1) * (k : ℝ) ^ (q + 2 - (p + 1)) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          dsimp only [Function.comp_apply]; rw [hs]; field_simp [pow_ne_zero (p + 1) hk']
        simpa using (tendsto_const_nhds (x := ‖z‖)).mul hpow0
      have hlhs0 : Tendsto (fun k : ℕ ↦
            (((m : ℝ) + 1 + k) * (∏ i : Fin p, (‖aRest i‖ + 1 + k)) * ‖z‖) /
              (((k : ℝ) + 1) * ‖b₁ + k‖ * (∏ j : Fin q, ‖bRest j + k‖)))
          atTop (𝓝 0) :=
        (heq.symm.tendsto_nhds hrhs0).congr fun k ↦ by simp only [Pi.mul_apply, Pi.div_apply]; ring
      exact hlhs0.congr fun k ↦ (hratio_eq k).symm
    exact summable_of_ratio_test_tendsto_lt_one zero_lt_one (Eventually.of_forall hne) hq_lim
  · have hz_lt : ‖z‖ < 1 := hz.resolve_left hpq_lt
    have hpq_eq : p = q + 1 := by omega
    have hq_lim : Tendsto (fun k : ℕ ↦ ‖bound (k + 1)‖ / ‖bound k‖) atTop (𝓝 ‖z‖) := by
      have heq := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ ‖z‖)).mul
        (hnum_equiv.div hden_equiv)
      have hrhsz : Tendsto (fun k : ℕ ↦ ‖z‖ * ((k : ℝ) ^ (p + 1) / (k : ℝ) ^ (q + 2)))
          atTop (𝓝 ‖z‖) := by
        have hexp : p + 1 = q + 2 := by omega
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ne_atTop 0] with k hk
        have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
        rw [hexp, div_self (pow_ne_zero (q + 2) hk'), mul_one]
      have hlhsz : Tendsto (fun k : ℕ ↦
            (((m : ℝ) + 1 + k) * (∏ i : Fin p, (‖aRest i‖ + 1 + k)) * ‖z‖) /
              (((k : ℝ) + 1) * ‖b₁ + k‖ * (∏ j : Fin q, ‖bRest j + k‖)))
          atTop (𝓝 ‖z‖) :=
        (heq.symm.tendsto_nhds hrhsz).congr fun k ↦ by simp only [Pi.mul_apply, Pi.div_apply]; ring
      exact hlhsz.congr fun k ↦ (hratio_eq k).symm
    exact summable_of_ratio_test_tendsto_lt_one hz_lt (Eventually.of_forall hne) hq_lim

/-- Inner terminating limit: for fixed nonresonant lower parameters `(b₁, bRest)` with
`p ≤ q + 1` (and `p < q + 1` or `‖z‖ < 1`), as `a₁ → -m`, `{}_pF_q(a₁, â; b₁, b̂; z)` converges to
the terminating polynomial sum `∑ k ∈ range (m + 1), c_k(-m, â; b₁, b̂) z^k`. -/
theorem tendsto_generalized_upper_neg_natCast {p q : ℕ} (hpq : p ≤ q + 1) (m : ℕ)
    (aRest : Fin p → ℂ) {b₁ : ℂ} (hb₁ : ∀ k : ℕ, b₁ + k ≠ 0) {bRest : Fin q → ℂ}
    (hbRest : NonResonantLower bRest) {z : ℂ} (hz : p < q + 1 ∨ ‖z‖ < 1) :
    Tendsto (fun a₁ : ℂ ↦ generalized (Fin.cons a₁ aRest) (Fin.cons b₁ bRest) z)
      (𝓝 (-(m : ℂ)))
      (𝓝 (∑ k ∈ range (m + 1),
        generalizedCoeff (Fin.cons (-(m : ℂ)) aRest) (Fin.cons b₁ bRest) z k)) := by
  have hsum_maj := summable_upper_limit_majorant (m := m) hpq aRest hb₁ hbRest hz
  have hcont : ∀ k : ℕ, Tendsto
      (fun a₁ : ℂ ↦ generalizedCoeff (Fin.cons a₁ aRest) (Fin.cons b₁ bRest) z k)
      (𝓝 (-(m : ℂ)))
      (𝓝 (generalizedCoeff (Fin.cons (-(m : ℂ)) aRest) (Fin.cons b₁ bRest) z k)) := by
    intro k
    have hcont_fn : Continuous fun a₁ : ℂ ↦
        generalizedCoeff (Fin.cons a₁ aRest) (Fin.cons b₁ bRest) z k := by
      simp only [generalizedCoeff_def, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      fun_prop
    exact hcont_fn.continuousAt.tendsto
  have hbound : ∀ᶠ a₁ : ℂ in 𝓝 (-(m : ℂ)), ∀ k : ℕ,
      ‖generalizedCoeff (Fin.cons a₁ aRest) (Fin.cons b₁ bRest) z k‖ ≤
        ((ascPochhammer ℝ k).eval ((m : ℝ) + 1) *
            ∏ i : Fin p, (ascPochhammer ℝ k).eval (‖aRest i‖ + 1)) * ‖z‖ ^ k /
          ((k ! : ℝ) * ‖(ascPochhammer ℂ k).eval b₁‖ *
            ∏ j : Fin q, ‖(ascPochhammer ℂ k).eval (bRest j)‖) := by
    filter_upwards [Metric.ball_mem_nhds (-(m : ℂ)) one_pos] with a₁ ha₁ k
    rw [Metric.mem_ball, dist_eq_norm] at ha₁
    have ha₁_le : ‖a₁‖ ≤ (m : ℝ) + 1 := by
      calc ‖a₁‖ = ‖(a₁ - (-(m : ℂ))) + (-(m : ℂ))‖ := by congr 1; ring
        _ ≤ ‖a₁ - (-(m : ℂ))‖ + ‖-(m : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 + (m : ℝ) := by rw [norm_neg, Complex.norm_natCast]; linarith
        _ = (m : ℝ) + 1 := by ring
    simp only [generalizedCoeff_def, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      norm_div, norm_mul, norm_prod, norm_pow, Complex.norm_natCast]
    have h1 := norm_ascPochhammer_le_of_norm_le ha₁_le k
    have h2 : ∏ i : Fin p, ‖(ascPochhammer ℂ k).eval (aRest i)‖ ≤
        ∏ i : Fin p, (ascPochhammer ℝ k).eval (‖aRest i‖ + 1) := by
      gcongr with i _
      exact norm_ascPochhammer_le_of_norm_le (by linarith) k
    have hpos_m : 0 ≤ (ascPochhammer ℝ k).eval ((m : ℝ) + 1) :=
      (ascPochhammer_pos k ((m : ℝ) + 1) (by positivity)).le
    have hpos_a : 0 ≤ ∏ i : Fin p, (ascPochhammer ℝ k).eval (‖aRest i‖ + 1) :=
      Finset.prod_nonneg fun i _ ↦ (ascPochhammer_pos k _ (by positivity)).le
    have hden_pos : 0 < (k ! : ℝ) * ‖(ascPochhammer ℂ k).eval b₁‖ *
        ∏ j : Fin q, ‖(ascPochhammer ℂ k).eval (bRest j)‖ := by
      have h4 : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have h5 : 0 < ‖(ascPochhammer ℂ k).eval b₁‖ := by
        rw [norm_pos_iff, Ne, ascPochhammer_eval_eq_zero_iff]
        rintro ⟨j, _, hj⟩
        exact hb₁ j (by linear_combination hj)
      have h6 : 0 < ∏ j : Fin q, ‖(ascPochhammer ℂ k).eval (bRest j)‖ :=
        Finset.prod_pos fun j _ ↦ by
          rw [norm_pos_iff, Ne, ascPochhammer_eval_eq_zero_iff]
          rintro ⟨r, _, hr⟩
          exact hbRest j r (by linear_combination hr)
      positivity
    rw [← mul_assoc (k ! : ℝ)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hpos_m)
        le_rfl (pow_nonneg (norm_nonneg z) k) (mul_nonneg hpos_m hpos_a))
      hden_pos.le
  have ht := tendsto_tsum_of_dominated_convergence hsum_maj hcont hbound
  simpa only [generalized_def, ← generalized_neg_natCast_eq_sum] using ht

/-- Outer terminating limit: for `m, ℓ : ℕ`, the truncated sum of
`generalizedCoeff (Fin.cons (-m) â) (Fin.cons b₁ b̂) z` is continuous at `b₁ = -(m + ℓ : ℂ)` and
converges to `generalized (Fin.cons (-m) â) (Fin.cons (-(m + ℓ)) b̂) z`. -/
theorem tendsto_terminatingGeneralized_lower_neg_natCast {p q : ℕ} (m ℓ : ℕ)
    (aRest : Fin p → ℂ) (bRest : Fin q → ℂ) (z : ℂ) :
    Tendsto (fun b₁ : ℂ ↦ ∑ k ∈ range (m + 1),
        generalizedCoeff (Fin.cons (-(m : ℂ)) aRest) (Fin.cons b₁ bRest) z k)
      (𝓝[≠] (-((m + ℓ : ℕ) : ℂ)))
      (𝓝 (generalized (Fin.cons (-(m : ℂ)) aRest)
        (Fin.cons (-((m + ℓ : ℕ) : ℂ)) bRest) z)) := by
  rw [generalized_neg_natCast_eq_sum]
  refine tendsto_nhdsWithin_of_tendsto_nhds (tendsto_finsetSum _ fun k hk ↦ ?_)
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hne : (ascPochhammer ℂ k).eval (-((m + ℓ : ℕ) : ℂ)) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, hjk, hj⟩
    have hre := congrArg Complex.re hj
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    have : (j : ℝ) = (m + ℓ : ℕ) := by linarith
    have hj_nat : j = m + ℓ := by exact_mod_cast this
    omega
  by_cases hbr : (∏ j : Fin q, (ascPochhammer ℂ k).eval (bRest j)) = 0
  · have hconst : ∀ b₁ : ℂ,
        generalizedCoeff (Fin.cons (-(m : ℂ)) aRest) (Fin.cons b₁ bRest) z k = 0 := fun b₁ ↦ by
      simp [generalizedCoeff_def, Fin.prod_univ_succ, hbr]
    simp_rw [hconst]
    exact tendsto_const_nhds
  · have hcont : ContinuousAt (fun b₁ : ℂ ↦
        generalizedCoeff (Fin.cons (-(m : ℂ)) aRest) (Fin.cons b₁ bRest) z k)
        (-((m + ℓ : ℕ) : ℂ)) := by
      simp only [generalizedCoeff_def, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      refine ContinuousAt.div continuousAt_const ?_ ?_
      · fun_prop
      · exact mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero) (mul_ne_zero hne hbr)
    exact hcont.tendsto

/-- Iterated double-limit characterization for terminating series when `a₁ = -m` and
`b₁ = -m - ℓ` (`m, ℓ : ℕ`). -/
theorem generalized_double_limit_inter {p q : ℕ} (hpq : p ≤ q + 1) (m ℓ : ℕ)
    (aRest : Fin p → ℂ) {bRest : Fin q → ℂ} (hbRest : NonResonantLower bRest) {z : ℂ}
    (hz : p < q + 1 ∨ ‖z‖ < 1) :
    ∃ g : ℂ → ℂ,
      (∀ᶠ b₁ : ℂ in 𝓝[≠] (-((m + ℓ : ℕ) : ℂ)),
        Tendsto (fun a₁ : ℂ ↦ generalized (Fin.cons a₁ aRest) (Fin.cons b₁ bRest) z)
          (𝓝 (-(m : ℂ))) (𝓝 (g b₁))) ∧
      Tendsto g (𝓝[≠] (-((m + ℓ : ℕ) : ℂ)))
        (𝓝 (generalized (Fin.cons (-(m : ℂ)) aRest)
          (Fin.cons (-((m + ℓ : ℕ) : ℂ)) bRest) z)) := by
  let g : ℂ → ℂ := fun b₁ ↦ ∑ k ∈ range (m + 1),
    generalizedCoeff (Fin.cons (-(m : ℂ)) aRest) (Fin.cons b₁ bRest) z k
  refine ⟨g, ?_, tendsto_terminatingGeneralized_lower_neg_natCast m ℓ aRest bRest z⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (-((m + ℓ : ℕ) : ℂ)) one_pos] with b₁ hb₁_ball hb₁_ne
  rw [Metric.mem_ball, dist_eq_norm] at hb₁_ball
  have hb₁_nr : ∀ k : ℕ, b₁ + k ≠ 0 := by
    intro k hk
    have hbk : b₁ = -(k : ℂ) := by linear_combination hk
    rw [hbk, show -(k : ℂ) - (-((m + ℓ : ℕ) : ℂ)) = ((m + ℓ : ℕ) : ℂ) - k by ring] at hb₁_ball
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_lt] at hb₁_ball
    have hk_eq : k = m + ℓ := by
      rcases lt_trichotomy k (m + ℓ) with hlt | rfl | hgt
      · have : (1 : ℝ) ≤ ((m + ℓ : ℕ) : ℝ) - k := by
          have : k + 1 ≤ m + ℓ := hlt
          exact_mod_cast (by omega : 1 ≤ (m + ℓ : ℤ) - k)
        linarith [hb₁_ball.2]
      · rfl
      · have : ((m + ℓ : ℕ) : ℝ) - k ≤ -1 := by
          have : m + ℓ + 1 ≤ k := hgt
          exact_mod_cast (by omega : (m + ℓ : ℤ) - k ≤ -1)
        linarith [hb₁_ball.1]
    exact hb₁_ne (by simpa [hk_eq] using hbk)
  exact tendsto_generalized_upper_neg_natCast hpq m aRest hb₁_nr hbRest hz

/-- Upper-lower parameter cancellation for nonresonant parameter `c`. -/
theorem generalized_cancel_nonresonant {p q : ℕ} (c : ℂ) (a : Fin p → ℂ) (b : Fin q → ℂ)
    (z : ℂ) (hc : ∀ k : ℕ, (ascPochhammer ℂ k).eval c ≠ 0) :
    generalized (Fin.cons c a) (Fin.cons c b) z = generalized a b z :=
  generalized_cancel_head c a b z hc

/-- Upper-lower parameter cancellation for terminating series with `a i₀ = -M`. -/
theorem generalized_cancel_terminating {p q M : ℕ} (c : ℂ) {a : Fin p → ℂ} (b : Fin q → ℂ)
    (z : ℂ) {i₀ : Fin p} (ha : a i₀ = -(M : ℂ))
    (hc : ∀ k ≤ M, (ascPochhammer ℂ k).eval c ≠ 0) :
    generalized (Fin.cons c a) (Fin.cons c b) z = generalized a b z :=
  generalized_cancel_head_of_neg_natCast c b z ha hc

end Papers.arxiv_2212_04271

end
