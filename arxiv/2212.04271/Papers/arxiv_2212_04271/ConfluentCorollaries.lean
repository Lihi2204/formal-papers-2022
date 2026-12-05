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

public import «Papers».arxiv_2212_04271.GeneralizedDeriv

/-!
# Differentiation Identities for Kummer's Confluent Hypergeometric Function

This module formalizes Kummer's first transformation (`\eqref{K1}`) and the five confluent
hypergeometric differentiation identities of Corollary 1 (`\eqref{Co1-1}`–`\eqref{Co1-5}`) in
Hayato Motohashi, *Differentiation identities for hypergeometric functions*, Expo. Math. 40 (2022)
894–909 (`arXiv:2212.04271v1`):

1. **Kummer's first transformation (`\eqref{K1}`)**:
   - `kummer_first_transform`: `{}_1F_1(a; c; z) = e^z {}_1F_1(c - a; c; -z)`;
   - `exp_neg_mul_kummerM_eq`: `e^{-z} {}_1F_1(a; c; z) = {}_1F_1(c - a; c; -z)`.
2. **Master confluent differentiation identity (`\eqref{Co1-1}`)**:
   - generic complex exponent `r ∉ ℤ_{< n}` on `Complex.slitPlane` (`confluentDeriv_branch1`);
   - nonnegative integer exponent `0 ≤ r ≤ n` on all of `ℂ` (`confluentDeriv_branch2`);
   - negative integer exponent `r ∈ ℤ_{< 0}` on `ℂ \ {0}` (`confluentDeriv_branch3`);
   - `r = n` overlap (`confluentDeriv_overlap_eq`) and unified integer form
     (`confluentDeriv_of_int`).
3. **Reduced confluent differentiation identities (`\eqref{Co1-2}`–`\eqref{Co1-5}`)**:
   - plain differentiation `\eqref{Co1-2}` (`confluentDeriv_plain`);
   - upper-parameter shift `\eqref{Co1-3}` (`confluentDeriv_upper`,
     `confluentDeriv_upper_of_neg_natCast`);
   - lower-parameter shift `\eqref{Co1-4}` (`confluentDeriv_lower_generic`,
     `confluentDeriv_lower_exceptional`, `confluentDeriv_lower`,
     `confluentDeriv_lower_of_nat`, `confluentDeriv_lower_overlap_eq`);
   - unit-difference reduction `\eqref{Co1-5}` (`confluentDeriv_diff_one_nonneg`,
     `confluentDeriv_diff_one_neg`, `confluentDeriv_diff_one_overlap_eq`).
4. **Non-vacuity witnesses**:
   - concrete evaluations at `n = 2`, `a = 1/2`, `c = 3/2` or `c = 2`, `z = 1/3` and `z = -1/3`.

## Main declarations

* `Papers.«arxiv-2212.04271».kummer_first_transform`,
  `Papers.«arxiv-2212.04271».exp_neg_mul_kummerM_eq`.
* `Papers.«arxiv-2212.04271».confluentDeriv_branch1`,
  `Papers.«arxiv-2212.04271».confluentDeriv_branch2`,
  `Papers.«arxiv-2212.04271».confluentDeriv_branch3`,
  `Papers.«arxiv-2212.04271».confluentDeriv_overlap_eq`,
  `Papers.«arxiv-2212.04271».confluentDeriv_of_int`.
* `Papers.«arxiv-2212.04271».confluentDeriv_plain`.
* `Papers.«arxiv-2212.04271».confluentDeriv_upper`,
  `Papers.«arxiv-2212.04271».confluentDeriv_upper_of_neg_natCast`.
* `Papers.«arxiv-2212.04271».confluentDeriv_lower_generic`,
  `Papers.«arxiv-2212.04271».confluentDeriv_lower_exceptional`,
  `Papers.«arxiv-2212.04271».confluentDeriv_lower`,
  `Papers.«arxiv-2212.04271».confluentDeriv_lower_of_nat`,
  `Papers.«arxiv-2212.04271».confluentDeriv_lower_overlap_eq`.
* `Papers.«arxiv-2212.04271».confluentDeriv_diff_one_nonneg`,
  `Papers.«arxiv-2212.04271».confluentDeriv_diff_one_neg`,
  `Papers.«arxiv-2212.04271».confluentDeriv_diff_one_overlap_eq`.
* `Papers.«arxiv-2212.04271».confluentDeriv_lower_generic_witness`,
  `Papers.«arxiv-2212.04271».confluentDeriv_lower_exceptional_witness`,
  `Papers.«arxiv-2212.04271».confluentDeriv_diff_one_neg_witness`.

## Source correspondence

* `draft_arXiv.tex` (`arXiv:2212.04271v1`):
  - `\eqref{K1}` (line 278): `Papers.«arxiv-2212.04271».kummer_first_transform`,
    `Papers.«arxiv-2212.04271».exp_neg_mul_kummerM_eq`.
  - Corollary 1 `\eqref{Co1-1}` (lines 291–297):
    `Papers.«arxiv-2212.04271».confluentDeriv_branch1`,
    `Papers.«arxiv-2212.04271».confluentDeriv_branch2`,
    `Papers.«arxiv-2212.04271».confluentDeriv_branch3`,
    `Papers.«arxiv-2212.04271».confluentDeriv_overlap_eq`,
    `Papers.«arxiv-2212.04271».confluentDeriv_of_int`.
  - Corollary 1 `\eqref{Co1-2}` (line 298): `Papers.«arxiv-2212.04271».confluentDeriv_plain`.
  - Corollary 1 `\eqref{Co1-3}` (line 299): `Papers.«arxiv-2212.04271».confluentDeriv_upper`,
    `Papers.«arxiv-2212.04271».confluentDeriv_upper_of_neg_natCast`.
  - Corollary 1 `\eqref{Co1-4}` (lines 300–305):
    `Papers.«arxiv-2212.04271».confluentDeriv_lower_generic`,
    `Papers.«arxiv-2212.04271».confluentDeriv_lower_exceptional`,
    `Papers.«arxiv-2212.04271».confluentDeriv_lower`,
    `Papers.«arxiv-2212.04271».confluentDeriv_lower_of_nat`,
    `Papers.«arxiv-2212.04271».confluentDeriv_lower_overlap_eq`.
  - Corollary 1 `\eqref{Co1-5}` (lines 306–312):
    `Papers.«arxiv-2212.04271».confluentDeriv_diff_one_nonneg`,
    `Papers.«arxiv-2212.04271».confluentDeriv_diff_one_neg`,
    `Papers.«arxiv-2212.04271».confluentDeriv_diff_one_overlap_eq`.

-/

public section

noncomputable section

namespace Papers.arxiv_2212_04271

open Hypergeometric
open Filter Finset Polynomial
open scoped Nat Topology

/-! ### 1. Kummer's First Transformation (`\eqref{K1}`) -/

/-- Kummer's first transformation for the confluent hypergeometric function:
`Complex.kummerM a c z = Complex.exp z * Complex.kummerM (c - a) c (-z)` whenever
`c + k ≠ 0` for all `k : ℕ`. -/
theorem kummer_first_transform (a : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c + k ≠ 0) (z : ℂ) :
    Complex.kummerM a c z = Complex.exp z * Complex.kummerM (c - a) c (-z) :=
  Complex.kummerM_kummer_transform a hc z

/-- Exponential-absorbed form of Kummer's first transformation:
`Complex.exp (-z) * Complex.kummerM a c z = Complex.kummerM (c - a) c (-z)` whenever
`c + k ≠ 0` for all `k : ℕ`. -/
theorem exp_neg_mul_kummerM_eq (a : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c + k ≠ 0) (z : ℂ) :
    Complex.exp (-z) * Complex.kummerM a c z = Complex.kummerM (c - a) c (-z) := by
  rw [kummer_first_transform a hc z, ← mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, one_mul]

/-! ### Private Helpers -/

private lemma nonResonantLower_singleton {c : ℂ} (hc : ∀ k : ℕ, c + k ≠ 0) :
    NonResonantLower ![c] := by
  rw [nonResonantLower_iff]
  intro j m
  fin_cases j
  exact hc m

private lemma nonResonantLower_two {b₁ c : ℂ} (hb₁ : ∀ k : ℕ, b₁ + k ≠ 0)
    (hc : ∀ k : ℕ, c + k ≠ 0) : NonResonantLower ![b₁, c] := by
  rw [nonResonantLower_iff]
  intro j m
  fin_cases j
  · exact hb₁ m
  · exact hc m

private lemma nonResonant_add_nat {c : ℂ} (hc : ∀ k : ℕ, c + k ≠ 0) (d : ℕ) :
    ∀ k : ℕ, (c + d) + k ≠ 0 := fun k hk ↦
  hc (d + k) (by push_cast; linear_combination hk)

private lemma nonResonant_natCast_succ (d : ℕ) : ∀ k : ℕ, ((d : ℂ) + 1) + k ≠ 0 := by
  intro k hk
  have hre := congrArg Complex.re hk
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) k]

private lemma ascPochhammer_eval_ne_zero_of_nr {c : ℂ} (hc : ∀ k : ℕ, c + k ≠ 0) (k : ℕ) :
    (ascPochhammer ℂ k).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨j, _, hj⟩
  exact hc j (by linear_combination hj)

private lemma fin_cons_empty (x : ℂ) : Fin.cons x ![] = ![x] := by
  funext i; fin_cases i; rfl

private lemma fin_cons_singleton (x y : ℂ) : Fin.cons x ![y] = ![x, y] := by
  funext i; fin_cases i <;> rfl

private lemma fin_cons_add_singleton (x y d : ℂ) :
    Fin.cons x (fun i : Fin 1 ↦ (![y] : Fin 1 → ℂ) i + d) = ![x, y + d] := by
  funext i; fin_cases i <;> rfl

private lemma generalized_swap_two_upper {q : ℕ} (x y : ℂ) (b : Fin q → ℂ) (z : ℂ) :
    generalized ![x, y] b z = generalized ![y, x] b z := by
  have h : ![x, y] = ![y, x] ∘ Equiv.swap 0 1 := by
    funext i; fin_cases i <;> rfl
  rw [h, generalized_perm_upper]

private lemma generalized_cancel_two_upper_left (x y b₀ z : ℂ) (hx : ∀ k : ℕ, x + k ≠ 0) :
    generalized ![x, y] ![x, b₀] z = generalized ![y] ![b₀] z := by
  rw [← fin_cons_singleton x y, ← fin_cons_singleton x b₀]
  exact generalized_cancel_nonresonant x ![y] ![b₀] z (ascPochhammer_eval_ne_zero_of_nr hx)

private lemma hasSum_exp_neg_mul_kummerM (a : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c + k ≠ 0) (w : ℂ) :
    HasSum (fun k : ℕ ↦ ((-1 : ℂ) ^ k * generalizedCoeff ![c - a] ![c] 1 k) * w ^ k)
      (Complex.exp (-w) * Complex.kummerM a c w) := by
  rw [exp_neg_mul_kummerM_eq a hc w, ← generalized_one_one_eq]
  refine (generalized_converges_of_lt (by decide) ![c - a] (nonResonantLower_singleton hc)
    (-w)).congr_fun fun k ↦ ?_
  rw [neg_eq_neg_one_mul w, mul_pow]
  ring

private lemma iteratedDeriv_cpow_exp_neg_kummerM (n : ℕ) (r a : ℂ) {c : ℂ}
    (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ} (hz_slit : z ∈ Complex.slitPlane) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ r * Complex.exp (-w) * Complex.kummerM a c w) z =
      z ^ (r - n) * ∑' k : ℕ,
        (descPochhammer ℂ n).eval (r + k) *
          ((-1 : ℂ) ^ k * generalizedCoeff ![c - a] ![c] 1 k) * z ^ k := by
  have hfun : (fun w : ℂ ↦ w ^ r * Complex.exp (-w) * Complex.kummerM a c w) =
      fun w : ℂ ↦ w ^ r * (Complex.exp (-w) * Complex.kummerM a c w) :=
    funext fun w ↦ mul_assoc _ _ _
  have hg : ∀ w : ℂ, ‖w‖ < ‖z‖ + 1 →
      HasSum (fun k : ℕ ↦ ((-1 : ℂ) ^ k * generalizedCoeff ![c - a] ![c] 1 k) * w ^ k)
        (Complex.exp (-w) * Complex.kummerM a c w) :=
    fun w _ ↦ hasSum_exp_neg_mul_kummerM a hc w
  rw [hfun]
  exact Complex.iteratedDeriv_cpow_mul_powerSeries (by positivity) r n hg hz_slit (by linarith)

private lemma iteratedDeriv_int_cpow_exp_neg_kummerM (n : ℕ) (r : ℤ) (a : ℂ) {c : ℂ}
    (hc : ∀ k : ℕ, c + k ≠ 0) (z : ℂ) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ (r : ℂ) * Complex.exp (-w) * Complex.kummerM a c w) z =
      (-1 : ℂ) ^ r * (-1 : ℂ) ^ n *
        iteratedDeriv n (fun u : ℂ ↦ u ^ (r : ℂ) * generalized ![c - a] ![c] u) (-z) := by
  have hfun : (fun w : ℂ ↦ w ^ (r : ℂ) * Complex.exp (-w) * Complex.kummerM a c w) =
      fun w : ℂ ↦ (-1 : ℂ) ^ r *
        ((fun u : ℂ ↦ u ^ (r : ℂ) * generalized ![c - a] ![c] u) (-w)) := by
    ext w
    rw [mul_assoc, exp_neg_mul_kummerM_eq a hc w, ← generalized_one_one_eq,
      Complex.cpow_intCast]
    dsimp only
    rw [Complex.cpow_intCast]
    have hw : w ^ r = (-1 : ℂ) ^ r * (-w) ^ r := by
      conv_lhs => rw [show w = (-1 : ℂ) * (-w) by ring, mul_zpow]
    rw [hw, mul_assoc]
  rw [hfun, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_neg n (fun u : ℂ ↦ u ^ (r : ℂ) * generalized ![c - a] ![c] u) z,
    smul_eq_mul]
  ring

private lemma neg_one_zpow_two_mul (k : ℤ) : (-1 : ℂ) ^ (2 * k) = 1 := by
  rw [zpow_mul]
  norm_num

private lemma neg_one_pow_add_eq_sub {r n : ℕ} (hrn : r ≤ n) :
    (-1 : ℂ) ^ r * (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n - r) := by
  rw [← pow_add, show r + n = (n - r) + 2 * r by omega, pow_add, pow_mul]
  norm_num

private lemma neg_one_zpow_sub_mul_eq_one (r : ℤ) (n : ℕ) :
    (-1 : ℂ) ^ r * (-1 : ℂ) ^ n * (-1 : ℂ) ^ (r - (n : ℤ)) = 1 := by
  have hne : (-1 : ℂ) ≠ 0 := by norm_num
  rw [← zpow_natCast (-1 : ℂ) n, ← zpow_add₀ hne, ← zpow_add₀ hne,
    show r + (n : ℤ) + (r - (n : ℤ)) = 2 * r by ring, neg_one_zpow_two_mul]

private lemma neg_one_zpow_add_eq_sub (r : ℤ) (n : ℕ) :
    (-1 : ℂ) ^ r * (-1 : ℂ) ^ n = (-1 : ℂ) ^ ((n : ℤ) - r) := by
  have hne : (-1 : ℂ) ≠ 0 := by norm_num
  rw [← zpow_natCast (-1 : ℂ) n, ← zpow_add₀ hne,
    show r + (n : ℤ) = ((n : ℤ) - r) + 2 * r by ring, zpow_add₀ hne,
    neg_one_zpow_two_mul, mul_one]

/-! ### 2. Master Confluent Differentiation Identity (`\eqref{Co1-1}`) -/

/-- Confluent differentiation identity for generic complex exponent `r ∉ ℤ_{< n}` on
`Complex.slitPlane`: `d^n/dz^n [z^r e^{-z} {}_1F_1(a; c; z)]` equals
`(r - n + 1)_n z^{r - n} {}_2F_2(r + 1, c - a; r - n + 1, c; -z)`. -/
theorem confluentDeriv_branch1 (n : ℕ) (r : ℂ) (hr : ∀ k : ℤ, k < n → r ≠ k) (a c : ℂ)
    (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ} (hz_slit : z ∈ Complex.slitPlane) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ r * Complex.exp (-w) * Complex.kummerM a c w) z =
      (ascPochhammer ℂ n).eval (r - n + 1) * z ^ (r - n) *
        generalized ![r + 1, c - a] ![r - n + 1, c] (-z) := by
  have hnr_r : ∀ k : ℕ, (r - n + 1) + k ≠ 0 := fun k hk ↦
    hr ((n : ℤ) - 1 - k) (by omega) (by push_cast; linear_combination hk)
  have hsum := generalized_converges_of_lt (by decide) ![r + 1, c - a]
    (nonResonantLower_two hnr_r hc) (-z)
  have hterm : ∀ k : ℕ,
      (descPochhammer ℂ n).eval (r + k) *
          ((-1 : ℂ) ^ k * generalizedCoeff ![c - a] ![c] 1 k) * z ^ k =
        (ascPochhammer ℂ n).eval (r - n + 1) *
          (generalizedCoeff ![r + 1, c - a] ![r - n + 1, c] 1 k * (-z) ^ k) := by
    intro k
    have hc_ne : (ascPochhammer ℂ k).eval c ≠ 0 := ascPochhammer_eval_ne_zero_of_nr hc k
    have hpoch_ne : (ascPochhammer ℂ k).eval (r - n + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_nr hnr_r k
    have hshift : (descPochhammer ℂ n).eval (r + k) * (ascPochhammer ℂ k).eval (r - n + 1) =
        (ascPochhammer ℂ n).eval (r - n + 1) * (ascPochhammer ℂ k).eval (r + 1) := by
      rw [descPochhammer_eval_eq_ascPochhammer,
        show r + (k : ℂ) - n + 1 = (r - n + 1) + k by ring, pochhammer_shift_mul,
        show r - (n : ℂ) + 1 + n = r + 1 by ring]
      ring
    simp only [generalizedCoeff_def, one_pow, mul_one, Fin.prod_univ_one, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [neg_eq_neg_one_mul z, mul_pow]
    field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, hc_ne, hpoch_ne]
    linear_combination (ascPochhammer ℂ k).eval (c - a) * z ^ k * hshift
  rw [iteratedDeriv_cpow_exp_neg_kummerM n r a hc hz_slit]
  simp_rw [hterm]
  rw [(hsum.mul_left ((ascPochhammer ℂ n).eval (r - n + 1))).tsum_eq]
  ring

/-- Confluent differentiation identity for nonnegative integer exponent `0 ≤ r ≤ n`, valid on
all of `ℂ` (including `z = 0`): `d^n/dz^n [z^r e^{-z} {}_1F_1(a; c; z)]` equals
`(-1)^{n - r} (n! / (n - r)!) ((c - a)_{n - r} / (c)_{n - r})` times
`{}_2F_2(n + 1, c - a + n - r; n - r + 1, c + n - r; -z)`. -/
theorem confluentDeriv_branch2 (n r : ℕ) (hrn : r ≤ n) (a c : ℂ) (hc : ∀ k : ℕ, c + k ≠ 0)
    (z : ℂ) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ (r : ℂ) * Complex.exp (-w) * Complex.kummerM a c w) z =
      (-1 : ℂ) ^ (n - r) * ((n ! : ℂ) / ((n - r)! : ℂ)) *
        ((ascPochhammer ℂ (n - r)).eval (c - a) / (ascPochhammer ℂ (n - r)).eval c) *
        generalized ![(n : ℂ) + 1, c - a + ((n - r : ℕ) : ℂ)]
          ![((n - r : ℕ) : ℂ) + 1, c + ((n - r : ℕ) : ℂ)] (-z) := by
  have hbr := generalizedDeriv_branch2 n r hrn ![c - a] (nonResonantLower_singleton hc) (-z)
    (Or.inl (by decide))
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, fin_cons_add_singleton] at hbr
  have hid := iteratedDeriv_int_cpow_exp_neg_kummerM n (r : ℤ) a hc z
  simp only [Int.cast_natCast, zpow_natCast] at hid
  rw [hid, hbr, neg_one_pow_add_eq_sub hrn]
  ring

/-- Confluent differentiation identity for negative integer exponent `r ∈ ℤ_{< 0}` on `ℂ \ {0}`:
`d^n/dz^n [z^r e^{-z} {}_1F_1(a; c; z)]` splits into a finite terminating part plus a shifted
`{}_2F_2` series. -/
theorem confluentDeriv_branch3 (n : ℕ) (r : ℤ) (hr : r < 0) (a c : ℂ) (hc : ∀ k : ℕ, c + k ≠ 0)
    {z : ℂ} (hz0 : z ≠ 0) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ (r : ℂ) * Complex.exp (-w) * Complex.kummerM a c w) z =
      (ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * z ^ ((r : ℂ) - n) *
          generalized ![(r : ℂ) + 1, c - a] ![(r : ℂ) - n + 1, c] (-z) +
        (-1 : ℂ) ^ ((n : ℤ) - r) * ((n ! : ℂ) / ((((n : ℤ) - r).toNat)! : ℂ)) *
          ((ascPochhammer ℂ ((n : ℤ) - r).toNat).eval (c - a) /
            (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval c) *
          generalized ![(n : ℂ) + 1, c - a + (((n : ℤ) - r).toNat : ℂ)]
            ![(((n : ℤ) - r).toNat : ℂ) + 1, c + (((n : ℤ) - r).toNat : ℂ)] (-z) := by
  have hbr := generalizedDeriv_branch3 n r hr ![c - a] (nonResonantLower_singleton hc)
    (neg_ne_zero.mpr hz0) (Or.inl (by decide))
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, fin_cons_singleton,
    fin_cons_add_singleton] at hbr
  have hpow : (-z) ^ ((r : ℂ) - n) = (-1 : ℂ) ^ (r - (n : ℤ)) * z ^ ((r : ℂ) - n) := by
    have hcast : ((r : ℂ) - n) = ((r - (n : ℤ) : ℤ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.cpow_intCast, Complex.cpow_intCast, neg_eq_neg_one_mul z, mul_zpow]
  rw [iteratedDeriv_int_cpow_exp_neg_kummerM n r a hc z, hbr, hpow]
  have h1 : (-1 : ℂ) ^ r * (-1 : ℂ) ^ n *
      ((ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) *
        ((-1 : ℂ) ^ (r - (n : ℤ)) * z ^ ((r : ℂ) - n)) *
        generalized ![(r : ℂ) + 1, c - a] ![(r : ℂ) - n + 1, c] (-z)) =
      (ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * z ^ ((r : ℂ) - n) *
        generalized ![(r : ℂ) + 1, c - a] ![(r : ℂ) - n + 1, c] (-z) := by
    calc _ = ((-1 : ℂ) ^ r * (-1 : ℂ) ^ n * (-1 : ℂ) ^ (r - (n : ℤ))) *
          ((ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * z ^ ((r : ℂ) - n) *
            generalized ![(r : ℂ) + 1, c - a] ![(r : ℂ) - n + 1, c] (-z)) := by ring
      _ = _ := by rw [neg_one_zpow_sub_mul_eq_one r n, one_mul]
  have h2 : (-1 : ℂ) ^ r * (-1 : ℂ) ^ n *
      (((n ! : ℂ) / ((((n : ℤ) - r).toNat)! : ℂ)) *
        ((ascPochhammer ℂ ((n : ℤ) - r).toNat).eval (c - a) /
          (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval c) *
        generalized ![(n : ℂ) + 1, c - a + (((n : ℤ) - r).toNat : ℂ)]
          ![(((n : ℤ) - r).toNat : ℂ) + 1, c + (((n : ℤ) - r).toNat : ℂ)] (-z)) =
      (-1 : ℂ) ^ ((n : ℤ) - r) * ((n ! : ℂ) / ((((n : ℤ) - r).toNat)! : ℂ)) *
        ((ascPochhammer ℂ ((n : ℤ) - r).toNat).eval (c - a) /
          (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval c) *
        generalized ![(n : ℂ) + 1, c - a + (((n : ℤ) - r).toNat : ℂ)]
          ![(((n : ℤ) - r).toNat : ℂ) + 1, c + (((n : ℤ) - r).toNat : ℂ)] (-z) := by
    rw [neg_one_zpow_add_eq_sub r n]
    ring
  rw [mul_add, h1, h2]

/-- Overlap remark at `r = n`: the first and second branches of the master confluent
differentiation identity coincide identically. -/
theorem confluentDeriv_overlap_eq (n : ℕ) (a c z : ℂ) :
    (ascPochhammer ℂ n).eval ((n : ℂ) - n + 1) * z ^ ((n : ℂ) - n) *
        generalized ![(n : ℂ) + 1, c - a] ![(n : ℂ) - n + 1, c] (-z) =
      (-1 : ℂ) ^ (n - n) * ((n ! : ℂ) / ((n - n)! : ℂ)) *
        ((ascPochhammer ℂ (n - n)).eval (c - a) / (ascPochhammer ℂ (n - n)).eval c) *
        generalized ![(n : ℂ) + 1, c - a + ((n - n : ℕ) : ℂ)]
          ![((n - n : ℕ) : ℂ) + 1, c + ((n - n : ℕ) : ℂ)] (-z) := by
  have hpoch1 : (ascPochhammer ℂ n).eval (1 : ℂ) = (n ! : ℂ) := by simp
  simp [hpoch1]

/-- Unified integer-exponent confluent differentiation identity on `Complex.slitPlane` covering
`r ≥ n`, `0 ≤ r ≤ n`, and `r < 0`. -/
theorem confluentDeriv_of_int (n : ℕ) (r : ℤ) (a c : ℂ) (hc : ∀ k : ℕ, c + k ≠ 0)
    {z : ℂ} (hz_slit : z ∈ Complex.slitPlane) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ (r : ℂ) * Complex.exp (-w) * Complex.kummerM a c w) z =
      if (n : ℤ) ≤ r then
        (ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * z ^ ((r : ℂ) - n) *
          generalized ![(r : ℂ) + 1, c - a] ![(r : ℂ) - n + 1, c] (-z)
      else if 0 ≤ r then
        (-1 : ℂ) ^ (n - r.toNat) * ((n ! : ℂ) / ((n - r.toNat)! : ℂ)) *
          ((ascPochhammer ℂ (n - r.toNat)).eval (c - a) /
            (ascPochhammer ℂ (n - r.toNat)).eval c) *
          generalized ![(n : ℂ) + 1, c - a + ((n - r.toNat : ℕ) : ℂ)]
            ![((n - r.toNat : ℕ) : ℂ) + 1, c + ((n - r.toNat : ℕ) : ℂ)] (-z)
      else
        (ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * z ^ ((r : ℂ) - n) *
            generalized ![(r : ℂ) + 1, c - a] ![(r : ℂ) - n + 1, c] (-z) +
          (-1 : ℂ) ^ ((n : ℤ) - r) * ((n ! : ℂ) / ((((n : ℤ) - r).toNat)! : ℂ)) *
            ((ascPochhammer ℂ ((n : ℤ) - r).toNat).eval (c - a) /
              (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval c) *
            generalized ![(n : ℂ) + 1, c - a + (((n : ℤ) - r).toNat : ℂ)]
              ![(((n : ℤ) - r).toNat : ℂ) + 1, c + (((n : ℤ) - r).toNat : ℂ)] (-z) := by
  by_cases hn : (n : ℤ) ≤ r
  · simp only [hn, ↓reduceIte]
    refine confluentDeriv_branch1 n (r : ℂ) ?_ a c hc hz_slit
    intro k hkn h
    have hre := congrArg Complex.re h
    simp only [Complex.intCast_re] at hre
    have : r = k := by exact_mod_cast hre
    omega
  · simp only [hn, ↓reduceIte]
    by_cases h0 : 0 ≤ r
    · simp only [h0, ↓reduceIte]
      have hcast : (r : ℂ) = ((r.toNat : ℕ) : ℂ) := by
        have : r = (r.toNat : ℤ) := by omega
        exact_mod_cast this
      rw [hcast]
      exact confluentDeriv_branch2 n r.toNat (by omega) a c hc z
    · simp only [h0, ↓reduceIte]
      exact confluentDeriv_branch3 n r (by omega) a c hc (Complex.slitPlane_ne_zero hz_slit)

/-! ### 3. Reduced Confluent Differentiation Identities (`\eqref{Co1-2}`–`\eqref{Co1-5}`) -/

/-- Plain `n`-th derivative identity for `w ↦ exp (-w) * kummerM a c w` on all of `ℂ` whenever
`c + k ≠ 0` for all `k : ℕ`:
`d^n/dz^n [e^{-z} {}_1F_1(a; c; z)] = (-1)^n ((c - a)_n / (c)_n) e^{-z} {}_1F_1(a; c + n; z)`. -/
theorem confluentDeriv_plain (n : ℕ) (a c : ℂ) (hc : ∀ k : ℕ, c + k ≠ 0) (z : ℂ) :
    iteratedDeriv n (fun w : ℂ ↦ Complex.exp (-w) * Complex.kummerM a c w) z =
      (-1 : ℂ) ^ n * ((ascPochhammer ℂ n).eval (c - a) / (ascPochhammer ℂ n).eval c) *
        Complex.exp (-z) * Complex.kummerM a (c + n) z := by
  have hbr := confluentDeriv_branch2 n 0 (Nat.zero_le n) a c hc z
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  simp only [Nat.sub_zero, div_self hn_ne, mul_one, Nat.cast_zero, Complex.cpow_zero,
    one_mul] at hbr
  rw [hbr, generalized_cancel_two_upper_left ((n : ℂ) + 1) (c - a + n) (c + n) (-z)
      (nonResonant_natCast_succ n),
    generalized_one_one_eq, show c - a + (n : ℂ) = (c + n) - a by ring,
    ← exp_neg_mul_kummerM_eq a (nonResonant_add_nat hc n) z]
  ring

/-- Upper-parameter confluent differentiation identity on `Complex.slitPlane` whenever
`c + k ≠ 0` for all `k : ℕ`: `d^n/dz^n [z^{c - a + n - 1} e^{-z} {}_1F_1(a; c; z)]` equals
`(c - a)_n z^{c - a - 1} e^{-z} {}_1F_1(a - n; c; z)`. -/
theorem confluentDeriv_upper (n : ℕ) (a c : ℂ) (hc : ∀ k : ℕ, c + k ≠ 0)
    {z : ℂ} (hz_slit : z ∈ Complex.slitPlane) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ (c - a + n - 1) * Complex.exp (-w) * Complex.kummerM a c w) z =
      (ascPochhammer ℂ n).eval (c - a) * z ^ (c - a - 1) * Complex.exp (-z) *
        Complex.kummerM (a - n) c z := by
  have hsum := generalized_converges_of_lt (by decide) ![c - a + n]
    (nonResonantLower_singleton hc) (-z)
  have hterm : ∀ k : ℕ,
      (descPochhammer ℂ n).eval (c - a + n - 1 + k) *
          ((-1 : ℂ) ^ k * generalizedCoeff ![c - a] ![c] 1 k) * z ^ k =
        (ascPochhammer ℂ n).eval (c - a) *
          (generalizedCoeff ![c - a + n] ![c] 1 k * (-z) ^ k) := by
    intro k
    have hc_ne : (ascPochhammer ℂ k).eval c ≠ 0 := ascPochhammer_eval_ne_zero_of_nr hc k
    have hdp : (descPochhammer ℂ n).eval (c - a + n - 1 + k) =
        (ascPochhammer ℂ n).eval (c - a + k) := by
      rw [descPochhammer_eval_eq_ascPochhammer,
        show c - a + (n : ℂ) - 1 + k - n + 1 = c - a + k by ring]
    have hshift := pochhammer_shift_mul (c - a) k n
    simp only [generalizedCoeff_def, one_pow, mul_one, Fin.prod_univ_one, Matrix.cons_val_zero]
    rw [hdp, neg_eq_neg_one_mul z, mul_pow]
    field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, hc_ne]
    linear_combination z ^ k * hshift
  rw [iteratedDeriv_cpow_exp_neg_kummerM n (c - a + n - 1) a hc hz_slit,
    show c - a + (n : ℂ) - 1 - n = c - a - 1 by ring]
  simp_rw [hterm]
  rw [(hsum.mul_left ((ascPochhammer ℂ n).eval (c - a))).tsum_eq, generalized_one_one_eq,
    show c - a + (n : ℂ) = c - (a - n) by ring, ← exp_neg_mul_kummerM_eq (a - n) hc z]
  ring

/-- Integer-exponent upper-parameter confluent differentiation identity when `c - a = -(m : ℂ)`
(`m : ℕ`), valid on all of `ℂ \ {0}` (including negative real `z`). -/
theorem confluentDeriv_upper_of_neg_natCast (n m : ℕ) (a c : ℂ) (hm : c - a = -(m : ℂ))
    (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ} (hz0 : z ≠ 0) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ (c - a + n - 1) * Complex.exp (-w) * Complex.kummerM a c w) z =
      (ascPochhammer ℂ n).eval (c - a) * z ^ (c - a - 1) * Complex.exp (-z) *
        Complex.kummerM (a - n) c z := by
  let r : ℤ := (n : ℤ) - (m : ℤ) - 1
  have hr_eq : c - a + n - 1 = (r : ℂ) := by simp only [r, hm]; push_cast; ring
  have hbr := generalizedDeriv_upper_of_neg_natCast n m ![] (nonResonantLower_singleton hc)
    (neg_ne_zero.mpr hz0)
  rw [fin_cons_empty, fin_cons_empty] at hbr
  have hfun : (fun w : ℂ ↦ w ^ (c - a + n - 1) * Complex.exp (-w) * Complex.kummerM a c w) =
      fun w : ℂ ↦ w ^ (r : ℂ) * Complex.exp (-w) * Complex.kummerM a c w := by
    ext w; rw [hr_eq]
  have hid := iteratedDeriv_int_cpow_exp_neg_kummerM n r a hc z
  have hcast_u : (fun u : ℂ ↦ u ^ (r : ℂ) * generalized ![c - a] ![c] u) =
      fun u : ℂ ↦ u ^ (-(m : ℂ) + n - 1) * generalized ![-(m : ℂ)] ![c] u := by
    ext u; rw [hm, show -(m : ℂ) + n - 1 = (r : ℂ) by simp only [r]; push_cast; ring]
  have hpow : (-z) ^ (-(m : ℂ) - 1) = (-1 : ℂ) ^ (-(m : ℤ) - 1) * z ^ (c - a - 1) := by
    have h1 : -(m : ℂ) - 1 = ((-(m : ℤ) - 1 : ℤ) : ℂ) := by push_cast; ring
    have h2 : c - a - 1 = ((-(m : ℤ) - 1 : ℤ) : ℂ) := by rw [hm]; push_cast; ring
    rw [h1, h2, Complex.cpow_intCast, Complex.cpow_intCast, neg_eq_neg_one_mul z, mul_zpow]
  have hsign : (-1 : ℂ) ^ r * (-1 : ℂ) ^ n * (-1 : ℂ) ^ (-(m : ℤ) - 1) = 1 := by
    have hne : (-1 : ℂ) ≠ 0 := by norm_num
    rw [← zpow_natCast (-1 : ℂ) n, ← zpow_add₀ hne, ← zpow_add₀ hne,
      show r + (n : ℤ) + (-(m : ℤ) - 1) = 2 * r by simp only [r]; ring, neg_one_zpow_two_mul]
  have hkm : generalized ![-(m : ℂ) + n] ![c] (-z) =
      Complex.exp (-z) * Complex.kummerM (a - n) c z := by
    rw [← hm, show c - a + (n : ℂ) = c - (a - n) by ring, generalized_one_one_eq,
      exp_neg_mul_kummerM_eq (a - n) hc z]
  rw [hfun, hid, hcast_u, hbr, hpow, hkm, ← hm]
  calc (-1 : ℂ) ^ r * (-1 : ℂ) ^ n * ((ascPochhammer ℂ n).eval (c - a) *
          ((-1 : ℂ) ^ (-(m : ℤ) - 1) * z ^ (c - a - 1)) *
          (Complex.exp (-z) * Complex.kummerM (a - n) c z))
      = ((-1 : ℂ) ^ r * (-1 : ℂ) ^ n * (-1 : ℂ) ^ (-(m : ℤ) - 1)) *
          ((ascPochhammer ℂ n).eval (c - a) * z ^ (c - a - 1) * Complex.exp (-z) *
            Complex.kummerM (a - n) c z) := by ring
    _ = _ := by rw [hsign, one_mul]

/-- Lower-parameter confluent differentiation identity in the generic regime `c ∉ ℤ_{≤ n}` on
`Complex.slitPlane`: `d^n/dz^n [z^{c - 1} e^{-z} {}_1F_1(a; c; z)]` equals
`(c - n)_n z^{c - n - 1} e^{-z} {}_1F_1(a - n; c - n; z)`. -/
theorem confluentDeriv_lower_generic (n : ℕ) (a c : ℂ)
    (hc : ∀ k : ℤ, k < (n : ℤ) + 1 → c ≠ k) {z : ℂ} (hz_slit : z ∈ Complex.slitPlane) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ (c - 1) * Complex.exp (-w) * Complex.kummerM a c w) z =
      (ascPochhammer ℂ n).eval (c - n) * z ^ (c - n - 1) * Complex.exp (-z) *
        Complex.kummerM (a - n) (c - n) z := by
  have hc_nr : ∀ k : ℕ, c + k ≠ 0 := fun k hk ↦
    hc (-(k : ℤ)) (by omega) (by push_cast; linear_combination hk)
  have hcn_nr : ∀ k : ℕ, (c - n) + k ≠ 0 := fun k hk ↦
    hc ((n : ℤ) - k) (by omega) (by push_cast; linear_combination hk)
  have hsum := generalized_converges_of_lt (by decide) ![c - a]
    (nonResonantLower_singleton hcn_nr) (-z)
  have hterm : ∀ k : ℕ,
      (descPochhammer ℂ n).eval ((c - 1) + k) *
          ((-1 : ℂ) ^ k * generalizedCoeff ![c - a] ![c] 1 k) * z ^ k =
        (ascPochhammer ℂ n).eval (c - n) *
          (generalizedCoeff ![c - a] ![c - n] 1 k * (-z) ^ k) := by
    intro k
    have hc_ne : (ascPochhammer ℂ k).eval c ≠ 0 := ascPochhammer_eval_ne_zero_of_nr hc_nr k
    have hcn_ne : (ascPochhammer ℂ k).eval (c - n) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_nr hcn_nr k
    have hdp : (descPochhammer ℂ n).eval ((c - 1) + k) =
        (ascPochhammer ℂ n).eval (c - n + k) := by
      rw [descPochhammer_eval_eq_ascPochhammer,
        show (c - 1) + (k : ℂ) - n + 1 = c - n + k by ring]
    have hshift : (ascPochhammer ℂ n).eval ((c - n) + k) * (ascPochhammer ℂ k).eval (c - n) =
        (ascPochhammer ℂ k).eval c * (ascPochhammer ℂ n).eval (c - n) := by
      simpa [show (c - (n : ℂ)) + n = c by ring] using pochhammer_shift_mul (c - n) k n
    simp only [generalizedCoeff_def, one_pow, mul_one, Fin.prod_univ_one, Matrix.cons_val_zero]
    rw [hdp, neg_eq_neg_one_mul z, mul_pow]
    field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, hc_ne, hcn_ne]
    linear_combination (ascPochhammer ℂ k).eval (c - a) * z ^ k * hshift
  rw [iteratedDeriv_cpow_exp_neg_kummerM n (c - 1) a hc_nr hz_slit,
    show (c - 1) - (n : ℂ) = c - n - 1 by ring]
  simp_rw [hterm]
  rw [(hsum.mul_left ((ascPochhammer ℂ n).eval (c - n))).tsum_eq, generalized_one_one_eq,
    show c - a = (c - n) - (a - n) by ring, ← exp_neg_mul_kummerM_eq (a - n) hcn_nr z]
  ring

/-- Lower-parameter confluent differentiation identity in the exceptional regime
`c = 1, 2, ..., n + 1`, valid on all of `ℂ` (including `z = 0`):
`d^n/dz^n [z^{c - 1} e^{-z} {}_1F_1(a; c; z)]` equals `(-1)^{1 - c - n} (n! / (n + 1 - c)!)`
times `((c - a)_{n + 1 - c} / (c)_{n + 1 - c}) e^{-z} {}_1F_1(a - c + 1; n + 2 - c; z)`. -/
theorem confluentDeriv_lower_exceptional (n c : ℕ) (hc1 : 1 ≤ c) (hcn : c ≤ n + 1) (a z : ℂ) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ ((c : ℂ) - 1) * Complex.exp (-w) * Complex.kummerM a (c : ℂ) w) z =
      (-1 : ℂ) ^ ((1 : ℤ) - c - n) * ((n ! : ℂ) / ((n + 1 - c)! : ℂ)) *
        ((ascPochhammer ℂ (n + 1 - c)).eval ((c : ℂ) - a) /
          (ascPochhammer ℂ (n + 1 - c)).eval (c : ℂ)) *
        Complex.exp (-z) * Complex.kummerM (a - c + 1) ((n + 2 - c : ℕ) : ℂ) z := by
  have hc_nr : ∀ k : ℕ, (c : ℂ) + k ≠ 0 := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [show (1 : ℝ) ≤ c by exact_mod_cast hc1, Nat.cast_nonneg (α := ℝ) k]
  have hr_cast : ((c : ℂ) - 1) = (((c : ℤ) - 1 : ℤ) : ℂ) := by push_cast; ring
  have hid := iteratedDeriv_int_cpow_exp_neg_kummerM n ((c : ℤ) - 1) a hc_nr z
  rw [← hr_cast] at hid
  have hbr := generalizedDeriv_lower_exceptional n c hc1 hcn ![(c : ℂ) - a] (bRest := ![])
    (fun j ↦ Fin.elim0 j) (-z) (Or.inl (by decide))
  rw [fin_cons_empty, Fin.prod_univ_one, Fin.prod_univ_zero, mul_one,
    Matrix.cons_val_zero] at hbr
  have hvec_a : (fun i : Fin 1 ↦ (![(c : ℂ) - a] : Fin 1 → ℂ) i + ((n + 1 - c : ℕ) : ℂ)) =
      ![(c : ℂ) - a + ((n + 1 - c : ℕ) : ℂ)] := by
    funext i; fin_cases i; rfl
  have hvec_b : Fin.cons ((n + 2 - c : ℕ) : ℂ)
        (fun j : Fin 0 ↦ (![] : Fin 0 → ℂ) j + ((n + 1 - c : ℕ) : ℂ)) =
      ![((n + 2 - c : ℕ) : ℂ)] := by
    funext j; fin_cases j; rfl
  rw [hvec_a, hvec_b, generalized_one_one_eq] at hbr
  have hn2c_nr : ∀ k : ℕ, ((n + 2 - c : ℕ) : ℂ) + k ≠ 0 := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    have : 1 ≤ n + 2 - c := by omega
    linarith [show (1 : ℝ) ≤ ((n + 2 - c : ℕ) : ℝ) by exact_mod_cast this,
      Nat.cast_nonneg (α := ℝ) k]
  have hdiff : ((n + 2 - c : ℕ) : ℂ) - (a - c + 1) = (c : ℂ) - a + ((n + 1 - c : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega : c ≤ n + 2), Nat.cast_sub hcn]
    push_cast; ring
  have hsign : (-1 : ℂ) ^ ((c : ℤ) - 1) * (-1 : ℂ) ^ n = (-1 : ℂ) ^ ((1 : ℤ) - c - n) := by
    have hne : (-1 : ℂ) ≠ 0 := by norm_num
    rw [← zpow_natCast (-1 : ℂ) n, ← zpow_add₀ hne,
      show (c : ℤ) - 1 + n = ((1 : ℤ) - c - n) + 2 * ((c : ℤ) + n - 1) by ring,
      zpow_add₀ hne, neg_one_zpow_two_mul, mul_one]
  rw [hid, hbr, ← hdiff, ← exp_neg_mul_kummerM_eq (a - c + 1) hn2c_nr z,
    ← mul_assoc, ← mul_assoc, ← mul_assoc, hsign]

/-- Complete lower-parameter confluent differentiation identity on `Complex.slitPlane` combining
the generic branch (`c ∉ ℤ_{≤ n}`) and the exceptional integer branch (`c = 1, 2, ..., n + 1`). -/
theorem confluentDeriv_lower (n : ℕ) (a c : ℂ) {z : ℂ} (hz_slit : z ∈ Complex.slitPlane) :
    ((∀ k : ℤ, k < (n : ℤ) + 1 → c ≠ k) →
      iteratedDeriv n (fun w : ℂ ↦ w ^ (c - 1) * Complex.exp (-w) * Complex.kummerM a c w) z =
        (ascPochhammer ℂ n).eval (c - n) * z ^ (c - n - 1) * Complex.exp (-z) *
          Complex.kummerM (a - n) (c - n) z) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ n + 1 → c = (k : ℂ) →
      iteratedDeriv n (fun w : ℂ ↦ w ^ (c - 1) * Complex.exp (-w) * Complex.kummerM a c w) z =
        (-1 : ℂ) ^ ((1 : ℤ) - k - n) * ((n ! : ℂ) / ((n + 1 - k)! : ℂ)) *
          ((ascPochhammer ℂ (n + 1 - k)).eval (c - a) /
            (ascPochhammer ℂ (n + 1 - k)).eval c) *
          Complex.exp (-z) * Complex.kummerM (a - k + 1) ((n + 2 - k : ℕ) : ℂ) z) := by
  refine ⟨fun hc ↦ confluentDeriv_lower_generic n a c hc hz_slit, ?_⟩
  intro k hk1 hkn hck
  subst hck
  exact confluentDeriv_lower_exceptional n k hk1 hkn a z

/-- Piecewise positive-integer lower-parameter confluent differentiation identity on
`Complex.slitPlane` for `1 ≤ c`. -/
theorem confluentDeriv_lower_of_nat (n c : ℕ) (hc1 : 1 ≤ c) (a : ℂ) {z : ℂ}
    (hz_slit : z ∈ Complex.slitPlane) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ ((c : ℂ) - 1) * Complex.exp (-w) * Complex.kummerM a (c : ℂ) w) z =
      if c ≤ n + 1 then
        (-1 : ℂ) ^ ((1 : ℤ) - c - n) * ((n ! : ℂ) / ((n + 1 - c)! : ℂ)) *
          ((ascPochhammer ℂ (n + 1 - c)).eval ((c : ℂ) - a) /
            (ascPochhammer ℂ (n + 1 - c)).eval (c : ℂ)) *
          Complex.exp (-z) * Complex.kummerM (a - c + 1) ((n + 2 - c : ℕ) : ℂ) z
      else
        (ascPochhammer ℂ n).eval ((c : ℂ) - n) * z ^ ((c : ℂ) - n - 1) * Complex.exp (-z) *
          Complex.kummerM (a - n) ((c : ℂ) - n) z := by
  by_cases hcn : c ≤ n + 1
  · simp only [hcn, ↓reduceIte]
    exact confluentDeriv_lower_exceptional n c hc1 hcn a z
  · simp only [hcn, ↓reduceIte]
    refine confluentDeriv_lower_generic n a (c : ℂ) ?_ hz_slit
    intro k hk heq
    have hre := congrArg Complex.re heq
    simp only [Complex.natCast_re, Complex.intCast_re] at hre
    have hcz : (c : ℤ) = k := by exact_mod_cast hre
    omega

/-- Overlap remark at `c = n + 1`: the generic and exceptional branches of the lower-parameter
confluent differentiation identity coincide identically. -/
theorem confluentDeriv_lower_overlap_eq (n : ℕ) (a z : ℂ) :
    (ascPochhammer ℂ n).eval (((n + 1 : ℕ) : ℂ) - n) * z ^ (((n + 1 : ℕ) : ℂ) - n - 1) *
        Complex.exp (-z) * Complex.kummerM (a - n) (((n + 1 : ℕ) : ℂ) - n) z =
      (-1 : ℂ) ^ ((1 : ℤ) - (n + 1 : ℕ) - n) * ((n ! : ℂ) / ((n + 1 - (n + 1))! : ℂ)) *
        ((ascPochhammer ℂ (n + 1 - (n + 1))).eval (((n + 1 : ℕ) : ℂ) - a) /
          (ascPochhammer ℂ (n + 1 - (n + 1))).eval ((n + 1 : ℕ) : ℂ)) *
        Complex.exp (-z) *
        Complex.kummerM (a - (n + 1 : ℕ) + 1) ((n + 2 - (n + 1) : ℕ) : ℂ) z := by
  have h2 : n + 2 - (n + 1) = 1 := by omega
  have hpoch1 : (ascPochhammer ℂ n).eval (1 : ℂ) = (n ! : ℂ) := by simp
  have hsign : (-1 : ℂ) ^ ((1 : ℤ) - (n + 1 : ℕ) - n) = 1 := by
    rw [show (1 : ℤ) - (n + 1 : ℕ) - n = 2 * (-(n : ℤ)) by push_cast; ring,
      neg_one_zpow_two_mul]
  rw [hsign]
  simp [h2, hpoch1, show a - ((n : ℂ) + 1) + 1 = a - n by ring]

/-- Unit-difference confluent differentiation identity for nonnegative integers `r ≤ n`, valid on
all of `ℂ` whenever `c + k ≠ 0` for all `k : ℕ`: `d^n/dz^n [z^r e^{-z} {}_1F_1(c - 1; c; z)]`
equals `(-1)^{n - r} (n! / (c)_{n - r}) e^{-z} {}_1F_1(c - r - 1; c - r + n; z)`. -/
theorem confluentDeriv_diff_one_nonneg (n r : ℕ) (hrn : r ≤ n) (c : ℂ) (hc : ∀ k : ℕ, c + k ≠ 0)
    (z : ℂ) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ (r : ℂ) * Complex.exp (-w) * Complex.kummerM (c - 1) c w) z =
      (-1 : ℂ) ^ (n - r) * ((n ! : ℂ) / (ascPochhammer ℂ (n - r)).eval c) *
        Complex.exp (-z) * Complex.kummerM (c - r - 1) (c - r + n) z := by
  have hbr := confluentDeriv_branch2 n r hrn (c - 1) c hc z
  have h1 : c - (c - 1) = 1 := by ring
  have h1_fac : (ascPochhammer ℂ (n - r)).eval (1 : ℂ) = ((n - r)! : ℂ) := by simp
  have hfac_ne : ((n - r)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcrn : c + ((n - r : ℕ) : ℂ) = c - r + n := by
    rw [Nat.cast_sub hrn]; ring
  have hcrn_nr : ∀ k : ℕ, (c - r + n) + k ≠ 0 := by
    rw [← hcrn]; exact nonResonant_add_nat hc (n - r)
  have hkm : generalized ![(n : ℂ) + 1, 1 + ((n - r : ℕ) : ℂ)]
        ![((n - r : ℕ) : ℂ) + 1, c + ((n - r : ℕ) : ℂ)] (-z) =
      Complex.exp (-z) * Complex.kummerM (c - r - 1) (c - r + n) z := by
    rw [show (1 : ℂ) + ((n - r : ℕ) : ℂ) = ((n - r : ℕ) : ℂ) + 1 by ring, hcrn,
      generalized_swap_two_upper ((n : ℂ) + 1) (((n - r : ℕ) : ℂ) + 1)
        ![((n - r : ℕ) : ℂ) + 1, c - r + n] (-z),
      generalized_cancel_two_upper_left (((n - r : ℕ) : ℂ) + 1) ((n : ℂ) + 1) (c - r + n) (-z)
        (nonResonant_natCast_succ (n - r)),
      generalized_one_one_eq, show (n : ℂ) + 1 = (c - r + n) - (c - r - 1) by ring,
      exp_neg_mul_kummerM_eq (c - r - 1) hcrn_nr z]
  rw [hbr, h1, h1_fac, hkm]
  field_simp [hfac_ne]

/-- Unit-difference confluent differentiation identity for negative integers `r ∈ ℤ_{< 0}` on
`ℂ \ {0}` whenever `c + k ≠ 0` for all `k : ℕ`:
`d^n/dz^n [z^r e^{-z} {}_1F_1(c - 1; c; z)]` splits into the shifted `{}_1F_1` term plus a
terminating `{}_2F_2` tail. -/
theorem confluentDeriv_diff_one_neg (n : ℕ) (r : ℤ) (hr : r < 0) (c : ℂ)
    (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ} (hz0 : z ≠ 0) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ (r : ℂ) * Complex.exp (-w) * Complex.kummerM (c - 1) c w) z =
      (-1 : ℂ) ^ ((n : ℤ) - r) *
          ((n ! : ℂ) / (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval c) *
          Complex.exp (-z) * Complex.kummerM (c - r - 1) (c - r + n) z +
        (ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * z ^ ((r : ℂ) - n) *
          generalized ![(r : ℂ) + 1, 1] ![(r : ℂ) - n + 1, c] (-z) := by
  set d : ℕ := ((n : ℤ) - r).toNat
  have hbr := confluentDeriv_branch3 n r hr (c - 1) c hc hz0
  have h1 : c - (c - 1) = 1 := by ring
  have h1_fac : (ascPochhammer ℂ d).eval (1 : ℂ) = (d ! : ℂ) := by simp
  have hfac_ne : (d ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd_cast : (d : ℂ) = (n : ℂ) - (r : ℂ) := by
    have hd_z : (d : ℤ) = (n : ℤ) - r := by dsimp only [d]; omega
    exact_mod_cast hd_z
  have hcrn : c + (d : ℂ) = c - r + n := by rw [hd_cast]; ring
  have hcrn_nr : ∀ k : ℕ, (c - r + n) + k ≠ 0 := by
    rw [← hcrn]; exact nonResonant_add_nat hc d
  have hkm : generalized ![(n : ℂ) + 1, 1 + (d : ℂ)] ![(d : ℂ) + 1, c + (d : ℂ)] (-z) =
      Complex.exp (-z) * Complex.kummerM (c - r - 1) (c - r + n) z := by
    rw [show (1 : ℂ) + (d : ℂ) = (d : ℂ) + 1 by ring, hcrn,
      generalized_swap_two_upper ((n : ℂ) + 1) ((d : ℂ) + 1) ![(d : ℂ) + 1, c - r + n] (-z),
      generalized_cancel_two_upper_left ((d : ℂ) + 1) ((n : ℂ) + 1) (c - r + n) (-z)
        (nonResonant_natCast_succ d),
      generalized_one_one_eq, show (n : ℂ) + 1 = (c - r + n) - (c - r - 1) by ring,
      exp_neg_mul_kummerM_eq (c - r - 1) hcrn_nr z]
  change _ = (-1 : ℂ) ^ ((n : ℤ) - r) * ((n ! : ℂ) / (ascPochhammer ℂ d).eval c) *
      Complex.exp (-z) * Complex.kummerM (c - r - 1) (c - r + n) z + _
  change iteratedDeriv n
      (fun w : ℂ ↦ w ^ (r : ℂ) * Complex.exp (-w) * Complex.kummerM (c - 1) c w) z =
      (ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * z ^ ((r : ℂ) - n) *
          generalized ![(r : ℂ) + 1, c - (c - 1)] ![(r : ℂ) - n + 1, c] (-z) +
        (-1 : ℂ) ^ ((n : ℤ) - r) * ((n ! : ℂ) / (d ! : ℂ)) *
          ((ascPochhammer ℂ d).eval (c - (c - 1)) / (ascPochhammer ℂ d).eval c) *
          generalized ![(n : ℂ) + 1, c - (c - 1) + (d : ℂ)]
            ![(d : ℂ) + 1, c + (d : ℂ)] (-z) at hbr
  rw [hbr, h1, h1_fac, hkm, add_comm]
  congr 1
  field_simp [hfac_ne]

/-- Overlap remark at `r = 0`: the `r = 0` specialization of `confluentDeriv_diff_one_nonneg`
matches `confluentDeriv_plain` with `a = c - 1`. -/
theorem confluentDeriv_diff_one_overlap_eq (n : ℕ) (c z : ℂ) :
    (-1 : ℂ) ^ (n - 0) * ((n ! : ℂ) / (ascPochhammer ℂ (n - 0)).eval c) *
        Complex.exp (-z) * Complex.kummerM (c - (0 : ℕ) - 1) (c - (0 : ℕ) + n) z =
      (-1 : ℂ) ^ n * ((ascPochhammer ℂ n).eval (c - (c - 1)) / (ascPochhammer ℂ n).eval c) *
        Complex.exp (-z) * Complex.kummerM (c - 1) (c + n) z := by
  have hpoch1 : (ascPochhammer ℂ n).eval (1 : ℂ) = (n ! : ℂ) := by simp
  simp [hpoch1]

/-! ### 4. Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `confluentDeriv_lower_generic` at `n = 2`, `a = 1/2`, `c = 3/2`,
`z = 1/3`. -/
theorem confluentDeriv_lower_generic_witness :
    iteratedDeriv 2
        (fun w : ℂ ↦ w ^ ((3 / 2 : ℂ) - 1) * Complex.exp (-w) *
          Complex.kummerM (1 / 2) (3 / 2) w) (1 / 3 : ℂ) =
      (ascPochhammer ℂ 2).eval ((3 / 2 : ℂ) - 2) * (1 / 3 : ℂ) ^ ((3 / 2 : ℂ) - 2 - 1) *
        Complex.exp (-(1 / 3 : ℂ)) * Complex.kummerM ((1 / 2 : ℂ) - 2) ((3 / 2 : ℂ) - 2)
          (1 / 3 : ℂ) := by
  refine confluentDeriv_lower_generic 2 (1 / 2) (3 / 2) ?_ (Or.inl (by norm_num))
  intro k _ heq
  have hre := congrArg Complex.re heq
  simp only [Complex.div_ofNat_re, Complex.re_ofNat, Complex.intCast_re] at hre
  have hk2 : (2 : ℤ) * k = 3 := by
    exact_mod_cast (show (2 : ℝ) * (k : ℝ) = 3 by linarith)
  omega

/-- Non-vacuity witness for `confluentDeriv_lower_exceptional` at `n = 2`, `a = 1/2`, `c = 2`,
`z = 1/3`. -/
theorem confluentDeriv_lower_exceptional_witness :
    iteratedDeriv 2
        (fun w : ℂ ↦ w ^ ((2 : ℂ) - 1) * Complex.exp (-w) *
          Complex.kummerM (1 / 2) (2 : ℂ) w) (1 / 3 : ℂ) =
      (-1 : ℂ) ^ ((1 : ℤ) - 2 - 2) * ((2 ! : ℂ) / ((2 + 1 - 2)! : ℂ)) *
        ((ascPochhammer ℂ (2 + 1 - 2)).eval ((2 : ℂ) - (1 / 2 : ℂ)) /
          (ascPochhammer ℂ (2 + 1 - 2)).eval (2 : ℂ)) *
        Complex.exp (-(1 / 3 : ℂ)) *
        Complex.kummerM ((1 / 2 : ℂ) - 2 + 1) ((2 + 2 - 2 : ℕ) : ℂ) (1 / 3 : ℂ) :=
  confluentDeriv_lower_exceptional 2 2 (by norm_num) (by norm_num) (1 / 2) (1 / 3)

/-- Non-vacuity witness for `confluentDeriv_diff_one_neg` at `n = 2`, `r = -1`, `c = 3/2`, and
negative real `z = -1/3` (outside `Complex.slitPlane`). -/
theorem confluentDeriv_diff_one_neg_witness :
    iteratedDeriv 2
        (fun w : ℂ ↦ w ^ ((-1 : ℤ) : ℂ) * Complex.exp (-w) *
          Complex.kummerM ((3 / 2 : ℂ) - 1) (3 / 2 : ℂ) w) (-(1 / 3 : ℂ)) =
      (-1 : ℂ) ^ ((2 : ℤ) - (-1 : ℤ)) *
          ((2 ! : ℂ) / (ascPochhammer ℂ ((2 : ℤ) - (-1 : ℤ)).toNat).eval (3 / 2 : ℂ)) *
          Complex.exp (-(-(1 / 3 : ℂ))) *
          Complex.kummerM ((3 / 2 : ℂ) - ((-1 : ℤ) : ℂ) - 1)
            ((3 / 2 : ℂ) - ((-1 : ℤ) : ℂ) + 2) (-(1 / 3 : ℂ)) +
        (ascPochhammer ℂ 2).eval (((-1 : ℤ) : ℂ) - 2 + 1) *
          (-(1 / 3 : ℂ)) ^ (((-1 : ℤ) : ℂ) - 2) *
          generalized ![((-1 : ℤ) : ℂ) + 1, 1] ![((-1 : ℤ) : ℂ) - 2 + 1, (3 / 2 : ℂ)]
            (-(-(1 / 3 : ℂ))) := by
  refine confluentDeriv_diff_one_neg 2 (-1) (by norm_num) (3 / 2) ?_ (by norm_num)
  intro k hk
  have hre := congrArg Complex.re hk
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.re_ofNat, Complex.natCast_re,
    Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

end Papers.arxiv_2212_04271

end
