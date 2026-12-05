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

public import «Papers».arxiv_2212_04271.Prelude

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# General Differentiation Identities for Generalized Hypergeometric Functions

This module formalizes Section 1 (`\eqref{Th1-4-old}`, `\eqref{Th1-4-sp}`, overlap remarks, and
Table 1 parameters), Section 3 (Theorem 1, `\eqref{Th1-1}`–`\eqref{Th1-5}` and overlap remarks),
and Section 4 (direct power-series proof of Theorem 1) of Hayato Motohashi, *Differentiation
identities for hypergeometric functions*, Expo. Math. 40 (2022) 894–909 (`arXiv:2212.04271v1`):

1. **Master differentiation identity (`\eqref{Th1-1}`)**:
   - generic complex exponent `r ∉ ℤ_{< n}` on `Complex.slitPlane` (`generalizedDeriv_branch1`);
   - nonnegative integer exponent `0 ≤ r ≤ n` on the full convergence disk
     (`generalizedDeriv_branch2`);
   - negative integer exponent `r ∈ ℤ_{< 0}` on the punctured disk (`generalizedDeriv_branch3`);
   - `r = n` overlap remark (`generalizedDeriv_overlap_eq`) and unified integer-exponent form
     (`generalizedDeriv_of_int`).
2. **Reduced generalized differentiation identities (`\eqref{Th1-2}`–`\eqref{Th1-5}`)**:
   - plain differentiation `\eqref{Th1-2}` (`generalizedDeriv_plain`);
   - upper-parameter shift `\eqref{Th1-3}` (`generalizedDeriv_upper`,
     `generalizedDeriv_upper_of_neg_natCast`);
   - lower-parameter shift `\eqref{Th1-4}` (`generalizedDeriv_lower_generic`,
     `generalizedDeriv_lower_exceptional`, `generalizedDeriv_lower_overlap_eq`);
   - unit upper-parameter reduction `\eqref{Th1-5}` (`generalizedDeriv_one_nonneg`,
     `generalizedDeriv_one_neg`, `generalizedDeriv_one_overlap_eq`).
3. **Improved `{}_2F_1` lower-parameter identity (`\eqref{Th1-4-old}`, `\eqref{Th1-4-sp}`)**:
   - `gaussDeriv_lower_old`, `gaussDeriv_lower_exceptional`, `gaussDeriv_lower_sp`,
     `gaussDeriv_lower_sp_of_nat`, `gaussDeriv_lower_overlap_eq`, and concrete Table 1 parameter
     witnesses (`n = 4`, `a = 1/2`, `b = 2/3`, `z = 1/3`).

## Main declarations

* `Papers.«arxiv-2212.04271».generalizedDeriv_branch1`,
  `Papers.«arxiv-2212.04271».generalizedDeriv_branch2`,
  `Papers.«arxiv-2212.04271».generalizedDeriv_branch3`,
  `Papers.«arxiv-2212.04271».generalizedDeriv_overlap_eq`,
  `Papers.«arxiv-2212.04271».generalizedDeriv_of_int`.
* `Papers.«arxiv-2212.04271».generalizedDeriv_plain`,
  `Papers.«arxiv-2212.04271».generalizedDeriv_upper`,
  `Papers.«arxiv-2212.04271».generalizedDeriv_upper_of_neg_natCast`,
  `Papers.«arxiv-2212.04271».generalizedDeriv_lower_generic`,
  `Papers.«arxiv-2212.04271».generalizedDeriv_lower_exceptional`,
  `Papers.«arxiv-2212.04271».generalizedDeriv_lower_overlap_eq`,
  `Papers.«arxiv-2212.04271».generalizedDeriv_one_nonneg`,
  `Papers.«arxiv-2212.04271».generalizedDeriv_one_neg`,
  `Papers.«arxiv-2212.04271».generalizedDeriv_one_overlap_eq`,
  `Papers.«arxiv-2212.04271».generalizedDeriv_one_zero_limit_counterexample`.
* `Papers.«arxiv-2212.04271».gaussDeriv_lower_old`,
  `Papers.«arxiv-2212.04271».gaussDeriv_lower_exceptional`,
  `Papers.«arxiv-2212.04271».gaussDeriv_lower_sp`,
  `Papers.«arxiv-2212.04271».gaussDeriv_lower_sp_of_nat`,
  `Papers.«arxiv-2212.04271».gaussDeriv_lower_overlap_eq`,
  `Papers.«arxiv-2212.04271».gaussDeriv_table1_exceptional_witness`,
  `Papers.«arxiv-2212.04271».gaussDeriv_table1_overlap_witness`,
  `Papers.«arxiv-2212.04271».gaussDeriv_table1_generic_witness`.

## Source correspondence

* `draft_arXiv.tex` (`arXiv:2212.04271v1`):
  - `\eqref{Th1-4-old}`, `\eqref{Th1-4-sp}`, line 137, Table 1:
    `Papers.«arxiv-2212.04271».gaussDeriv_lower_old`,
    `Papers.«arxiv-2212.04271».gaussDeriv_lower_exceptional`,
    `Papers.«arxiv-2212.04271».gaussDeriv_lower_sp`,
    `Papers.«arxiv-2212.04271».gaussDeriv_lower_sp_of_nat`,
    `Papers.«arxiv-2212.04271».gaussDeriv_lower_overlap_eq`,
    `Papers.«arxiv-2212.04271».gaussDeriv_table1_exceptional_witness`,
    `Papers.«arxiv-2212.04271».gaussDeriv_table1_overlap_witness`,
    `Papers.«arxiv-2212.04271».gaussDeriv_table1_generic_witness`.
  - Theorem 1 `\eqref{Th1-1}`: `Papers.«arxiv-2212.04271».generalizedDeriv_branch1`,
    `Papers.«arxiv-2212.04271».generalizedDeriv_branch2`,
    `Papers.«arxiv-2212.04271».generalizedDeriv_branch3`,
    `Papers.«arxiv-2212.04271».generalizedDeriv_of_int`.
  - Theorem 1 `\eqref{Th1-2}`: `Papers.«arxiv-2212.04271».generalizedDeriv_plain`.
  - Theorem 1 `\eqref{Th1-3}`: `Papers.«arxiv-2212.04271».generalizedDeriv_upper`,
    `Papers.«arxiv-2212.04271».generalizedDeriv_upper_of_neg_natCast`.
  - Theorem 1 `\eqref{Th1-4}`: `Papers.«arxiv-2212.04271».generalizedDeriv_lower_generic`,
    `Papers.«arxiv-2212.04271».generalizedDeriv_lower_exceptional`.
  - Theorem 1 `\eqref{Th1-5}`: `Papers.«arxiv-2212.04271».generalizedDeriv_one_nonneg`,
    `Papers.«arxiv-2212.04271».generalizedDeriv_one_neg`.
  - Overlap remarks (lines 246–250): `Papers.«arxiv-2212.04271».generalizedDeriv_overlap_eq`,
    `Papers.«arxiv-2212.04271».generalizedDeriv_lower_overlap_eq`,
    `Papers.«arxiv-2212.04271».generalizedDeriv_one_overlap_eq`, and
    `Papers.«arxiv-2212.04271».generalizedDeriv_one_zero_limit_counterexample`.

## Formalization Notes

* In `draft_arXiv.tex:246-249` (`arXiv:2212.04271v1`), the remark
  states that the first and second lines of `\eqref{Th1-5}` are identical at `r = 0`. In fact, for
  `n ≥ 1`, line 2 at `r = 0` has singular lower parameter `r - n + 1 = 1 - n ∈ ℤ_{≤ 0}` and its
  analytic limit as `r → 0` (`0 < ‖r‖ < 1 / 2`) equals twice line 1 (`32 ≠ 16` at `p = 2, q = 1,
  n = 1, a₂ = 2, b₁ = 1, z = 1/2`, proved in `generalizedDeriv_one_zero_limit_counterexample`),
  whereas the `r = 0` overlap is between the first line of `\eqref{Th1-5}` and `\eqref{Th1-2}` with
  `a₁ = 1` (`generalizedDeriv_one_overlap_eq`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_04271

open Hypergeometric
open Filter Finset Polynomial
open scoped Nat Topology

private lemma exists_radius_hasSum_generalized {p q : ℕ} (a : Fin p → ℂ) {b : Fin q → ℂ}
    (hb : NonResonantLower b) (z : ℂ)
    (hconv : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1) ∨ ∃ i₀ : Fin p, ∃ M : ℕ, a i₀ = -(M : ℂ)) :
    ∃ R : ℝ, 0 < R ∧ ‖z‖ < R ∧
      ∀ w : ℂ, ‖w‖ < R → HasSum (fun k : ℕ ↦ generalizedCoeff a b 1 k * w ^ k)
        (generalized a b w) := by
  rcases hconv with hpq_lt | ⟨hpq_eq, hz_lt⟩ | ⟨i₀, M, ha⟩
  · refine ⟨‖z‖ + 1, by positivity, by linarith, fun w _ ↦ ?_⟩
    exact generalized_converges_of_lt hpq_lt a hb w
  · refine ⟨1, zero_lt_one, hz_lt, fun w hw ↦ ?_⟩
    exact generalized_converges_ball hpq_eq a hb hw
  · refine ⟨‖z‖ + 1, by positivity, by linarith, fun w _ ↦ ?_⟩
    have hfin : generalized a b w =
        ∑ k ∈ range (M + 1), generalizedCoeff a b 1 k * w ^ k := by
      rw [← terminatingGeneralized_eq_generalized b w ha, terminatingGeneralized_def]
      exact sum_congr rfl fun k _ ↦ generalizedCoeff_eq_mul_pow a b w k
    rw [hfin]
    have hzero : ∀ k : ℕ, k ∉ range (M + 1) → generalizedCoeff a b 1 k * w ^ k = 0 := by
      intro k hk
      have hlt : M < k := by rw [mem_range, not_lt] at hk; omega
      rw [generalizedCoeff_neg_natCast_eq_zero_of_lt b 1 ha hlt, zero_mul]
    exact hasSum_sum_of_ne_finset_zero hzero

private lemma generalized_hasSum_of_conv {p q : ℕ} (a : Fin p → ℂ) {b : Fin q → ℂ}
    (hb : NonResonantLower b) (z : ℂ)
    (hconv : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1) ∨ ∃ i₀ : Fin p, ∃ M : ℕ, a i₀ = -(M : ℂ)) :
    HasSum (fun k : ℕ ↦ generalizedCoeff a b 1 k * z ^ k) (generalized a b z) := by
  obtain ⟨R, _, hzR, hg⟩ := exists_radius_hasSum_generalized a hb z hconv
  exact hg z hzR

private lemma ascPochhammer_succ_factorial_eq (n j : ℕ) :
    (n ! : ℂ) * (ascPochhammer ℂ j).eval ((n : ℂ) + 1) = ((n + j)! : ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih, Nat.add_succ, Nat.factorial_succ]
    push_cast; ring

private lemma descFactorial_mul_factorial_eq (k n : ℕ) :
    ((k + n).descFactorial n : ℂ) * (k ! : ℂ) = ((k + n)! : ℂ) := by
  have h1 : (k + n).descFactorial n * k ! = (k + n)! := by
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n k)
    rw [show k + n - n = k by omega] at h2
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    linarith [h2]
  exact_mod_cast h1

private lemma nonResonantLower_cons {q : ℕ} {b₁ : ℂ} {bRest : Fin q → ℂ}
    (hb₁ : ∀ k : ℕ, b₁ + k ≠ 0) (hbRest : NonResonantLower bRest) :
    NonResonantLower (Fin.cons b₁ bRest) := by
  intro j m
  refine Fin.cases ?_ ?_ j
  · simpa using hb₁ m
  · intro i; simpa using hbRest i m

private lemma nonResonantLower_add_nat {q : ℕ} {b : Fin q → ℂ} (hb : NonResonantLower b)
    (d : ℕ) : NonResonantLower (fun j : Fin q ↦ b j + d) := by
  intro j m hm
  exact hb j (d + m) (by push_cast; linear_combination hm)

private lemma nonResonantLower_natCast_succ (d : ℕ) :
    ∀ k : ℕ, ((d : ℂ) + 1) + k ≠ 0 := by
  intro k h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) k]

private lemma ascPochhammer_prod_ne_zero_of_nonResonant {q : ℕ} {b : Fin q → ℂ}
    (hb : NonResonantLower b) (d : ℕ) :
    (∏ j : Fin q, (ascPochhammer ℂ d).eval (b j)) ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ ↦ by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨m, _, hm⟩
    exact hb j m (by linear_combination hm)

private lemma generalized_swap_upper {p q : ℕ} (x y : ℂ) (a : Fin p → ℂ) (b : Fin q → ℂ) (z : ℂ) :
    generalized (Fin.cons x (Fin.cons y a)) b z = generalized (Fin.cons y (Fin.cons x a)) b z := by
  have hswap : Fin.cons x (Fin.cons y a) = Fin.cons y (Fin.cons x a) ∘ Equiv.swap 0 1 := by
    funext i
    refine Fin.cases (by simp) (fun j ↦ Fin.cases (by simp) (fun k ↦ by
      have h0 : k.succ.succ ≠ (0 : Fin (p + 2)) := Fin.succ_ne_zero _
      have h1 : k.succ.succ ≠ (1 : Fin (p + 2)) := by simp [Fin.ext_iff]
      simp [Equiv.swap_apply_of_ne_of_ne h0 h1]) j) i
  rw [hswap, generalized_perm_upper]

private lemma generalized_swap_lower {p q : ℕ} (a : Fin p → ℂ) (x y : ℂ) (b : Fin q → ℂ) (z : ℂ) :
    generalized a (Fin.cons x (Fin.cons y b)) z = generalized a (Fin.cons y (Fin.cons x b)) z := by
  have hswap : Fin.cons x (Fin.cons y b) = Fin.cons y (Fin.cons x b) ∘ Equiv.swap 0 1 := by
    funext i
    refine Fin.cases (by simp) (fun j ↦ Fin.cases (by simp) (fun k ↦ by
      have h0 : k.succ.succ ≠ (0 : Fin (q + 2)) := Fin.succ_ne_zero _
      have h1 : k.succ.succ ≠ (1 : Fin (q + 2)) := by simp [Fin.ext_iff]
      simp [Equiv.swap_apply_of_ne_of_ne h0 h1]) j) i
  rw [hswap, generalized_perm_lower]

private lemma generalizedCoeff_shift_of_nat {p q : ℕ} (a : Fin p → ℂ) {b : Fin q → ℂ}
    (hb : NonResonantLower b) (n d k : ℕ) :
    ((k + n).descFactorial n : ℂ) * generalizedCoeff a b 1 (k + d) =
      ((n ! : ℂ) / (d ! : ℂ)) *
        ((∏ i : Fin p, (ascPochhammer ℂ d).eval (a i)) /
          (∏ j : Fin q, (ascPochhammer ℂ d).eval (b j))) *
        generalizedCoeff (Fin.cons ((n : ℂ) + 1) (fun i ↦ a i + d))
          (Fin.cons ((d : ℂ) + 1) (fun j ↦ b j + d)) 1 k := by
  have hk_fac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hd_fac : (d ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  have hkd_fac : ((k + d)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (k + d).factorial_ne_zero
  have hbd := ascPochhammer_prod_ne_zero_of_nonResonant hb d
  have hpb_add := ascPochhammer_prod_ne_zero_of_nonResonant (nonResonantLower_add_nat hb d) k
  have hd1 : (ascPochhammer ℂ k).eval ((d : ℂ) + 1) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨m, _, hm⟩
    exact nonResonantLower_natCast_succ d m (by linear_combination hm)
  have hnum : (∏ i : Fin p, (ascPochhammer ℂ (k + d)).eval (a i)) =
      (∏ i : Fin p, (ascPochhammer ℂ d).eval (a i)) *
        (∏ i : Fin p, (ascPochhammer ℂ k).eval (a i + d)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [Nat.add_comm k d, ascPochhammer_eval_add d k (a i)]
  have hden : (∏ j : Fin q, (ascPochhammer ℂ (k + d)).eval (b j)) =
      (∏ j : Fin q, (ascPochhammer ℂ d).eval (b j)) *
        (∏ j : Fin q, (ascPochhammer ℂ k).eval (b j + d)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [Nat.add_comm k d, ascPochhammer_eval_add d k (b j)]
  have hdesc : ((k + n).descFactorial n : ℂ) = ((k + n)! : ℂ) / (k ! : ℂ) := by
    rw [eq_div_iff hk_fac]
    exact descFactorial_mul_factorial_eq k n
  have hfn : (n ! : ℂ) * (ascPochhammer ℂ k).eval ((n : ℂ) + 1) = ((k + n)! : ℂ) := by
    rw [ascPochhammer_succ_factorial_eq n k, Nat.add_comm n k]
  have hfd : (d ! : ℂ) * (ascPochhammer ℂ k).eval ((d : ℂ) + 1) = ((k + d)! : ℂ) := by
    rw [ascPochhammer_succ_factorial_eq d k, Nat.add_comm d k]
  simp only [generalizedCoeff_def, one_pow, mul_one, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ]
  rw [hdesc, hnum, hden, ← hfn, ← hfd]
  field_simp [hk_fac, hd_fac, hkd_fac, hbd, hpb_add, hd1]

private lemma generalizedCoeff_shift_branch1 {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    {n k : ℕ} {r : ℂ} (hpoch_ne : (ascPochhammer ℂ k).eval (r - n + 1) ≠ 0) :
    (descPochhammer ℂ n).eval (r + k) * generalizedCoeff a b 1 k =
      (ascPochhammer ℂ n).eval (r - n + 1) *
        generalizedCoeff (Fin.cons (r + 1) a) (Fin.cons (r - n + 1) b) 1 k := by
  have hshift : (descPochhammer ℂ n).eval (r + k) * (ascPochhammer ℂ k).eval (r - n + 1) =
      (ascPochhammer ℂ n).eval (r - n + 1) * (ascPochhammer ℂ k).eval (r + 1) := by
    rw [descPochhammer_eval_eq_ascPochhammer,
      show r + (k : ℂ) - n + 1 = (r - n + 1) + k by ring, pochhammer_shift_mul,
      show r - (n : ℂ) + 1 + n = r + 1 by ring]
    ring
  by_cases hbq : (∏ j : Fin q, (ascPochhammer ℂ k).eval (b j)) = 0
  · simp [generalizedCoeff_def, Fin.prod_univ_succ, hbq]
  · simp only [generalizedCoeff_def, one_pow, mul_one, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, hpoch_ne, hbq]
    linear_combination (∏ i : Fin p, (ascPochhammer ℂ k).eval (a i)) * hshift

private lemma conv_shift_of_nat {p q : ℕ} {a : Fin p → ℂ} {b : Fin q → ℂ}
    (_hb : NonResonantLower b) (n d : ℕ) {z : ℂ}
    (hconv : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1) ∨ ∃ i₀ : Fin p, ∃ M : ℕ, a i₀ = -(M : ℂ))
    (hd : (∏ i : Fin p, (ascPochhammer ℂ d).eval (a i)) ≠ 0) :
    (p + 1 < (q + 1) + 1) ∨ ((p + 1 = (q + 1) + 1) ∧ ‖z‖ < 1) ∨
      ∃ i₀ : Fin (p + 1), ∃ M : ℕ,
        (Fin.cons ((n : ℂ) + 1) (fun i ↦ a i + d) : Fin (p + 1) → ℂ) i₀ = -(M : ℂ) := by
  rcases hconv with hpq_lt | ⟨hpq_eq, hz_lt⟩ | ⟨i₀, M, ha⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨by omega, hz_lt⟩)
  · have hne : (ascPochhammer ℂ d).eval (a i₀) ≠ 0 :=
      prod_ne_zero_iff.mp hd i₀ (mem_univ i₀)
    have hdm : d ≤ M := by
      by_contra! hlt
      exact hne (ha ▸ ascPochhammer_eval_neg_natCast_of_lt hlt)
    refine Or.inr (Or.inr ⟨Fin.succ i₀, M - d, ?_⟩)
    simp only [Fin.cons_succ, ha]
    rw [Nat.cast_sub hdm]; ring

/-! ### 1. Master Differentiation Identity (`\eqref{Th1-1}`) -/

/-- Master power-weighted differentiation identity for generic complex exponent `r ∉ ℤ_{< n}`
on `Complex.slitPlane` in the convergence domain of `{}_pF_q(a; b; z)`:
`d^n/dz^n [z^r {}_pF_q(a; b; z)]` equals
`(r - n + 1)_n z^{r - n} {}_{p+1}F_{q+1}(r + 1, a; r - n + 1, b; z)`. -/
theorem generalizedDeriv_branch1 {p q : ℕ} (n : ℕ) (r : ℂ) (hr : ∀ k : ℤ, k < n → r ≠ k)
    (a : Fin p → ℂ) {b : Fin q → ℂ} (hb : NonResonantLower b) {z : ℂ}
    (hz_slit : z ∈ Complex.slitPlane)
    (hconv : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1) ∨ ∃ i₀ : Fin p, ∃ M : ℕ, a i₀ = -(M : ℂ)) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ r * generalized a b w) z =
      (ascPochhammer ℂ n).eval (r - n + 1) * z ^ (r - n) *
        generalized (Fin.cons (r + 1) a) (Fin.cons (r - n + 1) b) z := by
  obtain ⟨R, hR, hzR, hg⟩ := exists_radius_hasSum_generalized a hb z hconv
  have hnr_r : ∀ k : ℕ, (r - n + 1) + k ≠ 0 := fun k hk ↦
    hr ((n : ℤ) - 1 - k) (by omega) (by push_cast; linear_combination hk)
  have hconv' : p + 1 < (q + 1) + 1 ∨ (p + 1 = (q + 1) + 1 ∧ ‖z‖ < 1) ∨
      ∃ i₀ : Fin (p + 1), ∃ M : ℕ, (Fin.cons (r + 1) a : Fin (p + 1) → ℂ) i₀ = -(M : ℂ) := by
    rcases hconv with hpq_lt | ⟨hpq_eq, hz_lt⟩ | ⟨i₀, M, ha⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega, hz_lt⟩)
    · exact Or.inr (Or.inr ⟨Fin.succ i₀, M, by simpa using ha⟩)
  have hrhs_sum := generalized_hasSum_of_conv (Fin.cons (r + 1) a)
    (nonResonantLower_cons hnr_r hb) z hconv'
  have hterm : ∀ k : ℕ,
      (descPochhammer ℂ n).eval (r + k) * generalizedCoeff a b 1 k * z ^ k =
        (ascPochhammer ℂ n).eval (r - n + 1) *
          (generalizedCoeff (Fin.cons (r + 1) a) (Fin.cons (r - n + 1) b) 1 k * z ^ k) := by
    intro k
    have hpoch_ne : (ascPochhammer ℂ k).eval (r - n + 1) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, _, hj⟩
      exact hnr_r j (by linear_combination hj)
    rw [← mul_assoc, generalizedCoeff_shift_branch1 a b hpoch_ne]
  have htsum_eq : (∑' k : ℕ, (descPochhammer ℂ n).eval (r + k) *
        generalizedCoeff a b 1 k * z ^ k) =
      (ascPochhammer ℂ n).eval (r - n + 1) *
        generalized (Fin.cons (r + 1) a) (Fin.cons (r - n + 1) b) z := by
    simpa only [hterm] using (hrhs_sum.mul_left ((ascPochhammer ℂ n).eval (r - n + 1))).tsum_eq
  rw [Complex.iteratedDeriv_cpow_mul_powerSeries hR r n hg hz_slit hzR, htsum_eq]
  ring

/-- Master power-weighted differentiation identity for nonnegative integer exponent `0 ≤ r ≤ n`
on the full convergence disk (including `z = 0`):
`d^n/dz^n [z^r {}_pF_q(a; b; z)] = (n! / (n - r)!) ((a)_{n - r} / (b)_{n - r})`
`{}_{p+1}F_{q+1}(n + 1, a + n - r; n - r + 1, b + n - r; z)`. -/
theorem generalizedDeriv_branch2 {p q : ℕ} (n r : ℕ) (hrn : r ≤ n)
    (a : Fin p → ℂ) {b : Fin q → ℂ} (hb : NonResonantLower b) (z : ℂ)
    (hconv : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1) ∨ ∃ i₀ : Fin p, ∃ M : ℕ, a i₀ = -(M : ℂ)) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ (r : ℂ) * generalized a b w) z =
      ((n ! : ℂ) / ((n - r)! : ℂ)) *
        ((∏ i : Fin p, (ascPochhammer ℂ (n - r)).eval (a i)) /
          (∏ j : Fin q, (ascPochhammer ℂ (n - r)).eval (b j))) *
        generalized (Fin.cons ((n : ℂ) + 1) (fun i ↦ a i + ((n - r : ℕ) : ℂ)))
          (Fin.cons (((n - r : ℕ) : ℂ) + 1) (fun j ↦ b j + ((n - r : ℕ) : ℂ))) z := by
  have hfun : (fun w : ℂ ↦ w ^ (r : ℂ) * generalized a b w) =
      fun w : ℂ ↦ w ^ r * generalized a b w := funext fun w ↦ by rw [Complex.cpow_natCast]
  rw [hfun]
  obtain ⟨R, hR, hzR, hg⟩ := exists_radius_hasSum_generalized a hb z hconv
  rw [Complex.iteratedDeriv_pow_mul_powerSeries hR hrn hg hzR]
  set d : ℕ := n - r
  by_cases ha_prod : (∏ i : Fin p, (ascPochhammer ℂ d).eval (a i)) = 0
  · have hzero : ∀ k : ℕ,
        ((k + n).descFactorial n : ℂ) * generalizedCoeff a b 1 (k + d) * z ^ k = 0 := by
      intro k
      rw [generalizedCoeff_shift_of_nat a hb n d k, ha_prod, zero_div, mul_zero, zero_mul, zero_mul]
    simp only [hzero, tsum_zero, ha_prod, zero_div, mul_zero, zero_mul]
  · have hconv' := conv_shift_of_nat hb n d hconv ha_prod
    have hnr' := nonResonantLower_cons (nonResonantLower_natCast_succ d)
      (nonResonantLower_add_nat hb d)
    have hrhs := generalized_hasSum_of_conv (Fin.cons ((n : ℂ) + 1) (fun i ↦ a i + d)) hnr' z hconv'
    set C₀ : ℂ := ((n ! : ℂ) / (d ! : ℂ)) *
      ((∏ i : Fin p, (ascPochhammer ℂ d).eval (a i)) /
        (∏ j : Fin q, (ascPochhammer ℂ d).eval (b j)))
    have hterm : ∀ k : ℕ,
        ((k + n).descFactorial n : ℂ) * generalizedCoeff a b 1 (k + d) * z ^ k =
          C₀ * (generalizedCoeff (Fin.cons ((n : ℂ) + 1) (fun i ↦ a i + d))
            (Fin.cons ((d : ℂ) + 1) (fun j ↦ b j + d)) 1 k * z ^ k) := by
      intro k
      rw [generalizedCoeff_shift_of_nat a hb n d k]; ring
    simp_rw [hterm]
    exact (hrhs.mul_left C₀).tsum_eq

/-- Master power-weighted differentiation identity for negative integer exponent `r ∈ ℤ_{< 0}`
on the punctured convergence disk (`z ≠ 0`): `d^n/dz^n [z^r {}_pF_q(a; b; z)]` splits into
`(r - n + 1)_n z^{r - n} {}_{p+1}F_{q+1}(r + 1, a; r - n + 1, b; z)` plus the shifted
part `(n! / (n - r)!) ((a)_{n - r} / (b)_{n - r})`
`{}_{p+1}F_{q+1}(n + 1, a + n - r; n - r + 1, b + n - r; z)`. -/
theorem generalizedDeriv_branch3 {p q : ℕ} (n : ℕ) (r : ℤ) (hr : r < 0)
    (a : Fin p → ℂ) {b : Fin q → ℂ} (hb : NonResonantLower b) {z : ℂ} (hz0 : z ≠ 0)
    (hconv : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1) ∨ ∃ i₀ : Fin p, ∃ M : ℕ, a i₀ = -(M : ℂ)) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ (r : ℂ) * generalized a b w) z =
      (ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * z ^ ((r : ℂ) - n) *
          generalized (Fin.cons ((r : ℂ) + 1) a) (Fin.cons ((r : ℂ) - n + 1) b) z +
        ((n ! : ℂ) / ((((n : ℤ) - r).toNat)! : ℂ)) *
          ((∏ i : Fin p, (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval (a i)) /
            (∏ j : Fin q, (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval (b j))) *
          generalized (Fin.cons ((n : ℂ) + 1) (fun i ↦ a i + (((n : ℤ) - r).toNat : ℕ)))
            (Fin.cons ((((n : ℤ) - r).toNat : ℂ) + 1)
              (fun j ↦ b j + (((n : ℤ) - r).toNat : ℕ))) z := by
  have hfun : (fun w : ℂ ↦ w ^ (r : ℂ) * generalized a b w) =
      fun w : ℂ ↦ w ^ r * generalized a b w := funext fun w ↦ by rw [Complex.cpow_intCast]
  rw [hfun]
  obtain ⟨R, hR, hzR, hg⟩ := exists_radius_hasSum_generalized a hb z hconv
  set m : ℕ := (-r).toNat
  set d : ℕ := ((n : ℤ) - r).toNat
  have hm_pos : 1 ≤ m := by omega
  have hr_eq : r = -(m : ℤ) := by omega
  have hd_eq : d = m + n := by omega
  have hs_orig := Complex.hasSum_iteratedDeriv_zpow_mul_powerSeries hR r n hg hz0 hzR
  have hderiv_eq : iteratedDeriv n (fun w : ℂ ↦ w ^ r * generalized a b w) z =
      z ^ (r - (n : ℤ)) * ∑' k : ℕ,
        (descPochhammer ℂ n).eval ((r : ℂ) + k) * generalizedCoeff a b 1 k * z ^ k :=
    Complex.iteratedDeriv_zpow_mul_powerSeries hR r n hg hz0 hzR
  have hsplit := (hs_orig.summable.sum_add_tsum_nat_add (m + n)).symm
  rw [sum_range_add] at hsplit
  have hmid : ∑ j ∈ range n,
      (descPochhammer ℂ n).eval ((r : ℂ) + ((m + j : ℕ) : ℂ)) *
        generalizedCoeff a b 1 (m + j) * z ^ (m + j) = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    have hjn : j < n := mem_range.mp hj
    have harg : (r : ℂ) + ((m + j : ℕ) : ℂ) = (j : ℂ) := by
      rw [hr_eq]; push_cast; ring
    have h0 : (descPochhammer ℂ n).eval (j : ℂ) = 0 := by
      rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_zero_iff_lt.mpr hjn,
        Nat.cast_zero]
    rw [harg, h0, zero_mul, zero_mul]
  have hfirst_sum : z ^ (r - (n : ℤ)) * ∑ k ∈ range m,
      (descPochhammer ℂ n).eval ((r : ℂ) + k) * generalizedCoeff a b 1 k * z ^ k =
      (ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * z ^ ((r : ℂ) - n) *
        generalized (Fin.cons ((r : ℂ) + 1) a) (Fin.cons ((r : ℂ) - n + 1) b) z := by
    have htrunc : generalized (Fin.cons ((r : ℂ) + 1) a) (Fin.cons ((r : ℂ) - n + 1) b) z =
        ∑ k ∈ range m, generalizedCoeff (Fin.cons ((r : ℂ) + 1) a)
          (Fin.cons ((r : ℂ) - n + 1) b) 1 k * z ^ k := by
      have harg_r : (r : ℂ) + 1 = -((m - 1 : ℕ) : ℂ) := by
        rw [hr_eq, Nat.cast_sub hm_pos]; push_cast; ring
      rw [harg_r, generalized_neg_natCast_eq_sum (m - 1), show (m - 1) + 1 = m by omega]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [← harg_r, generalizedCoeff_eq_mul_pow]
    have hz_cpow : z ^ (r - (n : ℤ)) = z ^ ((r : ℂ) - n) := by
      rw [← Complex.cpow_intCast z (r - (n : ℤ))]; push_cast; rfl
    rw [htrunc, hz_cpow, mul_sum, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m := mem_range.mp hk
    have hpoch_ne : (ascPochhammer ℂ k).eval ((r : ℂ) - n + 1) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, hjk, hj⟩
      have hre := congrArg Complex.re hj
      simp only [Complex.neg_re, Complex.add_re, Complex.sub_re, Complex.natCast_re,
        Complex.one_re] at hre
      rw [hr_eq, Int.cast_neg, Int.cast_natCast, Complex.neg_re, Complex.natCast_re] at hre
      have hle : (m : ℝ) + n ≤ 1 + j := by linarith
      have hj_lt : j < m := lt_trans hjk hkm
      have : m + n ≤ 1 + j := by exact_mod_cast hle
      omega
    calc z ^ ((r : ℂ) - n) * ((descPochhammer ℂ n).eval ((r : ℂ) + k) *
            generalizedCoeff a b 1 k * z ^ k)
        = z ^ ((r : ℂ) - n) * (((descPochhammer ℂ n).eval ((r : ℂ) + k) *
            generalizedCoeff a b 1 k) * z ^ k) := by ring
      _ = z ^ ((r : ℂ) - n) * (((ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) *
            generalizedCoeff (Fin.cons ((r : ℂ) + 1) a)
              (Fin.cons ((r : ℂ) - n + 1) b) 1 k) * z ^ k) := by
          rw [generalizedCoeff_shift_branch1 a b hpoch_ne]
      _ = _ := by ring
  have htail_eq : z ^ (r - (n : ℤ)) * ∑' k : ℕ,
      (descPochhammer ℂ n).eval ((r : ℂ) + ((k + (m + n) : ℕ) : ℂ)) *
        generalizedCoeff a b 1 (k + (m + n)) * z ^ (k + (m + n)) =
      ((n ! : ℂ) / (d ! : ℂ)) *
        ((∏ i : Fin p, (ascPochhammer ℂ d).eval (a i)) /
          (∏ j : Fin q, (ascPochhammer ℂ d).eval (b j))) *
        generalized (Fin.cons ((n : ℂ) + 1) (fun i ↦ a i + (d : ℕ)))
          (Fin.cons ((d : ℂ) + 1) (fun j ↦ b j + (d : ℕ))) z := by
    have hpow_z : ∀ k : ℕ, z ^ (r - (n : ℤ)) * z ^ (k + (m + n)) = z ^ k := fun k ↦ by
      have hpow1 : z ^ (r - (n : ℤ)) * z ^ ((m + n : ℕ) : ℤ) = 1 := by
        rw [← zpow_add₀ hz0, hr_eq, show -(m : ℤ) - (n : ℤ) + ((m + n : ℕ) : ℤ) = 0 by omega,
          zpow_zero]
      calc z ^ (r - (n : ℤ)) * z ^ (k + (m + n))
          = (z ^ (r - (n : ℤ)) * z ^ ((m + n : ℕ) : ℤ)) * z ^ k := by
              rw [zpow_natCast, pow_add]; ring
        _ = z ^ k := by rw [hpow1, one_mul]
    have hterm_tail : ∀ k : ℕ,
        z ^ (r - (n : ℤ)) * ((descPochhammer ℂ n).eval ((r : ℂ) + ((k + (m + n) : ℕ) : ℂ)) *
          generalizedCoeff a b 1 (k + (m + n)) * z ^ (k + (m + n))) =
        ((k + n).descFactorial n : ℂ) * generalizedCoeff a b 1 (k + d) * z ^ k := fun k ↦ by
      have harg : (r : ℂ) + ((k + (m + n) : ℕ) : ℂ) = ((k + n : ℕ) : ℂ) := by
        rw [hr_eq]; push_cast; ring
      rw [harg, descPochhammer_eval_eq_descFactorial, hd_eq]
      calc z ^ (r - (n : ℤ)) * (((k + n).descFactorial n : ℂ) *
              generalizedCoeff a b 1 (k + (m + n)) * z ^ (k + (m + n)))
          = ((k + n).descFactorial n : ℂ) * generalizedCoeff a b 1 (k + (m + n)) *
              (z ^ (r - (n : ℤ)) * z ^ (k + (m + n))) := by ring
        _ = ((k + n).descFactorial n : ℂ) * generalizedCoeff a b 1 (k + (m + n)) * z ^ k := by
            rw [hpow_z k]
    rw [← tsum_mul_left]
    simp_rw [hterm_tail]
    by_cases ha_prod : (∏ i : Fin p, (ascPochhammer ℂ d).eval (a i)) = 0
    · have hzero : ∀ k : ℕ,
          ((k + n).descFactorial n : ℂ) * generalizedCoeff a b 1 (k + d) * z ^ k = 0 := fun k ↦ by
        rw [generalizedCoeff_shift_of_nat a hb n d k, ha_prod, zero_div, mul_zero, zero_mul,
          zero_mul]
      simp only [hzero, tsum_zero, ha_prod, zero_div, mul_zero, zero_mul]
    · have hconv' := conv_shift_of_nat hb n d hconv ha_prod
      have hnr' := nonResonantLower_cons (nonResonantLower_natCast_succ d)
        (nonResonantLower_add_nat hb d)
      have hrhs := generalized_hasSum_of_conv (Fin.cons ((n : ℂ) + 1) (fun i ↦ a i + d))
        hnr' z hconv'
      set C₀ : ℂ := ((n ! : ℂ) / (d ! : ℂ)) *
        ((∏ i : Fin p, (ascPochhammer ℂ d).eval (a i)) /
          (∏ j : Fin q, (ascPochhammer ℂ d).eval (b j)))
      have hterm2 : ∀ k : ℕ,
          ((k + n).descFactorial n : ℂ) * generalizedCoeff a b 1 (k + d) * z ^ k =
            C₀ * (generalizedCoeff (Fin.cons ((n : ℂ) + 1) (fun i ↦ a i + d))
              (Fin.cons ((d : ℂ) + 1) (fun j ↦ b j + d)) 1 k * z ^ k) := fun k ↦ by
        rw [generalizedCoeff_shift_of_nat a hb n d k]; ring
      simp_rw [hterm2]
      exact (hrhs.mul_left C₀).tsum_eq
  rw [hderiv_eq, hsplit, hmid, add_zero, mul_add, hfirst_sum, htail_eq]

/-- Overlap identity at `r = n`: the generic and nonnegative-integer branches of the master
power-weighted differentiation identity coincide identically. -/
theorem generalizedDeriv_overlap_eq {p q : ℕ} (n : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) (z : ℂ) :
    (ascPochhammer ℂ n).eval ((n : ℂ) - n + 1) * z ^ ((n : ℂ) - n) *
        generalized (Fin.cons ((n : ℂ) + 1) a) (Fin.cons ((n : ℂ) - n + 1) b) z =
      ((n ! : ℂ) / ((n - n)! : ℂ)) *
        ((∏ i : Fin p, (ascPochhammer ℂ (n - n)).eval (a i)) /
          (∏ j : Fin q, (ascPochhammer ℂ (n - n)).eval (b j))) *
        generalized (Fin.cons ((n : ℂ) + 1) (fun i ↦ a i + ((n - n : ℕ) : ℂ)))
          (Fin.cons (((n - n : ℕ) : ℂ) + 1) (fun j ↦ b j + ((n - n : ℕ) : ℂ))) z := by
  have hpoch1 : (ascPochhammer ℂ n).eval (1 : ℂ) = (n ! : ℂ) := by simp
  simp [hpoch1]

/-- Unified integer-exponent power-weighted differentiation identity on `Complex.slitPlane`
covering `r ≥ n`, `0 ≤ r ≤ n`, and `r < 0`. -/
theorem generalizedDeriv_of_int {p q : ℕ} (n : ℕ) (r : ℤ) (a : Fin p → ℂ) {b : Fin q → ℂ}
    (hb : NonResonantLower b) {z : ℂ} (hz_slit : z ∈ Complex.slitPlane)
    (hconv : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1) ∨ ∃ i₀ : Fin p, ∃ M : ℕ, a i₀ = -(M : ℂ)) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ (r : ℂ) * generalized a b w) z =
      if (n : ℤ) ≤ r then
        (ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * z ^ ((r : ℂ) - n) *
          generalized (Fin.cons ((r : ℂ) + 1) a) (Fin.cons ((r : ℂ) - n + 1) b) z
      else if 0 ≤ r then
        ((n ! : ℂ) / ((n - r.toNat)! : ℂ)) *
          ((∏ i : Fin p, (ascPochhammer ℂ (n - r.toNat)).eval (a i)) /
            (∏ j : Fin q, (ascPochhammer ℂ (n - r.toNat)).eval (b j))) *
          generalized (Fin.cons ((n : ℂ) + 1) (fun i ↦ a i + ((n - r.toNat : ℕ) : ℂ)))
            (Fin.cons (((n - r.toNat : ℕ) : ℂ) + 1) (fun j ↦ b j + ((n - r.toNat : ℕ) : ℂ))) z
      else
        (ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * z ^ ((r : ℂ) - n) *
            generalized (Fin.cons ((r : ℂ) + 1) a) (Fin.cons ((r : ℂ) - n + 1) b) z +
          ((n ! : ℂ) / ((((n : ℤ) - r).toNat)! : ℂ)) *
            ((∏ i : Fin p, (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval (a i)) /
              (∏ j : Fin q, (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval (b j))) *
            generalized (Fin.cons ((n : ℂ) + 1) (fun i ↦ a i + (((n : ℤ) - r).toNat : ℕ)))
              (Fin.cons ((((n : ℤ) - r).toNat : ℂ) + 1)
                (fun j ↦ b j + (((n : ℤ) - r).toNat : ℕ))) z := by
  by_cases hn : (n : ℤ) ≤ r
  · simp only [hn, ↓reduceIte]
    refine generalizedDeriv_branch1 n (r : ℂ) ?_ a hb hz_slit hconv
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
      exact generalizedDeriv_branch2 n r.toNat (by omega) a hb z hconv
    · simp only [h0, ↓reduceIte]
      exact generalizedDeriv_branch3 n r (by omega) a hb (Complex.slitPlane_ne_zero hz_slit) hconv

/-! ### 2. Reduced Generalized Differentiation Identities (`\eqref{Th1-2}`–`\eqref{Th1-5}`) -/

/-- Plain `n`-th derivative of `{}_pF_q(a; b; z)` on the full convergence disk:
`d^n/dz^n {}_pF_q(a; b; z) = ((a)_n / (b)_n) {}_pF_q(a + n; b + n; z)`. -/
theorem generalizedDeriv_plain {p q : ℕ} (n : ℕ) (a : Fin p → ℂ) {b : Fin q → ℂ}
    (hb : NonResonantLower b) (z : ℂ)
    (hconv : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1) ∨ ∃ i₀ : Fin p, ∃ M : ℕ, a i₀ = -(M : ℂ)) :
    iteratedDeriv n (generalized a b) z =
      ((∏ i : Fin p, (ascPochhammer ℂ n).eval (a i)) /
        (∏ j : Fin q, (ascPochhammer ℂ n).eval (b j))) *
        generalized (fun i ↦ a i + n) (fun j ↦ b j + n) z := by
  have hfun : (generalized a b) = fun w : ℂ ↦ w ^ (0 : ℂ) * generalized a b w := by
    ext w; simp
  have hbr := generalizedDeriv_branch2 n 0 (Nat.zero_le n) a hb z hconv
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  simp only [Nat.cast_zero, Nat.sub_zero, div_self hn_ne, one_mul] at hbr
  rw [hfun, hbr, generalized_cancel_nonresonant ((n : ℂ) + 1) _ _ z (fun k ↦ by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨m, _, hm⟩
    exact nonResonantLower_natCast_succ n m (by linear_combination hm))]

/-- Upper-parameter shift differentiation identity on `Complex.slitPlane`:
`d^n/dz^n [z^{a₁ + n - 1} {}_pF_q(a₁, â; b; z)] = (a₁)_n z^{a₁ - 1} {}_pF_q(a₁ + n, â; b; z)`. -/
theorem generalizedDeriv_upper {p q : ℕ} (n : ℕ) (a₁ : ℂ) (aRest : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b) {z : ℂ} (hz_slit : z ∈ Complex.slitPlane)
    (hconv : p + 1 < q + 1 ∨ (p + 1 = q + 1 ∧ ‖z‖ < 1) ∨
      ∃ i₀ : Fin (p + 1), ∃ M : ℕ, (Fin.cons a₁ aRest : Fin (p + 1) → ℂ) i₀ = -(M : ℂ)) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ (a₁ + n - 1) * generalized (Fin.cons a₁ aRest) b w) z =
      (ascPochhammer ℂ n).eval a₁ * z ^ (a₁ - 1) *
        generalized (Fin.cons (a₁ + n) aRest) b z := by
  obtain ⟨R, hR, hzR, hg⟩ := exists_radius_hasSum_generalized (Fin.cons a₁ aRest) hb z hconv
  rw [Complex.iteratedDeriv_cpow_mul_powerSeries hR (a₁ + n - 1) n hg hz_slit hzR,
    show a₁ + (n : ℂ) - 1 - n = a₁ - 1 by ring]
  have hterm : ∀ k : ℕ,
      (descPochhammer ℂ n).eval (a₁ + n - 1 + k) *
          generalizedCoeff (Fin.cons a₁ aRest) b 1 k * z ^ k =
        (ascPochhammer ℂ n).eval a₁ *
          (generalizedCoeff (Fin.cons (a₁ + n) aRest) b 1 k * z ^ k) := fun k ↦ by
    have hdp : (descPochhammer ℂ n).eval (a₁ + n - 1 + k) =
        (ascPochhammer ℂ n).eval (a₁ + k) := by
      rw [descPochhammer_eval_eq_ascPochhammer,
        show a₁ + (n : ℂ) - 1 + k - n + 1 = a₁ + k by ring]
    have hshift : (ascPochhammer ℂ n).eval (a₁ + k) * (ascPochhammer ℂ k).eval a₁ =
        (ascPochhammer ℂ n).eval a₁ * (ascPochhammer ℂ k).eval (a₁ + n) := by
      rw [pochhammer_shift_mul]; ring
    by_cases hbk : (∏ j : Fin q, (ascPochhammer ℂ k).eval (b j)) = 0
    · simp [generalizedCoeff_def, hbk]
    · simp only [generalizedCoeff_def, one_pow, mul_one, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ]
      rw [hdp]
      field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, hbk]
      linear_combination (∏ i : Fin p, (ascPochhammer ℂ k).eval (aRest i)) *
        (z ^ k * hshift)
  simp_rw [hterm]
  by_cases ha_zero : (ascPochhammer ℂ n).eval a₁ = 0
  · simp [ha_zero]
  · have hconv' : p + 1 < q + 1 ∨ (p + 1 = q + 1 ∧ ‖z‖ < 1) ∨
        ∃ i₀ : Fin (p + 1), ∃ M : ℕ,
          (Fin.cons (a₁ + n) aRest : Fin (p + 1) → ℂ) i₀ = -(M : ℂ) := by
      rcases hconv with hpq_lt | ⟨hpq_eq, hz_lt⟩ | ⟨i₀, M, ha⟩
      · exact Or.inl hpq_lt
      · exact Or.inr (Or.inl ⟨hpq_eq, hz_lt⟩)
      · rcases Fin.eq_zero_or_eq_succ i₀ with rfl | ⟨j, rfl⟩
        · simp only [Fin.cons_zero] at ha
          have hnm : n ≤ M := by
            by_contra! hlt
            exact ha_zero (ha ▸ ascPochhammer_eval_neg_natCast_of_lt hlt)
          refine Or.inr (Or.inr ⟨0, M - n, ?_⟩)
          simp only [Fin.cons_zero, ha]
          rw [Nat.cast_sub hnm]; ring
        · exact Or.inr (Or.inr ⟨Fin.succ j, M, by simpa using ha⟩)
    have hrhs := generalized_hasSum_of_conv (Fin.cons (a₁ + n) aRest) hb z hconv'
    rw [(hrhs.mul_left ((ascPochhammer ℂ n).eval a₁)).tsum_eq]
    ring

/-- Integer-exponent upper-parameter shift identity when `a₁ = -(m : ℂ)` (`m : ℕ`), valid
on all of `ℂ \ {0}` (including negative real `z`). -/
theorem generalizedDeriv_upper_of_neg_natCast {p q : ℕ} (n m : ℕ) (aRest : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b) {z : ℂ} (hz0 : z ≠ 0) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ (-(m : ℂ) + n - 1) * generalized (Fin.cons (-(m : ℂ)) aRest) b w) z =
      (ascPochhammer ℂ n).eval (-(m : ℂ)) * z ^ (-(m : ℂ) - 1) *
        generalized (Fin.cons (-(m : ℂ) + n) aRest) b z := by
  have hconv : p + 1 < q + 1 ∨ (p + 1 = q + 1 ∧ ‖z‖ < 1) ∨
      ∃ i₀ : Fin (p + 1), ∃ M : ℕ, (Fin.cons (-(m : ℂ)) aRest : Fin (p + 1) → ℂ) i₀ = -(M : ℂ) :=
    Or.inr (Or.inr ⟨0, m, by simp⟩)
  obtain ⟨R, hR, hzR, hg⟩ :=
    exists_radius_hasSum_generalized (Fin.cons (-(m : ℂ)) aRest) hb z hconv
  let r : ℤ := (n : ℤ) - (m : ℤ) - 1
  have hfun : (fun w : ℂ ↦ w ^ (-(m : ℂ) + n - 1) *
        generalized (Fin.cons (-(m : ℂ)) aRest) b w) =
      fun w : ℂ ↦ w ^ r * generalized (Fin.cons (-(m : ℂ)) aRest) b w := funext fun w ↦ by
    rw [← Complex.cpow_intCast]
    exact congrArg (fun t : ℂ ↦ w ^ t * generalized (Fin.cons (-(m : ℂ)) aRest) b w)
      (by simp only [r]; push_cast; ring)
  have hr_sub : z ^ (r - (n : ℤ)) = z ^ (-(m : ℂ) - 1) := by
    rw [← Complex.cpow_intCast]
    exact congrArg (fun t : ℂ ↦ z ^ t) (by simp only [r]; push_cast; ring)
  rw [hfun, Complex.iteratedDeriv_zpow_mul_powerSeries hR r n hg hz0 hzR, hr_sub]
  have hterm : ∀ k : ℕ,
      (descPochhammer ℂ n).eval ((r : ℂ) + k) *
          generalizedCoeff (Fin.cons (-(m : ℂ)) aRest) b 1 k * z ^ k =
        (ascPochhammer ℂ n).eval (-(m : ℂ)) *
          (generalizedCoeff (Fin.cons (-(m : ℂ) + n) aRest) b 1 k * z ^ k) := fun k ↦ by
    have hdp : (descPochhammer ℂ n).eval ((r : ℂ) + k) =
        (ascPochhammer ℂ n).eval (-(m : ℂ) + k) := by
      rw [descPochhammer_eval_eq_ascPochhammer,
        show (r : ℂ) + k - n + 1 = -(m : ℂ) + k by simp only [r]; push_cast; ring]
    have hshift : (ascPochhammer ℂ n).eval (-(m : ℂ) + k) * (ascPochhammer ℂ k).eval (-(m : ℂ)) =
        (ascPochhammer ℂ n).eval (-(m : ℂ)) * (ascPochhammer ℂ k).eval (-(m : ℂ) + n) := by
      rw [pochhammer_shift_mul]; ring
    by_cases hbk : (∏ j : Fin q, (ascPochhammer ℂ k).eval (b j)) = 0
    · simp [generalizedCoeff_def, hbk]
    · simp only [generalizedCoeff_def, one_pow, mul_one, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ]
      rw [hdp]
      field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, hbk]
      linear_combination (∏ i : Fin p, (ascPochhammer ℂ k).eval (aRest i)) * hshift
  simp_rw [hterm]
  by_cases ha_zero : (ascPochhammer ℂ n).eval (-(m : ℂ)) = 0
  · simp [ha_zero]
  · have hnm : n ≤ m := by
      by_contra! hlt
      exact ha_zero (ascPochhammer_eval_neg_natCast_of_lt hlt)
    have hconv' : p + 1 < q + 1 ∨ (p + 1 = q + 1 ∧ ‖z‖ < 1) ∨
        ∃ i₀ : Fin (p + 1), ∃ M : ℕ,
          (Fin.cons (-(m : ℂ) + n) aRest : Fin (p + 1) → ℂ) i₀ = -(M : ℂ) := by
      refine Or.inr (Or.inr ⟨0, m - n, ?_⟩)
      simp only [Fin.cons_zero]; rw [Nat.cast_sub hnm]; ring
    have hrhs := generalized_hasSum_of_conv (Fin.cons (-(m : ℂ) + n) aRest) hb z hconv'
    rw [(hrhs.mul_left ((ascPochhammer ℂ n).eval (-(m : ℂ)))).tsum_eq]
    ring

/-- Lower-parameter shift differentiation identity in the generic case `b₁ ∉ ℤ_{< n + 1}` on
`Complex.slitPlane`: `d^n/dz^n [z^{b₁ - 1} {}_pF_q(a; b₁, b̂; z)]` equals
`(b₁ - n)_n z^{b₁ - n - 1} {}_pF_q(a; b₁ - n, b̂; z)`. -/
theorem generalizedDeriv_lower_generic {p q : ℕ} (n : ℕ) (a : Fin p → ℂ)
    (b₁ : ℂ) (bRest : Fin q → ℂ) (hb₁ : ∀ k : ℤ, k < (n : ℤ) + 1 → b₁ ≠ k)
    (hbRest : NonResonantLower bRest) {z : ℂ} (hz_slit : z ∈ Complex.slitPlane)
    (hconv : p < (q + 1) + 1 ∨ (p = (q + 1) + 1 ∧ ‖z‖ < 1) ∨
      ∃ i₀ : Fin p, ∃ M : ℕ, a i₀ = -(M : ℂ)) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ (b₁ - 1) * generalized a (Fin.cons b₁ bRest) w) z =
      (ascPochhammer ℂ n).eval (b₁ - n) * z ^ (b₁ - n - 1) *
        generalized a (Fin.cons (b₁ - n) bRest) z := by
  have hb₁_nr : ∀ k : ℕ, b₁ + k ≠ 0 := fun k hk ↦
    hb₁ (-(k : ℤ)) (by omega) (by push_cast; linear_combination hk)
  have hbr := generalizedDeriv_branch1 n (b₁ - 1) (fun k hkn hk ↦
    hb₁ (k + 1) (by omega) (by push_cast; linear_combination hk))
    a (nonResonantLower_cons hb₁_nr hbRest) hz_slit hconv
  rw [show (b₁ - 1) - n + 1 = b₁ - n by ring, show (b₁ - 1) + 1 = b₁ by ring,
    show (b₁ - 1) - n = b₁ - n - 1 by ring] at hbr
  have hb₁_poch : ∀ k : ℕ, (ascPochhammer ℂ k).eval b₁ ≠ 0 := fun k ↦ by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, _, hj⟩
    exact hb₁_nr j (by linear_combination hj)
  rw [hbr, generalized_swap_lower (Fin.cons b₁ a) (b₁ - n) b₁ bRest z,
    generalized_cancel_nonresonant b₁ a (Fin.cons (b₁ - n) bRest) z hb₁_poch]

/-- Lower-parameter shift differentiation identity in the exceptional case `c = 1, ..., n + 1`
on the full convergence disk (including `z = 0`):
`d^n/dz^n [z^{c - 1} {}_pF_q(a; c, b̂; z)]` equals
`(n! / (n + 1 - c)!) ((a)_{n + 1 - c} / (c, b̂)_{n + 1 - c})`
`{}_pF_q(a + n + 1 - c; n + 2 - c, b̂ + n + 1 - c; z)`. -/
theorem generalizedDeriv_lower_exceptional {p q : ℕ} (n c : ℕ) (hc1 : 1 ≤ c) (hcn : c ≤ n + 1)
    (a : Fin p → ℂ) {bRest : Fin q → ℂ} (hbRest : NonResonantLower bRest) (z : ℂ)
    (hconv : p < (q + 1) + 1 ∨ (p = (q + 1) + 1 ∧ ‖z‖ < 1) ∨
      ∃ i₀ : Fin p, ∃ M : ℕ, a i₀ = -(M : ℂ)) :
    iteratedDeriv n
        (fun w : ℂ ↦ w ^ ((c : ℂ) - 1) * generalized a (Fin.cons (c : ℂ) bRest) w) z =
      ((n ! : ℂ) / ((n + 1 - c)! : ℂ)) *
        ((∏ i : Fin p, (ascPochhammer ℂ (n + 1 - c)).eval (a i)) /
          ((ascPochhammer ℂ (n + 1 - c)).eval (c : ℂ) *
            ∏ j : Fin q, (ascPochhammer ℂ (n + 1 - c)).eval (bRest j))) *
        generalized (fun i ↦ a i + ((n + 1 - c : ℕ) : ℂ))
          (Fin.cons ((n + 2 - c : ℕ) : ℂ) (fun j ↦ bRest j + ((n + 1 - c : ℕ) : ℂ))) z := by
  have hc_nr : ∀ k : ℕ, (c : ℂ) + k ≠ 0 := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [show (1 : ℝ) ≤ c by exact_mod_cast hc1, Nat.cast_nonneg (α := ℝ) k]
  have hr_cast : ((c : ℂ) - 1) = ((c - 1 : ℕ) : ℂ) := by rw [Nat.cast_sub hc1]; push_cast; ring
  have hd_eq : n - (c - 1) = n + 1 - c := by omega
  have hbr := generalizedDeriv_branch2 n (c - 1) (by omega) a (nonResonantLower_cons hc_nr hbRest)
    z hconv
  rw [← hr_cast, hd_eq] at hbr
  have hprod_den : (∏ j : Fin (q + 1), (ascPochhammer ℂ (n + 1 - c)).eval
        (Fin.cons (c : ℂ) bRest j)) =
      (ascPochhammer ℂ (n + 1 - c)).eval (c : ℂ) *
        ∏ j : Fin q, (ascPochhammer ℂ (n + 1 - c)).eval (bRest j) := by
    rw [Fin.prod_univ_succ]; simp
  have hvec_b : (fun j : Fin (q + 1) ↦
        (Fin.cons (c : ℂ) bRest : Fin (q + 1) → ℂ) j + ((n + 1 - c : ℕ) : ℂ)) =
      Fin.cons ((n : ℂ) + 1) (fun j ↦ bRest j + ((n + 1 - c : ℕ) : ℂ)) := by
    funext j
    refine Fin.cases ?_ ?_ j
    · have : c + (n + 1 - c) = n + 1 := by omega
      simp only [Fin.cons_zero]
      exact_mod_cast this
    · intro k; simp
  have harg2 : (((n + 1 - c : ℕ) : ℂ) + 1) = ((n + 2 - c : ℕ) : ℂ) := by
    have : (n + 1 - c) + 1 = n + 2 - c := by omega
    exact_mod_cast this
  have hn1_poch : ∀ k : ℕ, (ascPochhammer ℂ k).eval ((n : ℂ) + 1) ≠ 0 := fun k ↦ by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, _, hj⟩
    exact nonResonantLower_natCast_succ n j (by linear_combination hj)
  rw [hbr, hprod_den, hvec_b, harg2,
    generalized_swap_lower (Fin.cons ((n : ℂ) + 1) (fun i ↦ a i + ((n + 1 - c : ℕ) : ℂ)))
      ((n + 2 - c : ℕ) : ℂ) ((n : ℂ) + 1) (fun j ↦ bRest j + ((n + 1 - c : ℕ) : ℂ)) z,
    generalized_cancel_nonresonant ((n : ℂ) + 1) (fun i ↦ a i + ((n + 1 - c : ℕ) : ℂ))
      (Fin.cons ((n + 2 - c : ℕ) : ℂ) (fun j ↦ bRest j + ((n + 1 - c : ℕ) : ℂ))) z hn1_poch]

/-- Overlap identity at `b₁ = n + 1`: the generic and exceptional branches of the
lower-parameter differentiation identity coincide identically. -/
theorem generalizedDeriv_lower_overlap_eq {p q : ℕ} (n : ℕ) (a : Fin p → ℂ) (bRest : Fin q → ℂ)
    (z : ℂ) :
    (ascPochhammer ℂ n).eval (((n + 1 : ℕ) : ℂ) - n) * z ^ (((n + 1 : ℕ) : ℂ) - n - 1) *
        generalized a (Fin.cons (((n + 1 : ℕ) : ℂ) - n) bRest) z =
      ((n ! : ℂ) / ((n + 1 - (n + 1))! : ℂ)) *
        ((∏ i : Fin p, (ascPochhammer ℂ (n + 1 - (n + 1))).eval (a i)) /
          ((ascPochhammer ℂ (n + 1 - (n + 1))).eval ((n + 1 : ℕ) : ℂ) *
            ∏ j : Fin q, (ascPochhammer ℂ (n + 1 - (n + 1))).eval (bRest j))) *
        generalized (fun i ↦ a i + (n + 1 - (n + 1) : ℕ))
          (Fin.cons ((n + 2 - (n + 1) : ℕ) : ℂ)
            (fun j ↦ bRest j + (n + 1 - (n + 1) : ℕ))) z := by
  have h2 : n + 2 - (n + 1) = 1 := by omega
  have hpoch1 : (ascPochhammer ℂ n).eval (1 : ℂ) = (n ! : ℂ) := by simp
  simp [h2, hpoch1]

/-- Unit upper-parameter differentiation identity for `0 ≤ r ≤ n` on the full convergence
disk (including `z = 0`): `d^n/dz^n [z^r {}_pF_q(1, â; b; z)]` equals
`n! ((â)_{n - r} / (b)_{n - r}) {}_pF_q(n + 1, â + n - r; b + n - r; z)`. -/
theorem generalizedDeriv_one_nonneg {p q : ℕ} (n r : ℕ) (hrn : r ≤ n) (aRest : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b) (z : ℂ)
    (hconv : p + 1 < q + 1 ∨ (p + 1 = q + 1 ∧ ‖z‖ < 1) ∨
      ∃ i₀ : Fin (p + 1), ∃ M : ℕ, (Fin.cons (1 : ℂ) aRest : Fin (p + 1) → ℂ) i₀ = -(M : ℂ)) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ (r : ℂ) * generalized (Fin.cons (1 : ℂ) aRest) b w) z =
      (n ! : ℂ) *
        ((∏ i : Fin p, (ascPochhammer ℂ (n - r)).eval (aRest i)) /
          (∏ j : Fin q, (ascPochhammer ℂ (n - r)).eval (b j))) *
        generalized (Fin.cons ((n : ℂ) + 1) (fun i ↦ aRest i + ((n - r : ℕ) : ℂ)))
          (fun j ↦ b j + ((n - r : ℕ) : ℂ)) z := by
  have hbr := generalizedDeriv_branch2 n r hrn (Fin.cons (1 : ℂ) aRest) hb z hconv
  have h1_fac : (ascPochhammer ℂ (n - r)).eval (1 : ℂ) = ((n - r)! : ℂ) := by simp
  have hnum_prod : (∏ i : Fin (p + 1), (ascPochhammer ℂ (n - r)).eval (Fin.cons (1 : ℂ) aRest i)) =
      ((n - r)! : ℂ) * ∏ i : Fin p, (ascPochhammer ℂ (n - r)).eval (aRest i) := by
    rw [Fin.prod_univ_succ]; simp [h1_fac]
  have hvec_a : (fun i : Fin (p + 1) ↦
        (Fin.cons (1 : ℂ) aRest : Fin (p + 1) → ℂ) i + ((n - r : ℕ) : ℂ)) =
      Fin.cons (((n - r : ℕ) : ℂ) + 1) (fun i ↦ aRest i + ((n - r : ℕ) : ℂ)) := by
    funext i; refine Fin.cases (by simp [add_comm]) (fun j ↦ by simp) i
  have hpoch_ne : ∀ k : ℕ, (ascPochhammer ℂ k).eval (((n - r : ℕ) : ℂ) + 1) ≠ 0 := fun k ↦ by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨m, _, hm⟩
    exact nonResonantLower_natCast_succ (n - r) m (by linear_combination hm)
  have hfac_ne : ((n - r)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hbr, hnum_prod, hvec_a,
    generalized_swap_upper ((n : ℂ) + 1) (((n - r : ℕ) : ℂ) + 1)
      (fun i ↦ aRest i + ((n - r : ℕ) : ℂ))
      (Fin.cons (((n - r : ℕ) : ℂ) + 1) (fun j ↦ b j + ((n - r : ℕ) : ℂ))) z,
    generalized_cancel_nonresonant (((n - r : ℕ) : ℂ) + 1) _ _ z hpoch_ne]
  field_simp [hfac_ne]

/-- Unit upper-parameter differentiation identity for `r ∈ ℤ_{< 0}` on the punctured
convergence disk (`z ≠ 0`): `d^n/dz^n [z^r {}_pF_q(1, â; b; z)]` equals
`n! ((â)_{n - r} / (b)_{n - r}) {}_pF_q(n + 1, â + n - r; b + n - r; z)`
`+ (r - n + 1)_n z^{r - n} {}_{p+1}F_{q+1}(r + 1, 1, â; r - n + 1, b; z)`. -/
theorem generalizedDeriv_one_neg {p q : ℕ} (n : ℕ) (r : ℤ) (hr : r < 0) (aRest : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b) {z : ℂ} (hz0 : z ≠ 0)
    (hconv : p + 1 < q + 1 ∨ (p + 1 = q + 1 ∧ ‖z‖ < 1) ∨
      ∃ i₀ : Fin (p + 1), ∃ M : ℕ, (Fin.cons (1 : ℂ) aRest : Fin (p + 1) → ℂ) i₀ = -(M : ℂ)) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ (r : ℂ) * generalized (Fin.cons (1 : ℂ) aRest) b w) z =
      (n ! : ℂ) *
          ((∏ i : Fin p, (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval (aRest i)) /
            (∏ j : Fin q, (ascPochhammer ℂ ((n : ℤ) - r).toNat).eval (b j))) *
          generalized (Fin.cons ((n : ℂ) + 1) (fun i ↦ aRest i + (((n : ℤ) - r).toNat : ℕ)))
            (fun j ↦ b j + (((n : ℤ) - r).toNat : ℕ)) z +
        (ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * z ^ ((r : ℂ) - n) *
          generalized (Fin.cons ((r : ℂ) + 1) (Fin.cons (1 : ℂ) aRest))
            (Fin.cons ((r : ℂ) - n + 1) b) z := by
  set d : ℕ := ((n : ℤ) - r).toNat
  have hbr := generalizedDeriv_branch3 n r hr (Fin.cons (1 : ℂ) aRest) hb hz0 hconv
  have h1_fac : (ascPochhammer ℂ d).eval (1 : ℂ) = (d ! : ℂ) := by simp
  have hnum_prod : (∏ i : Fin (p + 1), (ascPochhammer ℂ d).eval (Fin.cons (1 : ℂ) aRest i)) =
      (d ! : ℂ) * ∏ i : Fin p, (ascPochhammer ℂ d).eval (aRest i) := by
    rw [Fin.prod_univ_succ]; simp [h1_fac]
  have hvec_a : (fun i : Fin (p + 1) ↦
        (Fin.cons (1 : ℂ) aRest : Fin (p + 1) → ℂ) i + (d : ℂ)) =
      Fin.cons ((d : ℂ) + 1) (fun i ↦ aRest i + (d : ℂ)) := by
    funext i; refine Fin.cases (by simp [add_comm]) (fun j ↦ by simp) i
  have hpoch_ne : ∀ k : ℕ, (ascPochhammer ℂ k).eval ((d : ℂ) + 1) ≠ 0 := fun k ↦ by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨m, _, hm⟩
    exact nonResonantLower_natCast_succ d m (by linear_combination hm)
  have hfac_ne : (d ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  change _ = (n ! : ℂ) * ((∏ i : Fin p, (ascPochhammer ℂ d).eval (aRest i)) /
        (∏ j : Fin q, (ascPochhammer ℂ d).eval (b j))) *
      generalized (Fin.cons ((n : ℂ) + 1) (fun i ↦ aRest i + (d : ℕ)))
        (fun j ↦ b j + (d : ℕ)) z + _
  change iteratedDeriv n (fun w : ℂ ↦ w ^ (r : ℂ) * generalized (Fin.cons (1 : ℂ) aRest) b w) z =
      (ascPochhammer ℂ n).eval ((r : ℂ) - n + 1) * z ^ ((r : ℂ) - n) *
          generalized (Fin.cons ((r : ℂ) + 1) (Fin.cons (1 : ℂ) aRest))
            (Fin.cons ((r : ℂ) - n + 1) b) z +
        ((n ! : ℂ) / (d ! : ℂ)) *
          ((∏ i : Fin (p + 1), (ascPochhammer ℂ d).eval (Fin.cons (1 : ℂ) aRest i)) /
            (∏ j : Fin q, (ascPochhammer ℂ d).eval (b j))) *
          generalized (Fin.cons ((n : ℂ) + 1)
              (fun i ↦ (Fin.cons (1 : ℂ) aRest : Fin (p + 1) → ℂ) i + (d : ℕ)))
            (Fin.cons ((d : ℂ) + 1) (fun j ↦ b j + (d : ℕ))) z at hbr
  rw [hbr, hnum_prod, hvec_a,
    generalized_swap_upper ((n : ℂ) + 1) ((d : ℂ) + 1)
      (fun i ↦ aRest i + (d : ℕ)) (Fin.cons ((d : ℂ) + 1) (fun j ↦ b j + (d : ℕ))) z,
    generalized_cancel_nonresonant ((d : ℂ) + 1) _ _ z hpoch_ne, add_comm]
  congr 1
  field_simp [hfac_ne]

/-- Overlap identity at `r = 0`: the `r = 0` specialization of the unit upper-parameter
formula matches the plain `n`-th derivative of `{}_pF_q(1, â; b; z)`. -/
theorem generalizedDeriv_one_overlap_eq {p q : ℕ} (n : ℕ) (aRest : Fin p → ℂ) (b : Fin q → ℂ)
    (z : ℂ) :
    (n ! : ℂ) *
        ((∏ i : Fin p, (ascPochhammer ℂ (n - 0)).eval (aRest i)) /
          (∏ j : Fin q, (ascPochhammer ℂ (n - 0)).eval (b j))) *
        generalized (Fin.cons ((n : ℂ) + 1) (fun i ↦ aRest i + ((n - 0 : ℕ) : ℂ)))
          (fun j ↦ b j + ((n - 0 : ℕ) : ℂ)) z =
      ((∏ i : Fin (p + 1), (ascPochhammer ℂ n).eval (Fin.cons (1 : ℂ) aRest i)) /
          (∏ j : Fin q, (ascPochhammer ℂ n).eval (b j))) *
        generalized (fun i ↦ (Fin.cons (1 : ℂ) aRest : Fin (p + 1) → ℂ) i + (n : ℂ))
          (fun j ↦ b j + (n : ℂ)) z := by
  have h1_fac : (ascPochhammer ℂ n).eval (1 : ℂ) = (n ! : ℂ) := by simp
  have hvec : (fun i : Fin (p + 1) ↦ (Fin.cons (1 : ℂ) aRest : Fin (p + 1) → ℂ) i + (n : ℂ)) =
      Fin.cons ((n : ℂ) + 1) (fun i ↦ aRest i + (n : ℂ)) := by
    funext i; refine Fin.cases ?_ ?_ i <;> simp [add_comm]
  rw [Nat.sub_zero, hvec, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, h1_fac]; ring

/-- Analytic-continuation counterexample to the literal `r = 0` overlap remark for
`\eqref{Th1-5}` (`draft_arXiv.tex:246-249`): in the standing domain `p, q, n ∈ ℤ_{≥ 1}` (`p = 2`,
`q = 1`, `n = 1`, `a₂ = 2`, `b₁ = 1`, `z = 1 / 2`), the first line of `\eqref{Th1-5}` at `r = 0`
equals `16`, whereas the analytic continuation of the second line for `0 < ‖r‖ < 1 / 2` equals
`(16 - 4 * r) + (8 * r * (1 / 2 : ℂ) ^ r + 16 * (1 / 2 : ℂ) ^ r)`, which tends to `32 ≠ 16` as
`r → 0`. -/
theorem generalizedDeriv_one_zero_limit_counterexample :
    let aRest : Fin 1 → ℂ := ![2]
    let b : Fin 1 → ℂ := ![1]
    let z : ℂ := (1 / 2 : ℂ)
    let line1AtZero : ℂ :=
      ((1 : ℕ)! : ℂ) *
        ((∏ i : Fin 1, (ascPochhammer ℂ (1 - 0)).eval (aRest i)) /
          (∏ j : Fin 1, (ascPochhammer ℂ (1 - 0)).eval (b j))) *
        generalized (Fin.cons ((1 : ℂ) + 1) (fun i ↦ aRest i + ((1 - 0 : ℕ) : ℂ)))
          (fun j ↦ b j + ((1 - 0 : ℕ) : ℂ)) z
    let line2Analytic : ℂ → ℂ := fun r ↦
      ((1 : ℕ)! : ℂ) *
        ((∏ i : Fin 1, Complex.Gamma (aRest i + ((1 : ℂ) - r)) / Complex.Gamma (aRest i)) /
          (∏ j : Fin 1, Complex.Gamma (b j + ((1 : ℂ) - r)) / Complex.Gamma (b j))) *
        generalized (Fin.cons ((1 : ℂ) + 1) (fun i ↦ aRest i + ((1 : ℂ) - r)))
          (fun j ↦ b j + ((1 : ℂ) - r)) z +
      (ascPochhammer ℂ 1).eval (r - 1 + 1) * z ^ (r - 1) *
        generalized (Fin.cons (r + 1) (Fin.cons (1 : ℂ) aRest))
          (Fin.cons (r - 1 + 1) b) z
    NonResonantLower b ∧
      line1AtZero = 16 ∧
      (∀ r : ℂ, ‖r‖ < 1 / 2 → r ≠ 0 →
        line2Analytic r = (16 - 4 * r) + (8 * r * z ^ r + 16 * z ^ r)) ∧
      Tendsto (fun r : ℂ ↦ (16 - 4 * r) + (8 * r * z ^ r + 16 * z ^ r)) (𝓝[≠] 0) (𝓝 32) ∧
      (32 : ℂ) ≠ 16 := by
  intro aRest b z line1AtZero line2Analytic
  have hb_nr : NonResonantLower b := by
    intro j m hm
    fin_cases j
    change (1 : ℂ) + m = 0 at hm
    have hre := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hgeom_sum : HasSum (fun k : ℕ ↦ z ^ k) 2 := by
    have hs := hasSum_geometric_of_norm_lt_one (show ‖z‖ < 1 by norm_num [z])
    convert hs using 1
    norm_num [z]
  have hgeom_mul_sum : HasSum (fun k : ℕ ↦ (k : ℂ) * z ^ k) 2 := by
    have hs := hasSum_coe_mul_geometric_of_norm_lt_one (show ‖z‖ < 1 by norm_num [z])
    convert hs using 1
    norm_num [z]
  have hgeom2_sum : HasSum (fun k : ℕ ↦ ((k : ℂ) + 1) * z ^ k) 4 := by
    have hadd := hgeom_mul_sum.add hgeom_sum
    have hfun : (fun k : ℕ ↦ (k : ℂ) * z ^ k + z ^ k) = fun k : ℕ ↦ ((k : ℂ) + 1) * z ^ k := by
      ext k; ring
    rw [hfun] at hadd
    convert hadd using 1
    norm_num
  have hgeom3_summable : Summable (fun k : ℕ ↦ ((k : ℂ) + 1) * ((k : ℂ) + 2) * z ^ k) := by
    have hpoly_le : ∀ k : ℕ, ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ 8 * (3 / 2 : ℝ) ^ k := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        rcases le_or_gt k 3 with hk3 | hk3
        · interval_cases k <;> norm_num
        · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
          have hm : ((m : ℝ) + 1) * ((m : ℝ) + 2) ≤ 8 * (3 / 2 : ℝ) ^ m := ih m (by omega)
          have hstep : ((m : ℝ) + 2) * ((m : ℝ) + 3) ≤
              (3 / 2 : ℝ) * (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
            have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
            nlinarith
          calc (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2)
              = ((m : ℝ) + 2) * ((m : ℝ) + 3) := by push_cast; ring
            _ ≤ (3 / 2 : ℝ) * (((m : ℝ) + 1) * ((m : ℝ) + 2)) := hstep
            _ ≤ (3 / 2 : ℝ) * (8 * (3 / 2 : ℝ) ^ m) := by linarith
            _ = 8 * (3 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num)
      (show (3 / 4 : ℝ) < 1 by norm_num)).mul_left 8) fun k ↦ ?_
    have hnorm : ‖((k : ℂ) + 1) * ((k : ℂ) + 2) * z ^ k‖ =
        ((k : ℝ) + 1) * ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k := by
      rw [norm_mul, norm_mul, norm_pow]
      have h1 : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
        rw [show (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      have h2 : ‖(k : ℂ) + 2‖ = (k : ℝ) + 2 := by
        rw [show (k : ℂ) + 2 = (((k : ℝ) + 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      have hz_norm : ‖z‖ = (1 / 2 : ℝ) := by norm_num [z]
      rw [h1, h2, hz_norm]
    rw [hnorm]
    calc ((k : ℝ) + 1) * ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k
        ≤ (8 * (3 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ k := by
          exact mul_le_mul_of_nonneg_right (hpoly_le k) (by positivity)
      _ = 8 * (3 / 4 : ℝ) ^ k := by
          rw [mul_assoc, ← mul_pow]; norm_num
  have hgeom3_sum : HasSum (fun k : ℕ ↦ ((k : ℂ) + 1) * ((k : ℂ) + 2) * z ^ k) 16 := by
    set L : ℂ := ∑' k : ℕ, ((k : ℂ) + 1) * ((k : ℂ) + 2) * z ^ k
    have hL : HasSum (fun k : ℕ ↦ ((k : ℂ) + 1) * ((k : ℂ) + 2) * z ^ k) L :=
      hgeom3_summable.hasSum
    have hshift : HasSum (fun k : ℕ ↦ ((k : ℂ) + 2) * ((k : ℂ) + 3) * z ^ (k + 1)) (L - 2) := by
      have h1 := (hasSum_nat_add_iff' 1
        (f := fun k : ℕ ↦ ((k : ℂ) + 1) * ((k : ℂ) + 2) * z ^ k)).mpr hL
      have h1' : HasSum (fun k : ℕ ↦ ((k : ℂ) + 2) * ((k : ℂ) + 3) * z ^ (k + 1))
          (L - ∑ i ∈ range 1, ((i : ℂ) + 1) * ((i : ℂ) + 2) * z ^ i) :=
        h1.congr_fun fun k ↦ by push_cast; ring
      convert h1' using 1
      simp
    have hshift2 : HasSum (fun k : ℕ ↦ ((k : ℂ) + 2) * ((k : ℂ) + 3) * z ^ k) (2 * L - 4) := by
      have hm : HasSum (fun k : ℕ ↦ ((k : ℂ) + 2) * ((k : ℂ) + 3) * z ^ k) (2 * (L - 2)) :=
        (hshift.mul_left (2 : ℂ)).congr_fun fun k ↦ by
          dsimp only [z]
          rw [pow_succ]
          ring
      rwa [show 2 * (L - 2) = 2 * L - 4 by ring] at hm
    have hdiff := hshift2.sub hL
    have hlin : HasSum (fun k : ℕ ↦ 2 * (((k : ℂ) + 1) * z ^ k + z ^ k)) 12 := by
      convert (hgeom2_sum.add hgeom_sum).mul_left (2 : ℂ) using 1
      norm_num
    have h_eq : (2 * L - 4) - L = 12 := by
      refine hdiff.unique (hlin.congr_fun fun k ↦ ?_)
      ring
    have hL16 : L = 16 := by linear_combination h_eq
    rwa [← hL16]
  have hkmul_sum : HasSum (fun k : ℕ ↦ (k : ℂ) * ((k : ℂ) + 1) * z ^ k) 8 := by
    have hs : HasSum (fun k : ℕ ↦ (k : ℂ) * ((k : ℂ) + 1) * z ^ k) (16 - 2 * 4) :=
      (hgeom3_sum.sub (hgeom2_sum.mul_left (2 : ℂ))).congr_fun fun k ↦ by ring
    rwa [show (16 : ℂ) - 2 * 4 = 8 by norm_num] at hs
  have hpoch2 : ∀ k : ℕ, (ascPochhammer ℂ k).eval (2 : ℂ) = (((k + 1)! : ℕ) : ℂ) := by
    intro k
    induction k with
    | zero => simp
    | succ m ihm =>
      rw [ascPochhammer_succ_eval, ihm, show (m + 1 + 1)! = (m + 1 + 1) * (m + 1)! from
        Nat.factorial_succ (m + 1)]
      push_cast; ring
  have hpoch2_eq : ∀ k : ℕ, (ascPochhammer ℂ k).eval (2 : ℂ) = ((k : ℂ) + 1) * (k ! : ℂ) := by
    intro k
    rw [hpoch2 k, Nat.factorial_succ]
    push_cast; ring
  have hline1_F : generalized (Fin.cons ((1 : ℂ) + 1) (fun i ↦ aRest i + ((1 - 0 : ℕ) : ℂ)))
      (fun j ↦ b j + ((1 - 0 : ℕ) : ℂ)) z = 8 := by
    rw [generalized_def]
    have hcoeff : ∀ k : ℕ,
        generalizedCoeff (Fin.cons ((1 : ℂ) + 1) (fun i ↦ aRest i + ((1 - 0 : ℕ) : ℂ)))
            (fun j ↦ b j + ((1 - 0 : ℕ) : ℂ)) z k =
          (((k : ℂ) + 1) * ((k : ℂ) + 2) * z ^ k) / 2 := by
      intro k
      have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hpoch3 : (ascPochhammer ℂ k).eval (3 : ℂ) = (((k + 2)! : ℕ) : ℂ) / 2 := by
        have h1 := ascPochhammer_eval_add 1 k (2 : ℂ)
        rw [Nat.add_comm 1 k, ascPochhammer_one, Polynomial.eval_X, Nat.cast_one,
          show (2 : ℂ) + 1 = 3 by norm_num, hpoch2 (k + 1),
          show k + 1 + 1 = k + 2 by omega] at h1
        rw [eq_div_iff (by norm_num)]
        linear_combination h1.symm
      have hk2_fac : (((k + 2)! : ℕ) : ℂ) = ((k : ℂ) + 2) * ((k : ℂ) + 1) * (k ! : ℂ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      simp only [generalizedCoeff_def, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.cons_zero,
        Fin.cons_succ, Matrix.cons_val_zero, Nat.sub_zero, Nat.cast_one, mul_one, aRest, b,
        show (1 : ℂ) + 1 = 2 by norm_num, show (2 : ℂ) + 1 = 3 by norm_num, hpoch2_eq k, hpoch3,
        hk2_fac]
      have hk1_ne : (k : ℂ) + 1 ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) k]
      field_simp [hk_ne, hk1_ne]
    simp_rw [hcoeff]
    have hdiv := hgeom3_sum.div_const (2 : ℂ)
    convert hdiv.tsum_eq using 1
    norm_num
  have hline1 : line1AtZero = 16 := by
    dsimp only [line1AtZero]
    rw [hline1_F]
    simp only [Nat.sub_zero, Nat.factorial_one, Nat.cast_one, Fin.prod_univ_one,
      ascPochhammer_one, Polynomial.eval_X, Matrix.cons_val_zero, aRest, b, div_one, one_mul]
    norm_num
  refine ⟨hb_nr, hline1, ?_, ?_, by norm_num⟩
  · intro r hr_norm hr0
    have hr_re_lt : r.re < 1 / 2 := (Complex.re_le_norm r).trans_lt hr_norm
    have h2r_re : 0 < (2 - r).re := by
      simp only [Complex.sub_re, Complex.re_ofNat]
      linarith
    have h2r_ne : (2 : ℂ) - r ≠ 0 := Complex.slitPlane_ne_zero (Or.inl h2r_re)
    have hG2r_ne : Complex.Gamma (2 - r) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h2r_re
    have hr_nr : ∀ k : ℕ, r + k ≠ 0 := by
      intro k hk
      cases k with
      | zero => exact hr0 (by simpa using hk)
      | succ k =>
        have hnr : ‖r + ((k + 1 : ℕ) : ℂ)‖ = 0 := by rw [hk, norm_zero]
        have hlb : 1 / 2 < ‖r + ((k + 1 : ℕ) : ℂ)‖ := by
          have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
          have hre : 1 / 2 < (r + ((k + 1 : ℕ) : ℂ)).re := by
            have hrb : -(1 / 2 : ℝ) < r.re := by
              linarith [neg_le_abs r.re, Complex.abs_re_le_norm r]
            simp only [Complex.add_re, Complex.natCast_re]
            linarith
          exact hre.trans_le (Complex.re_le_norm _)
        linarith
    have h2r_nr : ∀ k : ℕ, (2 - r) + k ≠ 0 := by
      intro k hk
      have hre := congrArg Complex.re hk
      simp only [Complex.add_re, Complex.sub_re, Complex.re_ofNat, Complex.natCast_re,
        Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2r_poch_ne : ∀ k : ℕ, (ascPochhammer ℂ k).eval (2 - r) ≠ 0 := fun k ↦ by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, _, hj⟩
      exact h2r_nr j (by linear_combination hj)
    have hpoch_ratio : ∀ k : ℕ, (ascPochhammer ℂ k).eval (r + 1) / (ascPochhammer ℂ k).eval r =
        (r + k) / r := by
      intro k
      have hrk_ne : (ascPochhammer ℂ k).eval r ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]
        rintro ⟨j, _, hj⟩
        exact hr_nr j (by linear_combination hj)
      have hshift : (ascPochhammer ℂ k).eval (r + 1) * r =
          (r + k) * (ascPochhammer ℂ k).eval r := by
        have h1 := ascPochhammer_succ_left ℂ k
        have h2 := ascPochhammer_succ_eval k r
        have hev := congrArg (Polynomial.eval r) h1
        simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_one] at hev
        rw [h2] at hev
        linear_combination -hev
      rw [div_eq_div_iff hrk_ne hr0]
      exact hshift
    have hterm1_sum : HasSum
        (fun k : ℕ ↦ (2 - r) * generalizedCoeff (Fin.cons ((1 : ℂ) + 1) (fun i ↦ aRest i + (1 - r)))
          (fun j ↦ b j + (1 - r)) z k)
        (16 - 4 * r) := by
      have hcoeff1 : ∀ k : ℕ,
          (2 - r) * generalizedCoeff (Fin.cons ((1 : ℂ) + 1) (fun i ↦ aRest i + (1 - r)))
              (fun j ↦ b j + (1 - r)) z k =
            ((k : ℂ) + 1) * ((k : ℂ) + 2) * z ^ k - r * (((k : ℂ) + 1) * z ^ k) := by
        intro k
        have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        have h2rk_ne : (ascPochhammer ℂ k).eval (2 - r) ≠ 0 := h2r_poch_ne k
        have hshift_r : (2 - r) * (ascPochhammer ℂ k).eval (3 - r) =
            (ascPochhammer ℂ k).eval (2 - r) * (2 - r + k) := by
          have h1 := ascPochhammer_succ_left ℂ k
          have h2 := ascPochhammer_succ_eval k (2 - r)
          have hev := congrArg (Polynomial.eval (2 - r)) h1
          simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
            Polynomial.eval_add, Polynomial.eval_one] at hev
          rw [h2] at hev
          rw [show (2 : ℂ) - r + 1 = 3 - r by ring] at hev
          linear_combination -hev
        simp only [generalizedCoeff_def, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.cons_zero,
          Fin.cons_succ, Matrix.cons_val_zero, mul_one, aRest, b,
          show (1 : ℂ) + 1 = 2 by norm_num, show (2 : ℂ) + (1 - r) = 3 - r by ring,
          show (1 : ℂ) + (1 - r) = 2 - r by ring, hpoch2_eq k]
        field_simp [hk_ne, h2rk_ne]
        rw [hshift_r]
        ring
      simp_rw [hcoeff1]
      have hlin := hgeom3_sum.sub (hgeom2_sum.mul_left r)
      convert hlin using 1
      ring
    have hgamma_ratio :
        ((∏ i : Fin 1, Complex.Gamma (aRest i + ((1 : ℂ) - r)) / Complex.Gamma (aRest i)) /
          (∏ j : Fin 1, Complex.Gamma (b j + ((1 : ℂ) - r)) / Complex.Gamma (b j))) =
          2 - r := by
      have hG2 : Complex.Gamma (2 : ℂ) = 1 := by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one 1 one_ne_zero,
          Complex.Gamma_one, mul_one]
      simp only [Fin.prod_univ_one, Matrix.cons_val_zero, aRest, b,
        show (2 : ℂ) + (1 - r) = (2 - r) + 1 by ring,
        show (1 : ℂ) + (1 - r) = 2 - r by ring, hG2, Complex.Gamma_one, div_one]
      rw [Complex.Gamma_add_one (2 - r) h2r_ne]
      field_simp [hG2r_ne]
    have h2F1_sum : HasSum
        (fun k : ℕ ↦ generalizedCoeff (Fin.cons (r + 1) (Fin.cons (1 : ℂ) aRest))
          (Fin.cons (r - 1 + 1) b) z k)
        (4 + 8 / r) := by
      have hcoeff2 : ∀ k : ℕ,
          generalizedCoeff (Fin.cons (r + 1) (Fin.cons (1 : ℂ) aRest))
              (Fin.cons (r - 1 + 1) b) z k =
            ((k : ℂ) + 1) * z ^ k + (1 / r) * ((k : ℂ) * ((k : ℂ) + 1) * z ^ k) := by
        intro k
        have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        simp only [generalizedCoeff_def, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.cons_zero,
          Fin.cons_succ, Matrix.cons_val_zero, mul_one, aRest, b, ascPochhammer_eval_one,
          show r - 1 + 1 = r by ring, hpoch2_eq k]
        rw [show ((ascPochhammer ℂ k).eval (r + 1) * ((k ! : ℂ) * (((k : ℂ) + 1) * (k ! : ℂ))) *
                z ^ k) /
              ((k ! : ℂ) * ((ascPochhammer ℂ k).eval r * (k ! : ℂ))) =
            ((ascPochhammer ℂ k).eval (r + 1) / (ascPochhammer ℂ k).eval r) *
              (((k : ℂ) + 1) * z ^ k) by field_simp [hk_ne]]
        rw [hpoch_ratio k]
        field_simp [hr0]
      simp_rw [hcoeff2]
      have hlin := hgeom2_sum.add (hkmul_sum.mul_left (1 / r))
      convert hlin using 1
      ring
    dsimp only [line2Analytic]
    rw [hgamma_ratio, Nat.factorial_one, Nat.cast_one, one_mul, generalized_def, generalized_def,
      ← tsum_mul_left, hterm1_sum.tsum_eq, h2F1_sum.tsum_eq]
    simp only [ascPochhammer_one, Polynomial.eval_X, show r - 1 + 1 = r by ring]
    have hpow_z : z ^ r = (1 / 2 : ℂ) * z ^ (r - 1) := by
      have hz0 : z ≠ 0 := by norm_num [z]
      conv_lhs => rw [show r = 1 + (r - 1) by ring, Complex.cpow_add 1 (r - 1) hz0,
        Complex.cpow_one]
    rw [hpow_z]
    field_simp [hr0]
    ring
  · have hlim_pow0 : Tendsto (fun r : ℂ ↦ z ^ r) (𝓝[≠] 0) (𝓝 (z ^ (0 : ℂ))) :=
      (ContinuousAt.cpow continuousAt_const continuousAt_id
        (Or.inl (by norm_num [z]))).tendsto.mono_left nhdsWithin_le_nhds
    have hlim_id : Tendsto (fun r : ℂ ↦ r) (𝓝[≠] 0) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    have hcomb := ((tendsto_const_nhds (x := (16 : ℂ))).sub
        ((tendsto_const_nhds (x := (4 : ℂ))).mul hlim_id)).add
      ((((tendsto_const_nhds (x := (8 : ℂ))).mul hlim_id).mul hlim_pow0).add
        ((tendsto_const_nhds (x := (16 : ℂ))).mul hlim_pow0))
    convert hcomb using 1
    norm_num [z]

/-! ### 3. Improved Gauss `{}_2F_1` Identity (`\eqref{Th1-4-old}`, `\eqref{Th1-4-sp}`) -/

private lemma gauss_conv_of_args (a b z : ℂ)
    (hz : ‖z‖ < 1 ∨ (∃ M : ℕ, a = -(M : ℂ)) ∨ (∃ M : ℕ, b = -(M : ℂ))) :
    2 < 1 + 1 ∨ (2 = 1 + 1 ∧ ‖z‖ < 1) ∨
      ∃ i₀ : Fin 2, ∃ M : ℕ, (![a, b] : Fin 2 → ℂ) i₀ = -(M : ℂ) := by
  rcases hz with hz1 | ⟨M, ha⟩ | ⟨M, hb⟩
  · exact Or.inr (Or.inl ⟨rfl, hz1⟩)
  · exact Or.inr (Or.inr ⟨0, M, by simpa using ha⟩)
  · exact Or.inr (Or.inr ⟨1, M, by simpa using hb⟩)

/-- Classical `{}_2F_1` lower-parameter differentiation identity for `c ∉ ℤ_{< n + 1}` on
`Complex.slitPlane`. -/
theorem gaussDeriv_lower_old (n : ℕ) (a b c : ℂ) (hc : ∀ k : ℤ, k < (n : ℤ) + 1 → c ≠ k)
    {z : ℂ} (hz_slit : z ∈ Complex.slitPlane)
    (hz : ‖z‖ < 1 ∨ (∃ M : ℕ, a = -(M : ℂ)) ∨ (∃ M : ℕ, b = -(M : ℂ))) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ (c - 1) * ordinaryHypergeometric a b c w) z =
      (ascPochhammer ℂ n).eval (c - n) * z ^ (c - n - 1) *
        ordinaryHypergeometric a b (c - n) z := by
  have hfun : (fun w : ℂ ↦ w ^ (c - 1) * ordinaryHypergeometric a b c w) =
      fun w : ℂ ↦ w ^ (c - 1) * generalized ![a, b] (Fin.cons c ![]) w := by
    ext w
    rw [show Fin.cons c (![] : Fin 0 → ℂ) = ![c] by funext j; fin_cases j; rfl,
      generalized_two_one_eq]
  have hbRest : NonResonantLower (![] : Fin 0 → ℂ) := fun j ↦ Fin.elim0 j
  have h := generalizedDeriv_lower_generic n ![a, b] c ![] hc hbRest hz_slit
    (gauss_conv_of_args a b z hz)
  rw [show Fin.cons (c - n) (![] : Fin 0 → ℂ) = ![c - n] by funext j; fin_cases j; rfl,
    generalized_two_one_eq] at h
  rwa [hfun]

/-- Exceptional `{}_2F_1` lower-parameter differentiation identity for `c = 1, 2, ..., n + 1`
on `‖z‖ < 1` (or terminating), including `z = 0`. -/
theorem gaussDeriv_lower_exceptional (n c : ℕ) (hc1 : 1 ≤ c) (hcn : c ≤ n + 1) (a b z : ℂ)
    (hz : ‖z‖ < 1 ∨ (∃ M : ℕ, a = -(M : ℂ)) ∨ (∃ M : ℕ, b = -(M : ℂ))) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ ((c : ℂ) - 1) * ordinaryHypergeometric a b (c : ℂ) w) z =
      ((n ! : ℂ) / ((n + 1 - c)! : ℂ)) *
        ((ascPochhammer ℂ (n + 1 - c)).eval a * (ascPochhammer ℂ (n + 1 - c)).eval b /
          (ascPochhammer ℂ (n + 1 - c)).eval (c : ℂ)) *
        ordinaryHypergeometric (a + (n + 1 - c : ℕ)) (b + (n + 1 - c : ℕ))
          (n + 2 - c : ℕ) z := by
  have hfun : (fun w : ℂ ↦ w ^ ((c : ℂ) - 1) * ordinaryHypergeometric a b (c : ℂ) w) =
      fun w : ℂ ↦ w ^ ((c : ℂ) - 1) * generalized ![a, b] (Fin.cons (c : ℂ) ![]) w := by
    ext w
    rw [show Fin.cons (c : ℂ) (![] : Fin 0 → ℂ) = ![(c : ℂ)] by funext j; fin_cases j; rfl,
      generalized_two_one_eq]
  have hbRest : NonResonantLower (![] : Fin 0 → ℂ) := fun j ↦ Fin.elim0 j
  have h := generalizedDeriv_lower_exceptional n c hc1 hcn ![a, b] hbRest z
    (gauss_conv_of_args a b z hz)
  have hvec_a : (fun i : Fin 2 ↦ (![a, b] : Fin 2 → ℂ) i + ((n + 1 - c : ℕ) : ℂ)) =
      ![a + (n + 1 - c : ℕ), b + (n + 1 - c : ℕ)] := by
    funext i; fin_cases i <;> rfl
  have hvec_b : Fin.cons ((n + 2 - c : ℕ) : ℂ)
        (fun j : Fin 0 ↦ (![] : Fin 0 → ℂ) j + ((n + 1 - c : ℕ) : ℂ)) =
      ![((n + 2 - c : ℕ) : ℂ)] := by
    funext j; fin_cases j; rfl
  rw [Fin.prod_univ_two, Fin.prod_univ_zero, mul_one, hvec_a, hvec_b,
    generalized_two_one_eq] at h
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, hfun] using h

/-- Overlap identity at `c = n + 1`: the generic and exceptional branches of the `{}_2F_1`
lower-parameter differentiation identity coincide. -/
theorem gaussDeriv_lower_overlap_eq (n : ℕ) (a b z : ℂ) :
    (ascPochhammer ℂ n).eval (((n + 1 : ℕ) : ℂ) - n) * z ^ (((n + 1 : ℕ) : ℂ) - n - 1) *
        ordinaryHypergeometric a b (((n + 1 : ℕ) : ℂ) - n) z =
      ((n ! : ℂ) / ((n + 1 - (n + 1))! : ℂ)) *
        ((ascPochhammer ℂ (n + 1 - (n + 1))).eval a *
          (ascPochhammer ℂ (n + 1 - (n + 1))).eval b /
          (ascPochhammer ℂ (n + 1 - (n + 1))).eval ((n + 1 : ℕ) : ℂ)) *
        ordinaryHypergeometric (a + (n + 1 - (n + 1) : ℕ)) (b + (n + 1 - (n + 1) : ℕ))
          (n + 2 - (n + 1) : ℕ) z := by
  have h2 : n + 2 - (n + 1) = 1 := by omega
  have hpoch1 : (ascPochhammer ℂ n).eval (1 : ℂ) = (n ! : ℂ) := by simp
  simp [h2, hpoch1]

/-- Complete `{}_2F_1` lower-parameter differentiation identity combining the generic branch
(`c ∉ ℤ_{< n + 1}`) and the exceptional integer branch (`c = 1, 2, ..., n + 1`). -/
theorem gaussDeriv_lower_sp (n : ℕ) (a b c : ℂ) {z : ℂ} (hz_slit : z ∈ Complex.slitPlane)
    (hz : ‖z‖ < 1 ∨ (∃ M : ℕ, a = -(M : ℂ)) ∨ (∃ M : ℕ, b = -(M : ℂ))) :
    ((∀ k : ℤ, k < (n : ℤ) + 1 → c ≠ k) →
      iteratedDeriv n (fun w : ℂ ↦ w ^ (c - 1) * ordinaryHypergeometric a b c w) z =
        (ascPochhammer ℂ n).eval (c - n) * z ^ (c - n - 1) *
          ordinaryHypergeometric a b (c - n) z) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ n + 1 → c = (k : ℂ) →
      iteratedDeriv n (fun w : ℂ ↦ w ^ (c - 1) * ordinaryHypergeometric a b c w) z =
        ((n ! : ℂ) / ((n + 1 - k)! : ℂ)) *
          ((ascPochhammer ℂ (n + 1 - k)).eval a * (ascPochhammer ℂ (n + 1 - k)).eval b /
            (ascPochhammer ℂ (n + 1 - k)).eval c) *
          ordinaryHypergeometric (a + (n + 1 - k : ℕ)) (b + (n + 1 - k : ℕ))
            (n + 2 - k : ℕ) z) := by
  refine ⟨fun hc ↦ gaussDeriv_lower_old n a b c hc hz_slit hz, ?_⟩
  intro k hk1 hkn hck
  subst hck
  exact gaussDeriv_lower_exceptional n k hk1 hkn a b z hz

/-- Piecewise positive-integer `{}_2F_1` lower-parameter differentiation identity for
`1 ≤ c`. -/
theorem gaussDeriv_lower_sp_of_nat (n c : ℕ) (hc1 : 1 ≤ c) (a b : ℂ) {z : ℂ}
    (hz_slit : z ∈ Complex.slitPlane)
    (hz : ‖z‖ < 1 ∨ (∃ M : ℕ, a = -(M : ℂ)) ∨ (∃ M : ℕ, b = -(M : ℂ))) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ ((c : ℂ) - 1) * ordinaryHypergeometric a b (c : ℂ) w) z =
      if c ≤ n + 1 then
        ((n ! : ℂ) / ((n + 1 - c)! : ℂ)) *
          ((ascPochhammer ℂ (n + 1 - c)).eval a * (ascPochhammer ℂ (n + 1 - c)).eval b /
            (ascPochhammer ℂ (n + 1 - c)).eval (c : ℂ)) *
          ordinaryHypergeometric (a + (n + 1 - c : ℕ)) (b + (n + 1 - c : ℕ))
            (n + 2 - c : ℕ) z
      else
        (ascPochhammer ℂ n).eval ((c : ℂ) - n) * z ^ ((c : ℂ) - n - 1) *
          ordinaryHypergeometric a b ((c : ℂ) - n) z := by
  by_cases hcn : c ≤ n + 1
  · simp only [hcn, ↓reduceIte]
    exact gaussDeriv_lower_exceptional n c hc1 hcn a b z hz
  · simp only [hcn, ↓reduceIte]
    refine gaussDeriv_lower_old n a b (c : ℂ) ?_ hz_slit hz
    intro k hk heq
    have hre := congrArg Complex.re heq
    simp only [Complex.natCast_re, Complex.intCast_re] at hre
    have hcz : (c : ℤ) = k := by exact_mod_cast hre
    omega

/-- Non-vacuity witness in the exceptional regime (`c = 1, 2, 3, 4`) at `n = 4`, `a = 1/2`,
`b = 2/3`, and `z = 1/3`. -/
theorem gaussDeriv_table1_exceptional_witness {c : ℕ} (hc1 : 1 ≤ c) (hc4 : c ≤ 4) :
    iteratedDeriv 4
        (fun w : ℂ ↦ w ^ ((c : ℂ) - 1) *
          ordinaryHypergeometric (1 / 2 : ℂ) (2 / 3 : ℂ) (c : ℂ) w) (1 / 3 : ℂ) =
      ((4 ! : ℂ) / ((4 + 1 - c)! : ℂ)) *
        ((ascPochhammer ℂ (4 + 1 - c)).eval (1 / 2 : ℂ) *
          (ascPochhammer ℂ (4 + 1 - c)).eval (2 / 3 : ℂ) /
          (ascPochhammer ℂ (4 + 1 - c)).eval (c : ℂ)) *
        ordinaryHypergeometric ((1 / 2 : ℂ) + (4 + 1 - c : ℕ))
          ((2 / 3 : ℂ) + (4 + 1 - c : ℕ)) (4 + 2 - c : ℕ) (1 / 3 : ℂ) :=
  gaussDeriv_lower_exceptional 4 c hc1 (by omega) (1 / 2 : ℂ) (2 / 3 : ℂ) (1 / 3 : ℂ)
    (Or.inl (by norm_num))

/-- Non-vacuity overlap witness at `c = 5 = n + 1`, `n = 4`, `a = 1/2`, `b = 2/3`, and
`z = 1/3`: both branches match the left-hand side. -/
theorem gaussDeriv_table1_overlap_witness :
    iteratedDeriv 4
        (fun w : ℂ ↦ w ^ ((5 : ℂ) - 1) *
          ordinaryHypergeometric (1 / 2 : ℂ) (2 / 3 : ℂ) (5 : ℂ) w) (1 / 3 : ℂ) =
      (ascPochhammer ℂ 4).eval ((5 : ℂ) - 4) * (1 / 3 : ℂ) ^ ((5 : ℂ) - 4 - 1) *
        ordinaryHypergeometric (1 / 2 : ℂ) (2 / 3 : ℂ) ((5 : ℂ) - 4) (1 / 3 : ℂ) ∧
    (ascPochhammer ℂ 4).eval ((5 : ℂ) - 4) * (1 / 3 : ℂ) ^ ((5 : ℂ) - 4 - 1) *
        ordinaryHypergeometric (1 / 2 : ℂ) (2 / 3 : ℂ) ((5 : ℂ) - 4) (1 / 3 : ℂ) =
      ((4 ! : ℂ) / ((4 + 1 - 5)! : ℂ)) *
        ((ascPochhammer ℂ (4 + 1 - 5)).eval (1 / 2 : ℂ) *
          (ascPochhammer ℂ (4 + 1 - 5)).eval (2 / 3 : ℂ) /
          (ascPochhammer ℂ (4 + 1 - 5)).eval (5 : ℂ)) *
        ordinaryHypergeometric ((1 / 2 : ℂ) + (4 + 1 - 5 : ℕ))
          ((2 / 3 : ℂ) + (4 + 1 - 5 : ℕ)) (4 + 2 - 5 : ℕ) (1 / 3 : ℂ) := by
  refine ⟨?_, ?_⟩
  · refine gaussDeriv_lower_old 4 (1 / 2 : ℂ) (2 / 3 : ℂ) (5 : ℂ) ?_
      (Or.inl (by norm_num)) (Or.inl (by norm_num))
    intro k hk heq
    have hre := congrArg Complex.re heq
    simp only [Complex.intCast_re] at hre
    have : (5 : ℤ) = k := by exact_mod_cast hre
    omega
  · simpa using gaussDeriv_lower_overlap_eq 4 (1 / 2 : ℂ) (2 / 3 : ℂ) (1 / 3 : ℂ)

/-- Non-vacuity witness in the generic regime (`c ≥ 6`) at `n = 4`, `a = 1/2`, `b = 2/3`,
and `z = 1/3`. -/
theorem gaussDeriv_table1_generic_witness {c : ℕ} (hc6 : 6 ≤ c) :
    iteratedDeriv 4
        (fun w : ℂ ↦ w ^ ((c : ℂ) - 1) *
          ordinaryHypergeometric (1 / 2 : ℂ) (2 / 3 : ℂ) (c : ℂ) w) (1 / 3 : ℂ) =
      (ascPochhammer ℂ 4).eval ((c : ℂ) - 4) * (1 / 3 : ℂ) ^ ((c : ℂ) - 4 - 1) *
        ordinaryHypergeometric (1 / 2 : ℂ) (2 / 3 : ℂ) ((c : ℂ) - 4) (1 / 3 : ℂ) := by
  refine gaussDeriv_lower_old 4 (1 / 2 : ℂ) (2 / 3 : ℂ) (c : ℂ) ?_
    (Or.inl (by norm_num)) (Or.inl (by norm_num))
  intro k hk heq
  have hre := congrArg Complex.re heq
  simp only [Complex.natCast_re, Complex.intCast_re] at hre
  have : (c : ℤ) = k := by exact_mod_cast hre
  omega

end Papers.arxiv_2212_04271

end
