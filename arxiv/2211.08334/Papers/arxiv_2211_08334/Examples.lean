module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Sprung, "La matrice de logarithme
   en termes de chiffres $p$-adiques (The logarithm matrix in terms of $p$-adic digits)",
   arXiv:2211.08334, https://arxiv.org/abs/2211.08334. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08334.MainTheorem
public import TauCeti.NumberTheory.Padics.Complex.Basic

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_08334.AmiceBounds
import Papers.arxiv_2211_08334.ChromaticProducts

/-!
# Concrete Witnesses and Errata Counterexamples over $\mathbb{C}_p$

This module establishes non-vacuity joint-satisfiability witnesses and compiling mathematical
counterexamples to printed errata in Florian Sprung's `arXiv:2211.08334`, built over
$\mathbb{C}_p$ under standard Lean axioms:
- existence of ordered Hecke root pairs $(\alpha, \beta)$ with $\|\beta\| \le \|\alpha\|$ over
  $\mathbb{C}_p$;
- a supersingular $a_3 = 0$ witness at $p = 3$, $\varepsilon = 1$ instantiating
  `logDistributionMatrix`, $o(\log_p)$ growth, and the run-length ball formula, with concrete
  non-vanishing at $b = 1$ and vanishing at $b = 1 + 3$ (consecutive nonzero digits) and
  $b = 1 + 27$ (even zero gap);
- a supersingular nonzero-$a_p$ even-prime witness at $p = 2$, $a_2 = 2$, $\varepsilon = 1$
  verifying $c(2) = 3$ and $o(\log_p)$ uniqueness;
- an ordinary witness at $p = 3$, $a_3 = 1$, $\varepsilon = 1$ instantiating the first-column
  distribution theory and uniqueness;
- counterexample to the Section 2 printed explicit formula for $R_n$ at $\varepsilon = -1$
  (which omits $\varepsilon^{c(p)+n}$);
- counterexample to the Section 2 Lemma `\label{evaluation}` printed hypothesis $|a_p| > 0$ at
  $p = 3$, $a_3 = 1$, $\varepsilon = 1$, showing divergence of the linear $T$-coefficient in
  entry $(0, 1)$ of $\mathcal{Log}_{a_p}^{(n)}(1 + T)$.

## Main declarations

- `Papers.«arxiv-2211.08334».exists_heckeRootPair_padicComplex`
- `Papers.«arxiv-2211.08334».exists_supersingular_witness_ap_zero`
- `Papers.«arxiv-2211.08334».exists_supersingular_witness_prime_two`
- `Papers.«arxiv-2211.08334».exists_ordinary_witness`
- `Papers.«arxiv-2211.08334».exists_ordinary_padic_witness`
- `Papers.«arxiv-2211.08334».printedRootMatrixOdd`
- `Papers.«arxiv-2211.08334».erratum_printedRootMatrixOdd_ne_rootMatrix`
- `Papers.«arxiv-2211.08334».erratum_frobeniusStepMatrix_mul_printedRootMatrixOdd_ne`
- `Papers.«arxiv-2211.08334».erratum_evaluation_frobeniusStepMatrix_pow_norm`
- `Papers.«arxiv-2211.08334».erratum_evaluation_coeff_one_diff_norm`
- `Papers.«arxiv-2211.08334».erratum_evaluation_not_cauchySeq`

## Source correspondence

- Section 1 (`arXiv:2211.08334`, p. 1–2): `Théorème` and Observations 1–2.
- Section 2 (`arXiv:2211.08334`, p. 2, `\label{logarithmmatrix}`, `\label{evaluation}`):
  explicit $R_n$ formula and convergence condition.
-/

public section

open Filter Polynomial Matrix
open scoped Topology

namespace Papers.arxiv_2211_08334

open scoped _root_.Papers.arxiv_2211_08334

/-! ### Hecke root pairs over $\mathbb{C}_p$ -/

/-- Existence of an ordered Hecke root pair $(\alpha, \beta)$ with $\|\beta\| \le \|\alpha\|$ for
any parameters $a_p, \varepsilon \in \mathbb{C}_p$. -/
theorem exists_heckeRootPair_padicComplex {p : ℕ} [Fact p.Prime] (a_p ε : ℂ_[p]) :
    ∃ α β : ℂ_[p], IsHeckeRootPair a_p ε p α β ∧ ‖β‖ ≤ ‖α‖ := by
  have hdeg : (heckePoly a_p ε p).degree ≠ 0 := by
    rw [heckePoly_def]
    have hlt : (-(C a_p * X) + C (ε * (p : ℂ_[p]))).degree <
        (X ^ 2 : Polynomial ℂ_[p]).degree := by
      have h1 : (-(C a_p * X) + C (ε * (p : ℂ_[p]))).degree ≤ 1 := by
        refine (degree_add_le _ _).trans (max_le ?_ ?_)
        · rw [degree_neg]
          exact (degree_C_mul_X_le a_p).trans (le_refl 1)
        · exact (degree_C_le).trans (by decide)
      rw [degree_X_pow]
      exact lt_of_le_of_lt h1 (by decide)
    have hrew : X ^ 2 - C a_p * X + C (ε * (p : ℂ_[p])) =
        X ^ 2 + (-(C a_p * X) + C (ε * (p : ℂ_[p]))) := by
      ring
    rw [hrew, degree_add_eq_left_of_degree_lt hlt, degree_X_pow]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (heckePoly a_p ε p) hdeg
  have heval : r ^ 2 - a_p * r + ε * (p : ℂ_[p]) = 0 := by
    have h0 := hr.eq_zero
    rw [heckePoly_def] at h0
    simpa [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C] using h0
  set s : ℂ_[p] := a_p - r
  have hpair : IsHeckeRootPair a_p ε p r s := by
    rw [isHeckeRootPair_iff]
    refine ⟨by ring, ?_⟩
    linear_combination -heval
  rcases le_total ‖s‖ ‖r‖ with hle | hle
  · exact ⟨r, s, hpair, hle⟩
  · exact ⟨s, r, hpair.symm, hle⟩

/-! ### Base-$p$ digit helpers and run-length gap witness -/

private theorem padicDigit_natCast {p : ℕ} [hp : Fact p.Prime] (m i : ℕ) :
    padicDigit (m : ℤ_[p]) i = (m / p ^ i) % p := by
  have : NeZero (p ^ (i + 1)) := ⟨pow_ne_zero (i + 1) hp.out.ne_zero⟩
  rw [padicDigit_def, natDigit_def, map_natCast, ZMod.val_natCast]
  have hpi : 0 < p ^ i := pow_pos hp.out.pos i
  have hsplit : m = m % p ^ (i + 1) + p ^ i * (p * (m / p ^ (i + 1))) := by
    calc m = m % p ^ (i + 1) + p ^ (i + 1) * (m / p ^ (i + 1)) := (Nat.mod_add_div _ _).symm
      _ = m % p ^ (i + 1) + p ^ i * (p * (m / p ^ (i + 1))) := by rw [pow_succ']; ring
  conv_rhs => rw [hsplit]
  rw [Nat.add_mul_div_left _ _ hpi, Nat.add_mul_mod_self_left]

private theorem padicDigitsList_28_four :
    padicDigitsList ((28 : ℕ) : ℤ_[3]) 4 = [1, 0, 0, 1] := by
  rw [padicDigitsList_def, show List.range 4 = [0, 1, 2, 3] by decide,
    List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    padicDigit_natCast, padicDigit_natCast, padicDigit_natCast, padicDigit_natCast]
  decide

private theorem zeroDigitMatrix_one_zero_pow_apply_zero_zero (k : ℕ) :
    (zeroDigitMatrix (1 : ℤ) 0 ^ k) 0 0 = 1 := by
  have hmul : ∀ (M : Matrix (Fin 2) (Fin 2) ℤ),
      (zeroDigitMatrix (1 : ℤ) 0 * M) 0 0 = M 0 0 + M 1 0 ∧
      (zeroDigitMatrix (1 : ℤ) 0 * M) 1 0 = 0 := by
    intro M
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  suffices h : (zeroDigitMatrix (1 : ℤ) 0 ^ k) 0 0 = 1 ∧
      (zeroDigitMatrix (1 : ℤ) 0 ^ k) 1 0 = 0 from h.1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    obtain ⟨h0, h1⟩ := hmul (zeroDigitMatrix (1 : ℤ) 0 ^ k)
    exact ⟨by rw [h0, ih.1, ih.2, add_zero], h1⟩

private theorem zeroDigitMatrix_two_neg_one_pow_bounds (k : ℕ) :
    0 ≤ (zeroDigitMatrix (2 : ℤ) (-1) ^ k) 0 0 ∧
    0 ≤ (zeroDigitMatrix (2 : ℤ) (-1) ^ k) 0 1 ∧
    0 ≤ (zeroDigitMatrix (2 : ℤ) (-1) ^ k) 1 0 ∧
    0 ≤ (zeroDigitMatrix (2 : ℤ) (-1) ^ k) 1 1 ∧
    (2 ≤ k → 2 ≤ (zeroDigitMatrix (2 : ℤ) (-1) ^ k) 0 1) ∧
    (3 ≤ k → 2 ≤ (zeroDigitMatrix (2 : ℤ) (-1) ^ k) 1 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h00, h01, h10, h11, hge2, hge3⟩ := ih
    let Y := zeroDigitMatrix (2 : ℤ) (-1)
    have e00 : (Y ^ (k + 1)) 0 0 = 2 * (Y ^ k) 0 0 + (Y ^ k) 1 0 := by
      rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
      simp [Y]
    have e01 : (Y ^ (k + 1)) 0 1 = 2 * (Y ^ k) 0 1 + (Y ^ k) 1 1 := by
      rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
      simp [Y]
    have e10 : (Y ^ (k + 1)) 1 0 = (Y ^ k) 0 0 := by
      rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
      simp [Y]
    have e11 : (Y ^ (k + 1)) 1 1 = (Y ^ k) 0 1 := by
      rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
      simp [Y]
    dsimp only [Y] at e00 e01 e10 e11
    refine ⟨by omega, by omega, by omega, by omega, fun hk ↦ ?_, fun hk ↦ ?_⟩
    · rcases eq_or_lt_of_le hk with hk2 | hk2
      · have hk1 : k = 1 := by omega
        subst hk1
        rw [e01, pow_one]
        simp
      · have hk2' : 2 ≤ k := by omega
        have := hge2 hk2'
        omega
    · rw [e11]
      exact hge2 (by omega)

private theorem exists_even_mem_zeroRunLengths_1001 :
    ∃ m ∈ (zeroRunLengths [1, 0, 0, 1]).tail.dropLast, Even m := by
  rw [zeroRunLengths_cons_ne_zero (by decide : 1 ≠ 0)]
  set L := zeroRunLengths [0, 0, 1]
  have hL_ne : L ≠ [] := zeroRunLengths_ne_nil [0, 0, 1]
  have hL_len : ∃ m₁ m₂ ms, L = m₁ :: m₂ :: ms := by
    cases hL : L with
    | nil => exact absurd hL hL_ne
    | cons m₁ rest =>
      cases rest with
      | nil =>
        exfalso
        have hprod := prod_chromaticMatrix_eq_runLengthMatrixProduct (1 : ℤ) 0 [0, 0, 1]
        change ([0, 0, 1].map (chromaticMatrix (1 : ℤ) 0)).prod =
          runLengthMatrixProduct (1 : ℤ) 0 L at hprod
        rw [hL] at hprod
        have hlhs : (([0, 0, 1].map (chromaticMatrix (1 : ℤ) 0)).prod) 0 0 = 0 := by
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        have hrhs : (runLengthMatrixProduct (1 : ℤ) 0 [m₁]) 0 0 = 1 := by
          rw [runLengthMatrixProduct_singleton]
          exact zeroDigitMatrix_one_zero_pow_apply_zero_zero m₁
        have h00 := congrFun (congrFun hprod 0) 0
        rw [hlhs, hrhs] at h00
        norm_num at h00
      | cons m₂ ms => exact ⟨m₁, m₂, ms, rfl⟩
  obtain ⟨m₁, m₂, ms, hL⟩ := hL_len
  have hm1 : m₁ = 2 := by
    have hprod := prod_chromaticMatrix_eq_runLengthMatrixProduct (2 : ℤ) (-1) [0, 0, 1]
    change ([0, 0, 1].map (chromaticMatrix (2 : ℤ) (-1))).prod =
      runLengthMatrixProduct (2 : ℤ) (-1) L at hprod
    rw [hL, runLengthMatrixProduct_cons_cons] at hprod
    set Y := zeroDigitMatrix (2 : ℤ) (-1)
    set Z := nonzeroDigitMatrix (-1 : ℤ)
    set A := runLengthMatrixProduct (2 : ℤ) (-1) (m₂ :: ms)
    have hlhs0 : (([0, 0, 1].map (chromaticMatrix (2 : ℤ) (-1))).prod) 0 0 = 2 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hlhs1 : (([0, 0, 1].map (chromaticMatrix (2 : ℤ) (-1))).prod) 1 0 = 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hZA0 : (Z * A) 0 0 = 0 := by
      simp [Z, Matrix.mul_apply, Fin.sum_univ_two]
    have hZA1 : (Z * A) 1 0 = A 0 0 := by
      simp [Z, Matrix.mul_apply, Fin.sum_univ_two]
    have h00 := congrFun (congrFun hprod 0) 0
    have h10 := congrFun (congrFun hprod 1) 0
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two, hZA0, hZA1, mul_zero, zero_add]
      at h00 h10
    rw [hlhs0] at h00
    rw [hlhs1] at h10
    obtain ⟨_, _, _, _, hge2, hge3⟩ := zeroDigitMatrix_two_neg_one_pow_bounds m₁
    have h11_unit : (Y ^ m₁) 1 1 = 1 ∨ (Y ^ m₁) 1 1 = -1 :=
      Int.eq_one_or_neg_one_of_mul_eq_one h10.symm
    dsimp only [Y] at h11_unit
    rcases (by omega : m₁ = 0 ∨ m₁ = 1 ∨ m₁ = 2 ∨ 3 ≤ m₁) with rfl | rfl | rfl | hm3
    · simp at h00
    · simp [Y] at h10
    · rfl
    · have := hge3 hm3
      omega
  rw [hL, List.tail_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil m₂ ms), hm1]
  exact ⟨2, List.mem_cons_self .., ⟨1, rfl⟩⟩

/-! ### Joint-satisfiability witnesses over $\mathbb{C}_p$ -/

/-- **Supersingular witness ($p = 3$, $a_3 = 0$, $\varepsilon = 1$):** instantiates
`logDistributionMatrix`, `isLittleOLogP_logDistributionMatrix`, and
`matrixEvalBall_logDistributionMatrix_padicComplex`, and demonstrates non-vanishing at $b = 1$
versus vanishing at $b = 1 + 3$ ($n = 2$, consecutive nonzero digits $(1, 1)$) and $b = 1 + 27$
($n = 4$, even interior zero gap $(1, 0, 0, 1)$). -/
theorem exists_supersingular_witness_ap_zero :
    ∃ α β : ℂ_[3],
      IsHeckeRootPair (0 : ℂ_[3]) 1 3 α β ∧
      ‖β‖ ≤ ‖α‖ ∧
      ‖α‖ < 1 ∧ ‖β‖ < 1 ∧ (3 : ℝ)⁻¹ < ‖α‖ ∧ (3 : ℝ)⁻¹ < ‖β‖ ∧
      (∀ i j : Fin 2, IsLittleOLogP (logDistributionMatrix (0 : ℂ_[3]) 1 α β 3 i j)) ∧
      (∀ (n : ℕ) (b : ℤ_[3]),
        matrixEvalBall (logDistributionMatrix (0 : ℂ_[3]) 1 α β 3) b n =
          runLengthMatrixProduct (0 : ℂ_[3]) 1 (zeroRunLengths (padicDigitsList b n)) *
            rootMatrix (0 : ℂ_[3]) 1 α β 3 n) ∧
      (∀ n : ℕ, matrixEvalBall (logDistributionMatrix (0 : ℂ_[3]) 1 α β 3) (1 : ℤ_[3]) n ≠ 0) ∧
      matrixEvalBall (logDistributionMatrix (0 : ℂ_[3]) 1 α β 3) (1 + 3 : ℤ_[3]) 2 = 0 ∧
      matrixEvalBall (logDistributionMatrix (0 : ℂ_[3]) 1 α β 3) (1 + 27 : ℤ_[3]) 4 = 0 := by
  obtain ⟨α, β, hpair, hle⟩ := exists_heckeRootPair_padicComplex (0 : ℂ_[3]) 1
  obtain ⟨hα1, hβ1, hα3, hβ3⟩ := norm_roots_of_supersingular hpair norm_one (by simp)
  refine ⟨α, β, hpair, hle, hα1, hβ1, hα3, hβ3, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i j ↦ isLittleOLogP_logDistributionMatrix hpair norm_one (by simp) i j
  · exact fun n b ↦ matrixEvalBall_logDistributionMatrix_padicComplex hpair norm_one (by simp) b n
  · intro n
    rw [matrixEvalBall_logDistributionMatrix_of_ap_zero_ne_zero_iff hpair norm_one
      (1 : ℤ_[3]) n]
    left
    intro i _ hodd
    have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact Nat.not_odd_zero hodd)
    have h3i : 1 < 3 ^ i := one_lt_pow₀ (by decide : 1 < 3) (by omega)
    rw [← Nat.cast_one (R := ℤ_[3]), padicDigit_natCast, Nat.div_eq_of_lt h3i, Nat.zero_mod]
  · refine matrixEvalBall_logDistributionMatrix_eq_zero_of_consecutive_nonzero
      hpair norm_one (by simp) ⟨0, by omega, ?_, ?_⟩
    · rw [show (1 + 3 : ℤ_[3]) = ((4 : ℕ) : ℤ_[3]) by norm_num, padicDigit_natCast]
      decide
    · rw [show (1 + 3 : ℤ_[3]) = ((4 : ℕ) : ℤ_[3]) by norm_num, padicDigit_natCast]
      decide
  · refine matrixEvalBall_logDistributionMatrix_of_ap_zero_eq_zero_of_even_gap
      hpair norm_one ?_
    rw [show (1 + 27 : ℤ_[3]) = ((28 : ℕ) : ℤ_[3]) by norm_num, padicDigitsList_28_four]
    exact exists_even_mem_zeroRunLengths_1001

/-- **Supersingular nonzero-$a_p$ even-prime witness ($p = 2$, $a_2 = 2$, $\varepsilon = 1$):**
verifies $\|2\| < 1$, $\|1\| = 1$, `rootMatrixShift 2 = 3`, and instantiates
`matrixEvalBall_logDistributionMatrix_padicComplex` and
`eq_logDistributionMatrix_of_isLittleOLogP_of_forall_evalBall_eq`. -/
theorem exists_supersingular_witness_prime_two :
    ‖(2 : ℂ_[2])‖ < 1 ∧ ‖(1 : ℂ_[2])‖ = 1 ∧ rootMatrixShift 2 = 3 ∧
      ∃ α β : ℂ_[2],
        IsHeckeRootPair (2 : ℂ_[2]) 1 2 α β ∧
        ‖β‖ ≤ ‖α‖ ∧
        ‖α‖ < 1 ∧ ‖β‖ < 1 ∧ (2 : ℝ)⁻¹ < ‖α‖ ∧ (2 : ℝ)⁻¹ < ‖β‖ ∧
        (∀ i j : Fin 2, IsLittleOLogP (logDistributionMatrix (2 : ℂ_[2]) 1 α β 2 i j)) ∧
        (∀ (n : ℕ) (b : ℤ_[2]),
          matrixEvalBall (logDistributionMatrix (2 : ℂ_[2]) 1 α β 2) b n =
            runLengthMatrixProduct (2 : ℂ_[2]) 1 (zeroRunLengths (padicDigitsList b n)) *
              rootMatrix (2 : ℂ_[2]) 1 α β 2 n) ∧
        (∀ μ : DistributionMatrix 2 ℂ_[2] 2,
          (∀ i j : Fin 2, IsLittleOLogP (μ i j)) →
          (∀ (n : ℕ) (b : ℤ_[2]),
            matrixEvalBall μ b n =
              runLengthMatrixProduct (2 : ℂ_[2]) 1 (zeroRunLengths (padicDigitsList b n)) *
                rootMatrix (2 : ℂ_[2]) 1 α β 2 n) →
          μ = logDistributionMatrix (2 : ℂ_[2]) 1 α β 2) := by
  have ha2 : ‖(2 : ℂ_[2])‖ < 1 := PadicComplex.norm_p_lt_one 2
  refine ⟨ha2, norm_one, rootMatrixShift_two, ?_⟩
  obtain ⟨α, β, hpair, hle⟩ := exists_heckeRootPair_padicComplex (2 : ℂ_[2]) 1
  obtain ⟨hα1, hβ1, hα2, hβ2⟩ := norm_roots_of_supersingular hpair norm_one ha2
  refine ⟨α, β, hpair, hle, hα1, hβ1, hα2, hβ2, ?_, ?_, ?_⟩
  · exact fun i j ↦ isLittleOLogP_logDistributionMatrix hpair norm_one ha2 i j
  · exact fun n b ↦ matrixEvalBall_logDistributionMatrix_padicComplex hpair norm_one ha2 b n
  · exact fun μ hμ hball ↦
      eq_logDistributionMatrix_of_isLittleOLogP_of_forall_evalBall_eq
        hpair norm_one ha2 hμ hball

/-- **Ordinary witness ($p = 3$, $a_3 = 1$, $\varepsilon = 1$):** verifies $\|1\| = 1$,
$\|\alpha\| = 1$, $\|\beta\| = 3^{-1}$, and instantiates `evalBall_logDistributionCol0_ordinary`,
`isLittleOLogP_logDistributionCol0_ordinary`, and
`eq_logDistributionCol0_of_isLittleOLogP_of_forall_evalBall_eq`. -/
theorem exists_ordinary_witness :
    ‖(1 : ℂ_[3])‖ = 1 ∧
      ∃ α β : ℂ_[3],
        IsHeckeRootPair (1 : ℂ_[3]) 1 3 α β ∧
        ‖β‖ ≤ ‖α‖ ∧
        ‖α‖ = 1 ∧
        ‖β‖ = (3 : ℝ)⁻¹ ∧
        (∀ i : Fin 2, IsLittleOLogP (logDistributionCol0 (1 : ℂ_[3]) 1 α β 3 i)) ∧
        (∀ (i : Fin 2) (n : ℕ) (b : ℤ_[3]),
          evalBall (logDistributionCol0 (1 : ℂ_[3]) 1 α β 3 i) b n =
            (runLengthMatrixProduct (1 : ℂ_[3]) 1 (zeroRunLengths (padicDigitsList b n)) *
              rootMatrix (1 : ℂ_[3]) 1 α β 3 n) i 0) ∧
        (∀ (i : Fin 2) (μ : TauCeti.LocallyAnalyticDistribution 3 ℂ_[3]),
          IsLittleOLogP μ →
          (∀ (n : ℕ) (b : ℤ_[3]),
            evalBall μ b n =
              (runLengthMatrixProduct (1 : ℂ_[3]) 1 (zeroRunLengths (padicDigitsList b n)) *
                rootMatrix (1 : ℂ_[3]) 1 α β 3 n) i 0) →
          μ = logDistributionCol0 (1 : ℂ_[3]) 1 α β 3 i) := by
  refine ⟨norm_one, ?_⟩
  obtain ⟨α, β, hpair, hle⟩ := exists_heckeRootPair_padicComplex (1 : ℂ_[3]) 1
  obtain ⟨hα, hβ⟩ := norm_roots_of_ordinary hpair norm_one norm_one hle
  refine ⟨α, β, hpair, hle, hα, hβ, ?_, ?_, ?_⟩
  · exact fun i ↦ isLittleOLogP_logDistributionCol0_ordinary hpair norm_one norm_one hle i
  · exact fun i n b ↦
      evalBall_logDistributionCol0_ordinary hpair norm_one norm_one hle i b n
  · exact fun i μ hμ hball ↦
      eq_logDistributionCol0_of_isLittleOLogP_of_forall_evalBall_eq
        hpair norm_one norm_one hle i hμ hball

/-- **Native $\mathbb{Q}_3$ ordinary witness ($p = 3$, $a_3 = 4$, $\varepsilon = 1$, $\alpha = 1$,
$\beta = 3$):** demonstrates that `evalBall_logDistributionCol0_ordinary` and
`eq_logDistributionCol0_of_isLittleOLogP_of_forall_evalBall_eq` apply directly over $\mathbb{Q}_3$
without requiring $3^n$-th roots of unity in the ground field. -/
theorem exists_ordinary_padic_witness :
    IsHeckeRootPair (4 : ℚ_[3]) 1 3 1 3 ∧ ‖(4 : ℚ_[3])‖ = 1 ∧ ‖(3 : ℚ_[3])‖ ≤ ‖(1 : ℚ_[3])‖ ∧
      (∀ (i : Fin 2) (n : ℕ) (b : ℤ_[3]),
        evalBall (logDistributionCol0 (4 : ℚ_[3]) 1 1 3 3 i) b n =
          (runLengthMatrixProduct (4 : ℚ_[3]) 1 (zeroRunLengths (padicDigitsList b n)) *
            rootMatrix (4 : ℚ_[3]) 1 1 3 3 n) i 0) ∧
      (∀ (i : Fin 2) (μ : TauCeti.LocallyAnalyticDistribution 3 ℚ_[3]),
        IsLittleOLogP μ →
        (∀ (n : ℕ) (b : ℤ_[3]),
          evalBall μ b n =
            (runLengthMatrixProduct (4 : ℚ_[3]) 1 (zeroRunLengths (padicDigitsList b n)) *
              rootMatrix (4 : ℚ_[3]) 1 1 3 3 n) i 0) →
        μ = logDistributionCol0 (4 : ℚ_[3]) 1 1 3 3 i) := by
  have hpair : IsHeckeRootPair (4 : ℚ_[3]) 1 3 1 3 := by
    rw [isHeckeRootPair_iff]
    norm_num
  have h3p : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
    rw [show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]
    norm_num
  have h4 : ‖(4 : ℚ_[3])‖ = 1 := by
    rw [show (4 : ℚ_[3]) = 1 + 3 by norm_num,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one, h3p]; norm_num),
      norm_one, h3p]
    norm_num
  have h3 : ‖(3 : ℚ_[3])‖ ≤ ‖(1 : ℚ_[3])‖ := by
    rw [h3p, norm_one]
    norm_num
  refine ⟨hpair, h4, h3, fun i n b ↦ ?_, fun i μ hμ hball ↦ ?_⟩
  · exact evalBall_logDistributionCol0_ordinary hpair norm_one h4 h3 i b n
  · exact eq_logDistributionCol0_of_isLittleOLogP_of_forall_evalBall_eq
      hpair norm_one h4 h3 i hμ hball

/-! ### Erratum 1: Printed explicit formula for $R_n$ (`distributions.tex:85`) -/

/-- The explicit formula for $R_n$ (odd $p$) printed in Section 2 of `arXiv:2211.08334`, omitting
the sign factor $\varepsilon^{2+n}$. -/
noncomputable def printedRootMatrixOdd (p : ℕ) [Fact p.Prime] (α β : ℂ_[p]) (n : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ_[p] :=
  ((1 : ℂ_[p]) / (p : ℂ_[p]) ^ (2 + n)) •
    Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => -(β ^ (2 + n))
      | 0, 1 => -(α ^ (2 + n))
      | 1, 0 => β ^ (3 + n)
      | 1, 1 => α ^ (3 + n)

/-- Unfolding lemma for `printedRootMatrixOdd`. -/
theorem printedRootMatrixOdd_def (p : ℕ) [Fact p.Prime] (α β : ℂ_[p]) (n : ℕ) :
    printedRootMatrixOdd p α β n =
      ((1 : ℂ_[p]) / (p : ℂ_[p]) ^ (2 + n)) •
        Matrix.of fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => -(β ^ (2 + n))
          | 0, 1 => -(α ^ (2 + n))
          | 1, 0 => β ^ (3 + n)
          | 1, 1 => α ^ (3 + n) := by
  rfl

@[simp]
theorem printedRootMatrixOdd_apply_zero_zero (p : ℕ) [Fact p.Prime] (α β : ℂ_[p]) (n : ℕ) :
    printedRootMatrixOdd p α β n 0 0 =
      ((1 : ℂ_[p]) / (p : ℂ_[p]) ^ (2 + n)) * -(β ^ (2 + n)) := by
  rfl

@[simp]
theorem printedRootMatrixOdd_apply_zero_one (p : ℕ) [Fact p.Prime] (α β : ℂ_[p]) (n : ℕ) :
    printedRootMatrixOdd p α β n 0 1 =
      ((1 : ℂ_[p]) / (p : ℂ_[p]) ^ (2 + n)) * -(α ^ (2 + n)) := by
  rfl

@[simp]
theorem printedRootMatrixOdd_apply_one_zero (p : ℕ) [Fact p.Prime] (α β : ℂ_[p]) (n : ℕ) :
    printedRootMatrixOdd p α β n 1 0 =
      ((1 : ℂ_[p]) / (p : ℂ_[p]) ^ (2 + n)) * (β ^ (3 + n)) := by
  rfl

@[simp]
theorem printedRootMatrixOdd_apply_one_one (p : ℕ) [Fact p.Prime] (α β : ℂ_[p]) (n : ℕ) :
    printedRootMatrixOdd p α β n 1 1 =
      ((1 : ℂ_[p]) / (p : ℂ_[p]) ^ (2 + n)) * (α ^ (3 + n)) := by
  rfl

/-- **Erratum 1 (explicit formula discrepancy):** at $p = 3$, $a_3 = 0$, $\varepsilon = -1$, for
any Hecke root pair $(\alpha, \beta)$, the printed explicit formula `printedRootMatrixOdd 3 α β 1`
differs from the true root matrix `rootMatrix 0 (-1) α β 3 1`. -/
theorem erratum_printedRootMatrixOdd_ne_rootMatrix {α β : ℂ_[3]}
    (h : IsHeckeRootPair (0 : ℂ_[3]) (-1) 3 α β) :
    printedRootMatrixOdd 3 α β 1 ≠ rootMatrix (0 : ℂ_[3]) (-1) α β 3 1 := by
  have hεp : (-1 : ℂ_[3]) * (3 : ℂ_[3]) ≠ 0 := mul_prime_ne_zero (p := 3) (by simp)
  have hβ : β ≠ 0 := by
    intro h0
    have hprod := (isHeckeRootPair_iff.mp h).2
    rw [h0, mul_zero] at hprod
    exact hεp hprod.symm
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  rw [rootMatrix_eq_explicit 1 h (by norm_num) (by norm_num),
    rootMatrixShift_of_ne_two (by decide)] at h00
  simp only [printedRootMatrixOdd_apply_zero_zero, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul] at h00
  have h3c : ((3 : ℕ) : ℂ_[3]) = (3 : ℂ_[3]) := by norm_num
  rw [h3c] at h00
  have hsign : ((-1 : ℂ_[3]) / (3 : ℂ_[3])) ^ (2 + 1) * -(β ^ (2 + 1)) =
      ((1 : ℂ_[3]) / (3 : ℂ_[3]) ^ 3) * (β ^ 3) := by
    ring
  rw [hsign] at h00
  have hzero : (2 : ℂ_[3]) * ((1 : ℂ_[3]) / (3 : ℂ_[3]) ^ 3) * β ^ 3 = 0 := by
    linear_combination -h00
  have h2 : (2 : ℂ_[3]) ≠ 0 := by norm_num
  have h3 : (3 : ℂ_[3]) ≠ 0 := by norm_num
  rcases mul_eq_zero.mp hzero with h23 | hβ3
  · rcases mul_eq_zero.mp h23 with h2' | hdiv
    · exact h2 h2'
    · exact (div_ne_zero one_ne_zero (pow_ne_zero 3 h3)) hdiv
  · exact pow_ne_zero 3 hβ hβ3

/-- **Erratum 1 (compatibility failure):** at $p = 3$, $a_3 = 0$, $\varepsilon = -1$, for any
Hecke root pair $(\alpha, \beta)$, the printed explicit formula violates the defining Frobenius
compatibility relation $A R_1 = R_0$. -/
theorem erratum_frobeniusStepMatrix_mul_printedRootMatrixOdd_ne {α β : ℂ_[3]}
    (h : IsHeckeRootPair (0 : ℂ_[3]) (-1) 3 α β) :
    frobeniusStepMatrix (0 : ℂ_[3]) (-1) 3 * printedRootMatrixOdd 3 α β 1 ≠
      printedRootMatrixOdd 3 α β 0 := by
  obtain ⟨hsum, hprod⟩ := isHeckeRootPair_iff.mp h
  have hεp : (-1 : ℂ_[3]) * (3 : ℂ_[3]) ≠ 0 := mul_prime_ne_zero (p := 3) (by simp)
  have hβ : β ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact hεp hprod.symm
  have hβsq : β ^ 2 = 3 := by
    have hα : α = -β := eq_neg_of_add_eq_zero_left hsum
    rw [hα] at hprod
    linear_combination -hprod
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h00
  simp only [frobeniusStepMatrix_apply_zero_zero, frobeniusStepMatrix_apply_zero_one,
    printedRootMatrixOdd_apply_zero_zero, printedRootMatrixOdd_apply_one_zero,
    zero_mul, zero_add, one_mul] at h00
  have hpow4 : β ^ (3 + 1) = (3 : ℂ_[3]) * β ^ 2 := by
    calc β ^ (3 + 1) = β ^ 2 * β ^ 2 := by ring
      _ = 3 * β ^ 2 := by rw [hβsq]
  rw [hpow4] at h00
  have h3 : (3 : ℂ_[3]) ≠ 0 := by norm_num
  have h2 : (2 : ℂ_[3]) ≠ 0 := by norm_num
  have hzero : (2 : ℂ_[3]) * ((1 : ℂ_[3]) / (3 : ℂ_[3]) ^ 2) * β ^ 2 = 0 := by
    have hsimp : (1 : ℂ_[3]) / (3 : ℂ_[3]) ^ (2 + 1) * (3 * β ^ 2) =
        (1 : ℂ_[3]) / (3 : ℂ_[3]) ^ 2 * β ^ 2 := by
      field_simp [h3]
    linear_combination h00 - hsimp
  rcases mul_eq_zero.mp hzero with h23 | hβ2
  · rcases mul_eq_zero.mp h23 with h2' | hdiv
    · exact h2 h2'
    · exact (div_ne_zero one_ne_zero (pow_ne_zero 2 h3)) hdiv
  · exact pow_ne_zero 2 hβ hβ2

/-- Non-vacuous combined witness for Erratum 1 at $p = 3$, $a_3 = 0$, $\varepsilon = -1$. -/
theorem exists_erratum_printedRootMatrixOdd :
    ∃ α β : ℂ_[3],
      IsHeckeRootPair (0 : ℂ_[3]) (-1) 3 α β ∧
      frobeniusStepMatrix (0 : ℂ_[3]) (-1) 3 * printedRootMatrixOdd 3 α β 1 ≠
        printedRootMatrixOdd 3 α β 0 ∧
      printedRootMatrixOdd 3 α β 1 ≠ rootMatrix (0 : ℂ_[3]) (-1) α β 3 1 := by
  obtain ⟨α, β, hpair, _⟩ := exists_heckeRootPair_padicComplex (0 : ℂ_[3]) (-1)
  exact ⟨α, β, hpair, erratum_frobeniusStepMatrix_mul_printedRootMatrixOdd_ne hpair,
    erratum_printedRootMatrixOdd_ne_rootMatrix hpair⟩

/-! ### Erratum 2: Printed hypothesis $|a_p| > 0$ in Lemma `\label{evaluation}` -/

/-- **Erratum 2 (part a):** at $p = 3$, $a_3 = 1$, $\varepsilon = 1$, we have $\|a_3\| = 1 > 0$,
yet the $(0, 0)$ and $(0, 1)$ entries of `frobeniusStepMatrix 1 1 3 ^ n` have norm $1$ for all
$n \ge 1$. -/
theorem erratum_evaluation_frobeniusStepMatrix_pow_norm :
    ∀ n : ℕ, 1 ≤ n →
      ‖((frobeniusStepMatrix (1 : ℂ_[3]) 1 3) ^ n) 0 0‖ = 1 ∧
      ‖((frobeniusStepMatrix (1 : ℂ_[3]) 1 3) ^ n) 0 1‖ = 1 := by
  have hp3 : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using PadicComplex.norm_p 3
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    set A := frobeniusStepMatrix (1 : ℂ_[3]) 1 3
    have h00 : (A ^ (k + 1)) 0 0 = (A ^ k) 0 0 - 3 * (A ^ k) 0 1 := by
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      simp [A]
      ring
    have h01 : (A ^ (k + 1)) 0 1 = (A ^ k) 0 0 := by
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      simp [A]
    have h3 : ‖(3 : ℂ_[3]) * (A ^ k) 0 1‖ = (3 : ℝ)⁻¹ := by
      rw [norm_mul, hp3, ih.2, mul_one]
    have hne : ‖(A ^ k) 0 0‖ ≠ ‖-(3 * (A ^ k) 0 1)‖ := by
      rw [norm_neg, ih.1, h3]
      norm_num
    refine ⟨?_, ?_⟩
    · rw [h00, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne,
        norm_neg, ih.1, h3]
      norm_num
    · rw [h01, ih.1]

private theorem coeff_one_X_add_one_pow {K : Type*} [CommRing K] (k : ℕ) :
    ((Polynomial.X + 1 : K[X]) ^ k).coeff 1 = (k : K) := by
  induction k with
  | zero => simp [Polynomial.coeff_one]
  | succ k ih =>
    rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X, ih]
    have h0 : ((Polynomial.X + 1 : K[X]) ^ k).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp
    rw [h0, Nat.cast_succ, add_comm]

private theorem coeff_one_cyclotomic_three_pow_comp_one_add_sub (n : ℕ) :
    ((Polynomial.cyclotomic (3 ^ (n + 1)) ℂ_[3]).comp (Polynomial.X + 1) -
        Polynomial.C (3 : ℂ_[3])).coeff 0 = 0 ∧
    ((Polynomial.cyclotomic (3 ^ (n + 1)) ℂ_[3]).comp (Polynomial.X + 1) -
        Polynomial.C (3 : ℂ_[3])).coeff 1 = (3 : ℂ_[3]) ^ (n + 1) := by
  have hcyc : (Polynomial.cyclotomic (3 ^ (n + 1)) ℂ_[3]).comp (Polynomial.X + 1) -
      Polynomial.C (3 : ℂ_[3]) =
      ((Polynomial.X + 1 : ℂ_[3][X]) ^ (3 ^ n) - 1) +
        ((Polynomial.X + 1 : ℂ_[3][X]) ^ (2 * 3 ^ n) - 1) := by
    rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.fact_prime_three.out,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, pow_zero, pow_one, ← pow_mul, mul_comm (3 ^ n) 2,
      Polynomial.add_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.pow_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
    have hC3 : Polynomial.C (3 : ℂ_[3]) = 1 + 1 + 1 := by
      rw [show (3 : ℂ_[3]) = 1 + 1 + 1 by norm_num, map_add, map_add, map_one]
    rw [hC3]
    ring
  rw [hcyc]
  constructor
  · rw [Polynomial.coeff_add, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_zero_eq_eval_zero]
    simp
  · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one, one_ne_zero,
      ↓reduceIte, sub_zero, coeff_one_X_add_one_pow, pow_succ']
    push_cast
    ring

/-- **Erratum 2 (part b):** at $p = 3$, $a_3 = 1$, $\varepsilon = 1$, for any ordered Hecke root
pair $(\alpha, \beta)$ with $\|\beta\| \le \|\alpha\|$, the linear $T$-coefficient of entry
$(0, 1)$ of $\mathcal{Log}_{a_3}^{(n+1)}(1 + T) - \mathcal{Log}_{a_3}^{(n)}(1 + T)$ has constant
norm $9$ for all $n \ge 1$. -/
theorem erratum_evaluation_coeff_one_diff_norm {α β : ℂ_[3]}
    (h : IsHeckeRootPair (1 : ℂ_[3]) 1 3 α β) (hβα : ‖β‖ ≤ ‖α‖) :
    ∀ n : ℕ, 1 ≤ n →
      ‖(logMatrixApproxOneAdd (1 : ℂ_[3]) 1 α β 3 (n + 1) 0 1 -
          logMatrixApproxOneAdd (1 : ℂ_[3]) 1 α β 3 n 0 1).coeff 1‖ = 9 := by
  have hp3 : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using PadicComplex.norm_p 3
  obtain ⟨_, hβ⟩ := norm_roots_of_ordinary h norm_one norm_one hβα
  have hεp : (1 : ℂ_[3]) * (3 : ℂ_[3]) ≠ 0 := mul_prime_ne_zero (p := 3) norm_one
  intro n hn
  rw [logMatrixApproxOneAdd_apply, logMatrixApproxOneAdd_apply, ← Polynomial.sub_comp]
  have hdiff := congrFun (congrFun (logMatrixApprox_succ_sub (1 : ℂ_[3]) 1 α β 3 n hεp) 0) 1
  rw [Matrix.sub_apply] at hdiff
  rw [hdiff]
  set P := ((List.range n).map fun i ↦ cyclotomicStepMatrix (1 : ℂ_[3]) 1 3 (i + 1)).prod
  set D := cyclotomicStepMatrix (1 : ℂ_[3]) 1 3 (n + 1) -
    (frobeniusStepMatrix (1 : ℂ_[3]) 1 3).map Polynomial.C
  set R := (rootMatrix (1 : ℂ_[3]) 1 α β 3 (n + 1)).map Polynomial.C
  have hD00 : D 0 0 = 0 := by simp [D]
  have hD01 : D 0 1 = 0 := by simp [D]
  have hD11 : D 1 1 = 0 := by simp [D]
  have hD10 : D 1 0 =
      -(Polynomial.cyclotomic (3 ^ (n + 1)) ℂ_[3] - Polynomial.C (3 : ℂ_[3])) := by
    simp [D]
    ring
  have hDR0 : (D * R) 0 1 = 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two, hD00, hD01]
  have hDR1 : (D * R) 1 1 = D 1 0 * R 0 1 := by simp [Matrix.mul_apply, Fin.sum_univ_two, hD11]
  have hPDR : (P * D * R) 0 1 = P 0 1 * D 1 0 * R 0 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two, hDR0, hDR1, mul_zero, zero_add,
      mul_assoc]
  rw [hPDR, Polynomial.mul_comp, Polynomial.mul_comp]
  have hR_eq : (R 0 1).comp (Polynomial.X + 1) =
      Polynomial.C (rootMatrix (1 : ℂ_[3]) 1 α β 3 (n + 1) 0 1) := by
    simp [R]
  rw [hR_eq, Polynomial.coeff_mul_C]
  have hcoeff_prod : ((P 0 1).comp (Polynomial.X + 1) * (D 1 0).comp (Polynomial.X + 1)).coeff 1 =
      ((P 0 1).comp (Polynomial.X + 1)).coeff 0 * ((D 1 0).comp (Polynomial.X + 1)).coeff 1 +
      ((P 0 1).comp (Polynomial.X + 1)).coeff 1 * ((D 1 0).comp (Polynomial.X + 1)).coeff 0 := by
    rw [Polynomial.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
      Finset.sum_pair (by decide)]
  obtain ⟨hD0, hD1⟩ := coeff_one_cyclotomic_three_pow_comp_one_add_sub n
  have hD_comp : (D 1 0).comp (Polynomial.X + 1) =
      -((Polynomial.cyclotomic (3 ^ (n + 1)) ℂ_[3]).comp (Polynomial.X + 1) -
        Polynomial.C (3 : ℂ_[3])) := by
    rw [hD10, Polynomial.neg_comp, Polynomial.sub_comp, Polynomial.C_comp]
  rw [hcoeff_prod, hD_comp, Polynomial.coeff_neg, Polynomial.coeff_neg, hD0, neg_zero, mul_zero,
    add_zero, hD1]
  have hP_eval : ((P 0 1).comp (Polynomial.X + 1)).coeff 0 =
      ((frobeniusStepMatrix (1 : ℂ_[3]) 1 3) ^ n) 0 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, zero_add]
    have hmap : P.map (Polynomial.eval (1 : ℂ_[3])) =
        (frobeniusStepMatrix (1 : ℂ_[3]) 1 3) ^ n := by
      change (Polynomial.evalRingHom (1 : ℂ_[3])).mapMatrix P = _
      rw [map_list_prod, List.map_map]
      have hstep : ((List.range n).map
          ((Polynomial.evalRingHom (1 : ℂ_[3])).mapMatrix ∘
            fun i ↦ cyclotomicStepMatrix (1 : ℂ_[3]) 1 3 (i + 1))) =
          List.replicate n (frobeniusStepMatrix (1 : ℂ_[3]) 1 3) := by
        refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate,
          Function.comp_apply]
        exact eval_cyclotomicStepMatrix_of_pow_eq_one 1 1 (by simp : (1 : ℂ_[3]) ^ (3 ^ 0) = 1)
          (Nat.zero_lt_succ i)
      rw [hstep, List.prod_replicate]
    exact congrFun (congrFun hmap 0) 1
  rw [hP_eval, norm_mul, norm_mul, norm_neg,
    (erratum_evaluation_frobeniusStepMatrix_pow_norm n hn).2, one_mul, norm_pow, hp3,
    rootMatrix_entry_zero h norm_one, norm_neg, norm_pow, norm_inv,
    rootMatrixShift_of_ne_two (by decide)]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hβ, inv_inv]
  have h3r : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
  rw [h3r, show 2 + (n + 1) = (n + 1) + 2 by omega, pow_add (3 : ℝ) (n + 1) 2,
    ← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity)]
  norm_num

/-- **Erratum 2 (part c):** at $p = 3$, $a_3 = 1$, $\varepsilon = 1$, we have $\|a_3\| = 1 > 0$,
yet the linear $T$-coefficient of entry $(0, 1)$ of $\mathcal{Log}_{a_3}^{(n)}(1 + T)$ fails to be
Cauchy. -/
theorem erratum_evaluation_not_cauchySeq {α β : ℂ_[3]}
    (h : IsHeckeRootPair (1 : ℂ_[3]) 1 3 α β) (hβα : ‖β‖ ≤ ‖α‖) :
    ¬ CauchySeq fun n ↦ (logMatrixApproxOneAdd (1 : ℂ_[3]) 1 α β 3 n 0 1).coeff 1 := by
  intro hc
  rw [Metric.cauchySeq_iff] at hc
  obtain ⟨N, hN⟩ := hc 1 zero_lt_one
  have h1 := hN (max N 1 + 1) (by omega) (max N 1) (le_max_left N 1)
  rw [dist_eq_norm, ← Polynomial.coeff_sub,
    erratum_evaluation_coeff_one_diff_norm h hβα (max N 1) (le_max_right N 1)] at h1
  norm_num at h1

/-- Non-vacuous combined counterexample for Erratum 2 at $p = 3$, $a_3 = 1$, $\varepsilon = 1$,
showing $\|1\| = 1 > 0$ yet entry $(0, 1)$ fails to converge. -/
theorem exists_erratum_evaluation_counterexample :
    0 < ‖(1 : ℂ_[3])‖ ∧
      ∃ α β : ℂ_[3],
        IsHeckeRootPair (1 : ℂ_[3]) 1 3 α β ∧
        ‖β‖ ≤ ‖α‖ ∧
        (∀ n : ℕ, 1 ≤ n →
          ‖((frobeniusStepMatrix (1 : ℂ_[3]) 1 3) ^ n) 0 1‖ = 1) ∧
        (∀ n : ℕ, 1 ≤ n →
          ‖(logMatrixApproxOneAdd (1 : ℂ_[3]) 1 α β 3 (n + 1) 0 1 -
              logMatrixApproxOneAdd (1 : ℂ_[3]) 1 α β 3 n 0 1).coeff 1‖ = 9) ∧
        ¬ CauchySeq fun n ↦ (logMatrixApproxOneAdd (1 : ℂ_[3]) 1 α β 3 n 0 1).coeff 1 := by
  obtain ⟨α, β, hpair, hle⟩ := exists_heckeRootPair_padicComplex (1 : ℂ_[3]) 1
  exact ⟨by simp, α, β, hpair, hle,
    fun n hn ↦ (erratum_evaluation_frobeniusStepMatrix_pow_norm n hn).2,
    erratum_evaluation_coeff_one_diff_norm hpair hle,
    erratum_evaluation_not_cauchySeq hpair hle⟩

end Papers.arxiv_2211_08334

end
