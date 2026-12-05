module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, "Tur\'an
   Inequalities for Infinite Product Generating Functions", arXiv:2207.09409v1,
   https://arxiv.org/abs/2207.09409v1, DOI: https://doi.org/10.1007/s11139-023-00763-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Turan
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2207_09409.AssocPoly
public import Papers.arxiv_2207_09409.BasicFormulas
public import Papers.arxiv_2207_09409.Defs
public import Papers.arxiv_2207_09409.GeneratingAndRecords

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Laguerre Identification, Turán Inequality for $\psi_1 = \mathrm{id}$, and Open Challenges

Formalizes Section 5 ("Turán inequalities") and the corresponding Abstract claim for Bernhard Heim
and Markus Neuhauser, *Turán Inequalities for Infinite Product Generating Functions*
(`arXiv:2207.09409`), under standard Lean axioms:

1. **Laguerre identification**: `assocPoly_id_eq_mul_genLaguerre` over any characteristic-zero
   field `K` (`1 ≤ n`) and `eval_assocPoly_psiSeq_one_eq_genLaguerre` over `ℝ`.
2. **Turán inequalities for $\psi_1 = \mathrm{id}$**:
   `eval_turanPoly_psiSeq_one_eq_weighted_genLaguerre`, `eval_turanPoly_psiSeq_one_nonneg` (`2 ≤ n`,
   all `x : ℝ`), `eval_turanPoly_psiSeq_one_pos_iff` (`↔ x ≠ 0`),
   `isLogConcaveAt_eval_assocPoly_psiSeq_one`, `isStrictLogConcaveAt_eval_assocPoly_psiSeq_one_iff`,
   and the exact Skovgaard sum-of-squares relation (`genLaguerreTuran_psiSeq_one_sos`) with an
   explicit non-sufficiency witness at `n = 2`.
3. **Section 5.1 and Abstract discrepancy witnesses**: `eval_turanPoly_psiSeq_one_at_one_neg`
   (`-1 / 2 < 0` at `n = 1, x = 1`), `assocPoly_const_one_two_ne_genLaguerre` (`1 ≠ 3 / 2` for the
   printed `\psi_1(n) = 1` typo), plus display witnesses for the missing `x^2` factor and Skovgaard
   upper-index shift in Section 5.1.
4. **Section 5.2 Open Challenges and Challenge 3 disproof**: formal statements and equivalences for
   Challenge 1 (`challengePartitionLogConcave`, `challengePlanePartitionLogConcave`, and their
   complex zero-distribution formulations), Challenge 2 (`challengeSmallDegPsiTuran`), and the
   repaired `x = 1` Challenge 3 (`challengeModZeroPsiTuranAtOne`), together with exact negative
   counterexamples to the unrestricted-`x` wording at `(d, n, x) = (5, 3, 5)` and `(5, 6, 1 / 4)`.

## Main declarations

* `Papers.arxiv_2207_09409.assocPoly_id_eq_mul_genLaguerre`,
  `Papers.arxiv_2207_09409.eval_assocPoly_psiSeq_one_eq_genLaguerre`.
* `Papers.arxiv_2207_09409.eval_turanPoly_psiSeq_one_eq_weighted_genLaguerre`,
  `Papers.arxiv_2207_09409.eval_turanPoly_psiSeq_one_nonneg`,
  `Papers.arxiv_2207_09409.eval_turanPoly_psiSeq_one_pos_iff`,
  `Papers.arxiv_2207_09409.isLogConcaveAt_eval_assocPoly_psiSeq_one`,
  `Papers.arxiv_2207_09409.genLaguerreTuran_psiSeq_one_sos`,
  `Papers.arxiv_2207_09409.skovgaard_turan_not_sufficient_at_two`.
* `Papers.arxiv_2207_09409.eval_turanPoly_psiSeq_one_at_one_neg`,
  `Papers.arxiv_2207_09409.assocPoly_const_one_two_ne_genLaguerre`.
* `Papers.arxiv_2207_09409.challengePartitionLogConcave`,
  `Papers.arxiv_2207_09409.challengePlanePartitionLogConcave`,
  `Papers.arxiv_2207_09409.challengeSmallDegPsiTuran`,
  `Papers.arxiv_2207_09409.challengeModZeroPsiTuranAtOne`,
  `Papers.arxiv_2207_09409.eval_turanPoly_psiSeq_five_three_at_five_neg`,
  `Papers.arxiv_2207_09409.eval_turanPoly_psiSeq_five_six_at_quarter_neg`,
  `Papers.arxiv_2207_09409.not_forall_turanPoly_psiSeq_mod_zero_nonneg`.

## Source correspondence

* `HN_Turan_19072022.tex` (`arXiv:2207.09409v1`):
  Abstract (`lines 148, 165-168`), Section 5 (`lines 826-844`), Subsection 5.1 (`lines 845-874`),
  and Subsection 5.2 Challenges (`lines 875-894`).

## Formalization notes

See `README.md#formalization-notes` for Abstract `line 167` (`n ≥ 2` omitted), Section 5.1
`line 847` (`\psi_1(n) = 1` typo for `\psi_1(n) = n`), `lines 861-865` (Skovgaard sum index and
denominator), `lines 869-871` (missing `x^2` factor), and Section 5.2.3 `lines 892-893` (missing
`x = 1` specialization).
-/

public section

noncomputable section

namespace Papers.arxiv_2207_09409

open Finset Polynomial
open scoped BigOperators Nat PowerSeries

/-! ### 1. Identification $P_n^{\mathrm{id}}(X) = \frac{X}{n} L_{n-1}^{(1)}(-X)$ -/

/-- Over any field `K` of characteristic `0` and any `n ≥ 1`, the associated polynomial for
`g k = (k : K)` coincides with `(X / n) * L_{n - 1}^{(1)}(-X)`. -/
theorem assocPoly_id_eq_mul_genLaguerre {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) :
    assocPoly (fun k ↦ (k : K)) n =
      C (1 / (n : K)) * X * (Polynomial.genLaguerre K 1 (n - 1)).comp (-X) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have h_eval : ∀ x : K,
      (assocPoly (fun k ↦ (k : K)) (m + 1)).eval x =
        (C (1 / ((m + 1 : ℕ) : K)) * X * (Polynomial.genLaguerre K 1 m).comp (-X)).eval x := by
    intro x
    set G : K⟦X⟧ := PowerSeries.mk fun _ ↦ (1 : K)
    set U : K⟦X⟧ := x • (PowerSeries.X * G)
    have hlog_eq :
        (x • PowerSeries.mk fun k : ℕ ↦ if k = 0 then (0 : K) else (k : K) / (k : K)) = U := by
      ext k
      cases k with
      | zero => simp [U]
      | succ j =>
        have hj : ((j : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
        simp [U, G, smul_eq_mul, div_self hj]
    have hU_const : PowerSeries.constantCoeff U = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [U]
    have hnil : PowerSeries.HasSubst U := PowerSeries.HasSubst.of_constantCoeff_zero hU_const
    have hU_deriv : PowerSeries.derivative U = x • Polynomial.genLaguerreNegBinomSeries K 1 := by
      ext k
      have hU_coeff : PowerSeries.coeff (k + 1) U = x := by
        simp [U, G, smul_eq_mul]
      have hch : Ring.choose ((1 : K) + (k : K)) k = (k : K) + 1 := by
        rw [show (1 : K) + (k : K) = ((k + 1 : ℕ) : K) by push_cast; ring, Ring.choose_natCast,
          Nat.choose_succ_self_right]
        push_cast
        ring
      rw [PowerSeries.coeff_derivative, hU_coeff, PowerSeries.coeff_smul,
        Polynomial.coeff_genLaguerreNegBinomSeries, smul_eq_mul, hch]
    have hmk := congr_arg PowerSeries.derivative (mk_eval_assocPoly (fun k ↦ (k : K)) x)
    rw [hlog_eq, PowerSeries.derivative_subst hnil, PowerSeries.derivative_exp, hU_deriv] at hmk
    have hrhs :
        (PowerSeries.exp K).subst U * (x • Polynomial.genLaguerreNegBinomSeries K 1) =
          x • PowerSeries.mk (fun k ↦ (Polynomial.genLaguerre K 1 k).eval (-x)) := by
      have hgen := Polynomial.mk_eval_genLaguerre K 1 (-x)
      have hU_neg : (-(-x)) • (PowerSeries.X * G) = U := by
        simp [U]
      rw [hU_neg] at hgen
      rw [mul_smul_comm, mul_comm, ← hgen]
    rw [hrhs] at hmk
    have hcoeff := congr_arg (PowerSeries.coeff m) hmk
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_smul,
      PowerSeries.coeff_mk, smul_eq_mul] at hcoeff
    have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have heval_eq : (assocPoly (fun k ↦ (k : K)) (m + 1)).eval x =
        x * (Polynomial.genLaguerre K 1 m).eval (-x) / ((m + 1 : ℕ) : K) := by
      rw [eq_div_iff hm1]
      push_cast at hcoeff ⊢
      exact hcoeff
    rw [heval_eq]
    simp only [eval_mul, eval_C, eval_X, eval_comp, eval_neg]
    ring
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact Polynomial.funext h_eval

/-- Real specialization of `assocPoly_id_eq_mul_genLaguerre` for `ψ₁(k) = k` (`1 ≤ n`). -/
theorem eval_assocPoly_psiSeq_one_eq_genLaguerre {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (assocPoly (psiSeq 1) n).eval x =
      (x / (n : ℝ)) * (Polynomial.genLaguerre ℝ 1 (n - 1)).eval (-x) := by
  have hpsi : psiSeq 1 = (fun k : ℕ ↦ (k : ℝ)) := by
    ext k
    simp [psiSeq_apply]
  rw [hpsi, assocPoly_id_eq_mul_genLaguerre hn]
  simp only [eval_mul, eval_C, eval_X, eval_comp, eval_neg]
  ring

/-! ### 2. Turán Inequalities for $\psi_1 = \mathrm{id}$ via Szegő & Skovgaard -/

/-- Exact weighted Laguerre representation of $\Delta_n^{\psi_1}(x)$ for `2 ≤ n` and `x : ℝ`. -/
theorem eval_turanPoly_psiSeq_one_eq_weighted_genLaguerre {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    (turanPoly (psiSeq 1) n).eval x =
      x ^ 2 *
        (((Polynomial.genLaguerre ℝ 1 (n - 1)).eval (-x)) ^ 2 / (n : ℝ) ^ 2 -
          (Polynomial.genLaguerre ℝ 1 (n - 2)).eval (-x) *
            (Polynomial.genLaguerre ℝ 1 n).eval (-x) / (((n : ℝ) - 1) * ((n : ℝ) + 1))) := by
  rw [eval_turanPoly_of_one_le (psiSeq 1) (by omega) x,
    eval_assocPoly_psiSeq_one_eq_genLaguerre (by omega) x,
    eval_assocPoly_psiSeq_one_eq_genLaguerre (by omega) x,
    eval_assocPoly_psiSeq_one_eq_genLaguerre (by omega) x]
  have hsub2 : n - 1 - 1 = n - 2 := by omega
  have hadd1 : n + 1 - 1 = n := by omega
  have hcast_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast_add : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
    push_cast
    ring
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnm1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnp1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hsub2, hadd1, hcast_sub, hcast_add]
  field_simp [hn0, hnm1, hnp1]

/-- Global Turán inequality for $\psi_1 = \mathrm{id}$ (`Section 5.1`): for all `n ≥ 2` and all
`x : ℝ`, `0 ≤ (turanPoly (psiSeq 1) n).eval x`. -/
theorem eval_turanPoly_psiSeq_one_nonneg {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    0 ≤ (turanPoly (psiSeq 1) n).eval x := by
  rw [eval_turanPoly_psiSeq_one_eq_weighted_genLaguerre hn x]
  have hlag := Polynomial.genLaguerre_one_weighted_turan_nonneg (n := n - 1) (by omega) (-x)
  have hsub2 : n - 1 - 1 = n - 2 := by omega
  have hadd1 : n - 1 + 1 = n := by omega
  have hcast1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hcast2 : ((n - 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hcast0 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hsub2, hadd1, hcast1, hcast2, hcast0] at hlag
  exact mul_nonneg (sq_nonneg x) hlag

/-- Strict Turán positivity for $\psi_1 = \mathrm{id}$ (`n ≥ 2`, `x : ℝ`) holds if and only if
`x ≠ 0`. -/
theorem eval_turanPoly_psiSeq_one_pos_iff {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    0 < (turanPoly (psiSeq 1) n).eval x ↔ x ≠ 0 := by
  rw [eval_turanPoly_psiSeq_one_eq_weighted_genLaguerre hn x]
  have hlag := Polynomial.genLaguerre_one_weighted_turan_pos_iff (n := n - 1) (by omega) (-x)
  have hsub2 : n - 1 - 1 = n - 2 := by omega
  have hadd1 : n - 1 + 1 = n := by omega
  have hcast1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hcast2 : ((n - 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hcast0 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hsub2, hadd1, hcast1, hcast2, hcast0, neg_ne_zero] at hlag
  constructor
  · intro h hx
    rw [hx, sq, mul_zero, zero_mul] at h
    exact lt_irrefl 0 h
  · intro hx
    exact mul_pos (sq_pos_of_ne_zero hx) (hlag.mpr hx)

/-- Log-concavity of $m \mapsto P_m^{\psi_1}(x)$ at every `n ≥ 2` and all `x : ℝ`. -/
theorem isLogConcaveAt_eval_assocPoly_psiSeq_one {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    IsLogConcaveAt (fun m ↦ (assocPoly (psiSeq 1) m).eval x) n :=
  (isLogConcaveAt_eval_assocPoly_iff (psiSeq 1) x (by omega)).mpr
    (eval_turanPoly_psiSeq_one_nonneg hn x)

/-- Strict log-concavity of $m \mapsto P_m^{\psi_1}(x)$ at `n ≥ 2` holds if and only if
`x ≠ 0`. -/
theorem isStrictLogConcaveAt_eval_assocPoly_psiSeq_one_iff {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    IsStrictLogConcaveAt (fun m ↦ (assocPoly (psiSeq 1) m).eval x) n ↔ x ≠ 0 := by
  rw [← logConcaveDiscr_pos_iff, ← eval_turanPoly_eq_logConcaveDiscr,
    eval_turanPoly_psiSeq_one_pos_iff hn x]

/-- Algebraic relation between $\Delta_n^{\psi_1}(x)$ and Skovgaard's unnormalized Laguerre Turán
polynomial `Polynomial.genLaguerreTuran ℝ 1 (n - 1)` for `2 ≤ n`. -/
theorem eval_turanPoly_psiSeq_one_eq_genLaguerreTuran_sub {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    (turanPoly (psiSeq 1) n).eval x =
      (x ^ 2 / ((n : ℝ) ^ 2 - 1)) * (Polynomial.genLaguerreTuran ℝ 1 (n - 1)).eval (-x) -
        (x ^ 2 / ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1))) *
          ((Polynomial.genLaguerre ℝ 1 (n - 1)).eval (-x)) ^ 2 := by
  rw [eval_turanPoly_psiSeq_one_eq_weighted_genLaguerre hn x,
    Polynomial.genLaguerreTuran_of_one_le ℝ 1 (by omega)]
  have hsub2 : n - 1 - 1 = n - 2 := by omega
  have hadd1 : n - 1 + 1 = n := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnm1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnp1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) ^ 2 - 1 ≠ 0 := by
    rw [show (n : ℝ) ^ 2 - 1 = ((n : ℝ) - 1) * ((n : ℝ) + 1) by ring]
    exact mul_ne_zero hnm1 hnp1
  simp only [eval_sub, eval_pow, eval_mul, hsub2, hadd1]
  field_simp [hn0, hnm1, hnp1, hn2]
  ring

/-- **Skovgaard's sum-of-squares expansion** for `Polynomial.genLaguerreTuran ℝ 1 (n - 1)`
bridged to $\Delta_n^{\psi_1}(x)$ (`Section 5.1`, `lines 859-866`): for `2 ≤ n`, Skovgaard's
unnormalized Turán expression is strictly positive for all `x : ℝ` and expands as a positive
weighted sum of squares of `L_k^{(0)}(-x)` (`0 ≤ k ≤ n - 1`), differing from
$\Delta_n^{\psi_1}(x)$ by the subtracted diagonal square term. -/
theorem genLaguerreTuran_psiSeq_one_sos {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    0 < (Polynomial.genLaguerreTuran ℝ 1 (n - 1)).eval (-x) ∧
      (turanPoly (psiSeq 1) n).eval x =
        (x ^ 2 / ((n : ℝ) ^ 2 - 1)) *
            (∑ k ∈ Finset.range n,
              Ring.choose ((n : ℝ) - 1) (n - 1 - k) /
                  ((n : ℝ) * ((n - 1).choose k : ℝ)) *
                (Polynomial.genLaguerre ℝ 0 k).eval (-x) ^ 2) -
          (x ^ 2 / ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1))) *
            ((Polynomial.genLaguerre ℝ 1 (n - 1)).eval (-x)) ^ 2 := by
  refine ⟨Polynomial.eval_genLaguerreTuran_pos zero_lt_one (by omega) (-x), ?_⟩
  rw [eval_turanPoly_psiSeq_one_eq_genLaguerreTuran_sub hn x,
    Polynomial.eval_genLaguerreTuran_eq_sum ℝ 1 (-x) (by omega)]
  have hsub_add : n - 1 + 1 = n := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hsub_add, hcast, show (1 : ℝ) + ((n : ℝ) - 1) - 1 = (n : ℝ) - 1 by ring,
    show (n : ℝ) - 1 + 1 = (n : ℝ) by ring, sub_self]

/-- Algebraic non-sufficiency of Skovgaard's unweighted Turán inequality at `n = 2` (and for
every `n ≥ 2`): `0 < a^2 - b` does not imply `0 ≤ a^2 / n^2 - b / ((n - 1)(n + 1))`, and at
`x = 0` (`L_m^{(1)}(0) = m + 1`) the Skovgaard term `(genLaguerreTuran ℝ 1 1).eval 0 = 1 > 0`
is cancelled to `0` by the subtracted diagonal square term. -/
theorem skovgaard_turan_not_sufficient_at_two :
    (0 < (2 : ℝ) ^ 2 - 7 / 2 ∧
      (2 : ℝ) ^ 2 / (2 : ℝ) ^ 2 - (7 / 2 : ℝ) / (((2 : ℝ) - 1) * ((2 : ℝ) + 1)) < 0) ∧
      ((Polynomial.genLaguerreTuran ℝ 1 1).eval 0 = 1 ∧
        ((Polynomial.genLaguerre ℝ 1 1).eval 0) ^ 2 / (2 : ℝ) ^ 2 -
          (Polynomial.genLaguerre ℝ 1 0).eval 0 * (Polynomial.genLaguerre ℝ 1 2).eval 0 /
            (((2 : ℝ) - 1) * ((2 : ℝ) + 1)) = 0) := by
  have h0 : (Polynomial.genLaguerre ℝ 1 0).eval 0 = 1 := by
    rw [Polynomial.eval_zero_genLaguerre_one ℝ 0]
    norm_num
  have h1 : (Polynomial.genLaguerre ℝ 1 1).eval 0 = 2 := by
    rw [Polynomial.eval_zero_genLaguerre_one ℝ 1]
    norm_num
  have h2 : (Polynomial.genLaguerre ℝ 1 2).eval 0 = 3 := by
    rw [Polynomial.eval_zero_genLaguerre_one ℝ 2]
    norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [Polynomial.genLaguerreTuran_of_one_le ℝ 1 le_rfl]
    simp only [eval_sub, eval_pow, eval_mul, h0, h1, h2]
    norm_num
  · rw [h0, h1, h2]
    norm_num

/-! ### 3. Section 5.1 and Abstract Discrepancy Witnesses -/

/-- Discrepancy witness for Abstract `line 167`: $\Delta_1^{\psi_1}(1) = -\frac{1}{2} < 0$, showing
that the Turán inequality $\Delta_n^{\mathrm{id}}(x) \ge 0$ requires `n ≥ 2`. -/
theorem eval_turanPoly_psiSeq_one_at_one_neg :
    (turanPoly (psiSeq 1) 1).eval 1 = -(1 / 2 : ℝ) ∧
      (turanPoly (psiSeq 1) 1).eval 1 < 0 := by
  rw [eval_turanPoly_one (isNormalizedArithFun_psiSeq 1) 1, psiSeq_apply]
  constructor <;> norm_num

/-- Discrepancy witness for Section 5.1 `line 847`: if $g(n) = 1$ (the printed typo `\psi_1(n) = 1`)
rather than $\psi_1(n) = n$, then $P_2^g(1) = 1 \neq \frac{3}{2} = \frac{1}{2} L_1^{(1)}(-1)$. -/
theorem assocPoly_const_one_two_ne_genLaguerre :
    (assocPoly (fun _ ↦ (1 : ℝ)) 2).eval 1 = 1 ∧
      (1 / 2 : ℝ) * (Polynomial.genLaguerre ℝ 1 1).eval (-1) = 3 / 2 ∧
      (assocPoly (fun _ ↦ (1 : ℝ)) 2).eval 1 ≠
        (1 / 2 : ℝ) * (Polynomial.genLaguerre ℝ 1 1).eval (-1) := by
  have hg : IsNormalizedArithFun (fun _ : ℕ ↦ (1 : ℝ)) := by simp
  have hP2 : (assocPoly (fun _ ↦ (1 : ℝ)) 2).eval 1 = 1 := by
    rw [eval_assocPoly_two hg]
    norm_num
  have hL1 : (1 / 2 : ℝ) * (Polynomial.genLaguerre ℝ 1 1).eval (-1) = 3 / 2 := by
    rw [Polynomial.genLaguerre_one, eval_sub, eval_C, eval_X]
    norm_num
  refine ⟨hP2, hL1, ?_⟩
  rw [hP2, hL1]
  norm_num

/-- Discrepancy witness for Section 5.1 `lines 869-871`: the displayed identity omits the factor
$x^2$; at `n = 2, x = 2`, $\Delta_2^{\psi_1}(2) = \frac{4}{3} \neq \frac{1}{3}$. -/
theorem turanPoly_psiSeq_one_two_at_two_ne_unweighted_genLaguerre :
    (turanPoly (psiSeq 1) 2).eval 2 ≠
      ((Polynomial.genLaguerre ℝ 1 1).eval (-2)) ^ 2 / (2 : ℝ) ^ 2 -
        (Polynomial.genLaguerre ℝ 1 0).eval (-2) * (Polynomial.genLaguerre ℝ 1 2).eval (-2) /
          ((2 : ℝ) ^ 2 - 1) := by
  have hΔ : (turanPoly (psiSeq 1) 2).eval 2 = 4 / 3 := by
    rw [turanPoly_psiSeq_one_two, eval_mul, eval_C, eval_pow, eval_X]
    norm_num
  have hL0 : (Polynomial.genLaguerre ℝ 1 0).eval (-2) = 1 := by simp
  have hL1 : (Polynomial.genLaguerre ℝ 1 1).eval (-2) = 4 := by
    rw [Polynomial.genLaguerre_one, eval_sub, eval_C, eval_X]
    norm_num
  have hL2 : (Polynomial.genLaguerre ℝ 1 2).eval (-2) = 11 := by
    have hrec := congrArg (eval (-2)) (Polynomial.genLaguerre_mul_add_two ℝ 1 0)
    simp only [Nat.cast_zero, zero_add, mul_zero, eval_mul, eval_C, eval_sub, eval_X,
      hL0, hL1] at hrec
    norm_num at hrec
    linarith
  rw [hΔ, hL0, hL1, hL2]
  norm_num

/-- Discrepancy witness for Section 5.1 `lines 861-865`: Skovgaard's sum has `n + 1` in the
denominator and upper limit `n`, not `n` and `n - 1`; at `α = 1, n = 1, x = 1`,
`(genLaguerreTuran ℝ 1 1).eval 1 = 1 / 2 ≠ 1`. -/
theorem genLaguerreTuran_one_one_at_one_ne_trunc_sum :
    (Polynomial.genLaguerreTuran ℝ 1 1).eval 1 ≠
      ∑ k ∈ Finset.range 1,
        Ring.choose ((1 : ℝ) + 1 - 1) (1 - k) / ((1 : ℝ) * ((1).choose k : ℝ)) *
          (Polynomial.genLaguerre ℝ 0 k).eval 1 ^ 2 := by
  have hL2 : (Polynomial.genLaguerre ℝ 1 2).eval 1 = 1 / 2 := by
    have hrec := congrArg (eval 1) (Polynomial.genLaguerre_mul_add_two ℝ 1 0)
    have hL1 : (Polynomial.genLaguerre ℝ 1 1).eval 1 = 1 := by
      rw [Polynomial.genLaguerre_one, eval_sub, eval_C, eval_X]
      norm_num
    simp only [Nat.cast_zero, zero_add, mul_zero, eval_mul, eval_C, eval_sub, eval_X,
      Polynomial.genLaguerre_zero, eval_one, hL1] at hrec
    norm_num at hrec
    linarith
  have hT : (Polynomial.genLaguerreTuran ℝ 1 1).eval 1 = 1 / 2 := by
    rw [Polynomial.genLaguerreTuran_of_one_le ℝ 1 le_rfl]
    have hL1 : (Polynomial.genLaguerre ℝ 1 1).eval 1 = 1 := by
      rw [Polynomial.genLaguerre_one, eval_sub, eval_C, eval_X]
      norm_num
    simp only [eval_sub, eval_pow, eval_mul, Nat.sub_self, Polynomial.genLaguerre_zero, eval_one,
      hL1, hL2]
    norm_num
  rw [hT, Finset.sum_range_one]
  simp

/-! ### 4. Section 5.2 Open Challenges and Challenge 3 Disproof -/

/-- Open Challenge 1a (`Section 5.2.1`, Nicolas 1978): log-concavity of the integer partition
function $p(n)$ for all $n > 25$. -/
def challengePartitionLogConcave : Prop :=
  ∀ n : ℕ, 25 < n → IsLogConcaveAt (fun m ↦ (Fintype.card m.Partition : ℝ)) n

theorem challengePartitionLogConcave_def :
    challengePartitionLogConcave =
      (∀ n : ℕ, 25 < n → IsLogConcaveAt (fun m ↦ (Fintype.card m.Partition : ℝ)) n) := by
  rfl

@[simp]
theorem challengePartitionLogConcave_iff :
    challengePartitionLogConcave ↔
      ∀ n : ℕ, 25 < n → IsLogConcaveAt (fun m ↦ (Fintype.card m.Partition : ℝ)) n := by
  rfl

/-- Natural-number formulation of `challengePartitionLogConcave`. -/
theorem challengePartitionLogConcave_iff_nat :
    challengePartitionLogConcave ↔
      ∀ n : ℕ, 25 < n → IsLogConcaveAt (fun m ↦ Fintype.card m.Partition) n := by
  simp only [challengePartitionLogConcave_iff, isLogConcaveAt_natCast_iff]

/-- Turán-polynomial formulation of `challengePartitionLogConcave` via $P_n^{\sigma_1}(1)$. -/
theorem challengePartitionLogConcave_iff_turanPoly :
    challengePartitionLogConcave ↔
      ∀ n : ℕ, 25 < n → 0 ≤ (turanPoly (sigmaSeq 1) n).eval 1 := by
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · have hlc := h n hn
    simp_rw [← eval_assocPoly_sigmaSeq_one_at_one] at hlc
    exact (isLogConcaveAt_eval_assocPoly_iff (sigmaSeq 1) 1 (by omega)).mp hlc
  · simp_rw [← eval_assocPoly_sigmaSeq_one_at_one]
    exact (isLogConcaveAt_eval_assocPoly_iff (sigmaSeq 1) 1 (by omega)).mpr (h n hn)

/-- Open Challenge 1b (`Section 5.2.1`, Ono–Pujahari–Rolen 2022): log-concavity of the plane
partition function $\mathrm{pp}(n)$ for all $n > 11$. -/
def challengePlanePartitionLogConcave : Prop :=
  ∀ n : ℕ, 11 < n → IsLogConcaveAt (fun m ↦ (Nat.card {π : PlanePartition // π.volume = m} : ℝ)) n

theorem challengePlanePartitionLogConcave_def :
    challengePlanePartitionLogConcave =
      (∀ n : ℕ, 11 < n →
        IsLogConcaveAt (fun m ↦ (Nat.card {π : PlanePartition // π.volume = m} : ℝ)) n) := by
  rfl

@[simp]
theorem challengePlanePartitionLogConcave_iff :
    challengePlanePartitionLogConcave ↔
      ∀ n : ℕ, 11 < n →
        IsLogConcaveAt (fun m ↦ (Nat.card {π : PlanePartition // π.volume = m} : ℝ)) n := by
  rfl

/-- Natural-number formulation of `challengePlanePartitionLogConcave`. -/
theorem challengePlanePartitionLogConcave_iff_nat :
    challengePlanePartitionLogConcave ↔
      ∀ n : ℕ, 11 < n →
        IsLogConcaveAt (fun m ↦ Nat.card {π : PlanePartition // π.volume = m}) n := by
  simp only [challengePlanePartitionLogConcave_iff, isLogConcaveAt_natCast_iff]

/-- Turán-polynomial formulation of `challengePlanePartitionLogConcave` via $P_n^{\sigma_2}(1)$. -/
theorem challengePlanePartitionLogConcave_iff_turanPoly :
    challengePlanePartitionLogConcave ↔
      ∀ n : ℕ, 11 < n → 0 ≤ (turanPoly (sigmaSeq 2) n).eval 1 := by
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · have hlc := h n hn
    simp_rw [← eval_assocPoly_sigmaSeq_two_at_one] at hlc
    exact (isLogConcaveAt_eval_assocPoly_iff (sigmaSeq 2) 1 (by omega)).mp hlc
  · simp_rw [← eval_assocPoly_sigmaSeq_two_at_one]
    exact (isLogConcaveAt_eval_assocPoly_iff (sigmaSeq 2) 1 (by omega)).mpr (h n hn)

/-- Factorization of `((assocPoly g m).eval 1 : ℂ)` over the complex zero multiset of
`(assocPoly g m).map Complex.ofRealHom` for any normalized arithmetic function `g`. -/
theorem eval_assocPoly_eq_div_factorial_mul_roots {g : ℕ → ℝ} (hg : IsNormalizedArithFun g)
    (m : ℕ) :
    (((assocPoly g m).eval 1 : ℝ) : ℂ) =
      (1 / (m.factorial : ℂ)) *
        (((assocPoly g m).map Complex.ofRealHom).roots.map (fun z : ℂ ↦ 1 - z)).prod := by
  set P : ℂ[X] := (assocPoly g m).map Complex.ofRealHom
  have hsp : P.Splits := IsAlgClosed.splits P
  have hev := hsp.eval_eq_prod_roots 1
  have hinj : Function.Injective Complex.ofRealHom := Complex.ofReal_injective
  have hlc : P.leadingCoeff = 1 / (m.factorial : ℂ) := by
    rw [show P = (assocPoly g m).map Complex.ofRealHom from rfl,
      Polynomial.leadingCoeff_map_of_injective hinj (assocPoly g m), Polynomial.leadingCoeff,
      natDegree_assocPoly hg m, coeff_assocPoly_self hg m]
    simp
  have hP1 : P.eval 1 = (((assocPoly g m).eval 1 : ℝ) : ℂ) := by
    rw [show P = (assocPoly g m).map Complex.ofRealHom from rfl,
      Polynomial.eval_one_map Complex.ofRealHom (assocPoly g m), Complex.ofRealHom_eq_coe]
  rw [← hP1, hev, hlc]

/-- Zero-distribution characterization of `0 ≤ (turanPoly g n).eval 1` for `1 ≤ n` in terms of
the complex zero multisets of `(assocPoly g m).map Complex.ofRealHom` (`m = n - 1, n, n + 1`). -/
theorem eval_turanPoly_at_one_nonneg_iff_complex_roots {g : ℕ → ℝ} (hg : IsNormalizedArithFun g)
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (turanPoly g n).eval 1 ↔
      (n : ℝ) *
          (((assocPoly g (n - 1)).map Complex.ofRealHom).roots.map (fun z : ℂ ↦ 1 - z)).prod.re *
          (((assocPoly g (n + 1)).map Complex.ofRealHom).roots.map (fun z : ℂ ↦ 1 - z)).prod.re ≤
        ((n : ℝ) + 1) *
          ((((assocPoly g n).map Complex.ofRealHom).roots.map
            (fun z : ℂ ↦ 1 - z)).prod.re) ^ 2 := by
  have hre : ∀ m : ℕ,
      (((assocPoly g m).map Complex.ofRealHom).roots.map (fun z : ℂ ↦ 1 - z)).prod.re =
        (m.factorial : ℝ) * (assocPoly g m).eval 1 := by
    intro m
    have hm := eval_assocPoly_eq_div_factorial_mul_roots hg m
    have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hprod :
        (((assocPoly g m).map Complex.ofRealHom).roots.map (fun z : ℂ ↦ 1 - z)).prod =
          (((m.factorial : ℝ) * (assocPoly g m).eval 1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_natCast]
      calc (((assocPoly g m).map Complex.ofRealHom).roots.map (fun z : ℂ ↦ 1 - z)).prod
          = (m.factorial : ℂ) * ((1 / (m.factorial : ℂ)) *
              (((assocPoly g m).map Complex.ofRealHom).roots.map (fun z : ℂ ↦ 1 - z)).prod) := by
            field_simp
        _ = (m.factorial : ℂ) * (((assocPoly g m).eval 1 : ℝ) : ℂ) := by rw [← hm]
    rw [hprod, Complex.ofReal_re]
  rw [hre (n - 1), hre (n + 1), hre n, eval_turanPoly_of_one_le g hn]
  have hnf_sub : (n : ℝ) * ((n - 1).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (by omega)
  have hnf_succ : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) * (n.factorial : ℝ) ^ 2 := by positivity
  have hid :
      ((n : ℝ) + 1) * ((n.factorial : ℝ) * (assocPoly g n).eval 1) ^ 2 -
        (n : ℝ) * (((n - 1).factorial : ℝ) * (assocPoly g (n - 1)).eval 1) *
          (((n + 1).factorial : ℝ) * (assocPoly g (n + 1)).eval 1) =
        (((n : ℝ) + 1) * (n.factorial : ℝ) ^ 2) *
          ((assocPoly g n).eval 1 ^ 2 -
            (assocPoly g (n - 1)).eval 1 * (assocPoly g (n + 1)).eval 1) := by
    rw [hnf_succ]
    calc ((n : ℝ) + 1) * ((n.factorial : ℝ) * (assocPoly g n).eval 1) ^ 2 -
          (n : ℝ) * (((n - 1).factorial : ℝ) * (assocPoly g (n - 1)).eval 1) *
            (((n : ℝ) + 1) * (n.factorial : ℝ) * (assocPoly g (n + 1)).eval 1)
        = ((n : ℝ) + 1) * (n.factorial : ℝ) ^ 2 * (assocPoly g n).eval 1 ^ 2 -
            ((n : ℝ) * ((n - 1).factorial : ℝ)) * (assocPoly g (n - 1)).eval 1 *
              (((n : ℝ) + 1) * (n.factorial : ℝ) * (assocPoly g (n + 1)).eval 1) := by ring
      _ = _ := by rw [hnf_sub]; ring
  constructor
  · intro hnn
    have hmul : 0 ≤ (((n : ℝ) + 1) * (n.factorial : ℝ) ^ 2) *
        ((assocPoly g n).eval 1 ^ 2 -
          (assocPoly g (n - 1)).eval 1 * (assocPoly g (n + 1)).eval 1) :=
      mul_nonneg hpos.le hnn
    linarith
  · intro hle
    have hmul : 0 ≤ (((n : ℝ) + 1) * (n.factorial : ℝ) ^ 2) *
        ((assocPoly g n).eval 1 ^ 2 -
          (assocPoly g (n - 1)).eval 1 * (assocPoly g (n + 1)).eval 1) := by linarith
    exact nonneg_of_mul_nonneg_right hmul hpos

/-- Zero-distribution formulation of Challenge 1a (`challengePartitionLogConcave`) in terms of the
complex zeros of `assocPoly (sigmaSeq 1)`. -/
theorem challengePartitionLogConcave_iff_zero_distribution :
    challengePartitionLogConcave ↔
      ∀ n : ℕ, 25 < n →
        (n : ℝ) *
            (((assocPoly (sigmaSeq 1) (n - 1)).map Complex.ofRealHom).roots.map
              (fun z : ℂ ↦ 1 - z)).prod.re *
            (((assocPoly (sigmaSeq 1) (n + 1)).map Complex.ofRealHom).roots.map
              (fun z : ℂ ↦ 1 - z)).prod.re ≤
          ((n : ℝ) + 1) *
            ((((assocPoly (sigmaSeq 1) n).map Complex.ofRealHom).roots.map
              (fun z : ℂ ↦ 1 - z)).prod.re) ^ 2 := by
  rw [challengePartitionLogConcave_iff_turanPoly]
  exact forall₂_congr fun n hn ↦
    eval_turanPoly_at_one_nonneg_iff_complex_roots (isNormalizedArithFun_sigmaSeq 1) (by omega)

/-- Zero-distribution formulation of Challenge 1b (`challengePlanePartitionLogConcave`) in terms of
the complex zeros of `assocPoly (sigmaSeq 2)`. -/
theorem challengePlanePartitionLogConcave_iff_zero_distribution :
    challengePlanePartitionLogConcave ↔
      ∀ n : ℕ, 11 < n →
        (n : ℝ) *
            (((assocPoly (sigmaSeq 2) (n - 1)).map Complex.ofRealHom).roots.map
              (fun z : ℂ ↦ 1 - z)).prod.re *
            (((assocPoly (sigmaSeq 2) (n + 1)).map Complex.ofRealHom).roots.map
              (fun z : ℂ ↦ 1 - z)).prod.re ≤
          ((n : ℝ) + 1) *
            ((((assocPoly (sigmaSeq 2) n).map Complex.ofRealHom).roots.map
              (fun z : ℂ ↦ 1 - z)).prod.re) ^ 2 := by
  rw [challengePlanePartitionLogConcave_iff_turanPoly]
  exact forall₂_congr fun n hn ↦
    eval_turanPoly_at_one_nonneg_iff_complex_roots (isNormalizedArithFun_sigmaSeq 2) (by omega)

/-- Threshold sharpness for Challenge 1a: `p(n)` fails log-concavity at `n = 25`. -/
theorem not_isLogConcaveAt_partition_twentyFive :
    ¬ IsLogConcaveAt (fun m ↦ (Fintype.card m.Partition : ℝ)) 25 := by
  have hex : 25 ∈ exceptionSet (sigmaSeq 1) :=
    (exceptionSet_sigmaSeq_one_inter_Icc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mpr (by decide)
  rw [mem_exceptionSet_iff] at hex
  simp_rw [← eval_assocPoly_sigmaSeq_one_at_one]
  rw [isLogConcaveAt_eval_assocPoly_iff (sigmaSeq 1) 1 (by omega)]
  exact not_le_of_gt hex.2

/-- Threshold sharpness for Challenge 1b: `pp(n)` fails log-concavity at `n = 11`. -/
theorem not_isLogConcaveAt_planePartition_eleven :
    ¬ IsLogConcaveAt (fun m ↦ (Nat.card {π : PlanePartition // π.volume = m} : ℝ)) 11 := by
  have hex : 11 ∈ exceptionSet (sigmaSeq 2) :=
    (exceptionSet_sigmaSeq_two_inter_Icc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mpr (by decide)
  rw [mem_exceptionSet_iff] at hex
  simp_rw [← eval_assocPoly_sigmaSeq_two_at_one]
  rw [isLogConcaveAt_eval_assocPoly_iff (sigmaSeq 2) 1 (by omega)]
  exact not_le_of_gt hex.2

/-- Open Challenge 2 (`Section 5.2.2`): for `2 ≤ d ≤ 4`, `2 ≤ n`, and all `x : ℝ`,
$\Delta_n^{\psi_d}(x) \ge 0$. -/
def challengeSmallDegPsiTuran : Prop :=
  ∀ d, 2 ≤ d → d ≤ 4 → ∀ n, 2 ≤ n → ∀ x : ℝ, 0 ≤ (turanPoly (psiSeq d) n).eval x

theorem challengeSmallDegPsiTuran_def :
    challengeSmallDegPsiTuran =
      (∀ d, 2 ≤ d → d ≤ 4 → ∀ n, 2 ≤ n → ∀ x : ℝ, 0 ≤ (turanPoly (psiSeq d) n).eval x) := by
  rfl

@[simp]
theorem challengeSmallDegPsiTuran_iff :
    challengeSmallDegPsiTuran ↔
      ∀ d, 2 ≤ d → d ≤ 4 → ∀ n, 2 ≤ n → ∀ x : ℝ, 0 ≤ (turanPoly (psiSeq d) n).eval x := by
  rfl

/-- Log-concavity formulation of `challengeSmallDegPsiTuran`. -/
theorem challengeSmallDegPsiTuran_iff_isLogConcaveAt :
    challengeSmallDegPsiTuran ↔
      ∀ d, 2 ≤ d → d ≤ 4 → ∀ n, 2 ≤ n → ∀ x : ℝ,
        IsLogConcaveAt (fun m ↦ (assocPoly (psiSeq d) m).eval x) n := by
  simp only [challengeSmallDegPsiTuran_iff]
  refine ⟨fun h d hd2 hd4 n hn x ↦ ?_, fun h d hd2 hd4 n hn x ↦ ?_⟩
  · exact (isLogConcaveAt_eval_assocPoly_iff (psiSeq d) x (by omega)).mpr (h d hd2 hd4 n hn x)
  · exact (isLogConcaveAt_eval_assocPoly_iff (psiSeq d) x (by omega)).mp (h d hd2 hd4 n hn x)

/-- Repaired Open Challenge 3 (`Section 5.2.3` at `x = 1`): for all `d ≥ 1` and `n ≥ 1` with
$n \equiv 0 \pmod{3}$, $\Delta_n^{\psi_d}(1) \ge 0$. -/
def challengeModZeroPsiTuranAtOne : Prop :=
  ∀ d, 1 ≤ d → ∀ n, 1 ≤ n → n % 3 = 0 → 0 ≤ (turanPoly (psiSeq d) n).eval 1

theorem challengeModZeroPsiTuranAtOne_def :
    challengeModZeroPsiTuranAtOne =
      (∀ d, 1 ≤ d → ∀ n, 1 ≤ n → n % 3 = 0 → 0 ≤ (turanPoly (psiSeq d) n).eval 1) := by
  rfl

@[simp]
theorem challengeModZeroPsiTuranAtOne_iff :
    challengeModZeroPsiTuranAtOne ↔
      ∀ d, 1 ≤ d → ∀ n, 1 ≤ n → n % 3 = 0 → 0 ≤ (turanPoly (psiSeq d) n).eval 1 := by
  rfl

/-- Verification of `challengeModZeroPsiTuranAtOne` at `d = 1` for all `n ≥ 1` divisible by `3`. -/
theorem challengeModZeroPsiTuranAtOne_one {n : ℕ} (hn : 1 ≤ n) (hmod : n % 3 = 0) :
    0 ≤ (turanPoly (psiSeq 1) n).eval 1 :=
  eval_turanPoly_psiSeq_one_nonneg (by omega) 1

/-- Counterexample (`(d, n, x) = (5, 3, 5)`, `Figure 2`) to the unrestricted-`x` wording of
Challenge 3 (`line 892`): $\Delta_3^{\psi_5}(5) = -\frac{2105375}{144} < 0$. -/
theorem eval_turanPoly_psiSeq_five_three_at_five_neg :
    (turanPoly (psiSeq 5) 3).eval 5 = -(2105375 / 144 : ℝ) ∧
      (turanPoly (psiSeq 5) 3).eval 5 < 0 := by
  rw [eval_turanPoly_three (isNormalizedArithFun_psiSeq 5) 5]
  simp only [psiSeq_apply, Nat.cast_ofNat]
  constructor <;> norm_num

private lemma sum_Icc_one_succ_real (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n + 1), f k = (∑ k ∈ Finset.Icc 1 n, f k) + f (n + 1) := by
  rw [Finset.sum_Icc_succ_top (by omega)]

/-- Counterexample (`(d, n, x) = (5, 6, 1 / 4)`, `n ≥ 6` and `6 % 3 = 0`, `Figure 2`) to the
unrestricted-`x` wording of Challenge 3 (`line 892`): $\Delta_6^{\psi_5}(1 / 4) < 0$. -/
theorem eval_turanPoly_psiSeq_five_six_at_quarter_neg :
    (turanPoly (psiSeq 5) 6).eval (1 / 4) = -(39033889629596681 / 8697308774400 : ℝ) ∧
      (turanPoly (psiSeq 5) 6).eval (1 / 4) < 0 := by
  have hP0 : (assocPoly (psiSeq 5) 0).eval (1 / 4 : ℝ) = 1 := by simp
  have hP1 : (assocPoly (psiSeq 5) 1).eval (1 / 4 : ℝ) = 1 / 4 := by
    rw [eval_assocPoly_one (isNormalizedArithFun_psiSeq 5)]
  have hP2 : (assocPoly (psiSeq 5) 2).eval (1 / 4 : ℝ) = 129 / 32 := by
    rw [eval_assocPoly_two (isNormalizedArithFun_psiSeq 5), psiSeq_apply]
    norm_num
  have hP3 : (assocPoly (psiSeq 5) 3).eval (1 / 4 : ℝ) = 8161 / 384 := by
    rw [eval_assocPoly_three (isNormalizedArithFun_psiSeq 5), psiSeq_apply, psiSeq_apply]
    norm_num
  have hP4 : (assocPoly (psiSeq 5) 4).eval (1 / 4 : ℝ) = 474241 / 6144 := by
    rw [eval_assocPoly_four (isNormalizedArithFun_psiSeq 5), psiSeq_apply, psiSeq_apply,
      psiSeq_apply]
    norm_num
  have hP5 : (assocPoly (psiSeq 5) 5).eval (1 / 4 : ℝ) = 10481387 / 40960 := by
    rw [eval_assocPoly_succ]
    simp only [sum_Icc_one_succ_real, Finset.Icc_self, Finset.sum_singleton, psiSeq_apply]
    norm_num [hP0, hP1, hP2, hP3, hP4]
  have hP6 : (assocPoly (psiSeq 5) 6).eval (1 / 4 : ℝ) = 2528321281 / 2949120 := by
    rw [eval_assocPoly_succ]
    simp only [sum_Icc_one_succ_real, Finset.Icc_self, Finset.sum_singleton, psiSeq_apply]
    norm_num [hP0, hP1, hP2, hP3, hP4, hP5]
  have hP7 : (assocPoly (psiSeq 5) 7).eval (1 / 4 : ℝ) = 238624571809 / 82575360 := by
    rw [eval_assocPoly_succ]
    simp only [sum_Icc_one_succ_real, Finset.Icc_self, Finset.sum_singleton, psiSeq_apply]
    norm_num [hP0, hP1, hP2, hP3, hP4, hP5, hP6]
  rw [eval_turanPoly_of_one_le (psiSeq 5) (by omega), show (6 : ℕ) - 1 = 5 by rfl,
    show (6 : ℕ) + 1 = 7 by rfl, hP5, hP6, hP7]
  constructor <;> norm_num

/-- Explicit disproof of the unrestricted-`x` statement of Challenge 3 (`line 892`) for all
`d ≥ 1` and `n ≥ 1` with `n % 3 = 0` (even strengthened to `n ≥ 6`). -/
theorem not_forall_turanPoly_psiSeq_mod_zero_nonneg :
    ¬ (∀ d ≥ 1, ∀ n ≥ 1, n % 3 = 0 → ∀ x : ℝ, 0 ≤ (turanPoly (psiSeq d) n).eval x) := by
  intro h
  exact eval_turanPoly_psiSeq_five_six_at_quarter_neg.2.not_ge
    (h 5 (by decide) 6 (by decide) (by decide) (1 / 4))

/-- Disproof of the unrestricted-`x` statement of Challenge 3 even under the hypothesis `n ≥ 6`. -/
theorem not_forall_turanPoly_psiSeq_mod_zero_ge_six_nonneg :
    ¬ (∀ d ≥ 1, ∀ n ≥ 6, n % 3 = 0 → ∀ x : ℝ, 0 ≤ (turanPoly (psiSeq d) n).eval x) := by
  intro h
  exact eval_turanPoly_psiSeq_five_six_at_quarter_neg.2.not_ge
    (h 5 (by decide) 6 (by decide) (by decide) (1 / 4))

end Papers.arxiv_2207_09409
