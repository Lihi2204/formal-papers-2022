module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Duverney, Iekata Shiokawa,
   "Irrationality exponents of semi-regular continued fractions", arXiv:2202.10738,
   https://arxiv.org/abs/2202.10738. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10738.AdamsDavisonApplications
public import Papers.arxiv_2202_10738.HypergeometricExpCF
public import Papers.arxiv_2202_10738.LehnerCF
public import Papers.arxiv_2202_10738.NegativeCF
public import PaperLib.NumberTheory.Transcendental.ElementaryValues

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Section 1 Remarks, `S_b(e)` Liouville Criterion, Section 7 Example 4, and Errata Witnesses

Formalizes the remaining remarks and applications of Daniel Duverney and Iekata Shiokawa,
*"Irrationality exponents of semi-regular continued fractions"* (`arXiv:2202.10738`):

1. **Section 1 subclass remarks (`main.tex:237-249`)**:
   - `(\ref{Form})` holds for all `IsSCF` and `IsNICF` (`IsSCF.irrationalityExponent_eq`,
     `IsNICF.irrationalityExponent_eq`).
   - For `IsLCF`: `μ = 2` whenever `(b_n, a_{n+1}) = (2, -1)` runs are bounded
     (`IsLCF.irrationalityExponent_eq_two_of_bdd_two_neg_runs`), whereas unconditionally
     `2 + limsup (log b_{n+1} / log q_n) = 2` (`IsLCF.form_rhs_eq_two`), so `(\ref{Form})` fails
     for every `s > 2` (`exists_isLCF_counterexample_form`).
   - For `IsNCF`: `(\ref{Form})` holds whenever consecutive runs of `b_n = 2` are bounded
     (`IsNCF.irrationalityExponent_eq_of_boundedTwoRuns`).
2. **`S_b(e)` Liouville theorem (`main.tex:1873`)**: derives Euler's regular continued fraction
   `e = [2; 1, 2, 1, 1, 4, 1, 1, 6, …]` from `ofContFract_cothSeq_eq_inv_tanh` (`b = 1`) and
   concludes `Liouville (adamsDavisonSeries (Real.exp 1) b)` for all `|b| ≥ 2`.
3. **Section 7 Example 4 (`main.tex:1930-1956`)**: `b_{3k-2} = b_{3k-1} = 2`,
   `b_{3k} = ⌊2^{σ^k}⌋` (`σ > 1`) satisfies `HasBoundedTwoRuns`, `n / log P_n → 0`, and
   `TauCeti.irrationalityExponent (srcfVal b₀ a (ex4B σ)) = ENNReal.ofReal (σ + 1) > 2` for every
   `a : ℕ → ℤ` with `a k ∈ {-1, 1}`.
4. **Case-1 errata witnesses**: `not_srcfDen_add_two_le_sum_pred` (`main.tex:1544` proof typo
   `q_{n+1} ≤ q_n + q_{n-1}`) and `not_isNCF_of_irrationalityExponent_one` (`Theorem \ref{ThHancl}`
   `s = 1` boundary exclusion from `IsNCF`).

## Main declarations

- `Papers.arxiv_2202_10738.IsSCF.irrationalityExponent_eq`,
  `Papers.arxiv_2202_10738.IsNICF.irrationalityExponent_eq`,
  `Papers.arxiv_2202_10738.IsLCF.irrationalityExponent_eq_two_of_bdd_two_neg_runs`,
  `Papers.arxiv_2202_10738.IsLCF.form_rhs_eq_two`,
  `Papers.arxiv_2202_10738.exists_isLCF_counterexample_form`,
  `Papers.arxiv_2202_10738.IsNCF.irrationalityExponent_eq_of_boundedTwoRuns`:
  Section 1 subclass remarks.
- `Papers.arxiv_2202_10738.eSeq`, `Papers.arxiv_2202_10738.exp_one_eq_ofContFract`,
  `Papers.arxiv_2202_10738.liouville_adamsDavisonSeries_exp_one`:
  Euler RCF for `e` and `Liouville (S_b(e))`.
- `Papers.arxiv_2202_10738.ex4B`, `Papers.arxiv_2202_10738.irrationalityExponent_ex4`:
  Section 7 Example 4.
- `Papers.arxiv_2202_10738.not_srcfDen_add_two_le_sum_pred`,
  `Papers.arxiv_2202_10738.not_isNCF_of_irrationalityExponent_one`:
  Case-1 errata witnesses.

## Source correspondence

- `main.tex`: Section 1 (`main.tex:237-249`), Section 3
  (`main.tex:669`), Section 6 (`main.tex:1544`), and Section 7 (`main.tex:1873, 1930-1956`).

## Formalization Notes

- `main.tex:1544`: prints `q_{n+1} = b_{n+1} q_n + a_n q_{n-1} ≤ q_n + q_{n-1}`, dropping
  `b_{n+1}` on the right (counterexample `not_srcfDen_add_two_le_sum_pred`); the intended upper
  bound `q_{n+1} ≤ b_{n+1} q_n + q_{n-1}` is proved unconditionally in `GeneralFormula.lean`.
-/

public section

namespace Papers.arxiv_2202_10738

open Filter Finset
open scoped ENNReal Topology

/-! ### Section 1 remarks on `IsSCF`, `IsNICF`, `IsLCF`, and `IsNCF` (`main.tex:237-249`) -/

/-- **Section 1 remark for SCF (`main.tex:237`)**: `(\ref{Form})` holds for every singular
continued fraction `IsSCF a b`. -/
theorem IsSCF.irrationalityExponent_eq (b₀ : ℤ) {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsSCF a b) :
    TauCeti.irrationalityExponent (srcfVal b₀ a b) =
      1 + limsup (fun n : ℕ ↦
        ENNReal.ofReal (Real.log (srcfDen a b (n + 1) : ℝ) /
          Real.log (srcfDen a b n : ℝ))) atTop ∧
    TauCeti.irrationalityExponent (srcfVal b₀ a b) =
      2 + limsup (fun n : ℕ ↦
        ENNReal.ofReal (Real.log (b n : ℝ) / Real.log (srcfDen a b n : ℝ))) atTop :=
  irrationalityExponent_srcfVal_eq_of_th1 b₀ h.isSRCF
    ((isTh1Hyp_def a b).mpr (Or.inr (Or.inr (Or.inl h.isTailSCF))))

/-- **Section 1 remark for NICF (`main.tex:237`)**: `(\ref{Form})` holds for every nearest
integer continued fraction `IsNICF a b`. -/
theorem IsNICF.irrationalityExponent_eq (b₀ : ℤ) {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsNICF a b) :
    TauCeti.irrationalityExponent (srcfVal b₀ a b) =
      1 + limsup (fun n : ℕ ↦
        ENNReal.ofReal (Real.log (srcfDen a b (n + 1) : ℝ) /
          Real.log (srcfDen a b n : ℝ))) atTop ∧
    TauCeti.irrationalityExponent (srcfVal b₀ a b) =
      2 + limsup (fun n : ℕ ↦
        ENNReal.ofReal (Real.log (b n : ℝ) / Real.log (srcfDen a b n : ℝ))) atTop :=
  irrationalityExponent_srcfVal_eq_of_th1 b₀ h.isSRCF
    ((isTh1Hyp_def a b).mpr (Or.inr (Or.inr (Or.inr h.isTailNICF))))

/-- For a Lehner continued fraction `IsLCF b₀ a b`, bounded runs of `(b n, a (n + 1)) = (2, -1)`
imply condition `(A)` (`HasBoundedNegRuns a`). -/
theorem IsLCF.hasBoundedNegRuns_of_bdd_two_neg_runs {b₀ : ℤ} {a : ℕ → ℤ} {b : ℕ → ℕ}
    (h : IsLCF b₀ a b)
    (hbdd : ∃ L : ℕ, ∀ m : ℕ, ∃ j < L, ¬ (b (m + j) = 2 ∧ a (m + j + 1) = -1)) :
    HasBoundedNegRuns a := by
  rw [hasBoundedNegRuns_def]
  rw [isLCF_def] at h
  obtain ⟨L, hL⟩ := hbdd
  refine ⟨L + 1, fun m ↦ ?_⟩
  obtain ⟨j, hjL, hj⟩ := hL m
  refine ⟨j + 1, by omega, ?_⟩
  rcases h.2.1 (m + j) with ⟨_, ha1⟩ | ⟨hb2, ha1⟩
  · rw [show m + (j + 1) = m + j + 1 by omega, ha1]; decide
  · exact absurd ⟨hb2, ha1⟩ hj

/-- **Section 1 remark for LCF (`main.tex:242-245`)**: every Lehner continued fraction for which
consecutive runs of `(b n, a (n + 1)) = (2, -1)` are bounded has irrationality exponent `2`. -/
theorem IsLCF.irrationalityExponent_eq_two_of_bdd_two_neg_runs {b₀ : ℤ} {a : ℕ → ℤ} {b : ℕ → ℕ}
    (h : IsLCF b₀ a b)
    (hbdd : ∃ L : ℕ, ∀ m : ℕ, ∃ j < L, ¬ (b (m + j) = 2 ∧ a (m + j + 1) = -1)) :
    TauCeti.irrationalityExponent (srcfVal b₀ a b) = 2 :=
  irrationalityExponent_srcfVal_eq_two_of_bdd b₀ h.isSRCF
    ((isTh1Hyp_def a b).mpr (Or.inl (h.hasBoundedNegRuns_of_bdd_two_neg_runs hbdd)))
    ⟨2, fun n ↦ by rcases ((isLCF_def b₀ a b).mp h).2.1 n with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega⟩

/-- Unconditionally for every Lehner continued fraction `IsLCF b₀ a b`, the partial-denominator
formula `2 + limsup (log b_n / log q_n)` from `(\ref{Form})` evaluates to `2` because `b_n ≤ 2`
and `q_n → +∞` by Tietze's theorem (`main.tex:238-242`). -/
theorem IsLCF.form_rhs_eq_two {b₀ : ℤ} {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsLCF b₀ a b) :
    2 + limsup (fun n : ℕ ↦
      ENNReal.ofReal (Real.log (b n : ℝ) / Real.log (srcfDen a b n : ℝ))) atTop = 2 := by
  have hq_tend : Tendsto (fun n : ℕ ↦ (srcfDen a b n : ℝ)) atTop atTop :=
    tendsto_intCast_atTop_atTop.comp (tendsto_srcfDen_atTop h.isSRCF.base)
  have hlog_tend : Tendsto (fun n : ℕ ↦ Real.log (srcfDen a b n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hq_tend
  have hupp : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (Real.log 2 / Real.log (srcfDen a b n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (hlog_tend.const_div_atTop (Real.log 2))
  have h0 : limsup (fun n : ℕ ↦
      ENNReal.ofReal (Real.log (b n : ℝ) / Real.log (srcfDen a b n : ℝ))) atTop = 0 := by
    refine le_antisymm ((limsup_le_limsup ?_).trans_eq hupp.limsup_eq) bot_le
    filter_upwards [hq_tend.eventually_ge_atTop 2] with n hn2
    have hlq : 0 < Real.log (srcfDen a b n : ℝ) := Real.log_pos (by linarith)
    have hb_pos : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast h.isSRCF.base.one_le n
    have hb_le2 : (b n : ℝ) ≤ 2 := by
      rcases ((isLCF_def b₀ a b).mp h).2.1 n with ⟨h1, _⟩ | ⟨h2, _⟩ <;> [rw [h1]; rw [h2]] <;>
        norm_num
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (Real.log_le_log hb_pos hb_le2) hlq.le)
  rw [h0, add_zero]

/-- **Section 1 failure of `(\ref{Form})` for LCF (`main.tex:240-242`)**: for every `s > 2`, there
exists an LCF `(b₀, a, b)` whose irrationality exponent is `s > 2`, whereas the partial-denominator
formula in `(\ref{Form})` evaluates to `2`. -/
theorem exists_isLCF_counterexample_form {s : ℝ} (hs : 2 < s) :
    ∃ (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ),
      IsLCF b₀ a b ∧
      TauCeti.irrationalityExponent (srcfVal b₀ a b) = ENNReal.ofReal s ∧
      2 < TauCeti.irrationalityExponent (srcfVal b₀ a b) ∧
      2 + limsup (fun n : ℕ ↦
        ENNReal.ofReal (Real.log (b n : ℝ) / Real.log (srcfDen a b n : ℝ))) atTop = 2 := by
  obtain ⟨m, hlcf, hmu⟩ := exists_exAlpha_irrationalityExponent_eq hs
  refine ⟨1, exAlphaA m, exAlphaB m, hlcf, hmu, ?_, hlcf.form_rhs_eq_two⟩
  rw [hmu, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hs

/-- **Section 1 remark for NCF (`main.tex:248-249`)**: `(\ref{Form})` holds for every negative
continued fraction `IsNCF a b` whose runs of consecutive `b n = 2` are bounded. -/
theorem IsNCF.irrationalityExponent_eq_of_boundedTwoRuns (b₀ : ℤ) {a : ℕ → ℤ} {b : ℕ → ℕ}
    (h : IsNCF a b) (hM : ∃ M : ℕ, ∀ m : ℕ, ∃ j < M, b (m + j) ≠ 2) :
    TauCeti.irrationalityExponent (srcfVal b₀ a b) =
      1 + limsup (fun n : ℕ ↦
        ENNReal.ofReal (Real.log (srcfDen a b (n + 1) : ℝ) /
          Real.log (srcfDen a b n : ℝ))) atTop ∧
    TauCeti.irrationalityExponent (srcfVal b₀ a b) =
      2 + limsup (fun n : ℕ ↦
        ENNReal.ofReal (Real.log (b n : ℝ) / Real.log (srcfDen a b n : ℝ))) atTop :=
  irrationalityExponent_srcfVal_eq_of_th1 b₀ h.isSRCF
    ((isTh1Hyp_def a b).mpr (Or.inr (Or.inl ((hasBoundedTwoRuns_def b).mpr
      ⟨⟨0, fun n _ ↦ ((isNCF_def a b).mp h).2.1 n⟩, hM⟩))))

/-! ### Euler's RCF of `e` and `Liouville (adamsDavisonSeries (Real.exp 1) b)` (`main.tex:1873`) -/

/-- Partial quotient sequence `[1, 2, 1, 1, 4, 1, 1, 6, …]` for `Real.exp 1`. -/
def eSeq (k : ℕ) : ℕ := if k % 3 = 1 then 2 * (k / 3 + 1) else 1

/-- Definitional formula for `eSeq`. -/
theorem eSeq_def (k : ℕ) : eSeq k = if k % 3 = 1 then 2 * (k / 3 + 1) else 1 := by rfl

/-- Positivity `1 ≤ eSeq k` for all `k : ℕ`. -/
theorem one_le_eSeq (k : ℕ) : 1 ≤ eSeq k := by
  dsimp only [eSeq]; split_ifs <;> omega

private lemma eSeq_subseq_rec {S : ℕ → ℤ}
    (hrec : ∀ n : ℕ, S (n + 2) = (eSeq (n + 1) : ℤ) * S (n + 1) + S n) (k : ℕ) :
    S (3 * (k + 2) + 1) =
      (cothSeq 1 (k + 1) : ℤ) * S (3 * (k + 1) + 1) + S (3 * k + 1) := by
  have h1 := hrec (3 * k + 1)
  have h2 := hrec (3 * k + 2)
  have h3 := hrec (3 * k + 3)
  have h4 := hrec (3 * k + 4)
  have h5 := hrec (3 * k + 5)
  have he2 : eSeq (3 * k + 2) = 1 := by simp [eSeq_def, show (3 * k + 2) % 3 = 2 by omega]
  have he3 : eSeq (3 * k + 3) = 1 := by simp [eSeq_def, show (3 * k + 3) % 3 = 0 by omega]
  have he4 : eSeq (3 * k + 4) = 2 * (k + 2) := by
    have hm : (3 * k + 4) % 3 = 1 := by omega
    have hd : (3 * k + 4) / 3 = k + 1 := by omega
    simp [eSeq_def, hm, hd]
  have he5 : eSeq (3 * k + 5) = 1 := by simp [eSeq_def, show (3 * k + 5) % 3 = 2 by omega]
  have he6 : eSeq (3 * k + 6) = 1 := by simp [eSeq_def, show (3 * k + 6) % 3 = 0 by omega]
  rw [show 3 * k + 1 + 2 = 3 * k + 3 by omega,
    show 3 * k + 1 + 1 = 3 * k + 2 by omega, he2] at h1
  rw [show 3 * k + 2 + 2 = 3 * k + 4 by omega,
    show 3 * k + 2 + 1 = 3 * k + 3 by omega, he3] at h2
  rw [show 3 * k + 3 + 2 = 3 * k + 5 by omega,
    show 3 * k + 3 + 1 = 3 * k + 4 by omega, he4] at h3
  rw [show 3 * k + 4 + 2 = 3 * k + 6 by omega,
    show 3 * k + 4 + 1 = 3 * k + 5 by omega, he5] at h4
  rw [show 3 * k + 5 + 2 = 3 * k + 7 by omega,
    show 3 * k + 5 + 1 = 3 * k + 6 by omega, he6] at h5
  have hc : (cothSeq 1 (k + 1) : ℤ) = 4 * (k : ℤ) + 10 := by
    simp only [cothSeq_def, mul_one]; push_cast; ring
  rw [show 3 * (k + 2) + 1 = 3 * k + 7 by omega,
    show 3 * (k + 1) + 1 = 3 * k + 4 by omega, hc]
  push_cast at h1 h2 h3 h4 h5
  linear_combination h5 + h4 + 2 * h3 - h2 + h1

private lemma eSeq_continuants_eq_coth_sum_sub (k : ℕ) :
    Real.contNum 2 eSeq (3 * k + 1) =
      Real.contNum 2 (cothSeq 1) k + (Real.contDen (cothSeq 1) k : ℤ) ∧
    Real.contDen eSeq (3 * k + 1) =
      Real.contNum 2 (cothSeq 1) k - (Real.contDen (cothSeq 1) k : ℤ) := by
  have hp_sub := eSeq_subseq_rec (S := Real.contNum 2 eSeq) fun n ↦ Real.contNum_add_two 2 eSeq n
  have hq_sub := eSeq_subseq_rec (S := fun n ↦ (Real.contDen eSeq n : ℤ)) fun n ↦ by
    push_cast [Real.contDen_add_two]; rfl
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · refine ⟨?_, ?_⟩
      · simp [Real.contNum_one, eSeq_def]
      · simp [Real.contNum_zero, Real.contDen_one, Real.contDen_zero, eSeq_def]
    · have he0 : eSeq 0 = 1 := by simp [eSeq_def]
      have he1 : eSeq 1 = 2 := by simp [eSeq_def]
      have he2 : eSeq 2 = 1 := by simp [eSeq_def]
      have he3 : eSeq 3 = 1 := by simp [eSeq_def]
      refine ⟨?_, ?_⟩
      · have h2 : Real.contNum 2 eSeq 2 = 8 := by
          rw [show (2 : ℕ) = 0 + 2 by rfl, Real.contNum_add_two, Nat.zero_add,
            Real.contNum_one, Real.contNum_zero, he0, he1]
          norm_num
        have h3 : Real.contNum 2 eSeq 3 = 11 := by
          rw [show (3 : ℕ) = 1 + 2 by rfl, Real.contNum_add_two, show (1 + 1 : ℕ) = 2 by rfl,
            h2, Real.contNum_one, he0, he2]
          norm_num
        have h4 : Real.contNum 2 eSeq 4 = 19 := by
          rw [show (4 : ℕ) = 2 + 2 by rfl, Real.contNum_add_two, show (2 + 1 : ℕ) = 3 by rfl,
            h3, h2, he3]
          norm_num
        rw [show 3 * 1 + 1 = 4 by rfl, h4, Real.contNum_one, Real.contDen_one, cothSeq_def]
        norm_num
      · have hq2 : Real.contDen eSeq 2 = 3 := by
          rw [show (2 : ℕ) = 0 + 2 by rfl, Real.contDen_add_two, Nat.zero_add,
            Real.contDen_one, Real.contDen_zero, he0, he1]
        have hq3 : Real.contDen eSeq 3 = 4 := by
          rw [show (3 : ℕ) = 1 + 2 by rfl, Real.contDen_add_two, show (1 + 1 : ℕ) = 2 by rfl,
            hq2, Real.contDen_one, he0, he2]
        have hq4 : Real.contDen eSeq 4 = 7 := by
          rw [show (4 : ℕ) = 2 + 2 by rfl, Real.contDen_add_two, show (2 + 1 : ℕ) = 3 by rfl,
            hq3, hq2, he3]
        rw [show 3 * 1 + 1 = 4 by rfl, hq4, Real.contNum_one, Real.contDen_one, cothSeq_def]
        norm_num
    · have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      have hp := hp_sub m
      have hq := hq_sub m
      rw [Real.contNum_add_two, Real.contDen_add_two]
      refine ⟨?_, ?_⟩
      · rw [hp, ih1.1, ih0.1]; push_cast; ring
      · rw [hq, ih1.2, ih0.2]; push_cast; ring

private lemma coth_half_mobius :
    ((Real.tanh (1 / 2 : ℝ))⁻¹ + 1) / ((Real.tanh (1 / 2 : ℝ))⁻¹ - 1) = Real.exp 1 := by
  have hκ : (0 : ℝ) < 1 / 2 := by norm_num
  have ht_pos : 0 < Real.tanh (1 / 2 : ℝ) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hκ) (Real.cosh_pos _)
  have ht_lt1 : Real.tanh (1 / 2 : ℝ) < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _)]
    exact Real.sinh_lt_cosh _
  have ht_ne : Real.tanh (1 / 2 : ℝ) ≠ 0 := ht_pos.ne'
  have h1mt : 1 - Real.tanh (1 / 2 : ℝ) ≠ 0 := by linarith
  have hcoth_ne : (Real.tanh (1 / 2 : ℝ))⁻¹ - 1 ≠ 0 := fun h0 ↦ by
    have : Real.tanh (1 / 2 : ℝ) = 1 := by
      have := congrArg (fun x ↦ (x + 1)⁻¹) h0
      simpa using this
    linarith
  have hden : Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ)) ≠ 0 := by positivity
  calc ((Real.tanh (1 / 2 : ℝ))⁻¹ + 1) / ((Real.tanh (1 / 2 : ℝ))⁻¹ - 1)
      = (1 + Real.tanh (1 / 2 : ℝ)) / (1 - Real.tanh (1 / 2 : ℝ)) := by
          field_simp [ht_ne, h1mt, hcoth_ne]
    _ = ((Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ))) +
            (Real.exp (1 / 2 : ℝ) - Real.exp (-(1 / 2 : ℝ)))) /
          ((Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ))) -
            (Real.exp (1 / 2 : ℝ) - Real.exp (-(1 / 2 : ℝ)))) := by
          rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
          field_simp [hden]
    _ = (2 * Real.exp (1 / 2 : ℝ)) / (2 * Real.exp (-(1 / 2 : ℝ))) := by congr 1 <;> ring
    _ = Real.exp 1 := by
          rw [mul_div_mul_left _ _ two_ne_zero, Real.exp_neg, div_inv_eq_mul, ← Real.exp_add]
          norm_num

/-- **Euler's regular continued fraction expansion of `e`**:
`Real.exp 1 = [2; 1, 2, 1, 1, 4, …]`. -/
theorem exp_one_eq_ofContFract : Real.exp 1 = Real.ofContFract 2 eSeq := by
  have hcoth : ∀ k : ℕ, 1 ≤ cothSeq 1 k := fun k ↦ by rw [cothSeq_def]; omega
  let u : ℝ := Real.ofContFract 2 (cothSeq 1)
  have hu_eq : u = (Real.tanh (1 / 2 : ℝ))⁻¹ := by
    simpa [u] using ofContFract_cothSeq_eq_inv_tanh (b := 1) le_rfl
  have hκ : (0 : ℝ) < 1 / 2 := by norm_num
  have ht_pos : 0 < Real.tanh (1 / 2 : ℝ) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hκ) (Real.cosh_pos _)
  have ht_lt1 : Real.tanh (1 / 2 : ℝ) < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _)]
    exact Real.sinh_lt_cosh _
  have hu_gt1 : 1 < u := by rw [hu_eq]; exact (one_lt_inv₀ ht_pos).mpr ht_lt1
  have ht_coth := Real.tendsto_ofContFract_convs 2 hcoth
  have ht_mob : Tendsto (fun k : ℕ ↦
      ((GenContFract.ofSeq 2 (cothSeq 1)).convs k + 1) /
        ((GenContFract.ofSeq 2 (cothSeq 1)).convs k - 1))
      atTop (𝓝 ((u + 1) / (u - 1))) :=
    (ht_coth.add_const 1).div (ht_coth.sub_const 1) (by linarith)
  rw [hu_eq, coth_half_mobius] at ht_mob
  have ht_sub : Tendsto (fun k : ℕ ↦ (GenContFract.ofSeq 2 eSeq).convs (3 * k + 1)) atTop
      (𝓝 (Real.exp 1)) := by
    refine ht_mob.congr' (Eventually.of_forall fun k ↦ ?_)
    have heq := eSeq_continuants_eq_coth_sum_sub k
    have hB_pos : (0 : ℝ) < (Real.contDen (cothSeq 1) k : ℝ) :=
      Nat.cast_pos.mpr (Real.contDen_pos hcoth k)
    have hq_pos : (0 : ℝ) < (Real.contDen eSeq (3 * k + 1) : ℝ) :=
      Nat.cast_pos.mpr (Real.contDen_pos one_le_eSeq (3 * k + 1))
    have hq_eq : (Real.contDen eSeq (3 * k + 1) : ℝ) =
        (Real.contNum 2 (cothSeq 1) k : ℝ) - (Real.contDen (cothSeq 1) k : ℝ) := by
      have := congrArg (Int.cast : ℤ → ℝ) heq.2
      push_cast at this; exact this
    have hsub_ne : (Real.contNum 2 (cothSeq 1) k : ℝ) -
        (Real.contDen (cothSeq 1) k : ℝ) ≠ 0 := by linarith [hq_pos, hq_eq]
    dsimp only
    rw [GenContFract.ofSeq_convs, GenContFract.ofSeq_convs, heq.1]
    push_cast
    rw [hq_eq]
    field_simp [hB_pos.ne', hsub_ne]
  have ht_full := (Real.tendsto_ofContFract_convs 2 one_le_eSeq).comp
    (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩ :
      Tendsto (fun k : ℕ ↦ 3 * k + 1) atTop atTop)
  exact tendsto_nhds_unique ht_sub ht_full

/-- **`S_b(e)` is a Liouville number (`main.tex:1873`)**: for every integer `|b| ≥ 2`,
`adamsDavisonSeries (Real.exp 1) b` is a Liouville number. -/
theorem liouville_adamsDavisonSeries_exp_one {b : ℤ} (hb : 1 < b.natAbs) :
    Liouville (adamsDavisonSeries (Real.exp 1) b) := by
  rw [liouville_adamsDavisonSeries_iff (Real.exp_pos 1) Real.irrational_exp_one hb]
  let c : ℕ → ℕ := fun | 0 => 2 | j + 1 => eSeq j
  have hc : ∀ k : ℕ, 1 ≤ c k := fun k ↦ by
    cases k with | zero => exact by decide | succ j => exact one_le_eSeq j
  have hinv_eq : (Real.exp 1)⁻¹ = Real.ofContFract 0 c := by
    have h := Real.ofContFract_eq_add_inv 0 hc
    have hc0 : c 0 = 2 := rfl
    have hc_sh : (fun k ↦ c (k + 1)) = eSeq := rfl
    simp only [hc0, hc_sh, Nat.cast_ofNat, Int.cast_zero, zero_add] at h
    rw [← exp_one_eq_ofContFract] at h
    exact h.symm
  intro ⟨M, hM⟩
  have hdig : ∀ k : ℕ, adDigit (Real.exp 1) (3 * k + 3) = 2 * (k + 1) := fun k ↦ by
    rw [show 3 * k + 3 = (3 * k + 2) + 1 by omega,
      adDigit_succ_eq_partialQuotient Real.irrational_exp_one (3 * k + 2),
      hinv_eq, Real.partialQuotient_ofContFract 0 hc]
    change eSeq (3 * k + 1) = 2 * (k + 1)
    have hm : (3 * k + 1) % 3 = 1 := by omega
    have hd : (3 * k + 1) / 3 = k := by omega
    simp [eSeq_def, hm, hd]
  have hle := hM ⟨3 * M + 3, rfl⟩
  rw [hdig M] at hle; omega

/-! ### Section 7 Example 4 (`main.tex:1930-1956`) -/

/-- Partial denominator sequence for Section 7 Example 4 (`main.tex:1930-1931`):
`b_{3k-2} = b_{3k-1} = 2`, `b_{3k} = ⌊2^{σ^k}⌋` (`0`-indexed). -/
noncomputable def ex4B (σ : ℝ) (n : ℕ) : ℕ :=
  if n % 3 = 2 then Nat.floor ((2 : ℝ) ^ (σ ^ (n / 3 + 1))) else 2

/-- Definitional formula for `ex4B`. -/
theorem ex4B_def (σ : ℝ) (n : ℕ) :
    ex4B σ n = if n % 3 = 2 then Nat.floor ((2 : ℝ) ^ (σ ^ (n / 3 + 1))) else 2 := by rfl

private lemma two_le_ex4B {σ : ℝ} (hσ : 1 < σ) (n : ℕ) : 2 ≤ ex4B σ n := by
  rw [ex4B_def]
  split_ifs with h
  · refine Nat.le_floor ?_
    have hpow : (1 : ℝ) ≤ σ ^ (n / 3 + 1) := one_le_pow₀ hσ.le
    calc ((2 : ℕ) : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (σ ^ (n / 3 + 1)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow
  · exact le_rfl

private lemma ex4B_mod_two_bounds {σ : ℝ} (hσ : 1 < σ) (j : ℕ) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ (σ ^ (j + 1)) < (ex4B σ (3 * j + 2) : ℝ) ∧
      (ex4B σ (3 * j + 2) : ℝ) ≤ (2 : ℝ) ^ (σ ^ (j + 1)) := by
  have hm : (3 * j + 2) % 3 = 2 := by omega
  have hd : (3 * j + 2) / 3 = j := by omega
  have h2 : (2 : ℝ) ≤ (ex4B σ (3 * j + 2) : ℝ) := by exact_mod_cast two_le_ex4B hσ (3 * j + 2)
  rw [ex4B_def, hm, hd]; simp only [↓reduceIte]
  rw [ex4B_def, hm, hd] at h2; simp only [↓reduceIte] at h2
  have hhi := Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ (σ ^ (j + 1)))
  have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ (σ ^ (j + 1)))
  exact ⟨by linarith, hhi⟩

/-- For `σ > 1`, `ex4B σ` satisfies condition `(B)` (`HasBoundedTwoRuns`). -/
theorem hasBoundedTwoRuns_ex4B {σ : ℝ} (hσ : 1 < σ) : HasBoundedTwoRuns (ex4B σ) := by
  have htend : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ (σ ^ (j + 1))) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (((tendsto_pow_atTop_atTop_of_one_lt hσ).comp
      (tendsto_add_atTop_nat 1)).atTop_mul_const (Real.log_pos one_lt_two))).congr
      (fun j ↦ by
        dsimp only [Function.comp_apply]
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm])
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (htend.eventually_ge_atTop 3)
  rw [hasBoundedTwoRuns_def]
  refine ⟨⟨0, fun n _ ↦ two_le_ex4B hσ n⟩, ⟨3 * K₀ + 4, fun m ↦ ?_⟩⟩
  by_cases hm : m < 3 * K₀
  · refine ⟨3 * K₀ + 2 - m, by omega, ?_⟩
    have heq : m + (3 * K₀ + 2 - m) = 3 * K₀ + 2 := by omega
    rw [heq, ex4B_def, show (3 * K₀ + 2) % 3 = 2 by omega, show (3 * K₀ + 2) / 3 = K₀ by omega]
    simp only [↓reduceIte]
    have hfl : 3 ≤ Nat.floor ((2 : ℝ) ^ (σ ^ (K₀ + 1))) :=
      Nat.le_floor (by simpa using hK₀ K₀ le_rfl)
    omega
  · let k := (m + 1) / 3
    have hk : K₀ ≤ k := by omega
    refine ⟨3 * k + 2 - m, by omega, ?_⟩
    have heq : m + (3 * k + 2 - m) = 3 * k + 2 := by omega
    rw [heq, ex4B_def, show (3 * k + 2) % 3 = 2 by omega, show (3 * k + 2) / 3 = k by omega]
    simp only [↓reduceIte]
    have hfl : 3 ≤ Nat.floor ((2 : ℝ) ^ (σ ^ (k + 1))) := Nat.le_floor (by simpa using hK₀ k hk)
    omega

/-- For `σ > 1` and arbitrary signs `a : ℕ → ℤ` with `a k ∈ {-1, 1}`, `(a, ex4B σ)` is an
infinite SRCF (`IsSRCF`). -/
theorem isSRCF_ex4B {σ : ℝ} (hσ : 1 < σ) {a : ℕ → ℤ} (ha : ∀ k : ℕ, a k = -1 ∨ a k = 1) :
    IsSRCF a (ex4B σ) := by
  have hB := (hasBoundedTwoRuns_def (ex4B σ)).mp (hasBoundedTwoRuns_ex4B hσ)
  rw [isSRCF_def, isSRCFBase_def]
  refine ⟨fun k ↦ ?_, fun N ↦ ?_⟩
  · have hb2 : 2 ≤ ex4B σ k := two_le_ex4B hσ k
    have ha1 : -1 ≤ a (k + 1) := by rcases ha (k + 1) with h | h <;> omega
    exact ⟨ha k, by omega, by omega⟩
  · obtain ⟨j, _, hj⟩ := hB.2.choose_spec N
    have hb2 := two_le_ex4B hσ (N + j)
    have ha1 : -1 ≤ a (N + j + 1) := by rcases ha (N + j + 1) with h | h <;> omega
    exact ⟨N + j, by omega, by omega⟩

private lemma ex4B_prod_log_bounds {σ : ℝ} (hσ : 1 < σ) (k : ℕ) :
    ((∑ j ∈ range k, σ ^ (j + 1)) + (k : ℝ) + 2) * Real.log 2 ≤
      Real.log (∏ i ∈ range (3 * k + 2), (ex4B σ i : ℝ)) ∧
    Real.log (∏ i ∈ range (3 * k + 2), (ex4B σ i : ℝ)) ≤
      ((∑ j ∈ range k, σ ^ (j + 1)) + 2 * (k : ℝ) + 2) * Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  induction k with
  | zero =>
    have h0 : ex4B σ 0 = 2 := by simp [ex4B_def]
    have h1 : ex4B σ 1 = 2 := by simp [ex4B_def]
    rw [Finset.range_zero, Finset.sum_empty, Nat.mul_zero, zero_add, Finset.prod_range_succ,
      Finset.prod_range_one, h0, h1]
    simp only [Nat.cast_zero, zero_add, add_zero, mul_zero]
    push_cast
    rw [show (2 : ℝ) * 2 = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; exact ⟨le_rfl, le_rfl⟩
  | succ m ih =>
    have hb3 : ex4B σ (3 * m + 3) = 2 := by simp [ex4B_def, show (3 * m + 3) % 3 = 0 by omega]
    have hb4 : ex4B σ (3 * m + 4) = 2 := by simp [ex4B_def, show (3 * m + 4) % 3 = 1 by omega]
    have hP_pos : 0 < ∏ i ∈ range (3 * m + 2), (ex4B σ i : ℝ) :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (by have := two_le_ex4B hσ i; omega)
    have hB_pos : 0 < (ex4B σ (3 * m + 2) : ℝ) :=
      Nat.cast_pos.mpr (by have := two_le_ex4B hσ (3 * m + 2); omega)
    have hsplit : ∏ i ∈ range (3 * (m + 1) + 2), (ex4B σ i : ℝ) =
        (∏ i ∈ range (3 * m + 2), (ex4B σ i : ℝ)) * (ex4B σ (3 * m + 2) : ℝ) * 4 := by
      rw [show 3 * (m + 1) + 2 = 3 * m + 4 + 1 by omega, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_succ, hb3, hb4]
      push_cast; ring
    have hlog_eq : Real.log (∏ i ∈ range (3 * (m + 1) + 2), (ex4B σ i : ℝ)) =
        Real.log (∏ i ∈ range (3 * m + 2), (ex4B σ i : ℝ)) +
          Real.log (ex4B σ (3 * m + 2) : ℝ) + 2 * Real.log 2 := by
      rw [hsplit, Real.log_mul (mul_pos hP_pos hB_pos).ne' (by norm_num),
        Real.log_mul hP_pos.ne' hB_pos.ne', show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.log_pow]
      push_cast; ring
    obtain ⟨hlo_m, hhi_m⟩ := ex4B_mod_two_bounds hσ m
    have hpow_pos : 0 < (2 : ℝ) ^ (σ ^ (m + 1)) := by positivity
    have hlogB_lo : (σ ^ (m + 1) - 1) * Real.log 2 ≤ Real.log (ex4B σ (3 * m + 2) : ℝ) := by
      have h := Real.log_le_log (by positivity) hlo_m.le
      rw [Real.log_mul (by norm_num) hpow_pos.ne', Real.log_rpow (by norm_num),
        show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at h
      linarith
    have hlogB_hi : Real.log (ex4B σ (3 * m + 2) : ℝ) ≤ σ ^ (m + 1) * Real.log 2 := by
      have h := Real.log_le_log hB_pos hhi_m
      rwa [Real.log_rpow (by norm_num)] at h
    rw [hlog_eq, Finset.sum_range_succ]
    push_cast
    exact ⟨by linarith [ih.1, hlogB_lo], by linarith [ih.2, hlogB_hi]⟩

/-- **Section 7 Example 4 (`main.tex:1930-1956`)**: for every `σ > 1`, head `b₀ : ℤ`, and sign
sequence `a : ℕ → ℤ` with `a k ∈ {-1, 1}`,
`TauCeti.irrationalityExponent (srcfVal b₀ a (ex4B σ)) = ENNReal.ofReal (σ + 1) > 2`. -/
theorem irrationalityExponent_ex4 {σ : ℝ} (hσ : 1 < σ) (b₀ : ℤ) {a : ℕ → ℤ}
    (ha : ∀ k : ℕ, a k = -1 ∨ a k = 1) :
    TauCeti.irrationalityExponent (srcfVal b₀ a (ex4B σ)) = ENNReal.ofReal (σ + 1) ∧
      2 < TauCeti.irrationalityExponent (srcfVal b₀ a (ex4B σ)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  let P : ℕ → ℝ := fun n ↦ ∏ i ∈ range n, (ex4B σ i : ℝ)
  have hP_mono : Monotone P := fun m n hmn ↦ by
    dsimp only [P]
    exact_mod_cast Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono hmn)
      fun i _ _ ↦ by have := two_le_ex4B hσ i; omega
  have hP_pos : ∀ n : ℕ, 0 < P n := fun n ↦
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (by have := two_le_ex4B hσ i; omega)
  have hlogP_pos : ∀ n ≥ 2, 0 < Real.log (P n) := fun n hn ↦ by
    have h2 : P 2 ≤ P n := hP_mono hn
    have hP2 : (4 : ℝ) = P 2 := by
      dsimp only [P]
      rw [Finset.prod_range_succ, Finset.prod_range_one]
      simp [ex4B_def]; norm_num
    exact Real.log_pos (by linarith)
  have hsum_geom : ∀ k : ℕ, ∑ j ∈ range k, σ ^ (j + 1) = (σ ^ (k + 1) - σ) / (σ - 1) := fun k ↦ by
    have h0 : ∑ j ∈ range k, σ ^ (j + 1) = σ * ∑ j ∈ range k, σ ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
    have hgs := geom_sum_mul_neg σ k
    rw [h0, eq_div_iff hσ1.ne', pow_succ']
    linear_combination -σ * hgs
  have hk_div : Tendsto (fun k : ℕ ↦ (k : ℝ) / σ ^ (k + 1)) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ ↦ (k : ℝ) / σ ^ k) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hσ
    simpa only [zero_div] using (ht.div_const σ).congr fun k ↦ by rw [div_div, ← pow_succ]
  have hlim_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (P n)) atTop (𝓝 0) := by
    have hlog_ge : ∀ n ≥ 5,
        ((σ ^ (n / 3) - σ) / (σ - 1) + ((n / 3 - 1 : ℕ) : ℝ) + 2) * Real.log 2 ≤
          Real.log (P n) := fun n hn ↦ by
      let k := n / 3 - 1
      have hkn : 3 * k + 2 ≤ n := by omega
      have hk1 : k + 1 = n / 3 := by omega
      have h1 := (ex4B_prod_log_bounds hσ k).1
      rw [hsum_geom k, hk1] at h1
      exact h1.trans (Real.log_le_log (hP_pos (3 * k + 2)) (hP_mono hkn))
    have hσ_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) / (((σ ^ (n / 3) - σ) / (σ - 1)) * Real.log 2))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ ((3 * k + 2 : ℕ) : ℝ) / (σ ^ k)) atTop (𝓝 0) := by
        have ht : Tendsto (fun k : ℕ ↦ (k : ℝ) / σ ^ k) atTop (𝓝 0) := by
          simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hσ
        have h2 := (ht.const_mul 3).add
          ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt hσ))
        rw [mul_zero, zero_add] at h2
        exact h2.congr fun k ↦ by push_cast; ring
      have hc : Tendsto (fun k : ℕ ↦ (σ ^ k - σ) / σ ^ k) atTop (𝓝 1) := by
        have h0 := (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := σ)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt hσ))
        rw [sub_zero] at h0
        refine h0.congr' (Eventually.of_forall fun k ↦ ?_)
        have hs : σ ^ k ≠ 0 := pow_ne_zero k (by linarith)
        field_simp [hs]
      have hdiv_sub : Tendsto (fun k : ℕ ↦
          ((3 * k + 2 : ℕ) : ℝ) / (((σ ^ k - σ) / (σ - 1)) * Real.log 2)) atTop (𝓝 0) := by
        have hq := (h1.div hc one_ne_zero).mul_const ((σ - 1) / Real.log 2)
        rw [zero_div, zero_mul] at hq
        refine hq.congr' ?_
        filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hσ).eventually_gt_atTop σ] with k hk
        dsimp only [Pi.div_apply]
        have hs : σ ^ k ≠ 0 := pow_ne_zero k (by linarith)
        have hsm : σ ^ k - σ ≠ 0 := by linarith
        field_simp [hs, hsm, hσ1.ne', hl2.ne']
      have h3 : Tendsto (fun n : ℕ ↦ n / 3) atTop atTop :=
        tendsto_atTop_atTop.mpr fun M ↦ ⟨3 * M, fun n hn ↦ by omega⟩
      refine squeeze_zero' ?_ ?_ (hdiv_sub.comp h3)
      · filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hσ).comp h3 |>.eventually_gt_atTop σ]
          with n hn
        dsimp only [Function.comp_apply] at hn
        exact div_nonneg (Nat.cast_nonneg n)
          (mul_nonneg (div_nonneg (by linarith) hσ1.le) hl2.le)
      · filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hσ).comp h3 |>.eventually_gt_atTop σ]
          with n hn
        dsimp only [Function.comp_apply] at hn
        have hle : (n : ℝ) ≤ ((3 * (n / 3) + 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n ≤ 3 * (n / 3) + 2)
        exact div_le_div_of_nonneg_right hle
          (mul_nonneg (div_nonneg (by linarith) hσ1.le) hl2.le)
    refine squeeze_zero' ?_ ?_ hσ_tend
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact div_nonneg (Nat.cast_nonneg n) (hlogP_pos n hn).le
    · filter_upwards [eventually_ge_atTop 6] with n hn
      have h3 : 2 ≤ n / 3 := by omega
      have hpow : σ < σ ^ (n / 3) := by
        calc σ = σ ^ 1 := (pow_one σ).symm
          _ < σ ^ (n / 3) := pow_lt_pow_right₀ hσ (by omega)
      have hden_pos : 0 < ((σ ^ (n / 3) - σ) / (σ - 1)) * Real.log 2 :=
        mul_pos (div_pos (by linarith) hσ1) hl2
      have hle := hlog_ge n (by omega)
      have hden_le : ((σ ^ (n / 3) - σ) / (σ - 1)) * Real.log 2 ≤ Real.log (P n) := by
        have hnn : 0 ≤ (((n / 3 - 1 : ℕ) : ℝ) + 2) * Real.log 2 := by positivity
        linarith
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) hden_pos hden_le
  have hsub_tend : Tendsto (fun k : ℕ ↦
      Real.log (ex4B σ (3 * k + 2) : ℝ) / Real.log (P (3 * k + 2))) atTop (𝓝 (σ - 1)) := by
    let num : ℕ → ℝ := fun k ↦ Real.log (ex4B σ (3 * k + 2) : ℝ) / (σ ^ (k + 1) * Real.log 2)
    let den : ℕ → ℝ := fun k ↦ Real.log (P (3 * k + 2)) / (σ ^ (k + 1) * Real.log 2)
    have hnum_tend : Tendsto num atTop (𝓝 1) := by
      have hlo : Tendsto (fun k : ℕ ↦ 1 - 1 / σ ^ (k + 1)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            ((tendsto_pow_atTop_atTop_of_one_lt hσ).comp (tendsto_add_atTop_nat 1)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with k _
        obtain ⟨hlo_k, _⟩ := ex4B_mod_two_bounds hσ k
        have hpow_pos : 0 < (2 : ℝ) ^ (σ ^ (k + 1)) := by positivity
        have hσp : 0 < σ ^ (k + 1) := by positivity
        have hlog_lo : (σ ^ (k + 1) - 1) * Real.log 2 ≤ Real.log (ex4B σ (3 * k + 2) : ℝ) := by
          have h := Real.log_le_log (by positivity) hlo_k.le
          rw [Real.log_mul (by norm_num) hpow_pos.ne', Real.log_rpow (by norm_num),
            show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at h
          linarith
        have hdiv := div_le_div_of_nonneg_right hlog_lo (mul_pos hσp hl2).le
        have hid : (σ ^ (k + 1) - 1) * Real.log 2 / (σ ^ (k + 1) * Real.log 2) =
            1 - 1 / σ ^ (k + 1) := by field_simp [hσp.ne', hl2.ne']
        exact hid ▸ hdiv
      · filter_upwards [eventually_ge_atTop 0] with k _
        obtain ⟨_, hhi_k⟩ := ex4B_mod_two_bounds hσ k
        have hB_pos : 0 < (ex4B σ (3 * k + 2) : ℝ) :=
          Nat.cast_pos.mpr (by have := two_le_ex4B hσ (3 * k + 2); omega)
        have hσp : 0 < σ ^ (k + 1) := by positivity
        have hlog_hi : Real.log (ex4B σ (3 * k + 2) : ℝ) ≤ σ ^ (k + 1) * Real.log 2 := by
          have h := Real.log_le_log hB_pos hhi_k
          rwa [Real.log_rpow (by norm_num)] at h
        have hdiv := div_le_div_of_nonneg_right hlog_hi (mul_pos hσp hl2).le
        have hid : σ ^ (k + 1) * Real.log 2 / (σ ^ (k + 1) * Real.log 2) = 1 := by
          field_simp [hσp.ne', hl2.ne']
        exact hdiv.trans_eq hid
    have hden_tend : Tendsto den atTop (𝓝 (1 / (σ - 1))) := by
      have hgeom_tend : Tendsto (fun k : ℕ ↦ ((σ ^ (k + 1) - σ) / (σ - 1)) / σ ^ (k + 1))
          atTop (𝓝 (1 / (σ - 1))) := by
        have h0 := ((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := σ)).div_atTop
            ((tendsto_pow_atTop_atTop_of_one_lt hσ).comp (tendsto_add_atTop_nat 1)))).div_const
          (σ - 1)
        rw [sub_zero] at h0
        refine h0.congr' (Eventually.of_forall fun k ↦ ?_)
        dsimp only [Function.comp_apply]
        have hσp : σ ^ (k + 1) ≠ 0 := pow_ne_zero _ (by linarith)
        field_simp [hσp, hσ1.ne']
      have hlo_t : Tendsto (fun k : ℕ ↦
          ((σ ^ (k + 1) - σ) / (σ - 1) + (k : ℝ) + 2) / σ ^ (k + 1))
          atTop (𝓝 (1 / (σ - 1))) := by
        have h2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) / σ ^ (k + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop_atTop_of_one_lt hσ).comp (tendsto_add_atTop_nat 1))
        simpa only [add_zero] using ((hgeom_tend.add hk_div).add h2).congr fun k ↦ by ring
      have hhi_t : Tendsto (fun k : ℕ ↦
          ((σ ^ (k + 1) - σ) / (σ - 1) + 2 * (k : ℝ) + 2) / σ ^ (k + 1))
          atTop (𝓝 (1 / (σ - 1))) := by
        have h2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) / σ ^ (k + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop_atTop_of_one_lt hσ).comp (tendsto_add_atTop_nat 1))
        simpa only [add_zero, mul_zero] using
          ((hgeom_tend.add (hk_div.const_mul 2)).add h2).congr fun k ↦ by ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with k _
        have hσp : 0 < σ ^ (k + 1) := by positivity
        have hb := (ex4B_prod_log_bounds hσ k).1
        rw [hsum_geom k] at hb
        have hdiv := div_le_div_of_nonneg_right hb (mul_pos hσp hl2).le
        have hid : ((σ ^ (k + 1) - σ) / (σ - 1) + (k : ℝ) + 2) * Real.log 2 /
              (σ ^ (k + 1) * Real.log 2) =
            ((σ ^ (k + 1) - σ) / (σ - 1) + (k : ℝ) + 2) / σ ^ (k + 1) := by
          field_simp [hσp.ne', hl2.ne']
        exact hid ▸ hdiv
      · filter_upwards [eventually_ge_atTop 0] with k _
        have hσp : 0 < σ ^ (k + 1) := by positivity
        have hb := (ex4B_prod_log_bounds hσ k).2
        rw [hsum_geom k] at hb
        have hdiv := div_le_div_of_nonneg_right hb (mul_pos hσp hl2).le
        have hid : ((σ ^ (k + 1) - σ) / (σ - 1) + 2 * (k : ℝ) + 2) * Real.log 2 /
              (σ ^ (k + 1) * Real.log 2) =
            ((σ ^ (k + 1) - σ) / (σ - 1) + 2 * (k : ℝ) + 2) / σ ^ (k + 1) := by
          field_simp [hσp.ne', hl2.ne']
        exact hdiv.trans_eq hid
    have hq := hnum_tend.div hden_tend (one_div_ne_zero hσ1.ne')
    rw [one_div_div, div_one] at hq
    refine hq.congr' (Eventually.of_forall fun k ↦ ?_)
    have hσp : σ ^ (k + 1) ≠ 0 := pow_ne_zero _ (by linarith)
    dsimp only [num, den, Pi.div_apply]; field_simp [hσp, hl2.ne']
  have hlimsup : limsup (fun n : ℕ ↦
      ENNReal.ofReal (Real.log (ex4B σ n : ℝ) / Real.log (P n))) atTop =
      ENNReal.ofReal (σ - 1) := by
    let u : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (Real.log (ex4B σ n : ℝ) / Real.log (P n))
    apply le_antisymm
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      have hnot2_tend : Tendsto (fun n : ℕ ↦ Real.log 2 / Real.log (P n)) atTop (𝓝 0) := by
        have hlogP_tend : Tendsto (fun n : ℕ ↦ Real.log (P n)) atTop atTop := by
          refine tendsto_atTop_atTop.mpr fun R ↦ ?_
          obtain ⟨N, hN⟩ := eventually_atTop.mp
            (hlim_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / max 1 R)))
          refine ⟨max 2 (N + 1 + Nat.ceil (max 1 R)), fun n hn ↦ ?_⟩
          have h1 := hN n (by omega)
          have hpos : 0 < Real.log (P n) := hlogP_pos n (by omega)
          have hnR : max 1 R ≤ (n : ℝ) := by
            have hceil := Nat.le_ceil (max 1 R)
            have hcast : (Nat.ceil (max 1 R) : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast (by omega : Nat.ceil (max 1 R) ≤ n)
            linarith
          have hlt := (div_lt_div_iff₀ hpos (by positivity : (0 : ℝ) < max 1 R)).mp h1
          have h1max : (1 : ℝ) ≤ max 1 R := le_max_left _ _
          have hR : R ≤ max 1 R := le_max_right _ _
          nlinarith
        exact tendsto_const_nhds.div_atTop hlogP_tend
      have hev1 := hsub_tend.eventually (gt_mem_nhds (by linarith : σ - 1 < (σ - 1) + (ε : ℝ)))
      have hev0 := hnot2_tend.eventually (gt_mem_nhds (by linarith : 0 < (σ - 1) + (ε : ℝ)))
      have hev_all : ∀ᶠ n : ℕ in atTop, u n ≤ ENNReal.ofReal (σ - 1) + (ε : ℝ≥0∞) := by
        rw [eventually_atTop] at hev1 hev0 ⊢
        obtain ⟨K1, hK1⟩ := hev1
        obtain ⟨K0, hK0⟩ := hev0
        refine ⟨max 2 (max (3 * K1 + 3) K0), fun n hn ↦ ?_⟩
        dsimp only [u]
        have hle_R : Real.log (ex4B σ n : ℝ) / Real.log (P n) ≤ (σ - 1) + (ε : ℝ) := by
          by_cases hmod : n % 3 = 2
          · have hk := hK1 (n / 3) (by omega)
            rw [show 3 * (n / 3) + 2 = n by omega] at hk
            exact hk.le
          · have hk := hK0 n (by omega)
            rw [ex4B_def]
            simp only [hmod, ↓reduceIte]
            exact hk.le
        calc ENNReal.ofReal (Real.log (ex4B σ n : ℝ) / Real.log (P n))
            ≤ ENNReal.ofReal ((σ - 1) + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hle_R
          _ = ENNReal.ofReal (σ - 1) + (ε : ℝ≥0∞) := by
              rw [ENNReal.ofReal_add hσ1.le (by positivity), ENNReal.ofReal_coe_nnreal]
      exact limsup_le_of_le (by isBoundedDefault) hev_all
    · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
      have hev := ((ENNReal.tendsto_ofReal hsub_tend).eventually (lt_mem_nhds hr)).mono
        fun _ h ↦ h.le
      obtain ⟨K, hK⟩ := eventually_atTop.mp hev
      refine le_limsup_of_frequently_le (frequently_atTop.mpr fun N ↦ ?_) (by isBoundedDefault)
      refine ⟨3 * max K N + 2, by omega, hK (max K N) (le_max_left K N)⟩
  have hsrcf := isSRCF_ex4B hσ ha
  have hB := hasBoundedTwoRuns_ex4B hσ
  have hmu : TauCeti.irrationalityExponent (srcfVal b₀ a (ex4B σ)) = ENNReal.ofReal (σ + 1) := by
    rw [irrationalityExponent_srcfVal_eq_prod_of_cor1 b₀ hsrcf
      ((isTh1Hyp_def a (ex4B σ)).mpr (Or.inr (Or.inl hB))) hlim_zero]
    change 2 + limsup (fun n ↦ ENNReal.ofReal (Real.log (ex4B σ n : ℝ) / Real.log (P n))) atTop = _
    rw [hlimsup, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_add (by norm_num) hσ1.le]
    congr 1; ring
  refine ⟨hmu, ?_⟩
  rw [hmu, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

/-! ### Case-1 errata witnesses (`main.tex:1544` typo and `Theorem \ref{ThHancl}` `s = 1`) -/

/-- **Case-1 errata witness for `main.tex:1544`**: the printed inequality
`q_{n+1} ≤ q_n + q_{n-1}` (which drops the factor `b_{n+1}`) fails already for the regular
continued fraction `a _ = 1`, `b _ = 2` at `n = 1` (`q_2 = 5 > 2 + 1 = q_1 + q_0`). -/
theorem not_srcfDen_add_two_le_sum_pred :
    IsRCF (fun _ ↦ 1) (fun _ ↦ 2) ∧
      IsSRCF (fun _ ↦ 1) (fun _ ↦ 2) ∧
      IsTh1Hyp (fun _ ↦ 1) (fun _ ↦ 2) ∧
      ¬ (srcfDen (fun _ ↦ 1) (fun _ ↦ 2) 2 ≤
        srcfDen (fun _ ↦ 1) (fun _ ↦ 2) 1 + srcfDen (fun _ ↦ 1) (fun _ ↦ 2) 0) := by
  have hrcf : IsRCF (fun _ ↦ 1) (fun _ ↦ 2) := (isRCF_def _ _).mpr ⟨fun _ ↦ rfl, fun _ ↦ by decide⟩
  refine ⟨hrcf, hrcf.isSRCF, (isTh1Hyp_def _ _).mpr (Or.inl hrcf.hasBoundedNegRuns), ?_⟩
  simp [srcfDen_add_two, srcfDen_one, srcfDen_zero]

/-- **Case-1 errata witness for `Theorem \ref{ThHancl}` `s = 1` (`main.tex:669`)**: every
infinite negative continued fraction `IsNCF (fun _ ↦ -1) b` represents an irrational number and
therefore has irrationality exponent `≥ 2 ≠ 1`, so `s = 1` is realized exclusively by the
boundary `IsSRCFBase` sequence `fun _ ↦ 2` (`\ref{Omega}`). -/
theorem not_isNCF_of_irrationalityExponent_one (b : ℕ → ℕ) (h : IsNCF (fun _ ↦ -1) b) :
    TauCeti.irrationalityExponent (srcfVal 0 (fun _ ↦ -1) b) ≠ 1 := by
  have h2 : 2 ≤ TauCeti.irrationalityExponent (srcfVal 0 (fun _ ↦ -1) b) :=
    (TauCeti.two_le_irrationalityExponent_iff _).mpr (irrational_srcfVal 0 h.isSRCF)
  intro h1
  rw [h1] at h2
  exact absurd h2 (by norm_num)

end Papers.arxiv_2202_10738
