module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damián G. Hernández, Ahmed Roman, Ilya
   Nemenman, "Low probability states, data statistics, and entropy estimation", arXiv:2207.00962
   (v1), https://arxiv.org/abs/2207.00962, DOI: https://doi.org/10.1103/PhysRevE.108.014101.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00962.LikelihoodApprox
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Source Discrepancy Counterexamples and Repairs

This module records explicit counterexamples and verified repairs for two indexing/omission
discrepancies in the marginal likelihood formulas of Hernández, Roman, and Nemenman
(`arXiv:2207.00962v1`, `PRE.tex`).

## Main declarations

- `Papers.«arxiv-2207.00962».evidence_upper_limit_counterexample`: counterexample at
  $N = 1, K_1 = 1, \alpha = 1, d = 1/2$ showing that taking $l = 1, \dots, K_1$ in the evidence
  product (`PRE.tex`, Eq. (17)) disagrees with the Pitman–Yor EPPF (`1` vs `3/2`).
- `Papers.«arxiv-2207.00962».evidence_upper_limit_repair`: exact Pitman–Yor EPPF identity using
  the upper limit $l = 1, \dots, K_1 - 1$.
- `Papers.«arxiv-2207.00962».logLikelihood_missing_log_d_counterexample`: counterexample at
  $K_1 = 2, \alpha = 1, d = 1/2$ showing that omitting $(K_1 - 1) \log d$ in
  Eq. (18) (`PRE.tex`) disagrees with $\sum_{l=1}^{K_1-1} \log(\alpha + l d)$.
- `Papers.«arxiv-2207.00962».logLikelihood_missing_log_d_repair`: repaired identity restoring
  $(K_1 - 1) \log d$.

## Source correspondence

- `PRE.tex`, Section 2.3 (Eq. (17)): upper product index $K_1$ vs $K_1 - 1$.
- `PRE.tex`, Section 3 (Eq. (18)) vs Appendix A.1 (Eqs. (27), (28)):
  omitted $(K_1 - 1) \log d$ term when passing from $\sum_{l=1}^{K_1-1} \log(\alpha + l d)$ to
  $\log \Gamma(\alpha / d + K_1) - \log \Gamma(\alpha / d + 1)$.

See `README.md#formalization-notes` for discussion of these discrepancies.
-/

public section

namespace Papers.arxiv_2207_00962

open scoped BigOperators

/-- Counterexample for the upper product limit $l = 1, \dots, K_1$ printed in Eq. (17)
(`PRE.tex`): for a single observation ($N = 1, K_1 = 1, n_1 = 1$) with $\alpha = 1$ and $d = 1/2$,
the printed formula yields $(1 + 1/2) = 3/2 \ne 1$, whereas the Pitman–Yor EPPF on `{1}` is `1`. -/
theorem evidence_upper_limit_counterexample :
    let α : ℝ := 1
    let d : ℝ := 1 / 2
    let K₁ : ℕ := 1
    let N : ℕ := 1
    (Real.Gamma (1 + α) * (∏ l ∈ Finset.Icc 1 K₁, (α + (l : ℝ) * d)) *
        Real.Gamma (1 - d)) /
      (Real.Gamma (1 - d) ^ K₁ * Real.Gamma (α + (N : ℝ))) ≠
      pitmanYorEPPF d α {1} := by
  intro α d K₁ N
  rw [pitmanYorEPPF_singleton_one]
  have hG1 : Real.Gamma (1 - d) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num [d]))
  have hG2 : Real.Gamma (1 + α) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num [α]))
  have hN : α + (N : ℝ) = 1 + α := by norm_num [α, N]
  have hprod : (∏ l ∈ Finset.Icc 1 K₁, (α + (l : ℝ) * d)) = 3 / 2 := by
    simp [K₁, α, d]
    norm_num
  rw [hN, hprod]
  simp only [K₁, pow_one]
  field_simp [hG1, hG2]
  norm_num

/-- Repaired evidence formula at $N = 1, K_1 = 1, n_1 = 1$ using the upper product limit
$l = 1, \dots, K_1 - 1$, matching `pitmanYorEPPF d α {1} = 1`. -/
theorem evidence_upper_limit_repair (α d : ℝ) (hα : 0 < 1 + α) (hd : 0 < 1 - d) :
    (Real.Gamma (1 + α) * (∏ l ∈ Finset.Ico (1 : ℕ) 1, (α + (l : ℝ) * d)) *
        Real.Gamma (1 - d)) /
      (Real.Gamma (1 - d) ^ 1 * Real.Gamma (α + 1)) =
      pitmanYorEPPF d α {1} := by
  rw [pitmanYorEPPF_singleton_one]
  have hG1 : Real.Gamma (1 - d) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hd)
  have hG2 : Real.Gamma (1 + α) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hα)
  have hadd : α + 1 = 1 + α := add_comm α 1
  simp only [Finset.Ico_self, Finset.prod_empty, mul_one, pow_one, hadd]
  field_simp [hG1, hG2]

/-- Counterexample for Eq. (18) (`PRE.tex`), which omits $(K_1 - 1)\log d$ when
rewriting $\sum_{l=1}^{K_1-1} \log(\alpha + l d)$ via $\log\Gamma(\alpha/d + K_1) -
\log\Gamma(\alpha/d + 1)$: at $K_1 = 2, \alpha = 1, d = 1/2$, the printed expression equals
$\log 3$, whereas $\sum_{l=1}^{K_1-1} \log(\alpha + l d) = \log(3/2)$. -/
theorem logLikelihood_missing_log_d_counterexample :
    let α : ℝ := 1
    let d : ℝ := 1 / 2
    let K₁ : ℕ := 2
    Real.log (Real.Gamma (α / d + (K₁ : ℝ))) - Real.log (Real.Gamma (α / d + 1)) ≠
      ∑ l ∈ Finset.Ico 1 K₁, Real.log (α + (l : ℝ) * d) := by
  intro α d K₁
  have hsum : (∑ l ∈ Finset.Ico 1 K₁, Real.log (α + (l : ℝ) * d)) = Real.log (3 / 2) := by
    have hIco : Finset.Ico 1 2 = {1} := rfl
    simp [K₁, hIco, α, d]
    norm_num
  have harg1 : α / d + (K₁ : ℝ) = 4 := by norm_num [α, d, K₁]
  have harg2 : α / d + 1 = 3 := by norm_num [α, d]
  have hG4 : Real.Gamma 4 = 6 := by
    have h3 : Real.Gamma 4 = 3 * Real.Gamma 3 := by
      simpa [show (4 : ℝ) = 3 + 1 by norm_num] using Real.Gamma_add_one (by norm_num : (3 : ℝ) ≠ 0)
    have h2 : Real.Gamma 3 = 2 * Real.Gamma 2 := by
      simpa [show (3 : ℝ) = 2 + 1 by norm_num] using Real.Gamma_add_one (by norm_num : (2 : ℝ) ≠ 0)
    have h1 : Real.Gamma 2 = 1 * Real.Gamma 1 := by
      simpa [show (2 : ℝ) = 1 + 1 by norm_num] using Real.Gamma_add_one (by norm_num : (1 : ℝ) ≠ 0)
    rw [h3, h2, h1, Real.Gamma_one]
    norm_num
  have hG3 : Real.Gamma 3 = 2 := by
    have h2 : Real.Gamma 3 = 2 * Real.Gamma 2 := by
      simpa [show (3 : ℝ) = 2 + 1 by norm_num] using Real.Gamma_add_one (by norm_num : (2 : ℝ) ≠ 0)
    have h1 : Real.Gamma 2 = 1 * Real.Gamma 1 := by
      simpa [show (2 : ℝ) = 1 + 1 by norm_num] using Real.Gamma_add_one (by norm_num : (1 : ℝ) ≠ 0)
    rw [h2, h1, Real.Gamma_one]
    norm_num
  rw [harg1, harg2, hG4, hG3, hsum]
  intro heq
  have hexp := congrArg Real.exp heq
  rw [Real.exp_sub, Real.exp_log (by norm_num), Real.exp_log (by norm_num),
    Real.exp_log (by norm_num)] at hexp
  norm_num at hexp

/-- Repaired Gamma-ratio identity at $K_1 = 2, \alpha = 1, d = 1/2$ restoring the $(K_1 - 1)\log d$
term (matching Eq. (28) in Appendix A.1). -/
theorem logLikelihood_missing_log_d_repair :
    let α : ℝ := 1
    let d : ℝ := 1 / 2
    let K₁ : ℕ := 2
    ((K₁ : ℝ) - 1) * Real.log d + Real.log (Real.Gamma (α / d + (K₁ : ℝ))) -
        Real.log (Real.Gamma (α / d + 1)) =
      ∑ l ∈ Finset.Ico 1 K₁, Real.log (α + (l : ℝ) * d) := by
  intro α d K₁
  have hsum : (∑ l ∈ Finset.Ico 1 K₁, Real.log (α + (l : ℝ) * d)) = Real.log (3 / 2) := by
    have hIco : Finset.Ico 1 2 = {1} := rfl
    simp [K₁, hIco, α, d]
    norm_num
  have harg1 : α / d + (K₁ : ℝ) = 4 := by norm_num [α, d, K₁]
  have harg2 : α / d + 1 = 3 := by norm_num [α, d]
  have hG4 : Real.Gamma 4 = 6 := by
    have h3 : Real.Gamma 4 = 3 * Real.Gamma 3 := by
      simpa [show (4 : ℝ) = 3 + 1 by norm_num] using Real.Gamma_add_one (by norm_num : (3 : ℝ) ≠ 0)
    have h2 : Real.Gamma 3 = 2 * Real.Gamma 2 := by
      simpa [show (3 : ℝ) = 2 + 1 by norm_num] using Real.Gamma_add_one (by norm_num : (2 : ℝ) ≠ 0)
    have h1 : Real.Gamma 2 = 1 * Real.Gamma 1 := by
      simpa [show (2 : ℝ) = 1 + 1 by norm_num] using Real.Gamma_add_one (by norm_num : (1 : ℝ) ≠ 0)
    rw [h3, h2, h1, Real.Gamma_one]
    norm_num
  have hG3 : Real.Gamma 3 = 2 := by
    have h2 : Real.Gamma 3 = 2 * Real.Gamma 2 := by
      simpa [show (3 : ℝ) = 2 + 1 by norm_num] using Real.Gamma_add_one (by norm_num : (2 : ℝ) ≠ 0)
    have h1 : Real.Gamma 2 = 1 * Real.Gamma 1 := by
      simpa [show (2 : ℝ) = 1 + 1 by norm_num] using Real.Gamma_add_one (by norm_num : (1 : ℝ) ≠ 0)
    rw [h2, h1, Real.Gamma_one]
    norm_num
  rw [harg1, harg2, hG4, hG3, hsum]
  have hd : d = 1 / 2 := rfl
  have hK1 : (K₁ : ℝ) = 2 := rfl
  rw [hd, hK1]
  have hlog : Real.log (1 / 2) + Real.log 6 - Real.log 2 = Real.log (3 / 2) := by
    have h6 : (6 : ℝ) = 3 * 2 := by norm_num
    have hhalf : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
    rw [h6, hhalf, Real.log_inv, Real.log_mul (by norm_num) (by norm_num)]
    have h32 : (3 / 2 : ℝ) = 3 * 2⁻¹ := by norm_num
    rw [h32, Real.log_mul (by norm_num) (by norm_num), Real.log_inv]
    ring
  linarith

end Papers.arxiv_2207_00962
