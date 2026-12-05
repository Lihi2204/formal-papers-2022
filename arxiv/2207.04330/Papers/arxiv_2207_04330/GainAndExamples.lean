module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Sharayu Moharir, Gauri
   Joshi, "Multi-Model Federated Learning with Provable Guarantees", arXiv:2207.04330 (v6),
   https://arxiv.org/abs/2207.04330. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04330.MFARandStep
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Matrix.Basis
import TauCeti.Probability.Moments.Variance

/-!
# Multi-Model Advantage of MFA-Rand (Theorem 3)

Convergence-round gain analysis of `M`-model MFA-Rand over `M` sequential runs of FedAvg
(Theorem 3, `thm3`, `thm3_sharp`, `thm3_heterogeneity_sufficient`) for Bhuyan, Moharir, and
Joshi, "Multi-Model Federated Learning with Provable Guarantees" (`arXiv:2207.04330v6`,
Section 5 and Appendix A.4; see `SimFramework.lean` for the Section 6.1 quadratic simulation
model).

## Main declarations

* `Papers.arxiv_2207_04330.mfaRandRoundProxy`, `Papers.arxiv_2207_04330.mfaRandGain`,
  `Papers.arxiv_2207_04330.mfaRandGain_one`,
  `Papers.arxiv_2207_04330.one_lt_mfaRandRoundProxy`,
  `Papers.arxiv_2207_04330.mfaRandRoundProxy_pos`:
  analytical round-count proxy, gain ratio (Equation (3)), and positivity bounds.
* `Papers.arxiv_2207_04330.hasDerivAt_mfaRandRoundProxy`,
  `Papers.arxiv_2207_04330.hasDerivAt_mfaRandGain`,
  `Papers.arxiv_2207_04330.strictMonoOn_mfaRandGain`,
  `Papers.arxiv_2207_04330.one_lt_mfaRandGain_of_one_lt`:
  exact derivative and monotonicity of `mfaRandGain`.
* `Papers.arxiv_2207_04330.thm3_heterogeneity_sufficient`,
  `Papers.arxiv_2207_04330.thm3_sharp`,
  `Papers.arxiv_2207_04330.thm3`:
  heterogeneity threshold, sharp unconditional form for all `1 ≤ E` and
  `2 ≤ N`, and paper-form Theorem 3.

## Source correspondence

* `samplepaper.tex` (`arXiv:2207.04330v6`), Section 5 (Equation (3), Theorem 3) and Appendix A.4.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2207_04330

/-! ### Theorem 3: Multi-model gain of MFA-Rand over FedAvg -/

section GainTheorem3

/-- Analytical proxy `T_M` for the number of rounds needed by MFA-Rand to reach error `ε`
starting from mean squared error `D1sq = E‖w_1 - w_*‖^2` (`eqn127`). -/
def mfaRandRoundProxy (β μ γ B E G N D1sq ε M : ℝ) : ℝ :=
  (β ^ 2 * (B + (M - 1) / (N - 1) * E ^ 2 * G ^ 2) / (β * μ - 1) +
    D1sq * (1 + γ) - ε ^ 2 * γ) / ε ^ 2

/-- Definitional expansion of `mfaRandRoundProxy`. -/
theorem mfaRandRoundProxy_def (β μ γ B E G N D1sq ε M : ℝ) :
    mfaRandRoundProxy β μ γ B E G N D1sq ε M =
      (β ^ 2 * (B + (M - 1) / (N - 1) * E ^ 2 * G ^ 2) / (β * μ - 1) +
        D1sq * (1 + γ) - ε ^ 2 * γ) / ε ^ 2 := by
  rfl

/-- Evaluation of `mfaRandRoundProxy`. -/
@[simp]
theorem mfaRandRoundProxy_apply (β μ γ B E G N D1sq ε M : ℝ) :
    mfaRandRoundProxy β μ γ B E G N D1sq ε M =
      (β ^ 2 * (B + (M - 1) / (N - 1) * E ^ 2 * G ^ 2) / (β * μ - 1) +
        D1sq * (1 + γ) - ε ^ 2 * γ) / ε ^ 2 := by
  rfl

/-- Gain `g_{MFA-Rand}(M, ε) = M * T₁ / T_M` of `M`-model MFA-Rand over `M` sequential runs of
single-model FedAvg (`eqn10`, `eqn118`). -/
def mfaRandGain (β μ γ B E G N D1sq ε M : ℝ) : ℝ :=
  M * mfaRandRoundProxy β μ γ B E G N D1sq ε 1 /
    mfaRandRoundProxy β μ γ B E G N D1sq ε M

/-- Definitional expansion of `mfaRandGain`. -/
theorem mfaRandGain_def (β μ γ B E G N D1sq ε M : ℝ) :
    mfaRandGain β μ γ B E G N D1sq ε M =
      M * mfaRandRoundProxy β μ γ B E G N D1sq ε 1 /
        mfaRandRoundProxy β μ γ B E G N D1sq ε M := by
  rfl

/-- Evaluation of `mfaRandGain`. -/
@[simp]
theorem mfaRandGain_apply (β μ γ B E G N D1sq ε M : ℝ) :
    mfaRandGain β μ γ B E G N D1sq ε M =
      M * mfaRandRoundProxy β μ γ B E G N D1sq ε 1 /
        mfaRandRoundProxy β μ γ B E G N D1sq ε M := by
  rfl

/-- At `M = 1`, the MFA-Rand gain equals `1` whenever `T₁ ≠ 0`. -/
theorem mfaRandGain_one {β μ γ B E G N D1sq ε : ℝ}
    (hT₁ : mfaRandRoundProxy β μ γ B E G N D1sq ε 1 ≠ 0) :
    mfaRandGain β μ γ B E G N D1sq ε 1 = 1 := by
  rw [mfaRandGain_def, one_mul, div_self hT₁]

/-- For `1 ≤ M` and `ε ^ 2 < D1sq`, the round proxy `T_M` exceeds `1` and is strictly positive. -/
theorem one_lt_mfaRandRoundProxy {β μ γ B E G N D1sq ε M : ℝ}
    (hβμ : 1 < β * μ) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (hN : 2 ≤ N)
    (hε : 0 < ε) (hD : ε ^ 2 < D1sq) (hM : 1 ≤ M) :
    1 < mfaRandRoundProxy β μ γ B E G N D1sq ε M := by
  rw [mfaRandRoundProxy_def]
  have hden1 : 0 < β * μ - 1 := sub_pos.mpr hβμ
  have hN1 : 0 < N - 1 := by linarith
  have hC : 0 ≤ (M - 1) / (N - 1) * E ^ 2 * G ^ 2 := by positivity
  have hterm1 : 0 ≤ β ^ 2 * (B + (M - 1) / (N - 1) * E ^ 2 * G ^ 2) / (β * μ - 1) := by
    positivity
  have hterm2 : ε ^ 2 < D1sq * (1 + γ) - ε ^ 2 * γ := by
    have : D1sq * (1 + γ) - ε ^ 2 * γ - ε ^ 2 = (D1sq - ε ^ 2) * (1 + γ) := by ring
    have hpos : 0 < (D1sq - ε ^ 2) * (1 + γ) := mul_pos (sub_pos.mpr hD) (by linarith)
    linarith
  have hnum : ε ^ 2 < β ^ 2 * (B + (M - 1) / (N - 1) * E ^ 2 * G ^ 2) / (β * μ - 1) +
      D1sq * (1 + γ) - ε ^ 2 * γ := by
    linarith
  exact (one_lt_div (sq_pos_of_pos hε)).mpr hnum

/-- Strict positivity of `mfaRandRoundProxy` for `1 ≤ M`. -/
theorem mfaRandRoundProxy_pos {β μ γ B E G N D1sq ε M : ℝ}
    (hβμ : 1 < β * μ) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (hN : 2 ≤ N)
    (hε : 0 < ε) (hD : ε ^ 2 < D1sq) (hM : 1 ≤ M) :
    0 < mfaRandRoundProxy β μ γ B E G N D1sq ε M :=
  zero_lt_one.trans (one_lt_mfaRandRoundProxy hβμ hB hγ hN hε hD hM)

/-- Exact derivative of `mfaRandRoundProxy` with respect to `M` (`eqn120`, `eqn130`). -/
theorem hasDerivAt_mfaRandRoundProxy (β μ γ B E G N D1sq ε M : ℝ) :
    HasDerivAt (mfaRandRoundProxy β μ γ B E G N D1sq ε)
      (β ^ 2 * E ^ 2 * G ^ 2 / ((N - 1) * (β * μ - 1) * ε ^ 2)) M := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (x - 1) / (N - 1) * E ^ 2 * G ^ 2)
      (E ^ 2 * G ^ 2 / (N - 1)) M := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x - 1) / (N - 1)) (1 / (N - 1)) M :=
      ((hasDerivAt_id M).sub_const 1).div_const (N - 1)
    have h2 : HasDerivAt (fun x : ℝ ↦ (x - 1) / (N - 1) * (E ^ 2 * G ^ 2))
        ((1 / (N - 1)) * (E ^ 2 * G ^ 2)) M := h1.mul_const (E ^ 2 * G ^ 2)
    have hfun : (fun x : ℝ ↦ (x - 1) / (N - 1) * E ^ 2 * G ^ 2) =
        (fun x : ℝ ↦ (x - 1) / (N - 1) * (E ^ 2 * G ^ 2)) := by
      ext x; ring
    rw [hfun]
    convert h2 using 1
    ring
  have hnum : HasDerivAt (fun x : ℝ ↦
      β ^ 2 * (B + (x - 1) / (N - 1) * E ^ 2 * G ^ 2) / (β * μ - 1) +
        D1sq * (1 + γ) - ε ^ 2 * γ)
      (β ^ 2 * (E ^ 2 * G ^ 2 / (N - 1)) / (β * μ - 1)) M := by
    have hadd := (hlin.const_add B).const_mul (β ^ 2)
    have hdiv := hadd.div_const (β * μ - 1)
    exact (hdiv.add_const (D1sq * (1 + γ))).sub_const (ε ^ 2 * γ)
  have hfull := hnum.div_const (ε ^ 2)
  have hfun2 : mfaRandRoundProxy β μ γ B E G N D1sq ε = fun x : ℝ ↦
      (β ^ 2 * (B + (x - 1) / (N - 1) * E ^ 2 * G ^ 2) / (β * μ - 1) +
        D1sq * (1 + γ) - ε ^ 2 * γ) / ε ^ 2 := by
    ext x; rfl
  rw [hfun2]
  exact hfull.congr_deriv (by simp only [div_eq_mul_inv, mul_inv]; ring)

private lemma mfaRandRoundProxy_sub_mul_deriv
    {β μ γ B E G N D1sq ε M : ℝ} (hβμ : 1 < β * μ) (hN : 2 ≤ N) (hε : 0 < ε) :
    mfaRandRoundProxy β μ γ B E G N D1sq ε M -
        M * (β ^ 2 * E ^ 2 * G ^ 2 / ((N - 1) * (β * μ - 1) * ε ^ 2)) =
      (β ^ 2 * (B - E ^ 2 * G ^ 2 / (N - 1)) / (β * μ - 1) +
        D1sq * (1 + γ) - ε ^ 2 * γ) / ε ^ 2 := by
  have hbm : β * μ - 1 ≠ 0 := (sub_pos.mpr hβμ).ne'
  have hN1 : N - 1 ≠ 0 := by linarith
  have hε2 : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
  rw [mfaRandRoundProxy_def]
  field_simp
  ring

/-- Exact derivative of `mfaRandGain` wrt `M` (`eqn119`–`eqn121`) and positivity of `g'` whenever
`B ≥ E ^ 2 * G ^ 2 / (N - 1)`. -/
theorem hasDerivAt_mfaRandGain {β μ γ B E G N D1sq ε M : ℝ}
    (hβμ : 1 < β * μ) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (hN : 2 ≤ N)
    (hε : 0 < ε) (hD : ε ^ 2 < D1sq) (hM : 1 ≤ M)
    (hBG : E ^ 2 * G ^ 2 / (N - 1) ≤ B) :
    let T₁ := mfaRandRoundProxy β μ γ B E G N D1sq ε 1
    let T_M := mfaRandRoundProxy β μ γ B E G N D1sq ε M
    let dT := β ^ 2 * E ^ 2 * G ^ 2 / ((N - 1) * (β * μ - 1) * ε ^ 2)
    let g' := T₁ * (T_M - M * dT) / T_M ^ 2
    0 < g' ∧ HasDerivAt (mfaRandGain β μ γ B E G N D1sq ε) g' M := by
  intro T₁ T_M dT g'
  have hT₁_pos : 0 < T₁ := mfaRandRoundProxy_pos hβμ hB hγ hN hε hD le_rfl
  have hTM_pos : 0 < T_M := mfaRandRoundProxy_pos hβμ hB hγ hN hε hD hM
  have hnum : HasDerivAt (fun x : ℝ ↦ x * T₁) T₁ M := by
    simpa using (hasDerivAt_id M).mul_const T₁
  have hdiv := hnum.div (hasDerivAt_mfaRandRoundProxy β μ γ B E G N D1sq ε M) hTM_pos.ne'
  have hfg : mfaRandGain β μ γ B E G N D1sq ε =
      (fun x : ℝ ↦ x * T₁ / mfaRandRoundProxy β μ γ B E G N D1sq ε x) := by
    ext x; rfl
  have hderiv : HasDerivAt (mfaRandGain β μ γ B E G N D1sq ε) g' M := by
    rw [hfg]
    convert hdiv using 1
    dsimp only [g', T_M, dT]
    ring
  have hbm_pos : 0 < β * μ - 1 := sub_pos.mpr hβμ
  have hdiff_pos : 0 < T_M - M * dT := by
    dsimp only [T_M, dT]
    rw [mfaRandRoundProxy_sub_mul_deriv hβμ hN hε]
    have hB_diff : 0 ≤ β ^ 2 * (B - E ^ 2 * G ^ 2 / (N - 1)) / (β * μ - 1) := by
      have : 0 ≤ B - E ^ 2 * G ^ 2 / (N - 1) := sub_nonneg.mpr hBG
      positivity
    have hD_pos : 0 < D1sq * (1 + γ) - ε ^ 2 * γ := by
      have : D1sq * (1 + γ) - ε ^ 2 * γ = (D1sq - ε ^ 2) * (1 + γ) + ε ^ 2 := by ring
      have h1 : 0 < (D1sq - ε ^ 2) * (1 + γ) := mul_pos (sub_pos.mpr hD) (by linarith)
      linarith [sq_pos_of_pos hε]
    exact div_pos (by linarith) (sq_pos_of_pos hε)
  have hg'_pos : 0 < g' := div_pos (mul_pos hT₁_pos hdiff_pos) (sq_pos_of_pos hTM_pos)
  exact ⟨hg'_pos, hderiv⟩

/-- `mfaRandGain` is strictly increasing on `[1, ∞)` whenever `B ≥ E ^ 2 * G ^ 2 / (N - 1)`. -/
theorem strictMonoOn_mfaRandGain {β μ γ B E G N D1sq ε : ℝ}
    (hβμ : 1 < β * μ) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (hN : 2 ≤ N)
    (hε : 0 < ε) (hD : ε ^ 2 < D1sq) (hBG : E ^ 2 * G ^ 2 / (N - 1) ≤ B) :
    StrictMonoOn (mfaRandGain β μ γ B E G N D1sq ε) (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · intro M hM
    exact (hasDerivAt_mfaRandGain hβμ hB hγ hN hε hD hM hBG).2.continuousAt.continuousWithinAt
  · intro M hM
    rw [interior_Ici] at hM
    obtain ⟨hg'_pos, hderiv⟩ := hasDerivAt_mfaRandGain hβμ hB hγ hN hε hD hM.le hBG
    rw [hderiv.deriv]
    exact hg'_pos

/-- For `1 < M`, `mfaRandGain ... M > 1` whenever `B ≥ E ^ 2 * G ^ 2 / (N - 1)`. -/
theorem one_lt_mfaRandGain_of_one_lt {β μ γ B E G N D1sq ε M : ℝ}
    (hβμ : 1 < β * μ) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (hN : 2 ≤ N)
    (hε : 0 < ε) (hD : ε ^ 2 < D1sq) (hBG : E ^ 2 * G ^ 2 / (N - 1) ≤ B)
    (hM : 1 < M) :
    1 < mfaRandGain β μ γ B E G N D1sq ε M := by
  have hmono := strictMonoOn_mfaRandGain hβμ hB hγ hN hε hD hBG
  have hT₁ : mfaRandRoundProxy β μ γ B E G N D1sq ε 1 ≠ 0 :=
    (mfaRandRoundProxy_pos hβμ hB hγ hN hε hD le_rfl).ne'
  rw [← mfaRandGain_one hT₁]
  exact hmono Set.self_mem_Ici hM.le hM

private lemma mfaRandB_ge_threshold {L Γ β₁ β₂ G : ℝ} {N E : ℕ}
    (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 1 ≤ β₂)
    (hN : 2 ≤ N) (hE : 1 ≤ E) :
    (E : ℝ) ^ 2 * G ^ 2 / ((N : ℝ) - 1) ≤ mfaRandB N E L Γ β₁ β₂ G := by
  rw [mfaRandB_eq]
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have h6LΓ : 0 ≤ 6 * L * Γ := by positivity
  rcases hE.eq_or_lt with rfl | hE2
  · simp only [Nat.cast_one, one_pow, one_mul, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero]
    have h4N : G ^ 2 / ((N : ℝ) - 1) ≤ 4 * (β₁ + β₂ * G ^ 2) / (N : ℝ) := by
      have h1 : G ^ 2 / ((N : ℝ) - 1) ≤ 4 * G ^ 2 / (N : ℝ) := by
        rw [div_le_div_iff₀ hN1_pos hN_pos]
        have hG2 : 0 ≤ G ^ 2 := sq_nonneg G
        nlinarith
      have h2 : 4 * G ^ 2 / (N : ℝ) ≤ 4 * (β₁ + β₂ * G ^ 2) / (N : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hN_pos.le
        nlinarith [sq_nonneg G]
      exact h1.trans h2
    linarith
  · have hE_ge : (2 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE2
    have h4E : (E : ℝ) ^ 2 ≤ 4 * ((E : ℝ) - 1) ^ 2 := by nlinarith
    have h1 : (E : ℝ) ^ 2 * G ^ 2 / ((N : ℝ) - 1) ≤ (E : ℝ) ^ 2 * G ^ 2 := by
      exact div_le_self (by positivity) (by linarith)
    have h2 : (E : ℝ) ^ 2 * G ^ 2 ≤ 8 * ((E : ℝ) - 1) ^ 2 * G ^ 2 := by
      nlinarith [sq_nonneg G]
    have h4N : 0 ≤ 4 * (β₁ + β₂ * G ^ 2) / (N : ℝ) := by
      have : 0 ≤ β₂ := by linarith
      positivity
    linarith

/-- Algebraic sufficiency for the heterogeneity term alone (`eqn137`–`eqn138`):
`N > 1 + G ^ 2 / (6 * L * Γ)` implies `6 * L * Γ > G ^ 2 / (N - 1)`. -/
theorem thm3_heterogeneity_sufficient {L Γ G N : ℝ}
    (hL : 0 < L) (hΓ : 0 < Γ) (hN : N > 1 + G ^ 2 / (6 * L * Γ)) :
    6 * L * Γ > G ^ 2 / (N - 1) := by
  have h6LΓ : 0 < 6 * L * Γ := by positivity
  have hnn : 0 ≤ G ^ 2 / (6 * L * Γ) := by positivity
  have hN1 : 0 < N - 1 := by linarith
  have hlt1 : G ^ 2 / (6 * L * Γ) < N - 1 := by linarith
  have hmul : G ^ 2 < (N - 1) * (6 * L * Γ) := (div_lt_iff₀ h6LΓ).mp hlt1
  exact (div_lt_iff₀ hN1).mpr (by linarith)

/-- **Sharp unconditional form of Theorem 3 (`thm3`)**: for every `1 ≤ E` and `2 ≤ N`,
`mfaRandGain` with `B = mfaRandB N E L Γ β₁ β₂ G` satisfies `g(1) = 1`, `dg/dM > 0` for all
`M ≥ 1`, `StrictMonoOn` on `[1, ∞)`, and `g(M) > 1` for all `M > 1`, without any lower bound on
`N` at `E = 1` or upper bound `M ≤ N / 2`. -/
theorem thm3_sharp {β μ L Γ β₁ β₂ G γ D1sq ε : ℝ} {N E : ℕ}
    (hβμ : 1 < β * μ) (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 1 ≤ β₂)
    (hγ : 0 ≤ γ) (hε : 0 < ε) (hD : ε ^ 2 < D1sq) (hN : 2 ≤ N) (hE : 1 ≤ E) :
    let B := mfaRandB N E L Γ β₁ β₂ G
    mfaRandGain β μ γ B (E : ℝ) G (N : ℝ) D1sq ε 1 = 1 ∧
      (∀ M : ℝ, 1 ≤ M → ∃ g' : ℝ, 0 < g' ∧
        HasDerivAt (mfaRandGain β μ γ B (E : ℝ) G (N : ℝ) D1sq ε) g' M) ∧
      StrictMonoOn (mfaRandGain β μ γ B (E : ℝ) G (N : ℝ) D1sq ε) (Set.Ici 1) ∧
      (∀ M : ℝ, 1 < M → 1 < mfaRandGain β μ γ B (E : ℝ) G (N : ℝ) D1sq ε M) := by
  intro B
  have hβ₂_nn : 0 ≤ β₂ := by linarith
  have hB : 0 ≤ B := mfaRandB_nonneg N E hL hΓ hβ₁ hβ₂_nn G
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hBG : (E : ℝ) ^ 2 * G ^ 2 / ((N : ℝ) - 1) ≤ B :=
    mfaRandB_ge_threshold hL hΓ hβ₁ hβ₂ hN hE
  have hT₁ : mfaRandRoundProxy β μ γ B (E : ℝ) G (N : ℝ) D1sq ε 1 ≠ 0 :=
    (mfaRandRoundProxy_pos hβμ hB hγ hN_real hε hD le_rfl).ne'
  refine ⟨mfaRandGain_one hT₁, ?_, ?_, ?_⟩
  · intro M hM
    have hres := hasDerivAt_mfaRandGain hβμ hB hγ hN_real hε hD hM hBG
    exact ⟨_, hres.1, hres.2⟩
  · exact strictMonoOn_mfaRandGain hβμ hB hγ hN_real hε hD hBG
  · intro M hM
    exact one_lt_mfaRandGain_of_one_lt hβμ hB hγ hN_real hε hD hBG hM

private lemma perfMetric_sq_le_integral_sq {H : Type*} [NormedAddCommGroup H]
    {M₀ : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ → Ω → Fin M₀ → H} {wStar : Fin M₀ → H}
    (hL2 : ∀ m : Fin M₀, MemLp (fun ω ↦ ‖w 1 ω m - wStar m‖) 2 P) (m : Fin M₀) :
    (perfMetric P w wStar m 1) ^ 2 ≤ ∫ ω, ‖w 1 ω m - wStar m‖ ^ 2 ∂P := by
  rw [perfMetric_def]
  have hnn : 0 ≤ ∫ ω, ‖w 1 ω m - wStar m‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
  have hle := MeasureTheory.integral_le_sqrt_integral_sq (hL2 m)
  have hsq : (∫ ω, ‖w 1 ω m - wStar m‖ ∂P) ^ 2 ≤
      (Real.sqrt (∫ ω, ‖w 1 ω m - wStar m‖ ^ 2 ∂P)) ^ 2 :=
    (sq_le_sq₀ hnn (Real.sqrt_nonneg _)).mpr hle
  rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq

/-- **Theorem 3 (`thm3`, `samplepaper.tex:417-424`)**: for every model `m : Fin M₀` under
`ε < min_m Δ_1^(m)`, `1 ≤ M ≤ N / 2`, `E ≥ 2` or `E = 1` with the paper's threshold condition,
the gain satisfies `g(1) = 1`, `dg/dM > 0`, and `g(M) > 1` for `M > 1`. -/
theorem thm3 {H : Type*} [NormedAddCommGroup H]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M₀ N E : ℕ} (hM₀ : 1 ≤ M₀) (hE : 1 ≤ E)
    {β μ L γ ε : ℝ} {Γ G β₁ β₂ : Fin M₀ → ℝ}
    {w : ℕ → Ω → Fin M₀ → H} {wStar : Fin M₀ → H}
    (hβμ : 1 < β * μ) (hL : 0 < L) (hγ : 0 ≤ γ) (hε : 0 < ε)
    (hΓ : ∀ m, 0 ≤ Γ m) (hβ₁ : ∀ m, 0 ≤ β₁ m) (hβ₂ : ∀ m, 1 ≤ β₂ m)
    (hL2 : ∀ m, MemLp (fun ω ↦ ‖w 1 ω m - wStar m‖) 2 P)
    (hε_lt : ε < Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM₀))
      (fun m ↦ perfMetric P w wStar m 1))
    (hE1 : E = 1 → (N : ℝ) > 1 + Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM₀))
      (fun m ↦ 6 * L * Γ m / G m ^ 2))
    {M : ℝ} (hM1 : 1 ≤ M) (hM_le : M ≤ (N : ℝ) / 2) :
    ∀ m : Fin M₀,
      let B := mfaRandB N E L (Γ m) (β₁ m) (β₂ m) (G m)
      let D1sq := ∫ ω, ‖w 1 ω m - wStar m‖ ^ 2 ∂P
      mfaRandGain β μ γ B (E : ℝ) (G m) (N : ℝ) D1sq ε 1 = 1 ∧
        (∃ g' : ℝ, 0 < g' ∧
          HasDerivAt (mfaRandGain β μ γ B (E : ℝ) (G m) (N : ℝ) D1sq ε) g' M) ∧
        (1 < M → 1 < mfaRandGain β μ γ B (E : ℝ) (G m) (N : ℝ) D1sq ε M) := by
  intro m B D1sq
  have hN : 2 ≤ N := by
    by_cases hE1_eq : E = 1
    · have hN_gt := hE1 hE1_eq
      have hΓm : 0 ≤ Γ m := hΓ m
      have hsup_nn :
          0 ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM₀))
            (fun m' ↦ 6 * L * Γ m' / G m' ^ 2) :=
        le_trans (by positivity) (Finset.le_sup'
          (fun m' ↦ 6 * L * Γ m' / G m' ^ 2) (Finset.mem_univ m))
      have hN_gt1 : (1 : ℝ) < (N : ℝ) := by linarith
      exact Nat.one_lt_cast.mp hN_gt1
    · have hN_real : (2 : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast hN_real
  have hΔ : ε < perfMetric P w wStar m 1 :=
    hε_lt.trans_le (Finset.inf'_le _ (Finset.mem_univ m))
  have hε2_lt : ε ^ 2 < D1sq := by
    have hsq1 : ε ^ 2 < (perfMetric P w wStar m 1) ^ 2 :=
      sq_lt_sq' (by linarith) hΔ
    exact hsq1.trans_le (perfMetric_sq_le_integral_sq hL2 m)
  obtain ⟨hg1, hderiv, _, hgt1⟩ := thm3_sharp hβμ hL.le (hΓ m) (hβ₁ m) (hβ₂ m) hγ hε hε2_lt hN hE
  exact ⟨hg1, hderiv M hM1, fun hMgt ↦ hgt1 M hMgt⟩

end GainTheorem3

end Papers.arxiv_2207_04330
