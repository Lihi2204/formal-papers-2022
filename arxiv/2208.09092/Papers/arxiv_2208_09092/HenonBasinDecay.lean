module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elena Braverman and Alexandra Rodkina, "On Target-Oriented Control of Hénon and Lozi maps",
arXiv:2208.09092 (v1), https://arxiv.org/abs/2208.09092 (DOI: 10.1080/10236198.2022.2088286).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2208_09092.HenonBasinCerts

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lyapunov Decay Proof for Explicit Hénon Basin Certificates

Subsequent-step quartic/quadratic Lyapunov invariance and decay proof (`stepS_invariant_and_decay`)
and abstract eigen-coordinate convergence theorem (`lyapunov_seq_tendsto_zero`) for `RegimeBCert`,
supporting Section 2.2.1 (, lines 469–472) of Elena Braverman and Alexandra
Rodkina, *On Target-Oriented Control of Hénon and Lozi maps* (`arXiv:2208.09092v1`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2208_09092`:
- `stepS_invariant_and_decay`: one-step quartic/quadratic Lyapunov decay and invariance of the
  Lyapunov sublevel set `(e₁ + c e₁²)² + 4 e₂² ≤ C.sqC²` and `|e₁| ≤ C.e1Bd`.
- `lyapunov_seq_tendsto_zero`: abstract convergence theorem for scalar coordinate sequences
  `(u, v)` satisfying first-step invariance and subsequent eigen-coordinate updates.

## Source correspondence

- Supporting lemmas for Section 2.2.1 (, lines 469–472) of
  `GDEA-2021-0365-R2-final_formatted_corrected_for_arxiv.tex`
  (`arXiv:2208.09092v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_09092

noncomputable section HenonBasinDecay

/-! ### 1. Step-by-Step Polynomial Identity and Coefficient Bounds -/

private lemma stepS_diff_identity {μ₁ lam2 A c e1 e2 : ℝ} (hc_id : c * (1 + μ₁) = A * μ₁) :
    let e1' := -μ₁ * e1 - A * (μ₁ * e1 + e2) ^ 2
    let e2' := lam2 * (e2 - A * (μ₁ * e1 + e2) ^ 2)
    let y := μ₁ * e1 + A * μ₁ ^ 2 * e1 ^ 2
    let p10 := y - c * y ^ 2
    let p10Fac := 1 + c * e1 - c * A * μ₁ ^ 2 * e1 ^ 2 * (2 + A * μ₁ * e1)
    let h1 := 2 * μ₁ * e1 + e2
    let h2 := (1 - 2 * c * y) * A - c * (A * h1) ^ 2
    let g1 := (1 - 2 * c * y) * (2 * A * μ₁ * e1) + h2 * e2
    let w2 := 1 - A * h1
    let d0 := A * μ₁ ^ 2 * e1 ^ 2
    let inner := (1 - 2 * c * y) * p10Fac - 2 * lam2 ^ 2 * (1 - 2 * A * μ₁ * e1)
    (e1 + c * e1 ^ 2) ^ 2 + 4 * e2 ^ 2 - ((e1' + c * e1' ^ 2) ^ 2 + 4 * e2' ^ 2) =
      (1 - μ₁ ^ 2) * (e1 + c * e1 ^ 2) ^ 2 +
        (A * μ₁ ^ 4 * c * (2 + A * μ₁ * e1) *
          (2 + 2 * c * e1 - c * A * μ₁ ^ 2 * e1 ^ 2 * (2 + A * μ₁ * e1)) -
          4 * lam2 ^ 2 * A ^ 2 * μ₁ ^ 4) * e1 ^ 4 -
        4 * A * μ₁ ^ 2 * inner * e1 ^ 2 * e2 +
        (4 - 4 * lam2 ^ 2 * w2 ^ 2 - g1 ^ 2 - 8 * lam2 ^ 2 * A * d0 - 2 * p10 * h2) *
          e2 ^ 2 := by
  intro e1' e2' y p10 p10Fac h1 h2 g1 w2 d0 inner
  have hp10_eq :
      p10 = μ₁ * (e1 + c * e1 ^ 2) - c * A * μ₁ ^ 3 * e1 ^ 3 * (2 + A * μ₁ * e1) := by
    dsimp only [p10, y]
    linear_combination -μ₁ * e1 ^ 2 * hc_id
  have hp10_fac : p10 = μ₁ * e1 * p10Fac := by
    rw [hp10_eq]
    dsimp only [p10Fac]
    ring
  have he1'_sq : e1' + c * e1' ^ 2 = -p10 - g1 * e2 := by
    dsimp only [e1', p10, g1, h2, h1, y]
    ring
  have he2'_sq : 4 * e2' ^ 2 =
      4 * lam2 ^ 2 * w2 ^ 2 * e2 ^ 2 -
        8 * lam2 ^ 2 * A * μ₁ ^ 2 * (1 - 2 * A * μ₁ * e1) * e1 ^ 2 * e2 +
        8 * lam2 ^ 2 * A * d0 * e2 ^ 2 + 4 * lam2 ^ 2 * A ^ 2 * μ₁ ^ 4 * e1 ^ 4 := by
    dsimp only [e2', w2, d0, h1]
    ring
  have hdiff1 : (e1 + c * e1 ^ 2) ^ 2 - p10 ^ 2 =
      (1 - μ₁ ^ 2) * (e1 + c * e1 ^ 2) ^ 2 +
        (A * μ₁ ^ 4 * c * (2 + A * μ₁ * e1) *
          (2 + 2 * c * e1 - c * A * μ₁ ^ 2 * e1 ^ 2 * (2 + A * μ₁ * e1))) * e1 ^ 4 := by
    rw [hp10_eq]
    ring
  have hcross : 2 * p10 * g1 * e2 =
      4 * A * μ₁ ^ 2 * ((1 - 2 * c * y) * p10Fac) * e1 ^ 2 * e2 +
        2 * p10 * h2 * e2 ^ 2 := by
    have h1' : g1 = (1 - 2 * c * y) * (2 * A * μ₁ * e1) + h2 * e2 := rfl
    calc 2 * p10 * g1 * e2
        = 2 * p10 * ((1 - 2 * c * y) * (2 * A * μ₁ * e1)) * e2 + 2 * p10 * h2 * e2 ^ 2 := by
            rw [h1']; ring
      _ = 2 * (μ₁ * e1 * p10Fac) * ((1 - 2 * c * y) * (2 * A * μ₁ * e1)) * e2 +
            2 * p10 * h2 * e2 ^ 2 := by rw [← hp10_fac]
      _ = 4 * A * μ₁ ^ 2 * ((1 - 2 * c * y) * p10Fac) * e1 ^ 2 * e2 +
            2 * p10 * h2 * e2 ^ 2 := by ring
  calc (e1 + c * e1 ^ 2) ^ 2 + 4 * e2 ^ 2 - ((e1' + c * e1' ^ 2) ^ 2 + 4 * e2' ^ 2)
      = ((e1 + c * e1 ^ 2) ^ 2 - p10 ^ 2) - 2 * p10 * g1 * e2 - g1 ^ 2 * e2 ^ 2 +
          4 * e2 ^ 2 - 4 * e2' ^ 2 := by rw [he1'_sq]; ring
    _ = ((1 - μ₁ ^ 2) * (e1 + c * e1 ^ 2) ^ 2 +
          (A * μ₁ ^ 4 * c * (2 + A * μ₁ * e1) *
            (2 + 2 * c * e1 - c * A * μ₁ ^ 2 * e1 ^ 2 * (2 + A * μ₁ * e1))) * e1 ^ 4) -
          (4 * A * μ₁ ^ 2 * ((1 - 2 * c * y) * p10Fac) * e1 ^ 2 * e2 + 2 * p10 * h2 * e2 ^ 2) -
          g1 ^ 2 * e2 ^ 2 + 4 * e2 ^ 2 -
          (4 * lam2 ^ 2 * w2 ^ 2 * e2 ^ 2 -
            8 * lam2 ^ 2 * A * μ₁ ^ 2 * (1 - 2 * A * μ₁ * e1) * e1 ^ 2 * e2 +
            8 * lam2 ^ 2 * A * d0 * e2 ^ 2 + 4 * lam2 ^ 2 * A ^ 2 * μ₁ ^ 4 * e1 ^ 4) := by
          rw [hdiff1, hcross, he2'_sq]
    _ = (1 - μ₁ ^ 2) * (e1 + c * e1 ^ 2) ^ 2 +
          (A * μ₁ ^ 4 * c * (2 + A * μ₁ * e1) *
            (2 + 2 * c * e1 - c * A * μ₁ ^ 2 * e1 ^ 2 * (2 + A * μ₁ * e1)) -
            4 * lam2 ^ 2 * A ^ 2 * μ₁ ^ 4) * e1 ^ 4 -
          4 * A * μ₁ ^ 2 * inner * e1 ^ 2 * e2 +
          (4 - 4 * lam2 ^ 2 * w2 ^ 2 - g1 ^ 2 - 8 * lam2 ^ 2 * A * d0 - 2 * p10 * h2) *
            e2 ^ 2 := by
          dsimp only [inner]
          ring

private lemma stepS_rhs1_bound (C : RegimeBCert) {μ₁ lam2 A c e1 : ℝ}
    (hμ_lo : C.muLo ≤ μ₁) (hμ_hi : μ₁ ≤ C.muHi) (hlam_hi : lam2 ≤ C.lamHi)
    (hA_lo : C.aLo ≤ A) (hA_hi : A ≤ C.aHi) (hc_lo : C.cLo ≤ c) (hc_hi : c ≤ C.cHi)
    (hμ_nn : 0 ≤ C.muLo) (hlam_nn : 0 ≤ lam2) (hA_nn : 0 ≤ C.aLo) (hc_nn : 0 ≤ C.cLo)
    (hμ_le1 : C.muHi ≤ 1) (h2cE1 : 2 * C.cHi * C.e1Bd < 1)
    (hAquad_bd : C.aQuad ≤ (1 - C.muHi ^ 2) * (1 - C.cHi * C.e1Bd) ^ 2)
    (hf1_pos : 0 < 2 - C.aHi * C.muHi * C.e1Bd)
    (hf2_pos : 0 < 2 - 2 * C.cHi * C.e1Bd -
      C.cHi * C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2 * (2 + C.aHi * C.muHi * C.e1Bd))
    (hc4_bd : C.c4Rem + C.c4Use ≤
      C.aLo * C.muLo ^ 4 * C.cLo * (2 - C.aHi * C.muHi * C.e1Bd) *
        (2 - 2 * C.cHi * C.e1Bd -
          C.cHi * C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2 * (2 + C.aHi * C.muHi * C.e1Bd)) -
        4 * C.lamHi ^ 2 * C.aHi ^ 2 * C.muHi ^ 4)
    (he1 : |e1| ≤ C.e1Bd) :
    (C.aQuad + C.c4Use * e1 ^ 2) * e1 ^ 2 + C.c4Rem * e1 ^ 4 ≤
      (1 - μ₁ ^ 2) * (e1 + c * e1 ^ 2) ^ 2 +
        (A * μ₁ ^ 4 * c * (2 + A * μ₁ * e1) *
          (2 + 2 * c * e1 - c * A * μ₁ ^ 2 * e1 ^ 2 * (2 + A * μ₁ * e1)) -
          4 * lam2 ^ 2 * A ^ 2 * μ₁ ^ 4) * e1 ^ 4 := by
  have hE1_nn : 0 ≤ C.e1Bd := (abs_nonneg e1).trans he1
  have hcHi_nn : 0 ≤ C.cHi := hc_nn.trans (hc_lo.trans hc_hi)
  have hμHi_nn : 0 ≤ C.muHi := hμ_nn.trans (hμ_lo.trans hμ_hi)
  have hAHi_nn : 0 ≤ C.aHi := hA_nn.trans (hA_lo.trans hA_hi)
  have he1_sq : e1 ^ 2 ≤ C.e1Bd ^ 2 := by
    rw [← sq_abs e1]; exact pow_le_pow_left₀ (abs_nonneg _) he1 2
  have h1ce_lb : 1 - C.cHi * C.e1Bd ≤ 1 + c * e1 := by
    have hc_le : |c * e1| ≤ C.cHi * C.e1Bd := by
      rw [abs_mul, abs_of_nonneg (hc_nn.trans hc_lo)]
      exact mul_le_mul hc_hi he1 (abs_nonneg _) hcHi_nn
    linarith only [(abs_le.mp hc_le).1]
  have h1ce_nn : 0 ≤ 1 - C.cHi * C.e1Bd := by
    nlinarith only [h2cE1, hE1_nn, hcHi_nn]
  have h1ce_sq : (1 - C.cHi * C.e1Bd) ^ 2 ≤ (1 + c * e1) ^ 2 :=
    pow_le_pow_left₀ h1ce_nn h1ce_lb 2
  have h1mu_le : 1 - C.muHi ^ 2 ≤ 1 - μ₁ ^ 2 := by
    have hsq : μ₁ ^ 2 ≤ C.muHi ^ 2 := pow_le_pow_left₀ (hμ_nn.trans hμ_lo) hμ_hi 2
    linarith only [hsq]
  have h1mu_nn : 0 ≤ 1 - C.muHi ^ 2 := by nlinarith only [hμHi_nn, hμ_le1]
  have hquad_term : C.aQuad * e1 ^ 2 ≤ (1 - μ₁ ^ 2) * (e1 + c * e1 ^ 2) ^ 2 := by
    have hmul := mul_le_mul h1mu_le h1ce_sq (sq_nonneg _) (by linarith only [h1mu_nn, h1mu_le])
    have hle1 : C.aQuad ≤ (1 - μ₁ ^ 2) * (1 + c * e1) ^ 2 := hAquad_bd.trans hmul
    calc C.aQuad * e1 ^ 2 ≤ ((1 - μ₁ ^ 2) * (1 + c * e1) ^ 2) * e1 ^ 2 :=
          mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
      _ = (1 - μ₁ ^ 2) * (e1 + c * e1 ^ 2) ^ 2 := by ring
  have hAmu_abs : |A * μ₁ * e1| ≤ C.aHi * C.muHi * C.e1Bd := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hA_nn.trans hA_lo), abs_of_nonneg (hμ_nn.trans hμ_lo)]
    exact mul_le_mul (mul_le_mul hA_hi hμ_hi (hμ_nn.trans hμ_lo) hAHi_nn) he1 (abs_nonneg _)
      (mul_nonneg hAHi_nn hμHi_nn)
  have hf1_lb : 2 - C.aHi * C.muHi * C.e1Bd ≤ 2 + A * μ₁ * e1 := by
    linarith only [(abs_le.mp hAmu_abs).1]
  have hf1_ub : 2 + A * μ₁ * e1 ≤ 2 + C.aHi * C.muHi * C.e1Bd := by
    linarith only [(abs_le.mp hAmu_abs).2]
  have h2ce_abs : |2 * c * e1| ≤ 2 * C.cHi * C.e1Bd := by
    rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg (hc_nn.trans hc_lo)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hc_hi zero_le_two) he1 (abs_nonneg _)
      (mul_nonneg zero_le_two hcHi_nn)
  have htail_ub : c * A * μ₁ ^ 2 * e1 ^ 2 * (2 + A * μ₁ * e1) ≤
      C.cHi * C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2 * (2 + C.aHi * C.muHi * C.e1Bd) := by
    have hcAμ : c * A * μ₁ ^ 2 ≤ C.cHi * C.aHi * C.muHi ^ 2 :=
      mul_le_mul (mul_le_mul hc_hi hA_hi (hA_nn.trans hA_lo) hcHi_nn)
        (pow_le_pow_left₀ (hμ_nn.trans hμ_lo) hμ_hi 2) (sq_nonneg _) (mul_nonneg hcHi_nn hAHi_nn)
    have hp1 : c * A * μ₁ ^ 2 * e1 ^ 2 ≤ C.cHi * C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2 :=
      mul_le_mul hcAμ he1_sq (sq_nonneg _) (mul_nonneg (mul_nonneg hcHi_nn hAHi_nn) (sq_nonneg _))
    exact mul_le_mul hp1 hf1_ub (by linarith only [hf1_pos, hf1_lb])
      (mul_nonneg (mul_nonneg (mul_nonneg hcHi_nn hAHi_nn) (sq_nonneg _)) (sq_nonneg _))
  have hf2_lb : 2 - 2 * C.cHi * C.e1Bd -
      C.cHi * C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2 * (2 + C.aHi * C.muHi * C.e1Bd) ≤
      2 + 2 * c * e1 - c * A * μ₁ ^ 2 * e1 ^ 2 * (2 + A * μ₁ * e1) := by
    linarith only [(abs_le.mp h2ce_abs).1, htail_ub]
  have hAμ4c_lb : C.aLo * C.muLo ^ 4 * C.cLo ≤ A * μ₁ ^ 4 * c := by
    have hAμ4 : C.aLo * C.muLo ^ 4 ≤ A * μ₁ ^ 4 :=
      mul_le_mul hA_lo (pow_le_pow_left₀ hμ_nn hμ_lo 4) (pow_nonneg hμ_nn 4) (hA_nn.trans hA_lo)
    exact mul_le_mul hAμ4 hc_lo hc_nn
      (mul_nonneg (hA_nn.trans hA_lo) (pow_nonneg (hμ_nn.trans hμ_lo) 4))
  have hAμ4c_nn : 0 ≤ A * μ₁ ^ 4 * c :=
    mul_nonneg (mul_nonneg (hA_nn.trans hA_lo) (pow_nonneg (hμ_nn.trans hμ_lo) 4))
      (hc_nn.trans hc_lo)
  have hprod1 : C.aLo * C.muLo ^ 4 * C.cLo * (2 - C.aHi * C.muHi * C.e1Bd) ≤
      A * μ₁ ^ 4 * c * (2 + A * μ₁ * e1) :=
    mul_le_mul hAμ4c_lb hf1_lb hf1_pos.le hAμ4c_nn
  have hprod1_nn : 0 ≤ A * μ₁ ^ 4 * c * (2 + A * μ₁ * e1) :=
    mul_nonneg hAμ4c_nn (by linarith only [hf1_pos, hf1_lb])
  have hprod2 : C.aLo * C.muLo ^ 4 * C.cLo * (2 - C.aHi * C.muHi * C.e1Bd) *
      (2 - 2 * C.cHi * C.e1Bd -
        C.cHi * C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2 * (2 + C.aHi * C.muHi * C.e1Bd)) ≤
      A * μ₁ ^ 4 * c * (2 + A * μ₁ * e1) *
        (2 + 2 * c * e1 - c * A * μ₁ ^ 2 * e1 ^ 2 * (2 + A * μ₁ * e1)) :=
    mul_le_mul hprod1 hf2_lb hf2_pos.le hprod1_nn
  have hsub_ub : 4 * lam2 ^ 2 * A ^ 2 * μ₁ ^ 4 ≤ 4 * C.lamHi ^ 2 * C.aHi ^ 2 * C.muHi ^ 4 := by
    have h1 : 4 * lam2 ^ 2 ≤ 4 * C.lamHi ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlam_nn hlam_hi 2) (by norm_num)
    have h2 : A ^ 2 ≤ C.aHi ^ 2 := pow_le_pow_left₀ (hA_nn.trans hA_lo) hA_hi 2
    have h3 : μ₁ ^ 4 ≤ C.muHi ^ 4 := pow_le_pow_left₀ (hμ_nn.trans hμ_lo) hμ_hi 4
    have hlamHi_nn : 0 ≤ C.lamHi := hlam_nn.trans hlam_hi
    have h12 : 4 * lam2 ^ 2 * A ^ 2 ≤ 4 * C.lamHi ^ 2 * C.aHi ^ 2 :=
      mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    exact mul_le_mul h12 h3 (pow_nonneg (hμ_nn.trans hμ_lo) 4) (by positivity)
  have hquart_coeff : C.c4Rem + C.c4Use ≤
      A * μ₁ ^ 4 * c * (2 + A * μ₁ * e1) *
        (2 + 2 * c * e1 - c * A * μ₁ ^ 2 * e1 ^ 2 * (2 + A * μ₁ * e1)) -
        4 * lam2 ^ 2 * A ^ 2 * μ₁ ^ 4 := by
    linarith only [hc4_bd, hprod2, hsub_ub]
  have hquart_term : (C.c4Rem + C.c4Use) * e1 ^ 4 ≤
      (A * μ₁ ^ 4 * c * (2 + A * μ₁ * e1) *
        (2 + 2 * c * e1 - c * A * μ₁ ^ 2 * e1 ^ 2 * (2 + A * μ₁ * e1)) -
        4 * lam2 ^ 2 * A ^ 2 * μ₁ ^ 4) * e1 ^ 4 :=
    mul_le_mul_of_nonneg_right hquart_coeff (by positivity)
  linarith only [hquad_term, hquart_term]

private lemma stepS_c21_bound (C : RegimeBCert) {μ₁ lam2 A c e1 : ℝ}
    (hμ_half : (1 / 2 : ℝ) ≤ C.muLo) (hμ_lo : C.muLo ≤ μ₁) (hμ_hi : μ₁ ≤ C.muHi)
    (hlam_lo : C.lamLo ≤ lam2) (hlam_hi : lam2 ≤ C.lamHi) (hlam_nn : 0 < C.lamLo)
    (hlam_sq_le : 2 * C.lamHi ^ 2 ≤ 1)
    (hA_lo : C.aLo ≤ A) (hA_hi : A ≤ C.aHi) (hA_nn : 0 < C.aLo)
    (hc_lo : C.cLo ≤ c) (hc_hi : c ≤ C.cHi) (hc_nn : 0 ≤ C.cLo)
    (hc21_bd :
      let k1 := max (-(C.cHi * (1 - 2 * C.muHi) + 4 * C.lamLo ^ 2 * C.aLo * C.muLo))
                    (C.cLo * (1 - 2 * C.muLo) + 4 * C.lamHi ^ 2 * C.aHi * C.muHi)
      let k2 := 2 * C.muHi * C.cHi ^ 2 + 4 * C.muHi ^ 2 * C.aHi * C.cHi
      let k3 := 2 * C.muHi ^ 2 * C.aHi * C.cHi ^ 2 + 4 * C.muHi ^ 3 * C.aHi * C.cHi ^ 2 +
        C.muHi ^ 3 * C.aHi ^ 2 * C.cHi
      let k4 := 6 * C.muHi ^ 4 * C.aHi ^ 2 * C.cHi ^ 2
      let k5 := 2 * C.muHi ^ 5 * C.aHi ^ 3 * C.cHi ^ 2
      4 * C.aHi * C.muHi ^ 2 *
        ((1 - 2 * C.lamLo ^ 2) + k1 * C.e1Bd + k2 * C.e1Bd ^ 2 +
          k3 * C.e1Bd ^ 3 + k4 * C.e1Bd ^ 4 + k5 * C.e1Bd ^ 5) ≤ C.c21Ub)
    (he1 : |e1| ≤ C.e1Bd) :
    let y := μ₁ * e1 + A * μ₁ ^ 2 * e1 ^ 2
    let p10Fac := 1 + c * e1 - c * A * μ₁ ^ 2 * e1 ^ 2 * (2 + A * μ₁ * e1)
    let inner := (1 - 2 * c * y) * p10Fac - 2 * lam2 ^ 2 * (1 - 2 * A * μ₁ * e1)
    4 * A * μ₁ ^ 2 * |inner| ≤ C.c21Ub := by
  intro y p10Fac inner
  have hE1_nn : 0 ≤ C.e1Bd := (abs_nonneg e1).trans he1
  have hμLo_nn : 0 ≤ C.muLo := by linarith only [hμ_half]
  have hμ_nn : 0 ≤ μ₁ := hμLo_nn.trans hμ_lo
  have hμHi_nn : 0 ≤ C.muHi := hμ_nn.trans hμ_hi
  have hA_pos : 0 ≤ A := hA_nn.le.trans hA_lo
  have hAHi_nn : 0 ≤ C.aHi := hA_pos.trans hA_hi
  have hc_nonneg : 0 ≤ c := hc_nn.trans hc_lo
  have hcHi_nn : 0 ≤ C.cHi := hc_nonneg.trans hc_hi
  have hexp : inner = (1 - 2 * lam2 ^ 2) +
      (c * (1 - 2 * μ₁) + 4 * lam2 ^ 2 * A * μ₁) * e1 +
      (-(2 * μ₁ * c ^ 2 + 4 * μ₁ ^ 2 * A * c)) * e1 ^ 2 +
      (-2 * μ₁ ^ 2 * A * c ^ 2 + 4 * μ₁ ^ 3 * A * c ^ 2 - μ₁ ^ 3 * A ^ 2 * c) * e1 ^ 3 +
      (6 * μ₁ ^ 4 * A ^ 2 * c ^ 2) * e1 ^ 4 +
      (2 * μ₁ ^ 5 * A ^ 3 * c ^ 2) * e1 ^ 5 := by
    dsimp only [inner, y, p10Fac]; ring
  have hk0_abs : |1 - 2 * lam2 ^ 2| ≤ 1 - 2 * C.lamLo ^ 2 := by
    have hlam_sq_lo : C.lamLo ^ 2 ≤ lam2 ^ 2 := pow_le_pow_left₀ hlam_nn.le hlam_lo 2
    have hlam_sq_hi : lam2 ^ 2 ≤ C.lamHi ^ 2 :=
      pow_le_pow_left₀ (hlam_nn.le.trans hlam_lo) hlam_hi 2
    rw [abs_of_nonneg (by linarith only [hlam_sq_hi, hlam_sq_le])]
    linarith only [hlam_sq_lo]
  have hk1_abs : |c * (1 - 2 * μ₁) + 4 * lam2 ^ 2 * A * μ₁| ≤
      max (-(C.cHi * (1 - 2 * C.muHi) + 4 * C.lamLo ^ 2 * C.aLo * C.muLo))
          (C.cLo * (1 - 2 * C.muLo) + 4 * C.lamHi ^ 2 * C.aHi * C.muHi) := by
    have h12μHi_np : 1 - 2 * C.muHi ≤ 0 := by linarith only [hμ_half, hμ_lo, hμ_hi]
    have h12μLo_np : 1 - 2 * C.muLo ≤ 0 := by linarith only [hμ_half]
    have hc1_lo : C.cHi * (1 - 2 * C.muHi) ≤ c * (1 - 2 * μ₁) := by
      have h1 : C.cHi * (1 - 2 * C.muHi) ≤ c * (1 - 2 * C.muHi) :=
        mul_le_mul_of_nonpos_right hc_hi h12μHi_np
      have h2 : c * (1 - 2 * C.muHi) ≤ c * (1 - 2 * μ₁) :=
        mul_le_mul_of_nonneg_left (by linarith only [hμ_hi]) hc_nonneg
      exact h1.trans h2
    have hc1_hi : c * (1 - 2 * μ₁) ≤ C.cLo * (1 - 2 * C.muLo) := by
      have h1 : c * (1 - 2 * μ₁) ≤ c * (1 - 2 * C.muLo) :=
        mul_le_mul_of_nonneg_left (by linarith only [hμ_lo]) hc_nonneg
      have h2 : c * (1 - 2 * C.muLo) ≤ C.cLo * (1 - 2 * C.muLo) :=
        mul_le_mul_of_nonpos_right hc_lo h12μLo_np
      exact h1.trans h2
    have h4_lo : 4 * C.lamLo ^ 2 * C.aLo * C.muLo ≤ 4 * lam2 ^ 2 * A * μ₁ := by
      have h1 : 4 * C.lamLo ^ 2 ≤ 4 * lam2 ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlam_nn.le hlam_lo 2) (by norm_num)
      have h2 : 4 * C.lamLo ^ 2 * C.aLo ≤ 4 * lam2 ^ 2 * A :=
        mul_le_mul h1 hA_lo hA_nn.le (by positivity)
      exact mul_le_mul h2 hμ_lo hμLo_nn (by positivity)
    have h4_hi : 4 * lam2 ^ 2 * A * μ₁ ≤ 4 * C.lamHi ^ 2 * C.aHi * C.muHi := by
      have h1 : 4 * lam2 ^ 2 ≤ 4 * C.lamHi ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hlam_nn.le.trans hlam_lo) hlam_hi 2)
          (by norm_num)
      have h2 : 4 * lam2 ^ 2 * A ≤ 4 * C.lamHi ^ 2 * C.aHi :=
        mul_le_mul h1 hA_hi hA_pos (by positivity)
      exact mul_le_mul h2 hμ_hi hμ_nn (by positivity)
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hlo : C.cHi * (1 - 2 * C.muHi) + 4 * C.lamLo ^ 2 * C.aLo * C.muLo ≤
          c * (1 - 2 * μ₁) + 4 * lam2 ^ 2 * A * μ₁ := by linarith only [hc1_lo, h4_lo]
      have hmax := le_max_left
        (-(C.cHi * (1 - 2 * C.muHi) + 4 * C.lamLo ^ 2 * C.aLo * C.muLo))
        (C.cLo * (1 - 2 * C.muLo) + 4 * C.lamHi ^ 2 * C.aHi * C.muHi)
      linarith only [hlo, hmax]
    · have hhi : c * (1 - 2 * μ₁) + 4 * lam2 ^ 2 * A * μ₁ ≤
          C.cLo * (1 - 2 * C.muLo) + 4 * C.lamHi ^ 2 * C.aHi * C.muHi := by
        linarith only [hc1_hi, h4_hi]
      exact hhi.trans (le_max_right _ _)
  have hk2_abs : |-(2 * μ₁ * c ^ 2 + 4 * μ₁ ^ 2 * A * c)| ≤
      2 * C.muHi * C.cHi ^ 2 + 4 * C.muHi ^ 2 * C.aHi * C.cHi := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    have h1 : 2 * μ₁ * c ^ 2 ≤ 2 * C.muHi * C.cHi ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hμ_hi zero_le_two) (pow_le_pow_left₀ hc_nonneg hc_hi 2)
        (sq_nonneg _) (by positivity)
    have h2 : 4 * μ₁ ^ 2 * A * c ≤ 4 * C.muHi ^ 2 * C.aHi * C.cHi := by
      have h21 : 4 * μ₁ ^ 2 ≤ 4 * C.muHi ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ_nn hμ_hi 2) (by norm_num)
      have h22 : 4 * μ₁ ^ 2 * A ≤ 4 * C.muHi ^ 2 * C.aHi :=
        mul_le_mul h21 hA_hi hA_pos (by positivity)
      exact mul_le_mul h22 hc_hi hc_nonneg (by positivity)
    linarith only [h1, h2]
  have hk3_abs : |-2 * μ₁ ^ 2 * A * c ^ 2 + 4 * μ₁ ^ 3 * A * c ^ 2 - μ₁ ^ 3 * A ^ 2 * c| ≤
      2 * C.muHi ^ 2 * C.aHi * C.cHi ^ 2 + 4 * C.muHi ^ 3 * C.aHi * C.cHi ^ 2 +
        C.muHi ^ 3 * C.aHi ^ 2 * C.cHi := by
    have htri1 : |-2 * μ₁ ^ 2 * A * c ^ 2 + 4 * μ₁ ^ 3 * A * c ^ 2 - μ₁ ^ 3 * A ^ 2 * c| ≤
        |2 * μ₁ ^ 2 * A * c ^ 2| + |4 * μ₁ ^ 3 * A * c ^ 2| + |μ₁ ^ 3 * A ^ 2 * c| := by
      calc |-2 * μ₁ ^ 2 * A * c ^ 2 + 4 * μ₁ ^ 3 * A * c ^ 2 - μ₁ ^ 3 * A ^ 2 * c|
          ≤ |-2 * μ₁ ^ 2 * A * c ^ 2 + 4 * μ₁ ^ 3 * A * c ^ 2| + |μ₁ ^ 3 * A ^ 2 * c| :=
            abs_sub _ _
        _ ≤ |-(2 * μ₁ ^ 2 * A * c ^ 2)| + |4 * μ₁ ^ 3 * A * c ^ 2| + |μ₁ ^ 3 * A ^ 2 * c| := by
            gcongr; rw [show -2 * μ₁ ^ 2 * A * c ^ 2 = -(2 * μ₁ ^ 2 * A * c ^ 2) by ring]
            exact abs_add_le _ _
        _ = |2 * μ₁ ^ 2 * A * c ^ 2| + |4 * μ₁ ^ 3 * A * c ^ 2| + |μ₁ ^ 3 * A ^ 2 * c| := by
            rw [abs_neg]
    have ht1 : |2 * μ₁ ^ 2 * A * c ^ 2| ≤ 2 * C.muHi ^ 2 * C.aHi * C.cHi ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have hm1 : 2 * μ₁ ^ 2 * A ≤ 2 * C.muHi ^ 2 * C.aHi :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ_nn hμ_hi 2) zero_le_two)
          hA_hi hA_pos (by positivity)
      exact mul_le_mul hm1 (pow_le_pow_left₀ hc_nonneg hc_hi 2) (sq_nonneg _) (by positivity)
    have ht2 : |4 * μ₁ ^ 3 * A * c ^ 2| ≤ 4 * C.muHi ^ 3 * C.aHi * C.cHi ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have hm1 : 4 * μ₁ ^ 3 * A ≤ 4 * C.muHi ^ 3 * C.aHi :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ_nn hμ_hi 3) (by norm_num))
          hA_hi hA_pos (by positivity)
      exact mul_le_mul hm1 (pow_le_pow_left₀ hc_nonneg hc_hi 2) (sq_nonneg _) (by positivity)
    have ht3 : |μ₁ ^ 3 * A ^ 2 * c| ≤ C.muHi ^ 3 * C.aHi ^ 2 * C.cHi := by
      rw [abs_of_nonneg (by positivity)]
      have hm1 : μ₁ ^ 3 * A ^ 2 ≤ C.muHi ^ 3 * C.aHi ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ hμ_nn hμ_hi 3) (pow_le_pow_left₀ hA_pos hA_hi 2)
          (sq_nonneg _) (by positivity)
      exact mul_le_mul hm1 hc_hi hc_nonneg (by positivity)
    linarith only [htri1, ht1, ht2, ht3]
  have hk4_abs : |6 * μ₁ ^ 4 * A ^ 2 * c ^ 2| ≤ 6 * C.muHi ^ 4 * C.aHi ^ 2 * C.cHi ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have hm1 : 6 * μ₁ ^ 4 * A ^ 2 ≤ 6 * C.muHi ^ 4 * C.aHi ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ_nn hμ_hi 4) (by norm_num))
        (pow_le_pow_left₀ hA_pos hA_hi 2) (sq_nonneg _) (by positivity)
    exact mul_le_mul hm1 (pow_le_pow_left₀ hc_nonneg hc_hi 2) (sq_nonneg _) (by positivity)
  have hk5_abs : |2 * μ₁ ^ 5 * A ^ 3 * c ^ 2| ≤ 2 * C.muHi ^ 5 * C.aHi ^ 3 * C.cHi ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have hm1 : 2 * μ₁ ^ 5 * A ^ 3 ≤ 2 * C.muHi ^ 5 * C.aHi ^ 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ_nn hμ_hi 5) zero_le_two)
        (pow_le_pow_left₀ hA_pos hA_hi 3) (pow_nonneg hA_pos 3) (by positivity)
    exact mul_le_mul hm1 (pow_le_pow_left₀ hc_nonneg hc_hi 2) (sq_nonneg _) (by positivity)
  have he_pows : ∀ k : ℕ, |e1 ^ k| ≤ C.e1Bd ^ k := fun k ↦ by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) he1 k
  set k1 := max (-(C.cHi * (1 - 2 * C.muHi) + 4 * C.lamLo ^ 2 * C.aLo * C.muLo))
                (C.cLo * (1 - 2 * C.muLo) + 4 * C.lamHi ^ 2 * C.aHi * C.muHi)
  set k2 := 2 * C.muHi * C.cHi ^ 2 + 4 * C.muHi ^ 2 * C.aHi * C.cHi
  set k3 := 2 * C.muHi ^ 2 * C.aHi * C.cHi ^ 2 + 4 * C.muHi ^ 3 * C.aHi * C.cHi ^ 2 +
    C.muHi ^ 3 * C.aHi ^ 2 * C.cHi
  set k4 := 6 * C.muHi ^ 4 * C.aHi ^ 2 * C.cHi ^ 2
  set k5 := 2 * C.muHi ^ 5 * C.aHi ^ 3 * C.cHi ^ 2
  have hinner_abs : |inner| ≤ (1 - 2 * C.lamLo ^ 2) + k1 * C.e1Bd + k2 * C.e1Bd ^ 2 +
      k3 * C.e1Bd ^ 3 + k4 * C.e1Bd ^ 4 + k5 * C.e1Bd ^ 5 := by
    rw [hexp]
    have ht0 := hk0_abs
    have ht1 := mul_le_mul hk1_abs he1 (abs_nonneg _) ((abs_nonneg _).trans hk1_abs)
    have ht2 := mul_le_mul hk2_abs (he_pows 2) (abs_nonneg _) ((abs_nonneg _).trans hk2_abs)
    have ht3 := mul_le_mul hk3_abs (he_pows 3) (abs_nonneg _) ((abs_nonneg _).trans hk3_abs)
    have ht4 := mul_le_mul hk4_abs (he_pows 4) (abs_nonneg _) ((abs_nonneg _).trans hk4_abs)
    have ht5 := mul_le_mul hk5_abs (he_pows 5) (abs_nonneg _) ((abs_nonneg _).trans hk5_abs)
    simp only [← abs_mul] at ht1 ht2 ht3 ht4 ht5
    have htri : |1 - 2 * lam2 ^ 2 + (c * (1 - 2 * μ₁) + 4 * lam2 ^ 2 * A * μ₁) * e1 +
        (-(2 * μ₁ * c ^ 2 + 4 * μ₁ ^ 2 * A * c)) * e1 ^ 2 +
        (-2 * μ₁ ^ 2 * A * c ^ 2 + 4 * μ₁ ^ 3 * A * c ^ 2 - μ₁ ^ 3 * A ^ 2 * c) * e1 ^ 3 +
        6 * μ₁ ^ 4 * A ^ 2 * c ^ 2 * e1 ^ 4 + 2 * μ₁ ^ 5 * A ^ 3 * c ^ 2 * e1 ^ 5| ≤
        |1 - 2 * lam2 ^ 2| + |(c * (1 - 2 * μ₁) + 4 * lam2 ^ 2 * A * μ₁) * e1| +
        |(-(2 * μ₁ * c ^ 2 + 4 * μ₁ ^ 2 * A * c)) * e1 ^ 2| +
        |(-2 * μ₁ ^ 2 * A * c ^ 2 + 4 * μ₁ ^ 3 * A * c ^ 2 - μ₁ ^ 3 * A ^ 2 * c) * e1 ^ 3| +
        |6 * μ₁ ^ 4 * A ^ 2 * c ^ 2 * e1 ^ 4| + |2 * μ₁ ^ 5 * A ^ 3 * c ^ 2 * e1 ^ 5| := by
      have h1 := abs_add_le (α := ℝ)
      calc _ ≤ |1 - 2 * lam2 ^ 2 + (c * (1 - 2 * μ₁) + 4 * lam2 ^ 2 * A * μ₁) * e1 +
              (-(2 * μ₁ * c ^ 2 + 4 * μ₁ ^ 2 * A * c)) * e1 ^ 2 +
              (-2 * μ₁ ^ 2 * A * c ^ 2 + 4 * μ₁ ^ 3 * A * c ^ 2 - μ₁ ^ 3 * A ^ 2 * c) * e1 ^ 3 +
              6 * μ₁ ^ 4 * A ^ 2 * c ^ 2 * e1 ^ 4| + |2 * μ₁ ^ 5 * A ^ 3 * c ^ 2 * e1 ^ 5| := h1 _ _
        _ ≤ |1 - 2 * lam2 ^ 2 + (c * (1 - 2 * μ₁) + 4 * lam2 ^ 2 * A * μ₁) * e1 +
              (-(2 * μ₁ * c ^ 2 + 4 * μ₁ ^ 2 * A * c)) * e1 ^ 2 +
              (-2 * μ₁ ^ 2 * A * c ^ 2 + 4 * μ₁ ^ 3 * A * c ^ 2 - μ₁ ^ 3 * A ^ 2 * c) * e1 ^ 3| +
            |6 * μ₁ ^ 4 * A ^ 2 * c ^ 2 * e1 ^ 4| + |2 * μ₁ ^ 5 * A ^ 3 * c ^ 2 * e1 ^ 5| := by
            gcongr; exact h1 _ _
        _ ≤ |1 - 2 * lam2 ^ 2 + (c * (1 - 2 * μ₁) + 4 * lam2 ^ 2 * A * μ₁) * e1 +
              (-(2 * μ₁ * c ^ 2 + 4 * μ₁ ^ 2 * A * c)) * e1 ^ 2| +
            |(-2 * μ₁ ^ 2 * A * c ^ 2 + 4 * μ₁ ^ 3 * A * c ^ 2 - μ₁ ^ 3 * A ^ 2 * c) * e1 ^ 3| +
            |6 * μ₁ ^ 4 * A ^ 2 * c ^ 2 * e1 ^ 4| + |2 * μ₁ ^ 5 * A ^ 3 * c ^ 2 * e1 ^ 5| := by
            gcongr; exact h1 _ _
        _ ≤ |1 - 2 * lam2 ^ 2 + (c * (1 - 2 * μ₁) + 4 * lam2 ^ 2 * A * μ₁) * e1| +
            |(-(2 * μ₁ * c ^ 2 + 4 * μ₁ ^ 2 * A * c)) * e1 ^ 2| +
            |(-2 * μ₁ ^ 2 * A * c ^ 2 + 4 * μ₁ ^ 3 * A * c ^ 2 - μ₁ ^ 3 * A ^ 2 * c) * e1 ^ 3| +
            |6 * μ₁ ^ 4 * A ^ 2 * c ^ 2 * e1 ^ 4| + |2 * μ₁ ^ 5 * A ^ 3 * c ^ 2 * e1 ^ 5| := by
            gcongr; exact h1 _ _
        _ ≤ _ := by gcongr; exact h1 _ _
    linarith only [htri, ht0, ht1, ht2, ht3, ht4, ht5]
  have h4Amu : 4 * A * μ₁ ^ 2 ≤ 4 * C.aHi * C.muHi ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hA_hi (by norm_num))
      (pow_le_pow_left₀ hμ_nn hμ_hi 2) (sq_nonneg _) (by positivity)
  have hmul := mul_le_mul h4Amu hinner_abs (abs_nonneg _) (by positivity)
  exact hmul.trans hc21_bd

private lemma stepS_c02_bound (C : RegimeBCert) {μ₁ lam2 A c e1 e2 : ℝ}
    (hμ_lo : C.muLo ≤ μ₁) (hμ_hi : μ₁ ≤ C.muHi) (hlam_hi : lam2 ≤ C.lamHi)
    (hA_lo : C.aLo ≤ A) (hA_hi : A ≤ C.aHi) (hc_lo : C.cLo ≤ c) (hc_hi : c ≤ C.cHi)
    (hμ_nn : 0 ≤ C.muLo) (hlam_nn : 0 ≤ lam2) (hA_nn : 0 ≤ C.aLo) (hc_nn : 0 ≤ C.cLo)
    (hc02_bd :
      let yBd := C.muHi * C.e1Bd + C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2
      let h1Bd := 2 * C.muHi * C.e1Bd + C.sqC / 2
      let w2Bd := 1 + C.aHi * h1Bd
      let d0Bd := C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2
      let g1P := 2 * C.aHi * C.muHi * C.e1Bd + C.aHi * (C.sqC / 2)
      let g1N := (1 + 2 * C.cHi * yBd) * (2 * C.aHi * C.muHi * C.e1Bd + C.aHi * (C.sqC / 2))
      2 * C.cHi * yBd ≤ 1 ∧
      C.aHi * C.muHi * C.e1Bd ≤ 1 ∧
      0 ≤ (1 - 2 * C.cHi * yBd) * C.aLo - C.cHi * C.aHi ^ 2 * h1Bd ^ 2 ∧
      C.c02Lb ≤ 4 - 4 * C.lamHi ^ 2 * w2Bd ^ 2 - g1P ^ 2 - 8 * C.lamHi ^ 2 * C.aHi * d0Bd -
        2 * yBd * C.aHi ∧
      C.c02Lb ≤ 4 - 4 * C.lamHi ^ 2 * w2Bd ^ 2 - g1N ^ 2 - 8 * C.lamHi ^ 2 * C.aHi * d0Bd)
    (he1 : |e1| ≤ C.e1Bd) (he2 : |e2| ≤ C.sqC / 2) :
    let y := μ₁ * e1 + A * μ₁ ^ 2 * e1 ^ 2
    let p10 := y - c * y ^ 2
    let h1 := 2 * μ₁ * e1 + e2
    let h2 := (1 - 2 * c * y) * A - c * (A * h1) ^ 2
    let g1 := (1 - 2 * c * y) * (2 * A * μ₁ * e1) + h2 * e2
    let w2 := 1 - A * h1
    let d0 := A * μ₁ ^ 2 * e1 ^ 2
    C.c02Lb ≤ 4 - 4 * lam2 ^ 2 * w2 ^ 2 - g1 ^ 2 - 8 * lam2 ^ 2 * A * d0 - 2 * p10 * h2 := by
  rcases hc02_bd with ⟨h2cy_le, hAmuE1_le, hH2_nn, hc02P, hc02N⟩
  intro y p10 h1 h2 g1 w2 d0
  have hE1_nn : 0 ≤ C.e1Bd := (abs_nonneg e1).trans he1
  have hE2_nn : 0 ≤ C.sqC / 2 := (abs_nonneg e2).trans he2
  have hμ_nn' : 0 ≤ μ₁ := hμ_nn.trans hμ_lo
  have hμHi_nn : 0 ≤ C.muHi := hμ_nn'.trans hμ_hi
  have hA_nn' : 0 ≤ A := hA_nn.trans hA_lo
  have hAHi_nn : 0 ≤ C.aHi := hA_nn'.trans hA_hi
  have hc_nn' : 0 ≤ c := hc_nn.trans hc_lo
  have hcHi_nn : 0 ≤ C.cHi := hc_nn'.trans hc_hi
  have he1_sq : e1 ^ 2 ≤ C.e1Bd ^ 2 := by
    rw [← sq_abs e1]; exact pow_le_pow_left₀ (abs_nonneg _) he1 2
  have hd0_ub : d0 ≤ C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2 := by
    have h1' : A * μ₁ ^ 2 ≤ C.aHi * C.muHi ^ 2 :=
      mul_le_mul hA_hi (pow_le_pow_left₀ hμ_nn' hμ_hi 2) (sq_nonneg _) hAHi_nn
    exact mul_le_mul h1' he1_sq (sq_nonneg _) (by positivity)
  have hy_abs : |y| ≤ C.muHi * C.e1Bd + C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2 := by
    have ht1 : |μ₁ * e1| ≤ C.muHi * C.e1Bd := by
      rw [abs_mul, abs_of_nonneg hμ_nn']
      exact mul_le_mul hμ_hi he1 (abs_nonneg _) hμHi_nn
    have hd0_nn : 0 ≤ d0 := by dsimp only [d0]; positivity
    calc |y| ≤ |μ₁ * e1| + |d0| := abs_add_le _ _
      _ = |μ₁ * e1| + d0 := by rw [abs_of_nonneg hd0_nn]
      _ ≤ C.muHi * C.e1Bd + C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2 := add_le_add ht1 hd0_ub
  have hh1_abs : |h1| ≤ 2 * C.muHi * C.e1Bd + C.sqC / 2 := by
    have ht1 : |2 * μ₁ * e1| ≤ 2 * C.muHi * C.e1Bd := by
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hμ_nn']
      exact mul_le_mul (mul_le_mul_of_nonneg_left hμ_hi zero_le_two) he1 (abs_nonneg _)
        (mul_nonneg zero_le_two hμHi_nn)
    exact (abs_add_le _ _).trans (add_le_add ht1 he2)
  have hw2_abs : |w2| ≤ 1 + C.aHi * (2 * C.muHi * C.e1Bd + C.sqC / 2) := by
    have ht : |A * h1| ≤ C.aHi * (2 * C.muHi * C.e1Bd + C.sqC / 2) := by
      rw [abs_mul, abs_of_nonneg hA_nn']
      exact mul_le_mul hA_hi hh1_abs (abs_nonneg _) hAHi_nn
    calc |w2| ≤ |(1 : ℝ)| + |A * h1| := abs_sub _ _
      _ = 1 + |A * h1| := by rw [abs_one]
      _ ≤ 1 + C.aHi * (2 * C.muHi * C.e1Bd + C.sqC / 2) := by linarith only [ht]
  have hw2_sq : 4 * lam2 ^ 2 * w2 ^ 2 ≤
      4 * C.lamHi ^ 2 * (1 + C.aHi * (2 * C.muHi * C.e1Bd + C.sqC / 2)) ^ 2 := by
    have hlam_sq : 4 * lam2 ^ 2 ≤ 4 * C.lamHi ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlam_nn hlam_hi 2) (by norm_num)
    have hw_sq : w2 ^ 2 ≤ (1 + C.aHi * (2 * C.muHi * C.e1Bd + C.sqC / 2)) ^ 2 := by
      rw [← sq_abs w2]; exact pow_le_pow_left₀ (abs_nonneg _) hw2_abs 2
    exact mul_le_mul hlam_sq hw_sq (sq_nonneg _) (by positivity)
  have hd0_term : 8 * lam2 ^ 2 * A * d0 ≤
      8 * C.lamHi ^ 2 * C.aHi * (C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2) := by
    have h1' : 8 * lam2 ^ 2 ≤ 8 * C.lamHi ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlam_nn hlam_hi 2) (by norm_num)
    have h2' : 8 * lam2 ^ 2 * A ≤ 8 * C.lamHi ^ 2 * C.aHi :=
      mul_le_mul h1' hA_hi hA_nn' (by positivity)
    exact mul_le_mul h2' hd0_ub (by dsimp only [d0]; positivity) (by positivity)
  have hAh1_sq : c * (A * h1) ^ 2 ≤
      C.cHi * C.aHi ^ 2 * (2 * C.muHi * C.e1Bd + C.sqC / 2) ^ 2 := by
    have hAh_sq : (A * h1) ^ 2 ≤ (C.aHi * (2 * C.muHi * C.e1Bd + C.sqC / 2)) ^ 2 := by
      have hAh_abs : |A * h1| ≤ C.aHi * (2 * C.muHi * C.e1Bd + C.sqC / 2) := by
        rw [abs_mul, abs_of_nonneg hA_nn']
        exact mul_le_mul hA_hi hh1_abs (abs_nonneg _) hAHi_nn
      rw [← sq_abs (A * h1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hAh_abs 2
    have hmul := mul_le_mul hc_hi hAh_sq (sq_nonneg _) hcHi_nn
    linarith only [hmul]
  set yBd := C.muHi * C.e1Bd + C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2
  have h2Amu_e1 : |2 * A * μ₁ * e1| ≤ 2 * C.aHi * C.muHi * C.e1Bd := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hm : 2 * A * μ₁ ≤ 2 * C.aHi * C.muHi :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA_hi zero_le_two) hμ_hi hμ_nn' (by positivity)
    exact mul_le_mul hm he1 (abs_nonneg _) (by positivity)
  rcases le_or_gt 0 e1 with he1_nn | he1_neg
  · have hy_nn : 0 ≤ y := by dsimp only [y]; positivity
    have hy_le : y ≤ yBd := (le_abs_self y).trans hy_abs
    have h2cy_le' : 2 * c * y ≤ 2 * C.cHi * yBd :=
      mul_le_mul (mul_le_mul_of_nonneg_left hc_hi zero_le_two) hy_le hy_nn (by positivity)
    have h12cy_nn : 0 ≤ 1 - 2 * c * y := by linarith only [h2cy_le', h2cy_le]
    have h12cy_le1 : 1 - 2 * c * y ≤ 1 := by
      have hcy_nn : 0 ≤ 2 * c * y := by positivity
      linarith only [hcy_nn]
    have hp10_nn : 0 ≤ p10 := by
      have hcy_le : c * y ≤ 1 := by linarith only [h12cy_nn, mul_nonneg hc_nn' hy_nn]
      have h1cy_nn : 0 ≤ 1 - c * y := sub_nonneg.mpr hcy_le
      have hfac : p10 = y * (1 - c * y) := by dsimp only [p10]; ring
      rw [hfac]; exact mul_nonneg hy_nn h1cy_nn
    have hp10_le : p10 ≤ yBd := by
      have hcy2 : 0 ≤ c * y ^ 2 := mul_nonneg hc_nn' (sq_nonneg _)
      dsimp only [p10]; linarith only [hy_le, hcy2]
    have hh2_nn : 0 ≤ h2 := by
      have h1' : (1 - 2 * C.cHi * yBd) * C.aLo ≤ (1 - 2 * c * y) * A :=
        mul_le_mul (by linarith only [h2cy_le']) hA_lo hA_nn h12cy_nn
      dsimp only [h2]
      linarith only [hH2_nn, h1', hAh1_sq]
    have hh2_le : h2 ≤ C.aHi := by
      have h1' : (1 - 2 * c * y) * A ≤ 1 * C.aHi :=
        mul_le_mul h12cy_le1 hA_hi hA_nn' zero_le_one
      have hca_nn : 0 ≤ c * (A * h1) ^ 2 := mul_nonneg hc_nn' (sq_nonneg _)
      dsimp only [h2]; linarith only [h1', hca_nn]
    have hg1_abs : |g1| ≤ 2 * C.aHi * C.muHi * C.e1Bd + C.aHi * (C.sqC / 2) := by
      have ht1 : |(1 - 2 * c * y) * (2 * A * μ₁ * e1)| ≤ 2 * C.aHi * C.muHi * C.e1Bd := by
        rw [abs_mul, abs_of_nonneg h12cy_nn]
        exact (mul_le_mul h12cy_le1 h2Amu_e1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have ht2 : |h2 * e2| ≤ C.aHi * (C.sqC / 2) := by
        rw [abs_mul, abs_of_nonneg hh2_nn]
        exact mul_le_mul hh2_le he2 (abs_nonneg _) hAHi_nn
      exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
    have hg1_sq : g1 ^ 2 ≤ (2 * C.aHi * C.muHi * C.e1Bd + C.aHi * (C.sqC / 2)) ^ 2 := by
      rw [← sq_abs g1]; exact pow_le_pow_left₀ (abs_nonneg _) hg1_abs 2
    have hp10h2 : 2 * p10 * h2 ≤ 2 * yBd * C.aHi := by
      have h1' : 2 * p10 ≤ 2 * yBd := by linarith only [hp10_le]
      exact mul_le_mul h1' hh2_le hh2_nn (by positivity)
    linarith only [hc02P, hw2_sq, hg1_sq, hd0_term, hp10h2]
  · have hy_np : y ≤ 0 := by
      have hfac : y = μ₁ * e1 * (1 + A * μ₁ * e1) := by dsimp only [y]; ring
      have hAmu_e1_abs : |A * μ₁ * e1| ≤ C.aHi * C.muHi * C.e1Bd := by
        rw [abs_mul, abs_mul, abs_of_nonneg hA_nn', abs_of_nonneg hμ_nn']
        exact mul_le_mul (mul_le_mul hA_hi hμ_hi hμ_nn' hAHi_nn) he1 (abs_nonneg _)
          (mul_nonneg hAHi_nn hμHi_nn)
      have h1A_nn : 0 ≤ 1 + A * μ₁ * e1 := by
        linarith only [(abs_le.mp hAmu_e1_abs).1, hAmuE1_le]
      have hμe1_np : μ₁ * e1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ_nn' he1_neg.le
      rw [hfac]; exact mul_nonpos_of_nonpos_of_nonneg hμe1_np h1A_nn
    have h12cy_ge1 : 1 ≤ 1 - 2 * c * y := by
      have hcy_np : 2 * c * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hy_np
      linarith only [hcy_np]
    have h12cy_ub : 1 - 2 * c * y ≤ 1 + 2 * C.cHi * yBd := by
      have hy_lb : -yBd ≤ y := (abs_le.mp hy_abs).1
      have hneg_y : -y ≤ yBd := by linarith only [hy_lb]
      have hc_neg_y : 2 * c * (-y) ≤ 2 * C.cHi * yBd :=
        mul_le_mul (mul_le_mul_of_nonneg_left hc_hi zero_le_two) hneg_y (by linarith only [hy_np])
          (by positivity)
      linarith only [hc_neg_y]
    have hp10_np : p10 ≤ 0 := by
      have hcy_np : c * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc_nn' hy_np
      have h1cy_nn : 0 ≤ 1 - c * y := by linarith only [hcy_np]
      have hfac : p10 = y * (1 - c * y) := by dsimp only [p10]; ring
      rw [hfac]; exact mul_nonpos_of_nonpos_of_nonneg hy_np h1cy_nn
    have hh2_nn : 0 ≤ h2 := by
      have h1' : (1 - 2 * C.cHi * yBd) * C.aLo ≤ A := by
        have hyBd_nn : 0 ≤ yBd := by positivity
        have hc_lo_le : (1 - 2 * C.cHi * yBd) * C.aLo ≤ 1 * C.aLo :=
          mul_le_mul_of_nonneg_right (by linarith only [mul_nonneg hcHi_nn hyBd_nn]) hA_nn
        linarith only [hc_lo_le, hA_lo]
      have h2' : A ≤ (1 - 2 * c * y) * A := by
        calc A = 1 * A := (one_mul A).symm
          _ ≤ (1 - 2 * c * y) * A := mul_le_mul_of_nonneg_right h12cy_ge1 hA_nn'
      dsimp only [h2]; linarith only [hH2_nn, h1', h2', hAh1_sq]
    have hh2_le : h2 ≤ (1 + 2 * C.cHi * yBd) * C.aHi := by
      have h1' : (1 - 2 * c * y) * A ≤ (1 + 2 * C.cHi * yBd) * C.aHi :=
        mul_le_mul h12cy_ub hA_hi hA_nn' (by linarith only [h12cy_ge1, h12cy_ub])
      have hca_nn : 0 ≤ c * (A * h1) ^ 2 := mul_nonneg hc_nn' (sq_nonneg _)
      dsimp only [h2]; linarith only [h1', hca_nn]
    have hg1_abs :
        |g1| ≤ (1 + 2 * C.cHi * yBd) * (2 * C.aHi * C.muHi * C.e1Bd + C.aHi * (C.sqC / 2)) := by
      have h12cy_nn : 0 ≤ 1 - 2 * c * y := by linarith only [h12cy_ge1]
      have ht1 : |(1 - 2 * c * y) * (2 * A * μ₁ * e1)| ≤
          (1 + 2 * C.cHi * yBd) * (2 * C.aHi * C.muHi * C.e1Bd) := by
        rw [abs_mul, abs_of_nonneg h12cy_nn]
        exact mul_le_mul h12cy_ub h2Amu_e1 (abs_nonneg _) (by linarith only [h12cy_ge1, h12cy_ub])
      have ht2 : |h2 * e2| ≤ (1 + 2 * C.cHi * yBd) * (C.aHi * (C.sqC / 2)) := by
        rw [abs_mul, abs_of_nonneg hh2_nn]
        exact (mul_le_mul hh2_le he2 (abs_nonneg _)
          (mul_nonneg (by linarith only [h12cy_ge1, h12cy_ub]) hAHi_nn)).trans_eq (mul_assoc _ _ _)
      have hsum := (abs_add_le _ _).trans (add_le_add ht1 ht2)
      linarith only [hsum]
    have hg1_sq : g1 ^ 2 ≤
        ((1 + 2 * C.cHi * yBd) * (2 * C.aHi * C.muHi * C.e1Bd + C.aHi * (C.sqC / 2))) ^ 2 := by
      rw [← sq_abs g1]; exact pow_le_pow_left₀ (abs_nonneg _) hg1_abs 2
    have hp10h2 : 2 * p10 * h2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two hp10_np) hh2_nn
    linarith only [hc02N, hw2_sq, hg1_sq, hd0_term, hp10h2]

/-! ### 2. Main Step-by-Step Invariance/Decay and Orbit-Convergence Theorems -/

/-- Subsequent-step invariance and strict quartic/quadratic Lyapunov decay under a valid
`RegimeBCert`. -/
lemma stepS_invariant_and_decay (C : RegimeBCert) {μ₁ lam2 A c e1 e2 : ℝ}
    (hc_id : c * (1 + μ₁) = A * μ₁)
    (hμ_lo : C.muLo ≤ μ₁) (hμ_hi : μ₁ ≤ C.muHi) (hlam_lo : C.lamLo ≤ lam2)
    (hlam_hi : lam2 ≤ C.lamHi) (hA_lo : C.aLo ≤ A) (hA_hi : A ≤ C.aHi)
    (hc_lo : C.cLo ≤ c) (hc_hi : c ≤ C.cHi) (hC : C.Valid)
    (hV_le : (e1 + c * e1 ^ 2) ^ 2 + 4 * e2 ^ 2 ≤ C.sqC ^ 2) (he1 : |e1| ≤ C.e1Bd) :
    let e1' := -μ₁ * e1 - A * (μ₁ * e1 + e2) ^ 2
    let e2' := lam2 * (e2 - A * (μ₁ * e1 + e2) ^ 2)
    C.c4Rem * e1 ^ 4 + C.eps2 * e2 ^ 2 ≤
      ((e1 + c * e1 ^ 2) ^ 2 + 4 * e2 ^ 2) - ((e1' + c * e1' ^ 2) ^ 2 + 4 * e2' ^ 2) ∧
      (e1' + c * e1' ^ 2) ^ 2 + 4 * e2' ^ 2 ≤ C.sqC ^ 2 ∧ |e1'| ≤ C.e1Bd := by
  obtain ⟨_, _, hμ_half, _, hμ_le1, hlam_lo_pos, _, hlam_sq_le, hA_lo_pos, _,
    hc_lo_nn, _, hsqC_pos, _, _, _, haQuad_nn, heps2_pos, hc4Rem_pos, _, heps2_lt⟩ := hC.basic
  obtain ⟨hE1_sqC, hS_2c, h2cE1, hAquad_bd, hf1_pos, hf2_pos,
    hc4_bd, hc21_bd, hc02_bd, hdisc_bd⟩ := hC.stepS
  intro e1' e2'
  have hμ_nn : 0 ≤ C.muLo := by linarith only [hμ_half]
  have hlam_nn : 0 ≤ lam2 := hlam_lo_pos.le.trans hlam_lo
  have he2 : |e2| ≤ C.sqC / 2 := by
    have hsq : |e2| ^ 2 ≤ (C.sqC / 2) ^ 2 := by
      rw [sq_abs]; nlinarith only [hV_le, sq_nonneg (e1 + c * e1 ^ 2)]
    nlinarith only [hsq, abs_nonneg e2, hsqC_pos]
  have hid := stepS_diff_identity hc_id (e1 := e1) (e2 := e2) (lam2 := lam2)
  have hrhs1 := stepS_rhs1_bound C hμ_lo hμ_hi hlam_hi hA_lo hA_hi hc_lo hc_hi hμ_nn hlam_nn
    hA_lo_pos.le hc_lo_nn hμ_le1 h2cE1 hAquad_bd hf1_pos hf2_pos hc4_bd he1
  have hc21 := stepS_c21_bound C hμ_half hμ_lo hμ_hi hlam_lo hlam_hi hlam_lo_pos hlam_sq_le
    hA_lo hA_hi hA_lo_pos hc_lo hc_hi hc_lo_nn hc21_bd he1
  have hc02 := stepS_c02_bound C hμ_lo hμ_hi hlam_hi hA_lo hA_hi hc_lo hc_hi hμ_nn hlam_nn
    hA_lo_pos.le hc_lo_nn hc02_bd he1 he2
  set y := μ₁ * e1 + A * μ₁ ^ 2 * e1 ^ 2
  set p10 := y - c * y ^ 2
  set p10Fac := 1 + c * e1 - c * A * μ₁ ^ 2 * e1 ^ 2 * (2 + A * μ₁ * e1)
  set h1 := 2 * μ₁ * e1 + e2
  set h2 := (1 - 2 * c * y) * A - c * (A * h1) ^ 2
  set g1 := (1 - 2 * c * y) * (2 * A * μ₁ * e1) + h2 * e2
  set w2 := 1 - A * h1
  set d0 := A * μ₁ ^ 2 * e1 ^ 2
  set inner := (1 - 2 * c * y) * p10Fac - 2 * lam2 ^ 2 * (1 - 2 * A * μ₁ * e1)
  have hcross : -C.c21Ub * e1 ^ 2 * |e2| ≤ -4 * A * μ₁ ^ 2 * inner * e1 ^ 2 * e2 := by
    have habs : |4 * A * μ₁ ^ 2 * inner * e1 ^ 2 * e2| ≤ C.c21Ub * e1 ^ 2 * |e2| := by
      have hA_nn : 0 ≤ A := hA_lo_pos.le.trans hA_lo
      have hμ_nn' : 0 ≤ μ₁ := hμ_nn.trans hμ_lo
      calc |4 * A * μ₁ ^ 2 * inner * e1 ^ 2 * e2|
          = (4 * A * μ₁ ^ 2 * |inner|) * e1 ^ 2 * |e2| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * A * μ₁ ^ 2),
              abs_of_nonneg (sq_nonneg e1)]
        _ ≤ C.c21Ub * e1 ^ 2 * |e2| := by gcongr
    have hub : 4 * A * μ₁ ^ 2 * inner * e1 ^ 2 * e2 ≤ C.c21Ub * e1 ^ 2 * |e2| :=
      (abs_le.mp habs).2
    linarith only [hub]
  have hc02_term : C.c02Lb * e2 ^ 2 ≤
      (4 - 4 * lam2 ^ 2 * w2 ^ 2 - g1 ^ 2 - 8 * lam2 ^ 2 * A * d0 - 2 * p10 * h2) * e2 ^ 2 :=
    mul_le_mul_of_nonneg_right hc02 (sq_nonneg _)
  have hdiff_lb : ((C.aQuad + C.c4Use * e1 ^ 2) * e1 ^ 2 - C.c21Ub * e1 ^ 2 * |e2| +
      (C.c02Lb - C.eps2) * e2 ^ 2) + (C.c4Rem * e1 ^ 4 + C.eps2 * e2 ^ 2) ≤
      ((e1 + c * e1 ^ 2) ^ 2 + 4 * e2 ^ 2) - ((e1' + c * e1' ^ 2) ^ 2 + 4 * e2' ^ 2) := by
    dsimp only at hid
    linarith only [hid, hrhs1, hcross, hc02_term]
  have hquad_nn : 0 ≤ (C.aQuad + C.c4Use * e1 ^ 2) * e1 ^ 2 - C.c21Ub * e1 ^ 2 * |e2| +
      (C.c02Lb - C.eps2) * e2 ^ 2 := by
    set X := e1 ^ 2
    set D := C.c02Lb - C.eps2
    have hD_pos : 0 < D := sub_pos.mpr heps2_lt
    have hX_nn : 0 ≤ X := sq_nonneg e1
    have hX_le : X ≤ C.e1Bd ^ 2 := by
      dsimp only [X]; rw [← sq_abs e1]; exact pow_le_pow_left₀ (abs_nonneg _) he1 2
    have hlin : 0 ≤ 4 * (C.aQuad + C.c4Use * X) * D - C.c21Ub ^ 2 * X := by
      have h0 : 0 ≤ 4 * C.aQuad * D := mul_nonneg (mul_nonneg (by norm_num) haQuad_nn) hD_pos.le
      have hE : 0 ≤ 4 * (C.aQuad + C.c4Use * C.e1Bd ^ 2) * D - C.c21Ub ^ 2 * C.e1Bd ^ 2 :=
        by linarith only [hdisc_bd]
      have hE1_sq_nn : 0 ≤ C.e1Bd ^ 2 := sq_nonneg _
      rcases eq_or_lt_of_le hE1_sq_nn with hzero | hpos
      · have hX0 : X = 0 := le_antisymm (hX_le.trans hzero.symm.le) hX_nn
        rw [hX0]; linarith only [h0]
      · have hsplit :
            C.e1Bd ^ 2 * (4 * (C.aQuad + C.c4Use * X) * D - C.c21Ub ^ 2 * X) =
              (C.e1Bd ^ 2 - X) * (4 * C.aQuad * D) +
                X * (4 * (C.aQuad + C.c4Use * C.e1Bd ^ 2) * D - C.c21Ub ^ 2 * C.e1Bd ^ 2) := by
          ring
        have hrhs_nn : 0 ≤ C.e1Bd ^ 2 * (4 * (C.aQuad + C.c4Use * X) * D - C.c21Ub ^ 2 * X) := by
          rw [hsplit]
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr hX_le) h0) (mul_nonneg hX_nn hE)
        exact nonneg_of_mul_nonneg_right hrhs_nn hpos
    have hscaled : 4 * D * ((C.aQuad + C.c4Use * X) * X - C.c21Ub * X * |e2| + D * e2 ^ 2) =
        (2 * D * |e2| - C.c21Ub * X) ^ 2 +
          (4 * (C.aQuad + C.c4Use * X) * D - C.c21Ub ^ 2 * X) * X := by
      rw [← sq_abs e2]; ring
    have hscaled_nn : 0 ≤
        4 * D * ((C.aQuad + C.c4Use * X) * X - C.c21Ub * X * |e2| + D * e2 ^ 2) := by
      rw [hscaled]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hlin hX_nn)
    exact nonneg_of_mul_nonneg_right hscaled_nn (by positivity)
  have hdecay : C.c4Rem * e1 ^ 4 + C.eps2 * e2 ^ 2 ≤
      ((e1 + c * e1 ^ 2) ^ 2 + 4 * e2 ^ 2) - ((e1' + c * e1' ^ 2) ^ 2 + 4 * e2' ^ 2) := by
    have hadd : C.c4Rem * e1 ^ 4 + C.eps2 * e2 ^ 2 ≤
        ((C.aQuad + C.c4Use * e1 ^ 2) * e1 ^ 2 - C.c21Ub * e1 ^ 2 * |e2| +
          (C.c02Lb - C.eps2) * e2 ^ 2) + (C.c4Rem * e1 ^ 4 + C.eps2 * e2 ^ 2) := by
      linarith only [hquad_nn]
    exact hadd.trans hdiff_lb
  have hV'_le : (e1' + c * e1' ^ 2) ^ 2 + 4 * e2' ^ 2 ≤ C.sqC ^ 2 := by
    have hcr_nn : 0 ≤ C.c4Rem * e1 ^ 4 + C.eps2 * e2 ^ 2 :=
      add_nonneg (mul_nonneg hc4Rem_pos.le (by positivity))
        (mul_nonneg heps2_pos.le (sq_nonneg _))
    linarith only [hdecay, hV_le, hcr_nn]
  have hq'_sqC : |e1' + c * e1' ^ 2| ≤ C.sqC := by
    have hsq : |e1' + c * e1' ^ 2| ^ 2 ≤ C.sqC ^ 2 := by
      rw [sq_abs]; nlinarith only [hV'_le, sq_nonneg e2']
    nlinarith only [hsq, abs_nonneg (e1' + c * e1' ^ 2), hsqC_pos]
  have he1'_abs : |e1'| ≤ C.muHi * C.e1Bd + C.aHi * (C.muHi * C.e1Bd + C.sqC / 2) ^ 2 := by
    have hμ_nn' : 0 ≤ μ₁ := hμ_nn.trans hμ_lo
    have hA_nn' : 0 ≤ A := hA_lo_pos.le.trans hA_lo
    have ht1 : |μ₁ * e1| ≤ C.muHi * C.e1Bd := by
      rw [abs_mul, abs_of_nonneg hμ_nn']
      exact mul_le_mul hμ_hi he1 (abs_nonneg _) (hμ_nn'.trans hμ_hi)
    have hsum_abs : |μ₁ * e1 + e2| ≤ C.muHi * C.e1Bd + C.sqC / 2 :=
      (abs_add_le _ _).trans (add_le_add ht1 he2)
    have hsum_sq : (μ₁ * e1 + e2) ^ 2 ≤ (C.muHi * C.e1Bd + C.sqC / 2) ^ 2 := by
      rw [← sq_abs (μ₁ * e1 + e2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
    have hAt2 : |A * (μ₁ * e1 + e2) ^ 2| ≤ C.aHi * (C.muHi * C.e1Bd + C.sqC / 2) ^ 2 := by
      rw [abs_mul, abs_of_nonneg hA_nn', abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul hA_hi hsum_sq (sq_nonneg _) (hA_nn'.trans hA_hi)
    calc |e1'| ≤ |-μ₁ * e1| + |A * (μ₁ * e1 + e2) ^ 2| := by
          dsimp only [e1']; exact abs_sub _ _
      _ = |μ₁ * e1| + |A * (μ₁ * e1 + e2) ^ 2| := by
          rw [show -μ₁ * e1 = -(μ₁ * e1) by ring, abs_neg]
      _ ≤ C.muHi * C.e1Bd + C.aHi * (C.muHi * C.e1Bd + C.sqC / 2) ^ 2 := add_le_add ht1 hAt2
  refine ⟨hdecay, hV'_le, ?_⟩
  exact e1_bound_of_sq (hc_lo_nn.trans hc_lo) hc_hi hE1_sqC hq'_sqC h2cE1 hS_2c he1'_abs

/-- Orbit-level convergence in `u n ^ 2 + v n ^ 2` from first-step invariance and the eigen-step
recurrence under a valid `RegimeBCert`. -/
lemma lyapunov_seq_tendsto_zero (C : RegimeBCert) {p μ₁ lam2 A c : ℝ}
    (hp_pos : 0 < p) (hμ₁_pos : 0 < μ₁) (hlam2_pos : 0 < lam2) (hc_id : c * (1 + μ₁) = A * μ₁)
    (hμ_lo : C.muLo ≤ μ₁) (hμ_hi : μ₁ ≤ C.muHi) (hlam_lo : C.lamLo ≤ lam2)
    (hlam_hi : lam2 ≤ C.lamHi) (hA_lo : C.aLo ≤ A) (hA_hi : A ≤ C.aHi)
    (hc_lo : C.cLo ≤ c) (hc_hi : c ≤ C.cHi) (hC : C.Valid)
    (u v : ℕ → ℝ)
    (hstep1 :
      let e1_1 := u 1 - (p / μ₁) * v 1
      let e2_1 := lam2 * u 1 + p * v 1
      (e1_1 + c * e1_1 ^ 2) ^ 2 + 4 * e2_1 ^ 2 ≤ C.sqC ^ 2 ∧ |e1_1| ≤ C.e1Bd)
    (hstep_succ : ∀ n : ℕ,
      let e1 := u n - (p / μ₁) * v n
      let e2 := lam2 * u n + p * v n
      let e1' := u (n + 1) - (p / μ₁) * v (n + 1)
      let e2' := lam2 * u (n + 1) + p * v (n + 1)
      e1' = -μ₁ * e1 - A * (μ₁ * e1 + e2) ^ 2 ∧
      e2' = lam2 * (e2 - A * (μ₁ * e1 + e2) ^ 2)) :
    Filter.Tendsto (fun n ↦ u n ^ 2 + v n ^ 2) Filter.atTop (nhds 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hc_lo_nn, _, _, _, _, _, _,
    heps2_pos, hc4Rem_pos, _, _⟩ := hC.basic
  have h2cE1 := hC.stepS.2.2.1
  let e1 : ℕ → ℝ := fun n ↦ u n - (p / μ₁) * v n
  let e2 : ℕ → ℝ := fun n ↦ lam2 * u n + p * v n
  let V : ℝ → ℝ → ℝ := fun x1 x2 ↦ (x1 + c * x1 ^ 2) ^ 2 + 4 * x2 ^ 2
  have horb_inv : ∀ m : ℕ, V (e1 (m + 1)) (e2 (m + 1)) ≤ C.sqC ^ 2 ∧ |e1 (m + 1)| ≤ C.e1Bd := by
    intro m
    induction m with
    | zero => exact hstep1
    | succ m ih =>
      obtain ⟨he1_eq, he2_eq⟩ := hstep_succ (m + 1)
      have hS := stepS_invariant_and_decay C hc_id hμ_lo hμ_hi hlam_lo hlam_hi hA_lo hA_hi
        hc_lo hc_hi hC ih.1 ih.2
      dsimp only [V]
      have hsucc : m + 1 + 1 = m + 2 := rfl
      dsimp only [e1, e2] at he1_eq he2_eq ⊢
      rw [← hsucc, he1_eq, he2_eq]
      exact hS.2
  let K1 : ℝ := 2 * (1 + C.cHi * C.e1Bd) ^ 4
  let K2 : ℝ := 8 * C.sqC ^ 2
  have hcHi_nn : 0 ≤ C.cHi := hc_lo_nn.trans (hc_lo.trans hc_hi)
  have hE1_nn : 0 ≤ C.e1Bd := (abs_nonneg _).trans (horb_inv 0).2
  have hK1_pos : 0 < K1 := by positivity
  have hK2_pos : 0 < K2 := by positivity
  let γ : ℝ := min (C.c4Rem / K1) (C.eps2 / K2)
  have hγ_pos : 0 < γ := lt_min (div_pos hc4Rem_pos hK1_pos) (div_pos heps2_pos hK2_pos)
  let s : ℕ → ℝ := fun m ↦ V (e1 (m + 1)) (e2 (m + 1))
  have hs_decay : ∀ m : ℕ, s (m + 1) ≤ s m - γ * (s m) ^ 2 := by
    intro m
    obtain ⟨he1_eq, he2_eq⟩ := hstep_succ (m + 1)
    have hS := stepS_invariant_and_decay C hc_id hμ_lo hμ_hi hlam_lo hlam_hi hA_lo hA_hi
      hc_lo hc_hi hC (horb_inv m).1 (horb_inv m).2
    have hdiff_s : C.c4Rem * (e1 (m + 1)) ^ 4 + C.eps2 * (e2 (m + 1)) ^ 2 ≤ s m - s (m + 1) := by
      have hs_m1 : s (m + 1) =
          ((-μ₁ * e1 (m + 1) - A * (μ₁ * e1 (m + 1) + e2 (m + 1)) ^ 2) +
            c * (-μ₁ * e1 (m + 1) - A * (μ₁ * e1 (m + 1) + e2 (m + 1)) ^ 2) ^ 2) ^ 2 +
            4 * (lam2 * (e2 (m + 1) - A * (μ₁ * e1 (m + 1) + e2 (m + 1)) ^ 2)) ^ 2 := by
        dsimp only [s, V, e1, e2]
        rw [← he1_eq, ← he2_eq]
      rw [hs_m1]
      exact hS.1
    have hV_sq : (s m) ^ 2 ≤ K1 * (e1 (m + 1)) ^ 4 + K2 * (e2 (m + 1)) ^ 2 := by
      have hc_nn : 0 ≤ c := hc_lo_nn.trans hc_lo
      have h1_le : |e1 (m + 1) + c * (e1 (m + 1)) ^ 2| ≤
          |e1 (m + 1)| * (1 + C.cHi * C.e1Bd) := by
        have hcE : |1 + c * e1 (m + 1)| ≤ 1 + C.cHi * C.e1Bd := by
          have hce : |c * e1 (m + 1)| ≤ C.cHi * C.e1Bd := by
            rw [abs_mul, abs_of_nonneg hc_nn]
            exact mul_le_mul hc_hi (horb_inv m).2 (abs_nonneg _) hcHi_nn
          exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hce])
        calc |e1 (m + 1) + c * (e1 (m + 1)) ^ 2|
            = |e1 (m + 1) * (1 + c * e1 (m + 1))| := by ring_nf
          _ = |e1 (m + 1)| * |1 + c * e1 (m + 1)| := abs_mul _ _
          _ ≤ |e1 (m + 1)| * (1 + C.cHi * C.e1Bd) :=
              mul_le_mul_of_nonneg_left hcE (abs_nonneg _)
      have h1_sq : (e1 (m + 1) + c * (e1 (m + 1)) ^ 2) ^ 2 ≤
          (1 + C.cHi * C.e1Bd) ^ 2 * (e1 (m + 1)) ^ 2 := by
        calc (e1 (m + 1) + c * (e1 (m + 1)) ^ 2) ^ 2
            = |e1 (m + 1) + c * (e1 (m + 1)) ^ 2| ^ 2 := (sq_abs _).symm
          _ ≤ (|e1 (m + 1)| * (1 + C.cHi * C.e1Bd)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h1_le 2
          _ = (1 + C.cHi * C.e1Bd) ^ 2 * |e1 (m + 1)| ^ 2 := by ring
          _ = (1 + C.cHi * C.e1Bd) ^ 2 * (e1 (m + 1)) ^ 2 := by rw [sq_abs]
      have h1_4 : ((e1 (m + 1) + c * (e1 (m + 1)) ^ 2) ^ 2) ^ 2 ≤
          (1 + C.cHi * C.e1Bd) ^ 4 * (e1 (m + 1)) ^ 4 := by
        have hsq := pow_le_pow_left₀ (sq_nonneg _) h1_sq 2
        have hpow_eq : ((1 + C.cHi * C.e1Bd) ^ 2 * (e1 (m + 1)) ^ 2) ^ 2 =
            (1 + C.cHi * C.e1Bd) ^ 4 * (e1 (m + 1)) ^ 4 := by ring
        linarith only [hsq, hpow_eq]
      have he2_sq_bd : 4 * (e2 (m + 1)) ^ 2 ≤ C.sqC ^ 2 := by
        have hv_m := (horb_inv m).1
        dsimp only [V] at hv_m
        linarith only [hv_m, sq_nonneg (e1 (m + 1) + c * (e1 (m + 1)) ^ 2)]
      have he2_4 : (4 * (e2 (m + 1)) ^ 2) ^ 2 ≤ 4 * C.sqC ^ 2 * (e2 (m + 1)) ^ 2 := by
        calc (4 * (e2 (m + 1)) ^ 2) ^ 2
            = (4 * (e2 (m + 1)) ^ 2) * (4 * (e2 (m + 1)) ^ 2) := sq _
          _ ≤ C.sqC ^ 2 * (4 * (e2 (m + 1)) ^ 2) :=
              mul_le_mul_of_nonneg_right he2_sq_bd (by positivity)
          _ = 4 * C.sqC ^ 2 * (e2 (m + 1)) ^ 2 := by ring
      have hsq_sum : (s m) ^ 2 ≤ 2 * ((e1 (m + 1) + c * (e1 (m + 1)) ^ 2) ^ 2) ^ 2 +
          2 * (4 * (e2 (m + 1)) ^ 2) ^ 2 := by
        dsimp only [s, V]
        nlinarith only [sq_nonneg ((e1 (m + 1) + c * (e1 (m + 1)) ^ 2) ^ 2 - 4 * (e2 (m + 1)) ^ 2)]
      dsimp only [K1, K2]
      linarith only [hsq_sum, h1_4, he2_4]
    have hγ_le1 : γ * K1 ≤ C.c4Rem := by
      have hle := min_le_left (C.c4Rem / K1) (C.eps2 / K2)
      exact (mul_le_mul_of_nonneg_right hle hK1_pos.le).trans_eq (div_mul_cancel₀ _ hK1_pos.ne')
    have hγ_le2 : γ * K2 ≤ C.eps2 := by
      have hle := min_le_right (C.c4Rem / K1) (C.eps2 / K2)
      exact (mul_le_mul_of_nonneg_right hle hK2_pos.le).trans_eq (div_mul_cancel₀ _ hK2_pos.ne')
    have hγ_sq : γ * (s m) ^ 2 ≤ C.c4Rem * (e1 (m + 1)) ^ 4 + C.eps2 * (e2 (m + 1)) ^ 2 := by
      calc γ * (s m) ^ 2
          ≤ γ * (K1 * (e1 (m + 1)) ^ 4 + K2 * (e2 (m + 1)) ^ 2) :=
            mul_le_mul_of_nonneg_left hV_sq hγ_pos.le
        _ = (γ * K1) * (e1 (m + 1)) ^ 4 + (γ * K2) * (e2 (m + 1)) ^ 2 := by ring
        _ ≤ C.c4Rem * (e1 (m + 1)) ^ 4 + C.eps2 * (e2 (m + 1)) ^ 2 := by gcongr
    linarith only [hdiff_s, hγ_sq]
  have hs_lim : Filter.Tendsto s Filter.atTop (nhds 0) :=
    tendsto_zero_of_sub_sq_decay hγ_pos (fun m ↦ by dsimp only [s, V]; positivity) hs_decay
  let q : ℝ := 1 - C.cHi * C.e1Bd
  have hq_pos : 0 < q := by nlinarith only [h2cE1, hcHi_nn, hE1_nn]
  let W : ℝ → ℝ → ℝ := fun u0 v0 ↦ q ^ 2 * (u0 - (p / μ₁) * v0) ^ 2 + 4 * (lam2 * u0 + p * v0) ^ 2
  have hW_lim_succ : Filter.Tendsto (fun m ↦ W (u (m + 1)) (v (m + 1))) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun m ↦ by dsimp only [W]; positivity) (fun m ↦ ?_) hs_lim
    have hc_nn : 0 ≤ c := hc_lo_nn.trans hc_lo
    have hq_le_abs : q * |e1 (m + 1)| ≤ |e1 (m + 1) + c * (e1 (m + 1)) ^ 2| := by
      have h1 : q * |e1 (m + 1)| ≤ (1 - c * |e1 (m + 1)|) * |e1 (m + 1)| := by
        have hcm : c * |e1 (m + 1)| ≤ C.cHi * C.e1Bd :=
          mul_le_mul hc_hi (horb_inv m).2 (abs_nonneg _) hcHi_nn
        exact mul_le_mul_of_nonneg_right (by dsimp only [q]; linarith only [hcm]) (abs_nonneg _)
      have h2 : (1 - c * |e1 (m + 1)|) * |e1 (m + 1)| ≤ |e1 (m + 1) + c * (e1 (m + 1)) ^ 2| := by
        have htri := abs_sub_abs_le_abs_sub (e1 (m + 1)) (-c * (e1 (m + 1)) ^ 2)
        rw [show -c * (e1 (m + 1)) ^ 2 = -(c * (e1 (m + 1)) ^ 2) by ring, abs_neg, abs_mul,
          abs_of_nonneg hc_nn, abs_pow,
          show e1 (m + 1) - -(c * (e1 (m + 1)) ^ 2) = e1 (m + 1) + c * (e1 (m + 1)) ^ 2 by ring]
          at htri
        linarith only [htri]
      exact h1.trans h2
    have hq_sq : q ^ 2 * (e1 (m + 1)) ^ 2 ≤ (e1 (m + 1) + c * (e1 (m + 1)) ^ 2) ^ 2 := by
      calc q ^ 2 * (e1 (m + 1)) ^ 2
          = q ^ 2 * |e1 (m + 1)| ^ 2 := by rw [sq_abs]
        _ = (q * |e1 (m + 1)|) ^ 2 := by ring
        _ ≤ |e1 (m + 1) + c * (e1 (m + 1)) ^ 2| ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hq_pos.le (abs_nonneg _)) hq_le_abs 2
        _ = (e1 (m + 1) + c * (e1 (m + 1)) ^ 2) ^ 2 := sq_abs _
    dsimp only [W, s, V, e1, e2]
    linarith only [hq_sq]
  have hW_lim : Filter.Tendsto (fun n ↦ W (u n) (v n)) Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp hW_lim_succ
  let S_sum : ℝ := μ₁ + lam2
  have hS_pos : 0 < S_sum := add_pos hμ₁_pos hlam2_pos
  let D1 : ℝ := 2 * (μ₁ ^ 2 / S_sum ^ 2 + (μ₁ * lam2 / (p * S_sum)) ^ 2) + 1
  let D2 : ℝ := 2 * (1 / S_sum ^ 2 + (μ₁ / (p * S_sum)) ^ 2) + 1
  have hD1_pos : 0 < D1 := by positivity
  have hD2_pos : 0 < D2 := by positivity
  let c_lb : ℝ := min (q ^ 2 / D1) (4 / D2)
  have hc_lb_pos : 0 < c_lb := lt_min (div_pos (sq_pos_of_pos hq_pos) hD1_pos)
    (div_pos (by norm_num) hD2_pos)
  have hW_lb : ∀ u0 v0 : ℝ, c_lb * (u0 ^ 2 + v0 ^ 2) ≤ W u0 v0 := by
    intro u0 v0
    set x1 := u0 - (p / μ₁) * v0
    set x2 := lam2 * u0 + p * v0
    have hu_eq : u0 = (μ₁ * x1 + x2) / S_sum := by
      dsimp only [x1, x2, S_sum]; field_simp [hμ₁_pos.ne', hS_pos.ne']; ring
    have hv_eq : v0 = (μ₁ / (p * S_sum)) * (x2 - lam2 * x1) := by
      dsimp only [x1, x2, S_sum]; field_simp [hp_pos.ne', hμ₁_pos.ne', hS_pos.ne']; ring
    have hu_sq : u0 ^ 2 ≤ (2 * μ₁ ^ 2 / S_sum ^ 2) * x1 ^ 2 + (2 / S_sum ^ 2) * x2 ^ 2 := by
      rw [hu_eq, div_pow]
      have hsq : (μ₁ * x1 + x2) ^ 2 ≤ 2 * (μ₁ * x1) ^ 2 + 2 * x2 ^ 2 := by
        nlinarith only [sq_nonneg (μ₁ * x1 - x2)]
      have hdiv := div_le_div_of_nonneg_right hsq (sq_nonneg S_sum)
      linarith only [hdiv, show (2 * (μ₁ * x1) ^ 2 + 2 * x2 ^ 2) / S_sum ^ 2 =
        (2 * μ₁ ^ 2 / S_sum ^ 2) * x1 ^ 2 + (2 / S_sum ^ 2) * x2 ^ 2 by ring]
    have hv_sq : v0 ^ 2 ≤ (2 * (μ₁ * lam2 / (p * S_sum)) ^ 2) * x1 ^ 2 +
        (2 * (μ₁ / (p * S_sum)) ^ 2) * x2 ^ 2 := by
      rw [hv_eq, mul_pow]
      have hsq : (x2 - lam2 * x1) ^ 2 ≤ 2 * (lam2 * x1) ^ 2 + 2 * x2 ^ 2 := by
        nlinarith only [sq_nonneg (x2 + lam2 * x1)]
      have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (μ₁ / (p * S_sum)))
      linarith only [hmul, show (μ₁ / (p * S_sum)) ^ 2 * (2 * (lam2 * x1) ^ 2 + 2 * x2 ^ 2) =
        (2 * (μ₁ * lam2 / (p * S_sum)) ^ 2) * x1 ^ 2 + (2 * (μ₁ / (p * S_sum)) ^ 2) * x2 ^ 2 by
        ring]
    have huv_sq : u0 ^ 2 + v0 ^ 2 ≤ D1 * x1 ^ 2 + D2 * x2 ^ 2 := by
      have hx1_nn : 0 ≤ x1 ^ 2 := sq_nonneg _
      have hx2_nn : 0 ≤ x2 ^ 2 := sq_nonneg _
      have hadd := add_le_add hu_sq hv_sq
      have hD1_eq : 2 * μ₁ ^ 2 / S_sum ^ 2 * x1 ^ 2 +
          2 * (μ₁ * lam2 / (p * S_sum)) ^ 2 * x1 ^ 2 + x1 ^ 2 = D1 * x1 ^ 2 := by
        dsimp only [D1]; ring
      have hD2_eq : 2 / S_sum ^ 2 * x2 ^ 2 +
          2 * (μ₁ / (p * S_sum)) ^ 2 * x2 ^ 2 + x2 ^ 2 = D2 * x2 ^ 2 := by
        dsimp only [D2]; ring
      linarith only [hadd, hx1_nn, hx2_nn, hD1_eq, hD2_eq]
    have hc1 : c_lb * D1 ≤ q ^ 2 :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hD1_pos.le).trans_eq
        (div_mul_cancel₀ _ hD1_pos.ne')
    have hc2 : c_lb * D2 ≤ 4 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hD2_pos.le).trans_eq
        (div_mul_cancel₀ _ hD2_pos.ne')
    calc c_lb * (u0 ^ 2 + v0 ^ 2)
        ≤ c_lb * (D1 * x1 ^ 2 + D2 * x2 ^ 2) := mul_le_mul_of_nonneg_left huv_sq hc_lb_pos.le
      _ = (c_lb * D1) * x1 ^ 2 + (c_lb * D2) * x2 ^ 2 := by ring
      _ ≤ q ^ 2 * x1 ^ 2 + 4 * x2 ^ 2 := by gcongr
      _ = W u0 v0 := rfl
  have hdiv : Filter.Tendsto (fun n ↦ W (u n) (v n) / c_lb) Filter.atTop (nhds (0 / c_lb)) :=
    hW_lim.div_const c_lb
  rw [zero_div] at hdiv
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hdiv
  exact (le_div_iff₀ hc_lb_pos).mpr (by rw [mul_comm]; exact hW_lb (u n) (v n))

end HenonBasinDecay

end Papers.arxiv_2208_09092
