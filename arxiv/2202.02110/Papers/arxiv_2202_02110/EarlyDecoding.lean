module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Mross, Pin-Hsun Lin, Eduard A.
   Jorswieck, "New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
   Blocklength Constraints", arXiv:2202.02110 (v1), https://arxiv.org/abs/2202.02110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02110.EarlyDecodingDT

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Improved Achievability via Composite Shell Early Decoding (Theorem 2)

This module proves Theorem 2 (, `main.tex:240–255`) and Appendix C.1
analysis (`main.tex:599–666`) for superposition coding with composite power-shell inputs over the
two-user HB-GBC under the individual power constraint `ipcSet n₁ n₂ hn P₁ P₂`.

## Main declarations

- `earlyDecoding_dt_specialized`: threshold specialization of `earlyDecoding_fe_dt_bound` at
  `γ₁ = user1RnConst * M₁`, `γ_sic1 = sic1RnConst * M₁`, `γ_sic2 = M₂`.
- `gaussianQ_sub_le`: global Lipschitz shift inequality
  `gaussianQ (x - δ) ≤ gaussianQ x + δ / √(2π)` (`0 ≤ δ`).
- `ed_symbols_iff_quadratic`: exact algebraic equivalence between `\eqref{eq:ed_symbols}` and
  `\eqref{eq:n_ed_quadratic}` for all `0 < m`, `0 ≤ c`, and arbitrary `b : ℝ`.
- `earlyDecoding_composite_shell`: general `(n₁, n₂)` version of **Theorem 2**.
- `earlyDecoding_composite_shell_ratio`: fixed blocklength-ratio (`n₂ = p * n₁`, `p ∈ (0, 1]`)
  version of **Theorem 2** (, `main.tex:240–255`), together with a
  joint non-vacuity witness (`earlyDecoding_nonvacuity_witness`).

## Source correspondence

`main.tex` (`arXiv:2202.02110v1`):
- Section 4.2 (, `\eqref{eq:ed_symbols}`, lines 240–255):
  `earlyDecoding_composite_shell`, `earlyDecoding_composite_shell_ratio`.
- Appendix C.1 (`\eqref{eq:n_ed_quadratic}`, lines 599–620, 650–666):
  `earlyDecoding_dt_specialized`, `ed_symbols_iff_quadratic`.

## Formalization Notes

1. `main.tex:606–609` derives `\eqref{eq:ed_symbols}` after dropping an `O(1 / √n₂)` term from
   `(log₂ K̃ + L₂ (B / √n₂)) / √(n₂ V(g₂ P₁))`. In our formalization, `\eqref{eq:ed_symbols}` is
   used verbatim with zero slack in `n₂` by absorbing this `O(1 / √n₂)` residual cleanly into User
   2's `O(1)` rate backoff `- C₀` via the error allocation `\eqref{eq:error_allocation}` and the
   local Lipschitz continuity of `gaussianQInv` on `[ε_sic2 / 2, ε_sic2]`. See
   `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_02110

/-! ### Threshold specialization, Gaussian Q-tail shift, and quadratic equivalence -/

/-- Specialization of `earlyDecoding_fe_dt_bound` at thresholds
`γ₁ = user1RnConst * M₁`, `γ_sic1 = sic1RnConst * M₁`, and `γ_sic2 = M₂`. -/
theorem earlyDecoding_dt_specialized {n₁ n₂ M₁ M₂ : ℕ} (hn₂ : 1 ≤ n₂) (hn : n₂ ≤ n₁)
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) {h₁ h₂ P₁ P₂ δ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hδ₀ : 0 < δ) (hδ₂ : δ < P₂) :
    let P_bar := P₂ - δ
    let g₁ := user1EffGain h₁ P_bar
    let g₂ := sic1EffGain h₂ P_bar
    let K₁ := user1RnConst h₁ P_bar P₁
    let K_s1 := sic1RnConst h₂ P_bar P₁
    let μ₁ := (n₂ : ℝ) * gaussianCap (g₁ * P₁) + ((n₁ - n₂ : ℕ) : ℝ) * gaussianCap (h₁ * P₁)
    let V₁ := (n₂ : ℝ) * shellDisp (g₁ * P₁) + ((n₁ - n₂ : ℕ) : ℝ) * shellDisp (h₁ * P₁)
    ∃ code : HBCode n₁ n₂ M₁ M₂ (ipcSet n₁ n₂ hn P₁ P₂),
      sysErrProb (hbgbcSingleKernel h₁ h₂) hn code ≤
        (gaussianQ ((μ₁ - Real.logb 2 K₁ - Real.logb 2 M₁) / Real.sqrt V₁) +
          (user1OutageConst h₁ P_bar P₁ + user1ConfusionConst h₁ P_bar P₁) / Real.sqrt n₁) +
        (gaussianQ (((n₂ : ℝ) * gaussianCap (g₂ * P₁) -
            Real.logb 2 K_s1 - Real.logb 2 M₁) /
            Real.sqrt ((n₂ : ℝ) * shellDisp (g₂ * P₁))) +
          (sic1OutageConst h₂ P_bar P₁ + sic1ConfusionConst h₂ P_bar P₁) / Real.sqrt n₂) +
        (gaussianQ (((n₂ : ℝ) * gaussianCap (h₂ * P_bar) - Real.logb 2 M₂) /
            Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (h₂ * P_bar))) +
          (sic2OutageConst h₂ P_bar + sic2ConfusionConst h₂ P_bar) / Real.sqrt n₂) +
        2 * P_bar ^ 2 / ((n₂ : ℝ) * δ ^ 2) := by
  have hP_bar : 0 < P₂ - δ := sub_pos.mpr hδ₂
  have hM₁_pos : (0 : ℝ) < M₁ := Nat.cast_pos.mpr hM₁
  have hM₂_pos : (0 : ℝ) < M₂ := Nat.cast_pos.mpr hM₂
  have hK₁ : 1 ≤ user1RnConst h₁ (P₂ - δ) P₁ := one_le_user1RnConst hh₁.le hP_bar.le hP₁.le
  have hKs1 : 1 ≤ sic1RnConst h₂ (P₂ - δ) P₁ := one_le_sic1RnConst hh₂.le hP_bar.le hP₁.le
  have hK₁_pos : 0 < user1RnConst h₁ (P₂ - δ) P₁ := one_pos.trans_le hK₁
  have hKs1_pos : 0 < sic1RnConst h₂ (P₂ - δ) P₁ := one_pos.trans_le hKs1
  have hγ₁ : 0 < user1RnConst h₁ (P₂ - δ) P₁ * (M₁ : ℝ) := mul_pos hK₁_pos hM₁_pos
  have hγs1 : 0 < sic1RnConst h₂ (P₂ - δ) P₁ * (M₁ : ℝ) := mul_pos hKs1_pos hM₁_pos
  rcases earlyDecoding_fe_dt_bound hn₂ hn hM₁ hM₂ hh₁ hh₂ hP₁ hP₂ hδ₀ hδ₂
    hγ₁ hγs1 hM₂_pos with ⟨code, hbound⟩
  refine ⟨code, hbound.trans_eq ?_⟩
  have hlog₁ : Real.logb 2 (user1RnConst h₁ (P₂ - δ) P₁ * (M₁ : ℝ)) =
      Real.logb 2 (user1RnConst h₁ (P₂ - δ) P₁) + Real.logb 2 M₁ :=
    Real.logb_mul hK₁_pos.ne' hM₁_pos.ne'
  have hlogs1 : Real.logb 2 (sic1RnConst h₂ (P₂ - δ) P₁ * (M₁ : ℝ)) =
      Real.logb 2 (sic1RnConst h₂ (P₂ - δ) P₁) + Real.logb 2 M₁ :=
    Real.logb_mul hKs1_pos.ne' hM₁_pos.ne'
  have hcancel₁ : user1RnConst h₁ (P₂ - δ) P₁ * (M₁ : ℝ) *
      (user1ConfusionConst h₁ (P₂ - δ) P₁ /
        (user1RnConst h₁ (P₂ - δ) P₁ * (M₁ : ℝ) * Real.sqrt n₁)) =
      user1ConfusionConst h₁ (P₂ - δ) P₁ / Real.sqrt n₁ := by
    field_simp [hK₁_pos.ne', hM₁_pos.ne']
  have hcancels1 : sic1RnConst h₂ (P₂ - δ) P₁ * (M₁ : ℝ) *
      (sic1ConfusionConst h₂ (P₂ - δ) P₁ /
        (sic1RnConst h₂ (P₂ - δ) P₁ * (M₁ : ℝ) * Real.sqrt n₂)) =
      sic1ConfusionConst h₂ (P₂ - δ) P₁ / Real.sqrt n₂ := by
    field_simp [hKs1_pos.ne', hM₁_pos.ne']
  have hcancels2 : (M₂ : ℝ) * (sic2ConfusionConst h₂ (P₂ - δ) / ((M₂ : ℝ) * Real.sqrt n₂)) =
      sic2ConfusionConst h₂ (P₂ - δ) / Real.sqrt n₂ := by
    field_simp [hM₂_pos.ne']
  rw [hlog₁, hlogs1, hcancel₁, hcancels1, hcancels2]
  simp only [sub_add_eq_sub_sub, add_div]
  ring

/-- Global mean-value shift inequality for the standard Gaussian upper tail function:
`gaussianQ (x - δ) ≤ gaussianQ x + δ / √(2π)` for all `x : ℝ` and `0 ≤ δ`. -/
theorem gaussianQ_sub_le (x : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    gaussianQ (x - δ) ≤ gaussianQ x + δ / Real.sqrt (2 * Real.pi) := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · simp
  have hlt : x - δ < x := sub_lt_self x hδ_pos
  rcases exists_hasDerivAt_eq_slope gaussianQ (fun t ↦ -gaussianPDFReal 0 1 t) hlt
      continuous_gaussianQ.continuousOn (fun t _ ↦ hasDerivAt_gaussianQ t) with
    ⟨c, _, hslope⟩
  have hdiff : gaussianQ (x - δ) - gaussianQ x = δ * gaussianPDFReal 0 1 c := by
    have hsub_ne : x - (x - δ) ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have heq := (div_eq_iff hsub_ne).mp hslope.symm
    calc gaussianQ (x - δ) - gaussianQ x
        = -(gaussianQ x - gaussianQ (x - δ)) := by ring
      _ = -(-gaussianPDFReal 0 1 c * (x - (x - δ))) := by rw [heq]
      _ = δ * gaussianPDFReal 0 1 c := by ring
  have hpdf : gaussianPDFReal 0 1 c ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hexp : Real.exp (-c ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg c))
        zero_le_two)
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c ^ 2 / 2)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _
  calc gaussianQ (x - δ) = gaussianQ x + (gaussianQ (x - δ) - gaussianQ x) := by ring
    _ = gaussianQ x + δ * gaussianPDFReal 0 1 c := by rw [hdiff]
    _ ≤ gaussianQ x + δ * (Real.sqrt (2 * Real.pi))⁻¹ := by gcongr
    _ = gaussianQ x + δ / Real.sqrt (2 * Real.pi) := by rw [div_eq_mul_inv]

/-- Exact quadratic equivalence (`\eqref{eq:n_ed_quadratic}` vs. `\eqref{eq:ed_symbols}`):
for any `0 < m`, `0 ≤ c`, and arbitrary `b : ℝ`,
`m ^ 2 - b * m - c ≥ 0 ↔ m ≥ b / 2 + √(b ^ 2 / 4 + c)`. -/
theorem ed_symbols_iff_quadratic {m b c : ℝ} (hm : 0 < m) (hc : 0 ≤ c) :
    m ^ 2 - b * m - c ≥ 0 ↔ m ≥ b / 2 + Real.sqrt (b ^ 2 / 4 + c) := by
  let r : ℝ := Real.sqrt (b ^ 2 / 4 + c)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have habs_le : |b / 2| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hneg_le : b / 2 - r ≤ 0 := by
    have := (abs_le.mp habs_le).2
    linarith
  have hpos_fac : 0 < m - (b / 2 - r) := by linarith
  have hfac : m ^ 2 - b * m - c = (m - (b / 2 + r)) * (m - (b / 2 - r)) := by
    have hsq : r ^ 2 = b ^ 2 / 4 + c := Real.sq_sqrt (by positivity)
    calc m ^ 2 - b * m - c
        = (m - b / 2) ^ 2 - (b ^ 2 / 4 + c) := by ring
      _ = (m - b / 2) ^ 2 - r ^ 2 := by rw [hsq]
      _ = (m - (b / 2 + r)) * (m - (b / 2 - r)) := by ring
  rw [ge_iff_le, ge_iff_le, hfac, ← sub_nonneg (a := m)]
  constructor
  · intro hmul
    exact nonneg_of_mul_nonneg_left hmul hpos_fac
  · intro hsub
    exact mul_nonneg hsub hpos_fac.le

/-! ### Theorem 2 (`theorem:ed_symbols`): Composite-shell early decoding inner bound -/

private lemma ed_symbols_implies_sic1_q_le {n₂ M₁ : ℕ} (hn₂ : 1 ≤ n₂) (hM₁ : 1 ≤ M₁)
    {g₂ P₁ ε_sic1 : ℝ} (hg₂ : 0 < g₂) (hP₁ : 0 < P₁) (hεs0 : 0 < ε_sic1) (hεs1 : ε_sic1 < 1)
    (hed : (Real.sqrt (shellDisp (g₂ * P₁)) * gaussianQInv ε_sic1 /
        (2 * gaussianCap (g₂ * P₁)) +
      Real.sqrt (shellDisp (g₂ * P₁) * gaussianQInv ε_sic1 ^ 2 /
        (4 * gaussianCap (g₂ * P₁) ^ 2) +
        Real.logb 2 M₁ / gaussianCap (g₂ * P₁))) ^ 2 ≤ (n₂ : ℝ)) :
    gaussianQ (((n₂ : ℝ) * gaussianCap (g₂ * P₁) - Real.logb 2 M₁) /
      Real.sqrt ((n₂ : ℝ) * shellDisp (g₂ * P₁))) ≤ ε_sic1 := by
  have hn₂_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  have hm_pos : 0 < Real.sqrt n₂ := Real.sqrt_pos.mpr hn₂_pos
  have hC : 0 < gaussianCap (g₂ * P₁) := gaussianCap_pos (mul_pos hg₂ hP₁)
  have hV : 0 < shellDisp (g₂ * P₁) := shellDisp_pos (mul_pos hg₂ hP₁)
  let b : ℝ := Real.sqrt (shellDisp (g₂ * P₁)) * gaussianQInv ε_sic1 / gaussianCap (g₂ * P₁)
  let c : ℝ := Real.logb 2 M₁ / gaussianCap (g₂ * P₁)
  have hc_nn : 0 ≤ c :=
    div_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast hM₁)) hC.le
  have hr_eq : b ^ 2 / 4 + c =
      shellDisp (g₂ * P₁) * gaussianQInv ε_sic1 ^ 2 / (4 * gaussianCap (g₂ * P₁) ^ 2) +
        Real.logb 2 M₁ / gaussianCap (g₂ * P₁) := by
    dsimp only [b, c]
    rw [div_pow, mul_pow, Real.sq_sqrt hV.le]
    field_simp [hC.ne']
  have hb2_eq : b / 2 =
      Real.sqrt (shellDisp (g₂ * P₁)) * gaussianQInv ε_sic1 / (2 * gaussianCap (g₂ * P₁)) := by
    dsimp only [b]; ring
  have hroot_nn : 0 ≤ b / 2 + Real.sqrt (b ^ 2 / 4 + c) := by
    have habs : |b / 2| ≤ Real.sqrt (b ^ 2 / 4 + c) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith [(abs_le.mp habs).1]
  have hm_ge : Real.sqrt n₂ ≥ b / 2 + Real.sqrt (b ^ 2 / 4 + c) := by
    have hed' : (b / 2 + Real.sqrt (b ^ 2 / 4 + c)) ^ 2 ≤ (n₂ : ℝ) := by
      simpa only [hb2_eq, hr_eq] using hed
    rw [← Real.sqrt_sq hroot_nn]
    exact Real.sqrt_le_sqrt hed'
  have hquad := (ed_symbols_iff_quadratic hm_pos hc_nn).mpr hm_ge
  rw [Real.sq_sqrt hn₂_pos.le] at hquad
  have hqinv : gaussianQInv ε_sic1 ≤
      ((n₂ : ℝ) * gaussianCap (g₂ * P₁) - Real.logb 2 M₁) /
        Real.sqrt ((n₂ : ℝ) * shellDisp (g₂ * P₁)) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hn₂_pos hV)), Real.sqrt_mul hn₂_pos.le]
    have hmul := mul_le_mul_of_nonneg_left hquad hC.le
    dsimp only [b, c] at hmul
    field_simp [hC.ne'] at hmul ⊢
    linarith
  exact (gaussianQ_le_iff_gaussianQInv_le hεs0 hεs1 _).mpr hqinv

private lemma ed_user1_error_le {n₁ n₂ M₁ : ℕ} (hn₂ : 1 ≤ n₂) (hn : n₂ ≤ n₁)
    {h₁ P₁ P_bar ε₁ L₁ C₀ : ℝ} (hh₁ : 0 < h₁) (hP₁ : 0 < P₁) (hP_bar : 0 < P_bar)
    (hε₁ : 0 < ε₁) (hε₁_lt1 : ε₁ < 1) (hL₁_pos : 0 < L₁)
    (hLip₁ : ∀ x ∈ Set.Icc (ε₁ / 2) ε₁, ∀ y ∈ Set.Icc (ε₁ / 2) ε₁,
      |gaussianQInv x - gaussianQInv y| ≤ L₁ * |x - y|)
    (hC₀ : L₁ * (user1OutageConst h₁ P_bar P₁ + user1ConfusionConst h₁ P_bar P₁ +
        Real.logb 2 (user1RnConst h₁ P_bar P₁) /
          Real.sqrt (2 * Real.pi * shellDisp (user1EffGain h₁ P_bar * P₁))) *
      Real.sqrt (shellDisp (h₁ * P₁)) ≤ C₀)
    (hE₁_sqrt : (user1OutageConst h₁ P_bar P₁ + user1ConfusionConst h₁ P_bar P₁ +
        Real.logb 2 (user1RnConst h₁ P_bar P₁) /
          Real.sqrt (2 * Real.pi * shellDisp (user1EffGain h₁ P_bar * P₁))) /
      Real.sqrt n₁ ≤ ε₁ / 2)
    (hR₁ : Real.logb 2 M₁ ≤ ((n₂ : ℝ) * gaussianCap (user1EffGain h₁ P_bar * P₁) +
        ((n₁ - n₂ : ℕ) : ℝ) * gaussianCap (h₁ * P₁)) -
      Real.sqrt ((n₂ : ℝ) * shellDisp (user1EffGain h₁ P_bar * P₁) +
        ((n₁ - n₂ : ℕ) : ℝ) * shellDisp (h₁ * P₁)) * gaussianQInv ε₁ - C₀) :
    gaussianQ ((((n₂ : ℝ) * gaussianCap (user1EffGain h₁ P_bar * P₁) +
          ((n₁ - n₂ : ℕ) : ℝ) * gaussianCap (h₁ * P₁)) -
        Real.logb 2 (user1RnConst h₁ P_bar P₁) - Real.logb 2 M₁) /
      Real.sqrt ((n₂ : ℝ) * shellDisp (user1EffGain h₁ P_bar * P₁) +
        ((n₁ - n₂ : ℕ) : ℝ) * shellDisp (h₁ * P₁))) +
      (user1OutageConst h₁ P_bar P₁ + user1ConfusionConst h₁ P_bar P₁) / Real.sqrt n₁ ≤ ε₁ := by
  let g₁ := user1EffGain h₁ P_bar
  let K₁ := user1RnConst h₁ P_bar P₁
  let μ₁ : ℝ := (n₂ : ℝ) * gaussianCap (g₁ * P₁) + ((n₁ - n₂ : ℕ) : ℝ) * gaussianCap (h₁ * P₁)
  let V₁ : ℝ := (n₂ : ℝ) * shellDisp (g₁ * P₁) + ((n₁ - n₂ : ℕ) : ℝ) * shellDisp (h₁ * P₁)
  have hn₁ : 1 ≤ n₁ := hn₂.trans hn
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hg₁_pos : 0 < g₁ := by dsimp only [g₁]; rw [user1EffGain_def]; positivity
  have hVg₁_pos : 0 < shellDisp (g₁ * P₁) := shellDisp_pos (mul_pos hg₁_pos hP₁)
  have hK₁ : 1 ≤ K₁ := one_le_user1RnConst hh₁.le hP_bar.le hP₁.le
  let E₁ : ℝ := user1OutageConst h₁ P_bar P₁ + user1ConfusionConst h₁ P_bar P₁ +
    Real.logb 2 K₁ / Real.sqrt (2 * Real.pi * shellDisp (g₁ * P₁))
  have hE₁_nn : 0 ≤ E₁ := by
    have := user1OutageConst_nonneg hh₁.le hP_bar.le hP₁.le
    have := user1ConfusionConst_nonneg hh₁.le hP_bar.le hP₁.le
    have := Real.logb_nonneg one_lt_two hK₁
    dsimp only [E₁]; positivity
  have hg₁_le_h₁ : g₁ ≤ h₁ := by
    dsimp only [g₁]; rw [user1EffGain_def]
    exact div_le_self hh₁.le (by have := mul_nonneg hh₁.le hP_bar.le; linarith)
  have hV_mono : shellDisp (g₁ * P₁) ≤ shellDisp (h₁ * P₁) :=
    monotoneOn_shellDisp (mul_pos hg₁_pos hP₁).le (mul_pos hh₁ hP₁).le (by gcongr)
  have hadd_n : (n₁ : ℝ) = (n₂ : ℝ) + ((n₁ - n₂ : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_sub_cancel' hn).symm
  have hV₁_ge : (n₁ : ℝ) * shellDisp (g₁ * P₁) ≤ V₁ := by
    calc (n₁ : ℝ) * shellDisp (g₁ * P₁)
        = (n₂ : ℝ) * shellDisp (g₁ * P₁) + ((n₁ - n₂ : ℕ) : ℝ) * shellDisp (g₁ * P₁) := by
          rw [hadd_n, add_mul]
      _ ≤ (n₂ : ℝ) * shellDisp (g₁ * P₁) + ((n₁ - n₂ : ℕ) : ℝ) * shellDisp (h₁ * P₁) := by
          gcongr
  have hV₁_le : V₁ ≤ (n₁ : ℝ) * shellDisp (h₁ * P₁) := by
    calc V₁ = (n₂ : ℝ) * shellDisp (g₁ * P₁) + ((n₁ - n₂ : ℕ) : ℝ) * shellDisp (h₁ * P₁) := rfl
      _ ≤ (n₂ : ℝ) * shellDisp (h₁ * P₁) + ((n₁ - n₂ : ℕ) : ℝ) * shellDisp (h₁ * P₁) := by
          gcongr
      _ = (n₁ : ℝ) * shellDisp (h₁ * P₁) := by rw [← add_mul, ← hadd_n]
  have hV₁_pos : 0 < V₁ := (mul_pos hn₁_pos hVg₁_pos).trans_le hV₁_ge
  have hshift₁ : gaussianQ ((μ₁ - Real.logb 2 K₁ - Real.logb 2 M₁) / Real.sqrt V₁) ≤
      gaussianQ ((μ₁ - Real.logb 2 M₁) / Real.sqrt V₁) +
        (Real.logb 2 K₁ / Real.sqrt (2 * Real.pi * shellDisp (g₁ * P₁))) / Real.sqrt n₁ := by
    have hrew : (μ₁ - Real.logb 2 K₁ - Real.logb 2 M₁) / Real.sqrt V₁ =
        (μ₁ - Real.logb 2 M₁) / Real.sqrt V₁ - Real.logb 2 K₁ / Real.sqrt V₁ := by ring
    have hlogK₁ : 0 ≤ Real.logb 2 K₁ := Real.logb_nonneg one_lt_two hK₁
    have hdelta_le : Real.logb 2 K₁ / Real.sqrt V₁ ≤
        Real.logb 2 K₁ / (Real.sqrt n₁ * Real.sqrt (shellDisp (g₁ * P₁))) := by
      refine div_le_div_of_nonneg_left hlogK₁ (by positivity) ?_
      rw [← Real.sqrt_mul hn₁_pos.le]
      exact Real.sqrt_le_sqrt hV₁_ge
    have hMVT := gaussianQ_sub_le ((μ₁ - Real.logb 2 M₁) / Real.sqrt V₁)
      (div_nonneg hlogK₁ (Real.sqrt_nonneg V₁))
    rw [hrew]
    calc gaussianQ ((μ₁ - Real.logb 2 M₁) / Real.sqrt V₁ - Real.logb 2 K₁ / Real.sqrt V₁)
        ≤ gaussianQ ((μ₁ - Real.logb 2 M₁) / Real.sqrt V₁) +
            (Real.logb 2 K₁ / Real.sqrt V₁) / Real.sqrt (2 * Real.pi) := hMVT
      _ ≤ gaussianQ ((μ₁ - Real.logb 2 M₁) / Real.sqrt V₁) +
            (Real.logb 2 K₁ / (Real.sqrt n₁ * Real.sqrt (shellDisp (g₁ * P₁)))) /
              Real.sqrt (2 * Real.pi) := by gcongr
      _ = _ := by rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]; ring
  let ε₁' : ℝ := ε₁ - E₁ / Real.sqrt n₁
  have hε₁'_mem : ε₁' ∈ Set.Icc (ε₁ / 2) ε₁ :=
    ⟨by dsimp only [ε₁']; linarith [show E₁ / Real.sqrt n₁ ≤ ε₁ / 2 from hE₁_sqrt],
      by dsimp only [ε₁']; linarith [div_nonneg hE₁_nn (Real.sqrt_nonneg n₁)]⟩
  have hε₁'_pos : 0 < ε₁' := (by positivity : 0 < ε₁ / 2).trans_le hε₁'_mem.1
  have hε₁'_lt1 : ε₁' < 1 := hε₁'_mem.2.trans_lt hε₁_lt1
  have hqinv₁ : gaussianQInv ε₁' ≤ gaussianQInv ε₁ + L₁ * (E₁ / Real.sqrt n₁) := by
    have hlip := hLip₁ ε₁' hε₁'_mem ε₁ ⟨by linarith, le_rfl⟩
    have habs : |ε₁' - ε₁| = E₁ / Real.sqrt n₁ := by
      have : ε₁' - ε₁ = -(E₁ / Real.sqrt n₁) := by dsimp only [ε₁']; ring
      rw [this, abs_neg, abs_of_nonneg (div_nonneg hE₁_nn (Real.sqrt_nonneg n₁))]
    rw [habs] at hlip
    linarith [(abs_sub_le_iff.mp hlip).1]
  have harg₁ : gaussianQInv ε₁' ≤ (μ₁ - Real.logb 2 M₁) / Real.sqrt V₁ := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hV₁_pos)]
    have hV_sqrt_le : Real.sqrt V₁ ≤ Real.sqrt n₁ * Real.sqrt (shellDisp (h₁ * P₁)) := by
      rw [← Real.sqrt_mul hn₁_pos.le]
      exact Real.sqrt_le_sqrt hV₁_le
    have hC₀_le : L₁ * (E₁ / Real.sqrt n₁) * Real.sqrt V₁ ≤ C₀ := by
      calc L₁ * (E₁ / Real.sqrt n₁) * Real.sqrt V₁
          ≤ L₁ * (E₁ / Real.sqrt n₁) * (Real.sqrt n₁ * Real.sqrt (shellDisp (h₁ * P₁))) :=
            mul_le_mul_of_nonneg_left hV_sqrt_le (by positivity)
        _ = L₁ * E₁ * Real.sqrt (shellDisp (h₁ * P₁)) := by
            field_simp [(Real.sqrt_pos.mpr hn₁_pos).ne']
        _ ≤ C₀ := hC₀
    have hmul := mul_le_mul_of_nonneg_right hqinv₁ (Real.sqrt_nonneg V₁)
    have hcomm : (gaussianQInv ε₁ + L₁ * (E₁ / Real.sqrt n₁)) * Real.sqrt V₁ =
        Real.sqrt V₁ * gaussianQInv ε₁ + L₁ * (E₁ / Real.sqrt n₁) * Real.sqrt V₁ := by ring
    have hR₁' : Real.logb 2 M₁ ≤ μ₁ - Real.sqrt V₁ * gaussianQInv ε₁ - C₀ := hR₁
    linarith
  have hQ₁_le : gaussianQ ((μ₁ - Real.logb 2 M₁) / Real.sqrt V₁) ≤ ε₁' :=
    (gaussianQ_le_iff_gaussianQInv_le hε₁'_pos hε₁'_lt1 _).mpr harg₁
  have hsplit : E₁ / Real.sqrt n₁ =
      (user1OutageConst h₁ P_bar P₁ + user1ConfusionConst h₁ P_bar P₁) / Real.sqrt n₁ +
        (Real.logb 2 K₁ / Real.sqrt (2 * Real.pi * shellDisp (g₁ * P₁))) / Real.sqrt n₁ := by
    dsimp only [E₁]; ring
  dsimp only [ε₁'] at hQ₁_le
  linarith

private lemma ed_sic2_error_le {n₂ M₂ : ℕ} (hn₂ : 1 ≤ n₂)
    {h₂ P₁ P₂ δ ε_sic2 L₂ C₀ : ℝ} (hh₂ : 0 < h₂) (hP₁ : 0 < P₁) (hδ₀ : 0 < δ) (hδ₂ : δ < P₂)
    (hεs2 : 0 < ε_sic2) (hεs2_lt1 : ε_sic2 < 1) (hL₂_pos : 0 < L₂)
    (hLip₂ : ∀ x ∈ Set.Icc (ε_sic2 / 2) ε_sic2, ∀ y ∈ Set.Icc (ε_sic2 / 2) ε_sic2,
      |gaussianQInv x - gaussianQInv y| ≤ L₂ * |x - y|)
    (hC₀ : L₂ * ((sic1OutageConst h₂ (P₂ - δ) P₁ + sic1ConfusionConst h₂ (P₂ - δ) P₁ +
          Real.logb 2 (sic1RnConst h₂ (P₂ - δ) P₁) /
            Real.sqrt (2 * Real.pi * shellDisp (sic1EffGain h₂ (P₂ - δ) * P₁))) +
        (sic2OutageConst h₂ (P₂ - δ) + sic2ConfusionConst h₂ (P₂ - δ)) +
        2 * (P₂ - δ) ^ 2 / δ ^ 2) *
      Real.sqrt (iidGaussianDisp (h₂ * (P₂ - δ))) ≤ C₀)
    (hE₂_sqrt : ((sic1OutageConst h₂ (P₂ - δ) P₁ + sic1ConfusionConst h₂ (P₂ - δ) P₁ +
          Real.logb 2 (sic1RnConst h₂ (P₂ - δ) P₁) /
            Real.sqrt (2 * Real.pi * shellDisp (sic1EffGain h₂ (P₂ - δ) * P₁))) +
        (sic2OutageConst h₂ (P₂ - δ) + sic2ConfusionConst h₂ (P₂ - δ)) +
        2 * (P₂ - δ) ^ 2 / δ ^ 2) / Real.sqrt n₂ ≤ ε_sic2 / 2)
    (hR₂ : Real.logb 2 M₂ ≤ (n₂ : ℝ) * gaussianCap (h₂ * (P₂ - δ)) -
      Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (h₂ * (P₂ - δ))) * gaussianQInv ε_sic2 - C₀) :
    ((Real.logb 2 (sic1RnConst h₂ (P₂ - δ) P₁) /
          Real.sqrt (2 * Real.pi * shellDisp (sic1EffGain h₂ (P₂ - δ) * P₁))) / Real.sqrt n₂ +
        (sic1OutageConst h₂ (P₂ - δ) P₁ + sic1ConfusionConst h₂ (P₂ - δ) P₁) / Real.sqrt n₂) +
      (gaussianQ (((n₂ : ℝ) * gaussianCap (h₂ * (P₂ - δ)) - Real.logb 2 M₂) /
          Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (h₂ * (P₂ - δ)))) +
        (sic2OutageConst h₂ (P₂ - δ) + sic2ConfusionConst h₂ (P₂ - δ)) / Real.sqrt n₂) +
      2 * (P₂ - δ) ^ 2 / ((n₂ : ℝ) * δ ^ 2) ≤ ε_sic2 := by
  let P_bar : ℝ := P₂ - δ
  let g₂ := sic1EffGain h₂ P_bar
  let K_s1 := sic1RnConst h₂ P_bar P₁
  have hn₂_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  have hP_bar : 0 < P_bar := sub_pos.mpr hδ₂
  have hg₂_pos : 0 < g₂ := by dsimp only [g₂]; rw [sic1EffGain_def]; positivity
  have hVh₂_pos : 0 < iidGaussianDisp (h₂ * P_bar) := iidGaussianDisp_pos (mul_pos hh₂ hP_bar)
  have hKs1 : 1 ≤ K_s1 := one_le_sic1RnConst hh₂.le hP_bar.le hP₁.le
  let E_s1 : ℝ := sic1OutageConst h₂ P_bar P₁ + sic1ConfusionConst h₂ P_bar P₁ +
    Real.logb 2 K_s1 / Real.sqrt (2 * Real.pi * shellDisp (g₂ * P₁))
  let E_s2 : ℝ := sic2OutageConst h₂ P_bar + sic2ConfusionConst h₂ P_bar
  let E₂ : ℝ := E_s1 + E_s2 + 2 * P_bar ^ 2 / δ ^ 2
  have hEs1_nn : 0 ≤ E_s1 := by
    have := sic1OutageConst_nonneg hh₂.le hP_bar.le hP₁.le
    have := sic1ConfusionConst_nonneg hh₂.le hP_bar.le hP₁.le
    have := Real.logb_nonneg one_lt_two hKs1
    dsimp only [E_s1]; positivity
  have hEs2_nn : 0 ≤ E_s2 := by
    have := sic2OutageConst_nonneg hh₂.le hP_bar.le
    have := sic2ConfusionConst_nonneg hh₂.le hP_bar.le
    dsimp only [E_s2]; positivity
  have hE₂_nn : 0 ≤ E₂ := by dsimp only [E₂]; positivity
  let ε₂' : ℝ := ε_sic2 - E₂ / Real.sqrt n₂
  have hε₂'_mem : ε₂' ∈ Set.Icc (ε_sic2 / 2) ε_sic2 :=
    ⟨by dsimp only [ε₂']; linarith [show E₂ / Real.sqrt n₂ ≤ ε_sic2 / 2 from hE₂_sqrt],
      by dsimp only [ε₂']; linarith [div_nonneg hE₂_nn (Real.sqrt_nonneg n₂)]⟩
  have hε₂'_pos : 0 < ε₂' := (by positivity : 0 < ε_sic2 / 2).trans_le hε₂'_mem.1
  have hε₂'_lt1 : ε₂' < 1 := hε₂'_mem.2.trans_lt hεs2_lt1
  have hqinv₂ : gaussianQInv ε₂' ≤ gaussianQInv ε_sic2 + L₂ * (E₂ / Real.sqrt n₂) := by
    have hlip := hLip₂ ε₂' hε₂'_mem ε_sic2 ⟨by linarith, le_rfl⟩
    have habs : |ε₂' - ε_sic2| = E₂ / Real.sqrt n₂ := by
      have : ε₂' - ε_sic2 = -(E₂ / Real.sqrt n₂) := by dsimp only [ε₂']; ring
      rw [this, abs_neg, abs_of_nonneg (div_nonneg hE₂_nn (Real.sqrt_nonneg n₂))]
    rw [habs] at hlip
    linarith [(abs_sub_le_iff.mp hlip).1]
  have harg₂ : gaussianQInv ε₂' ≤
      ((n₂ : ℝ) * gaussianCap (h₂ * P_bar) - Real.logb 2 M₂) /
        Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (h₂ * P_bar)) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hn₂_pos hVh₂_pos))]
    have hC₀_le : L₂ * (E₂ / Real.sqrt n₂) *
        Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (h₂ * P_bar)) ≤ C₀ := by
      calc L₂ * (E₂ / Real.sqrt n₂) * Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (h₂ * P_bar))
          = L₂ * (E₂ / Real.sqrt n₂) *
              (Real.sqrt n₂ * Real.sqrt (iidGaussianDisp (h₂ * P_bar))) := by
            rw [Real.sqrt_mul hn₂_pos.le]
        _ = L₂ * E₂ * Real.sqrt (iidGaussianDisp (h₂ * P_bar)) := by
            field_simp [(Real.sqrt_pos.mpr hn₂_pos).ne']
        _ ≤ C₀ := hC₀
    have hmul := mul_le_mul_of_nonneg_right hqinv₂
      (Real.sqrt_nonneg ((n₂ : ℝ) * iidGaussianDisp (h₂ * P_bar)))
    have hcomm : (gaussianQInv ε_sic2 + L₂ * (E₂ / Real.sqrt n₂)) *
          Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (h₂ * P_bar)) =
        Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (h₂ * P_bar)) * gaussianQInv ε_sic2 +
          L₂ * (E₂ / Real.sqrt n₂) * Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (h₂ * P_bar)) := by
      ring
    linarith
  have hQ_s2_le : gaussianQ (((n₂ : ℝ) * gaussianCap (h₂ * P_bar) - Real.logb 2 M₂) /
      Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (h₂ * P_bar))) ≤ ε₂' :=
    (gaussianQ_le_iff_gaussianQInv_le hε₂'_pos hε₂'_lt1 _).mpr harg₂
  have hpow_viol : 2 * P_bar ^ 2 / ((n₂ : ℝ) * δ ^ 2) ≤
      (2 * P_bar ^ 2 / δ ^ 2) / Real.sqrt n₂ := by
    have hsqrt_le : Real.sqrt n₂ ≤ n₂ := by
      calc Real.sqrt n₂ ≤ Real.sqrt n₂ * Real.sqrt n₂ :=
            le_mul_of_one_le_right (Real.sqrt_nonneg _)
              (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn₂))
        _ = n₂ := Real.mul_self_sqrt hn₂_pos.le
    rw [show 2 * P_bar ^ 2 / ((n₂ : ℝ) * δ ^ 2) = (2 * P_bar ^ 2 / δ ^ 2) / n₂ by ring]
    exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hn₂_pos) hsqrt_le
  have hE₂_split : E₂ / Real.sqrt n₂ =
      ((Real.logb 2 K_s1 / Real.sqrt (2 * Real.pi * shellDisp (g₂ * P₁))) / Real.sqrt n₂ +
        (sic1OutageConst h₂ P_bar P₁ + sic1ConfusionConst h₂ P_bar P₁) / Real.sqrt n₂) +
      (sic2OutageConst h₂ P_bar + sic2ConfusionConst h₂ P_bar) / Real.sqrt n₂ +
      (2 * P_bar ^ 2 / δ ^ 2) / Real.sqrt n₂ := by
    dsimp only [E₂, E_s1, E_s2]; ring
  dsimp only [ε₂'] at hQ_s2_le
  linarith

/-- **Theorem 2 (, general `(n₁, n₂)` form, `main.tex:240–255`)**:
for any channel gains `0 < h₁ ≤ h₂`, powers `0 < P₁, 0 < P₂`, power backoff `0 < δ < P₂`
(`P_bar := P₂ - δ`), error threshold `ε < 1`, and individual error allocation
`ε₁ + ε_sic1 + ε_sic2 ≤ ε` (`ε₁, ε_sic1, ε_sic2 > 0`), there exist constants `C₀ ≥ 0` and
`N₀ ≥ 1` depending only on `(h₁, h₂, P₁, P₂, δ, ε₁, ε_sic2)` such that for all `N₀ ≤ n₂ ≤ n₁`
and `1 ≤ M₁, 1 ≤ M₂` satisfying the early-decoding blocklength inequality `\eqref{eq:ed_symbols}`
and the second-order rate bounds (with `- C₀`), `(M₁, M₂)` belongs to
`AchievableMessageSizes (hbgbcSingleKernel h₁ h₂) n₁ n₂ hn (ipcSet n₁ n₂ hn P₁ P₂) ε`. -/
theorem earlyDecoding_composite_shell {h₁ h₂ P₁ P₂ δ ε ε₁ ε_sic1 ε_sic2 : ℝ}
    (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hδ₀ : 0 < δ) (hδ₂ : δ < P₂)
    (hε₁ : 0 < ε₁) (hεs1 : 0 < ε_sic1) (hεs2 : 0 < ε_sic2)
    (hε_alloc : ε₁ + ε_sic1 + ε_sic2 ≤ ε) (hε_lt : ε < 1) :
    let P_bar := P₂ - δ
    let g₁ := user1EffGain h₁ P_bar
    let g₂ := sic1EffGain h₂ P_bar
    ∃ (C₀ : ℝ) (N₀ : ℕ), 0 ≤ C₀ ∧ 1 ≤ N₀ ∧
      ∀ {n₁ n₂ M₁ M₂ : ℕ} (hn : n₂ ≤ n₁), N₀ ≤ n₂ → 1 ≤ M₁ → 1 ≤ M₂ →
        (Real.sqrt (shellDisp (g₂ * P₁)) * gaussianQInv ε_sic1 / (2 * gaussianCap (g₂ * P₁)) +
          Real.sqrt (shellDisp (g₂ * P₁) * gaussianQInv ε_sic1 ^ 2 /
            (4 * gaussianCap (g₂ * P₁) ^ 2) +
            Real.logb 2 M₁ / gaussianCap (g₂ * P₁))) ^ 2 ≤ (n₂ : ℝ) →
        let μ₁ := (n₂ : ℝ) * gaussianCap (g₁ * P₁) + ((n₁ - n₂ : ℕ) : ℝ) * gaussianCap (h₁ * P₁)
        let V₁ := (n₂ : ℝ) * shellDisp (g₁ * P₁) + ((n₁ - n₂ : ℕ) : ℝ) * shellDisp (h₁ * P₁)
        Real.logb 2 M₁ ≤ μ₁ - Real.sqrt V₁ * gaussianQInv ε₁ - C₀ →
        Real.logb 2 M₂ ≤ (n₂ : ℝ) * gaussianCap (h₂ * P_bar) -
          Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (h₂ * P_bar)) * gaussianQInv ε_sic2 - C₀ →
        (M₁, M₂) ∈ AchievableMessageSizes (hbgbcSingleKernel h₁ h₂) n₁ n₂ hn
          (ipcSet n₁ n₂ hn P₁ P₂) ε := by
  dsimp only
  have hh₂ : 0 < h₂ := hh₁.trans_le h12
  have hP_bar : 0 < P₂ - δ := sub_pos.mpr hδ₂
  have hε₁_lt1 : ε₁ < 1 := by linarith
  have hεs1_lt1 : ε_sic1 < 1 := by linarith
  have hεs2_lt1 : ε_sic2 < 1 := by linarith
  let P_bar : ℝ := P₂ - δ
  let g₁ := user1EffGain h₁ P_bar
  let g₂ := sic1EffGain h₂ P_bar
  have hg₁_pos : 0 < g₁ := by dsimp only [g₁]; rw [user1EffGain_def]; positivity
  have hg₂_pos : 0 < g₂ := by dsimp only [g₂]; rw [sic1EffGain_def]; positivity
  let K₁ := user1RnConst h₁ P_bar P₁
  let K_s1 := sic1RnConst h₂ P_bar P₁
  have hK₁ : 1 ≤ K₁ := one_le_user1RnConst hh₁.le hP_bar.le hP₁.le
  have hKs1 : 1 ≤ K_s1 := one_le_sic1RnConst hh₂.le hP_bar.le hP₁.le
  let E₁ : ℝ := user1OutageConst h₁ P_bar P₁ + user1ConfusionConst h₁ P_bar P₁ +
    Real.logb 2 K₁ / Real.sqrt (2 * Real.pi * shellDisp (g₁ * P₁))
  let E_s1 : ℝ := sic1OutageConst h₂ P_bar P₁ + sic1ConfusionConst h₂ P_bar P₁ +
    Real.logb 2 K_s1 / Real.sqrt (2 * Real.pi * shellDisp (g₂ * P₁))
  let E_s2 : ℝ := sic2OutageConst h₂ P_bar + sic2ConfusionConst h₂ P_bar
  let E₂ : ℝ := E_s1 + E_s2 + 2 * P_bar ^ 2 / δ ^ 2
  have hE₁_nn : 0 ≤ E₁ := by
    have := user1OutageConst_nonneg hh₁.le hP_bar.le hP₁.le
    have := user1ConfusionConst_nonneg hh₁.le hP_bar.le hP₁.le
    have := Real.logb_nonneg one_lt_two hK₁
    dsimp only [E₁]; positivity
  have hEs1_nn : 0 ≤ E_s1 := by
    have := sic1OutageConst_nonneg hh₂.le hP_bar.le hP₁.le
    have := sic1ConfusionConst_nonneg hh₂.le hP_bar.le hP₁.le
    have := Real.logb_nonneg one_lt_two hKs1
    dsimp only [E_s1]; positivity
  have hEs2_nn : 0 ≤ E_s2 := by
    have := sic2OutageConst_nonneg hh₂.le hP_bar.le
    have := sic2ConfusionConst_nonneg hh₂.le hP_bar.le
    dsimp only [E_s2]; positivity
  have hE₂_nn : 0 ≤ E₂ := by dsimp only [E₂]; positivity
  rcases exists_lipschitz_gaussianQInv (a := ε₁ / 2) (b := ε₁)
      (by positivity) (by linarith) hε₁_lt1 with ⟨L₁, hL₁_pos, hLip₁⟩
  rcases exists_lipschitz_gaussianQInv (a := ε_sic2 / 2) (b := ε_sic2)
      (by positivity) (by linarith) hεs2_lt1 with ⟨L₂, hL₂_pos, hLip₂⟩
  let C₀ : ℝ := max (L₁ * E₁ * Real.sqrt (shellDisp (h₁ * P₁)))
    (L₂ * E₂ * Real.sqrt (iidGaussianDisp (h₂ * P_bar)))
  have hC₀_nn : 0 ≤ C₀ := le_max_of_le_left (by positivity)
  let N₁ : ℕ := Nat.ceil ((2 * E₁ / ε₁) ^ 2) + 1
  let N₂ : ℕ := Nat.ceil ((2 * E₂ / ε_sic2) ^ 2) + 1
  let N₀ : ℕ := max 1 (max N₁ N₂)
  refine ⟨C₀, N₀, hC₀_nn, le_max_left _ _, ?_⟩
  intro n₁ n₂ M₁ M₂ hn hn₂_ge hM₁ hM₂ hed hR₁ hR₂
  have hn₂ : 1 ≤ n₂ := (le_max_left 1 _).trans hn₂_ge
  have hn₁ : 1 ≤ n₁ := hn₂.trans hn
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hn₂_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  have hE₁_sqrt : E₁ / Real.sqrt n₁ ≤ ε₁ / 2 := by
    have hn_gt : (2 * E₁ / ε₁) ^ 2 < n₁ := by
      have hceil : (2 * E₁ / ε₁) ^ 2 ≤ Nat.ceil ((2 * E₁ / ε₁) ^ 2) := Nat.le_ceil _
      have hle_n : Nat.ceil ((2 * E₁ / ε₁) ^ 2) + 1 ≤ n₁ :=
        ((le_max_left N₁ N₂).trans (le_max_right 1 _)).trans (hn₂_ge.trans hn)
      have hle_r : (Nat.ceil ((2 * E₁ / ε₁) ^ 2) : ℝ) + 1 ≤ n₁ := by exact_mod_cast hle_n
      linarith
    have hsqrt_gt : 2 * E₁ / ε₁ < Real.sqrt n₁ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * E₁ / ε₁)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hn_gt
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hn₁_pos)]
    have h1 := (div_lt_iff₀ hε₁).mp hsqrt_gt
    rw [mul_comm (Real.sqrt n₁)] at h1
    linarith
  have hE₂_sqrt : E₂ / Real.sqrt n₂ ≤ ε_sic2 / 2 := by
    have hn_gt : (2 * E₂ / ε_sic2) ^ 2 < n₂ := by
      have hceil : (2 * E₂ / ε_sic2) ^ 2 ≤ Nat.ceil ((2 * E₂ / ε_sic2) ^ 2) := Nat.le_ceil _
      have hle_n : Nat.ceil ((2 * E₂ / ε_sic2) ^ 2) + 1 ≤ n₂ :=
        ((le_max_right N₁ N₂).trans (le_max_right 1 _)).trans hn₂_ge
      have hle_r : (Nat.ceil ((2 * E₂ / ε_sic2) ^ 2) : ℝ) + 1 ≤ n₂ := by exact_mod_cast hle_n
      linarith
    have hsqrt_gt : 2 * E₂ / ε_sic2 < Real.sqrt n₂ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * E₂ / ε_sic2)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hn_gt
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hn₂_pos)]
    have h1 := (div_lt_iff₀ hεs2).mp hsqrt_gt
    rw [mul_comm (Real.sqrt n₂)] at h1
    linarith
  rcases earlyDecoding_dt_specialized hn₂ hn hM₁ hM₂ hh₁ hh₂ hP₁ hP₂ hδ₀ hδ₂ with
    ⟨code, hcode⟩
  rw [mem_achievableMessageSizes_iff]
  refine ⟨code, hcode.trans ?_⟩
  have hUser1_le := ed_user1_error_le hn₂ hn hh₁ hP₁ hP_bar hε₁ hε₁_lt1 hL₁_pos hLip₁
    (le_max_left _ _) hE₁_sqrt hR₁
  have hshift_s1 : gaussianQ (((n₂ : ℝ) * gaussianCap (g₂ * P₁) -
        Real.logb 2 K_s1 - Real.logb 2 M₁) /
        Real.sqrt ((n₂ : ℝ) * shellDisp (g₂ * P₁))) ≤
      gaussianQ (((n₂ : ℝ) * gaussianCap (g₂ * P₁) - Real.logb 2 M₁) /
        Real.sqrt ((n₂ : ℝ) * shellDisp (g₂ * P₁))) +
        (Real.logb 2 K_s1 / Real.sqrt (2 * Real.pi * shellDisp (g₂ * P₁))) / Real.sqrt n₂ := by
    have hrew : ((n₂ : ℝ) * gaussianCap (g₂ * P₁) - Real.logb 2 K_s1 - Real.logb 2 M₁) /
          Real.sqrt ((n₂ : ℝ) * shellDisp (g₂ * P₁)) =
        ((n₂ : ℝ) * gaussianCap (g₂ * P₁) - Real.logb 2 M₁) /
          Real.sqrt ((n₂ : ℝ) * shellDisp (g₂ * P₁)) -
          Real.logb 2 K_s1 / Real.sqrt ((n₂ : ℝ) * shellDisp (g₂ * P₁)) := by ring
    have hlogKs1 : 0 ≤ Real.logb 2 K_s1 := Real.logb_nonneg one_lt_two hKs1
    have hMVT := gaussianQ_sub_le (((n₂ : ℝ) * gaussianCap (g₂ * P₁) - Real.logb 2 M₁) /
      Real.sqrt ((n₂ : ℝ) * shellDisp (g₂ * P₁)))
      (div_nonneg hlogKs1 (Real.sqrt_nonneg ((n₂ : ℝ) * shellDisp (g₂ * P₁))))
    rw [hrew]
    refine hMVT.trans_eq ?_
    rw [Real.sqrt_mul hn₂_pos.le, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
    ring
  have hQ_s1_le := ed_symbols_implies_sic1_q_le hn₂ hM₁ hg₂_pos hP₁ hεs1 hεs1_lt1 hed
  have hSic2_le := ed_sic2_error_le hn₂ hh₂ hP₁ hδ₀ hδ₂ hεs2 hεs2_lt1 hL₂_pos hLip₂
    (le_max_right _ _) hE₂_sqrt hR₂
  dsimp only [P_bar, g₁, g₂, K₁, K_s1] at *
  linarith

/-- **Theorem 2 (, fixed-ratio `n₂ = p * n₁` form)**:
for `0 < h₁ ≤ h₂`, `0 < P₁, 0 < P₂`, `0 < δ < P₂` (`P_bar := P₂ - δ`), blocklength ratio
`p ∈ (0, 1]`, error threshold `ε < 1`, and `ε₁ + ε_sic1 + ε_sic2 ≤ ε` (`ε₁, ε_sic1, ε_sic2 > 0`),
there exist `C₀ ≥ 0` and `N₀ ≥ 1` such that for all sufficiently large `n₁ ≥ N₀` and `n₂ = p n₁`
and all `1 ≤ M₁, 1 ≤ M₂` satisfying `\eqref{eq:ed_symbols}` and the second-order rate bounds with
`C̄₁ = p C(g₁ P₁) + (1 - p) C(h₁ P₁)` and `V̄₁ = p V(g₁ P₁) + (1 - p) V(h₁ P₁)`, `(M₁, M₂)`
lies in `AchievableMessageSizes (hbgbcSingleKernel h₁ h₂) n₁ n₂ hn (ipcSet n₁ n₂ hn P₁ P₂) ε`. -/
theorem earlyDecoding_composite_shell_ratio {h₁ h₂ p P₁ P₂ δ ε ε₁ ε_sic1 ε_sic2 : ℝ}
    (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂) (hp₀ : 0 < p)
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hδ₀ : 0 < δ) (hδ₂ : δ < P₂)
    (hε₁ : 0 < ε₁) (hεs1 : 0 < ε_sic1) (hεs2 : 0 < ε_sic2)
    (hε_alloc : ε₁ + ε_sic1 + ε_sic2 ≤ ε) (hε_lt : ε < 1) :
    let P_bar := P₂ - δ
    let g₁ := user1EffGain h₁ P_bar
    let g₂ := sic1EffGain h₂ P_bar
    let C_bar1 := p * gaussianCap (g₁ * P₁) + (1 - p) * gaussianCap (h₁ * P₁)
    let V_bar1 := p * shellDisp (g₁ * P₁) + (1 - p) * shellDisp (h₁ * P₁)
    ∃ (C₀ : ℝ) (N₀ : ℕ), 0 ≤ C₀ ∧ 1 ≤ N₀ ∧
      ∀ {n₁ n₂ M₁ M₂ : ℕ} (hn : n₂ ≤ n₁), (n₂ : ℝ) = p * (n₁ : ℝ) → N₀ ≤ n₁ →
        1 ≤ M₁ → 1 ≤ M₂ →
        (Real.sqrt (shellDisp (g₂ * P₁)) * gaussianQInv ε_sic1 / (2 * gaussianCap (g₂ * P₁)) +
          Real.sqrt (shellDisp (g₂ * P₁) * gaussianQInv ε_sic1 ^ 2 /
            (4 * gaussianCap (g₂ * P₁) ^ 2) +
            Real.logb 2 M₁ / gaussianCap (g₂ * P₁))) ^ 2 ≤ (n₂ : ℝ) →
        Real.logb 2 M₁ ≤ (n₁ : ℝ) * C_bar1 -
          Real.sqrt ((n₁ : ℝ) * V_bar1) * gaussianQInv ε₁ - C₀ →
        Real.logb 2 M₂ ≤ (n₂ : ℝ) * gaussianCap (h₂ * P_bar) -
          Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (h₂ * P_bar)) * gaussianQInv ε_sic2 - C₀ →
        (M₁, M₂) ∈ AchievableMessageSizes (hbgbcSingleKernel h₁ h₂) n₁ n₂ hn
          (ipcSet n₁ n₂ hn P₁ P₂) ε := by
  dsimp only
  rcases earlyDecoding_composite_shell hh₁ h12 hP₁ hP₂ hδ₀ hδ₂ hε₁ hεs1 hεs2 hε_alloc hε_lt with
    ⟨C₀, N_inner, hC₀_nn, hN_ge, hinner⟩
  let N₀ : ℕ := max 1 (Nat.ceil ((N_inner : ℝ) / p) + 1)
  refine ⟨C₀, N₀, hC₀_nn, le_max_left _ _, ?_⟩
  intro n₁ n₂ M₁ M₂ hn hnp hn₁ hM₁ hM₂ hed hR₁ hR₂
  have hn₂_ge : N_inner ≤ n₂ := by
    have hnat : Nat.ceil ((N_inner : ℝ) / p) + 1 ≤ n₁ := (le_max_right _ _).trans hn₁
    have hr : (N_inner : ℝ) / p ≤ (n₁ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hnat)
    have hr' : (N_inner : ℝ) ≤ (n₂ : ℝ) := by
      rw [hnp]
      exact ((div_le_iff₀ hp₀).mp hr).trans_eq (mul_comm _ _)
    exact_mod_cast hr'
  have hdiff : ((n₁ - n₂ : ℕ) : ℝ) = (1 - p) * (n₁ : ℝ) := by
    rw [Nat.cast_sub hn, hnp]; ring
  have hμ₁ : (n₂ : ℝ) * gaussianCap (user1EffGain h₁ (P₂ - δ) * P₁) +
      ((n₁ - n₂ : ℕ) : ℝ) * gaussianCap (h₁ * P₁) =
      (n₁ : ℝ) * (p * gaussianCap (user1EffGain h₁ (P₂ - δ) * P₁) +
        (1 - p) * gaussianCap (h₁ * P₁)) := by
    rw [hnp, hdiff]; ring
  have hV₁ : (n₂ : ℝ) * shellDisp (user1EffGain h₁ (P₂ - δ) * P₁) +
      ((n₁ - n₂ : ℕ) : ℝ) * shellDisp (h₁ * P₁) =
      (n₁ : ℝ) * (p * shellDisp (user1EffGain h₁ (P₂ - δ) * P₁) +
        (1 - p) * shellDisp (h₁ * P₁)) := by
    rw [hnp, hdiff]; ring
  refine hinner hn hn₂_ge hM₁ hM₂ hed ?_ hR₂
  rwa [hμ₁, hV₁]

/-- Joint non-vacuity witness for Theorem 2 (`earlyDecoding_composite_shell_ratio`):
on the genuine HB-GBC `(h₁, h₂) = (1, 2)`, `(P₁, P₂) = (1, 2)`, `δ = 1` (`P_bar = 1`), `p = 1`,
`ε = 1 / 4`, `ε₁ = ε_sic1 = ε_sic2 = 1 / 12`, there exist arbitrarily large blocklengths
`n₁ = n₂` and non-trivial message sizes `2 ≤ M₁, 2 ≤ M₂` jointly satisfying every hypothesis of
`earlyDecoding_composite_shell_ratio` and hence lying in
`AchievableMessageSizes (hbgbcSingleKernel 1 2) n₁ n₂ hn (ipcSet n₁ n₂ hn 1 2) (1 / 4)`. -/
theorem earlyDecoding_nonvacuity_witness :
    let P_bar : ℝ := 2 - 1
    let g₁ := user1EffGain 1 P_bar
    let g₂ := sic1EffGain 2 P_bar
    let C_bar1 := (1 : ℝ) * gaussianCap (g₁ * 1) + (1 - 1) * gaussianCap (1 * 1)
    let V_bar1 := (1 : ℝ) * shellDisp (g₁ * 1) + (1 - 1) * shellDisp (1 * 1)
    ∃ (C₀ : ℝ) (N₀ : ℕ), 0 ≤ C₀ ∧ 1 ≤ N₀ ∧
      ∃ (n₁ n₂ M₁ M₂ : ℕ) (hn : n₂ ≤ n₁),
        (n₂ : ℝ) = (1 : ℝ) * (n₁ : ℝ) ∧ N₀ ≤ n₁ ∧ 2 ≤ M₁ ∧ 2 ≤ M₂ ∧
        (Real.sqrt (shellDisp (g₂ * 1)) * gaussianQInv (1 / 12) / (2 * gaussianCap (g₂ * 1)) +
          Real.sqrt (shellDisp (g₂ * 1) * gaussianQInv (1 / 12) ^ 2 /
            (4 * gaussianCap (g₂ * 1) ^ 2) +
            Real.logb 2 M₁ / gaussianCap (g₂ * 1))) ^ 2 ≤ (n₂ : ℝ) ∧
        Real.logb 2 M₁ ≤ (n₁ : ℝ) * C_bar1 -
          Real.sqrt ((n₁ : ℝ) * V_bar1) * gaussianQInv (1 / 12) - C₀ ∧
        Real.logb 2 M₂ ≤ (n₂ : ℝ) * gaussianCap (2 * P_bar) -
          Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (2 * P_bar)) * gaussianQInv (1 / 12) - C₀ ∧
        (M₁, M₂) ∈ AchievableMessageSizes (hbgbcSingleKernel 1 2) n₁ n₂ hn
          (ipcSet n₁ n₂ hn 1 2) (1 / 4) := by
  have hh₁ : (0 : ℝ) < 1 := one_pos
  have h12 : (1 : ℝ) ≤ 2 := one_le_two
  have hp₀ : (0 : ℝ) < 1 := one_pos
  have hP₁ : (0 : ℝ) < 1 := one_pos
  have hP₂ : (0 : ℝ) < 2 := two_pos
  have hδ₀ : (0 : ℝ) < 1 := one_pos
  have hδ₂ : (1 : ℝ) < 2 := one_lt_two
  have hε : (0 : ℝ) < 1 / 12 := by norm_num
  have halloc : (1 / 12 : ℝ) + 1 / 12 + 1 / 12 ≤ 1 / 4 := by norm_num
  have hlt : (1 / 4 : ℝ) < 1 := by norm_num
  rcases earlyDecoding_composite_shell_ratio hh₁ h12 hp₀ hP₁ hP₂ hδ₀ hδ₂
      hε hε hε halloc hlt with
    ⟨C₀, N₀, hC₀_nn, hN₀_ge, hmain⟩
  let g₁ := user1EffGain 1 (2 - 1)
  let g₂ := sic1EffGain 2 (2 - 1)
  have hg₁_val : g₁ = 1 / 2 := by dsimp only [g₁]; rw [user1EffGain_def]; norm_num
  have hg₂_val : g₂ = 2 / 3 := by dsimp only [g₂]; rw [sic1EffGain_def]; norm_num
  have hg₁_pos : 0 < g₁ := by rw [hg₁_val]; positivity
  have hg₂_pos : 0 < g₂ := by rw [hg₂_val]; positivity
  have hCg₁_pos : 0 < gaussianCap (g₁ * 1) := gaussianCap_pos (mul_pos hg₁_pos hP₁)
  have hCg₂_pos : 0 < gaussianCap (g₂ * 1) := gaussianCap_pos (mul_pos hg₂_pos hP₁)
  have hCh₂_pos : 0 < gaussianCap (2 * (2 - 1)) := gaussianCap_pos (by norm_num)
  have hCg₁_le_g₂ : gaussianCap (g₁ * 1) ≤ gaussianCap (g₂ * 1) :=
    monotoneOn_gaussianCap (mul_pos hg₁_pos hP₁).le (mul_pos hg₂_pos hP₁).le
      (by rw [hg₁_val, hg₂_val]; norm_num)
  let K_r : ℝ := max (Real.sqrt (shellDisp (g₁ * 1)) * gaussianQInv (1 / 12) + C₀ + 1)
    (Real.sqrt (iidGaussianDisp (2 * (2 - 1))) * gaussianQInv (1 / 12) + C₀ + 1)
  have hK_nn : 0 ≤ K_r := by
    have hq : 0 ≤ gaussianQInv (1 / 12) := (gaussianQInv_pos hε (by norm_num)).le
    exact le_max_of_le_left (by positivity)
  let A_ed : ℝ := Real.sqrt (shellDisp (g₂ * 1)) * gaussianQInv (1 / 12) /
    (2 * gaussianCap (g₂ * 1))
  let R₁_t : ℝ := (gaussianCap (g₁ * 1)) / 2
  have hR₁_t_pos : 0 < R₁_t := div_pos hCg₁_pos two_pos
  let S_ed : ℝ := 2 * (1 + A_ed + Real.sqrt (A_ed ^ 2 + 1 / gaussianCap (g₂ * 1))) + 1
  let n : ℕ := max N₀ (max (Nat.ceil ((2 * K_r / R₁_t) ^ 2) + 1)
    (max (Nat.ceil ((2 * K_r / gaussianCap (2 * (2 - 1))) ^ 2) + 1)
      (max (Nat.ceil (S_ed ^ 2) + 1) (Nat.ceil (2 / R₁_t) + 1))))
  have hn_ge_N0 : N₀ ≤ n := le_max_left _ _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hN₀_ge.trans hn_ge_N0)
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let M₁ : ℕ := 2
  let M₂ : ℕ := 2
  have hlog2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by simp
  have hK_le_R1 : K_r / Real.sqrt n ≤ R₁_t / 2 := by
    have hnat : Nat.ceil ((2 * K_r / R₁_t) ^ 2) + 1 ≤ n :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hgt : (2 * K_r / R₁_t) ^ 2 < (n : ℝ) := by
      have hc : (2 * K_r / R₁_t) ^ 2 ≤ Nat.ceil ((2 * K_r / R₁_t) ^ 2) := Nat.le_ceil _
      have hr : (Nat.ceil ((2 * K_r / R₁_t) ^ 2) : ℝ) + 1 ≤ n := by exact_mod_cast hnat
      linarith
    have hsq : 2 * K_r / R₁_t < Real.sqrt n := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * K_r / R₁_t)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
    rw [div_le_iff₀ hsqrt_n_pos]
    have h1 := (div_lt_iff₀ hR₁_t_pos).mp hsq
    rw [mul_comm (Real.sqrt n)] at h1
    linarith
  have hK_le_C2 : K_r / Real.sqrt n ≤ gaussianCap (2 * (2 - 1)) / 2 := by
    have hnat : Nat.ceil ((2 * K_r / gaussianCap (2 * (2 - 1))) ^ 2) + 1 ≤ n :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hgt : (2 * K_r / gaussianCap (2 * (2 - 1))) ^ 2 < (n : ℝ) := by
      have hc : (2 * K_r / gaussianCap (2 * (2 - 1))) ^ 2 ≤
          Nat.ceil ((2 * K_r / gaussianCap (2 * (2 - 1))) ^ 2) := Nat.le_ceil _
      have hr : (Nat.ceil ((2 * K_r / gaussianCap (2 * (2 - 1))) ^ 2) : ℝ) + 1 ≤ n := by
        exact_mod_cast hnat
      linarith
    have hsq : 2 * K_r / gaussianCap (2 * (2 - 1)) < Real.sqrt n := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * K_r / gaussianCap (2 * (2 - 1)))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
    have h1 : 2 * K_r < gaussianCap (2 * (2 - 1)) * Real.sqrt n := by
      simpa [mul_comm] using (div_lt_iff₀ hCh₂_pos).mp hsq
    calc K_r / Real.sqrt n
        ≤ (gaussianCap (2 * (2 - 1)) * Real.sqrt n / 2) / Real.sqrt n := by
          gcongr
          exact (le_div_iff₀ zero_lt_two).mpr (by linarith)
      _ = gaussianCap (2 * (2 - 1)) / 2 := by field_simp [hsqrt_n_pos.ne']
  have hR₁_ge_one : 1 ≤ (n : ℝ) * R₁_t := by
    have hnat : Nat.ceil (2 / R₁_t) + 1 ≤ n :=
      (le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hr : 2 / R₁_t ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hnat)
    have h2 : 2 ≤ (n : ℝ) * R₁_t := (div_le_iff₀ hR₁_t_pos).mp hr
    linarith
  have hC1_ge_one : 1 ≤ (n : ℝ) * gaussianCap (g₁ * 1) := by
    dsimp only [R₁_t] at hR₁_ge_one; linarith
  have hed_M1 : (Real.sqrt (shellDisp (g₂ * 1)) * gaussianQInv (1 / 12) /
      (2 * gaussianCap (g₂ * 1)) +
      Real.sqrt (shellDisp (g₂ * 1) * gaussianQInv (1 / 12) ^ 2 /
        (4 * gaussianCap (g₂ * 1) ^ 2) +
        Real.logb 2 (M₁ : ℝ) / gaussianCap (g₂ * 1))) ^ 2 ≤ (n : ℝ) := by
    have hS_nn : 0 ≤ S_ed := by
      have hq : 0 ≤ gaussianQInv (1 / 12) := (gaussianQInv_pos hε (by norm_num)).le
      have hA : 0 ≤ A_ed := by dsimp only [A_ed]; positivity
      dsimp only [S_ed]; positivity
    have hnat : Nat.ceil (S_ed ^ 2) + 1 ≤ n :=
      (le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hgt : S_ed ^ 2 < (n : ℝ) := by
      have hc : S_ed ^ 2 ≤ Nat.ceil (S_ed ^ 2) := Nat.le_ceil _
      have hr : (Nat.ceil (S_ed ^ 2) : ℝ) + 1 ≤ n := by exact_mod_cast hnat
      linarith
    have hS_le_sqrt : S_ed ≤ Real.sqrt n := by
      rw [← Real.sqrt_sq hS_nn]
      exact (Real.sqrt_lt_sqrt (sq_nonneg _) hgt).le
    have hA_sq : A_ed ^ 2 =
        shellDisp (g₂ * 1) * gaussianQInv (1 / 12) ^ 2 / (4 * gaussianCap (g₂ * 1) ^ 2) := by
      dsimp only [A_ed]
      rw [div_pow, mul_pow, Real.sq_sqrt (shellDisp_nonneg (mul_pos hg₂_pos hP₁).le)]
      ring
    have hsum_le : A_ed + Real.sqrt (A_ed ^ 2 + 1 / gaussianCap (g₂ * 1)) ≤ Real.sqrt n := by
      have hA_nn : 0 ≤ A_ed := by
        have hq : 0 ≤ gaussianQInv (1 / 12) := (gaussianQInv_pos hε (by norm_num)).le
        dsimp only [A_ed]; positivity
      have hr_nn : 0 ≤ Real.sqrt (A_ed ^ 2 + 1 / gaussianCap (g₂ * 1)) := Real.sqrt_nonneg _
      dsimp only [S_ed] at hS_le_sqrt
      linarith
    have hsum_nn : 0 ≤ A_ed + Real.sqrt (A_ed ^ 2 + 1 / gaussianCap (g₂ * 1)) := by
      have hq : 0 ≤ gaussianQInv (1 / 12) := (gaussianQInv_pos hε (by norm_num)).le
      have hA_nn : 0 ≤ A_ed := by dsimp only [A_ed]; positivity
      positivity
    calc (A_ed + Real.sqrt (shellDisp (g₂ * 1) * gaussianQInv (1 / 12) ^ 2 /
          (4 * gaussianCap (g₂ * 1) ^ 2) +
          Real.logb 2 (M₁ : ℝ) / gaussianCap (g₂ * 1))) ^ 2
        = (A_ed + Real.sqrt (A_ed ^ 2 + 1 / gaussianCap (g₂ * 1))) ^ 2 := by
          rw [hA_sq]; simp [M₁]
      _ ≤ (Real.sqrt n) ^ 2 := by nlinarith
      _ = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hR₁_M1 : Real.logb 2 (M₁ : ℝ) ≤
      (n : ℝ) * ((1 : ℝ) * gaussianCap (g₁ * 1) + (1 - 1) * gaussianCap (1 * 1)) -
        Real.sqrt ((n : ℝ) * ((1 : ℝ) * shellDisp (g₁ * 1) + (1 - 1) * shellDisp (1 * 1))) *
          gaussianQInv (1 / 12) - C₀ := by
    have hC1_eq : (1 : ℝ) * gaussianCap (g₁ * 1) + (1 - 1) * gaussianCap (1 * 1) =
        gaussianCap (g₁ * 1) := by ring
    have hV1_eq : (1 : ℝ) * shellDisp (g₁ * 1) + (1 - 1) * shellDisp (1 * 1) =
        shellDisp (g₁ * 1) := by ring
    have hK_ge : Real.sqrt (shellDisp (g₁ * 1)) * gaussianQInv (1 / 12) + C₀ ≤ K_r :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
    have hsqrt_eq : Real.sqrt ((n : ℝ) * shellDisp (g₁ * 1)) =
        Real.sqrt n * Real.sqrt (shellDisp (g₁ * 1)) := Real.sqrt_mul hn_pos.le _
    have hC₀_mul : C₀ ≤ Real.sqrt n * C₀ := by
      refine le_mul_of_one_le_left hC₀_nn ?_
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (hN₀_ge.trans hn_ge_N0))
    have hpen : Real.sqrt ((n : ℝ) * shellDisp (g₁ * 1)) * gaussianQInv (1 / 12) + C₀ ≤
        Real.sqrt n * K_r := by
      rw [hsqrt_eq, mul_assoc]
      calc Real.sqrt n * (Real.sqrt (shellDisp (g₁ * 1)) * gaussianQInv (1 / 12)) + C₀
          ≤ Real.sqrt n * (Real.sqrt (shellDisp (g₁ * 1)) * gaussianQInv (1 / 12)) +
              Real.sqrt n * C₀ := by gcongr
        _ = Real.sqrt n * (Real.sqrt (shellDisp (g₁ * 1)) * gaussianQInv (1 / 12) + C₀) := by
            ring
        _ ≤ Real.sqrt n * K_r := mul_le_mul_of_nonneg_left hK_ge (Real.sqrt_nonneg _)
    have hK_mul : Real.sqrt n * K_r ≤ (n : ℝ) * (R₁_t / 2) := by
      calc Real.sqrt n * K_r
          ≤ Real.sqrt n * (R₁_t / 2 * Real.sqrt n) :=
            mul_le_mul_of_nonneg_left ((div_le_iff₀ hsqrt_n_pos).mp hK_le_R1) (Real.sqrt_nonneg _)
        _ = (Real.sqrt n * Real.sqrt n) * (R₁_t / 2) := by ring
        _ = (n : ℝ) * (R₁_t / 2) := by rw [Real.mul_self_sqrt hn_pos.le]
    rw [hC1_eq, hV1_eq]
    dsimp only [M₁, R₁_t] at hlog2 hR₁_ge_one hK_mul ⊢
    rw [hlog2]
    linarith
  have hR₂_M2 : Real.logb 2 (M₂ : ℝ) ≤ (n : ℝ) * gaussianCap (2 * (2 - 1)) -
      Real.sqrt ((n : ℝ) * iidGaussianDisp (2 * (2 - 1))) * gaussianQInv (1 / 12) - C₀ := by
    have hK_ge : Real.sqrt (iidGaussianDisp (2 * (2 - 1))) * gaussianQInv (1 / 12) + C₀ ≤ K_r :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    have hsqrt_eq : Real.sqrt ((n : ℝ) * iidGaussianDisp (2 * (2 - 1))) =
        Real.sqrt n * Real.sqrt (iidGaussianDisp (2 * (2 - 1))) := Real.sqrt_mul hn_pos.le _
    have hC₀_mul : C₀ ≤ Real.sqrt n * C₀ := by
      refine le_mul_of_one_le_left hC₀_nn ?_
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (hN₀_ge.trans hn_ge_N0))
    have hpen : Real.sqrt ((n : ℝ) * iidGaussianDisp (2 * (2 - 1))) * gaussianQInv (1 / 12) + C₀ ≤
        Real.sqrt n * K_r := by
      rw [hsqrt_eq, mul_assoc]
      calc Real.sqrt n * (Real.sqrt (iidGaussianDisp (2 * (2 - 1))) * gaussianQInv (1 / 12)) + C₀
          ≤ Real.sqrt n * (Real.sqrt (iidGaussianDisp (2 * (2 - 1))) * gaussianQInv (1 / 12)) +
              Real.sqrt n * C₀ := by gcongr
        _ = Real.sqrt n *
              (Real.sqrt (iidGaussianDisp (2 * (2 - 1))) * gaussianQInv (1 / 12) + C₀) := by ring
        _ ≤ Real.sqrt n * K_r := mul_le_mul_of_nonneg_left hK_ge (Real.sqrt_nonneg _)
    have hK_mul : Real.sqrt n * K_r ≤ (n : ℝ) * (gaussianCap (2 * (2 - 1)) / 2) := by
      calc Real.sqrt n * K_r
          ≤ Real.sqrt n * (gaussianCap (2 * (2 - 1)) / 2 * Real.sqrt n) :=
            mul_le_mul_of_nonneg_left ((div_le_iff₀ hsqrt_n_pos).mp hK_le_C2) (Real.sqrt_nonneg _)
        _ = (Real.sqrt n * Real.sqrt n) * (gaussianCap (2 * (2 - 1)) / 2) := by ring
        _ = (n : ℝ) * (gaussianCap (2 * (2 - 1)) / 2) := by rw [Real.mul_self_sqrt hn_pos.le]
    have hCg₁_le_2 : gaussianCap (g₁ * 1) ≤ gaussianCap (2 * (2 - 1)) :=
      monotoneOn_gaussianCap (mul_pos hg₁_pos hP₁).le (by norm_num)
        (by rw [hg₁_val]; norm_num)
    have hC2_half_ge : 1 ≤ (n : ℝ) * (gaussianCap (2 * (2 - 1)) / 2) := by
      dsimp only [R₁_t] at hR₁_ge_one
      exact hR₁_ge_one.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hCg₁_le_2 zero_le_two) hn_pos.le)
    dsimp only [M₂]
    rw [hlog2]
    linarith
  exact ⟨C₀, N₀, hC₀_nn, hN₀_ge, n, n, M₁, M₂, le_rfl, (one_mul _).symm, hn_ge_N0,
    by decide, by decide, hed_M1, hR₁_M1, hR₂_M2,
    hmain le_rfl (one_mul _).symm hn_ge_N0 (by decide) (by decide) hed_M1 hR₁_M1 hR₂_M2⟩

end Papers.arxiv_2202_02110
