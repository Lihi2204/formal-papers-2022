module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Lucía López-Somoza,
   Mouhcine Yousfi, "Constant sign Green's function of a second order perturbed periodic
   problem", arXiv:2201.09843, https://arxiv.org/abs/2201.09843. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09843.GreenSymmetry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Section 4: Constant-Sign Regions of `G_{M, 0, δ₂}` (`δ₁ = 0`)

This module formalizes all results of Section 4 of `arXiv:2201.09843v1`:
- Vanishing-locus characterizations for non-negative and non-positive `G_{M, 0, δ₂}`:
  - Lemma 4.1 (`vanish_diag_of_delta1_zero_nonneg`, )
  - Lemma 4.2 (`vanish_boundary_of_delta1_zero_nonpos`, )
- Sign-change obstruction for `M > π²` (Lemma 4.3, `not_constant_sign_delta1_zero_of_gt_pi_sq`).
- Base sign regions and boundary behavior for `0 ≤ δ₂ < M ≤ π²` and `M < δ₂ ≤ 0`
  (Lemma 4.4, `greenFun_delta1_zero_neg_of_lt_le_zero`, `greenFun_delta1_zero_pos_of_nonneg_lt`,
  `greenFun_delta1_zero_pi_sq`).
- Sharp parameter characterizations of strict positivity and strict negativity of `G_{M, 0, δ₂}`:
  - Theorem 4.5 (`greenFun_delta1_zero_pos_iff_of_pos`, )
  - Theorem 4.6 (`greenFun_delta1_zero_neg_iff_of_neg`, )
  - Theorem 4.7 (`greenFun_zero_delta1_zero_neg_iff`)
  - Theorem 4.8 (`greenFun_zero_delta1_zero_pos_iff`)
  - Theorem 4.9 (`greenFun_delta1_zero_neg_iff_of_pos`, )
  - Theorem 4.10 (`greenFun_delta1_zero_pos_iff_of_neg`, , repaired with
    the necessary upper bound `δ₂ < -m²`) and counterexample `erratum_thm4_10_counterexample`.

## Main declarations

* `Papers.arxiv_2201_09843.vanish_diag_of_delta1_zero_nonneg`
* `Papers.arxiv_2201_09843.vanish_boundary_of_delta1_zero_nonpos`
* `Papers.arxiv_2201_09843.not_constant_sign_delta1_zero_of_gt_pi_sq`
* `Papers.arxiv_2201_09843.greenFun_delta1_zero_neg_of_lt_le_zero`
* `Papers.arxiv_2201_09843.greenFun_delta1_zero_pos_of_nonneg_lt`
* `Papers.arxiv_2201_09843.greenFun_delta1_zero_pi_sq`
* `Papers.arxiv_2201_09843.greenFun_delta1_zero_pos_iff_of_pos`
* `Papers.arxiv_2201_09843.greenFun_delta1_zero_neg_iff_of_neg`
* `Papers.arxiv_2201_09843.greenFun_zero_delta1_zero_neg_iff`
* `Papers.arxiv_2201_09843.greenFun_zero_delta1_zero_pos_iff`
* `Papers.arxiv_2201_09843.greenFun_delta1_zero_neg_iff_of_pos`
* `Papers.arxiv_2201_09843.greenFun_delta1_zero_pos_iff_of_neg`
* `Papers.arxiv_2201_09843.erratum_thm4_10_counterexample`

## Source correspondence

- Source preprint: `arXiv:2201.09843v1` (Cabada, López-Somoza, Yousfi).
- Lemma 4.1: `vanish_diag_of_delta1_zero_nonneg`.
- Lemma 4.2: `vanish_boundary_of_delta1_zero_nonpos`.
- Lemma 4.3 (`Cabada-Somoza-Yousfi.tex:407-409`): `not_constant_sign_delta1_zero_of_gt_pi_sq`.
- Lemma 4.4 (`Cabada-Somoza-Yousfi.tex:418-425`): `greenFun_delta1_zero_neg_of_lt_le_zero`,
  `greenFun_delta1_zero_pos_of_nonneg_lt`, `greenFun_delta1_zero_pi_sq`.
- Theorem 4.5: `greenFun_delta1_zero_pos_iff_of_pos`.
- Theorem 4.6: `greenFun_delta1_zero_neg_iff_of_neg`.
- Theorem 4.7 (`Cabada-Somoza-Yousfi.tex:474-476`): `greenFun_zero_delta1_zero_neg_iff`.
- Theorem 4.8 (`Cabada-Somoza-Yousfi.tex:486-488`): `greenFun_zero_delta1_zero_pos_iff`.
- Theorem 4.9: `greenFun_delta1_zero_neg_iff_of_pos`.
- Theorem 4.10: `greenFun_delta1_zero_pos_iff_of_neg` and
  `erratum_thm4_10_counterexample`.

## Formalization Notes

- Theorem 4.10 omits the upper constraint `δ₂ < -m²` from the narrative
  line immediately preceding it (`Cabada-Somoza-Yousfi.tex:511`). See
  `README.md#formalization-notes` and `erratum_thm4_10_counterexample`.
-/

open Set Topology

namespace Papers.arxiv_2201_09843

/-! ### 1. Auxiliary Trigonometric, Hyperbolic, Derivative, and Kernel Lemmas -/

private theorem deriv_nonneg_of_min_left {g : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hd : HasDerivAt g d a) (hmin : ∀ t ∈ Icc a b, g a ≤ g t) : 0 ≤ d := by
  rw [hasDerivAt_iff_tendsto_slope] at hd
  refine ge_of_tendsto (hd.mono_left (nhdsWithin_mono a (s := Ioi a) (fun _ hx ↦ ne_of_gt hx))) ?_
  have hev : ∀ᶠ t in 𝓝[>] a, 0 ≤ (t - a)⁻¹ * (g t - g a) := by
    filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ht.1.le))
      (sub_nonneg.mpr (hmin t ⟨ht.1.le, ht.2.le⟩))
  simpa [slope_def_field, div_eq_inv_mul] using hev

private theorem deriv_nonpos_of_min_right {g : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hd : HasDerivAt g d b) (hmin : ∀ t ∈ Icc a b, g b ≤ g t) : d ≤ 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hd
  refine le_of_tendsto (hd.mono_left (nhdsWithin_mono b (s := Iio b) (fun _ hx ↦ ne_of_lt hx))) ?_
  have hev : ∀ᶠ t in 𝓝[<] b, (t - b)⁻¹ * (g t - g b) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (sub_nonpos.mpr ht.2.le))
      (sub_nonneg.mpr (hmin t ⟨ht.1.le, ht.2.le⟩))
  simpa [slope_def_field, div_eq_inv_mul] using hev

private theorem deriv_nonpos_of_max_left {g : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hd : HasDerivAt g d a) (hmax : ∀ t ∈ Icc a b, g t ≤ g a) : d ≤ 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hd
  refine le_of_tendsto (hd.mono_left (nhdsWithin_mono a (s := Ioi a) (fun _ hx ↦ ne_of_gt hx))) ?_
  have hev : ∀ᶠ t in 𝓝[>] a, (t - a)⁻¹ * (g t - g a) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sub_nonneg.mpr ht.1.le))
      (sub_nonpos.mpr (hmax t ⟨ht.1.le, ht.2.le⟩))
  simpa [slope_def_field, div_eq_inv_mul] using hev

private theorem deriv_nonneg_of_max_right {g : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hd : HasDerivAt g d b) (hmax : ∀ t ∈ Icc a b, g t ≤ g b) : 0 ≤ d := by
  rw [hasDerivAt_iff_tendsto_slope] at hd
  refine ge_of_tendsto (hd.mono_left (nhdsWithin_mono b (s := Iio b) (fun _ hx ↦ ne_of_lt hx))) ?_
  have hev : ∀ᶠ t in 𝓝[<] b, 0 ≤ (t - b)⁻¹ * (g t - g b) := by
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr ht.2.le))
      (sub_nonpos.mpr (hmax t ⟨ht.1.le, ht.2.le⟩))
  simpa [slope_def_field, div_eq_inv_mul] using hev

private theorem trig_half_shift_bounds {m x : ℝ} (hm : 0 < m) (hmpi : m < Real.pi)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < Real.cos (m / 2) ∧ Real.cos (m / 2) ≤ Real.cos (m * (1 / 2 - x)) ∧
      Real.cos (m * (1 / 2 - x)) ≤ 1 := by
  refine ⟨cos_half_pos_of_lt_pi hm hmpi, ?_, Real.cos_le_one _⟩
  have heq : Real.cos (m * (1 / 2 - x)) = Real.cos (m * |1 / 2 - x|) := by
    rcases le_total (1 / 2 : ℝ) x with hle | hle
    · rw [abs_of_nonpos (by linarith), ← Real.cos_neg]; congr 1; ring
    · rw [abs_of_nonneg (by linarith)]
  rw [heq]
  have habs : |1 / 2 - x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by nlinarith)

private theorem hyp_half_shift_bounds {m x : ℝ} (hm : 0 < m) (hx : x ∈ Icc (0 : ℝ) 1) :
    1 ≤ Real.cosh (m * (1 / 2 - x)) ∧ Real.cosh (m * (1 / 2 - x)) ≤ Real.cosh (m / 2) := by
  refine ⟨Real.one_le_cosh _, Real.cosh_le_cosh.mpr ?_⟩
  rw [abs_mul, abs_of_pos hm, abs_of_pos (by positivity : 0 < m / 2)]
  have habs : |1 / 2 - x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  nlinarith

private theorem cosh_half_sub_one_eq_exp {m : ℝ} :
    Real.cosh (m / 2) - 1 = (1 + Real.exp m - 2 * Real.exp (m / 2)) / (2 * Real.exp (m / 2)) := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hexp : Real.exp m = Real.exp (m / 2) * Real.exp (m / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hne : Real.exp (m / 2) ≠ 0 := Real.exp_ne_zero _
  field_simp; linarith

private theorem cosh_half_div_sub_one_eq_exp {m : ℝ} :
    Real.cosh (m / 2) / (Real.cosh (m / 2) - 1) =
      (1 + Real.exp m) / (1 + Real.exp m - 2 * Real.exp (m / 2)) := by
  rw [cosh_half_sub_one_eq_exp, Real.cosh_eq, Real.exp_neg]
  have hexp : Real.exp m = Real.exp (m / 2) * Real.exp (m / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hne : Real.exp (m / 2) ≠ 0 := Real.exp_ne_zero _
  field_simp; rw [hexp]; ring

private theorem one_add_exp_sub_two_exp_half_pos {m : ℝ} (hm : 0 < m) :
    0 < 1 + Real.exp m - 2 * Real.exp (m / 2) := by
  have hexp : Real.exp m = Real.exp (m / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hne : Real.exp (m / 2) ≠ 1 := by
    intro h
    linarith [Real.exp_injective (h.trans Real.exp_zero.symm)]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]

private theorem greenFun_sq_pos_delta1_zero {m δ₂ t s : ℝ} (hm : 0 < m) :
    greenFun (m ^ 2) 0 δ₂ t s =
      (1 / (2 * m * Real.sin (m / 2))) *
        (Real.cos (m * (1 / 2 - |t - s|)) + (δ₂ / (m ^ 2 - δ₂)) * Real.cos (m * (1 / 2 - t))) := by
  rw [greenFun_of_sq_pos hm, greenFunPos_def]
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have e : m * (1 / 2 - (t - s)) = m * (1 / 2 + s - t) := by ring
    rw [e]; simp only [div_eq_mul_inv]; ring
  · push Not at h
    rw [abs_of_neg (sub_neg.mpr h)]
    have e : m * (1 / 2 - -(t - s)) = m * (1 / 2 + t - s) := by ring
    rw [e]; simp only [div_eq_mul_inv]; ring

private theorem greenFun_neg_sq_delta1_zero {m δ₂ t s : ℝ} (hm : 0 < m) :
    greenFun (-(m ^ 2)) 0 δ₂ t s =
      (1 / (2 * m * Real.sinh (m / 2))) *
        (-Real.cosh (m * (1 / 2 - |t - s|)) +
          (δ₂ / (m ^ 2 + δ₂)) * Real.cosh (m * (1 / 2 - t))) := by
  rw [greenFun_of_neg_sq hm, greenFunNeg_def]
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have e : m * (1 / 2 - (t - s)) = m * (1 / 2 + s - t) := by ring
    rw [e]; simp only [div_eq_mul_inv]; ring
  · push Not at h
    rw [abs_of_neg (sub_neg.mpr h)]
    have e : m * (1 / 2 - -(t - s)) = m * (1 / 2 + t - s) := by ring
    rw [e]; simp only [div_eq_mul_inv]; ring

private theorem greenFun_delta1_zero_boundary_eq {M δ₂ s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    greenFun M 0 δ₂ 0 s = greenFun M 0 δ₂ 1 s := by
  rcases lt_trichotomy M 0 with hneg | rfl | hpos
  · rw [greenFun_of_neg hneg, greenFun_of_neg hneg, greenFunNeg_def, greenFunNeg_def]
    set m := Real.sqrt (-M)
    have h1 : m * (1 / 2 - 1) = -(m * (1 / 2 - 0)) := by ring
    rw [h1, Real.cosh_neg]
    split_ifs with h1' h2' h3'
    · have hs0 : s = 0 := le_antisymm h1' hs.1
      subst hs0
      have e : m * (1 / 2 + 0 - 1) = -(m * (1 / 2 + 0 - 0)) := by ring
      rw [e, Real.cosh_neg]; ring
    · linarith [hs.2]
    · have e : m * (1 / 2 + 0 - s) = -(m * (1 / 2 + s - 1)) := by ring
      rw [e, Real.cosh_neg]; ring
    · linarith [hs.2]
  · rw [greenFun_zero, greenFun_zero, greenFunZero_def, greenFunZero_def]
    split_ifs with h1' h2' h3'
    · have hs0 : s = 0 := le_antisymm h1' hs.1
      subst hs0; ring
    · linarith [hs.2]
    · ring
    · linarith [hs.2]
  · rw [greenFun_of_pos hpos, greenFun_of_pos hpos, greenFunPos_def, greenFunPos_def]
    set m := Real.sqrt M
    have h1 : m * (1 / 2 - 1) = -(m * (1 / 2 - 0)) := by ring
    rw [h1, Real.cos_neg]
    split_ifs with h1' h2' h3'
    · have hs0 : s = 0 := le_antisymm h1' hs.1
      subst hs0
      have e : m * (1 / 2 + 0 - 1) = -(m * (1 / 2 + 0 - 0)) := by ring
      rw [e, Real.cos_neg]; ring
    · linarith [hs.2]
    · have e : m * (1 / 2 + 0 - s) = -(m * (1 / 2 + s - 1)) := by ring
      rw [e, Real.cos_neg]; ring
    · linarith [hs.2]

/-! ### 2. Vanishing-Locus Lemmas for `δ₁ = 0` (Lemmas 4.1 and 4.2) -/

/-- Vanishing locus of non-negative `G_{M, 0, δ₂}` for `δ₂ < 0` (Lemma 4.1, ):
if `M < π²`, `δ₂ < 0`, `G_{M, 0, δ₂} ≥ 0` on `[0, 1] × [0, 1]`, and `G_{M, 0, δ₂}(t₀, s₀) = 0`, then
`t₀ = s₀`. -/
public theorem vanish_diag_of_delta1_zero_nonneg {M δ₂ t₀ s₀ : ℝ}
    (hM : M < Real.pi ^ 2) (hδ₂ : δ₂ < 0)
    (hnonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ greenFun M 0 δ₂ t s)
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hvan : greenFun M 0 δ₂ t₀ s₀ = 0) :
    t₀ = s₀ := by
  have hδ : δ₂ ≠ M := by
    intro hEq
    have hneg : M < 0 := by linarith
    set m := Real.sqrt (-M)
    have hm : 0 < m := Real.sqrt_pos.mpr (by linarith)
    have hsq : -(m ^ 2) = M := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ -M)]
    have h00 := hnonneg 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩
    rw [hEq, ← hsq, greenFun_neg_sq_delta1_zero hm] at h00
    have hden : m ^ 2 + -(m ^ 2) = 0 := by ring
    rw [hden, div_zero, zero_mul, add_zero] at h00
    have hsh : 0 < Real.sinh (m / 2) := sinh_half_pos hm
    have hch : 0 < Real.cosh (m / 2) := Real.cosh_pos _
    have hpos_pref : 0 < 1 / (2 * m * Real.sinh (m / 2)) := by positivity
    have hneg_val :
        (1 / (2 * m * Real.sinh (m / 2))) * (-Real.cosh (m * (1 / 2 - |0 - 0|))) < 0 := by
      refine mul_neg_of_pos_of_neg hpos_pref ?_
      simp only [sub_self, abs_zero, sub_zero, neg_lt_zero]
      exact Real.cosh_pos _
    linarith
  have hloc := vanish_point_of_constant_sign hM hδ (Or.inl hnonneg) ht₀ hs₀ hvan
  by_contra hne
  have ht01 : t₀ = 0 ∨ t₀ = 1 := by
    rcases hloc with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hne
  have hvan0 : greenFun M 0 δ₂ 0 s₀ = 0 := by
    rcases ht01 with rfl | rfl
    · exact hvan
    · rw [greenFun_delta1_zero_boundary_eq hs₀, hvan]
  have hvan1 : greenFun M 0 δ₂ 1 s₀ = 0 := by
    rw [← greenFun_delta1_zero_boundary_eq hs₀, hvan0]
  have hnot_zero_zero : ∀ u : ℝ, u = 0 → greenFun M 0 δ₂ 0 u ≠ 0 := by
    intro u hu
    subst hu
    rcases lt_trichotomy M 0 with hneg | rfl | hpos
    · set m := Real.sqrt (-M)
      have hm : 0 < m := Real.sqrt_pos.mpr (by linarith)
      have hsq : -(m ^ 2) = M := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ -M)]
      rw [← hsq, greenFun_neg_sq_delta1_zero hm]
      have hsh : 0 < Real.sinh (m / 2) := sinh_half_pos hm
      have hch : 1 < Real.cosh (m / 2) := Real.one_lt_cosh.mpr (by linarith)
      have hpref : 0 < 1 / (2 * m * Real.sinh (m / 2)) := by positivity
      intro h0
      have hfac0 : -Real.cosh (m / 2) + (δ₂ / (m ^ 2 + δ₂)) * Real.cosh (m / 2) = 0 := by
        have := (mul_eq_zero.mp h0).resolve_left hpref.ne'
        simpa [div_eq_mul_inv] using this
      have hmd0 : m ^ 2 + δ₂ ≠ 0 := by
        intro h; rw [h, div_zero, zero_mul, add_zero] at hfac0; linarith
      have hrel : δ₂ / (m ^ 2 + δ₂) = 1 := by
        have : (δ₂ / (m ^ 2 + δ₂) - 1) * Real.cosh (m / 2) = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_right (by linarith)
        linarith
      rw [div_eq_iff hmd0] at hrel
      linarith [sq_pos_of_pos hm]
    · rw [greenFun_zero, greenFunZero_zero_eq_abs hδ₂.ne]
      norm_num
      intro hinv
      exact hδ₂.ne (inv_eq_zero.mp (by linarith))
    · set m := Real.sqrt M
      have hm : 0 < m := Real.sqrt_pos.mpr hpos
      have hsq : m ^ 2 = M := Real.sq_sqrt hpos.le
      have hmpi : m < Real.pi := by rw [Real.sqrt_lt' Real.pi_pos]; exact hM
      rw [← hsq, greenFun_sq_pos_delta1_zero hm]
      have hsin : 0 < Real.sin (m / 2) := sin_half_pos_of_lt_pi hm hmpi
      have hcos : 0 < Real.cos (m / 2) := cos_half_pos_of_lt_pi hm hmpi
      have hpref : 0 < 1 / (2 * m * Real.sin (m / 2)) := by positivity
      intro h0
      have hfac0 : Real.cos (m / 2) + (δ₂ / (m ^ 2 - δ₂)) * Real.cos (m / 2) = 0 := by
        have := (mul_eq_zero.mp h0).resolve_left hpref.ne'
        simpa [div_eq_mul_inv] using this
      have hmd_pos : 0 < m ^ 2 - δ₂ := by nlinarith [sq_pos_of_pos hm]
      have hrel : δ₂ / (m ^ 2 - δ₂) = -1 := by
        have : (1 + δ₂ / (m ^ 2 - δ₂)) * Real.cos (m / 2) = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_right hcos.ne'
        linarith
      rw [div_eq_iff hmd_pos.ne'] at hrel
      linarith [sq_pos_of_pos hm]
  have hs0_ne : s₀ ≠ 0 := fun h ↦ hnot_zero_zero s₀ h hvan0
  have hs1_ne : s₀ ≠ 1 := by
    intro hs1
    rw [hs1] at hvan1
    have hb0 := greenFun_delta1_zero_boundary_eq (M := M) (δ₂ := δ₂)
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    have hb1 := greenFun_delta1_zero_boundary_eq (M := M) (δ₂ := δ₂)
      (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
    have hsym := greenFun_symm M 0 δ₂ 1 0
    simp only [neg_zero, sub_self, sub_zero] at hsym
    have h00 : greenFun M 0 δ₂ 0 0 = 0 := by linarith
    exact hnot_zero_zero 0 rfl h00
  have hs_int : 0 < s₀ ∧ s₀ < 1 :=
    ⟨lt_of_le_of_ne hs₀.1 (Ne.symm hs0_ne), lt_of_le_of_ne hs₀.2 hs1_ne⟩
  have hderiv_contra : ∀ (gL gR : ℝ → ℝ) (dL0 dR1 : ℝ),
      (∀ t, t ≤ s₀ → greenFun M 0 δ₂ t s₀ = gL t) →
      (∀ t, s₀ ≤ t → greenFun M 0 δ₂ t s₀ = gR t) →
      HasDerivAt gL dL0 0 → HasDerivAt gR dR1 1 →
      dL0 - dR1 < 0 → False := by
    intro gL gR dL0 dR1 hgL hgR hdL hdR hjump
    have hL0 : gL 0 = 0 := by rw [← hgL 0 hs₀.1, hvan0]
    have hR1 : gR 1 = 0 := by rw [← hgR 1 hs₀.2, hvan1]
    have hdL_nonneg : 0 ≤ dL0 := by
      refine deriv_nonneg_of_min_left hs_int.1 hdL fun t ht ↦ ?_
      rw [hL0, ← hgL t ht.2]
      exact hnonneg t ⟨ht.1, ht.2.trans hs₀.2⟩ s₀ hs₀
    have hdR_nonpos : dR1 ≤ 0 := by
      refine deriv_nonpos_of_min_right hs_int.2 hdR fun t ht ↦ ?_
      rw [hR1, ← hgR t ht.1]
      exact hnonneg t ⟨hs₀.1.trans ht.1, ht.2⟩ s₀ hs₀
    linarith
  rcases lt_trichotomy M 0 with hneg | rfl | hpos
  · set m := Real.sqrt (-M)
    have hm : 0 < m := Real.sqrt_pos.mpr (by linarith)
    have hsq : -(m ^ 2) = M := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ -M)]
    have hsh : 0 < Real.sinh (m / 2) := sinh_half_pos hm
    have hch : 1 < Real.cosh (m / 2) := Real.one_lt_cosh.mpr (by linarith)
    have hpref : 0 < 1 / (2 * m * Real.sinh (m / 2)) := by positivity
    have hMd_pos : 0 < M - δ₂ := by
      by_contra hle
      push Not at hle
      have hlt : M < δ₂ := lt_of_le_of_ne (by linarith) hδ.symm
      have h00 := hnonneg 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩
      rw [← hsq] at h00
      have hpos_den : 0 < m ^ 2 + δ₂ := by linarith
      have hfac : -Real.cosh (m / 2) + (δ₂ / (m ^ 2 + δ₂)) * Real.cosh (m / 2) < 0 := by
        have : δ₂ / (m ^ 2 + δ₂) < 0 := div_neg_of_neg_of_pos hδ₂ hpos_den
        nlinarith
      have hneg00 :
          (1 / (2 * m * Real.sinh (m / 2))) *
            (-Real.cosh (m / 2) + (δ₂ / (m ^ 2 + δ₂)) * Real.cosh (m / 2)) < 0 :=
        mul_neg_of_pos_of_neg hpref hfac
      have h00_eq :
          greenFun (-(m ^ 2)) 0 δ₂ 0 0 =
            (1 / (2 * m * Real.sinh (m / 2))) *
              (-Real.cosh (m / 2) + (δ₂ / (m ^ 2 + δ₂)) * Real.cosh (m / 2)) := by
        have e : m * (1 / 2) = m / 2 := by ring
        rw [greenFun_neg_sq_delta1_zero hm]; norm_num [e]
      linarith
    let gL : ℝ → ℝ := fun t ↦ (1 / (2 * m * Real.sinh (m / 2))) *
      (-Real.cosh (m * (1 / 2 + t - s₀)) + (δ₂ / (m ^ 2 + δ₂)) * Real.cosh (m * (1 / 2 - t)))
    let gR : ℝ → ℝ := fun t ↦ (1 / (2 * m * Real.sinh (m / 2))) *
      (-Real.cosh (m * (1 / 2 + s₀ - t)) + (δ₂ / (m ^ 2 + δ₂)) * Real.cosh (m * (1 / 2 - t)))
    have hgL : ∀ t, t ≤ s₀ → greenFun M 0 δ₂ t s₀ = gL t := fun t hts ↦ by
      rw [← hsq, greenFun_of_neg_sq hm, greenFunNeg_def]
      split_ifs with h
      · have heq : t = s₀ := le_antisymm hts h
        subst heq; dsimp [gL]; ring
      · dsimp [gL]; ring
    have hgR : ∀ t, s₀ ≤ t → greenFun M 0 δ₂ t s₀ = gR t := fun t hst ↦ by
      rw [← hsq, greenFun_of_neg_sq hm, greenFunNeg_def]
      split_ifs; dsimp [gR]; ring
    have hdL : HasDerivAt gL ((1 / (2 * m * Real.sinh (m / 2))) *
        (-m * Real.sinh (m * (1 / 2 - s₀)) -
          (m * δ₂ / (m ^ 2 + δ₂)) * Real.sinh (m / 2))) 0 := by
      have l1 : HasDerivAt (fun x ↦ m * (1 / 2 + x - s₀)) m 0 := by
        simpa using (((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).add (hasDerivAt_id 0)).sub_const
          s₀).const_mul m
      have l2 : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) 0 := by
        simpa using (((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).sub (hasDerivAt_id 0)).const_mul m)
      convert ((l1.cosh.neg).add ((l2.cosh).const_mul (δ₂ / (m ^ 2 + δ₂)))).const_mul
        (1 / (2 * m * Real.sinh (m / 2))) using 1
      have e1 : m * (1 / 2 + 0 - s₀) = m * (1 / 2 - s₀) := by ring
      have e2 : m * (1 / 2 - 0) = m / 2 := by ring
      rw [e1, e2]; ring
    have hdR : HasDerivAt gR ((1 / (2 * m * Real.sinh (m / 2))) *
        (m * Real.sinh (m * (s₀ - 1 / 2)) +
          (m * δ₂ / (m ^ 2 + δ₂)) * Real.sinh (m / 2))) 1 := by
      have l1 : HasDerivAt (fun x ↦ m * (1 / 2 + s₀ - x)) (-m) 1 := by
        simpa using (((hasDerivAt_const (1 : ℝ) (1 / 2 + s₀)).sub (hasDerivAt_id 1)).const_mul m)
      have l2 : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) 1 := by
        simpa using (((hasDerivAt_const (1 : ℝ) (1 / 2 : ℝ)).sub (hasDerivAt_id 1)).const_mul m)
      convert ((l1.cosh.neg).add ((l2.cosh).const_mul (δ₂ / (m ^ 2 + δ₂)))).const_mul
        (1 / (2 * m * Real.sinh (m / 2))) using 1
      have e1 : m * (1 / 2 + s₀ - 1) = m * (s₀ - 1 / 2) := by ring
      have e2 : m * (1 / 2 - 1) = -(m / 2) := by ring
      rw [e1, e2, Real.sinh_neg]; ring
    refine hderiv_contra gL gR _ _ hgL hgR hdL hdR ?_
    have hdiff : (1 / (2 * m * Real.sinh (m / 2))) *
        (-m * Real.sinh (m * (1 / 2 - s₀)) - (m * δ₂ / (m ^ 2 + δ₂)) * Real.sinh (m / 2)) -
        (1 / (2 * m * Real.sinh (m / 2))) *
        (m * Real.sinh (m * (s₀ - 1 / 2)) + (m * δ₂ / (m ^ 2 + δ₂)) * Real.sinh (m / 2)) =
        δ₂ / (M - δ₂) := by
      have esh : m * (s₀ - 1 / 2) = -(m * (1 / 2 - s₀)) := by ring
      rw [esh, Real.sinh_neg]
      have hm0 : m ≠ 0 := hm.ne'
      have hsh0 : Real.sinh (m / 2) ≠ 0 := hsh.ne'
      have hden : m ^ 2 + δ₂ = -(M - δ₂) := by linarith
      rw [hden]
      have hmd0 : M - δ₂ ≠ 0 := hMd_pos.ne'
      field_simp; ring
    rw [hdiff]
    exact div_neg_of_neg_of_pos hδ₂ hMd_pos
  · let gL : ℝ → ℝ := fun t ↦ (1 / (2 * δ₂)) * (-2 - δ₂ * (s₀ - 1) * (s₀ - 2 * t))
    let gR : ℝ → ℝ := fun t ↦ (1 / (2 * δ₂)) * (-2 - s₀ * δ₂ * (1 + s₀ - 2 * t))
    have hgL : ∀ t, t ≤ s₀ → greenFun 0 0 δ₂ t s₀ = gL t := fun t hts ↦ by
      rw [greenFun_zero, greenFunZero_def]
      split_ifs with h
      · have heq : t = s₀ := le_antisymm hts h
        subst heq; dsimp [gL]; ring
      · dsimp [gL]; ring
    have hgR : ∀ t, s₀ ≤ t → greenFun 0 0 δ₂ t s₀ = gR t := fun t hst ↦ by
      rw [greenFun_zero, greenFunZero_def]
      split_ifs; dsimp [gR]; ring
    have hdL : HasDerivAt gL (s₀ - 1) 0 := by
      have hlin : HasDerivAt (fun x ↦ (-2 - δ₂ * (s₀ - 1) * (s₀ - 2 * x)) * (1 / (2 * δ₂)))
          ((0 - δ₂ * (s₀ - 1) * (0 - 2 * 1)) * (1 / (2 * δ₂))) 0 :=
        (((hasDerivAt_const (0 : ℝ) (-2 : ℝ)).sub
          (((hasDerivAt_const (0 : ℝ) s₀).sub ((hasDerivAt_id 0).const_mul 2)).const_mul
            (δ₂ * (s₀ - 1))))).mul_const _
      convert hlin using 1
      · ext x; dsimp [gL]; ring
      · have hδ0 : δ₂ ≠ 0 := hδ₂.ne
        field_simp; ring
    have hdR : HasDerivAt gR s₀ 1 := by
      have hlin : HasDerivAt (fun x ↦ (-2 - s₀ * δ₂ * (1 + s₀ - 2 * x)) * (1 / (2 * δ₂)))
          ((0 - s₀ * δ₂ * (0 - 2 * 1)) * (1 / (2 * δ₂))) 1 :=
        (((hasDerivAt_const (1 : ℝ) (-2 : ℝ)).sub
          (((hasDerivAt_const (1 : ℝ) (1 + s₀)).sub ((hasDerivAt_id 1).const_mul 2)).const_mul
            (s₀ * δ₂)))).mul_const _
      convert hlin using 1
      · ext x; dsimp [gR]; ring
      · have hδ0 : δ₂ ≠ 0 := hδ₂.ne
        field_simp; ring
    refine hderiv_contra gL gR (s₀ - 1) s₀ hgL hgR hdL hdR (by linarith)
  · set m := Real.sqrt M
    have hm : 0 < m := Real.sqrt_pos.mpr hpos
    have hsq : m ^ 2 = M := Real.sq_sqrt hpos.le
    have hmpi : m < Real.pi := by rw [Real.sqrt_lt' Real.pi_pos]; exact hM
    have hsin : 0 < Real.sin (m / 2) := sin_half_pos_of_lt_pi hm hmpi
    have hMd_pos : 0 < M - δ₂ := by linarith
    let gL : ℝ → ℝ := fun t ↦ (1 / (2 * m * Real.sin (m / 2))) *
      (Real.cos (m * (1 / 2 + t - s₀)) + (δ₂ / (m ^ 2 - δ₂)) * Real.cos (m * (1 / 2 - t)))
    let gR : ℝ → ℝ := fun t ↦ (1 / (2 * m * Real.sin (m / 2))) *
      (Real.cos (m * (1 / 2 + s₀ - t)) + (δ₂ / (m ^ 2 - δ₂)) * Real.cos (m * (1 / 2 - t)))
    have hgL : ∀ t, t ≤ s₀ → greenFun M 0 δ₂ t s₀ = gL t := fun t hts ↦ by
      rw [← hsq, greenFun_of_sq_pos hm, greenFunPos_def]
      split_ifs with h
      · have heq : t = s₀ := le_antisymm hts h
        subst heq; dsimp [gL]; ring
      · dsimp [gL]; ring
    have hgR : ∀ t, s₀ ≤ t → greenFun M 0 δ₂ t s₀ = gR t := fun t hst ↦ by
      rw [← hsq, greenFun_of_sq_pos hm, greenFunPos_def]
      split_ifs; dsimp [gR]; ring
    have hdL : HasDerivAt gL ((1 / (2 * m * Real.sin (m / 2))) *
        (-m * Real.sin (m * (1 / 2 - s₀)) +
          (m * δ₂ / (m ^ 2 - δ₂)) * Real.sin (m / 2))) 0 := by
      have l1 : HasDerivAt (fun x ↦ m * (1 / 2 + x - s₀)) m 0 := by
        simpa using (((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).add (hasDerivAt_id 0)).sub_const
          s₀).const_mul m
      have l2 : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) 0 := by
        simpa using (((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).sub (hasDerivAt_id 0)).const_mul m)
      convert ((l1.cos).add ((l2.cos).const_mul (δ₂ / (m ^ 2 - δ₂)))).const_mul
        (1 / (2 * m * Real.sin (m / 2))) using 1
      have e1 : m * (1 / 2 + 0 - s₀) = m * (1 / 2 - s₀) := by ring
      have e2 : m * (1 / 2 - 0) = m / 2 := by ring
      rw [e1, e2]; ring
    have hdR : HasDerivAt gR ((1 / (2 * m * Real.sin (m / 2))) *
        (m * Real.sin (m * (s₀ - 1 / 2)) -
          (m * δ₂ / (m ^ 2 - δ₂)) * Real.sin (m / 2))) 1 := by
      have l1 : HasDerivAt (fun x ↦ m * (1 / 2 + s₀ - x)) (-m) 1 := by
        simpa using (((hasDerivAt_const (1 : ℝ) (1 / 2 + s₀)).sub (hasDerivAt_id 1)).const_mul m)
      have l2 : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) 1 := by
        simpa using (((hasDerivAt_const (1 : ℝ) (1 / 2 : ℝ)).sub (hasDerivAt_id 1)).const_mul m)
      convert ((l1.cos).add ((l2.cos).const_mul (δ₂ / (m ^ 2 - δ₂)))).const_mul
        (1 / (2 * m * Real.sin (m / 2))) using 1
      have e1 : m * (1 / 2 + s₀ - 1) = m * (s₀ - 1 / 2) := by ring
      have e2 : m * (1 / 2 - 1) = -(m / 2) := by ring
      rw [e1, e2, Real.sin_neg]; ring
    refine hderiv_contra gL gR _ _ hgL hgR hdL hdR ?_
    have hdiff : (1 / (2 * m * Real.sin (m / 2))) *
        (-m * Real.sin (m * (1 / 2 - s₀)) + (m * δ₂ / (m ^ 2 - δ₂)) * Real.sin (m / 2)) -
        (1 / (2 * m * Real.sin (m / 2))) *
        (m * Real.sin (m * (s₀ - 1 / 2)) - (m * δ₂ / (m ^ 2 - δ₂)) * Real.sin (m / 2)) =
        δ₂ / (M - δ₂) := by
      have esn : m * (s₀ - 1 / 2) = -(m * (1 / 2 - s₀)) := by ring
      rw [esn, Real.sin_neg, hsq]
      have hm0 : m ≠ 0 := hm.ne'
      have hsn0 : Real.sin (m / 2) ≠ 0 := hsin.ne'
      have hmd0 : M - δ₂ ≠ 0 := hMd_pos.ne'
      field_simp; ring
    rw [hdiff]
    exact div_neg_of_neg_of_pos hδ₂ hMd_pos

/-- Vanishing locus of non-positive `G_{M, 0, δ₂}` for `δ₂ > M` (Lemma 4.2, ):
if `M < π²`, `δ₂ > M`, `G_{M, 0, δ₂} ≤ 0` on `[0, 1] × [0, 1]`, and `G_{M, 0, δ₂}(t₀, s₀) = 0`, then
`t₀ = 0` or `t₀ = 1`. -/
public theorem vanish_boundary_of_delta1_zero_nonpos {M δ₂ t₀ s₀ : ℝ}
    (hM : M < Real.pi ^ 2) (hδ₂ : M < δ₂)
    (hnonpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun M 0 δ₂ t s ≤ 0)
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hvan : greenFun M 0 δ₂ t₀ s₀ = 0) :
    t₀ = 0 ∨ t₀ = 1 := by
  have hloc := vanish_point_of_constant_sign hM hδ₂.ne' (Or.inr hnonpos) ht₀ hs₀ hvan
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨ht0, ht1⟩
  have hts : t₀ = s₀ := by
    rcases hloc with rfl | rfl | rfl
    · exact absurd rfl ht0
    · exact absurd rfl ht1
    · rfl
  subst hts
  have ht_int : 0 < t₀ ∧ t₀ < 1 :=
    ⟨lt_of_le_of_ne ht₀.1 (Ne.symm ht0), lt_of_le_of_ne ht₀.2 ht1⟩
  have hjump_contra : ∀ (gL gR : ℝ → ℝ) (dL dR : ℝ),
      (∀ t, t ≤ t₀ → greenFun M 0 δ₂ t t₀ = gL t) →
      (∀ t, t₀ ≤ t → greenFun M 0 δ₂ t t₀ = gR t) →
      HasDerivAt gL dL t₀ → HasDerivAt gR dR t₀ →
      dR - dL = 1 → False := by
    intro gL gR dL dR hgL hgR hdL hdR hjump
    have hL : gL t₀ = 0 := by rw [← hgL t₀ le_rfl, hvan]
    have hR : gR t₀ = 0 := by rw [← hgR t₀ le_rfl, hvan]
    have hdL_nonneg : 0 ≤ dL := by
      refine deriv_nonneg_of_max_right ht_int.1 hdL fun t ht ↦ ?_
      rw [hL, ← hgL t ht.2]
      exact hnonpos t ⟨ht.1, ht.2.trans ht₀.2⟩ t₀ ht₀
    have hdR_nonpos : dR ≤ 0 := by
      refine deriv_nonpos_of_max_left ht_int.2 hdR fun t ht ↦ ?_
      rw [hR, ← hgR t ht.1]
      exact hnonpos t ⟨ht₀.1.trans ht.1, ht.2⟩ t₀ ht₀
    linarith
  rcases lt_trichotomy M 0 with hneg | rfl | hpos
  · set m := Real.sqrt (-M)
    have hm : 0 < m := Real.sqrt_pos.mpr (by linarith)
    have hsq : -(m ^ 2) = M := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ -M)]
    have hsh : 0 < Real.sinh (m / 2) := sinh_half_pos hm
    let gL : ℝ → ℝ := fun t ↦ (1 / (2 * m * Real.sinh (m / 2))) *
      (-Real.cosh (m * (1 / 2 + t - t₀)) + (δ₂ / (m ^ 2 + δ₂)) * Real.cosh (m * (1 / 2 - t)))
    let gR : ℝ → ℝ := fun t ↦ (1 / (2 * m * Real.sinh (m / 2))) *
      (-Real.cosh (m * (1 / 2 + t₀ - t)) + (δ₂ / (m ^ 2 + δ₂)) * Real.cosh (m * (1 / 2 - t)))
    have hgL : ∀ t, t ≤ t₀ → greenFun M 0 δ₂ t t₀ = gL t := fun t htt₀ ↦ by
      rw [← hsq, greenFun_of_neg_sq hm, greenFunNeg_def]
      split_ifs with h
      · have heq : t = t₀ := le_antisymm htt₀ h
        subst heq; dsimp [gL]; ring
      · dsimp [gL]; ring
    have hgR : ∀ t, t₀ ≤ t → greenFun M 0 δ₂ t t₀ = gR t := fun t ht₀t ↦ by
      rw [← hsq, greenFun_of_neg_sq hm, greenFunNeg_def]
      split_ifs; dsimp [gR]; ring
    have hdL : HasDerivAt gL ((1 / (2 * m * Real.sinh (m / 2))) *
        (-m * Real.sinh (m / 2) -
          (m * δ₂ / (m ^ 2 + δ₂)) * Real.sinh (m * (1 / 2 - t₀)))) t₀ := by
      have l1 : HasDerivAt (fun x ↦ m * (1 / 2 + x - t₀)) m t₀ := by
        simpa using (((hasDerivAt_const t₀ (1 / 2 : ℝ)).add (hasDerivAt_id t₀)).sub_const
          t₀).const_mul m
      have l2 : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) t₀ := by
        simpa using (((hasDerivAt_const t₀ (1 / 2 : ℝ)).sub (hasDerivAt_id t₀)).const_mul m)
      convert ((l1.cosh.neg).add ((l2.cosh).const_mul (δ₂ / (m ^ 2 + δ₂)))).const_mul
        (1 / (2 * m * Real.sinh (m / 2))) using 1
      have e1 : m * (1 / 2 + t₀ - t₀) = m / 2 := by ring
      rw [e1]; ring
    have hdR : HasDerivAt gR ((1 / (2 * m * Real.sinh (m / 2))) *
        (m * Real.sinh (m / 2) -
          (m * δ₂ / (m ^ 2 + δ₂)) * Real.sinh (m * (1 / 2 - t₀)))) t₀ := by
      have l1 : HasDerivAt (fun x ↦ m * (1 / 2 + t₀ - x)) (-m) t₀ := by
        simpa using (((hasDerivAt_const t₀ (1 / 2 + t₀)).sub (hasDerivAt_id t₀)).const_mul m)
      have l2 : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) t₀ := by
        simpa using (((hasDerivAt_const t₀ (1 / 2 : ℝ)).sub (hasDerivAt_id t₀)).const_mul m)
      convert ((l1.cosh.neg).add ((l2.cosh).const_mul (δ₂ / (m ^ 2 + δ₂)))).const_mul
        (1 / (2 * m * Real.sinh (m / 2))) using 1
      have e1 : m * (1 / 2 + t₀ - t₀) = m / 2 := by ring
      rw [e1]; ring
    refine hjump_contra gL gR _ _ hgL hgR hdL hdR ?_
    have hm0 : m ≠ 0 := hm.ne'
    have hsh0 : Real.sinh (m / 2) ≠ 0 := hsh.ne'
    field_simp; ring
  · let gL : ℝ → ℝ := fun t ↦ (1 / (2 * δ₂)) * (-2 - δ₂ * (t₀ - 1) * (t₀ - 2 * t))
    let gR : ℝ → ℝ := fun t ↦ (1 / (2 * δ₂)) * (-2 - t₀ * δ₂ * (1 + t₀ - 2 * t))
    have hgL : ∀ t, t ≤ t₀ → greenFun 0 0 δ₂ t t₀ = gL t := fun t htt₀ ↦ by
      rw [greenFun_zero, greenFunZero_def]
      split_ifs with h
      · have heq : t = t₀ := le_antisymm htt₀ h
        subst heq; dsimp [gL]; ring
      · dsimp [gL]; ring
    have hgR : ∀ t, t₀ ≤ t → greenFun 0 0 δ₂ t t₀ = gR t := fun t ht₀t ↦ by
      rw [greenFun_zero, greenFunZero_def]
      split_ifs; dsimp [gR]; ring
    have hdL : HasDerivAt gL (t₀ - 1) t₀ := by
      have hlin : HasDerivAt (fun x ↦ (-2 - δ₂ * (t₀ - 1) * (t₀ - 2 * x)) * (1 / (2 * δ₂)))
          ((0 - δ₂ * (t₀ - 1) * (0 - 2 * 1)) * (1 / (2 * δ₂))) t₀ :=
        (((hasDerivAt_const t₀ (-2 : ℝ)).sub
          (((hasDerivAt_const t₀ t₀).sub ((hasDerivAt_id t₀).const_mul 2)).const_mul
            (δ₂ * (t₀ - 1))))).mul_const _
      convert hlin using 1
      · ext x; dsimp [gL]; ring
      · have hδ0 : δ₂ ≠ 0 := hδ₂.ne'
        field_simp; ring
    have hdR : HasDerivAt gR t₀ t₀ := by
      have hlin : HasDerivAt (fun x ↦ (-2 - t₀ * δ₂ * (1 + t₀ - 2 * x)) * (1 / (2 * δ₂)))
          ((0 - t₀ * δ₂ * (0 - 2 * 1)) * (1 / (2 * δ₂))) t₀ :=
        (((hasDerivAt_const t₀ (-2 : ℝ)).sub
          (((hasDerivAt_const t₀ (1 + t₀)).sub ((hasDerivAt_id t₀).const_mul 2)).const_mul
            (t₀ * δ₂)))).mul_const _
      convert hlin using 1
      · ext x; dsimp [gR]; ring
      · have hδ0 : δ₂ ≠ 0 := hδ₂.ne'
        field_simp; ring
    exact hjump_contra gL gR (t₀ - 1) t₀ hgL hgR hdL hdR (by ring)
  · set m := Real.sqrt M
    have hm : 0 < m := Real.sqrt_pos.mpr hpos
    have hsq : m ^ 2 = M := Real.sq_sqrt hpos.le
    have hmpi : m < Real.pi := by rw [Real.sqrt_lt' Real.pi_pos]; exact hM
    have hsin : 0 < Real.sin (m / 2) := sin_half_pos_of_lt_pi hm hmpi
    let gL : ℝ → ℝ := fun t ↦ (1 / (2 * m * Real.sin (m / 2))) *
      (Real.cos (m * (1 / 2 + t - t₀)) + (δ₂ / (m ^ 2 - δ₂)) * Real.cos (m * (1 / 2 - t)))
    let gR : ℝ → ℝ := fun t ↦ (1 / (2 * m * Real.sin (m / 2))) *
      (Real.cos (m * (1 / 2 + t₀ - t)) + (δ₂ / (m ^ 2 - δ₂)) * Real.cos (m * (1 / 2 - t)))
    have hgL : ∀ t, t ≤ t₀ → greenFun M 0 δ₂ t t₀ = gL t := fun t htt₀ ↦ by
      rw [← hsq, greenFun_of_sq_pos hm, greenFunPos_def]
      split_ifs with h
      · have heq : t = t₀ := le_antisymm htt₀ h
        subst heq; dsimp [gL]; ring
      · dsimp [gL]; ring
    have hgR : ∀ t, t₀ ≤ t → greenFun M 0 δ₂ t t₀ = gR t := fun t ht₀t ↦ by
      rw [← hsq, greenFun_of_sq_pos hm, greenFunPos_def]
      split_ifs; dsimp [gR]; ring
    have hdL : HasDerivAt gL ((1 / (2 * m * Real.sin (m / 2))) *
        (-m * Real.sin (m / 2) +
          (m * δ₂ / (m ^ 2 - δ₂)) * Real.sin (m * (1 / 2 - t₀)))) t₀ := by
      have l1 : HasDerivAt (fun x ↦ m * (1 / 2 + x - t₀)) m t₀ := by
        simpa using (((hasDerivAt_const t₀ (1 / 2 : ℝ)).add (hasDerivAt_id t₀)).sub_const
          t₀).const_mul m
      have l2 : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) t₀ := by
        simpa using (((hasDerivAt_const t₀ (1 / 2 : ℝ)).sub (hasDerivAt_id t₀)).const_mul m)
      convert ((l1.cos).add ((l2.cos).const_mul (δ₂ / (m ^ 2 - δ₂)))).const_mul
        (1 / (2 * m * Real.sin (m / 2))) using 1
      have e1 : m * (1 / 2 + t₀ - t₀) = m / 2 := by ring
      rw [e1]; ring
    have hdR : HasDerivAt gR ((1 / (2 * m * Real.sin (m / 2))) *
        (m * Real.sin (m / 2) +
          (m * δ₂ / (m ^ 2 - δ₂)) * Real.sin (m * (1 / 2 - t₀)))) t₀ := by
      have l1 : HasDerivAt (fun x ↦ m * (1 / 2 + t₀ - x)) (-m) t₀ := by
        simpa using (((hasDerivAt_const t₀ (1 / 2 + t₀)).sub (hasDerivAt_id t₀)).const_mul m)
      have l2 : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) t₀ := by
        simpa using (((hasDerivAt_const t₀ (1 / 2 : ℝ)).sub (hasDerivAt_id t₀)).const_mul m)
      convert ((l1.cos).add ((l2.cos).const_mul (δ₂ / (m ^ 2 - δ₂)))).const_mul
        (1 / (2 * m * Real.sin (m / 2))) using 1
      have e1 : m * (1 / 2 + t₀ - t₀) = m / 2 := by ring
      rw [e1]; ring
    refine hjump_contra gL gR _ _ hgL hgR hdL hdR ?_
    have hm0 : m ≠ 0 := hm.ne'
    have hsn0 : Real.sin (m / 2) ≠ 0 := hsin.ne'
    field_simp; ring

/-! ### 3. Initial Constant-Sign Bounds and Base Regions (Lemmas 4.3 and 4.4) -/

/-- Sign-change obstruction for `M > π²` (Lemma 4.3, `Cabada-Somoza-Yousfi.tex:407-409`):
for any non-resonant `(M, δ₂)` with `M > π²`, `G_{M, 0, δ₂}` never has constant sign on
`[0, 1] × [0, 1]`. -/
public theorem not_constant_sign_delta1_zero_of_gt_pi_sq {M δ₂ : ℝ}
    (hM : Real.pi ^ 2 < M) (hNR : IsNonResonant M δ₂) :
    ¬((∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ greenFun M 0 δ₂ t s) ∨
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun M 0 δ₂ t s ≤ 0)) := by
  have hpos : 0 < M := lt_trans (sq_pos_of_pos Real.pi_pos) hM
  set m := Real.sqrt M
  have hm : 0 < m := Real.sqrt_pos.mpr hpos
  have hsq : m ^ 2 = M := Real.sq_sqrt hpos.le
  have hmpi : Real.pi < m := by
    rw [← Real.sqrt_sq Real.pi_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hM
  have hsin : Real.sin (m / 2) ≠ 0 := by
    apply sin_half_ne_zero_of_isNonResonant hm
    rwa [hsq]
  have hδM : δ₂ ≠ M := ((isNonResonant_iff M δ₂).mp hNR).1
  have hmd : m ^ 2 - δ₂ ≠ 0 := by
    rw [hsq]
    exact sub_ne_zero.mpr hδM.symm
  have hval : ∀ t ∈ Icc (0 : ℝ) 1,
      greenFun M 0 δ₂ t 0 =
        (m ^ 2 / (m ^ 2 - δ₂)) * (Real.cos (m * (1 / 2 - t)) / (2 * m * Real.sin (m / 2))) := by
    intro t ht
    rw [← hsq, greenFun_sq_pos_delta1_zero hm, sub_zero, abs_of_nonneg ht.1]
    have hm0 : m ≠ 0 := hm.ne'
    have hsn0 : Real.sin (m / 2) ≠ 0 := hsin
    field_simp; ring
  set C : ℝ := (m ^ 2 / (m ^ 2 - δ₂)) * (1 / (2 * m * Real.sin (m / 2)))
  have hC : C ≠ 0 := by
    dsimp [C]
    have hm0 : m ≠ 0 := hm.ne'
    positivity
  have h1 : greenFun M 0 δ₂ (1 / 2) 0 = C := by
    rw [hval (1 / 2) ⟨by norm_num, by norm_num⟩]
    have e0 : m * (1 / 2 - 1 / 2) = 0 := by ring
    rw [e0, Real.cos_zero]
  have hex : ∃ t₁ ∈ Icc (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧ greenFun M 0 δ₂ t₁ 0 = -c * C := by
    rcases lt_or_ge m (2 * Real.pi) with hlt2 | hge2
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, -Real.cos (m / 2), ?_, ?_⟩
      · have hcos_eq : Real.cos (m / 2) = -Real.cos (Real.pi - m / 2) := by
          rw [Real.cos_pi_sub]; ring
        have hcos_pos : 0 < Real.cos (Real.pi - m / 2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        linarith
      · rw [hval 0 ⟨le_rfl, zero_le_one⟩]
        dsimp [C]
        have e0 : m * (1 / 2 - 0) = m / 2 := by ring
        rw [e0]; ring
    · set t₁ : ℝ := 1 / 2 - Real.pi / m
      have ht₁_mem : t₁ ∈ Icc (0 : ℝ) 1 := by
        have h1' : 0 < Real.pi / m := div_pos Real.pi_pos hm
        have h2' : Real.pi / m ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hm (by norm_num : (0 : ℝ) < 2)]
          linarith
        dsimp [t₁]
        constructor <;> linarith
      refine ⟨t₁, ht₁_mem, 1, zero_lt_one, ?_⟩
      rw [hval t₁ ht₁_mem]
      have e : m * (1 / 2 - t₁) = Real.pi := by
        dsimp [t₁]
        have hm0 : m ≠ 0 := hm.ne'
        field_simp; ring
      rw [e, Real.cos_pi]
      dsimp [C]; ring
  rcases hex with ⟨t₁, ht₁_mem, c, hc_pos, h2⟩
  intro hcs
  rcases hcs with hge | hle
  · have a1 := hge (1 / 2) ⟨by norm_num, by norm_num⟩ 0 ⟨le_rfl, zero_le_one⟩
    have a2 := hge t₁ ht₁_mem 0 ⟨le_rfl, zero_le_one⟩
    rw [h1] at a1; rw [h2] at a2
    have hC_pos : 0 < C := lt_of_le_of_ne a1 hC.symm
    have hneg_lt : -c * C < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc_pos) hC_pos
    linarith
  · have a1 := hle (1 / 2) ⟨by norm_num, by norm_num⟩ 0 ⟨le_rfl, zero_le_one⟩
    have a2 := hle t₁ ht₁_mem 0 ⟨le_rfl, zero_le_one⟩
    rw [h1] at a1; rw [h2] at a2
    have hC_neg : C < 0 := lt_of_le_of_ne a1 hC
    have hpos_gt : 0 < -c * C := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hc_pos) hC_neg
    linarith

/-- Base negative region (Lemma 4.4, item 1, `Cabada-Somoza-Yousfi.tex:421`):
if `M < δ₂ ≤ 0`, then `G_{M, 0, δ₂}(t, s) < 0` for all `(t, s) ∈ [0, 1] × [0, 1]`. -/
public theorem greenFun_delta1_zero_neg_of_lt_le_zero {M δ₂ : ℝ}
    (hM : M < δ₂) (hδ₂ : δ₂ ≤ 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun M 0 δ₂ t s < 0 := by
  have hneg : M < 0 := lt_of_lt_of_le hM hδ₂
  set m := Real.sqrt (-M)
  have hm : 0 < m := Real.sqrt_pos.mpr (by linarith)
  have hsq : -(m ^ 2) = M := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ -M)]
  have hsh : 0 < Real.sinh (m / 2) := sinh_half_pos hm
  have hpref : 0 < 1 / (2 * m * Real.sinh (m / 2)) := by positivity
  have hmd : 0 < m ^ 2 + δ₂ := by linarith
  have hquot : δ₂ / (m ^ 2 + δ₂) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hδ₂ hmd.le
  intro t _ s _
  rw [← hsq, greenFun_neg_sq_delta1_zero hm]
  refine mul_neg_of_pos_of_neg hpref ?_
  have h1 : 1 ≤ Real.cosh (m * (1 / 2 - |t - s|)) := Real.one_le_cosh _
  have h2 : 1 ≤ Real.cosh (m * (1 / 2 - t)) := Real.one_le_cosh _
  nlinarith

/-- Base positive region (Lemma 4.4, item 2, `Cabada-Somoza-Yousfi.tex:422`):
if `0 ≤ δ₂ < M < π²`, then `G_{M, 0, δ₂}(t, s) > 0` for all `(t, s) ∈ [0, 1] × [0, 1]`. -/
public theorem greenFun_delta1_zero_pos_of_nonneg_lt {M δ₂ : ℝ}
    (hδ₂ : 0 ≤ δ₂) (hM_gt : δ₂ < M) (hM_lt : M < Real.pi ^ 2) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < greenFun M 0 δ₂ t s := by
  have hpos : 0 < M := lt_of_le_of_lt hδ₂ hM_gt
  set m := Real.sqrt M
  have hm : 0 < m := Real.sqrt_pos.mpr hpos
  have hsq : m ^ 2 = M := Real.sq_sqrt hpos.le
  have hmpi : m < Real.pi := by rw [Real.sqrt_lt' Real.pi_pos]; exact hM_lt
  have hsin : 0 < Real.sin (m / 2) := sin_half_pos_of_lt_pi hm hmpi
  have hpref : 0 < 1 / (2 * m * Real.sin (m / 2)) := by positivity
  have hmd : 0 < m ^ 2 - δ₂ := by linarith
  have hquot : 0 ≤ δ₂ / (m ^ 2 - δ₂) := div_nonneg hδ₂ hmd.le
  intro t ht s hs
  rw [← hsq, greenFun_sq_pos_delta1_zero hm]
  refine mul_pos hpref ?_
  have habs : |t - s| ∈ Icc (0 : ℝ) 1 :=
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩⟩
  have hb1 := trig_half_shift_bounds hm hmpi habs
  have hb2 := trig_half_shift_bounds hm hmpi ht
  nlinarith

/-- Boundary-vanishing positive case at `M = π²` (Lemma 4.4, item 3,
`Cabada-Somoza-Yousfi.tex:423`, repaired to `0 < δ₂ < π²`):
if `M = π²` and `0 < δ₂ < M`, then `G_{M, 0, δ₂}` vanishes at `A = {(0, 0), (0, 1), (1, 0), (1, 1)}`
and is strictly positive on `([0, 1] × [0, 1]) \ A`. (When `δ₂ = 0`, `G_{π², 0, 0}` also vanishes
along the diagonal `t = s`; see `erratum_lemma4_4_counterexample`.) -/
public theorem greenFun_delta1_zero_pi_sq {δ₂ : ℝ}
    (hδ₂ : 0 < δ₂) (hlt : δ₂ < Real.pi ^ 2) :
    (∀ p ∈ ({(0, 0), (0, 1), (1, 0), (1, 1)} : Set (ℝ × ℝ)),
      greenFun (Real.pi ^ 2) 0 δ₂ p.1 p.2 = 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      (t, s) ∉ ({(0, 0), (0, 1), (1, 0), (1, 1)} : Set (ℝ × ℝ)) →
      0 < greenFun (Real.pi ^ 2) 0 δ₂ t s) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  have hcos : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have hpref : 0 < 1 / (2 * Real.pi * Real.sin (Real.pi / 2)) := by rw [hsin]; positivity
  have hmd : 0 < Real.pi ^ 2 - δ₂ := by linarith
  have hquot : 0 < δ₂ / (Real.pi ^ 2 - δ₂) := div_pos hδ₂ hmd
  have hcos_neg_half : Real.cos (Real.pi * (1 / 2 - 1)) = 0 := by
    have e : Real.pi * (1 / 2 - 1) = -(Real.pi / 2) := by ring
    rw [e, Real.cos_neg, hcos]
  have hcos_pos_half : Real.cos (Real.pi * (1 / 2 - 0)) = 0 := by
    have e : Real.pi * (1 / 2 - 0) = Real.pi / 2 := by ring
    rw [e, hcos]
  constructor
  · intro p hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rw [greenFun_sq_pos_delta1_zero hpi]
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [sub_self, abs_zero, hcos_pos_half]; ring
    · simp only [zero_sub, abs_neg, abs_one, hcos_neg_half, hcos_pos_half]; ring
    · simp only [sub_zero, abs_one, hcos_neg_half]; ring
    · simp only [sub_self, abs_zero, hcos_pos_half, hcos_neg_half]; ring
  · intro t ht s hs hnot
    rw [greenFun_sq_pos_delta1_zero hpi]
    refine mul_pos hpref ?_
    set d : ℝ := |t - s|
    have habs_lt : d < 1 := by
      dsimp [d]
      rw [abs_lt]
      constructor
      · by_contra hle
        push Not at hle
        have ht0 : t = 0 := le_antisymm (by linarith [hs.2]) ht.1
        have hs1 : s = 1 := le_antisymm hs.2 (by linarith)
        exact hnot (by simp [ht0, hs1])
      · by_contra hle
        push Not at hle
        have hs0 : s = 0 := le_antisymm (by linarith [ht.2]) hs.1
        have ht1 : t = 1 := le_antisymm ht.2 (by linarith)
        exact hnot (by simp [ht1, hs0])
    have habs_nonneg : 0 ≤ d := abs_nonneg _
    have hcos_nonneg_d : 0 ≤ Real.cos (Real.pi * (1 / 2 - d)) := by
      have heq : Real.cos (Real.pi * (1 / 2 - d)) = Real.cos (Real.pi * |1 / 2 - d|) := by
        rcases le_total (1 / 2 : ℝ) d with hle | hle
        · rw [abs_of_nonpos (by linarith), ← Real.cos_neg]; congr 1; ring
        · rw [abs_of_nonneg (by linarith)]
      rw [heq]
      have harg_nonneg : 0 ≤ Real.pi * |1 / 2 - d| := by positivity
      have harg_le : Real.pi * |1 / 2 - d| ≤ Real.pi / 2 := by
        have : |1 / 2 - d| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, harg_le⟩
    have hcos_nonneg_t : 0 ≤ Real.cos (Real.pi * (1 / 2 - t)) := by
      have heq : Real.cos (Real.pi * (1 / 2 - t)) = Real.cos (Real.pi * |1 / 2 - t|) := by
        rcases le_total (1 / 2 : ℝ) t with hle | hle
        · rw [abs_of_nonpos (by linarith), ← Real.cos_neg]; congr 1; ring
        · rw [abs_of_nonneg (by linarith)]
      rw [heq]
      have harg_nonneg : 0 ≤ Real.pi * |1 / 2 - t| := by positivity
      have harg_le : Real.pi * |1 / 2 - t| ≤ Real.pi / 2 := by
        have : |1 / 2 - t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
        nlinarith
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, harg_le⟩
    rcases eq_or_lt_of_le habs_nonneg with hd0 | hd_pos
    · have hts : t = s := sub_eq_zero.mp (abs_eq_zero.mp hd0.symm)
      subst hts
      have ht0 : t ≠ 0 := fun h0 ↦ hnot (by simp [h0])
      have ht1 : t ≠ 1 := fun h1 ↦ hnot (by simp [h1])
      have ht_gt0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
      have hcos_pos_t : 0 < Real.cos (Real.pi * (1 / 2 - t)) := by
        have heq : Real.cos (Real.pi * (1 / 2 - t)) = Real.cos (Real.pi * |1 / 2 - t|) := by
          rcases le_total (1 / 2 : ℝ) t with hle | hle
          · rw [abs_of_nonpos (by linarith), ← Real.cos_neg]; congr 1; ring
          · rw [abs_of_nonneg (by linarith)]
        rw [heq]
        have harg_nonneg : 0 ≤ Real.pi * |1 / 2 - t| := by positivity
        have harg_lt : Real.pi * |1 / 2 - t| < Real.pi / 2 := by
          have : |1 / 2 - t| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
          nlinarith
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith, harg_lt⟩
      nlinarith
    · have hcos_pos_d : 0 < Real.cos (Real.pi * (1 / 2 - d)) := by
        have heq : Real.cos (Real.pi * (1 / 2 - d)) = Real.cos (Real.pi * |1 / 2 - d|) := by
          rcases le_total (1 / 2 : ℝ) d with hle | hle
          · rw [abs_of_nonpos (by linarith), ← Real.cos_neg]; congr 1; ring
          · rw [abs_of_nonneg (by linarith)]
        rw [heq]
        have harg_nonneg : 0 ≤ Real.pi * |1 / 2 - d| := by positivity
        have harg_lt : Real.pi * |1 / 2 - d| < Real.pi / 2 := by
          have : |1 / 2 - d| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
          nlinarith
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith, harg_lt⟩
      nlinarith

/-- Erratum counterexample for Lemma 4.4 items 2–3 (`Cabada-Somoza-Yousfi.tex:422-423`):
at `M = π²` and `δ₂ = 0`, `G_{π², 0, 0}` vanishes at `(0, 0)` (refuting `M ≤ π²` in item 2)
and also vanishes at `(1/2, 1/2) ∉ {(0, 0), (0, 1), (1, 0), (1, 1)}` (refuting `0 ≤ δ₂` in
item 3). -/
public theorem erratum_lemma4_4_counterexample :
    greenFun (Real.pi ^ 2) 0 0 0 0 = 0 ∧
    greenFun (Real.pi ^ 2) 0 0 (1 / 2) (1 / 2) = 0 ∧
    ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∉ ({(0, 0), (0, 1), (1, 0), (1, 1)} : Set (ℝ × ℝ)) := by
  have hcos_half : Real.cos (Real.pi * (1 / 2 - 0)) = 0 := by
    have e : Real.pi * (1 / 2 - 0) = Real.pi / 2 := by ring
    rw [e, Real.cos_pi_div_two]
  refine ⟨?_, ?_, by norm_num⟩
  · rw [greenFun_sq_pos_delta1_zero Real.pi_pos]
    simp only [sub_self, abs_zero, hcos_half]; ring
  · rw [greenFun_sq_pos_delta1_zero Real.pi_pos]
    simp only [sub_self, abs_zero, hcos_half]; ring

/-! ### 4. Sharp Constant-Sign Characterizations for `δ₁ = 0` (Theorems 4.5–4.10) -/

/-- Strict positivity of `G_{m², 0, δ₂}` for `m ∈ (0, π)` and `δ₂ ≤ 0` (Theorem 4.5,
). -/
public theorem greenFun_delta1_zero_pos_iff_of_pos {m δ₂ : ℝ}
    (hm0 : 0 < m) (hmpi : m < Real.pi) (hδ₂ : δ₂ ≤ 0) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < greenFun (m ^ 2) 0 δ₂ t s) ↔
      -(m ^ 2 * Real.cos (m / 2)) / (1 - Real.cos (m / 2)) < δ₂ := by
  have hsin : 0 < Real.sin (m / 2) := sin_half_pos_of_lt_pi hm0 hmpi
  have hcos : 0 < Real.cos (m / 2) := cos_half_pos_of_lt_pi hm0 hmpi
  have hcos1 : Real.cos (m / 2) < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (m / 2), sq_pos_of_pos hsin]
  have hsub : 0 < 1 - Real.cos (m / 2) := by linarith
  have hpref : 0 < 1 / (2 * m * Real.sin (m / 2)) := by positivity
  have hmd : 0 < m ^ 2 - δ₂ := by nlinarith [sq_pos_of_pos hm0]
  constructor
  · intro hpos
    have hmid := hpos (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [greenFun_sq_pos_delta1_zero hm0] at hmid
    have hfac : 0 < Real.cos (m / 2) + δ₂ / (m ^ 2 - δ₂) := by
      have := pos_of_mul_pos_right hmid hpref.le
      simpa [div_eq_mul_inv] using this
    rw [div_lt_iff₀ hsub]
    have hmul : 0 < (Real.cos (m / 2) + δ₂ / (m ^ 2 - δ₂)) * (m ^ 2 - δ₂) :=
      mul_pos hfac hmd
    have hsimp : (Real.cos (m / 2) + δ₂ / (m ^ 2 - δ₂)) * (m ^ 2 - δ₂) =
        (m ^ 2 - δ₂) * Real.cos (m / 2) + δ₂ := by
      field_simp [hmd.ne']
    linarith
  · intro hgt t ht s hs
    rw [greenFun_sq_pos_delta1_zero hm0]
    refine mul_pos hpref ?_
    have habs : |t - s| ∈ Icc (0 : ℝ) 1 :=
      ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩⟩
    have hb1 := trig_half_shift_bounds hm0 hmpi habs
    have hb2 := trig_half_shift_bounds hm0 hmpi ht
    have hquot : δ₂ / (m ^ 2 - δ₂) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hδ₂ hmd.le
    rw [div_lt_iff₀ hsub] at hgt
    have hnum : 0 < Real.cos (m / 2) + δ₂ / (m ^ 2 - δ₂) := by
      have htop : 0 < (m ^ 2 - δ₂) * Real.cos (m / 2) + δ₂ := by linarith
      have hdiv : 0 < ((m ^ 2 - δ₂) * Real.cos (m / 2) + δ₂) / (m ^ 2 - δ₂) :=
        div_pos htop hmd
      have heq : ((m ^ 2 - δ₂) * Real.cos (m / 2) + δ₂) / (m ^ 2 - δ₂) =
          Real.cos (m / 2) + δ₂ / (m ^ 2 - δ₂) := by
        field_simp [hmd.ne']
      linarith
    nlinarith

/-- Strict negativity of `G_{-m², 0, δ₂}` for `m > 0` and `δ₂ ≥ 0` (Theorem 4.6,
). -/
public theorem greenFun_delta1_zero_neg_iff_of_neg {m δ₂ : ℝ}
    (hm : 0 < m) (hδ₂ : 0 ≤ δ₂) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun (-(m ^ 2)) 0 δ₂ t s < 0) ↔
      δ₂ < 2 * m ^ 2 * Real.exp (m / 2) / (1 + Real.exp m - 2 * Real.exp (m / 2)) := by
  have hsh : 0 < Real.sinh (m / 2) := sinh_half_pos hm
  have hch : 1 < Real.cosh (m / 2) := Real.one_lt_cosh.mpr (by linarith)
  have hpref : 0 < 1 / (2 * m * Real.sinh (m / 2)) := by positivity
  have hmd : 0 < m ^ 2 + δ₂ := by nlinarith [sq_pos_of_pos hm]
  have hexp_den : 0 < 1 + Real.exp m - 2 * Real.exp (m / 2) := one_add_exp_sub_two_exp_half_pos hm
  have hbound_eq :
      2 * m ^ 2 * Real.exp (m / 2) / (1 + Real.exp m - 2 * Real.exp (m / 2)) =
        m ^ 2 / (Real.cosh (m / 2) - 1) := by
    rw [cosh_half_sub_one_eq_exp]
    have hexp_pos : Real.exp (m / 2) ≠ 0 := Real.exp_ne_zero _
    have hden0 : 1 + Real.exp m - 2 * Real.exp (m / 2) ≠ 0 := hexp_den.ne'
    field_simp
  rw [hbound_eq]
  have hsub : 0 < Real.cosh (m / 2) - 1 := by linarith
  constructor
  · intro hneg
    have hpt := hneg 0 ⟨le_rfl, zero_le_one⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [greenFun_neg_sq_delta1_zero hm] at hpt
    have hfac : -1 + (δ₂ / (m ^ 2 + δ₂)) * Real.cosh (m / 2) < 0 := by
      have := neg_of_mul_neg_right hpt hpref.le
      simpa [div_eq_mul_inv] using this
    rw [lt_div_iff₀ hsub]
    have hmul : (-1 + (δ₂ / (m ^ 2 + δ₂)) * Real.cosh (m / 2)) * (m ^ 2 + δ₂) < 0 :=
      mul_neg_of_neg_of_pos hfac hmd
    have hsimp : (-1 + (δ₂ / (m ^ 2 + δ₂)) * Real.cosh (m / 2)) * (m ^ 2 + δ₂) =
        δ₂ * (Real.cosh (m / 2) - 1) - m ^ 2 := by
      field_simp [hmd.ne']; ring
    linarith
  · intro hlt t ht s _
    rw [greenFun_neg_sq_delta1_zero hm]
    refine mul_neg_of_pos_of_neg hpref ?_
    have h1 : 1 ≤ Real.cosh (m * (1 / 2 - |t - s|)) := Real.one_le_cosh _
    have hb := hyp_half_shift_bounds hm ht
    have hquot : 0 ≤ δ₂ / (m ^ 2 + δ₂) := div_nonneg hδ₂ hmd.le
    rw [lt_div_iff₀ hsub] at hlt
    have htop : -1 + (δ₂ / (m ^ 2 + δ₂)) * Real.cosh (m / 2) < 0 := by
      have hnum : δ₂ * (Real.cosh (m / 2) - 1) - m ^ 2 < 0 := by linarith
      have hdiv : (δ₂ * (Real.cosh (m / 2) - 1) - m ^ 2) / (m ^ 2 + δ₂) < 0 :=
        div_neg_of_neg_of_pos hnum hmd
      have heq : (δ₂ * (Real.cosh (m / 2) - 1) - m ^ 2) / (m ^ 2 + δ₂) =
          -1 + (δ₂ / (m ^ 2 + δ₂)) * Real.cosh (m / 2) := by
        field_simp [hmd.ne']; ring
      linarith
    nlinarith

/-- Strict negativity of `G_{0, 0, δ₂}` on `[0, 1] × [0, 1]` (Theorem 4.7,
`Cabada-Somoza-Yousfi.tex:474-476`). -/
public theorem greenFun_zero_delta1_zero_neg_iff (δ₂ : ℝ) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun 0 0 δ₂ t s < 0) ↔
      0 < δ₂ ∧ δ₂ < 8 := by
  constructor
  · intro hneg
    have hδ₂ : δ₂ ≠ 0 := by
      intro h0
      have hpt := hneg 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩
      rw [h0, greenFun_zero, greenFunZero_def] at hpt
      simp at hpt
    have h00 := hneg 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩
    have h0h := hneg 0 ⟨le_rfl, zero_le_one⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [greenFun_zero, greenFunZero_zero_eq_abs hδ₂] at h00 h0h
    norm_num at h00 h0h
    have hpos : 0 < δ₂ := by
      by_contra hle
      push Not at hle
      have hlt : δ₂ < 0 := lt_of_le_of_ne hle hδ₂
      have heq : -1 / δ₂ = 1 / (-δ₂) := by ring
      have hinv_pos : 0 < 1 / (-δ₂) := div_pos zero_lt_one (by linarith)
      linarith
    refine ⟨hpos, ?_⟩
    have heq : -1 / δ₂ = -(1 / δ₂) := by ring
    have hinv : 1 / 8 < 1 / δ₂ := by linarith
    rwa [one_div_lt_one_div (by norm_num) hpos] at hinv
  · rintro ⟨hpos, hlt⟩ t ht s hs
    rw [greenFun_zero, greenFunZero_zero_eq_abs hpos.ne']
    have habs : |t - s| ∈ Icc (0 : ℝ) 1 :=
      ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩⟩
    have h1 : |t - s| * (1 - |t - s|) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (|t - s| - 1 / 2)]
    have h2 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    have hinv : 1 / 8 < 1 / δ₂ := one_div_lt_one_div_of_lt hpos hlt
    have heq : -1 / δ₂ = -(1 / δ₂) := by ring
    linarith

/-- Strict positivity of `G_{0, 0, δ₂}` on `[0, 1] × [0, 1]` (Theorem 4.8,
`Cabada-Somoza-Yousfi.tex:486-488`). -/
public theorem greenFun_zero_delta1_zero_pos_iff (δ₂ : ℝ) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < greenFun 0 0 δ₂ t s) ↔
      -8 < δ₂ ∧ δ₂ < 0 := by
  constructor
  · intro hpos
    have hδ₂ : δ₂ ≠ 0 := by
      intro h0
      have hpt := hpos 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩
      rw [h0, greenFun_zero, greenFunZero_def] at hpt
      simp at hpt
    have h00 := hpos 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩
    have hhh := hpos (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [greenFun_zero, greenFunZero_zero_eq_abs hδ₂] at h00 hhh
    norm_num at h00 hhh
    have hneg : δ₂ < 0 := by
      by_contra hle
      push Not at hle
      have hgt : 0 < δ₂ := lt_of_le_of_ne hle hδ₂.symm
      have : -1 / δ₂ < 0 := div_neg_of_neg_of_pos (by norm_num) hgt
      linarith
    refine ⟨?_, hneg⟩
    have heq : -1 / δ₂ = 1 / (-δ₂) := by ring
    have hinv : 1 / 8 < 1 / (-δ₂) := by linarith
    rw [one_div_lt_one_div (by norm_num) (by linarith)] at hinv
    linarith
  · rintro ⟨hgt, hneg⟩ t ht s hs
    rw [greenFun_zero, greenFunZero_zero_eq_abs hneg.ne]
    have habs : 0 ≤ |t - s| * (1 - |t - s|) :=
      mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (abs_le.mpr ⟨by linarith [ht.1, hs.2],
        by linarith [ht.2, hs.1]⟩))
    have h2 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hinv : 1 / 8 < -1 / δ₂ := by
      have : -1 / δ₂ = 1 / (-δ₂) := by ring
      rw [this]
      exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
    linarith

/-- Strict negativity of `G_{m², 0, δ₂}` for `m ∈ (0, π)` (Theorem 4.9,
). -/
public theorem greenFun_delta1_zero_neg_iff_of_pos {m δ₂ : ℝ}
    (hm0 : 0 < m) (hmpi : m < Real.pi) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun (m ^ 2) 0 δ₂ t s < 0) ↔
      m ^ 2 < δ₂ ∧ δ₂ < m ^ 2 / (1 - Real.cos (m / 2)) := by
  have hsin : 0 < Real.sin (m / 2) := sin_half_pos_of_lt_pi hm0 hmpi
  have hcos : 0 < Real.cos (m / 2) := cos_half_pos_of_lt_pi hm0 hmpi
  have hcos1 : Real.cos (m / 2) < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (m / 2), sq_pos_of_pos hsin]
  have hsub : 0 < 1 - Real.cos (m / 2) := by linarith
  have hpref : 0 < 1 / (2 * m * Real.sin (m / 2)) := by positivity
  constructor
  · intro hneg
    have hpt := hneg 0 ⟨le_rfl, zero_le_one⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [greenFun_sq_pos_delta1_zero hm0] at hpt
    have hfac : 1 + (δ₂ / (m ^ 2 - δ₂)) * Real.cos (m / 2) < 0 := by
      have := neg_of_mul_neg_right hpt hpref.le
      simpa [div_eq_mul_inv] using this
    have hmd_neg : m ^ 2 - δ₂ < 0 := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with h0 | hpos
      · rw [← h0, div_zero, zero_mul, add_zero] at hfac; linarith
      · have hmul : (1 + (δ₂ / (m ^ 2 - δ₂)) * Real.cos (m / 2)) * (m ^ 2 - δ₂) < 0 :=
          mul_neg_of_neg_of_pos hfac hpos
        have hsimp : (1 + (δ₂ / (m ^ 2 - δ₂)) * Real.cos (m / 2)) * (m ^ 2 - δ₂) =
            m ^ 2 - δ₂ * (1 - Real.cos (m / 2)) := by
          field_simp [hpos.ne']; ring
        have h1 : m ^ 2 < δ₂ * (1 - Real.cos (m / 2)) := by linarith
        have h2 : δ₂ * (1 - Real.cos (m / 2)) < δ₂ * 1 := by
          have hδ_pos : 0 < δ₂ := by nlinarith [sq_pos_of_pos hm0]
          nlinarith
        linarith
    refine ⟨by linarith, ?_⟩
    rw [lt_div_iff₀ hsub]
    have hmul : 0 < (1 + (δ₂ / (m ^ 2 - δ₂)) * Real.cos (m / 2)) * (m ^ 2 - δ₂) :=
      mul_pos_of_neg_of_neg hfac hmd_neg
    have hsimp : (1 + (δ₂ / (m ^ 2 - δ₂)) * Real.cos (m / 2)) * (m ^ 2 - δ₂) =
        m ^ 2 - δ₂ * (1 - Real.cos (m / 2)) := by
      field_simp [hmd_neg.ne]; ring
    linarith
  · rintro ⟨hgt, hlt⟩ t ht s _
    rw [greenFun_sq_pos_delta1_zero hm0]
    refine mul_neg_of_pos_of_neg hpref ?_
    have h1 : Real.cos (m * (1 / 2 - |t - s|)) ≤ 1 := Real.cos_le_one _
    have hb := trig_half_shift_bounds hm0 hmpi ht
    have hmd_neg : m ^ 2 - δ₂ < 0 := by linarith
    have hδ_pos : 0 < δ₂ := lt_trans (sq_pos_of_pos hm0) hgt
    have hquot : δ₂ / (m ^ 2 - δ₂) < 0 := div_neg_of_pos_of_neg hδ_pos hmd_neg
    rw [lt_div_iff₀ hsub] at hlt
    have htop : 1 + (δ₂ / (m ^ 2 - δ₂)) * Real.cos (m / 2) < 0 := by
      have hnum : 0 < m ^ 2 - δ₂ * (1 - Real.cos (m / 2)) := by linarith
      have hdiv : (m ^ 2 - δ₂ * (1 - Real.cos (m / 2))) / (m ^ 2 - δ₂) < 0 :=
        div_neg_of_pos_of_neg hnum hmd_neg
      have heq : (m ^ 2 - δ₂ * (1 - Real.cos (m / 2))) / (m ^ 2 - δ₂) =
          1 + (δ₂ / (m ^ 2 - δ₂)) * Real.cos (m / 2) := by
        field_simp [hmd_neg.ne]; ring
      linarith
    nlinarith

/-- Strict positivity of `G_{-m², 0, δ₂}` for `m > 0` (Theorem 4.10, ,
repaired with the necessary upper bound `δ₂ < -m²` from the preceding narrative line). -/
public theorem greenFun_delta1_zero_pos_iff_of_neg {m δ₂ : ℝ} (hm : 0 < m) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < greenFun (-(m ^ 2)) 0 δ₂ t s) ↔
      -(m ^ 2 * (1 + Real.exp m)) / (1 + Real.exp m - 2 * Real.exp (m / 2)) < δ₂ ∧
        δ₂ < -(m ^ 2) := by
  have hsh : 0 < Real.sinh (m / 2) := sinh_half_pos hm
  have hch : 1 < Real.cosh (m / 2) := Real.one_lt_cosh.mpr (by linarith)
  have hpref : 0 < 1 / (2 * m * Real.sinh (m / 2)) := by positivity
  have hexp_den : 0 < 1 + Real.exp m - 2 * Real.exp (m / 2) := one_add_exp_sub_two_exp_half_pos hm
  have hbound_eq :
      -(m ^ 2 * (1 + Real.exp m)) / (1 + Real.exp m - 2 * Real.exp (m / 2)) =
        -(m ^ 2 * Real.cosh (m / 2)) / (Real.cosh (m / 2) - 1) := by
    have hr := cosh_half_div_sub_one_eq_exp (m := m)
    have h1 : -(m ^ 2 * (1 + Real.exp m)) / (1 + Real.exp m - 2 * Real.exp (m / 2)) =
        -(m ^ 2) * ((1 + Real.exp m) / (1 + Real.exp m - 2 * Real.exp (m / 2))) := by ring
    have h2 : -(m ^ 2 * Real.cosh (m / 2)) / (Real.cosh (m / 2) - 1) =
        -(m ^ 2) * (Real.cosh (m / 2) / (Real.cosh (m / 2) - 1)) := by ring
    rw [h1, h2, hr]
  rw [hbound_eq]
  have hsub : 0 < Real.cosh (m / 2) - 1 := by linarith
  constructor
  · intro hpos
    have hmid := hpos (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [greenFun_neg_sq_delta1_zero hm] at hmid
    have hfac : 0 < -Real.cosh (m / 2) + δ₂ / (m ^ 2 + δ₂) := by
      have := pos_of_mul_pos_right hmid hpref.le
      simpa [div_eq_mul_inv] using this
    have hmd_neg : m ^ 2 + δ₂ < 0 := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with h0 | hpos_den
      · rw [← h0, div_zero, add_zero] at hfac; linarith
      · have hmul : 0 < (-Real.cosh (m / 2) + δ₂ / (m ^ 2 + δ₂)) * (m ^ 2 + δ₂) :=
          mul_pos hfac hpos_den
        have hsimp : (-Real.cosh (m / 2) + δ₂ / (m ^ 2 + δ₂)) * (m ^ 2 + δ₂) =
            δ₂ - (m ^ 2 + δ₂) * Real.cosh (m / 2) := by
          field_simp [hpos_den.ne']; ring
        have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
        nlinarith
    refine ⟨?_, by linarith⟩
    rw [div_lt_iff₀ hsub]
    have hmul : (-Real.cosh (m / 2) + δ₂ / (m ^ 2 + δ₂)) * (m ^ 2 + δ₂) < 0 :=
      mul_neg_of_pos_of_neg hfac hmd_neg
    have hsimp : (-Real.cosh (m / 2) + δ₂ / (m ^ 2 + δ₂)) * (m ^ 2 + δ₂) =
        δ₂ * (1 - Real.cosh (m / 2)) - m ^ 2 * Real.cosh (m / 2) := by
      field_simp [hmd_neg.ne]; ring
    linarith
  · rintro ⟨hgt, hlt⟩ t ht s hs
    rw [greenFun_neg_sq_delta1_zero hm]
    refine mul_pos hpref ?_
    have habs : |t - s| ∈ Icc (0 : ℝ) 1 :=
      ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩⟩
    have hb1 := hyp_half_shift_bounds hm habs
    have hb2 := hyp_half_shift_bounds hm ht
    have hmd_neg : m ^ 2 + δ₂ < 0 := by linarith
    have hδ_neg : δ₂ < 0 := by linarith [sq_pos_of_pos hm]
    have hquot : 0 < δ₂ / (m ^ 2 + δ₂) := div_pos_of_neg_of_neg hδ_neg hmd_neg
    rw [div_lt_iff₀ hsub] at hgt
    have hbot : 0 < -Real.cosh (m / 2) + δ₂ / (m ^ 2 + δ₂) := by
      have hnum : δ₂ * (1 - Real.cosh (m / 2)) - m ^ 2 * Real.cosh (m / 2) < 0 := by linarith
      have hdiv : 0 < (δ₂ * (1 - Real.cosh (m / 2)) - m ^ 2 * Real.cosh (m / 2)) / (m ^ 2 + δ₂) :=
        div_pos_of_neg_of_neg hnum hmd_neg
      have heq : (δ₂ * (1 - Real.cosh (m / 2)) - m ^ 2 * Real.cosh (m / 2)) / (m ^ 2 + δ₂) =
          -Real.cosh (m / 2) + δ₂ / (m ^ 2 + δ₂) := by
        field_simp [hmd_neg.ne]; ring
      linarith
    nlinarith

/-- Explicit counterexample to the literal statement of Theorem 4.10
when the upper constraint `δ₂ < -m²` is omitted: at `m = 1` and `δ₂ = 0`, the lower inequality
`-(m²(1 + e^m)) / (1 + e^m - 2 e^{m/2}) < δ₂` holds, yet `G_{-1, 0, 0}(0, 0) < 0`. -/
public theorem erratum_thm4_10_counterexample :
    let m : ℝ := 1
    let δ₂ : ℝ := 0
    0 < m ∧
      -(m ^ 2 * (1 + Real.exp m)) / (1 + Real.exp m - 2 * Real.exp (m / 2)) < δ₂ ∧
      greenFun (-(m ^ 2)) 0 δ₂ 0 0 < 0 := by
  dsimp only
  have hm : (0 : ℝ) < 1 := zero_lt_one
  have hden : 0 < 1 + Real.exp 1 - 2 * Real.exp (1 / 2) := one_add_exp_sub_two_exp_half_pos hm
  refine ⟨hm, ?_, ?_⟩
  · refine div_neg_of_neg_of_pos ?_ hden
    have hexp : 0 < Real.exp 1 := Real.exp_pos 1
    linarith
  · rw [greenFun_neg_sq_delta1_zero hm]
    have hsh : 0 < Real.sinh (1 / 2) := sinh_half_pos hm
    have hpref : 0 < 1 / (2 * 1 * Real.sinh (1 / 2)) := by positivity
    refine mul_neg_of_pos_of_neg hpref ?_
    simp only [sub_self, abs_zero, sub_zero, zero_div, zero_mul, add_zero, neg_lt_zero]
    exact Real.cosh_pos _

end Papers.arxiv_2201_09843
