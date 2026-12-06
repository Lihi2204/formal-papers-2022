module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Thiparat Chotibut,
   Fryderyk Falniowski, Michal Misiurewicz, Georgios Piliouras, "Unpredictable dynamics in
   congestion games: memory loss can prevent chaos", arXiv:2201.10992 (v1),
   https://arxiv.org/abs/2201.10992. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10992.ConjugateMap

import PaperLib.Dynamics.Interval.Schwarzian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unique Fixed Point and Global Attraction for the Conjugate EWA Map

This module establishes the existence, uniqueness, symmetries, critical-point localization, and
global attraction theory for the unique fixed point $\overline{y}$ of the conjugate EWA map
`ewaConjugateMap a b σ` from `arXiv:2201.10992v1`:

1. **Unique fixed point $\overline{y}$**: definition of `ewaConjugateFixedPt a b σ`, existence on
   $[-b / \sigma, (1 - b) / \sigma]$ for $\sigma > 0$ (and closed form at $\sigma = 0$), global
   uniqueness and sign characterization via strict antitonicity of $y \mapsto F(y) - y$, exact
   values at $\sigma = 0$ and $b = 1 / 2$, reflection symmetry
   $\overline{y}(a, 1 - b, \sigma) = -\overline{y}(a, b, \sigma)$, and critical-interval
   localization $c_- < \overline{y} < c_+$ when $F'(\overline{y}) < 0$.
2. **Half-line global attraction (Lemma 4.8)**: convergence of trajectories staying below or
   above $\overline{y}$, and reduction of global attraction on $\mathbb{R}$ to attraction of
   $(-\infty, \overline{y})$ or $(\overline{y}, \infty)$.
3. **Local-to-global attraction under negative Schwarzian (Lemma 4.9)**: any locally
   attracting fixed point $\overline{y}$ for $a > 0$, $b \in (0, 1)$, and $\sigma \in [0, 1]$
   is globally attracting on $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2201_10992.ewaConjugateFixedPt`,
  `Papers.arxiv_2201_10992.ewaConjugateFixedPt_def`,
  `Papers.arxiv_2201_10992.ewaConjugateFixedPt_apply`,
  `Papers.arxiv_2201_10992.ewaConjugateMap_fixedPt`,
  `Papers.arxiv_2201_10992.ewaConjugateMap_eq_self_iff`,
  `Papers.arxiv_2201_10992.lt_ewaConjugateMap_iff`,
  `Papers.arxiv_2201_10992.ewaConjugateMap_lt_iff`,
  `Papers.arxiv_2201_10992.ewaConjugateFixedPt_sigma_zero`,
  `Papers.arxiv_2201_10992.ewaConjugateFixedPt_inv_two`,
  `Papers.arxiv_2201_10992.ewaConjugateFixedPt_half`,
  `Papers.arxiv_2201_10992.ewaConjugateFixedPt_one_sub`,
  `Papers.arxiv_2201_10992.ewaConjugateFixedPt_mem_Ioo_crit`.
- `Papers.arxiv_2201_10992.ewaConjugateMap_sigma_one_mem_Ioo`,
  `Papers.arxiv_2201_10992.ewaConjugateMap_lt_one_sub_of_lt`,
  `Papers.arxiv_2201_10992.neg_lt_ewaConjugateMap_of_gt`.
- `Papers.arxiv_2201_10992.tendsto_iterate_ewaConjugateMap_of_lt`,
  `Papers.arxiv_2201_10992.tendsto_iterate_ewaConjugateMap_of_gt`,
  `Papers.arxiv_2201_10992.tendsto_iterate_ewaConjugateMap_of_Iio_attracted`,
  `Papers.arxiv_2201_10992.tendsto_iterate_ewaConjugateMap_of_Ioi_attracted`,
  `Papers.arxiv_2201_10992.tendsto_iterate_ewaConjugateMap_of_isAttracting`.

## Source correspondence

- `arXiv:2201.10992v1`:
  - Lemma 4.8: `ewaConjugateFixedPt`, `ewaConjugateMap_fixedPt`,
    `ewaConjugateMap_eq_self_iff`, `lt_ewaConjugateMap_iff`, `ewaConjugateMap_lt_iff`,
    `tendsto_iterate_ewaConjugateMap_of_lt`, `tendsto_iterate_ewaConjugateMap_of_gt`,
    `tendsto_iterate_ewaConjugateMap_of_Iio_attracted`,
    `tendsto_iterate_ewaConjugateMap_of_Ioi_attracted`.
  - Lemma 4.9: `ewaConjugateFixedPt_mem_Ioo_crit`,
    `tendsto_iterate_ewaConjugateMap_of_isAttracting`.
  - Remark 4.1 and reflection symmetry: `ewaConjugateFixedPt_sigma_zero`,
    `ewaConjugateFixedPt_half`, `ewaConjugateFixedPt_one_sub`.
-/

public section

namespace Papers.arxiv_2201_10992

open Dynamics Filter Function Set Topology

section FixedPoint

private lemma exp_add_one_pos (z : ℝ) : 0 < Real.exp z + 1 := by
  linarith [Real.exp_pos z]

private lemma exists_ewaConjugateMap_fixedPt {a b σ : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1)
    (hσ : 0 ≤ σ) : ∃ y : ℝ, ewaConjugateMap a b σ y = y := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · refine ⟨(1 / a) * Real.log ((1 - b) / b), ?_⟩
    simp only [ewaConjugateMap_apply]
    have ha_ne : a ≠ 0 := ha.ne'
    have hquot_pos : 0 < (1 - b) / b := div_pos (by linarith [hb.2]) hb.1
    have hmul : a * (1 / a * Real.log ((1 - b) / b)) = Real.log ((1 - b) / b) := by field_simp
    rw [hmul, Real.exp_log hquot_pos]
    have hb_ne : b ≠ 0 := hb.1.ne'
    field_simp; ring
  · have hu_lt : -b / σ < (1 - b) / σ := div_lt_div_of_pos_right (by linarith [hb.1, hb.2]) hσ_pos
    have hσ_ne : σ ≠ 0 := hσ_pos.ne'
    have hfu : -b / σ ≤ ewaConjugateMap a b σ (-b / σ) := by
      simp only [ewaConjugateMap_apply]
      have hpos : 0 < 1 / (Real.exp (a * (-b / σ)) + 1) := one_div_pos.mpr (exp_add_one_pos _)
      have hlin : (1 - σ) * (-b / σ) - b = -b / σ := by field_simp; ring
      linarith
    have hfv : ewaConjugateMap a b σ ((1 - b) / σ) ≤ (1 - b) / σ := by
      simp only [ewaConjugateMap_apply]
      have hlt : 1 / (Real.exp (a * ((1 - b) / σ)) + 1) < 1 := by
        rw [div_lt_iff₀ (exp_add_one_pos _)]
        linarith [Real.exp_pos (a * ((1 - b) / σ))]
      have hlin : (1 - σ) * ((1 - b) / σ) - b = (1 - b) / σ - 1 := by field_simp; ring
      linarith
    obtain ⟨y, _, hy⟩ := exists_mem_Icc_isFixedPt
      (continuous_ewaConjugateMap a b σ).continuousOn hu_lt.le hfu hfv
    exact ⟨y, hy⟩

/-- The unique fixed point $\overline{y} \in \mathbb{R}$ of `ewaConjugateMap a b σ` when
$a > 0$, $b \in (0, 1)$, and $\sigma \ge 0$ (and $0$ otherwise). -/
@[nolint defsWithUnderscore]
noncomputable def ewaConjugateFixedPt (a b σ : ℝ) : ℝ := by
  classical
  exact if 0 < a ∧ b ∈ Ioo 0 1 ∧ 0 ≤ σ then
    invFun (fun y : ℝ ↦ ewaConjugateMap a b σ y - y) 0
  else 0

/-- Definitional unfolding of `ewaConjugateFixedPt`. -/
theorem ewaConjugateFixedPt_def :
    ewaConjugateFixedPt = fun a b σ : ℝ ↦ by
      classical
      exact if 0 < a ∧ b ∈ Ioo 0 1 ∧ 0 ≤ σ then
        invFun (fun y : ℝ ↦ ewaConjugateMap a b σ y - y) 0
      else 0 := by rfl

/-- Pointwise evaluation formula for `ewaConjugateFixedPt`. -/
theorem ewaConjugateFixedPt_apply (a b σ : ℝ) :
    ewaConjugateFixedPt a b σ = by
      classical
      exact if 0 < a ∧ b ∈ Ioo 0 1 ∧ 0 ≤ σ then
        invFun (fun y : ℝ ↦ ewaConjugateMap a b σ y - y) 0
      else 0 := by rfl

/-- When $a > 0$, $b \in (0, 1)$, and $\sigma \ge 0$, `ewaConjugateFixedPt a b σ` is a fixed
point of `ewaConjugateMap a b σ`. -/
theorem ewaConjugateMap_fixedPt {a b σ : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1) (hσ : 0 ≤ σ) :
    ewaConjugateMap a b σ (ewaConjugateFixedPt a b σ) = ewaConjugateFixedPt a b σ := by
  classical
  rw [ewaConjugateFixedPt_apply]
  split_ifs with h
  · obtain ⟨y, hy⟩ := exists_ewaConjugateMap_fixedPt ha hb hσ
    exact sub_eq_zero.mp
      (invFun_eq (f := fun z : ℝ ↦ ewaConjugateMap a b σ z - z) ⟨y, sub_eq_zero.mpr hy⟩)
  · exact absurd ⟨ha, hb, hσ⟩ h

private lemma strictAnti_ewaConjugateMap_sub_self {a b σ : ℝ} (ha : 0 < a) (hσ : 0 ≤ σ) :
    StrictAnti (fun y : ℝ ↦ ewaConjugateMap a b σ y - y) := by
  refine strictAntiOn_univ.mp (strictAntiOn_of_deriv_neg convex_univ
    ((continuous_ewaConjugateMap a b σ).sub continuous_id).continuousOn fun y _ ↦ ?_)
  rw [((hasDerivAt_ewaConjugateMap a b σ y).fun_sub (hasDerivAt_id' y)).deriv]
  have hpos : 0 < a * Real.exp (a * y) / (Real.exp (a * y) + 1) ^ 2 :=
    div_pos (mul_pos ha (Real.exp_pos (a * y))) (pow_pos (exp_add_one_pos (a * y)) 2)
  linarith

/-- Uniqueness characterization of the fixed point `ewaConjugateFixedPt a b σ`. -/
theorem ewaConjugateMap_eq_self_iff {a b σ y : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1)
    (hσ : 0 ≤ σ) :
    ewaConjugateMap a b σ y = y ↔ y = ewaConjugateFixedPt a b σ := by
  have hfix :
      ewaConjugateMap a b σ (ewaConjugateFixedPt a b σ) - ewaConjugateFixedPt a b σ = 0 :=
    sub_eq_zero.mpr (ewaConjugateMap_fixedPt ha hb hσ)
  rw [← sub_eq_zero, ← hfix, (strictAnti_ewaConjugateMap_sub_self ha hσ).injective.eq_iff]

/-- Below the fixed point $\overline{y}$, $F_{a,b,\sigma}(y) > y$, and conversely. -/
theorem lt_ewaConjugateMap_iff {a b σ y : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1) (hσ : 0 ≤ σ) :
    y < ewaConjugateMap a b σ y ↔ y < ewaConjugateFixedPt a b σ := by
  have hfix :
      ewaConjugateMap a b σ (ewaConjugateFixedPt a b σ) - ewaConjugateFixedPt a b σ = 0 :=
    sub_eq_zero.mpr (ewaConjugateMap_fixedPt ha hb hσ)
  rw [← sub_pos, ← hfix, (strictAnti_ewaConjugateMap_sub_self ha hσ).lt_iff_gt]

/-- Above the fixed point $\overline{y}$, $F_{a,b,\sigma}(y) < y$, and conversely. -/
theorem ewaConjugateMap_lt_iff {a b σ y : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1) (hσ : 0 ≤ σ) :
    ewaConjugateMap a b σ y < y ↔ ewaConjugateFixedPt a b σ < y := by
  have hfix :
      ewaConjugateMap a b σ (ewaConjugateFixedPt a b σ) - ewaConjugateFixedPt a b σ = 0 :=
    sub_eq_zero.mpr (ewaConjugateMap_fixedPt ha hb hσ)
  rw [← sub_neg, ← hfix, (strictAnti_ewaConjugateMap_sub_self ha hσ).lt_iff_gt]

/-- When $\sigma = 0$, the unique fixed point of `ewaConjugateMap a b 0` is
$\frac{1}{a} \log \frac{1 - b}{b}$. -/
@[simp]
theorem ewaConjugateFixedPt_sigma_zero {a b : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1) :
    ewaConjugateFixedPt a b 0 = (1 / a) * Real.log ((1 - b) / b) := by
  symm
  rw [← ewaConjugateMap_eq_self_iff ha hb le_rfl]
  simp only [ewaConjugateMap_apply]
  have ha_ne : a ≠ 0 := ha.ne'
  have hquot_pos : 0 < (1 - b) / b := div_pos (by linarith [hb.2]) hb.1
  have hmul : a * (1 / a * Real.log ((1 - b) / b)) = Real.log ((1 - b) / b) := by field_simp
  rw [hmul, Real.exp_log hquot_pos]
  have hb_ne : b ≠ 0 := hb.1.ne'
  field_simp; ring

/-- When $b = 2^{-1}$, the unique fixed point of `ewaConjugateMap a 2⁻¹ σ` is $0$. -/
@[simp]
theorem ewaConjugateFixedPt_inv_two {a σ : ℝ} (ha : 0 < a) (hσ : 0 ≤ σ) :
    ewaConjugateFixedPt a 2⁻¹ σ = 0 := by
  symm
  rw [← ewaConjugateMap_eq_self_iff ha ⟨by norm_num, by norm_num⟩ hσ, ewaConjugateMap_apply]
  norm_num

/-- When $b = 1 / 2$, the unique fixed point of `ewaConjugateMap a (1 / 2) σ` is $0$. -/
theorem ewaConjugateFixedPt_half {a σ : ℝ} (ha : 0 < a) (hσ : 0 ≤ σ) :
    ewaConjugateFixedPt a (1 / 2) σ = 0 := by
  rw [one_div]
  exact ewaConjugateFixedPt_inv_two ha hσ

/-- Reflection symmetry of the fixed point:
$\overline{y}(a, 1 - b, \sigma) = -\overline{y}(a, b, \sigma)$. -/
theorem ewaConjugateFixedPt_one_sub {a b σ : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1)
    (hσ : 0 ≤ σ) :
    ewaConjugateFixedPt a (1 - b) σ = -ewaConjugateFixedPt a b σ := by
  symm
  have hb' : 1 - b ∈ Ioo 0 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  rw [← ewaConjugateMap_eq_self_iff ha hb' hσ, ewaConjugateMap_one_sub_neg,
    ewaConjugateMap_fixedPt ha hb hσ]

/-- If $F'_{a,b,\sigma}(\overline{y}) < 0$ with $\sigma < 1$, then $\overline{y}$ lies strictly
between the two critical points $c_-$ and $c_+$. -/
theorem ewaConjugateFixedPt_mem_Ioo_crit {a b σ : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hderiv : deriv (ewaConjugateMap a b σ) (ewaConjugateFixedPt a b σ) < 0) :
    ewaConjugateFixedPt a b σ ∈ Ioo (ewaConjugateCritLeft a σ) (ewaConjugateCritRight a σ) := by
  set y0 := ewaConjugateFixedPt a b σ
  have hy0_fix : ewaConjugateMap a b σ y0 = y0 := ewaConjugateMap_fixedPt ha hb hσ0
  rw [← hy0_fix] at hderiv ⊢
  set y1 := ewaConjugateMap a b σ y0
  have haσ : 4 * (1 - σ) < a := by
    rw [deriv_ewaConjugateMap] at hderiv
    set t := Real.exp (a * y1)
    have ht1 : 0 < (t + 1) ^ 2 := pow_pos (exp_add_one_pos (a * y1)) 2
    have h4t : 4 * t ≤ (t + 1) ^ 2 := by linarith [sq_nonneg (t - 1)]
    have hdiv : a * t / (t + 1) ^ 2 ≤ a / 4 := by
      rw [div_le_div_iff₀ ht1 (by norm_num)]
      nlinarith
    linarith
  rw [deriv_ewaConjugateMap_factored ha hσ1 haσ.le] at hderiv
  have hden_pos : 0 < (Real.exp (a * y1) + 1) ^ 2 := pow_pos (exp_add_one_pos (a * y1)) 2
  have hnum_neg :
      (1 - σ) * (Real.exp (a * y1) - Real.exp (a * ewaConjugateCritLeft a σ)) *
        (Real.exp (a * y1) - Real.exp (a * ewaConjugateCritRight a σ)) < 0 := by
    by_contra! hnonneg
    exact hderiv.not_ge (div_nonneg hnonneg hden_pos.le)
  have hprod_neg :
      (Real.exp (a * y1) - Real.exp (a * ewaConjugateCritLeft a σ)) *
        (Real.exp (a * y1) - Real.exp (a * ewaConjugateCritRight a σ)) < 0 := by nlinarith
  have hle_crit : Real.exp (a * ewaConjugateCritLeft a σ) ≤
      Real.exp (a * ewaConjugateCritRight a σ) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (ewaConjugateCritLeft_le_critRight ha hσ1 haσ.le) ha.le)
  have hleft : Real.exp (a * ewaConjugateCritLeft a σ) < Real.exp (a * y1) := by
    by_contra! hle
    have h2 : Real.exp (a * y1) ≤ Real.exp (a * ewaConjugateCritRight a σ) := hle.trans hle_crit
    have hnonneg : 0 ≤ (Real.exp (a * y1) - Real.exp (a * ewaConjugateCritLeft a σ)) *
        (Real.exp (a * y1) - Real.exp (a * ewaConjugateCritRight a σ)) :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr h2)
    linarith
  have hright : Real.exp (a * y1) < Real.exp (a * ewaConjugateCritRight a σ) := by
    by_contra! hge
    have h1 : Real.exp (a * ewaConjugateCritLeft a σ) ≤ Real.exp (a * y1) := hle_crit.trans hge
    have hnonneg : 0 ≤ (Real.exp (a * y1) - Real.exp (a * ewaConjugateCritLeft a σ)) *
        (Real.exp (a * y1) - Real.exp (a * ewaConjugateCritRight a σ)) :=
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hge)
    linarith
  rw [Real.exp_lt_exp] at hleft hright
  exact ⟨lt_of_mul_lt_mul_left hleft ha.le, lt_of_mul_lt_mul_left hright ha.le⟩

/-- At $\sigma = 1$, every image `ewaConjugateMap a b 1 z` lies strictly in $(-b, 1 - b)$. -/
theorem ewaConjugateMap_sigma_one_mem_Ioo (a b z : ℝ) :
    ewaConjugateMap a b 1 z ∈ Ioo (-b) (1 - b) := by
  rw [ewaConjugateMap_apply]
  have hpos : 0 < 1 / (Real.exp (a * z) + 1) := one_div_pos.mpr (exp_add_one_pos (a * z))
  have hlt : 1 / (Real.exp (a * z) + 1) < 1 := by
    rw [div_lt_iff₀ (exp_add_one_pos (a * z))]
    linarith [Real.exp_pos (a * z)]
  exact ⟨by linarith, by linarith⟩

/-- For $\sigma \le 1$ and $z < 0$, $F_{a,b,\sigma}(z) < 1 - b$. -/
theorem ewaConjugateMap_lt_one_sub_of_lt {a b σ z : ℝ} (hσ : σ ≤ 1) (hz : z < 0) :
    ewaConjugateMap a b σ z < 1 - b := by
  rw [ewaConjugateMap_apply]
  have h1 : (1 - σ) * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hσ) hz.le
  have h2 : 1 / (Real.exp (a * z) + 1) < 1 := by
    rw [div_lt_iff₀ (exp_add_one_pos (a * z))]
    linarith [Real.exp_pos (a * z)]
  linarith

/-- For $\sigma \le 1$ and $z > 0$, $-b < F_{a,b,\sigma}(z)$. -/
theorem neg_lt_ewaConjugateMap_of_gt {a b σ z : ℝ} (hσ : σ ≤ 1) (hz : 0 < z) :
    -b < ewaConjugateMap a b σ z := by
  rw [ewaConjugateMap_apply]
  have h1 : 0 ≤ (1 - σ) * z := mul_nonneg (sub_nonneg.mpr hσ) hz.le
  have h2 : 0 < 1 / (Real.exp (a * z) + 1) := one_div_pos.mpr (exp_add_one_pos (a * z))
  linarith

end FixedPoint

section HalfLineAndGlobalAttraction

/-- Any trajectory of `ewaConjugateMap a b σ` that remains $\le \overline{y}$ for all
$n \in \mathbb{N}$ converges monotonically to $\overline{y}$. -/
theorem tendsto_iterate_ewaConjugateMap_of_lt {a b σ y : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1)
    (hσ : 0 ≤ σ) (hy : y ≤ ewaConjugateFixedPt a b σ)
    (horb : ∀ n : ℕ, ((ewaConjugateMap a b σ)^[n]) y ≤ ewaConjugateFixedPt a b σ) :
    Tendsto (fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n]) y)
      atTop (nhds (ewaConjugateFixedPt a b σ)) := by
  let u : ℕ → ℝ := fun n ↦ ((ewaConjugateMap a b σ)^[n]) y
  have hu_le : ∀ n : ℕ, u n ≤ ewaConjugateFixedPt a b σ := fun n ↦ by
    rcases n with _ | n
    · exact hy
    · exact horb (n + 1)
  have hstep : ∀ z ≤ ewaConjugateFixedPt a b σ, z ≤ ewaConjugateMap a b σ z := fun z hz ↦ by
    rcases eq_or_lt_of_le hz with rfl | hlt
    · exact (ewaConjugateMap_fixedPt ha hb hσ).ge
    · exact ((lt_ewaConjugateMap_iff ha hb hσ).mpr hlt).le
  have hmono : Monotone u := monotone_nat_of_le_succ fun n ↦ by
    dsimp only [u]
    rw [iterate_succ_apply']
    exact hstep _ (hu_le n)
  have hbdd : BddAbove (range u) := ⟨ewaConjugateFixedPt a b σ, by
    rintro _ ⟨n, rfl⟩
    exact hu_le n⟩
  have hlim : Tendsto u atTop (nhds (⨆ n, u n)) :=
    tendsto_atTop_ciSup hmono hbdd
  have hlim_succ : Tendsto (fun n ↦ ewaConjugateMap a b σ (u n)) atTop (nhds (⨆ n, u n)) := by
    have h1 : (fun n ↦ ewaConjugateMap a b σ (u n)) = fun n ↦ u (n + 1) := by
      ext n
      dsimp only [u]
      rw [iterate_succ_apply']
    rw [h1]
    exact (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hlim_map : Tendsto (fun n ↦ ewaConjugateMap a b σ (u n))
      atTop (nhds (ewaConjugateMap a b σ (⨆ n, u n))) :=
    ((continuous_ewaConjugateMap a b σ).tendsto _).comp hlim
  have hfix : ewaConjugateMap a b σ (⨆ n, u n) = ⨆ n, u n :=
    tendsto_nhds_unique hlim_map hlim_succ
  rwa [(ewaConjugateMap_eq_self_iff ha hb hσ).mp hfix] at hlim

/-- Any trajectory of `ewaConjugateMap a b σ` that remains $\ge \overline{y}$ for all
$n \in \mathbb{N}$ converges monotonically to $\overline{y}$. -/
theorem tendsto_iterate_ewaConjugateMap_of_gt {a b σ y : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1)
    (hσ : 0 ≤ σ) (hy : ewaConjugateFixedPt a b σ ≤ y)
    (horb : ∀ n : ℕ, ewaConjugateFixedPt a b σ ≤ ((ewaConjugateMap a b σ)^[n]) y) :
    Tendsto (fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n]) y)
      atTop (nhds (ewaConjugateFixedPt a b σ)) := by
  have hb' : 1 - b ∈ Ioo 0 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hy' : -y ≤ ewaConjugateFixedPt a (1 - b) σ := by
    rw [ewaConjugateFixedPt_one_sub ha hb hσ]
    linarith
  have horb' : ∀ n : ℕ, ((ewaConjugateMap a (1 - b) σ)^[n]) (-y) ≤
      ewaConjugateFixedPt a (1 - b) σ := fun n ↦ by
    rw [iterate_ewaConjugateMap_one_sub_neg, ewaConjugateFixedPt_one_sub ha hb hσ]
    linarith [horb n]
  have hlim := (tendsto_iterate_ewaConjugateMap_of_lt ha hb' hσ hy' horb').neg
  rw [ewaConjugateFixedPt_one_sub ha hb hσ, neg_neg] at hlim
  simpa [iterate_ewaConjugateMap_one_sub_neg] using hlim

private lemma ewaConjugateMap_basin_iff_apply {a b σ z : ℝ} :
    Tendsto (fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n]) (ewaConjugateMap a b σ z))
      atTop (nhds (ewaConjugateFixedPt a b σ)) ↔
    Tendsto (fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n]) z)
      atTop (nhds (ewaConjugateFixedPt a b σ)) := by
  have heq :
      (fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n]) (ewaConjugateMap a b σ z)) =
        fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n + 1]) z :=
    funext fun n ↦ (iterate_succ_apply (ewaConjugateMap a b σ) n z).symm
  rw [heq]
  exact tendsto_add_atTop_iff_nat
    (f := fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n]) z) 1

private lemma ewaConjugateMap_basin_iff_iterate {a b σ z : ℝ} (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n]) (((ewaConjugateMap a b σ)^[k]) z))
      atTop (nhds (ewaConjugateFixedPt a b σ)) ↔
    Tendsto (fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n]) z)
      atTop (nhds (ewaConjugateFixedPt a b σ)) := by
  have heq :
      (fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n]) (((ewaConjugateMap a b σ)^[k]) z)) =
        fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n + k]) z :=
    funext fun n ↦ (iterate_add_apply (ewaConjugateMap a b σ) n k z).symm
  rw [heq]
  exact tendsto_add_atTop_iff_nat
    (f := fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n]) z) k

private lemma tendsto_iterate_ewaConjugateMap_fixedPt {a b σ : ℝ} (ha : 0 < a)
    (hb : b ∈ Ioo 0 1) (hσ : 0 ≤ σ) :
    Tendsto (fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n]) (ewaConjugateFixedPt a b σ))
      atTop (nhds (ewaConjugateFixedPt a b σ)) := by
  have hfix : ∀ n : ℕ, ((ewaConjugateMap a b σ)^[n]) (ewaConjugateFixedPt a b σ) =
      ewaConjugateFixedPt a b σ :=
    fun n ↦ IsFixedPt.iterate (ewaConjugateMap_fixedPt ha hb hσ) n
  simp only [hfix, tendsto_const_nhds]

/-- Half-line attraction (left half of Lemma 4.8): if all trajectories starting strictly below
$\overline{y}$ converge to $\overline{y}$, then all trajectories on $\mathbb{R}$ converge to
$\overline{y}$. -/
theorem tendsto_iterate_ewaConjugateMap_of_Iio_attracted {a b σ : ℝ} (ha : 0 < a)
    (hb : b ∈ Ioo 0 1) (hσ : 0 ≤ σ)
    (hIio : ∀ z < ewaConjugateFixedPt a b σ,
      Tendsto (fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n]) z)
        atTop (nhds (ewaConjugateFixedPt a b σ)))
    (y : ℝ) :
    Tendsto (fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n]) y)
      atTop (nhds (ewaConjugateFixedPt a b σ)) := by
  by_cases hex : ∃ k : ℕ, ((ewaConjugateMap a b σ)^[k]) y ≤ ewaConjugateFixedPt a b σ
  · obtain ⟨k, hk⟩ := hex
    rcases eq_or_lt_of_le hk with heq | hlt
    · refine (ewaConjugateMap_basin_iff_iterate k).mp ?_
      rw [heq]
      exact tendsto_iterate_ewaConjugateMap_fixedPt ha hb hσ
    · exact (ewaConjugateMap_basin_iff_iterate k).mp (hIio _ hlt)
  · push Not at hex
    exact tendsto_iterate_ewaConjugateMap_of_gt ha hb hσ (hex 0).le (fun n ↦ (hex n).le)

/-- Half-line attraction (right half of Lemma 4.8): if all trajectories starting strictly above
$\overline{y}$ converge to $\overline{y}$, then all trajectories on $\mathbb{R}$ converge to
$\overline{y}$. -/
theorem tendsto_iterate_ewaConjugateMap_of_Ioi_attracted {a b σ : ℝ} (ha : 0 < a)
    (hb : b ∈ Ioo 0 1) (hσ : 0 ≤ σ)
    (hIoi : ∀ z : ℝ, ewaConjugateFixedPt a b σ < z →
      Tendsto (fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n]) z)
        atTop (nhds (ewaConjugateFixedPt a b σ)))
    (y : ℝ) :
    Tendsto (fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n]) y)
      atTop (nhds (ewaConjugateFixedPt a b σ)) := by
  by_cases hex : ∃ k : ℕ, ewaConjugateFixedPt a b σ ≤ ((ewaConjugateMap a b σ)^[k]) y
  · obtain ⟨k, hk⟩ := hex
    rcases eq_or_lt_of_le hk with heq | hlt
    · refine (ewaConjugateMap_basin_iff_iterate k).mp ?_
      rw [← heq]
      exact tendsto_iterate_ewaConjugateMap_fixedPt ha hb hσ
    · exact (ewaConjugateMap_basin_iff_iterate k).mp (hIoi _ hlt)
  · push Not at hex
    exact tendsto_iterate_ewaConjugateMap_of_lt ha hb hσ (hex 0).le (fun n ↦ (hex n).le)

private lemma isOpen_ewaConjugateMap_basin {a b σ : ℝ}
    (hattr : ∃ U ∈ nhds (ewaConjugateFixedPt a b σ),
      ∀ z ∈ U, Tendsto (fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n]) z)
        atTop (nhds (ewaConjugateFixedPt a b σ))) :
    IsOpen {z : ℝ | Tendsto (fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n]) z)
      atTop (nhds (ewaConjugateFixedPt a b σ))} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨U, hU, hUA⟩ := hattr
  obtain ⟨V, hVU, hV_open, hyV⟩ := mem_nhds_iff.mp hU
  obtain ⟨N, hN⟩ := (hz.eventually (hV_open.mem_nhds hyV)).exists
  have hcont : ContinuousAt ((ewaConjugateMap a b σ)^[N]) z :=
    ((continuous_ewaConjugateMap a b σ).iterate N).continuousAt
  filter_upwards [hcont.preimage_mem_nhds (hV_open.mem_nhds hN)] with w hw
  exact (ewaConjugateMap_basin_iff_iterate N).mp (hUA _ (hVU hw))

private lemma Icc_left_or_right_subset_basin_of_deriv_neg {a b σ u v : ℝ}
    (ha : 0 < a) (hb : b ∈ Ioo 0 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (haσ : 4 * (1 - σ) < a)
    (hattr : ∃ U ∈ nhds (ewaConjugateFixedPt a b σ),
      ∀ z ∈ U, Tendsto (fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n]) z)
        atTop (nhds (ewaConjugateFixedPt a b σ)))
    (hu : u < ewaConjugateFixedPt a b σ) (hv : ewaConjugateFixedPt a b σ < v)
    (hderiv_neg : ∀ x ∈ Ioo u v, deriv (ewaConjugateMap a b σ) x < 0) :
    (∀ z ∈ Icc u (ewaConjugateFixedPt a b σ),
      Tendsto (fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n]) z)
        atTop (nhds (ewaConjugateFixedPt a b σ))) ∨
    (∀ z ∈ Icc (ewaConjugateFixedPt a b σ) v,
      Tendsto (fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n]) z)
        atTop (nhds (ewaConjugateFixedPt a b σ))) := by
  set F := ewaConjugateMap a b σ
  set y0 := ewaConjugateFixedPt a b σ
  let A : Set ℝ := {z : ℝ | Tendsto (fun n : ℕ ↦ (F^[n]) z) atTop (nhds y0)}
  have hA_open : IsOpen A := isOpen_ewaConjugateMap_basin hattr
  have hy0_fix : F y0 = y0 := ewaConjugateMap_fixedPt ha hb hσ0
  have hy0_A : y0 ∈ A := by
    obtain ⟨U, hU, hUA⟩ := hattr
    exact hUA y0 (mem_of_mem_nhds hU)
  have hanti : StrictAntiOn F (Icc u v) :=
    strictAntiOn_of_deriv_neg (convex_Icc u v) (continuous_ewaConjugateMap a b σ).continuousOn
      fun x hx ↦ hderiv_neg x (by rwa [interior_Icc] at hx)
  by_contra! hnot
  rcases hnot with ⟨⟨z1, hz1_mem, hz1_not⟩, ⟨z2, hz2_mem, hz2_not⟩⟩
  let S1 : Set ℝ := Icc u y0 ∩ Aᶜ
  let S2 : Set ℝ := Icc y0 v ∩ Aᶜ
  have hS1_cl : IsClosed S1 := isClosed_Icc.inter hA_open.isClosed_compl
  have hS2_cl : IsClosed S2 := isClosed_Icc.inter hA_open.isClosed_compl
  have hS1_ne : S1.Nonempty := ⟨z1, hz1_mem, hz1_not⟩
  have hS2_ne : S2.Nonempty := ⟨z2, hz2_mem, hz2_not⟩
  have hS1_bdd : BddAbove S1 := bddAbove_Icc.mono inter_subset_left
  have hS2_bdd : BddBelow S2 := bddBelow_Icc.mono inter_subset_left
  set p := sSup S1
  set q := sInf S2
  have hp_mem : p ∈ S1 := hS1_cl.csSup_mem hS1_ne hS1_bdd
  have hq_mem : q ∈ S2 := hS2_cl.csInf_mem hS2_ne hS2_bdd
  have hp_lt_y0 : p < y0 := hp_mem.1.2.lt_of_ne fun heq ↦ hp_mem.2 (heq ▸ hy0_A)
  have hy0_lt_q : y0 < q := hq_mem.1.1.lt_of_ne' fun heq ↦ hq_mem.2 (heq ▸ hy0_A)
  have hIoo_sub : Ioo p q ⊆ A := fun x hx ↦ by
    by_contra hx_not
    rcases le_or_gt x y0 with hxy | hyx
    · have hx_S1 : x ∈ S1 := ⟨⟨hp_mem.1.1.trans hx.1.le, hxy⟩, hx_not⟩
      exact hx.1.not_ge (le_csSup hS1_bdd hx_S1)
    · have hx_S2 : x ∈ S2 := ⟨⟨hyx.le, hx.2.le.trans hq_mem.1.2⟩, hx_not⟩
      exact hx.2.not_ge (csInf_le hS2_bdd hx_S2)
  have hp_uv : p ∈ Icc u v := ⟨hp_mem.1.1, hp_lt_y0.le.trans hv.le⟩
  have hy0_uv : y0 ∈ Icc u v := ⟨hu.le, hv.le⟩
  have hq_uv : q ∈ Icc u v := ⟨hu.le.trans hy0_lt_q.le, hq_mem.1.2⟩
  have hFp_gt : y0 < F p := by
    rw [← hy0_fix]
    exact hanti hp_uv hy0_uv hp_lt_y0
  have hFq_lt : F q < y0 := by
    rw [← hy0_fix]
    exact hanti hy0_uv hq_uv hy0_lt_q
  have hFp_not : F p ∉ A := fun h ↦ hp_mem.2 (ewaConjugateMap_basin_iff_apply.mp h)
  have hFq_not : F q ∉ A := fun h ↦ hq_mem.2 (ewaConjugateMap_basin_iff_apply.mp h)
  have hFp_eq_q : F p = q := by
    refine le_antisymm ?_ ?_
    · by_contra! hlt
      have hq_iv : q ∈ Icc (F y0) (F p) := by
        rw [hy0_fix]
        exact ⟨hy0_lt_q.le, hlt.le⟩
      have hmem : q ∈ F '' Icc p y0 :=
        intermediate_value_Icc' hp_lt_y0.le
          (continuous_ewaConjugateMap a b σ).continuousOn hq_iv
      obtain ⟨w, hw, hFw⟩ := hmem
      have hw_ne_p : w ≠ p := fun heq ↦ hlt.ne' (heq ▸ hFw)
      have hw_ne_y0 : w ≠ y0 := fun heq ↦ by
        rw [heq, hy0_fix] at hFw
        exact hy0_lt_q.ne hFw
      have hw_A : w ∈ A :=
        hIoo_sub ⟨hw.1.lt_of_ne' hw_ne_p, (hw.2.lt_of_ne hw_ne_y0).trans hy0_lt_q⟩
      exact hq_mem.2 (hFw ▸ ewaConjugateMap_basin_iff_apply.mpr hw_A)
    · by_contra! hlt
      exact hFp_not (hIoo_sub ⟨hp_lt_y0.trans hFp_gt, hlt⟩)
  have hFq_eq_p : F q = p := by
    refine le_antisymm ?_ ?_
    · by_contra! hlt
      exact hFq_not (hIoo_sub ⟨hlt, hFq_lt.trans hy0_lt_q⟩)
    · by_contra! hlt
      have hp_iv : p ∈ Icc (F q) (F y0) := by
        rw [hy0_fix]
        exact ⟨hlt.le, hp_lt_y0.le⟩
      have hmem : p ∈ F '' Icc y0 q :=
        intermediate_value_Icc' hy0_lt_q.le
          (continuous_ewaConjugateMap a b σ).continuousOn hp_iv
      obtain ⟨w, hw, hFw⟩ := hmem
      have hw_ne_y0 : w ≠ y0 := fun heq ↦ by
        rw [heq, hy0_fix] at hFw
        exact hp_lt_y0.ne' hFw
      have hw_ne_q : w ≠ q := fun heq ↦ hlt.ne (heq ▸ hFw)
      have hw_A : w ∈ A :=
        hIoo_sub ⟨hp_lt_y0.trans (hw.1.lt_of_ne' hw_ne_y0), hw.2.lt_of_ne hw_ne_q⟩
      exact hp_mem.2 (hFw ▸ ewaConjugateMap_basin_iff_apply.mpr hw_A)
  let G : ℝ → ℝ := F ∘ F
  have hGp : G p = p := by simp [G, hFp_eq_q, hFq_eq_p]
  have hGy0 : G y0 = y0 := by simp [G, hy0_fix]
  have hGq : G q = q := by simp [G, hFq_eq_p, hFp_eq_q]
  have hF_maps_pq : MapsTo F (Icc p q) (Icc p q) := fun x hx ↦
    ⟨hFq_eq_p ▸ hanti.antitoneOn (Icc_subset_Icc hp_uv.1 hq_uv.2 hx) hq_uv hx.2,
     hFp_eq_q ▸ hanti.antitoneOn hp_uv (Icc_subset_Icc hp_uv.1 hq_uv.2 hx) hx.1⟩
  have hG_mono : StrictMonoOn G (Icc p q) := fun x hx y hy hxy ↦
    hanti (Icc_subset_Icc hp_uv.1 hq_uv.2 (hF_maps_pq hy))
      (Icc_subset_Icc hp_uv.1 hq_uv.2 (hF_maps_pq hx))
      (hanti (Icc_subset_Icc hp_uv.1 hq_uv.2 hx)
        (Icc_subset_Icc hp_uv.1 hq_uv.2 hy) hxy)
  have hG_lt_self : ∀ x ∈ Ioo y0 q, G x < x := fun x hx ↦ by
    by_contra! hxG
    have hx_pq : x ∈ Icc p q := ⟨hp_lt_y0.le.trans hx.1.le, hx.2.le⟩
    have hiter : ∀ m : ℕ, x ≤ (G^[m]) x ∧ (G^[m]) x ∈ Icc p q := fun m ↦ by
      induction m with
      | zero => exact ⟨le_rfl, hx_pq⟩
      | succ m ih =>
        rw [iterate_succ_apply']
        have hGm_pq : G ((G^[m]) x) ∈ Icc p q := hF_maps_pq (hF_maps_pq ih.2)
        exact ⟨hxG.trans (hG_mono.monotoneOn hx_pq ih.2 ih.1), hGm_pq⟩
    have hG_eq_F2 : ∀ m : ℕ, (G^[m]) x = (F^[2 * m]) x := fun m ↦ by
      change ((F^[2])^[m]) x = (F^[2 * m]) x
      rw [← iterate_mul]
    have hx_A : x ∈ A := hIoo_sub ⟨hp_lt_y0.trans hx.1, hx.2⟩
    have h2m : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩
    have hlim_G : Tendsto (fun m : ℕ ↦ (G^[m]) x) atTop (nhds y0) := by
      simp_rw [hG_eq_F2]
      exact hx_A.comp h2m
    exact hx.1.not_ge (ge_of_tendsto' hlim_G fun m ↦ (hiter m).1)
  have hS_F : HasNegSchwarzianOn F univ := hasNegSchwarzianOn_ewaConjugateMap ha hσ1 haσ
  have hS_G : HasNegSchwarzianOn G univ := hS_F.comp hS_F (mapsTo_univ _ _)
  have hG_cont : Continuous G :=
    (continuous_ewaConjugateMap a b σ).comp (continuous_ewaConjugateMap a b σ)
  have hG_diff : Differentiable ℝ G := fun x ↦
    (hS_G.contDiffAt (mem_univ x)).differentiableAt (by norm_num)
  obtain ⟨c1, hc1, hc1d⟩ := exists_deriv_eq_slope G hp_lt_y0 hG_cont.continuousOn
    hG_diff.differentiableOn
  rw [hGy0, hGp, div_self (sub_ne_zero.mpr hp_lt_y0.ne')] at hc1d
  obtain ⟨c2, hc2, hc2d⟩ := exists_deriv_eq_slope G hy0_lt_q hG_cont.continuousOn
    hG_diff.differentiableOn
  rw [hGq, hGy0, div_self (sub_ne_zero.mpr hy0_lt_q.ne')] at hc2d
  obtain ⟨d, hd, hdd⟩ := exists_deriv_eq_slope G hc2.1 hG_cont.continuousOn
    hG_diff.differentiableOn
  have hd_lt_one : deriv G d < 1 := by
    rw [hdd, hGy0, div_lt_iff₀ (sub_pos.mpr hc2.1), one_mul]
    linarith [hG_lt_self c2 hc2]
  have hc1_lt_c2 : c1 < c2 := hc1.2.trans hc2.1
  have hG_deriv_pos : ∀ x ∈ Icc c1 c2, 0 < deriv G x := fun x hx ↦ by
    have hx_pq : x ∈ Ioo p q := ⟨hc1.1.trans_le hx.1, hx.2.trans_lt hc2.2⟩
    have hx_uv : x ∈ Ioo u v := ⟨hp_uv.1.trans_lt hx_pq.1, hx_pq.2.trans_le hq_uv.2⟩
    have hFx_pq : F x ∈ Ioo p q :=
      ⟨hFq_eq_p ▸ hanti (Ioo_subset_Icc_self hx_uv) hq_uv hx_pq.2,
       hFp_eq_q ▸ hanti hp_uv (Ioo_subset_Icc_self hx_uv) hx_pq.1⟩
    have hFx_uv : F x ∈ Ioo u v := ⟨hp_uv.1.trans_lt hFx_pq.1, hFx_pq.2.trans_le hq_uv.2⟩
    change 0 < deriv (F ∘ F) x
    rw [deriv_comp x (hasDerivAt_ewaConjugateMap a b σ (F x)).differentiableAt
      (hasDerivAt_ewaConjugateMap a b σ x).differentiableAt]
    exact mul_pos_of_neg_of_neg (hderiv_neg (F x) hFx_uv) (hderiv_neg x hx_uv)
  have hd_mem : d ∈ Ioo c1 c2 := ⟨hc1.2.trans hd.1, hd.2⟩
  have hmin := (hS_G.mono (subset_univ (Icc c1 c2))).min_abs_deriv_lt hc1_lt_c2
    (fun x hx ↦ (hG_deriv_pos x hx).ne') d hd_mem
  rw [hc1d, hc2d, abs_one, min_self, abs_of_pos (hG_deriv_pos d (Ioo_subset_Icc_self hd_mem))]
    at hmin
  linarith

/-- If the fixed point $\overline{y}$ of `ewaConjugateMap a b σ` is locally attracting
(Lemma 4.9), then it is globally attracting on all of $\mathbb{R}$. -/
theorem tendsto_iterate_ewaConjugateMap_of_isAttracting {a b σ : ℝ} (ha : 0 < a)
    (hb : b ∈ Ioo 0 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hattr : ∃ U ∈ nhds (ewaConjugateFixedPt a b σ),
      ∀ z ∈ U, Tendsto (fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n]) z)
        atTop (nhds (ewaConjugateFixedPt a b σ)))
    (y : ℝ) :
    Tendsto (fun n : ℕ ↦ ((ewaConjugateMap a b σ)^[n]) y)
      atTop (nhds (ewaConjugateFixedPt a b σ)) := by
  set F := ewaConjugateMap a b σ
  set y0 := ewaConjugateFixedPt a b σ
  have hy0_fix : F y0 = y0 := ewaConjugateMap_fixedPt ha hb hσ0
  rcases eq_or_lt_of_le hσ1 with rfl | hσ_lt1
  · have haσ : 4 * (1 - (1 : ℝ)) < a := by linarith
    have hy0_bounds : y0 ∈ Ioo (-b) (1 - b) := hy0_fix ▸ ewaConjugateMap_sigma_one_mem_Ioo a b y0
    have hderiv_neg : ∀ x : ℝ, deriv F x < 0 := fun x ↦ by
      dsimp [F]
      rw [deriv_ewaConjugateMap]
      have hpos : 0 < a * Real.exp (a * x) / (Real.exp (a * x) + 1) ^ 2 :=
        div_pos (mul_pos ha (Real.exp_pos (a * x))) (pow_pos (exp_add_one_pos (a * x)) 2)
      linarith
    have hanti : StrictAnti F := strictAntiOn_univ.mp
      (strictAntiOn_of_deriv_neg convex_univ (continuous_ewaConjugateMap a b 1).continuousOn
        fun x _ ↦ hderiv_neg x)
    rcases Icc_left_or_right_subset_basin_of_deriv_neg ha hb hσ0 le_rfl haσ hattr
      hy0_bounds.1 hy0_bounds.2 (fun x _ ↦ hderiv_neg x) with hleft | hright
    · refine tendsto_iterate_ewaConjugateMap_of_Ioi_attracted ha hb hσ0 (fun z hz ↦ ?_) y
      have hFz : F z ∈ Icc (-b) y0 :=
        ⟨(ewaConjugateMap_sigma_one_mem_Ioo a b z).1.le, hy0_fix ▸ hanti.antitone hz.le⟩
      exact ewaConjugateMap_basin_iff_apply.mp (hleft (F z) hFz)
    · refine tendsto_iterate_ewaConjugateMap_of_Iio_attracted ha hb hσ0 (fun z hz ↦ ?_) y
      have hFz : F z ∈ Icc y0 (1 - b) :=
        ⟨hy0_fix ▸ hanti.antitone hz.le, (ewaConjugateMap_sigma_one_mem_Ioo a b z).2.le⟩
      exact ewaConjugateMap_basin_iff_apply.mp (hright (F z) hFz)
  · rcases le_or_gt a (4 * (1 - σ)) with haσ | haσ
    · have hmono : Monotone F := by
        refine monotoneOn_univ.mp (monotoneOn_of_deriv_nonneg convex_univ
          (continuous_ewaConjugateMap a b σ).continuousOn
          (fun x _ ↦ (hasDerivAt_ewaConjugateMap a b σ x).differentiableAt.differentiableWithinAt)
          fun x _ ↦ ?_)
        dsimp [F]
        rw [deriv_ewaConjugateMap]
        set t := Real.exp (a * x)
        have ht1 : 0 < (t + 1) ^ 2 := pow_pos (exp_add_one_pos (a * x)) 2
        have h4t : 4 * t ≤ (t + 1) ^ 2 := by
          have hsq : 0 ≤ (t - 1) ^ 2 := sq_nonneg (t - 1)
          linarith
        have hdiv : a * t / (t + 1) ^ 2 ≤ a / 4 := by
          rw [div_le_div_iff₀ ht1 (by norm_num)]
          nlinarith
        linarith
      refine tendsto_iterate_ewaConjugateMap_of_Iio_attracted ha hb hσ0 (fun z hz ↦ ?_) y
      refine tendsto_iterate_ewaConjugateMap_of_lt ha hb hσ0 hz.le fun n ↦ ?_
      induction n with
      | zero => exact hz.le
      | succ n ih =>
        rw [iterate_succ_apply']
        exact (hmono ih).trans_eq hy0_fix
    · rcases le_or_gt y0 (ewaConjugateCritLeft a σ) with hy0_le_cl | hcl_lt_y0
      · have hmono_cl := (strictMonoOn_ewaConjugateMap_Iic (b := b) ha hσ_lt1 haσ.le).monotoneOn
        refine tendsto_iterate_ewaConjugateMap_of_Iio_attracted ha hb hσ0 (fun z hz ↦ ?_) y
        refine tendsto_iterate_ewaConjugateMap_of_lt ha hb hσ0 hz.le fun n ↦ ?_
        induction n with
        | zero => exact hz.le
        | succ n ih =>
          rw [iterate_succ_apply']
          exact (hmono_cl (ih.trans hy0_le_cl) hy0_le_cl ih).trans_eq hy0_fix
      · rcases le_or_gt (ewaConjugateCritRight a σ) y0 with hcr_le_y0 | hy0_lt_cr
        · have hmono_cr :=
            (strictMonoOn_ewaConjugateMap_Ici (b := b) ha hσ_lt1 haσ.le).monotoneOn
          refine tendsto_iterate_ewaConjugateMap_of_Ioi_attracted ha hb hσ0 (fun z hz ↦ ?_) y
          refine tendsto_iterate_ewaConjugateMap_of_gt ha hb hσ0 hz.le fun n ↦ ?_
          induction n with
          | zero => exact hz.le
          | succ n ih =>
            rw [iterate_succ_apply']
            exact hy0_fix.symm.trans_le (hmono_cr hcr_le_y0 (hcr_le_y0.trans ih) ih)
        · have hderiv_mid :
              ∀ x ∈ Ioo (ewaConjugateCritLeft a σ) (ewaConjugateCritRight a σ),
                deriv F x < 0 := fun x hx ↦ by
            dsimp [F]
            rw [deriv_ewaConjugateMap_factored ha hσ_lt1 haσ.le]
            have h1 := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hx.1 ha)
            have h2 := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hx.2 ha)
            have hprod :
                (Real.exp (a * x) - Real.exp (a * ewaConjugateCritLeft a σ)) *
                  (Real.exp (a * x) - Real.exp (a * ewaConjugateCritRight a σ)) < 0 :=
              mul_neg_of_pos_of_neg (sub_pos.mpr h1) (sub_neg.mpr h2)
            exact div_neg_of_neg_of_pos (by nlinarith) (pow_pos (exp_add_one_pos (a * x)) 2)
          have hanti_mid :=
            (strictAntiOn_ewaConjugateMap_Icc (b := b) ha hσ_lt1 haσ.le).antitoneOn
          rcases Icc_left_or_right_subset_basin_of_deriv_neg ha hb hσ0 hσ1 haσ hattr
            hcl_lt_y0 hy0_lt_cr hderiv_mid with hleft | hright
          · have hright_Fcl : ∀ x ∈ Icc y0 (F (ewaConjugateCritLeft a σ)),
                Tendsto (fun n : ℕ ↦ (F^[n]) x) atTop (nhds y0) := fun x hx ↦ by
              have hmem : x ∈ F '' Icc (ewaConjugateCritLeft a σ) y0 :=
                intermediate_value_Icc' hcl_lt_y0.le
                  (continuous_ewaConjugateMap a b σ).continuousOn
                  ⟨hy0_fix.trans_le hx.1, hx.2⟩
              obtain ⟨w, hw, rfl⟩ := hmem
              exact ewaConjugateMap_basin_iff_apply.mpr (hleft w hw)
            have hle_Fcl : ∀ w ≤ y0, F w ≤ F (ewaConjugateCritLeft a σ) := fun w hw ↦ by
              rcases le_or_gt w (ewaConjugateCritLeft a σ) with hw_cl | hw_cl
              · exact (strictMonoOn_ewaConjugateMap_Iic (b := b) ha hσ_lt1 haσ.le).monotoneOn
                  hw_cl le_rfl hw_cl
              · exact hanti_mid ⟨le_rfl, (hcl_lt_y0.trans hy0_lt_cr).le⟩
                  ⟨hw_cl.le, hw.trans hy0_lt_cr.le⟩ hw_cl.le
            refine tendsto_iterate_ewaConjugateMap_of_Iio_attracted ha hb hσ0 (fun z hz ↦ ?_) y
            by_cases hex : ∃ k : ℕ, y0 < (F^[k]) z
            · have hk_ne : Nat.find hex ≠ 0 := fun h0 ↦ by
                have hk0 := Nat.find_spec hex; rw [h0, iterate_zero_apply] at hk0
                exact hz.not_gt hk0
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
              have hk : y0 < (F^[m + 1]) z := by
                have hspec := Nat.find_spec hex; rwa [hm] at hspec
              have hm_le : (F^[m]) z ≤ y0 :=
                not_lt.mp (Nat.find_min hex (hm ▸ Nat.lt_succ_self m))
              have hFm_mem : (F^[m + 1]) z ∈ Icc y0 (F (ewaConjugateCritLeft a σ)) := by
                refine ⟨hk.le, ?_⟩; rw [iterate_succ_apply']; exact hle_Fcl _ hm_le
              exact (ewaConjugateMap_basin_iff_iterate (m + 1)).mp (hright_Fcl _ hFm_mem)
            · push Not at hex
              exact tendsto_iterate_ewaConjugateMap_of_lt ha hb hσ0 hz.le hex
          · have hleft_Fcr : ∀ x ∈ Icc (F (ewaConjugateCritRight a σ)) y0,
                Tendsto (fun n : ℕ ↦ (F^[n]) x) atTop (nhds y0) := fun x hx ↦ by
              have hmem : x ∈ F '' Icc y0 (ewaConjugateCritRight a σ) :=
                intermediate_value_Icc' hy0_lt_cr.le
                  (continuous_ewaConjugateMap a b σ).continuousOn
                  ⟨hx.1, hx.2.trans_eq hy0_fix.symm⟩
              obtain ⟨w, hw, rfl⟩ := hmem
              exact ewaConjugateMap_basin_iff_apply.mpr (hright w hw)
            have hge_Fcr : ∀ w ≥ y0, F (ewaConjugateCritRight a σ) ≤ F w := fun w hw ↦ by
              rcases le_or_gt (ewaConjugateCritRight a σ) w with hw_cr | hw_cr
              · exact (strictMonoOn_ewaConjugateMap_Ici (b := b) ha hσ_lt1 haσ.le).monotoneOn
                  le_rfl hw_cr hw_cr
              · exact hanti_mid ⟨(hcl_lt_y0.trans_le hw).le, hw_cr.le⟩
                  ⟨(hcl_lt_y0.trans hy0_lt_cr).le, le_rfl⟩ hw_cr.le
            refine tendsto_iterate_ewaConjugateMap_of_Ioi_attracted ha hb hσ0 (fun z hz ↦ ?_) y
            by_cases hex : ∃ k : ℕ, (F^[k]) z < y0
            · have hk_ne : Nat.find hex ≠ 0 := fun h0 ↦ by
                have hk0 := Nat.find_spec hex; rw [h0, iterate_zero_apply] at hk0
                exact hz.not_gt hk0
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
              have hk : (F^[m + 1]) z < y0 := by
                have hspec := Nat.find_spec hex; rwa [hm] at hspec
              have hm_ge : y0 ≤ (F^[m]) z :=
                not_lt.mp (Nat.find_min hex (hm ▸ Nat.lt_succ_self m))
              have hFm_mem : (F^[m + 1]) z ∈ Icc (F (ewaConjugateCritRight a σ)) y0 := by
                refine ⟨?_, hk.le⟩; rw [iterate_succ_apply']; exact hge_Fcr _ hm_ge
              exact (ewaConjugateMap_basin_iff_iterate (m + 1)).mp (hleft_Fcr _ hFm_mem)
            · push Not at hex
              exact tendsto_iterate_ewaConjugateMap_of_gt ha hb hσ0 hz.le hex

end HalfLineAndGlobalAttraction

end Papers.arxiv_2201_10992
