module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López,
   "Rotational $K^\alpha$-translators in Minkowski space", arXiv:2202.06131,
   https://arxiv.org/abs/2202.06131. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06131.SpacelikeSpacelikeAxis
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sufficiency, Axis Non-Intersection & Explicit `α = 1/4` Spacelike Translators (Spacelike Axis)

Continuation of `SpacelikeSpacelikeAxis.lean` formalizing the constructive sufficiency direction
of Theorem 3.7, Corollary 3.8, and the complete
parameter-space repair and classification of Corollary 3.9 (`α = 1/4`) in Section 3.2 of
Aydin–López (`arXiv:2202.06131`).

## Main declarations

- `isSpacelikeKAlphaTranslatorOn_spacelikeAxis_half`,
  `isSpacelikeKAlphaTranslatorOn_spacelikeAxis_lt_half`,
  `isSpacelikeKAlphaTranslatorOn_spacelikeAxis_not_mem_Icc` (Theorem 3.7, )
- `not_orthogonal_axis_spacelike_spacelikeAxis` (Corollary 3.8, )
- `spacelikeAxisQuarterAntideriv`, `spacelikeAxisQuarterLogClosedForm`,
  `isSpacelikeKAlphaTranslatorOn_spacelikeAxis_quarter`,
  `isSpacelikeKAlphaTranslatorOn_spacelikeAxis_quarter_parabola`,
  `isSpacelikeKAlphaTranslatorOn_spacelikeAxis_quarter_lt_neg_one`,
  `isSpacelikeKAlphaTranslatorOn_spacelikeAxis_quarter_all`,
  `spacelike_spacelikeAxis_quarter_classification`,
  `spacelike_spacelikeAxis_quarter_classification_branches` (Corollary 3.9, `α = 1/4`)

## Source correspondence

- `main.tex` (`arXiv:2202.06131`), Section 3.2 (,
  lines 344–387).

## Formalization Notes

- Under the corrected Gauss curvature $K = +f' f'' / (r (f'^2 - 1)^2)$ of `\eqref{p21}`, the
  exponent base in Theorem 3.7 is $m - \frac{2\alpha - 1}{2\alpha} r^2$. For $\alpha = 1/4$
  (Corollary 3.9), $f'(r)^2 = 1 + m + r^2 > 1$ holds on $(\max(0, \sqrt{-m}), \infty)$ for
  **every** $m \in \mathbb{R}$ (not merely $m > -1$): with $\mathrm{arsinh}$ for $m > -1$, the
  parabola $c_0 \pm \frac{1}{2} r^2$ on $(1, \infty)$ for $m = -1$, and the logarithmic/arcosh
  antiderivative on $(\sqrt{-m}, \infty)$ for $m < -1$. See `ErrataCounterexamples.lean` and
  `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators Matrix Interval Topology Filter

namespace Papers.arxiv_2202_06131

private lemma minkowski3Inner_vec3 (a b c d e f : ℝ) :
    minkowski3Inner ![a, b, c] ![d, e, f] = a * d + b * e - c * f := by
  rw [minkowski3Inner_apply]; rfl

private lemma isSpacelikeKAlphaTranslatorOn_spacelikeAxis_of_profile {α a b c₀ s : ℝ} {φ : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hs : s ^ 2 = 1)
    (hφ_cont : ContinuousOn φ (Set.Ioo a b))
    (hφ_pos : ∀ r ∈ Set.Ioo a b, 0 < φ r)
    (hφ_deriv : ∀ r ∈ Set.Ioo a b, DifferentiableAt ℝ φ r)
    (hφ_ode : ∀ r ∈ Set.Ioo a b,
      ((deriv φ r / (2 * r * φ r ^ 2)) ^ α = 1 / Real.sqrt (φ r)) ∧
      0 < deriv φ r / (2 * r * φ r ^ 2)) :
    let f : ℝ → ℝ := fun r ↦ c₀ + s * ∫ t in ((a + b) / 2)..r, Real.sqrt (1 + φ t)
    IsSpacelikeKAlphaTranslatorOn α ![-1, 0, 0]
      (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f)
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b} := by
  intro f x hx
  have hr : x 0 ∈ Set.Ioo a b := hx
  have hr_pos : 0 < x 0 := lt_of_le_of_lt ha hr.1
  have hr_ne : x 0 ≠ 0 := ne_of_gt hr_pos
  let r₀ : ℝ := (a + b) / 2
  have hr₀ : r₀ ∈ Set.Ioo a b := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
  have hsqrt_cont : ContinuousOn (fun t ↦ Real.sqrt (1 + φ t)) (Set.Ioo a b) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add hφ_cont)
  have hint_at : ∀ r ∈ Set.Ioo a b,
      HasDerivAt (fun u ↦ ∫ t in r₀..u, Real.sqrt (1 + φ t)) (Real.sqrt (1 + φ r)) r := by
    intro r hr_mem
    have hsub : Set.uIcc r₀ r ⊆ Set.Ioo a b := by
      rcases le_total r₀ r with hle | hge
      · rw [Set.uIcc_of_le hle]; exact Set.Icc_subset_Ioo hr₀.1 hr_mem.2
      · rw [Set.uIcc_of_ge hge]; exact Set.Icc_subset_Ioo hr_mem.1 hr₀.2
    exact intervalIntegral.integral_hasDerivAt_right (hsqrt_cont.mono hsub).intervalIntegrable
      (hsqrt_cont.stronglyMeasurableAtFilter isOpen_Ioo r hr_mem)
      (hsqrt_cont.continuousAt (isOpen_Ioo.mem_nhds hr_mem))
  have hf_at : ∀ r ∈ Set.Ioo a b, HasDerivAt f (s * Real.sqrt (1 + φ r)) r := fun r hr_mem ↦ by
    simpa [f] using ((hint_at r hr_mem).const_mul s).const_add c₀
  have hf_nhds : ∀ᶠ r in nhds (x 0), DifferentiableAt ℝ f r := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with r hr_mem
    exact (hf_at r hr_mem).differentiableAt
  have hrad_pos : 0 < 1 + φ (x 0) := by linarith [hφ_pos (x 0) hr]
  have hsq_rad : Real.sqrt (1 + φ (x 0)) ^ 2 = 1 + φ (x 0) := Real.sq_sqrt (le_of_lt hrad_pos)
  have hsq_rad_ne : Real.sqrt (1 + φ (x 0)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrad_pos)
  have hf2_at : HasDerivAt (deriv f)
      (s * (deriv φ (x 0) / (2 * Real.sqrt (1 + φ (x 0))))) (x 0) := by
    have hev : deriv f =ᶠ[nhds (x 0)] fun r ↦ s * Real.sqrt (1 + φ r) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with r hr_mem
      exact (hf_at r hr_mem).deriv
    exact (((hφ_deriv (x 0) hr).hasDerivAt.const_add 1).sqrt (ne_of_gt hrad_pos)).const_mul s
      |>.congr_of_eventuallyEq hev
  have hdf : deriv f (x 0) = s * Real.sqrt (1 + φ (x 0)) := (hf_at (x 0) hr).deriv
  have hddf : deriv (deriv f) (x 0) = s * (deriv φ (x 0) / (2 * Real.sqrt (1 + φ (x 0)))) :=
    hf2_at.deriv
  have hdf_sq : deriv f (x 0) ^ 2 = 1 + φ (x 0) := by
    rw [hdf, mul_pow, hs, one_mul, hsq_rad]
  have hsp : 1 < deriv f (x 0) ^ 2 := by linarith [hφ_pos (x 0) hr]
  have h1_eq : deriv f (x 0) ^ 2 - 1 = φ (x 0) := by linarith
  have hK : PseudoEuclidean.gaussCurv minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f) x =
      deriv φ (x 0) / (2 * x 0 * φ (x 0) ^ 2) := by
    rw [rotSpacelikeAxisHyperbolic_gaussCurv_spacelike hf_nhds hf2_at.differentiableAt hr_ne hsp,
      h1_eq, hdf, hddf]
    have hnum : (s * Real.sqrt (1 + φ (x 0))) *
        (s * (deriv φ (x 0) / (2 * Real.sqrt (1 + φ (x 0))))) = deriv φ (x 0) / 2 := by
      calc (s * Real.sqrt (1 + φ (x 0))) *
            (s * (deriv φ (x 0) / (2 * Real.sqrt (1 + φ (x 0)))))
          = s ^ 2 * (Real.sqrt (1 + φ (x 0)) / Real.sqrt (1 + φ (x 0))) *
              (deriv φ (x 0) / 2) := by ring
        _ = 1 * 1 * (deriv φ (x 0) / 2) := by rw [hs, div_self hsq_rad_ne]
        _ = deriv φ (x 0) / 2 := by ring
    rw [hnum]
    field_simp [hr_ne, ne_of_gt (hφ_pos (x 0) hr)]
  obtain ⟨hode_eq, hode_pos⟩ := hφ_ode (x 0) hr
  have hsp_surf := (rotSpacelikeAxisHyperbolic_spacelike_iff
    (hf_at (x 0) hr).differentiableAt hr_ne).mpr hsp
  refine ⟨hsp_surf, hsp_surf.isNonDegenerateAt,
    (rotSpacelikeAxisHyperbolicSpacelikeNormal_isUnitNormalAt
      (hf_at (x 0) hr).differentiableAt hsp).1, by rw [hK]; exact hode_pos, ?_⟩
  rw [hK, rotSpacelikeAxisHyperbolicSpacelikeNormal_def, minkowski3Inner_smul_left,
    minkowski3Inner_vec3, hode_eq, h1_eq, one_div]
  ring

/-- Theorem 3.7 (, sufficiency for `α = 1/2`): For any `m > 0`, `c₀ ∈ ℝ`,
`s ∈ {1, -1}`, and `0 ≤ a < b`, `f(r) = c₀ + s ∫_{r₀}^r √(1 + m⁻² exp(t²)) dt` defines a
spacelike rotational `K^(1/2)`-translator with spacelike axis on `(0, ∞)`. -/
theorem isSpacelikeKAlphaTranslatorOn_spacelikeAxis_half {m c₀ s a b : ℝ}
    (hm : 0 < m) (ha : 0 ≤ a) (hab : a < b) (hs : s ^ 2 = 1) :
    let f : ℝ → ℝ := fun r ↦ c₀ + s * ∫ t in ((a + b) / 2)..r, spacelikeAxisSpacelikeProfileHalf m t
    IsSpacelikeKAlphaTranslatorOn (1 / 2) ![-1, 0, 0]
      (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f)
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b} := by
  let φ : ℝ → ℝ := fun r ↦ m⁻¹ ^ 2 * Real.exp (r ^ 2)
  have hφ_at : ∀ r : ℝ, HasDerivAt φ (2 * r * φ r) r := by
    intro r
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
      convert (hasDerivAt_id r).fun_mul (hasDerivAt_id r) using 1
      · ext t; simp [sq]
      · simp only [id_eq]; ring
    convert (hsq.exp).const_mul (m⁻¹ ^ 2) using 1
    dsimp [φ]; ring
  have hφ_pos : ∀ r ∈ Set.Ioo a b, 0 < φ r := fun r _ ↦ by dsimp [φ]; positivity
  refine isSpacelikeKAlphaTranslatorOn_spacelikeAxis_of_profile (φ := φ) ha hab hs
    (by dsimp [φ]; fun_prop) hφ_pos (fun r _ ↦ (hφ_at r).differentiableAt) ?_
  intro r hr
  have hr_pos : 0 < r := lt_of_le_of_lt ha hr.1
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hφ_ne : φ r ≠ 0 := ne_of_gt (hφ_pos r hr)
  rw [(hφ_at r).deriv]
  have hquot : 2 * r * φ r / (2 * r * φ r ^ 2) = (φ r)⁻¹ := by field_simp [hr_ne, hφ_ne]
  rw [hquot]
  refine ⟨?_, inv_pos.mpr (hφ_pos r hr)⟩
  rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, one_div]

/-- Theorem 3.7 (, sufficiency for `0 < α < 1/2`): For `0 < α < 1/2`, `m ≥ 0`
(domain `(0, ∞)`) or `m < 0` (domain `(√(2α/(2α - 1) m), ∞)`),
`f(r) = c₀ + s ∫_{r₀}^r spacelikeAxisSpacelikeProfileGen α m t dt` defines a spacelike rotational
`K^α`-translator with spacelike axis. -/
theorem isSpacelikeKAlphaTranslatorOn_spacelikeAxis_lt_half {α m c₀ s a b : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1 / 2)
    (hdom : (0 ≤ m ∧ 0 ≤ a) ∨ (m < 0 ∧ Real.sqrt (2 * α / (2 * α - 1) * m) ≤ a))
    (hab : a < b) (hs : s ^ 2 = 1) :
    let f : ℝ → ℝ :=
      fun r ↦ c₀ + s * ∫ t in ((a + b) / 2)..r, spacelikeAxisSpacelikeProfileGen α m t
    IsSpacelikeKAlphaTranslatorOn α ![-1, 0, 0]
      (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f)
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b} := by
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  have h2α_neg : 2 * α - 1 < 0 := by linarith
  have h12α_pos : 0 < 1 - 2 * α := by linarith
  have ha : 0 ≤ a := by
    rcases hdom with ⟨_, ha0⟩ | ⟨_, ha_sq⟩
    · exact ha0
    · exact le_trans (Real.sqrt_nonneg _) ha_sq
  have hbase_pos : ∀ r ∈ Set.Ioo a b, 0 < m - (2 * α - 1) / (2 * α) * r ^ 2 := by
    intro r hr
    have hr_pos : 0 < r := lt_of_le_of_lt ha hr.1
    have hcoeff_neg : (2 * α - 1) / (2 * α) < 0 := div_neg_of_neg_of_pos h2α_neg (by linarith)
    rcases hdom with ⟨hm0, _⟩ | ⟨hm_neg, ha_sq⟩
    · have hterm : (2 * α - 1) / (2 * α) * r ^ 2 < 0 :=
        mul_neg_of_neg_of_pos hcoeff_neg (sq_pos_of_ne_zero (ne_of_gt hr_pos))
      linarith
    · have hprod_nonneg : 0 ≤ 2 * α / (2 * α - 1) * m :=
        mul_nonneg_of_nonpos_of_nonpos
          (div_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt h2α_neg)) (le_of_lt hm_neg)
      have hlt_r : Real.sqrt (2 * α / (2 * α - 1) * m) < r := lt_of_le_of_lt ha_sq hr.1
      have hsq_lt : 2 * α / (2 * α - 1) * m < r ^ 2 := by
        calc 2 * α / (2 * α - 1) * m = Real.sqrt (2 * α / (2 * α - 1) * m) ^ 2 :=
              (Real.sq_sqrt hprod_nonneg).symm
          _ < r ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * α / (2 * α - 1) * m), hlt_r]
      have hmul_gt : (2 * α - 1) / (2 * α) * r ^ 2 <
          (2 * α - 1) / (2 * α) * (2 * α / (2 * α - 1) * m) :=
        mul_lt_mul_of_neg_left hsq_lt hcoeff_neg
      have hcancel : (2 * α - 1) / (2 * α) * (2 * α / (2 * α - 1) * m) = m := by
        field_simp [hα_ne, ne_of_lt h2α_neg]
      linarith
  let φ : ℝ → ℝ := fun r ↦ (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α))
  have hφ_pos : ∀ r ∈ Set.Ioo a b, 0 < φ r := fun r hr ↦
    Real.rpow_pos_of_pos (hbase_pos r hr) _
  have hφ_cont : ContinuousOn φ (Set.Ioo a b) := by
    refine ContinuousOn.rpow_const ?_ (fun r hr ↦ Or.inl (ne_of_gt (hbase_pos r hr)))
    fun_prop
  have hφ_at : ∀ r ∈ Set.Ioo a b,
      HasDerivAt φ
        (2 * r * (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ ((4 * α - 1) / (1 - 2 * α))) r := by
    intro r hr
    have hbase_at : HasDerivAt (fun t : ℝ ↦ m - (2 * α - 1) / (2 * α) * t ^ 2)
        (-(2 * α - 1) / α * r) r := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
        convert (hasDerivAt_id r).fun_mul (hasDerivAt_id r) using 1
        · ext t; simp [sq]
        · simp only [id_eq]; ring
      convert (hsq.const_mul ((2 * α - 1) / (2 * α))).const_sub m using 1
      field_simp [hα_ne]
    have hrpow :=
      hbase_at.rpow_const (p := 2 * α / (1 - 2 * α)) (Or.inl (ne_of_gt (hbase_pos r hr)))
    convert hrpow using 1
    have hexp : 2 * α / (1 - 2 * α) - 1 = (4 * α - 1) / (1 - 2 * α) := by
      rw [div_sub_one (ne_of_gt h12α_pos)]; ring
    rw [hexp]
    have hb_ne : m - (2 * α - 1) / (2 * α) * r ^ 2 ≠ 0 := ne_of_gt (hbase_pos r hr)
    field_simp [hα_ne, ne_of_gt h12α_pos, hb_ne]; ring
  refine isSpacelikeKAlphaTranslatorOn_spacelikeAxis_of_profile (φ := φ) ha hab hs
    hφ_cont hφ_pos (fun r hr ↦ (hφ_at r hr).differentiableAt) ?_
  intro r hr
  have hr_pos : 0 < r := lt_of_le_of_lt ha hr.1
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hb_pos : 0 < m - (2 * α - 1) / (2 * α) * r ^ 2 := hbase_pos r hr
  rw [(hφ_at r hr).deriv]
  have hquot : 2 * r * (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ ((4 * α - 1) / (1 - 2 * α)) /
      (2 * r * φ r ^ 2) = (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (-(1 / (1 - 2 * α))) := by
    dsimp [φ]
    rw [← Real.rpow_natCast ((m - _) ^ _), ← Real.rpow_mul (le_of_lt hb_pos)]
    have hnum_cancel : 2 * r * (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ ((4 * α - 1) / (1 - 2 * α)) /
        (2 * r * (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α) * (2 : ℕ))) =
        (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ ((4 * α - 1) / (1 - 2 * α)) *
          ((m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α) * (2 : ℕ)))⁻¹ := by
      field_simp [hr_ne, ne_of_gt (Real.rpow_pos_of_pos hb_pos _)]
    rw [hnum_cancel, ← Real.rpow_neg (le_of_lt hb_pos), ← Real.rpow_add hb_pos]
    congr 1; push_cast; field_simp [ne_of_gt h12α_pos]; ring
  rw [hquot]
  refine ⟨?_, Real.rpow_pos_of_pos hb_pos _⟩
  rw [← Real.rpow_mul (le_of_lt hb_pos)]
  dsimp [φ]
  rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hb_pos)]
  have hexp_eq : -(1 - 2 * α)⁻¹ * α = -(2 * α / (1 - 2 * α) * (1 / 2)) := by
    field_simp [ne_of_gt h12α_pos]
  rw [hexp_eq, Real.rpow_neg (le_of_lt hb_pos), ← one_div]

/-- Theorem 3.7 (, sufficiency for `α < 0 ∨ 1/2 < α`): For `α ∉ [0, 1/2]`, `m > 0`,
and `0 ≤ a < b ≤ √(2α/(2α - 1) m)`,
`f(r) = c₀ + s ∫_{r₀}^r spacelikeAxisSpacelikeProfileGen α m t dt` defines a spacelike rotational
`K^α`-translator with spacelike axis. -/
theorem isSpacelikeKAlphaTranslatorOn_spacelikeAxis_not_mem_Icc {α m c₀ s a b : ℝ}
    (hα_out : α < 0 ∨ 1 / 2 < α) (hm : 0 < m)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.sqrt (2 * α / (2 * α - 1) * m))
    (hs : s ^ 2 = 1) :
    let f : ℝ → ℝ :=
      fun r ↦ c₀ + s * ∫ t in ((a + b) / 2)..r, spacelikeAxisSpacelikeProfileGen α m t
    IsSpacelikeKAlphaTranslatorOn α ![-1, 0, 0]
      (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f)
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b} := by
  have hα_ne : α ≠ 0 := by rcases hα_out with h | h <;> linarith
  have h2α_ne : 2 * α - 1 ≠ 0 := by rcases hα_out with h | h <;> linarith
  have h12α_ne : 1 - 2 * α ≠ 0 := by rcases hα_out with h | h <;> linarith
  have hcoeff_pos : 0 < (2 * α - 1) / (2 * α) := by
    rcases hα_out with h | h
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
  have hinv_pos : 0 < 2 * α / (2 * α - 1) := by
    rcases hα_out with h | h
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
  have hbase_pos : ∀ r ∈ Set.Ioo a b, 0 < m - (2 * α - 1) / (2 * α) * r ^ 2 := by
    intro r hr
    have hr_pos : 0 < r := lt_of_le_of_lt ha hr.1
    have hr_lt : r < Real.sqrt (2 * α / (2 * α - 1) * m) := lt_of_lt_of_le hr.2 hb
    have hprod_pos : 0 < 2 * α / (2 * α - 1) * m := mul_pos hinv_pos hm
    have hr_sq : r ^ 2 < 2 * α / (2 * α - 1) * m := by
      calc r ^ 2 < Real.sqrt (2 * α / (2 * α - 1) * m) ^ 2 :=
            by nlinarith [Real.sqrt_nonneg (2 * α / (2 * α - 1) * m), hr_lt]
        _ = 2 * α / (2 * α - 1) * m := Real.sq_sqrt (le_of_lt hprod_pos)
    have hmul_lt : (2 * α - 1) / (2 * α) * r ^ 2 <
        (2 * α - 1) / (2 * α) * (2 * α / (2 * α - 1) * m) :=
      mul_lt_mul_of_pos_left hr_sq hcoeff_pos
    have hcancel : (2 * α - 1) / (2 * α) * (2 * α / (2 * α - 1) * m) = m := by
      field_simp [hα_ne, h2α_ne]
    linarith
  let φ : ℝ → ℝ := fun r ↦ (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α))
  have hφ_pos : ∀ r ∈ Set.Ioo a b, 0 < φ r := fun r hr ↦
    Real.rpow_pos_of_pos (hbase_pos r hr) _
  have hφ_cont : ContinuousOn φ (Set.Ioo a b) := by
    refine ContinuousOn.rpow_const ?_ (fun r hr ↦ Or.inl (ne_of_gt (hbase_pos r hr)))
    fun_prop
  have hφ_at : ∀ r ∈ Set.Ioo a b,
      HasDerivAt φ
        (2 * r * (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ ((4 * α - 1) / (1 - 2 * α))) r := by
    intro r hr
    have hbase_at : HasDerivAt (fun t : ℝ ↦ m - (2 * α - 1) / (2 * α) * t ^ 2)
        (-(2 * α - 1) / α * r) r := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
        convert (hasDerivAt_id r).fun_mul (hasDerivAt_id r) using 1
        · ext t; simp [sq]
        · simp only [id_eq]; ring
      convert (hsq.const_mul ((2 * α - 1) / (2 * α))).const_sub m using 1
      field_simp [hα_ne]
    have hrpow :=
      hbase_at.rpow_const (p := 2 * α / (1 - 2 * α)) (Or.inl (ne_of_gt (hbase_pos r hr)))
    convert hrpow using 1
    have hexp : 2 * α / (1 - 2 * α) - 1 = (4 * α - 1) / (1 - 2 * α) := by
      rw [div_sub_one h12α_ne]; ring
    rw [hexp]
    have hb_ne : m - (2 * α - 1) / (2 * α) * r ^ 2 ≠ 0 := ne_of_gt (hbase_pos r hr)
    field_simp [hα_ne, h12α_ne, hb_ne]; ring
  refine isSpacelikeKAlphaTranslatorOn_spacelikeAxis_of_profile (φ := φ) ha hab hs
    hφ_cont hφ_pos (fun r hr ↦ (hφ_at r hr).differentiableAt) ?_
  intro r hr
  have hr_pos : 0 < r := lt_of_le_of_lt ha hr.1
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hb_pos : 0 < m - (2 * α - 1) / (2 * α) * r ^ 2 := hbase_pos r hr
  rw [(hφ_at r hr).deriv]
  have hquot : 2 * r * (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ ((4 * α - 1) / (1 - 2 * α)) /
      (2 * r * φ r ^ 2) = (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (-(1 / (1 - 2 * α))) := by
    dsimp [φ]
    rw [← Real.rpow_natCast ((m - _) ^ _), ← Real.rpow_mul (le_of_lt hb_pos)]
    have hnum_cancel : 2 * r * (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ ((4 * α - 1) / (1 - 2 * α)) /
        (2 * r * (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α) * (2 : ℕ))) =
        (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ ((4 * α - 1) / (1 - 2 * α)) *
          ((m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α) * (2 : ℕ)))⁻¹ := by
      field_simp [hr_ne, ne_of_gt (Real.rpow_pos_of_pos hb_pos _)]
    rw [hnum_cancel, ← Real.rpow_neg (le_of_lt hb_pos), ← Real.rpow_add hb_pos]
    congr 1; push_cast; field_simp [h12α_ne]; ring
  rw [hquot]
  refine ⟨?_, Real.rpow_pos_of_pos hb_pos _⟩
  rw [← Real.rpow_mul (le_of_lt hb_pos)]
  dsimp [φ]
  rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hb_pos)]
  have hexp_eq : -(1 - 2 * α)⁻¹ * α = -(2 * α / (1 - 2 * α) * (1 / 2)) := by
    field_simp [h12α_ne]
  rw [hexp_eq, Real.rpow_neg (le_of_lt hb_pos), ← one_div]

/-! ### Corollary 3.8: Non-Existence of Orthogonal Axis Intersection -/

/-- Corollary 3.8: There are no spacelike rotational `K^α`-translators with
spacelike axis intersecting the rotation axis orthogonally (`lim_{r → 0⁺} f'(r) = 0`), because
every spacelike surface `\eqref{p21}` satisfies `f'(r)² > 1` on `(0, b)`. -/
theorem not_orthogonal_axis_spacelike_spacelikeAxis {α b θ₁ θ₂ : ℝ} {v : Fin 3 → ℝ}
    {f : ℝ → ℝ} {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hb : 0 < b) (hθ : θ₁ < θ₂)
    (hf1 : DifferentiableOn ℝ f (Set.Ioo 0 b))
    (hsol : IsSpacelikeKAlphaTranslatorOn α v (rotSpacelikeAxisHyperbolicParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo 0 b ∧ x 1 ∈ Set.Ioo θ₁ θ₂}) :
    ¬Filter.Tendsto (deriv f) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro htend
  have hev_sq : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), deriv f r ^ 2 < 1 := by
    have hsq_tend : Filter.Tendsto (fun r ↦ deriv f r ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 ^ 2)) := htend.pow 2
    rw [zero_pow two_ne_zero] at hsq_tend
    exact hsq_tend.eventually (Iio_mem_nhds zero_lt_one)
  have hev_ioo : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), r ∈ Set.Ioo 0 b := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hb] with r hr_lt hr_pos
    exact ⟨hr_pos, hr_lt⟩
  obtain ⟨r, hr_lt1, hr_mem⟩ := (hev_sq.and hev_ioo).exists
  have hθ₀ : (θ₁ + θ₂) / 2 ∈ Set.Ioo θ₁ θ₂ := ⟨by linarith, by linarith⟩
  have hsp : 1 < deriv f r ^ 2 :=
    (rotSpacelikeAxisHyperbolic_spacelike_iff (x := ![r, (θ₁ + θ₂) / 2])
      (hf1.differentiableAt (isOpen_Ioo.mem_nhds hr_mem)) (ne_of_gt hr_mem.1)).mp
      (hsol ![r, (θ₁ + θ₂) / 2] ⟨hr_mem, hθ₀⟩).1
  linarith

/-! ### Corollary 3.9 (`α = 1/4`): Explicit Closed-Form Solution -/

/-- Explicit closed-form generating curve for spacelike rotational `K^(1/4)`-translators with
spacelike axis (`m > -1`, repaired sign):
`F(r) = (1/2) (r √(1 + m + r²) + (1 + m) arsinh(r / √(1 + m)))`. -/
noncomputable def spacelikeAxisQuarterAntideriv (m r : ℝ) : ℝ :=
  (1 / 2) * (r * Real.sqrt (1 + m + r ^ 2) +
    (1 + m) * Real.arsinh (r / Real.sqrt (1 + m)))

/-- Defining equation for `spacelikeAxisQuarterAntideriv`. -/
theorem spacelikeAxisQuarterAntideriv_def (m r : ℝ) :
    spacelikeAxisQuarterAntideriv m r =
      (1 / 2) * (r * Real.sqrt (1 + m + r ^ 2) +
        (1 + m) * Real.arsinh (r / Real.sqrt (1 + m))) := rfl

/-- Derivative of `spacelikeAxisQuarterAntideriv m` is `√(1 + m + r²)` for `m > -1`. -/
theorem hasDerivAt_spacelikeAxisQuarterAntideriv {m : ℝ} (hm : -1 < m) (r : ℝ) :
    HasDerivAt (spacelikeAxisQuarterAntideriv m) (Real.sqrt (1 + m + r ^ 2)) r := by
  have hm1 : 0 < 1 + m := by linarith
  have hsq_m : Real.sqrt (1 + m) ^ 2 = 1 + m := Real.sq_sqrt (le_of_lt hm1)
  have hsq_m_ne : Real.sqrt (1 + m) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm1)
  have hrad_pos : 0 < 1 + m + r ^ 2 := by positivity
  have hsq_r : Real.sqrt (1 + m + r ^ 2) ^ 2 = 1 + m + r ^ 2 := Real.sq_sqrt (le_of_lt hrad_pos)
  have hsq_r_ne : Real.sqrt (1 + m + r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrad_pos)
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 + m + t ^ 2) (2 * r) r := by
    convert ((hasDerivAt_id r).fun_mul (hasDerivAt_id r)).const_add (1 + m) using 1
    · ext t; simp [sq]
    · simp only [id_eq]; ring
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + m + t ^ 2))
      (2 * r / (2 * Real.sqrt (1 + m + r ^ 2))) r :=
    hinner.sqrt (ne_of_gt hrad_pos)
  have hterm1 : HasDerivAt (fun t : ℝ ↦ t * Real.sqrt (1 + m + t ^ 2))
      (1 * Real.sqrt (1 + m + r ^ 2) + r * (2 * r / (2 * Real.sqrt (1 + m + r ^ 2)))) r :=
    (hasDerivAt_id r).fun_mul hsqrt
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (1 + m)) (1 / Real.sqrt (1 + m)) r :=
    (hasDerivAt_id r).div_const (Real.sqrt (1 + m))
  have harsinh : HasDerivAt (fun t : ℝ ↦ Real.arsinh (t / Real.sqrt (1 + m)))
      ((1 / Real.sqrt (1 + m)) / Real.sqrt (1 + (r / Real.sqrt (1 + m)) ^ 2)) r := by
    change HasDerivAt (Real.arsinh ∘ fun t ↦ t / Real.sqrt (1 + m)) _ r
    convert (Real.hasDerivAt_arsinh (r / Real.sqrt (1 + m))).comp r hdiv using 1
    ring
  have hsq_comb : Real.sqrt (1 + m) * Real.sqrt (1 + (r / Real.sqrt (1 + m)) ^ 2) =
      Real.sqrt (1 + m + r ^ 2) := by
    rw [← Real.sqrt_mul (le_of_lt hm1)]
    congr 1
    field_simp [hsq_m_ne]
    rw [hsq_m]
  have harsinh_simpl : (1 + m) * ((1 / Real.sqrt (1 + m)) /
      Real.sqrt (1 + (r / Real.sqrt (1 + m)) ^ 2)) =
      (1 + m) / Real.sqrt (1 + m + r ^ 2) := by
    rw [← hsq_comb]
    field_simp [hsq_m_ne, ne_of_gt (Real.sqrt_pos.mpr (by positivity :
      0 < 1 + (r / Real.sqrt (1 + m)) ^ 2))]
  have hcomb := (hterm1.fun_add (harsinh.const_mul (1 + m))).const_mul (1 / 2)
  rw [harsinh_simpl] at hcomb
  convert hcomb using 1
  · ext y; unfold spacelikeAxisQuarterAntideriv; ring
  · field_simp [hsq_r_ne]
    rw [hsq_r]; ring

/-- Corollary 3.9 (`α = 1/4`, sufficiency): For `m > -1` and `s ∈ {1, -1}`, the explicit closed-form
generating function `f(r) = c₀ + s * spacelikeAxisQuarterAntideriv m r` defines a spacelike
rotational `K^(1/4)`-translator with speed `(-1, 0, 0)` on `(0, ∞)` (if `m ≥ 0`) or
`(√(-m), ∞)` (if `-1 < m < 0`). -/
theorem isSpacelikeKAlphaTranslatorOn_spacelikeAxis_quarter {m c₀ s a b : ℝ}
    (hm : -1 < m) (hs : s ^ 2 = 1)
    (ha : (if 0 ≤ m then 0 else Real.sqrt (-m)) ≤ a) (_hab : a < b) :
    let f : ℝ → ℝ := fun r ↦ c₀ + s * spacelikeAxisQuarterAntideriv m r
    IsSpacelikeKAlphaTranslatorOn (1 / 4) ![-1, 0, 0]
      (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f)
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b} := by
  intro f x hx
  have hr : x 0 ∈ Set.Ioo a b := hx
  have ha_nonneg : 0 ≤ a := by
    split_ifs at ha with hm0
    · exact ha
    · exact le_trans (Real.sqrt_nonneg _) ha
  have hr_pos : 0 < x 0 := lt_of_le_of_lt ha_nonneg hr.1
  have hr_ne : x 0 ≠ 0 := ne_of_gt hr_pos
  have hmr_pos : 0 < m + x 0 ^ 2 := by
    by_cases hm0 : 0 ≤ m
    · positivity
    · push Not at hm0
      have ha_neg : Real.sqrt (-m) ≤ a := by simpa [not_le.mpr hm0] using ha
      have hsq : Real.sqrt (-m) < x 0 := lt_of_le_of_lt ha_neg hr.1
      have hsq2 : -m < x 0 ^ 2 := by
        calc -m = Real.sqrt (-m) ^ 2 := (Real.sq_sqrt (by linarith)).symm
          _ < x 0 ^ 2 := by nlinarith [Real.sqrt_nonneg (-m), hsq]
      linarith
  have hrad_pos : 0 < 1 + m + x 0 ^ 2 := by linarith
  have hsq_rad : Real.sqrt (1 + m + x 0 ^ 2) ^ 2 = 1 + m + x 0 ^ 2 :=
    Real.sq_sqrt (le_of_lt hrad_pos)
  have hsq_rad_ne : Real.sqrt (1 + m + x 0 ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrad_pos)
  have hf_at : ∀ r : ℝ, HasDerivAt f (s * Real.sqrt (1 + m + r ^ 2)) r := by
    intro r
    simpa [f] using ((hasDerivAt_spacelikeAxisQuarterAntideriv hm r).const_mul s).const_add c₀
  have hf_nhds : ∀ᶠ r in nhds (x 0), DifferentiableAt ℝ f r :=
    Filter.Eventually.of_forall fun r ↦ (hf_at r).differentiableAt
  have hderiv_f : deriv f = fun r ↦ s * Real.sqrt (1 + m + r ^ 2) :=
    funext fun r ↦ (hf_at r).deriv
  have hf2_at : HasDerivAt (deriv f) (s * (2 * x 0 / (2 * Real.sqrt (1 + m + x 0 ^ 2)))) (x 0) := by
    rw [hderiv_f]
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 + m + t ^ 2) (2 * x 0) (x 0) := by
      convert ((hasDerivAt_id (x 0)).fun_mul (hasDerivAt_id (x 0))).const_add (1 + m) using 1
      · ext t; simp [sq]
      · simp only [id_eq]; ring
    exact (hinner.sqrt (ne_of_gt hrad_pos)).const_mul s
  have hdf : deriv f (x 0) = s * Real.sqrt (1 + m + x 0 ^ 2) := (hf_at (x 0)).deriv
  have hddf : deriv (deriv f) (x 0) = s * (2 * x 0 / (2 * Real.sqrt (1 + m + x 0 ^ 2))) :=
    hf2_at.deriv
  have hdf_sq : deriv f (x 0) ^ 2 = 1 + m + x 0 ^ 2 := by
    rw [hdf, mul_pow, hs, one_mul, hsq_rad]
  have hsp : 1 < deriv f (x 0) ^ 2 := by linarith
  have h1_eq : deriv f (x 0) ^ 2 - 1 = m + x 0 ^ 2 := by linarith
  have hK : PseudoEuclidean.gaussCurv minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f) x = 1 / (m + x 0 ^ 2) ^ 2 := by
    rw [rotSpacelikeAxisHyperbolic_gaussCurv_spacelike hf_nhds hf2_at.differentiableAt hr_ne hsp,
      h1_eq, hdf, hddf]
    have hnum : (s * Real.sqrt (1 + m + x 0 ^ 2)) *
        (s * (2 * x 0 / (2 * Real.sqrt (1 + m + x 0 ^ 2)))) = x 0 := by
      calc (s * Real.sqrt (1 + m + x 0 ^ 2)) *
            (s * (2 * x 0 / (2 * Real.sqrt (1 + m + x 0 ^ 2))))
          = s ^ 2 * (Real.sqrt (1 + m + x 0 ^ 2) / Real.sqrt (1 + m + x 0 ^ 2)) * x 0 := by ring
        _ = 1 * 1 * x 0 := by rw [hs, div_self hsq_rad_ne]
        _ = x 0 := by ring
    rw [hnum]
    field_simp [hr_ne, ne_of_gt hmr_pos]
  have hK_pos : 0 < PseudoEuclidean.gaussCurv minkowski3Sign
      (rotSpacelikeAxisHyperbolicParam f) (rotSpacelikeAxisHyperbolicSpacelikeNormal f) x := by
    rw [hK]; positivity
  have hsp_surf := (rotSpacelikeAxisHyperbolic_spacelike_iff
    (hf_at (x 0)).differentiableAt hr_ne).mpr hsp
  refine ⟨hsp_surf, hsp_surf.isNonDegenerateAt,
    (rotSpacelikeAxisHyperbolicSpacelikeNormal_isUnitNormalAt
      (hf_at (x 0)).differentiableAt hsp).1, hK_pos, ?_⟩
  rw [hK, rotSpacelikeAxisHyperbolicSpacelikeNormal_def, minkowski3Inner_smul_left,
    minkowski3Inner_vec3]
  have hlhs : (1 / (m + x 0 ^ 2) ^ 2) ^ (1 / 4 : ℝ) = 1 / Real.sqrt (m + x 0 ^ 2) := by
    rw [one_div, one_div, Real.inv_rpow (sq_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (m + x 0 ^ 2), ← Real.rpow_mul (le_of_lt hmr_pos)]
    norm_num
  have hsqrt_eq : Real.sqrt (deriv f (x 0) ^ 2 - 1) = Real.sqrt (m + x 0 ^ 2) := by rw [h1_eq]
  rw [hlhs, hsqrt_eq]
  ring

/-- Logarithmic closed-form generating curve for spacelike rotational `K^(1/4)`-translators with
spacelike axis (`\eqref{p21}`, valid for all `m : ℝ` on `(max 0 √(-m), ∞)`):
`F(r) = (1/2) (r √(1 + m + r²) + (1 + m) log(r + √(1 + m + r²)))`. -/
noncomputable def spacelikeAxisQuarterLogClosedForm (m r : ℝ) : ℝ :=
  (1 / 2) * (r * Real.sqrt (1 + m + r ^ 2) +
    (1 + m) * Real.log (r + Real.sqrt (1 + m + r ^ 2)))

/-- Defining equation for `spacelikeAxisQuarterLogClosedForm`. -/
theorem spacelikeAxisQuarterLogClosedForm_def (m r : ℝ) :
    spacelikeAxisQuarterLogClosedForm m r =
      (1 / 2) * (r * Real.sqrt (1 + m + r ^ 2) +
        (1 + m) * Real.log (r + Real.sqrt (1 + m + r ^ 2))) := rfl

/-- At `m = -1` and `r ≥ 0`, `spacelikeAxisQuarterLogClosedForm (-1) r` simplifies to the
parabola `(1/2) r²`. -/
theorem spacelikeAxisQuarterLogClosedForm_neg_one {r : ℝ} (hr : 0 ≤ r) :
    spacelikeAxisQuarterLogClosedForm (-1) r = (1 / 2) * r ^ 2 := by
  rw [spacelikeAxisQuarterLogClosedForm_def, show (1 : ℝ) + (-1) + r ^ 2 = r ^ 2 by ring,
    Real.sqrt_sq hr]
  ring

/-- Derivative of `spacelikeAxisQuarterLogClosedForm m` is `√(1 + m + r²)` whenever `r > 0` and
`1 + m + r² > 0` (in particular on `(max 0 √(-m), ∞)` for every `m : ℝ`). -/
theorem hasDerivAt_spacelikeAxisQuarterLogClosedForm {m r : ℝ}
    (hr_pos : 0 < r) (hrad : 0 < 1 + m + r ^ 2) :
    HasDerivAt (spacelikeAxisQuarterLogClosedForm m) (Real.sqrt (1 + m + r ^ 2)) r := by
  have hsq_r_ne : Real.sqrt (1 + m + r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrad)
  have hsum_pos : 0 < r + Real.sqrt (1 + m + r ^ 2) := by positivity
  have hsum_ne : r + Real.sqrt (1 + m + r ^ 2) ≠ 0 := ne_of_gt hsum_pos
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 + m + t ^ 2) (2 * r) r := by
    convert ((hasDerivAt_id r).fun_mul (hasDerivAt_id r)).const_add (1 + m) using 1
    · ext t; simp [sq]
    · simp only [id_eq]; ring
  have hsqrt := hinner.sqrt (ne_of_gt hrad)
  have hlog : HasDerivAt (fun t ↦ Real.log (t + Real.sqrt (1 + m + t ^ 2)))
      (1 / Real.sqrt (1 + m + r ^ 2)) r := by
    convert ((hasDerivAt_id r).fun_add hsqrt).log hsum_ne using 1
    · ext t; simp
    · simp only [id_eq]; field_simp [hsq_r_ne, hsum_ne]; ring
  convert (((hasDerivAt_id r).fun_mul hsqrt).fun_add (hlog.const_mul (1 + m))).const_mul (1 / 2)
    using 1
  · ext y; dsimp [spacelikeAxisQuarterLogClosedForm]
  · simp only [id_eq]; field_simp [hsq_r_ne]; rw [Real.sq_sqrt (le_of_lt hrad)]; ring

private lemma spacelikeAxis_quarter_pos_of_mem {m a r : ℝ}
    (ha : (if 0 ≤ m then 0 else Real.sqrt (-m)) ≤ a) (hr : a < r) :
    0 < r ∧ 0 < m + r ^ 2 := by
  by_cases hm0 : 0 ≤ m
  · have ha0 : 0 ≤ a := by simpa [hm0] using ha
    have hr_pos : 0 < r := lt_of_le_of_lt ha0 hr
    exact ⟨hr_pos, by positivity⟩
  · push Not at hm0
    have ha_sq : Real.sqrt (-m) ≤ a := by simpa [not_le.mpr hm0] using ha
    have hsq_lt : Real.sqrt (-m) < r := lt_of_le_of_lt ha_sq hr
    have hr_pos : 0 < r := lt_of_le_of_lt (Real.sqrt_nonneg _) hsq_lt
    have hr2_gt : -m < r ^ 2 := by
      calc -m = Real.sqrt (-m) ^ 2 := (Real.sq_sqrt (by linarith)).symm
        _ < r ^ 2 := by nlinarith [Real.sqrt_nonneg (-m), hsq_lt]
    exact ⟨hr_pos, by linarith⟩

private lemma isSpacelikeHyperbolic_quarter_of_hasDerivAt {m s a b : ℝ} {f : ℝ → ℝ}
    (hs : s ^ 2 = 1) (ha : (if 0 ≤ m then 0 else Real.sqrt (-m)) ≤ a)
    (hf_at : ∀ r ∈ Set.Ioo a b, HasDerivAt f (s * Real.sqrt (1 + m + r ^ 2)) r) :
    IsSpacelikeKAlphaTranslatorOn (1 / 4) ![-1, 0, 0]
      (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f)
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b} := by
  intro x hx
  have hr : x 0 ∈ Set.Ioo a b := hx
  obtain ⟨hr_pos, hmr_pos⟩ := spacelikeAxis_quarter_pos_of_mem ha hr.1
  have hr_ne : x 0 ≠ 0 := ne_of_gt hr_pos
  have hrad_pos : 0 < 1 + m + x 0 ^ 2 := by linarith
  have hsq_rad_ne : Real.sqrt (1 + m + x 0 ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrad_pos)
  have hf_nhds : ∀ᶠ r in nhds (x 0), DifferentiableAt ℝ f r := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with r hrm
    exact (hf_at r hrm).differentiableAt
  have hev : deriv f =ᶠ[nhds (x 0)] fun r ↦ s * Real.sqrt (1 + m + r ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with r hrm
    exact (hf_at r hrm).deriv
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 + m + t ^ 2) (2 * x 0) (x 0) := by
    convert ((hasDerivAt_id (x 0)).fun_mul (hasDerivAt_id (x 0))).const_add (1 + m) using 1
    · ext t; simp [sq]
    · simp only [id_eq]; ring
  have hf2_at : HasDerivAt (deriv f) (s * (2 * x 0 / (2 * Real.sqrt (1 + m + x 0 ^ 2)))) (x 0) :=
    ((hinner.sqrt (ne_of_gt hrad_pos)).const_mul s).congr_of_eventuallyEq hev
  have hdf : deriv f (x 0) = s * Real.sqrt (1 + m + x 0 ^ 2) := (hf_at (x 0) hr).deriv
  have hdf_sq : deriv f (x 0) ^ 2 = 1 + m + x 0 ^ 2 := by
    rw [hdf, mul_pow, hs, one_mul, Real.sq_sqrt (le_of_lt hrad_pos)]
  have hsp : 1 < deriv f (x 0) ^ 2 := by linarith
  have h1_eq : deriv f (x 0) ^ 2 - 1 = m + x 0 ^ 2 := by linarith
  have hK : PseudoEuclidean.gaussCurv minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f) x = 1 / (m + x 0 ^ 2) ^ 2 := by
    rw [rotSpacelikeAxisHyperbolic_gaussCurv_spacelike hf_nhds hf2_at.differentiableAt hr_ne hsp,
      h1_eq, hdf, hf2_at.deriv]
    have hnum : (s * Real.sqrt (1 + m + x 0 ^ 2)) *
        (s * (2 * x 0 / (2 * Real.sqrt (1 + m + x 0 ^ 2)))) = x 0 := by
      calc (s * Real.sqrt (1 + m + x 0 ^ 2)) *
            (s * (2 * x 0 / (2 * Real.sqrt (1 + m + x 0 ^ 2))))
          = s ^ 2 * (Real.sqrt (1 + m + x 0 ^ 2) / Real.sqrt (1 + m + x 0 ^ 2)) * x 0 := by ring
        _ = x 0 := by rw [hs, div_self hsq_rad_ne]; ring
    rw [hnum]
    field_simp [hr_ne, ne_of_gt hmr_pos]
  have hsp_surf := (rotSpacelikeAxisHyperbolic_spacelike_iff
    (hf_at (x 0) hr).differentiableAt hr_ne).mpr hsp
  refine ⟨hsp_surf, hsp_surf.isNonDegenerateAt,
    (rotSpacelikeAxisHyperbolicSpacelikeNormal_isUnitNormalAt
      (hf_at (x 0) hr).differentiableAt hsp).1, by rw [hK]; positivity, ?_⟩
  rw [hK, rotSpacelikeAxisHyperbolicSpacelikeNormal_def, minkowski3Inner_smul_left,
    minkowski3Inner_vec3]
  have hlhs : (1 / (m + x 0 ^ 2) ^ 2) ^ (1 / 4 : ℝ) = 1 / Real.sqrt (m + x 0 ^ 2) := by
    rw [one_div, one_div, Real.inv_rpow (sq_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (m + x 0 ^ 2), ← Real.rpow_mul (le_of_lt hmr_pos)]
    norm_num
  rw [hlhs, h1_eq]
  ring

/-- **Corollary 3.9 (`α = 1/4`, `m = -1` parabola branch)**: for `s ∈ {1, -1}` and `1 ≤ a`, the
parabola `f(r) = c₀ + s * ((1/2) r²)` defines a spacelike rotational `K^(1/4)`-translator with
spacelike axis (`\eqref{p21}`) and speed `(-1, 0, 0)` on `(1, ∞)`. -/
theorem isSpacelikeKAlphaTranslatorOn_spacelikeAxis_quarter_parabola {c₀ s a b : ℝ}
    (hs : s ^ 2 = 1) (ha : 1 ≤ a) :
    let f : ℝ → ℝ := fun r ↦ c₀ + s * ((1 / 2) * r ^ 2)
    IsSpacelikeKAlphaTranslatorOn (1 / 4) ![-1, 0, 0]
      (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f)
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b} := by
  have ha' : (if (0 : ℝ) ≤ -1 then 0 else Real.sqrt (-(-1 : ℝ))) ≤ a := by
    rw [ite_eq_right (by norm_num), show -(-1 : ℝ) = 1 by norm_num, Real.sqrt_one]
    exact ha
  refine isSpacelikeHyperbolic_quarter_of_hasDerivAt (m := -1) hs ha' fun r hr ↦ ?_
  have hr_pos : 0 < r := lt_of_le_of_lt (by linarith) hr.1
  have hsq : HasDerivAt (fun t : ℝ ↦ (1 / 2) * t ^ 2) (Real.sqrt (1 + (-1 : ℝ) + r ^ 2)) r := by
    rw [show (1 : ℝ) + (-1) + r ^ 2 = r ^ 2 by ring, Real.sqrt_sq (le_of_lt hr_pos)]
    convert ((hasDerivAt_id r).fun_mul (hasDerivAt_id r)).const_mul (1 / 2) using 1
    · ext t; simp [sq]
    · simp only [id_eq]; ring
  simpa using (hsq.const_mul s).const_add c₀

/-- **Corollary 3.9 (`α = 1/4`, `m < -1` logarithmic/arcosh branch)**: for `m < -1`, `s ∈ {1, -1}`,
and `√(-m) ≤ a`, `f(r) = c₀ + s * spacelikeAxisQuarterLogClosedForm m r` defines a spacelike
rotational `K^(1/4)`-translator with spacelike axis (`\eqref{p21}`) on `(√(-m), ∞)`. -/
theorem isSpacelikeKAlphaTranslatorOn_spacelikeAxis_quarter_lt_neg_one {m c₀ s a b : ℝ}
    (hm : m < -1) (hs : s ^ 2 = 1) (ha : Real.sqrt (-m) ≤ a) :
    let f : ℝ → ℝ := fun r ↦ c₀ + s * spacelikeAxisQuarterLogClosedForm m r
    IsSpacelikeKAlphaTranslatorOn (1 / 4) ![-1, 0, 0]
      (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f)
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b} := by
  have ha' : (if 0 ≤ m then 0 else Real.sqrt (-m)) ≤ a := by
    rw [ite_eq_right (by linarith)]; exact ha
  refine isSpacelikeHyperbolic_quarter_of_hasDerivAt hs ha' fun r hr ↦ ?_
  obtain ⟨hr_pos, hmr_pos⟩ := spacelikeAxis_quarter_pos_of_mem ha' hr.1
  have hrad : 0 < 1 + m + r ^ 2 := by linarith
  simpa using ((hasDerivAt_spacelikeAxisQuarterLogClosedForm hr_pos
    hrad).const_mul s).const_add c₀

/-- **Corollary 3.9 (`α = 1/4`, unified sufficiency for all `m : ℝ`)**: for every `m : ℝ`,
`s ∈ {1, -1}`, and `(if 0 ≤ m then 0 else √(-m)) ≤ a`,
`f(r) = c₀ + s * spacelikeAxisQuarterLogClosedForm m r` defines a spacelike rotational
`K^(1/4)`-translator with spacelike axis (`\eqref{p21}`) and speed `(-1, 0, 0)`. -/
theorem isSpacelikeKAlphaTranslatorOn_spacelikeAxis_quarter_all {m c₀ s a b : ℝ}
    (hs : s ^ 2 = 1) (ha : (if 0 ≤ m then 0 else Real.sqrt (-m)) ≤ a) :
    let f : ℝ → ℝ := fun r ↦ c₀ + s * spacelikeAxisQuarterLogClosedForm m r
    IsSpacelikeKAlphaTranslatorOn (1 / 4) ![-1, 0, 0]
      (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f)
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b} := by
  refine isSpacelikeHyperbolic_quarter_of_hasDerivAt hs ha fun r hr ↦ ?_
  obtain ⟨hr_pos, hmr_pos⟩ := spacelikeAxis_quarter_pos_of_mem ha hr.1
  have hrad : 0 < 1 + m + r ^ 2 := by linarith
  simpa using ((hasDerivAt_spacelikeAxisQuarterLogClosedForm hr_pos
    hrad).const_mul s).const_add c₀

private lemma spacelikeAxis_quarter_profile_eq (m r : ℝ) :
    spacelikeAxisSpacelikeProfileGen (1 / 4) m r = Real.sqrt (1 + m + r ^ 2) := by
  rw [spacelikeAxisSpacelikeProfileGen_def]
  have h1 : (2 * ((1 : ℝ) / 4) - 1) / (2 * ((1 : ℝ) / 4)) = -1 := by norm_num
  have h2 : 2 * ((1 : ℝ) / 4) / (1 - 2 * ((1 : ℝ) / 4)) = 1 := by norm_num
  rw [h1, h2, Real.rpow_one]; congr 1; ring

/-- **Corollary 3.9 (`α = 1/4`, necessity / classification)**: every spacelike rotational
`K^(1/4)`-translator with spacelike axis (`\eqref{p21}`) and speed `(-1, 0, 0)` on
`(a, b) × (θ₁, θ₂)` (`0 ≤ a < b`, `θ₁ < θ₂`) has closed-form generating curve
`f(r) = c₀ ± spacelikeAxisQuarterLogClosedForm m r` for some `m : ℝ` with
`(if 0 ≤ m then 0 else √(-m)) ≤ a`. -/
theorem spacelike_spacelikeAxis_quarter_classification {a b θ₁ θ₂ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hθ : θ₁ < θ₂) {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hf1 : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hsol : IsSpacelikeKAlphaTranslatorOn (1 / 4) ![-1, 0, 0]
      (rotSpacelikeAxisHyperbolicParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo θ₁ θ₂}) :
    ∃ m : ℝ, (if 0 ≤ m then 0 else Real.sqrt (-m)) ≤ a ∧
      ∃ c₀ : ℝ,
        (∀ r ∈ Set.Ioo a b, f r = c₀ + spacelikeAxisQuarterLogClosedForm m r) ∨
        (∀ r ∈ Set.Ioo a b, f r = c₀ - spacelikeAxisQuarterLogClosedForm m r) := by
  obtain ⟨_, hmid_case, _⟩ :=
    spacelike_spacelikeAxis_classification (by norm_num) ha hab hθ hf1 hf2 hsol
  obtain ⟨m, hdom, c₁, hcases⟩ := hmid_case ⟨by norm_num, by norm_num⟩
  have hcoef : 2 * ((1 : ℝ) / 4) / (2 * ((1 : ℝ) / 4) - 1) = -1 := by norm_num
  have ha_bound : (if 0 ≤ m then 0 else Real.sqrt (-m)) ≤ a := by
    rcases hdom with hm0 | ⟨hm_neg, ha_sq⟩
    · rw [ite_eq_left hm0]; exact ha
    · rw [ite_eq_right (not_le.mpr hm_neg)]; rw [hcoef, neg_one_mul] at ha_sq; exact ha_sq
  let r₀ : ℝ := (a + b) / 2
  have hr₀ : r₀ ∈ Set.Ioo a b := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
  have hprim : ∀ r ∈ Set.Ioo a b,
      ∫ t in r₀..r, spacelikeAxisSpacelikeProfileGen (1 / 4) m t =
        spacelikeAxisQuarterLogClosedForm m r - spacelikeAxisQuarterLogClosedForm m r₀ := by
    intro r hr
    have hsub : Set.uIcc r₀ r ⊆ Set.Ioo a b := by
      rcases le_total r₀ r with h | h
      · rw [Set.uIcc_of_le h]; exact Set.Icc_subset_Ioo hr₀.1 hr.2
      · rw [Set.uIcc_of_ge h]; exact Set.Icc_subset_Ioo hr.1 hr₀.2
    have hcont : ContinuousOn (spacelikeAxisSpacelikeProfileGen (1 / 4) m) (Set.Ioo a b) := by
      rw [funext (spacelikeAxis_quarter_profile_eq m)]; fun_prop
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ ?_)
      (hcont.mono hsub).intervalIntegrable
    rw [spacelikeAxis_quarter_profile_eq]
    obtain ⟨hx_pos, hmx_pos⟩ := spacelikeAxis_quarter_pos_of_mem ha_bound (hsub hx).1
    exact hasDerivAt_spacelikeAxisQuarterLogClosedForm hx_pos (by linarith)
  refine ⟨m, ha_bound, ?_⟩
  rcases hcases with hpos | hneg
  · exact ⟨c₁ - spacelikeAxisQuarterLogClosedForm m r₀,
      Or.inl fun r hr ↦ by rw [hpos r hr, hprim r hr]; ring⟩
  · exact ⟨c₁ + spacelikeAxisQuarterLogClosedForm m r₀,
      Or.inr fun r hr ↦ by rw [hneg r hr, hprim r hr]; ring⟩

/-- **Corollary 3.9 (`α = 1/4`, explicit three-branch classification)**: every spacelike rotational
`K^(1/4)`-translator with spacelike axis (`\eqref{p21}`) and speed `(-1, 0, 0)` on
`(a, b) × (θ₁, θ₂)` (`0 ≤ a < b`, `θ₁ < θ₂`) falls into one of the three explicit parameter
branches:
1. `m > -1` (`arsinh` branch `spacelikeAxisQuarterAntideriv m` on `(max 0 √(-m), ∞)`),
2. `m = -1` (parabola `c₀ ± (1/2) r²` on `(1, ∞)`, so `1 ≤ a`),
3. `m < -1` (logarithmic/arcosh branch `spacelikeAxisQuarterLogClosedForm m` on `(√(-m), ∞)`,
   so `√(-m) ≤ a`). -/
theorem spacelike_spacelikeAxis_quarter_classification_branches {a b θ₁ θ₂ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hθ : θ₁ < θ₂) {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hf1 : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hsol : IsSpacelikeKAlphaTranslatorOn (1 / 4) ![-1, 0, 0]
      (rotSpacelikeAxisHyperbolicParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo θ₁ θ₂}) :
    (∃ m > -1, (if 0 ≤ m then 0 else Real.sqrt (-m)) ≤ a ∧
      ∃ c₀ : ℝ,
        (∀ r ∈ Set.Ioo a b, f r = c₀ + spacelikeAxisQuarterAntideriv m r) ∨
        (∀ r ∈ Set.Ioo a b, f r = c₀ - spacelikeAxisQuarterAntideriv m r)) ∨
    (1 ≤ a ∧
      ∃ c₀ : ℝ,
        (∀ r ∈ Set.Ioo a b, f r = c₀ + (1 / 2) * r ^ 2) ∨
        (∀ r ∈ Set.Ioo a b, f r = c₀ - (1 / 2) * r ^ 2)) ∨
    (∃ m < -1, Real.sqrt (-m) ≤ a ∧
      ∃ c₀ : ℝ,
        (∀ r ∈ Set.Ioo a b, f r = c₀ + spacelikeAxisQuarterLogClosedForm m r) ∨
        (∀ r ∈ Set.Ioo a b, f r = c₀ - spacelikeAxisQuarterLogClosedForm m r)) := by
  obtain ⟨m, ha_bound, c₀, hcases⟩ :=
    spacelike_spacelikeAxis_quarter_classification ha hab hθ hf1 hf2 hsol
  rcases lt_trichotomy (-1) m with hm_gt | h_eq | hm_lt
  · left
    let r₀ : ℝ := (a + b) / 2
    have hr₀ : r₀ ∈ Set.Ioo a b := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
    let δ : ℝ → ℝ := fun r ↦ spacelikeAxisQuarterLogClosedForm m r -
      spacelikeAxisQuarterAntideriv m r
    have hδ_diff : DifferentiableOn ℝ δ (Set.Ioo a b) := fun r hr ↦ by
      obtain ⟨hr_pos, hmr_pos⟩ := spacelikeAxis_quarter_pos_of_mem ha_bound hr.1
      have hrad : 0 < 1 + m + r ^ 2 := by linarith
      exact ((hasDerivAt_spacelikeAxisQuarterLogClosedForm hr_pos hrad).fun_sub
        (hasDerivAt_spacelikeAxisQuarterAntideriv hm_gt r)).differentiableAt.differentiableWithinAt
    have hδ_deriv : ∀ r ∈ Set.Ioo a b, deriv δ r = 0 := fun r hr ↦ by
      obtain ⟨hr_pos, hmr_pos⟩ := spacelikeAxis_quarter_pos_of_mem ha_bound hr.1
      have hrad : 0 < 1 + m + r ^ 2 := by linarith
      have hd := (hasDerivAt_spacelikeAxisQuarterLogClosedForm hr_pos hrad).fun_sub
        (hasDerivAt_spacelikeAxisQuarterAntideriv hm_gt r)
      rw [sub_self] at hd; exact hd.deriv
    have hδ_const : ∀ r ∈ Set.Ioo a b, δ r = δ r₀ := fun r hr ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hδ_diff hδ_deriv hr hr₀
    refine ⟨m, hm_gt, ha_bound, ?_⟩
    rcases hcases with hpos | hneg
    · refine ⟨c₀ + δ r₀, Or.inl fun r hr ↦ ?_⟩
      have hcr : spacelikeAxisQuarterLogClosedForm m r -
          spacelikeAxisQuarterAntideriv m r = δ r₀ := hδ_const r hr
      linarith [hpos r hr]
    · refine ⟨c₀ - δ r₀, Or.inr fun r hr ↦ ?_⟩
      have hcr : spacelikeAxisQuarterLogClosedForm m r -
          spacelikeAxisQuarterAntideriv m r = δ r₀ := hδ_const r hr
      linarith [hneg r hr]
  · right; left
    subst h_eq
    have ha1 : 1 ≤ a := by
      rwa [ite_eq_right (by norm_num), show -(-1 : ℝ) = 1 by norm_num, Real.sqrt_one] at ha_bound
    refine ⟨ha1, c₀, ?_⟩
    rcases hcases with hpos | hneg
    · exact Or.inl fun r hr ↦ by
        rw [hpos r hr, spacelikeAxisQuarterLogClosedForm_neg_one (le_trans ha (le_of_lt hr.1))]
    · exact Or.inr fun r hr ↦ by
        rw [hneg r hr, spacelikeAxisQuarterLogClosedForm_neg_one (le_trans ha (le_of_lt hr.1))]
  · right; right
    have ha_sq : Real.sqrt (-m) ≤ a := by
      rwa [ite_eq_right (by linarith)] at ha_bound
    exact ⟨m, hm_lt, ha_sq, c₀, hcases⟩

end Papers.arxiv_2202_06131
