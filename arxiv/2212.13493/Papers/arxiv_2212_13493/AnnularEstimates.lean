module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, "On blow-up conditions for
   solutions of differential inequalities with $\varphi$-Laplacian", arXiv:2212.13493v1,
   https://arxiv.org/abs/2212.13493v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LogarithmicJensen
public import Papers.arxiv_2212_13493.Comparison
public import Papers.arxiv_2212_13493.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Annular Integral Estimates and Logarithmic-Measure Jensen Inequality

Formalization of Lemmas 3.6, 3.7, 3.8, and 3.9 from Section 3 of A. A. Kon'kov's
*On Blow-up Conditions for Solutions of Differential Inequalities with $\varphi$-Laplacian*
(`arXiv:2212.13493`):

* `Papers.«arxiv-2212.13493».lemma_3_9`: Kon'kov's logarithmic-measure windowed-infimum Jensen
  inequality (`\label{l3.9}`), deduced from `Convex.logJensen_windowedEssInf_intervalIntegral_le`.
* `Papers.«arxiv-2212.13493».thm22FirstBranch`,
  `Papers.«arxiv-2212.13493».lemma_3_6_of_barrier_bound`: annular integral estimate for the first
  branch of condition (2.2.2) in the slow-growth regime $M(r_2) \le 2 M(r_1)$ (`\label{l3.6}`).
* `Papers.«arxiv-2212.13493».lemma_3_7_of_barrier_bound`: annular integral estimate for condition
  (2.1.2) in the slow-growth regime $M(r_2) \le 2 M(r_1)$ (`\label{l3.7}`).
* `Papers.«arxiv-2212.13493».phiSupFun`, `Papers.«arxiv-2212.13493».essSupBallRightLim`,
  `Papers.«arxiv-2212.13493».lemma_3_8_of_barrier_bound`: doubling-sequence annular estimate for
  $\Phi(r) = \sup_{s \in (\sigma^{-1/2} r, r \sigma^{1/2})} s / \eta^{-1}(\varphi^{-1}(1/f(s)))$
  in the fast-growth regime $M(r_2) \ge 2 M(r_1)$ (`\label{l3.8}`).

## Source correspondence

Read against `main.tex` (`arXiv:2212.13493`):

* Lemma 3.6 (`\label{l3.6}`, lines 2114–2232): `thm22FirstBranch`,
  `lemma_3_6_of_barrier_bound`.
* Lemma 3.7 (`\label{l3.7}`, lines 2234–2366): `lemma_3_7_of_barrier_bound`.
* Lemma 3.8 (`\label{l3.8}`, eqs. `(l3.8.1)`–`(l3.8.2)`, lines 2368–2776): `phiSupFun`,
  `essSupBallRightLim`, `lemma_3_8_of_barrier_bound` (see
  `Papers.«arxiv-2212.13493».not_lemma_3_8_without_sqrt_sigma_mul_r0` in `Section3Errata.lean` for
  necessity of $\sigma^{1/2} r_0 \le r_*$).
* Lemma 3.9 (`\label{l3.9}`, lines 2780–2812): `lemma_3_9`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_13493

open TauCeti

/-! ### 1. Lemma 3.9: Logarithmic-measure windowed-infimum Jensen inequality -/

section Lemma39

/-- **Lemma 3.9** (`\label{l3.9}`, `main.tex:2780-2812`): for `1 < μ`, `1 < ν`, a convex function
`H : ℝ → ℝ` on `[0, ∞)` with `H 0 = 0` and `∀ x ≥ 0, 0 ≤ H x`, positive `0 < t₁` with
`μ * t₁ ≤ t₂`, and `Φ ≥ 0` on `(t₁, t₂)` with `t ↦ Φ t / t` interval-integrable on `t₁..t₂`,
`A * ∫ t in t₁..t₂, H (B * Ψ t) / t ≤ H (∫ t in t₁..t₂, Φ t / t)` where
`A = Convex.logJensenConstA μ ν > 0`, `B = Convex.logJensenConstB μ ν > 0`, and
`Ψ t = Convex.windowedEssInf ν t₁ t₂ Φ t`. -/
theorem lemma_3_9 {μ ν t₁ t₂ : ℝ} (hμ : 1 < μ) (hν : 1 < ν)
    {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) (ht₁ : 0 < t₁) (ht₁₂ : μ * t₁ ≤ t₂)
    {Φ : ℝ → ℝ} (hΦ_nonneg : ∀ t ∈ Ioo t₁ t₂, 0 ≤ Φ t)
    (hΦ_int : IntervalIntegrable (fun t ↦ Φ t / t) volume t₁ t₂) :
    Convex.logJensenConstA μ ν *
        (∫ t in t₁..t₂,
          H (Convex.logJensenConstB μ ν * Convex.windowedEssInf ν t₁ t₂ Φ t) / t) ≤
      H (∫ t in t₁..t₂, Φ t / t) :=
  Convex.logJensen_windowedEssInf_intervalIntegral_le hμ hν hconv hH0 hH_nonneg ht₁ ht₁₂
    hΦ_nonneg hΦ_int

end Lemma39

/-! ### 2. Auxiliary definitions and analytical helpers -/

section DefinitionsAndHelpers

/-- First branch of the source integrand in condition (2.2.2) (`main.tex:638-649, 2136-2147`),
defined to be `0` when `f r = 0` per Remark 2 (`main.tex:675-677`). -/
@[expose] noncomputable def thm22FirstBranch (φ f : ℝ → ℝ) (r : ℝ) : ℝ :=
  if f r = 0 then 0 else etaTransform φ r / (r * phiInv φ (1 / f r))

theorem thm22FirstBranch_def (φ f : ℝ → ℝ) (r : ℝ) :
    thm22FirstBranch φ f r =
      if f r = 0 then 0 else etaTransform φ r / (r * phiInv φ (1 / f r)) := rfl

@[simp, grind =] theorem thm22FirstBranch_of_eq_zero (φ f : ℝ → ℝ) {r : ℝ} (hfr : f r = 0) :
    thm22FirstBranch φ f r = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hfr h

theorem thm22FirstBranch_of_ne_zero (φ f : ℝ → ℝ) {r : ℝ} (hfr : f r ≠ 0) :
    thm22FirstBranch φ f r = etaTransform φ r / (r * phiInv φ (1 / f r)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hfr

theorem thm22FirstBranch_eq_div (φ f : ℝ → ℝ) (r : ℝ) :
    thm22FirstBranch φ f r = etaTransform φ r / (r * phiInv φ (1 / f r)) := by
  by_cases hfr : f r = 0
  · simp [thm22FirstBranch_of_eq_zero, hfr]
  · exact thm22FirstBranch_of_ne_zero φ f hfr

/-- Windowed supremum function $\Phi(r)$ in Lemma 3.8 (`\label{l3.8.2}`, `main.tex:2398-2416`). -/
@[expose] noncomputable def phiSupFun (σ : ℝ) (φ f : ℝ → ℝ) (r : ℝ) : ℝ :=
  sSup ((fun s ↦ s / etaInv φ (phiInv φ (1 / f s))) ''
    Ioo (r / Real.sqrt σ) (r * Real.sqrt σ))

theorem phiSupFun_def (σ : ℝ) (φ f : ℝ → ℝ) (r : ℝ) :
    phiSupFun σ φ f r =
      sSup ((fun s ↦ s / etaInv φ (phiInv φ (1 / f s))) ''
        Ioo (r / Real.sqrt σ) (r * Real.sqrt σ)) := rfl

/-- Right-hand limit $M(r + 0) = \inf_{r' > r} M(r')$ of the monotone radial essential supremum
$M(r) = \mathrm{ess\,sup}_{\Omega \cap B_r} u$ (`main.tex:2440, 2712`). -/
@[expose] noncomputable def essSupBallRightLim {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) : ℝ :=
  sInf (essSupBall Ω u '' Ioi r)

theorem essSupBallRightLim_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) :
    essSupBallRightLim Ω u r = sInf (essSupBall Ω u '' Ioi r) := rfl

private lemma omegaBall_nonempty_of_gt_r₀ {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {r₀ r : ℝ} (hsphere : ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 r₀).Nonempty)
    (hr : r₀ < r) :
    (omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
  obtain ⟨x, hxΩ, hxs⟩ := hsphere
  refine ⟨x, hxΩ, ?_⟩
  rw [coe_openBallOpens, Metric.mem_ball, dist_zero_right]
  rw [Metric.mem_sphere, dist_zero_right] at hxs
  linarith

private lemma etaTransform_pos_of_profile {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    {t : ℝ} (ht : 0 < t) : 0 < etaTransform φ t :=
  Subadditive.conjScaleTransform_pos (bijOn_phiInv hφ).mapsTo ht

private lemma strictMonoOn_etaTransform_of_profile {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ) :
    StrictMonoOn (etaTransform φ) (Ioi 0) :=
  Subadditive.strictMonoOn_conjScaleTransform (bijOn_phiInv hφ) (strictMonoOn_phiInv hφ)

private lemma etaInv_pos_of_profile {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    {y : ℝ} (hy : 0 < y) : 0 < etaInv φ y :=
  Subadditive.conjScaleInv_pos (bijOn_phiInv hφ) (strictMonoOn_phiInv hφ) hy

private lemma etaInv_nonneg_of_profile {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ) (y : ℝ) :
    0 ≤ etaInv φ y := by
  rcases le_or_gt y 0 with hle | hgt
  · rw [etaInv_def, Subadditive.conjScaleInv_of_nonpos _ hle]
  · exact (etaInv_pos_of_profile hφ hgt).le

private lemma strictMonoOn_etaInv_of_profile {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ) :
    StrictMonoOn (etaInv φ) (Ioi 0) :=
  Subadditive.strictMonoOn_conjScaleInv (bijOn_phiInv hφ) (strictMonoOn_phiInv hφ)

private lemma monotone_phiInv_of_profile {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ) :
    Monotone (phiInv φ) := by
  intro y₁ y₂ hle
  rcases le_or_gt y₁ 0 with hy₁ | hy₁
  · rw [phiInv_of_nonpos φ hy₁]
    exact phiInv_nonneg hφ y₂
  · exact (strictMonoOn_phiInv hφ).monotoneOn hy₁ (hy₁.trans_le hle) hle

private lemma monotone_etaInv_of_profile {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ) :
    Monotone (etaInv φ) := by
  intro y₁ y₂ hle
  rcases le_or_gt y₁ 0 with hy₁ | hy₁
  · rw [etaInv_def, Subadditive.conjScaleInv_of_nonpos _ hy₁]
    exact etaInv_nonneg_of_profile hφ y₂
  · exact (strictMonoOn_etaInv_of_profile hφ).monotoneOn hy₁ (hy₁.trans_le hle) hle

private lemma etaInv_etaTransform_of_profile {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    {t : ℝ} (ht : 0 < t) : etaInv φ (etaTransform φ t) = t :=
  Subadditive.conjScaleInv_conjScaleTransform (bijOn_phiInv hφ) (strictMonoOn_phiInv hφ) ht

private lemma exists_dilation_bounds_etaTransform_of_profile {φ : ℝ → ℝ}
    (hφInv : Subadditive.IsAlmostSemiMultiplicative (phiInv φ)) {a : ℝ} (ha : 0 < a) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ t > 0,
      c₁ * etaTransform φ t ≤ etaTransform φ (a * t) ∧
        etaTransform φ (a * t) ≤ c₂ * etaTransform φ t :=
  Subadditive.exists_dilation_bounds_conjScaleTransform hφInv ha

private lemma exists_dilation_bounds_etaInv_of_profile {n : ℕ} {φ : ℝ → ℝ}
    (hφ : IsPhiProfile n φ) (hφInv : Subadditive.IsAlmostSemiMultiplicative (phiInv φ))
    {a : ℝ} (ha : 0 < a) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ t > 0,
      c₁ * etaInv φ t ≤ etaInv φ (a * t) ∧
        etaInv φ (a * t) ≤ c₂ * etaInv φ t :=
  Subadditive.exists_dilation_bounds_conjScaleInv (bijOn_phiInv hφ) (strictMonoOn_phiInv hφ)
    hφInv ha

private lemma one_lt_sqrt_of_one_lt {σ : ℝ} (hσ : 1 < σ) : 1 < Real.sqrt σ := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one hσ

private lemma sqrt_lt_self_of_one_lt {σ : ℝ} (hσ : 1 < σ) : Real.sqrt σ < σ := by
  have h1 : 1 < Real.sqrt σ := one_lt_sqrt_of_one_lt hσ
  have hsq : Real.sqrt σ * Real.sqrt σ = σ := Real.mul_self_sqrt (zero_le_one.trans hσ.le)
  nlinarith

theorem phiSupFun_nonneg {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ) {σ : ℝ} (hσ : 1 < σ)
    (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) : 0 ≤ phiSupFun σ φ f r := by
  rw [phiSupFun_def]
  have hsqrt : 1 < Real.sqrt σ := one_lt_sqrt_of_one_lt hσ
  have hmem : r ∈ Ioo (r / Real.sqrt σ) (r * Real.sqrt σ) :=
    ⟨div_lt_self hr hsqrt, lt_mul_of_one_lt_right hr hsqrt⟩
  refine Real.sSup_nonneg' ?_
  exact ⟨r / etaInv φ (phiInv φ (1 / f r)), ⟨r, hmem, rfl⟩,
    div_nonneg hr.le (etaInv_nonneg_of_profile hφ _)⟩

theorem le_phiSupFun {σ : ℝ} (φ f : ℝ → ℝ) {r s : ℝ}
    (hs : s ∈ Ioo (r / Real.sqrt σ) (r * Real.sqrt σ))
    (hbdd : BddAbove ((fun u ↦ u / etaInv φ (phiInv φ (1 / f u))) ''
      Ioo (r / Real.sqrt σ) (r * Real.sqrt σ))) :
    s / etaInv φ (phiInv φ (1 / f s)) ≤ phiSupFun σ φ f r :=
  le_csSup hbdd ⟨s, hs, rfl⟩

private lemma intervalIntegrable_inv_phiInv_g {n : ℕ} {φ g : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    (hg_meas : Measurable g)
    (hg_compact : ∀ a b : ℝ, 0 < a → a ≤ b → ∃ m M : ℝ, 0 < m ∧ ∀ t ∈ Icc a b, m ≤ g t ∧ g t ≤ M)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ 1 / phiInv φ (g t)) volume a b := by
  obtain ⟨m_g, _, hm_pos, hm_le⟩ := hg_compact a b ha hab
  have hmeas : Measurable (fun t ↦ 1 / phiInv φ (g t)) :=
    measurable_const.div ((monotone_phiInv_of_profile hφ).measurable.comp hg_meas)
  have hφm_pos : 0 < phiInv φ m_g := phiInv_pos hφ hm_pos
  have hdom : IntervalIntegrable (fun _ : ℝ ↦ (phiInv φ m_g)⁻¹) volume a b :=
    intervalIntegrable_const
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hdom ⊢
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht_Icc : t ∈ Icc a b := Ioc_subset_Icc_self ht
  have hgt : m_g ≤ g t := (hm_le t ht_Icc).1
  have hφgt : phiInv φ m_g ≤ phiInv φ (g t) :=
    (strictMonoOn_phiInv hφ).monotoneOn hm_pos (hm_pos.trans_le hgt) hgt
  rw [Real.norm_of_nonneg (one_div_nonneg.mpr (phiInv_nonneg hφ _)), one_div]
  exact inv_anti₀ hφm_pos hφgt

private lemma targetIntegrand21_nonneg {n : ℕ} {φ g : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    {t : ℝ} (ht : 0 < t) : 0 ≤ targetIntegrand21 φ g t := by
  rw [targetIntegrand21_def]
  exact div_nonneg (etaInv_nonneg_of_profile hφ _) ht.le

private lemma intervalIntegrable_targetIntegrand21 {n : ℕ} {φ g : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    (hg_meas : Measurable g)
    (hg_compact : ∀ a b : ℝ, 0 < a → a ≤ b → ∃ m M : ℝ, 0 < m ∧ ∀ t ∈ Icc a b, m ≤ g t ∧ g t ≤ M)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (targetIntegrand21 φ g) volume a b := by
  obtain ⟨m_g, _, hm_pos, hm_le⟩ := hg_compact a b ha hab
  have hmeas : Measurable (targetIntegrand21 φ g) :=
    ((monotone_etaInv_of_profile hφ).measurable.comp
      (measurable_id.div ((monotone_phiInv_of_profile hφ).measurable.comp hg_meas))).div
      measurable_id
  have hφm_pos : 0 < phiInv φ m_g := phiInv_pos hφ hm_pos
  set M_top := etaInv φ (b / phiInv φ m_g) / a
  have hdom : IntervalIntegrable (fun _ : ℝ ↦ M_top) volume a b := intervalIntegrable_const
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hdom ⊢
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht_Icc : t ∈ Icc a b := Ioc_subset_Icc_self ht
  have ht_pos : 0 < t := ha.trans_le ht_Icc.1
  have hgt : m_g ≤ g t := (hm_le t ht_Icc).1
  have hφgt : phiInv φ m_g ≤ phiInv φ (g t) :=
    (strictMonoOn_phiInv hφ).monotoneOn hm_pos (hm_pos.trans_le hgt) hgt
  have hquot_le : t / phiInv φ (g t) ≤ b / phiInv φ m_g :=
    div_le_div₀ (ha.trans_le hab).le ht_Icc.2 hφm_pos hφgt
  have hη_le : etaInv φ (t / phiInv φ (g t)) ≤ etaInv φ (b / phiInv φ m_g) :=
    (strictMonoOn_etaInv_of_profile hφ).monotoneOn
      (div_pos ht_pos (hφm_pos.trans_le hφgt)) (div_pos (ha.trans_le hab) hφm_pos) hquot_le
  rw [Real.norm_of_nonneg (targetIntegrand21_nonneg hφ ht_pos), targetIntegrand21_def]
  exact div_le_div₀ (etaInv_pos_of_profile hφ (div_pos (ha.trans_le hab) hφm_pos)).le
    hη_le ha ht_Icc.1

private lemma intervalIntegrable_inv_of_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun r : ℝ ↦ r⁻¹) volume a b := by
  have hcont : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc a b) :=
    continuousOn_inv₀.mono fun r hr ↦ (ha.trans_le hr.1).ne'
  exact hcont.intervalIntegrable_of_Icc hab

private lemma annular_ball_essSup_setup {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLploc Ω (⊤ : ENNReal) u) {r₀ rstar r₁ r₂ : ℝ}
    (hr₀ : 0 < r₀) (hsphere : ∀ r ≥ r₀,
      ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 r).Nonempty)
    (hr_star : r₀ < rstar) (hMr_star : 0 < essSupBall Ω u rstar)
    (hr₁ : rstar ≤ r₁) (hr₁₂ : r₁ < r₂) :
    0 < r₁ ∧ 0 < r₂ ∧
      (omegaBall Ω r₁ : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
      0 < essSupBall Ω u r₁ ∧ essSupBall Ω u r₁ ≤ essSupBall Ω u r₂ := by
  have hr₁_pos : 0 < r₁ := (hr₀.trans hr_star).trans_le hr₁
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁₂
  have hne₁ : (omegaBall Ω r₁ : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
    omegaBall_nonempty_of_gt_r₀ (hsphere r₀ le_rfl) (hr_star.trans_le hr₁)
  have hM₁_pos : 0 < essSupBall Ω u r₁ :=
    hMr_star.trans_le (essSupBall_mono hu hr₁_pos hr₁
      (omegaBall_nonempty_of_gt_r₀ (hsphere r₀ le_rfl) hr_star))
  have hM₁₂ : essSupBall Ω u r₁ ≤ essSupBall Ω u r₂ :=
    essSupBall_mono hu hr₂_pos hr₁₂.le hne₁
  exact ⟨hr₁_pos, hr₂_pos, hne₁, hM₁_pos, hM₁₂⟩

private lemma intervalIntegral_mono_subset_of_nonneg {f : ℝ → ℝ} {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hf_int : IntervalIntegrable f volume a b)
    (hf_nn : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫ x in c..d, f x ≤ ∫ x in a..b, f x := by
  have had : a ≤ d := hac.trans hcd
  have hab : a ≤ b := had.trans hdb
  have hcb : c ≤ b := hcd.trans hdb
  have h1 : (∫ x in a..c, f x) + (∫ x in c..d, f x) = ∫ x in a..d, f x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set (by rw [uIcc_of_le hac, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hcb))
      (hf_int.mono_set (by rw [uIcc_of_le hcd, uIcc_of_le hab]; exact Icc_subset_Icc hac hdb))
  have h2 : (∫ x in a..d, f x) + (∫ x in d..b, f x) = ∫ x in a..b, f x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set (by rw [uIcc_of_le had, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hdb))
      (hf_int.mono_set (by rw [uIcc_of_le hdb, uIcc_of_le hab]; exact Icc_subset_Icc had le_rfl))
  have hnn1 : 0 ≤ ∫ x in a..c, f x :=
    intervalIntegral.integral_nonneg hac fun x hx ↦ hf_nn x ⟨hx.1, hx.2.trans hcb⟩
  have hnn2 : 0 ≤ ∫ x in d..b, f x :=
    intervalIntegral.integral_nonneg hdb fun x hx ↦ hf_nn x ⟨had.trans hx.1, hx.2⟩
  linarith

end DefinitionsAndHelpers

/-! ### 3. Lemma 3.6: Annular integral estimate for the first branch in (2.2.2) -/

section Lemma36

/-- **Lemma 3.6** (`\label{l3.6}`, `main.tex:2114-2232`), parameterized by the Lemma 3.4 annular
barrier bound `h34`: there exists a uniform constant `C > 0` (independent of `r₁, r₂`) such that
for all `rstar ≤ r₁ < r₂` with `r₂ = Real.sqrt σ * r₁` and
`essSupBall Ω u r₂ ≤ 2 * essSupBall Ω u r₁`,
`C * ∫ r in r₁..r₂, thm22FirstBranch φ f r ≤
  ∫ t in (essSupBall Ω u r₁)..(essSupBall Ω u r₂), 1 / phiInv φ (g t)`. -/
theorem lemma_3_6_of_barrier_bound {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {φ : ℝ → ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {r₀ σ : ℝ} {f g : ℝ → ℝ} (hsys : IsKonkovSystem n Ω φ F r₀ σ f g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLploc Ω (⊤ : ENNReal) u)
    {rstar : ℝ} (hr_star : r₀ < rstar) (hMr_star : 0 < essSupBall Ω u rstar)
    (h34 : ∃ C₀ > 0, ∀ r₁ r₂ : ℝ, rstar ≤ r₁ → r₁ < r₂ → r₂ ≤ σ * r₁ →
      essSupBall Ω u r₂ ≤ 2 * essSupBall Ω u r₁ →
      ∀ r ∈ Icc (max r₀ (r₂ / σ)) (σ * r₁),
      ∀ τ ∈ Icc (essSupBall Ω u r₁ / 2) (2 * essSupBall Ω u r₂),
        C₀ * etaTransform φ (r₂ - r₁) / phiInv φ (1 / f r) ≤
          (essSupBall Ω u r₂ - essSupBall Ω u r₁) / phiInv φ (g τ)) :
    ∃ C > 0, ∀ r₁ r₂ : ℝ, rstar ≤ r₁ → r₁ < r₂ → r₂ = Real.sqrt σ * r₁ →
      essSupBall Ω u r₂ ≤ 2 * essSupBall Ω u r₁ →
      C * ∫ r in r₁..r₂, thm22FirstBranch φ f r ≤
        ∫ t in (essSupBall Ω u r₁)..(essSupBall Ω u r₂), 1 / phiInv φ (g t) := by
  obtain ⟨_, hφ, hφInv, _, hr₀, hsphere, hσ, _, _, _, _, hg, hg_meas, hg_compact⟩ := hsys
  obtain ⟨C₀, hC₀, h34_bound⟩ := h34
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have hsqrt_gt1 : 1 < Real.sqrt σ := one_lt_sqrt_of_one_lt hσ
  have hsqrt_pos : 0 < Real.sqrt σ := zero_lt_one.trans hsqrt_gt1
  have hsqrt_lt : Real.sqrt σ < σ := sqrt_lt_self_of_one_lt hσ
  have ha₀_pos : 0 < 1 - 1 / Real.sqrt σ := by
    rw [sub_pos, div_lt_one hsqrt_pos]; exact hsqrt_gt1
  obtain ⟨c₁, hc₁_pos, _, _, hc₁_bound⟩ :=
    exists_dilation_bounds_etaTransform_of_profile hφInv ha₀_pos
  have hlogσ_pos : 0 < (1 / 2) * Real.log σ := mul_pos (by norm_num) (Real.log_pos hσ)
  set C := (C₀ * c₁) / ((1 / 2) * Real.log σ)
  refine ⟨C, div_pos (mul_pos hC₀ hc₁_pos) hlogσ_pos, fun r₁ r₂ hr₁ hr₁₂ hr₂_eq hM_double ↦ ?_⟩
  obtain ⟨hr₁_pos, hr₂_pos, _, hM₁_pos, hM₁₂⟩ :=
    annular_ball_essSup_setup hu hr₀ hsphere hr_star hMr_star hr₁ hr₁₂
  have hr₂_le_σr₁ : r₂ ≤ σ * r₁ := by
    rw [hr₂_eq]; exact mul_le_mul_of_nonneg_right hsqrt_lt.le hr₁_pos.le
  have hlog_eq : Real.log (r₂ / r₁) = (1 / 2) * Real.log σ := by
    rw [hr₂_eq, mul_div_cancel_right₀ _ hr₁_pos.ne', Real.log_sqrt hσ_pos.le]; ring
  have htau_bound : ∀ τ ∈ Icc (essSupBall Ω u r₁) (essSupBall Ω u r₂),
      C * ∫ r in r₁..r₂, thm22FirstBranch φ f r ≤
        (essSupBall Ω u r₂ - essSupBall Ω u r₁) / phiInv φ (g τ) := by
    intro τ hτ
    have hτ_pos : 0 < τ := hM₁_pos.trans_le hτ.1
    have hφgτ_pos : 0 < phiInv φ (g τ) := phiInv_pos hφ (hg.pos hτ_pos)
    by_cases hint_r : IntervalIntegrable (thm22FirstBranch φ f) volume r₁ r₂
    · have hpt_r : ∀ r ∈ Icc r₁ r₂,
          (C₀ * c₁) * thm22FirstBranch φ f r ≤
            ((essSupBall Ω u r₂ - essSupBall Ω u r₁) / phiInv φ (g τ)) * r⁻¹ := by
        intro r hr
        have hr_pos : 0 < r := hr₁_pos.trans_le hr.1
        have hr_mem : r ∈ Icc (max r₀ (r₂ / σ)) (σ * r₁) := by
          refine ⟨max_le (hr_star.le.trans (hr₁.trans hr.1)) ?_, hr.2.trans hr₂_le_σr₁⟩
          rw [div_le_iff₀ hσ_pos]
          calc r₂ ≤ σ * r₁ := hr₂_le_σr₁
            _ ≤ σ * r := mul_le_mul_of_nonneg_left hr.1 hσ_pos.le
            _ = r * σ := mul_comm _ _
        have hτ_mem : τ ∈ Icc (essSupBall Ω u r₁ / 2) (2 * essSupBall Ω u r₂) :=
          ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        have hstep := h34_bound r₁ r₂ hr₁ hr₁₂ hr₂_le_σr₁ hM_double r hr_mem τ hτ_mem
        have hdiff_ge : (1 - 1 / Real.sqrt σ) * r ≤ r₂ - r₁ := by
          have h1 : (1 - 1 / Real.sqrt σ) * r ≤ (1 - 1 / Real.sqrt σ) * r₂ :=
            mul_le_mul_of_nonneg_left hr.2 ha₀_pos.le
          have h2 : (1 - 1 / Real.sqrt σ) * r₂ = r₂ - r₁ := by
            rw [hr₂_eq]; field_simp [hsqrt_pos.ne']
          linarith
        have hη_ge : c₁ * etaTransform φ r ≤ etaTransform φ (r₂ - r₁) :=
          (hc₁_bound r hr_pos).1.trans
            ((strictMonoOn_etaTransform_of_profile hφ).monotoneOn
              (mul_pos ha₀_pos hr_pos) (sub_pos.mpr hr₁₂) hdiff_ge)
        rw [thm22FirstBranch_eq_div]
        calc (C₀ * c₁) * (etaTransform φ r / (r * phiInv φ (1 / f r)))
            = (C₀ * (c₁ * etaTransform φ r) / phiInv φ (1 / f r)) * r⁻¹ := by ring
          _ ≤ (C₀ * etaTransform φ (r₂ - r₁) / phiInv φ (1 / f r)) * r⁻¹ :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hη_ge hC₀.le)
                  (phiInv_nonneg hφ _))
                (inv_nonneg.mpr hr_pos.le)
          _ ≤ ((essSupBall Ω u r₂ - essSupBall Ω u r₁) / phiInv φ (g τ)) * r⁻¹ :=
              mul_le_mul_of_nonneg_right hstep (inv_nonneg.mpr hr_pos.le)
      have hinv_int : IntervalIntegrable
          (fun r ↦ ((essSupBall Ω u r₂ - essSupBall Ω u r₁) / phiInv φ (g τ)) * r⁻¹)
          volume r₁ r₂ :=
        (intervalIntegrable_inv_of_pos hr₁_pos hr₁₂.le).const_mul _
      have hint_le := intervalIntegral.integral_mono_on hr₁₂.le (hint_r.const_mul (C₀ * c₁))
        hinv_int hpt_r
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hr₁_pos hr₂_pos, hlog_eq] at hint_le
      dsimp only [C]
      rw [div_mul_eq_mul_div, div_le_iff₀ hlogσ_pos]
      linarith
    · rw [intervalIntegral.integral_undef hint_r, mul_zero]
      exact div_nonneg (sub_nonneg.mpr hM₁₂) hφgτ_pos.le
  rcases hM₁₂.eq_or_lt with hMeq | hMlt
  · have hle0 := htau_bound (essSupBall Ω u r₁) ⟨le_rfl, hMeq.le⟩
    rw [hMeq, sub_self, zero_div] at hle0
    rw [hMeq, intervalIntegral.integral_same]
    exact hle0
  · have hdiff_pos : 0 < essSupBall Ω u r₂ - essSupBall Ω u r₁ := sub_pos.mpr hMlt
    set L := C * ∫ r in r₁..r₂, thm22FirstBranch φ f r
    have hpt_t : ∀ t ∈ Icc (essSupBall Ω u r₁) (essSupBall Ω u r₂),
        L / (essSupBall Ω u r₂ - essSupBall Ω u r₁) ≤ 1 / phiInv φ (g t) := by
      intro t ht
      rw [div_le_iff₀ hdiff_pos]
      have h1 := htau_bound t ht
      calc L ≤ (essSupBall Ω u r₂ - essSupBall Ω u r₁) / phiInv φ (g t) := h1
        _ = (1 / phiInv φ (g t)) * (essSupBall Ω u r₂ - essSupBall Ω u r₁) := by ring
    have hint_t := intervalIntegrable_inv_phiInv_g hφ hg_meas hg_compact hM₁_pos hMlt.le
    have hint_ge := intervalIntegral.integral_mono_on hMlt.le intervalIntegrable_const hint_t hpt_t
    rw [intervalIntegral.integral_const, smul_eq_mul,
      mul_div_cancel₀ _ hdiff_pos.ne'] at hint_ge
    exact hint_ge

end Lemma36

/-! ### 4. Lemma 3.7: Annular integral estimate for (2.1.2) -/

section Lemma37

/-- **Lemma 3.7** (`\label{l3.7}`, `main.tex:2234-2366`), parameterized by the Lemma 3.4 annular
barrier bound `h34`: there exists a uniform constant `C > 0` (independent of `r₁, r₂`) such that
for all `rstar ≤ r₁ < r₂` with `r₂ = Real.sqrt σ * r₁` and
`essSupBall Ω u r₂ ≤ 2 * essSupBall Ω u r₁`,
`C * ∫ r in r₁..r₂, thm21SourceIntegrand φ f r ≤
  ∫ t in (essSupBall Ω u r₁)..(essSupBall Ω u r₂), 1 / phiInv φ (g t)`. -/
theorem lemma_3_7_of_barrier_bound {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {φ : ℝ → ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {r₀ σ : ℝ} {f g : ℝ → ℝ} (hsys : IsKonkovSystem n Ω φ F r₀ σ f g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLploc Ω (⊤ : ENNReal) u)
    {rstar : ℝ} (hr_star : r₀ < rstar) (hMr_star : 0 < essSupBall Ω u rstar)
    (h34 : ∃ C₀ > 0, ∀ r₁ r₂ : ℝ, rstar ≤ r₁ → r₁ < r₂ → r₂ ≤ σ * r₁ →
      essSupBall Ω u r₂ ≤ 2 * essSupBall Ω u r₁ →
      ∀ r ∈ Icc (max r₀ (r₂ / σ)) (σ * r₁),
      ∀ τ ∈ Icc (essSupBall Ω u r₁ / 2) (2 * essSupBall Ω u r₂),
        C₀ * etaTransform φ (r₂ - r₁) / phiInv φ (1 / f r) ≤
          (essSupBall Ω u r₂ - essSupBall Ω u r₁) / phiInv φ (g τ)) :
    ∃ C > 0, ∀ r₁ r₂ : ℝ, rstar ≤ r₁ → r₁ < r₂ → r₂ = Real.sqrt σ * r₁ →
      essSupBall Ω u r₂ ≤ 2 * essSupBall Ω u r₁ →
      C * ∫ r in r₁..r₂, thm21SourceIntegrand φ f r ≤
        ∫ t in (essSupBall Ω u r₁)..(essSupBall Ω u r₂), 1 / phiInv φ (g t) := by
  obtain ⟨_, hφ, hφInv, _, hr₀, hsphere, hσ, _, hf_nn, _, _, hg, hg_meas, hg_compact⟩ := hsys
  obtain ⟨C₅, hC₅, h35_bound⟩ := lemma_3_5 hφ hφInv
  obtain ⟨C₀, hC₀, h34_bound⟩ := h34
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have hsqrt_gt1 : 1 < Real.sqrt σ := one_lt_sqrt_of_one_lt hσ
  have hsqrt_pos : 0 < Real.sqrt σ := zero_lt_one.trans hsqrt_gt1
  have hsqrt_lt : Real.sqrt σ < σ := sqrt_lt_self_of_one_lt hσ
  have ha₀_pos : 0 < 1 - 1 / Real.sqrt σ := by
    rw [sub_pos, div_lt_one hsqrt_pos]; exact hsqrt_gt1
  obtain ⟨c₁, hc₁_pos, _, _, hc₁_bound⟩ :=
    exists_dilation_bounds_etaTransform_of_profile hφInv ha₀_pos
  have hlogσ_pos : 0 < (1 / 2) * Real.log σ := mul_pos (by norm_num) (Real.log_pos hσ)
  set C := (C₀ * c₁ * C₅) / ((1 / 2) * Real.log σ)
  refine ⟨C, div_pos (mul_pos (mul_pos hC₀ hc₁_pos) hC₅) hlogσ_pos,
    fun r₁ r₂ hr₁ hr₁₂ hr₂_eq hM_double ↦ ?_⟩
  obtain ⟨hr₁_pos, hr₂_pos, _, hM₁_pos, hM₁₂⟩ :=
    annular_ball_essSup_setup hu hr₀ hsphere hr_star hMr_star hr₁ hr₁₂
  have hr₂_le_σr₁ : r₂ ≤ σ * r₁ := by
    rw [hr₂_eq]; exact mul_le_mul_of_nonneg_right hsqrt_lt.le hr₁_pos.le
  have hlog_eq : Real.log (r₂ / r₁) = (1 / 2) * Real.log σ := by
    rw [hr₂_eq, mul_div_cancel_right₀ _ hr₁_pos.ne', Real.log_sqrt hσ_pos.le]; ring
  have htau_bound : ∀ τ ∈ Icc (essSupBall Ω u r₁) (essSupBall Ω u r₂),
      C * ∫ r in r₁..r₂, thm21SourceIntegrand φ f r ≤
        (essSupBall Ω u r₂ - essSupBall Ω u r₁) / phiInv φ (g τ) := by
    intro τ hτ
    have hτ_pos : 0 < τ := hM₁_pos.trans_le hτ.1
    have hφgτ_pos : 0 < phiInv φ (g τ) := phiInv_pos hφ (hg.pos hτ_pos)
    by_cases hint_r : IntervalIntegrable (thm21SourceIntegrand φ f) volume r₁ r₂
    · have hpt_r : ∀ r ∈ Icc r₁ r₂,
          (C₀ * c₁ * C₅) * thm21SourceIntegrand φ f r ≤
            ((essSupBall Ω u r₂ - essSupBall Ω u r₁) / phiInv φ (g τ)) * r⁻¹ := by
        intro r hr
        have hr_pos : 0 < r := hr₁_pos.trans_le hr.1
        have hfr_nn : 0 ≤ f r := hf_nn r (hr_star.le.trans (hr₁.trans hr.1))
        have h35_pt : C₅ * thm21SourceIntegrand φ f r ≤ thm22FirstBranch φ f r := by
          by_cases hfr0 : f r = 0
          · simp [thm21SourceIntegrand_of_eq_zero, thm22FirstBranch_of_eq_zero, hfr0]
          · rw [thm21SourceIntegrand_of_ne_zero φ f hfr0, thm22FirstBranch_of_ne_zero φ f hfr0]
            have hfr_pos : 0 < f r := lt_of_le_of_ne hfr_nn (Ne.symm hfr0)
            have hφ_pos : 0 < phiInv φ (1 / f r) := phiInv_pos hφ (one_div_pos.mpr hfr_pos)
            have h35_app := h35_bound r hr_pos (1 / phiInv φ (1 / f r)) (one_div_pos.mpr hφ_pos)
            rw [one_div_one_div] at h35_app
            calc C₅ * (etaTransform φ (r / etaInv φ (phiInv φ (1 / f r))) / r)
                = (C₅ * etaTransform φ (r / etaInv φ (phiInv φ (1 / f r)))) / r := by ring
              _ ≤ (etaTransform φ r * (1 / phiInv φ (1 / f r))) / r :=
                  div_le_div_of_nonneg_right h35_app hr_pos.le
              _ = etaTransform φ r / (r * phiInv φ (1 / f r)) := by ring
        have hr_mem : r ∈ Icc (max r₀ (r₂ / σ)) (σ * r₁) := by
          refine ⟨max_le (hr_star.le.trans (hr₁.trans hr.1)) ?_, hr.2.trans hr₂_le_σr₁⟩
          rw [div_le_iff₀ hσ_pos]
          calc r₂ ≤ σ * r₁ := hr₂_le_σr₁
            _ ≤ σ * r := mul_le_mul_of_nonneg_left hr.1 hσ_pos.le
            _ = r * σ := mul_comm _ _
        have hτ_mem : τ ∈ Icc (essSupBall Ω u r₁ / 2) (2 * essSupBall Ω u r₂) :=
          ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        have hstep := h34_bound r₁ r₂ hr₁ hr₁₂ hr₂_le_σr₁ hM_double r hr_mem τ hτ_mem
        have hdiff_ge : (1 - 1 / Real.sqrt σ) * r ≤ r₂ - r₁ := by
          have h1 : (1 - 1 / Real.sqrt σ) * r ≤ (1 - 1 / Real.sqrt σ) * r₂ :=
            mul_le_mul_of_nonneg_left hr.2 ha₀_pos.le
          have h2 : (1 - 1 / Real.sqrt σ) * r₂ = r₂ - r₁ := by
            rw [hr₂_eq]; field_simp [hsqrt_pos.ne']
          linarith
        have hη_ge : c₁ * etaTransform φ r ≤ etaTransform φ (r₂ - r₁) :=
          (hc₁_bound r hr_pos).1.trans
            ((strictMonoOn_etaTransform_of_profile hφ).monotoneOn
              (mul_pos ha₀_pos hr_pos) (sub_pos.mpr hr₁₂) hdiff_ge)
        rw [thm22FirstBranch_eq_div] at h35_pt
        calc (C₀ * c₁ * C₅) * thm21SourceIntegrand φ f r
            = (C₀ * c₁) * (C₅ * thm21SourceIntegrand φ f r) := by ring
          _ ≤ (C₀ * c₁) * (etaTransform φ r / (r * phiInv φ (1 / f r))) :=
              mul_le_mul_of_nonneg_left h35_pt (mul_pos hC₀ hc₁_pos).le
          _ = (C₀ * (c₁ * etaTransform φ r) / phiInv φ (1 / f r)) * r⁻¹ := by ring
          _ ≤ (C₀ * etaTransform φ (r₂ - r₁) / phiInv φ (1 / f r)) * r⁻¹ :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hη_ge hC₀.le)
                  (phiInv_nonneg hφ _))
                (inv_nonneg.mpr hr_pos.le)
          _ ≤ ((essSupBall Ω u r₂ - essSupBall Ω u r₁) / phiInv φ (g τ)) * r⁻¹ :=
              mul_le_mul_of_nonneg_right hstep (inv_nonneg.mpr hr_pos.le)
      have hinv_int : IntervalIntegrable
          (fun r ↦ ((essSupBall Ω u r₂ - essSupBall Ω u r₁) / phiInv φ (g τ)) * r⁻¹)
          volume r₁ r₂ :=
        (intervalIntegrable_inv_of_pos hr₁_pos hr₁₂.le).const_mul _
      have hint_le := intervalIntegral.integral_mono_on hr₁₂.le
        (hint_r.const_mul (C₀ * c₁ * C₅)) hinv_int hpt_r
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hr₁_pos hr₂_pos, hlog_eq] at hint_le
      dsimp only [C]
      rw [div_mul_eq_mul_div, div_le_iff₀ hlogσ_pos]
      linarith
    · rw [intervalIntegral.integral_undef hint_r, mul_zero]
      exact div_nonneg (sub_nonneg.mpr hM₁₂) hφgτ_pos.le
  rcases hM₁₂.eq_or_lt with hMeq | hMlt
  · have hle0 := htau_bound (essSupBall Ω u r₁) ⟨le_rfl, hMeq.le⟩
    rw [hMeq, sub_self, zero_div] at hle0
    rw [hMeq, intervalIntegral.integral_same]
    exact hle0
  · have hdiff_pos : 0 < essSupBall Ω u r₂ - essSupBall Ω u r₁ := sub_pos.mpr hMlt
    set L := C * ∫ r in r₁..r₂, thm21SourceIntegrand φ f r
    have hpt_t : ∀ t ∈ Icc (essSupBall Ω u r₁) (essSupBall Ω u r₂),
        L / (essSupBall Ω u r₂ - essSupBall Ω u r₁) ≤ 1 / phiInv φ (g t) := by
      intro t ht
      rw [div_le_iff₀ hdiff_pos]
      have h1 := htau_bound t ht
      calc L ≤ (essSupBall Ω u r₂ - essSupBall Ω u r₁) / phiInv φ (g t) := h1
        _ = (1 / phiInv φ (g t)) * (essSupBall Ω u r₂ - essSupBall Ω u r₁) := by ring
    have hint_t := intervalIntegrable_inv_phiInv_g hφ hg_meas hg_compact hM₁_pos hMlt.le
    have hint_ge := intervalIntegral.integral_mono_on hMlt.le intervalIntegrable_const hint_t hpt_t
    rw [intervalIntegral.integral_const, smul_eq_mul,
      mul_div_cancel₀ _ hdiff_pos.ne'] at hint_ge
    exact hint_ge

end Lemma37

/-! ### 5. Lemma 3.8: Doubling-sequence annular estimate for fast growth -/

section Lemma38

private lemma essSupBall_le_essSupBallRightLim {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLploc Ω (⊤ : ENNReal) u) {r : ℝ} (hr : 0 < r)
    (hne : (omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    essSupBall Ω u r ≤ essSupBallRightLim Ω u r := by
  rw [essSupBallRightLim_def]
  refine le_csInf ⟨essSupBall Ω u (r + 1), ⟨r + 1, mem_Ioi.mpr (by linarith), rfl⟩⟩ ?_
  rintro _ ⟨r', hr', rfl⟩
  exact essSupBall_mono hu (hr.trans (mem_Ioi.mp hr')) (le_of_lt (mem_Ioi.mp hr')) hne

private lemma essSupBallRightLim_le_of_lt {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLploc Ω (⊤ : ENNReal) u) {r r' : ℝ} (hr : 0 < r)
    (hne : (omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n))).Nonempty) (hrr' : r < r') :
    essSupBallRightLim Ω u r ≤ essSupBall Ω u r' := by
  rw [essSupBallRightLim_def]
  refine csInf_le ⟨essSupBall Ω u r, ?_⟩ ⟨r', mem_Ioi.mpr hrr', rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  exact essSupBall_mono hu (hr.trans (mem_Ioi.mp hs)) (le_of_lt (mem_Ioi.mp hs)) hne

private noncomputable def doublingStep {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (r₁ s : ℝ) : ℝ :=
  if s = r₁ then r₁
  else sInf {r ∈ Icc r₁ s | essSupBall Ω u s ≤ 2 * essSupBall Ω u r}

private noncomputable def doublingSeq {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (r₁ r₂ : ℝ) : ℕ → ℝ
  | 0 => r₂
  | k + 1 => doublingStep Ω u r₁ (doublingSeq Ω u r₁ r₂ k)

private lemma doublingStep_props {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLploc Ω (⊤ : ENNReal) u) {r₁ s : ℝ} (hr₁ : 0 < r₁)
    (hne₁ : (omegaBall Ω r₁ : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hMs : 0 < essSupBall Ω u s) (hs : r₁ < s) :
    r₁ ≤ doublingStep Ω u r₁ s ∧
      doublingStep Ω u r₁ s < s ∧
      essSupBall Ω u s ≤ 2 * essSupBallRightLim Ω u (doublingStep Ω u r₁ s) ∧
      (r₁ < doublingStep Ω u r₁ s →
        2 * essSupBall Ω u (doublingStep Ω u r₁ s) ≤ essSupBall Ω u s) := by
  have hs_ne : s ≠ r₁ := hs.ne'
  have hstep_eq : doublingStep Ω u r₁ s =
      sInf {r ∈ Icc r₁ s | essSupBall Ω u s ≤ 2 * essSupBall Ω u r} := by
    simp [doublingStep, hs_ne]
  set A := {r ∈ Icc r₁ s | essSupBall Ω u s ≤ 2 * essSupBall Ω u r}
  have hs_mem : s ∈ A := ⟨⟨hs.le, le_rfl⟩, by linarith⟩
  have hA_ne : A.Nonempty := ⟨s, hs_mem⟩
  have hA_bdd : BddBelow A := ⟨r₁, fun _ hr ↦ hr.1.1⟩
  have hne_s : (omegaBall Ω s : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
    obtain ⟨x, hxΩ, hxB⟩ := hne₁
    refine ⟨x, hxΩ, ?_⟩
    rw [coe_openBallOpens, Metric.mem_ball, dist_zero_right] at hxB ⊢
    linarith
  have hs_pos : 0 < s := hr₁.trans hs
  have h_le_s' : r₁ ≤ sInf A := le_csInf hA_ne fun _ hr ↦ hr.1.1
  have h_s'_lt : sInf A < s := by
    have hleft := essSupBall_leftContinuous hu hs_pos hne_s
    have hhalf : essSupBall Ω u s / 2 < essSupBall Ω u s := half_lt_self hMs
    have hev : ∀ᶠ r in 𝓝[<] s, essSupBall Ω u s / 2 < essSupBall Ω u r :=
      hleft.eventually (Ioi_mem_nhds hhalf)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    set r_mid := (max r₁ (s - δ / 2) + s) / 2
    have hr_mid_gt1 : r₁ ≤ r_mid := by
      dsimp [r_mid]; linarith [le_max_left r₁ (s - δ / 2)]
    have hr_mid_gt2 : s - δ / 2 < r_mid := by
      dsimp [r_mid]; linarith [le_max_right r₁ (s - δ / 2)]
    have hr_mid_lt : r_mid < s := by
      dsimp [r_mid]; linarith [max_lt hs (by linarith : s - δ / 2 < s)]
    have hdist : dist r_mid s < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_mid_lt)]; linarith
    have hr_mid_mem : r_mid ∈ A :=
      ⟨⟨hr_mid_gt1, hr_mid_lt.le⟩, by linarith [hδ hdist hr_mid_lt]⟩
    exact (csInf_le hA_bdd hr_mid_mem).trans_lt hr_mid_lt
  have h_rlim : essSupBall Ω u s ≤ 2 * essSupBallRightLim Ω u (sInf A) := by
    have hs'_pos : 0 < sInf A := hr₁.trans_le h_le_s'
    have hne_s' : (omegaBall Ω (sInf A) : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
      obtain ⟨x, hxΩ, hxB⟩ := hne₁
      refine ⟨x, hxΩ, ?_⟩
      rw [coe_openBallOpens, Metric.mem_ball, dist_zero_right] at hxB ⊢
      linarith
    rw [essSupBallRightLim_def]
    have h_img_ne : (essSupBall Ω u '' Ioi (sInf A)).Nonempty :=
      ⟨essSupBall Ω u (sInf A + 1), ⟨sInf A + 1, mem_Ioi.mpr (by linarith), rfl⟩⟩
    have h_div_le : essSupBall Ω u s / 2 ≤ sInf (essSupBall Ω u '' Ioi (sInf A)) := by
      refine le_csInf h_img_ne ?_
      rintro _ ⟨r', hr', rfl⟩
      obtain ⟨r, hrA, hrr'⟩ := (csInf_lt_iff hA_bdd hA_ne).mp (mem_Ioi.mp hr')
      have hr'_pos : 0 < r' := hs'_pos.trans (mem_Ioi.mp hr')
      have hne_r : (omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
        obtain ⟨x, hxΩ, hxB⟩ := hne₁
        refine ⟨x, hxΩ, ?_⟩
        rw [coe_openBallOpens, Metric.mem_ball, dist_zero_right] at hxB ⊢
        linarith [hrA.1.1]
      have hMr_le : essSupBall Ω u r ≤ essSupBall Ω u r' :=
        essSupBall_mono hu hr'_pos hrr'.le hne_r
      linarith [hrA.2]
    linarith
  have h_double : r₁ < sInf A → 2 * essSupBall Ω u (sInf A) ≤ essSupBall Ω u s := by
    intro hr₁_lt_s'
    by_contra! hgt
    have hs'_pos : 0 < sInf A := hr₁.trans hr₁_lt_s'
    have hne_s' : (omegaBall Ω (sInf A) : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
      obtain ⟨x, hxΩ, hxB⟩ := hne₁
      refine ⟨x, hxΩ, ?_⟩
      rw [coe_openBallOpens, Metric.mem_ball, dist_zero_right] at hxB ⊢
      linarith
    have hleft := essSupBall_leftContinuous hu hs'_pos hne_s'
    have hev : ∀ᶠ r in 𝓝[<] (sInf A), essSupBall Ω u s / 2 < essSupBall Ω u r :=
      hleft.eventually (Ioi_mem_nhds (by linarith))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    set r_mid := (max r₁ (sInf A - δ / 2) + sInf A) / 2
    have hr_mid_gt1 : r₁ < r_mid := by
      dsimp [r_mid]; linarith [le_max_left r₁ (sInf A - δ / 2)]
    have hr_mid_gt2 : sInf A - δ / 2 < r_mid := by
      dsimp [r_mid]; linarith [le_max_right r₁ (sInf A - δ / 2)]
    have hr_mid_lt : r_mid < sInf A := by
      dsimp [r_mid]; linarith [max_lt hr₁_lt_s' (by linarith : sInf A - δ / 2 < sInf A)]
    have hdist : dist r_mid (sInf A) < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_mid_lt)]; linarith
    have hr_mid_mem : r_mid ∈ A :=
      ⟨⟨hr_mid_gt1.le, (hr_mid_lt.trans h_s'_lt).le⟩, by linarith [hδ hdist hr_mid_lt]⟩
    exact (csInf_le hA_bdd hr_mid_mem).not_gt hr_mid_lt
  rw [hstep_eq]
  exact ⟨h_le_s', h_s'_lt, h_rlim, h_double⟩

private lemma exists_doublingSeq_terminates {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLploc Ω (⊤ : ENNReal) u) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hne₁ : (omegaBall Ω r₁ : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hM₁ : 0 < essSupBall Ω u r₁) (hr₁₂ : r₁ < r₂) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧
      doublingSeq Ω u r₁ r₂ m₀ = r₁ ∧
      (∀ j < m₀, r₁ < doublingSeq Ω u r₁ r₂ j) ∧
      (∀ j < m₀, doublingSeq Ω u r₁ r₂ (j + 1) < doublingSeq Ω u r₁ r₂ j) ∧
      (∀ j < m₀, essSupBall Ω u (doublingSeq Ω u r₁ r₂ j) ≤
        2 * essSupBallRightLim Ω u (doublingSeq Ω u r₁ r₂ (j + 1))) ∧
      (∀ j < m₀ - 1, 2 * essSupBall Ω u (doublingSeq Ω u r₁ r₂ (j + 1)) ≤
        essSupBall Ω u (doublingSeq Ω u r₁ r₂ j)) := by
  let seq := doublingSeq Ω u r₁ r₂
  have hge_r₁ : ∀ k : ℕ, r₁ ≤ seq k := by
    intro k
    induction k with
    | zero => exact hr₁₂.le
    | succ k ih =>
      change r₁ ≤ doublingStep Ω u r₁ (seq k)
      rcases ih.eq_or_lt with heq | hlt
      · simp [doublingStep, heq]
      · have hMk : 0 < essSupBall Ω u (seq k) :=
          hM₁.trans_le (essSupBall_mono hu (hr₁.trans hlt) hlt.le hne₁)
        exact (doublingStep_props hu hr₁ hne₁ hMk hlt).1
  have hpow_le : ∀ k : ℕ, r₁ < seq k →
      (2 : ℝ) ^ k * essSupBall Ω u (seq k) ≤ essSupBall Ω u r₂ := by
    intro k
    induction k with
    | zero => intro _; simp [seq, doublingSeq]
    | succ k ih =>
      intro hlt_succ
      have hgt_k : r₁ < seq k := by
        by_contra! hle_k
        have heq_k : seq k = r₁ := le_antisymm hle_k (hge_r₁ k)
        have heq_succ : seq (k + 1) = r₁ := by
          change doublingStep Ω u r₁ (seq k) = r₁
          simp [doublingStep, heq_k]
        linarith
      have hMk : 0 < essSupBall Ω u (seq k) :=
        hM₁.trans_le (essSupBall_mono hu (hr₁.trans hgt_k) hgt_k.le hne₁)
      have hstep := (doublingStep_props hu hr₁ hne₁ hMk hgt_k).2.2.2 hlt_succ
      calc (2 : ℝ) ^ (k + 1) * essSupBall Ω u (seq (k + 1))
          = (2 : ℝ) ^ k * (2 * essSupBall Ω u (seq (k + 1))) := by ring
        _ ≤ (2 : ℝ) ^ k * essSupBall Ω u (seq k) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ ≤ essSupBall Ω u r₂ := ih hgt_k
  have hex_term : ∃ m : ℕ, seq m = r₁ := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (essSupBall Ω u r₂ / essSupBall Ω u r₁) one_lt_two
    refine ⟨N, le_antisymm ?_ (hge_r₁ N)⟩
    by_contra! hgt_N
    have hMN : essSupBall Ω u r₁ ≤ essSupBall Ω u (seq N) :=
      essSupBall_mono hu (hr₁.trans hgt_N) hgt_N.le hne₁
    have h1 := hpow_le N hgt_N
    have h2 : (2 : ℝ) ^ N * essSupBall Ω u r₁ ≤ essSupBall Ω u r₂ :=
      (mul_le_mul_of_nonneg_left hMN (by positivity)).trans h1
    have h3 : (2 : ℝ) ^ N ≤ essSupBall Ω u r₂ / essSupBall Ω u r₁ :=
      (le_div_iff₀ hM₁).mpr h2
    linarith
  classical
  let m₀ := Nat.find hex_term
  have hm₀_eq : seq m₀ = r₁ := Nat.find_spec hex_term
  have hm₀_min : ∀ j < m₀, seq j ≠ r₁ := fun j hj ↦ Nat.find_min hex_term hj
  have hm₀_pos : 1 ≤ m₀ := by
    by_contra! h0
    have hm0 : m₀ = 0 := by omega
    rw [hm0] at hm₀_eq
    change r₂ = r₁ at hm₀_eq
    linarith
  have hgt_all : ∀ j < m₀, r₁ < seq j := fun j hj ↦
    lt_of_le_of_ne (hge_r₁ j) (Ne.symm (hm₀_min j hj))
  refine ⟨m₀, hm₀_pos, hm₀_eq, hgt_all, ?_, ?_, ?_⟩
  · intro j hj
    have hgtj := hgt_all j hj
    have hMj : 0 < essSupBall Ω u (seq j) :=
      hM₁.trans_le (essSupBall_mono hu (hr₁.trans hgtj) hgtj.le hne₁)
    exact (doublingStep_props hu hr₁ hne₁ hMj hgtj).2.1
  · intro j hj
    have hgtj := hgt_all j hj
    have hMj : 0 < essSupBall Ω u (seq j) :=
      hM₁.trans_le (essSupBall_mono hu (hr₁.trans hgtj) hgtj.le hne₁)
    exact (doublingStep_props hu hr₁ hne₁ hMj hgtj).2.2.1
  · intro j hj
    have hj_lt : j < m₀ := by omega
    have hj1_lt : j + 1 < m₀ := by omega
    have hgtj := hgt_all j hj_lt
    have hMj : 0 < essSupBall Ω u (seq j) :=
      hM₁.trans_le (essSupBall_mono hu (hr₁.trans hgtj) hgtj.le hne₁)
    exact (doublingStep_props hu hr₁ hne₁ hMj hgtj).2.2.2 (hgt_all (j + 1) hj1_lt)

private lemma single_step_window_bound {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {φ : ℝ → ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {r₀ σ : ℝ} {f g : ℝ → ℝ} (hsys : IsKonkovSystem n Ω φ F r₀ σ f g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLploc Ω (⊤ : ENNReal) u)
    {rstar : ℝ} (hr_star : r₀ < rstar) (hr_star_ge : Real.sqrt σ * r₀ ≤ rstar)
    (hMr_star : 0 < essSupBall Ω u rstar)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (h34 : ∀ r₁ r₂ : ℝ, rstar ≤ r₁ → r₁ < r₂ → r₂ ≤ σ * r₁ →
      essSupBall Ω u r₂ ≤ 2 * essSupBall Ω u r₁ →
      ∀ r ∈ Icc (max r₀ (r₂ / σ)) (σ * r₁),
      ∀ τ ∈ Icc (essSupBall Ω u r₁ / 2) (2 * essSupBall Ω u r₂),
        C₀ * etaTransform φ (r₂ - r₁) / phiInv φ (1 / f r) ≤
          (essSupBall Ω u r₂ - essSupBall Ω u r₁) / phiInv φ (g τ)) :
    ∃ C₃ > 0, ∀ r₁ r₂ a b : ℝ, rstar ≤ r₁ → r₂ = Real.sqrt σ * r₁ →
      r₁ ≤ a → a < b → b ≤ r₂ →
      essSupBall Ω u b ≤ 2 * essSupBallRightLim Ω u a →
      ∀ r ∈ Ioo a b,
      ∀ τ ∈ Ioo (essSupBallRightLim Ω u a / 2) (2 * essSupBall Ω u b),
        C₃ * (b - a) * (phiSupFun σ φ f r / r) ≤
          etaInv φ (essSupBall Ω u b / phiInv φ (g τ)) := by
  obtain ⟨_, hφ, hφInv, _, hr₀, hsphere, hσ, _, _, _, _, hg, _, _⟩ := hsys
  obtain ⟨C₅, hC₅, h35_bound⟩ := lemma_3_5 hφ hφInv
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have hsqrt_gt1 : 1 < Real.sqrt σ := one_lt_sqrt_of_one_lt hσ
  have hsqrt_pos : 0 < Real.sqrt σ := zero_lt_one.trans hsqrt_gt1
  have hsqrt_lt : Real.sqrt σ < σ := sqrt_lt_self_of_one_lt hσ
  have hsqrt_sq : Real.sqrt σ * Real.sqrt σ = σ := Real.mul_self_sqrt hσ_pos.le
  obtain ⟨c_half, hc_half_pos, _, _, hc_half_bound⟩ :=
    exists_dilation_bounds_etaTransform_of_profile hφInv (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨d₁, hd₁_pos, _, _, hd₁_bound⟩ :=
    exists_dilation_bounds_etaInv_of_profile hφ hφInv hC₅
  have hC₀c_pos : 0 < C₀ * c_half := mul_pos hC₀ hc_half_pos
  obtain ⟨_, _, d₂, hd₂_pos, hd₂_bound⟩ :=
    exists_dilation_bounds_etaInv_of_profile hφ hφInv (inv_pos.mpr hC₀c_pos)
  set C₂ := d₁ / d₂
  have hC₂_pos : 0 < C₂ := div_pos hd₁_pos hd₂_pos
  set C₃ := C₂ / Real.sqrt σ
  refine ⟨C₃, div_pos hC₂_pos hsqrt_pos,
    fun r₁ r₂ a b hr₁ hr₂_eq hra hab hbr₂ hM_rlim r hr τ hτ ↦ ?_⟩
  have hr₁_pos : 0 < r₁ := (hr₀.trans hr_star).trans_le hr₁
  have ha_pos : 0 < a := hr₁_pos.trans_le hra
  have hb_pos : 0 < b := ha_pos.trans hab
  have hr_pos : 0 < r := ha_pos.trans hr.1
  have hne_a : (omegaBall Ω a : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
    omegaBall_nonempty_of_gt_r₀ (hsphere r₀ le_rfl) (hr_star.trans_le (hr₁.trans hra))
  have hMa_pos : 0 < essSupBall Ω u a :=
    hMr_star.trans_le (essSupBall_mono hu ha_pos (hr₁.trans hra)
      (omegaBall_nonempty_of_gt_r₀ (hsphere r₀ le_rfl) hr_star))
  have hMb_pos : 0 < essSupBall Ω u b :=
    hMa_pos.trans_le (essSupBall_mono hu hb_pos hab.le hne_a)
  have hτ_pos : 0 < τ := by
    have h0 : 0 ≤ essSupBallRightLim Ω u a :=
      (essSupBall_nonneg u hne_a).trans (essSupBall_le_essSupBallRightLim hu ha_pos hne_a)
    linarith [hτ.1]
  have hφgτ_pos : 0 < phiInv φ (g τ) := phiInv_pos hφ (hg.pos hτ_pos)
  have hb_le_σa : b ≤ σ * a := by
    calc b ≤ r₂ := hbr₂
      _ = Real.sqrt σ * r₁ := hr₂_eq
      _ ≤ σ * r₁ := mul_le_mul_of_nonneg_right hsqrt_lt.le hr₁_pos.le
      _ ≤ σ * a := mul_le_mul_of_nonneg_left hra hσ_pos.le
  have hs_bound : ∀ s ∈ Ioo (r / Real.sqrt σ) (r * Real.sqrt σ),
      s / etaInv φ (phiInv φ (1 / f s)) ≤
        (Real.sqrt σ / C₂) * (r / (b - a)) *
          etaInv φ (essSupBall Ω u b / phiInv φ (g τ)) := by
    intro s hs
    have hs_gt_r₀ : r₀ < s := by
      have h1 : r₀ ≤ r₁ / Real.sqrt σ := by
        rw [le_div_iff₀ hsqrt_pos, mul_comm]
        exact hr_star_ge.trans hr₁
      have h2 : r₁ / Real.sqrt σ < r / Real.sqrt σ :=
        div_lt_div_of_pos_right (hra.trans_lt hr.1) hsqrt_pos
      linarith [hs.1]
    have hs_gt_bσ : b / σ < s := by
      have h1 : b / σ ≤ r₁ / Real.sqrt σ := by
        rw [div_le_div_iff₀ hσ_pos hsqrt_pos]
        calc b * Real.sqrt σ ≤ r₂ * Real.sqrt σ := mul_le_mul_of_nonneg_right hbr₂ hsqrt_pos.le
          _ = (Real.sqrt σ * r₁) * Real.sqrt σ := by rw [hr₂_eq]
          _ = r₁ * (Real.sqrt σ * Real.sqrt σ) := by ring
          _ = r₁ * σ := by rw [hsqrt_sq]
      have h2 : r₁ / Real.sqrt σ < r / Real.sqrt σ :=
        div_lt_div_of_pos_right (hra.trans_lt hr.1) hsqrt_pos
      linarith [hs.1]
    have hs_lt_σa : s < σ * a := by
      have h1 : r * Real.sqrt σ < b * Real.sqrt σ :=
        mul_lt_mul_of_pos_right hr.2 hsqrt_pos
      have h2 : b * Real.sqrt σ ≤ σ * a := by
        calc b * Real.sqrt σ ≤ r₂ * Real.sqrt σ := mul_le_mul_of_nonneg_right hbr₂ hsqrt_pos.le
          _ = (Real.sqrt σ * r₁) * Real.sqrt σ := by rw [hr₂_eq]
          _ = r₁ * (Real.sqrt σ * Real.sqrt σ) := by ring
          _ = σ * r₁ := by rw [hsqrt_sq]; ring
          _ ≤ σ * a := mul_le_mul_of_nonneg_left hra hσ_pos.le
      linarith [hs.2]
    rcases le_or_gt (f s) 0 with hfs_le | hfs_pos
    · have h1 : 1 / f s ≤ 0 := one_div_nonpos.mpr hfs_le
      have h2 : phiInv φ (1 / f s) = 0 := phiInv_of_nonpos φ h1
      have h3 : etaInv φ (phiInv φ (1 / f s)) = 0 := by
        rw [h2, etaInv_def, Subadditive.conjScaleInv_of_nonpos _ le_rfl]
      rw [h3, div_zero]
      exact mul_nonneg (mul_nonneg (div_nonneg hsqrt_pos.le hC₂_pos.le)
        (div_nonneg hr_pos.le (sub_pos.mpr hab).le))
        (etaInv_nonneg_of_profile hφ _)
    · have h2τ : essSupBallRightLim Ω u a < 2 * τ := by linarith [hτ.1]
      rw [essSupBallRightLim_def] at h2τ
      have h_img_ne : (essSupBall Ω u '' Ioi a).Nonempty :=
        ⟨essSupBall Ω u (a + 1), ⟨a + 1, mem_Ioi.mpr (by linarith), rfl⟩⟩
      have h_img_bdd : BddBelow (essSupBall Ω u '' Ioi a) := by
        refine ⟨essSupBall Ω u a, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        exact essSupBall_mono hu (ha_pos.trans (mem_Ioi.mp hx)) (le_of_lt (mem_Ioi.mp hx)) hne_a
      obtain ⟨_, ⟨r_lim, hr_lim_gt, rfl⟩, hMr_lim⟩ := (csInf_lt_iff h_img_bdd h_img_ne).mp h2τ
      set U := min b (min r_lim (a + (b - a) / 2))
      have ha_lt_U : a < U := lt_min hab (lt_min (mem_Ioi.mp hr_lim_gt) (by linarith))
      set a' := (a + U) / 2
      have ha_lt_a' : a < a' := by dsimp [a']; linarith
      have ha'_lt_U : a' < U := by dsimp [a']; linarith
      have ha'_lt_b : a' < b := ha'_lt_U.trans_le (min_le_left _ _)
      have ha'_lt_rlim : a' < r_lim :=
        ha'_lt_U.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have ha'_le_half : a' ≤ a + (b - a) / 2 :=
        ha'_lt_U.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hr_lim_pos : 0 < r_lim := ha_pos.trans (mem_Ioi.mp hr_lim_gt)
      have hMa'_le_2τ : essSupBall Ω u a' ≤ 2 * τ :=
        (essSupBall_mono hu hr_lim_pos ha'_lt_rlim.le
          (omegaBall_nonempty_of_gt_r₀ (hsphere r₀ le_rfl)
            (hr_star.trans_le (hr₁.trans (hra.trans ha_lt_a'.le))))).trans hMr_lim.le
      have hMb_le_2Ma' : essSupBall Ω u b ≤ 2 * essSupBall Ω u a' :=
        hM_rlim.trans (mul_le_mul_of_nonneg_left
          (essSupBallRightLim_le_of_lt hu ha_pos hne_a ha_lt_a') zero_le_two)
      have hs_mem' : s ∈ Icc (max r₀ (b / σ)) (σ * a') :=
        ⟨max_le hs_gt_r₀.le hs_gt_bσ.le,
          hs_lt_σa.le.trans (mul_le_mul_of_nonneg_left ha_lt_a'.le hσ_pos.le)⟩
      have hτ_mem' : τ ∈ Icc (essSupBall Ω u a' / 2) (2 * essSupBall Ω u b) :=
        ⟨by linarith, hτ.2.le⟩
      have h34_step := h34 a' b (hr₁.trans (hra.trans ha_lt_a'.le)) ha'_lt_b
        (hb_le_σa.trans (mul_le_mul_of_nonneg_left ha_lt_a'.le hσ_pos.le))
        hMb_le_2Ma' s hs_mem' τ hτ_mem'
      have hdiff_ge : (1 / 2) * (b - a) ≤ b - a' := by linarith
      have hη_half : c_half * etaTransform φ (b - a) ≤ etaTransform φ (b - a') :=
        (hc_half_bound (b - a) (sub_pos.mpr hab)).1.trans
          ((strictMonoOn_etaTransform_of_profile hφ).monotoneOn
            (mul_pos (by norm_num) (sub_pos.mpr hab)) (sub_pos.mpr ha'_lt_b) hdiff_ge)
      have h34_clean : (C₀ * c_half) * etaTransform φ (b - a) / phiInv φ (1 / f s) ≤
          essSupBall Ω u b / phiInv φ (g τ) := by
        have hMa'_nn : 0 ≤ essSupBall Ω u a' :=
          essSupBall_nonneg u (omegaBall_nonempty_of_gt_r₀ (hsphere r₀ le_rfl)
            (hr_star.trans_le (hr₁.trans (hra.trans ha_lt_a'.le))))
        calc (C₀ * c_half) * etaTransform φ (b - a) / phiInv φ (1 / f s)
            = C₀ * (c_half * etaTransform φ (b - a)) / phiInv φ (1 / f s) := by ring
          _ ≤ C₀ * etaTransform φ (b - a') / phiInv φ (1 / f s) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hη_half hC₀.le)
                (phiInv_nonneg hφ _)
          _ ≤ (essSupBall Ω u b - essSupBall Ω u a') / phiInv φ (g τ) := h34_step
          _ ≤ essSupBall Ω u b / phiInv φ (g τ) :=
              div_le_div_of_nonneg_right (by linarith) hφgτ_pos.le
      have hφs_pos : 0 < phiInv φ (1 / f s) := phiInv_pos hφ (one_div_pos.mpr hfs_pos)
      have h35_app := h35_bound (b - a) (sub_pos.mpr hab) (1 / phiInv φ (1 / f s))
        (one_div_pos.mpr hφs_pos)
      rw [one_div_one_div] at h35_app
      set Y := (b - a) / etaInv φ (phiInv φ (1 / f s))
      have hY_pos : 0 < Y :=
        div_pos (sub_pos.mpr hab) (etaInv_pos_of_profile hφ hφs_pos)
      have hηY_le : C₅ * etaTransform φ Y ≤
          (C₀ * c_half)⁻¹ * (essSupBall Ω u b / phiInv φ (g τ)) := by
        rw [inv_mul_eq_div, le_div_iff₀' hC₀c_pos]
        calc (C₀ * c_half) * (C₅ * etaTransform φ Y)
            ≤ (C₀ * c_half) * (etaTransform φ (b - a) * (1 / phiInv φ (1 / f s))) :=
              mul_le_mul_of_nonneg_left h35_app hC₀c_pos.le
          _ = (C₀ * c_half) * etaTransform φ (b - a) / phiInv φ (1 / f s) := by ring
          _ ≤ essSupBall Ω u b / phiInv φ (g τ) := h34_clean
      have hηinv_mono := (strictMonoOn_etaInv_of_profile hφ).monotoneOn
        (mul_pos hC₅ (etaTransform_pos_of_profile hφ hY_pos))
        (mul_pos (inv_pos.mpr hC₀c_pos) (div_pos hMb_pos hφgτ_pos)) hηY_le
      have hleft_dil : d₁ * Y ≤ etaInv φ (C₅ * etaTransform φ Y) := by
        simpa only [etaInv_etaTransform_of_profile hφ hY_pos] using
          (hd₁_bound (etaTransform φ Y) (etaTransform_pos_of_profile hφ hY_pos)).1
      have hright_dil : etaInv φ ((C₀ * c_half)⁻¹ * (essSupBall Ω u b / phiInv φ (g τ))) ≤
          d₂ * etaInv φ (essSupBall Ω u b / phiInv φ (g τ)) :=
        (hd₂_bound (essSupBall Ω u b / phiInv φ (g τ)) (div_pos hMb_pos hφgτ_pos)).2
      have hY_bound : C₂ * Y ≤ etaInv φ (essSupBall Ω u b / phiInv φ (g τ)) := by
        dsimp only [C₂]
        rw [div_mul_eq_mul_div, div_le_iff₀ hd₂_pos]
        linarith
      have h_s_quot : s / etaInv φ (phiInv φ (1 / f s)) = (s / (b - a)) * Y := by
        dsimp only [Y]
        field_simp [(sub_pos.mpr hab).ne', (etaInv_pos_of_profile hφ hφs_pos).ne']
      rw [h_s_quot]
      calc (s / (b - a)) * Y
          = (s / (C₂ * (b - a))) * (C₂ * Y) := by
            field_simp [hC₂_pos.ne', (sub_pos.mpr hab).ne']
        _ ≤ ((r * Real.sqrt σ) / (C₂ * (b - a))) *
              etaInv φ (essSupBall Ω u b / phiInv φ (g τ)) :=
            mul_le_mul (div_le_div_of_nonneg_right hs.2.le
              (mul_pos hC₂_pos (sub_pos.mpr hab)).le) hY_bound
              (mul_nonneg hC₂_pos.le hY_pos.le)
              (div_nonneg (mul_pos hr_pos hsqrt_pos).le (mul_pos hC₂_pos (sub_pos.mpr hab)).le)
        _ = (Real.sqrt σ / C₂) * (r / (b - a)) *
              etaInv φ (essSupBall Ω u b / phiInv φ (g τ)) := by
            field_simp [hC₂_pos.ne', (sub_pos.mpr hab).ne']
  have h_img_ne : ((fun s ↦ s / etaInv φ (phiInv φ (1 / f s))) ''
      Ioo (r / Real.sqrt σ) (r * Real.sqrt σ)).Nonempty :=
    ⟨r / etaInv φ (phiInv φ (1 / f r)),
      ⟨r, ⟨div_lt_self hr_pos hsqrt_gt1, lt_mul_of_one_lt_right hr_pos hsqrt_gt1⟩, rfl⟩⟩
  have hsup_le : phiSupFun σ φ f r ≤
      (Real.sqrt σ / C₂) * (r / (b - a)) * etaInv φ (essSupBall Ω u b / phiInv φ (g τ)) := by
    rw [phiSupFun_def]
    refine csSup_le h_img_ne ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hs_bound s hs
  dsimp only [C₃]
  have hmul := mul_le_mul_of_nonneg_left hsup_le
    (mul_pos (div_pos hC₂_pos hsqrt_pos) (sub_pos.mpr hab)).le
  calc (C₂ / Real.sqrt σ) * (b - a) * (phiSupFun σ φ f r / r)
      = ((C₂ / Real.sqrt σ) * (b - a) * phiSupFun σ φ f r) / r := by ring
    _ ≤ ((C₂ / Real.sqrt σ) * (b - a) *
          ((Real.sqrt σ / C₂) * (r / (b - a)) *
            etaInv φ (essSupBall Ω u b / phiInv φ (g τ)))) / r :=
        div_le_div_of_nonneg_right hmul hr_pos.le
    _ = etaInv φ (essSupBall Ω u b / phiInv φ (g τ)) := by
        field_simp [hsqrt_pos.ne', hC₂_pos.ne', (sub_pos.mpr hab).ne', hr_pos.ne']

/-- **Lemma 3.8** (`\label{l3.8}`, `main.tex:2368-2776`), parameterized by the Lemma 3.4 annular
barrier bound `h34`: there exists a uniform constant `C > 0` (independent of `r₁, r₂`) such that
for all `rstar ≤ r₁ < r₂` with `r₂ = Real.sqrt σ * r₁` and
`2 * essSupBall Ω u r₁ ≤ essSupBall Ω u r₂`,
`C * ∫ r in r₁..r₂, phiSupFun σ φ f r / r ≤
  ∫ t in (essSupBall Ω u r₁)..(essSupBall Ω u r₂), targetIntegrand21 φ g t`. -/
theorem lemma_3_8_of_barrier_bound {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {φ : ℝ → ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {r₀ σ : ℝ} {f g : ℝ → ℝ} (hsys : IsKonkovSystem n Ω φ F r₀ σ f g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLploc Ω (⊤ : ENNReal) u)
    {rstar : ℝ} (hr_star : r₀ < rstar) (hr_star_ge : Real.sqrt σ * r₀ ≤ rstar)
    (hMr_star : 0 < essSupBall Ω u rstar)
    (h34 : ∃ C₀ > 0, ∀ r₁ r₂ : ℝ, rstar ≤ r₁ → r₁ < r₂ → r₂ ≤ σ * r₁ →
      essSupBall Ω u r₂ ≤ 2 * essSupBall Ω u r₁ →
      ∀ r ∈ Icc (max r₀ (r₂ / σ)) (σ * r₁),
      ∀ τ ∈ Icc (essSupBall Ω u r₁ / 2) (2 * essSupBall Ω u r₂),
        C₀ * etaTransform φ (r₂ - r₁) / phiInv φ (1 / f r) ≤
          (essSupBall Ω u r₂ - essSupBall Ω u r₁) / phiInv φ (g τ)) :
    ∃ C > 0, ∀ r₁ r₂ : ℝ, rstar ≤ r₁ → r₁ < r₂ → r₂ = Real.sqrt σ * r₁ →
      2 * essSupBall Ω u r₁ ≤ essSupBall Ω u r₂ →
      C * ∫ r in r₁..r₂, phiSupFun σ φ f r / r ≤
        ∫ t in (essSupBall Ω u r₁)..(essSupBall Ω u r₂), targetIntegrand21 φ g t := by
  have hsys' := hsys
  obtain ⟨_, hφ, hφInv, _, hr₀, hsphere, hσ, _, _, _, _, hg, hg_meas, hg_compact⟩ := hsys
  obtain ⟨C₀, hC₀, h34_bound⟩ := h34
  obtain ⟨C₃, hC₃, hstep_win⟩ :=
    single_step_window_bound hsys' hu hr_star hr_star_ge hMr_star hC₀ h34_bound
  obtain ⟨c_half_inv, hc_half_inv_pos, _, _, hc_half_inv_bound⟩ :=
    exists_dilation_bounds_etaInv_of_profile hφ hφInv (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C₄ := Real.log 2 * (c_half_inv * C₃)
  have hC₄_pos : 0 < C₄ := mul_pos hlog2_pos (mul_pos hc_half_inv_pos hC₃)
  refine ⟨C₄ / 2, half_pos hC₄_pos, fun r₁ r₂ hr₁ hr₁₂ hr₂_eq hM_fast ↦ ?_⟩
  obtain ⟨hr₁_pos, hr₂_pos, hne₁, hM₁_pos, hM₁₂⟩ :=
    annular_ball_essSup_setup hu hr₀ hsphere hr_star hMr_star hr₁ hr₁₂
  have hM₂_pos : 0 < essSupBall Ω u r₂ := hM₁_pos.trans_le hM₁₂
  have hint_full_t : IntervalIntegrable (targetIntegrand21 φ g) volume
      (essSupBall Ω u r₁) (essSupBall Ω u r₂) :=
    intervalIntegrable_targetIntegrand21 hφ hg_meas hg_compact hM₁_pos hM₁₂
  have hnn_full_t : ∀ t ∈ Icc (essSupBall Ω u r₁) (essSupBall Ω u r₂),
      0 ≤ targetIntegrand21 φ g t :=
    fun t ht ↦ targetIntegrand21_nonneg hφ (hM₁_pos.trans_le ht.1)
  by_cases hint_all : IntervalIntegrable (fun r ↦ phiSupFun σ φ f r / r) volume r₁ r₂
  · have h_tau_step : ∀ a b t₁ t₂ : ℝ, r₁ ≤ a → a < b → b ≤ r₂ →
        essSupBall Ω u b ≤ 2 * essSupBallRightLim Ω u a →
        essSupBall Ω u r₁ ≤ t₁ → t₁ < t₂ → t₂ ≤ essSupBall Ω u r₂ →
        2 * t₁ ≤ t₂ → essSupBall Ω u b / 2 ≤ t₁ → essSupBallRightLim Ω u a / 2 ≤ t₁ →
        t₂ ≤ 2 * essSupBall Ω u b →
        C₄ * ∫ r in a..b, phiSupFun σ φ f r / r ≤
          ∫ t in t₁..t₂, targetIntegrand21 φ g t := by
      intro a b t₁ t₂ hra hab hbr₂ hM_rlim ht₁_ge ht₁₂ ht₂_le h2t₁ hMb_t₁ hrlim_t₁ ht₂_Mb
      have ha_pos : 0 < a := hr₁_pos.trans_le hra
      have hb_pos : 0 < b := ha_pos.trans hab
      have ht₁_pos : 0 < t₁ := hM₁_pos.trans_le ht₁_ge
      have ht₂_pos : 0 < t₂ := ht₁_pos.trans ht₁₂
      have hMb_pos : 0 < essSupBall Ω u b :=
        hM₁_pos.trans_le (essSupBall_mono hu hb_pos (hra.trans hab.le) hne₁)
      have hint_ab : IntervalIntegrable (fun r ↦ phiSupFun σ φ f r / r) volume a b :=
        hint_all.mono_set (by
          rw [uIcc_of_le hab.le, uIcc_of_le hr₁₂.le]; exact Icc_subset_Icc hra hbr₂)
      have h_r_bound : ∀ τ ∈ Ioo t₁ t₂,
          (c_half_inv * C₃) * ∫ r in a..b, phiSupFun σ φ f r / r ≤
            targetIntegrand21 φ g τ * τ := by
        intro τ hτ
        have hτ_pos : 0 < τ := ht₁_pos.trans hτ.1
        have hφgτ_pos : 0 < phiInv φ (g τ) := phiInv_pos hφ (hg.pos hτ_pos)
        have hτ_mem : τ ∈ Ioo (essSupBallRightLim Ω u a / 2) (2 * essSupBall Ω u b) :=
          ⟨hrlim_t₁.trans_lt hτ.1, hτ.2.trans_le ht₂_Mb⟩
        set Mτ := etaInv φ (essSupBall Ω u b / phiInv φ (g τ))
        have hint_Ioo : IntegrableOn (fun r ↦ (C₃ * (b - a)) * (phiSupFun σ φ f r / r))
            (Ioo a b) volume :=
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hint_ab).const_mul _
        have hconst_Ioo : IntegrableOn (fun _ : ℝ ↦ Mτ) (Ioo a b) volume :=
          integrableOn_const (hs := measure_Ioo_lt_top.ne)
        have hmono_r := setIntegral_mono_on hint_Ioo hconst_Ioo measurableSet_Ioo fun r hr ↦
          hstep_win r₁ r₂ a b hr₁ hr₂_eq hra hab hbr₂ hM_rlim r hr τ hτ_mem
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab.le,
          integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hab.le] at hmono_r
        have hba_pos : 0 < b - a := sub_pos.mpr hab
        have h_int_r : C₃ * ∫ r in a..b, phiSupFun σ φ f r / r ≤ Mτ := by
          have h1 : (b - a) * (C₃ * ∫ r in a..b, phiSupFun σ φ f r / r) ≤ (b - a) * Mτ := by
            linarith
          exact le_of_mul_le_mul_left h1 hba_pos
        have harg_le : (1 / 2) * (essSupBall Ω u b / phiInv φ (g τ)) ≤ τ / phiInv φ (g τ) := by
          have h1 : (1 / 2) * essSupBall Ω u b ≤ τ := by linarith [hτ.1]
          calc (1 / 2) * (essSupBall Ω u b / phiInv φ (g τ))
              = ((1 / 2) * essSupBall Ω u b) / phiInv φ (g τ) := by ring
            _ ≤ τ / phiInv φ (g τ) := div_le_div_of_nonneg_right h1 hφgτ_pos.le
        have hη_half_le : c_half_inv * Mτ ≤ targetIntegrand21 φ g τ * τ := by
          have h1 := (hc_half_inv_bound (essSupBall Ω u b / phiInv φ (g τ))
            (div_pos hMb_pos hφgτ_pos)).1
          have h2 := (strictMonoOn_etaInv_of_profile hφ).monotoneOn
            (mul_pos (by norm_num) (div_pos hMb_pos hφgτ_pos))
            (div_pos hτ_pos hφgτ_pos) harg_le
          rw [targetIntegrand21_def, div_mul_cancel₀ _ hτ_pos.ne']
          exact h1.trans h2
        calc (c_half_inv * C₃) * ∫ r in a..b, phiSupFun σ φ f r / r
            = c_half_inv * (C₃ * ∫ r in a..b, phiSupFun σ φ f r / r) := by ring
          _ ≤ c_half_inv * Mτ := mul_le_mul_of_nonneg_left h_int_r hc_half_inv_pos.le
          _ ≤ targetIntegrand21 φ g τ * τ := hη_half_le
      set K := (c_half_inv * C₃) * ∫ r in a..b, phiSupFun σ φ f r / r
      have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg hc_half_inv_pos.le hC₃.le)
        (intervalIntegral.integral_nonneg hab.le fun r hr ↦
          div_nonneg (phiSupFun_nonneg hφ hσ f (ha_pos.trans_le hr.1)) (ha_pos.trans_le hr.1).le)
      have hint_inv : IntervalIntegrable (fun τ : ℝ ↦ K * τ⁻¹) volume t₁ t₂ :=
        (intervalIntegrable_inv_of_pos ht₁_pos ht₁₂.le).const_mul K
      have hint_t12 := hint_full_t.mono_set (by
        rw [uIcc_of_le ht₁₂.le, uIcc_of_le hM₁₂]; exact Icc_subset_Icc ht₁_ge ht₂_le)
      have hint_Ioo_inv := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht₁₂.le).mp hint_inv
      have hint_Ioo_t := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht₁₂.le).mp hint_t12
      have hmono_t := setIntegral_mono_on hint_Ioo_inv hint_Ioo_t measurableSet_Ioo fun τ hτ ↦ by
        have hτ_pos : 0 < τ := ht₁_pos.trans hτ.1
        rw [← div_eq_mul_inv, div_le_iff₀ hτ_pos]
        exact h_r_bound τ hτ
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht₁₂.le,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht₁₂.le,
        intervalIntegral.integral_const_mul, integral_inv_of_pos ht₁_pos ht₂_pos] at hmono_t
      have hlog_ge : Real.log 2 ≤ Real.log (t₂ / t₁) :=
        Real.log_le_log zero_lt_two ((le_div_iff₀ ht₁_pos).mpr h2t₁)
      calc C₄ * ∫ r in a..b, phiSupFun σ φ f r / r
          = Real.log 2 * K := by dsimp [C₄, K]; ring
        _ ≤ Real.log (t₂ / t₁) * K := mul_le_mul_of_nonneg_right hlog_ge hK_nn
        _ = K * Real.log (t₂ / t₁) := mul_comm _ _
        _ ≤ ∫ t in t₁..t₂, targetIntegrand21 φ g t := hmono_t
    obtain ⟨m₀, hm₀_pos, hm₀_eq, hgt_all, h_dec, h_rlim_step, h_double_step⟩ :=
      exists_doublingSeq_terminates hu hr₁_pos hne₁ hM₁_pos hr₁₂
    let seq := doublingSeq Ω u r₁ r₂
    have hseq_eq_r₁ : ∀ k ≥ m₀, seq k = r₁ := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact hm₀_eq
      | succ k _ ih =>
        change doublingStep Ω u r₁ (seq k) = r₁
        simp [doublingStep, ih]
    have hseq_le_r₂ : ∀ k : ℕ, seq k ≤ r₂ := by
      intro k
      induction k with
      | zero => simp [seq, doublingSeq]
      | succ k ih =>
        by_cases hk : k < m₀
        · exact (h_dec k hk).le.trans ih
        · rw [hseq_eq_r₁ (k + 1) (by omega)]
          exact hr₁₂.le
    have hseq_ge_r₁ : ∀ k : ℕ, r₁ ≤ seq k := by
      intro k
      by_cases hk : k < m₀
      · exact (hgt_all k hk).le
      · rw [hseq_eq_r₁ k (not_lt.mp hk)]
    have h_prefix : ∀ k ≤ m₀ - 1,
        C₄ * ∫ r in (seq k)..r₂, phiSupFun σ φ f r / r ≤
          ∫ t in (essSupBall Ω u (seq k))..(essSupBall Ω u r₂), targetIntegrand21 φ g t := by
      intro k
      induction k with
      | zero =>
        intro _
        have h0 : seq 0 = r₂ := rfl
        rw [h0, intervalIntegral.integral_same, intervalIntegral.integral_same, mul_zero]
      | succ k ih =>
        intro hk1
        have hk : k < m₀ - 1 := by omega
        have hk_lt : k < m₀ := by omega
        have h_prev := ih (by omega)
        set a := seq (k + 1)
        set b := seq k
        have hra : r₁ ≤ a := hseq_ge_r₁ (k + 1)
        have hab : a < b := h_dec k hk_lt
        have hbr₂ : b ≤ r₂ := hseq_le_r₂ k
        have ha_pos : 0 < a := hr₁_pos.trans_le hra
        have hb_pos : 0 < b := ha_pos.trans hab
        have hne_a : (omegaBall Ω a : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
          omegaBall_nonempty_of_gt_r₀ (hsphere r₀ le_rfl) (hr_star.trans_le (hr₁.trans hra))
        have hM₁_le_Ma : essSupBall Ω u r₁ ≤ essSupBall Ω u a :=
          essSupBall_mono hu ha_pos hra hne₁
        have hMa_pos : 0 < essSupBall Ω u a := hM₁_pos.trans_le hM₁_le_Ma
        have hMa_le_Mb : essSupBall Ω u a ≤ essSupBall Ω u b :=
          essSupBall_mono hu hb_pos hab.le hne_a
        have hMb_pos : 0 < essSupBall Ω u b := hMa_pos.trans_le hMa_le_Mb
        have hMb_le_r₂ : essSupBall Ω u b ≤ essSupBall Ω u r₂ :=
          essSupBall_mono hu hr₂_pos hbr₂
            (omegaBall_nonempty_of_gt_r₀ (hsphere r₀ le_rfl)
              (hr_star.trans_le (hr₁.trans (hra.trans hab.le))))
        have hMa_half_Mb : essSupBall Ω u a ≤ essSupBall Ω u b / 2 := by
          linarith [h_double_step k hk]
        have hrlim_le_Mb : essSupBallRightLim Ω u a ≤ essSupBall Ω u b :=
          essSupBallRightLim_le_of_lt hu ha_pos hne_a hab
        have hstep_k := h_tau_step a b (essSupBall Ω u b / 2) (essSupBall Ω u b)
          hra hab hbr₂ (h_rlim_step k hk_lt) (hM₁_le_Ma.trans hMa_half_Mb)
          (half_lt_self hMb_pos) hMb_le_r₂ (by linarith) le_rfl
          (div_le_div_of_nonneg_right hrlim_le_Mb zero_le_two) (by linarith)
        have h_t_mono :
            ∫ t in (essSupBall Ω u b / 2)..(essSupBall Ω u b), targetIntegrand21 φ g t ≤
            ∫ t in (essSupBall Ω u a)..(essSupBall Ω u b), targetIntegrand21 φ g t :=
          intervalIntegral_mono_subset_of_nonneg hMa_half_Mb (half_lt_self hMb_pos).le le_rfl
            (hint_full_t.mono_set (by
              rw [uIcc_of_le hMa_le_Mb, uIcc_of_le hM₁₂]
              exact Icc_subset_Icc hM₁_le_Ma hMb_le_r₂))
            fun t ht ↦ targetIntegrand21_nonneg hφ (hMa_pos.trans_le ht.1)
        have h_r_adj :
            (∫ r in a..b, phiSupFun σ φ f r / r) + (∫ r in b..r₂, phiSupFun σ φ f r / r) =
            ∫ r in a..r₂, phiSupFun σ φ f r / r :=
          intervalIntegral.integral_add_adjacent_intervals
            (hint_all.mono_set (by
              rw [uIcc_of_le hab.le, uIcc_of_le hr₁₂.le]; exact Icc_subset_Icc hra hbr₂))
            (hint_all.mono_set (by
              rw [uIcc_of_le hbr₂, uIcc_of_le hr₁₂.le]
              exact Icc_subset_Icc (hra.trans hab.le) le_rfl))
        have h_t_adj :
            (∫ t in (essSupBall Ω u a)..(essSupBall Ω u b), targetIntegrand21 φ g t) +
            (∫ t in (essSupBall Ω u b)..(essSupBall Ω u r₂), targetIntegrand21 φ g t) =
            ∫ t in (essSupBall Ω u a)..(essSupBall Ω u r₂), targetIntegrand21 φ g t :=
          intervalIntegral.integral_add_adjacent_intervals
            (hint_full_t.mono_set (by
              rw [uIcc_of_le hMa_le_Mb, uIcc_of_le hM₁₂]
              exact Icc_subset_Icc hM₁_le_Ma hMb_le_r₂))
            (hint_full_t.mono_set (by
              rw [uIcc_of_le hMb_le_r₂, uIcc_of_le hM₁₂]
              exact Icc_subset_Icc (hM₁_le_Ma.trans hMa_le_Mb) le_rfl))
        calc C₄ * ∫ r in a..r₂, phiSupFun σ φ f r / r
            = C₄ * ((∫ r in a..b, phiSupFun σ φ f r / r) +
                (∫ r in b..r₂, phiSupFun σ φ f r / r)) := by rw [h_r_adj]
          _ = (C₄ * ∫ r in a..b, phiSupFun σ φ f r / r) +
                (C₄ * ∫ r in b..r₂, phiSupFun σ φ f r / r) := mul_add _ _ _
          _ ≤ (∫ t in (essSupBall Ω u a)..(essSupBall Ω u b), targetIntegrand21 φ g t) +
                (∫ t in (essSupBall Ω u b)..(essSupBall Ω u r₂), targetIntegrand21 φ g t) :=
              add_le_add (hstep_k.trans h_t_mono) h_prev
          _ = ∫ t in (essSupBall Ω u a)..(essSupBall Ω u r₂), targetIntegrand21 φ g t := h_t_adj
    set b_last := seq (m₀ - 1)
    have h_tail : C₄ * ∫ r in b_last..r₂, phiSupFun σ φ f r / r ≤
        ∫ t in (essSupBall Ω u b_last)..(essSupBall Ω u r₂), targetIntegrand21 φ g t :=
      h_prefix (m₀ - 1) le_rfl
    have hm₀_sub : (m₀ - 1) + 1 = m₀ := Nat.sub_add_cancel hm₀_pos
    have h_last_lt : r₁ < b_last := by
      rw [← hm₀_eq, ← hm₀_sub]
      exact h_dec (m₀ - 1) (by omega)
    have hb_last_le_r₂ : b_last ≤ r₂ := hseq_le_r₂ (m₀ - 1)
    have h_last_rlim : essSupBall Ω u b_last ≤ 2 * essSupBallRightLim Ω u r₁ := by
      have h1 := h_rlim_step (m₀ - 1) (by omega)
      rwa [hm₀_sub, hm₀_eq] at h1
    have hMb_last_ge : essSupBall Ω u r₁ ≤ essSupBall Ω u b_last :=
      essSupBall_mono hu (hr₁_pos.trans h_last_lt) h_last_lt.le hne₁
    have hMb_last_le : essSupBall Ω u b_last ≤ essSupBall Ω u r₂ :=
      essSupBall_mono hu hr₂_pos hb_last_le_r₂
        (omegaBall_nonempty_of_gt_r₀ (hsphere r₀ le_rfl)
          (hr_star.trans_le (hr₁.trans h_last_lt.le)))
    have hrlim_le_Mb_last : essSupBallRightLim Ω u r₁ ≤ essSupBall Ω u b_last :=
      essSupBallRightLim_le_of_lt hu hr₁_pos hne₁ h_last_lt
    have hrlim_le_M₂ : essSupBallRightLim Ω u r₁ ≤ essSupBall Ω u r₂ :=
      essSupBallRightLim_le_of_lt hu hr₁_pos hne₁ hr₁₂
    have hM₁_le_rlim : essSupBall Ω u r₁ ≤ essSupBallRightLim Ω u r₁ :=
      essSupBall_le_essSupBallRightLim hu hr₁_pos hne₁
    set m := max (essSupBall Ω u r₁)
      (max (essSupBall Ω u b_last / 2) (essSupBallRightLim Ω u r₁ / 2))
    have hm_ge_M₁ : essSupBall Ω u r₁ ≤ m := le_max_left _ _
    have hMb_last_le_2m : essSupBall Ω u b_last ≤ 2 * m := by
      have h1 : essSupBall Ω u b_last / 2 ≤ m :=
        (le_max_left _ _).trans (le_max_right _ _)
      linarith
    have hrlim_half_le_m : essSupBallRightLim Ω u r₁ / 2 ≤ m :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h2m_le_M₂ : 2 * m ≤ essSupBall Ω u r₂ := by
      have hmax_le : m ≤ essSupBall Ω u r₂ / 2 :=
        max_le (by linarith)
          (max_le (div_le_div_of_nonneg_right hMb_last_le zero_le_two)
            (div_le_div_of_nonneg_right hrlim_le_M₂ zero_le_two))
      linarith
    have h2m_le_2Mb_last : 2 * m ≤ 2 * essSupBall Ω u b_last := by
      have hm_le_Mb_last : m ≤ essSupBall Ω u b_last :=
        max_le hMb_last_ge
          (max_le (by linarith [hM₁_pos, hMb_last_ge]) (by linarith [hM₁_pos, hM₁_le_rlim]))
      linarith
    have h_head := h_tau_step r₁ b_last m (2 * m) le_rfl h_last_lt hb_last_le_r₂ h_last_rlim
      hm_ge_M₁ (by linarith [hM₁_pos, hm_ge_M₁]) h2m_le_M₂ le_rfl
      (by linarith [hMb_last_le_2m]) hrlim_half_le_m h2m_le_2Mb_last
    have h_head_mono :
        ∫ t in m..(2 * m), targetIntegrand21 φ g t ≤
        ∫ t in (essSupBall Ω u r₁)..(essSupBall Ω u r₂), targetIntegrand21 φ g t :=
      intervalIntegral_mono_subset_of_nonneg hm_ge_M₁ (by linarith [hM₁_pos, hm_ge_M₁])
        h2m_le_M₂ hint_full_t hnn_full_t
    have h_tail_mono :
        ∫ t in (essSupBall Ω u b_last)..(essSupBall Ω u r₂), targetIntegrand21 φ g t ≤
        ∫ t in (essSupBall Ω u r₁)..(essSupBall Ω u r₂), targetIntegrand21 φ g t :=
      intervalIntegral_mono_subset_of_nonneg hMb_last_ge hMb_last_le le_rfl hint_full_t hnn_full_t
    have h_r_total :
        (∫ r in r₁..b_last, phiSupFun σ φ f r / r) + (∫ r in b_last..r₂, phiSupFun σ φ f r / r) =
        ∫ r in r₁..r₂, phiSupFun σ φ f r / r :=
      intervalIntegral.integral_add_adjacent_intervals
        (hint_all.mono_set (by
          rw [uIcc_of_le h_last_lt.le, uIcc_of_le hr₁₂.le]
          exact Icc_subset_Icc le_rfl hb_last_le_r₂))
        (hint_all.mono_set (by
          rw [uIcc_of_le hb_last_le_r₂, uIcc_of_le hr₁₂.le]
          exact Icc_subset_Icc h_last_lt.le le_rfl))
    have h_sum2 : C₄ * ∫ r in r₁..r₂, phiSupFun σ φ f r / r ≤
        2 * ∫ t in (essSupBall Ω u r₁)..(essSupBall Ω u r₂), targetIntegrand21 φ g t := by
      calc C₄ * ∫ r in r₁..r₂, phiSupFun σ φ f r / r
          = C₄ * ((∫ r in r₁..b_last, phiSupFun σ φ f r / r) +
              (∫ r in b_last..r₂, phiSupFun σ φ f r / r)) := by rw [h_r_total]
        _ = (C₄ * ∫ r in r₁..b_last, phiSupFun σ φ f r / r) +
              (C₄ * ∫ r in b_last..r₂, phiSupFun σ φ f r / r) := mul_add _ _ _
        _ ≤ (∫ t in (essSupBall Ω u r₁)..(essSupBall Ω u r₂), targetIntegrand21 φ g t) +
              (∫ t in (essSupBall Ω u r₁)..(essSupBall Ω u r₂), targetIntegrand21 φ g t) :=
            add_le_add (h_head.trans h_head_mono) (h_tail.trans h_tail_mono)
        _ = 2 * ∫ t in (essSupBall Ω u r₁)..(essSupBall Ω u r₂), targetIntegrand21 φ g t := by
          ring
    linarith
  · rw [intervalIntegral.integral_undef hint_all, mul_zero]
    exact intervalIntegral.integral_nonneg hM₁₂ hnn_full_t

end Lemma38

end Papers.arxiv_2212_13493
