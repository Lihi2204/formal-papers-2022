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

public import Papers.arxiv_2212_13493.AnnularEstimates
public import Papers.arxiv_2212_13493.Comparison
public import Papers.arxiv_2212_13493.Defs
public import Papers.arxiv_2212_13493.RadialBarrier

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Main Blow-up Theorems for $\varphi$-Laplacian Differential Inequalities

Formalization of the unconditional annular integral estimates (Lemmas 3.6–3.8) and the two
principal nonexistence / blow-up theorems (Theorems 2.1 and 2.2) from A. A. Kon'kov's
*On Blow-up Conditions for Solutions of Differential Inequalities with $\varphi$-Laplacian*
(`arXiv:2212.13493`):

* `Papers.«arxiv-2212.13493».lemma_3_6`, `Papers.«arxiv-2212.13493».lemma_3_7`,
  `Papers.«arxiv-2212.13493».lemma_3_8`: unconditional annular integral estimates combining
  `lemma_3_4` with `lemma_3_6_of_barrier_bound`, `lemma_3_7_of_barrier_bound`, and
  `lemma_3_8_of_barrier_bound`.
* `Papers.«arxiv-2212.13493».theorem_2_1`: Kon'kov's first blow-up / nonexistence theorem
  (`\label{t2.1}`, conditions `(t2.1.1)` and `(t2.1.2)`) under convexity of
  $\eta(t) = t / \varphi^{-1}(1/t)$.
* `Papers.«arxiv-2212.13493».theorem_2_2`: Kon'kov's second blow-up / nonexistence theorem
  (`\label{t2.2}`, conditions `(t2.1.1)`, `(t2.2.1)`, and `(t2.2.2)`) without convexity of $\eta$.

## Source correspondence

Read against `main.tex` (`arXiv:2212.13493`):

* Lemma 3.6 (`\label{l3.6}`, lines 2114–2232): `lemma_3_6`.
* Lemma 3.7 (`\label{l3.7}`, lines 2234–2366): `lemma_3_7`.
* Lemma 3.8 (`\label{l3.8}`, lines 2368–2776): `lemma_3_8`.
* Theorem 2.1 (`\label{t2.1}`, eqs. `(t2.1.1)`–`(t2.1.2)`, lines 576–617, proof lines 2814–3192):
  `theorem_2_1`.
* Theorem 2.2 (`\label{t2.2}`, eqs. `(t2.2.1)`–`(t2.2.2)`, lines 619–673, proof lines 3194–3426):
  `theorem_2_2`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_13493

open TauCeti

/-! ### 1. Unconditional Lemmas 3.6, 3.7, and 3.8 -/

section UnconditionalAnnularLemmas

/-- **Lemma 3.6** (`\label{l3.6}`, `main.tex:2114-2232`): for a weak solution `u` of
$\mathcal{L}_\varphi u \ge F(x, u)$ (`IsWeakPhiSuperSol`) with `u ≤ 0` on `∂Ω`
(`LeOnBoundary Ω u 0`) and `0 < essSupBall Ω u rstar` (`r₀ < rstar`), there exists `C > 0` such
that for all `rstar ≤ r₁ < r₂` with `r₂ = Real.sqrt σ * r₁` and
`essSupBall Ω u r₂ ≤ 2 * essSupBall Ω u r₁`,
`C * ∫ r in r₁..r₂, thm22FirstBranch φ f r ≤
  ∫ t in (essSupBall Ω u r₁)..(essSupBall Ω u r₂), targetIntegrand22 φ g t`. -/
theorem lemma_3_6 {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {φ : ℝ → ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {r₀ σ : ℝ} {f g : ℝ → ℝ} (hsys : IsKonkovSystem n Ω φ F r₀ σ f g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsWeakPhiSuperSol Ω φ F u gradU) (hbdry : LeOnBoundary Ω u 0)
    {rstar : ℝ} (hr_star : r₀ < rstar) (hMr_star : 0 < essSupBall Ω u rstar) :
    ∃ C > 0, ∀ r₁ r₂ : ℝ, rstar ≤ r₁ → r₁ < r₂ → r₂ = Real.sqrt σ * r₁ →
      essSupBall Ω u r₂ ≤ 2 * essSupBall Ω u r₁ →
      C * ∫ r in r₁..r₂, thm22FirstBranch φ f r ≤
        ∫ t in (essSupBall Ω u r₁)..(essSupBall Ω u r₂), targetIntegrand22 φ g t :=
  lemma_3_6_of_barrier_bound hsys hsol.2.1 hr_star hMr_star
    (lemma_3_4 hsys hsol hbdry hr_star hMr_star)

/-- **Lemma 3.7** (`\label{l3.7}`, `main.tex:2234-2366`): under the hypotheses of Lemma 3.6, there
exists `C > 0` such that for all `rstar ≤ r₁ < r₂` with `r₂ = Real.sqrt σ * r₁` and
`essSupBall Ω u r₂ ≤ 2 * essSupBall Ω u r₁`,
`C * ∫ r in r₁..r₂, thm21SourceIntegrand φ f r ≤
  ∫ t in (essSupBall Ω u r₁)..(essSupBall Ω u r₂), targetIntegrand22 φ g t`. -/
theorem lemma_3_7 {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {φ : ℝ → ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {r₀ σ : ℝ} {f g : ℝ → ℝ} (hsys : IsKonkovSystem n Ω φ F r₀ σ f g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsWeakPhiSuperSol Ω φ F u gradU) (hbdry : LeOnBoundary Ω u 0)
    {rstar : ℝ} (hr_star : r₀ < rstar) (hMr_star : 0 < essSupBall Ω u rstar) :
    ∃ C > 0, ∀ r₁ r₂ : ℝ, rstar ≤ r₁ → r₁ < r₂ → r₂ = Real.sqrt σ * r₁ →
      essSupBall Ω u r₂ ≤ 2 * essSupBall Ω u r₁ →
      C * ∫ r in r₁..r₂, thm21SourceIntegrand φ f r ≤
        ∫ t in (essSupBall Ω u r₁)..(essSupBall Ω u r₂), targetIntegrand22 φ g t :=
  lemma_3_7_of_barrier_bound hsys hsol.2.1 hr_star hMr_star
    (lemma_3_4 hsys hsol hbdry hr_star hMr_star)

/-- **Lemma 3.8** (`\label{l3.8}`, `main.tex:2368-2776`): for `rstar ≥ Real.sqrt σ * r₀`
(`r₀ < rstar`) and `0 < essSupBall Ω u rstar`, there exists `C > 0` such that for all
`rstar ≤ r₁ < r₂` with `r₂ = Real.sqrt σ * r₁` and `2 * essSupBall Ω u r₁ ≤ essSupBall Ω u r₂`,
`C * ∫ r in r₁..r₂, phiSupFun σ φ f r / r ≤
  ∫ t in (essSupBall Ω u r₁)..(essSupBall Ω u r₂), targetIntegrand21 φ g t`. -/
theorem lemma_3_8 {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {φ : ℝ → ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {r₀ σ : ℝ} {f g : ℝ → ℝ} (hsys : IsKonkovSystem n Ω φ F r₀ σ f g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsWeakPhiSuperSol Ω φ F u gradU) (hbdry : LeOnBoundary Ω u 0)
    {rstar : ℝ} (hr_star : r₀ < rstar) (hr_star_ge : Real.sqrt σ * r₀ ≤ rstar)
    (hMr_star : 0 < essSupBall Ω u rstar) :
    ∃ C > 0, ∀ r₁ r₂ : ℝ, rstar ≤ r₁ → r₁ < r₂ → r₂ = Real.sqrt σ * r₁ →
      2 * essSupBall Ω u r₁ ≤ essSupBall Ω u r₂ →
      C * ∫ r in r₁..r₂, phiSupFun σ φ f r / r ≤
        ∫ t in (essSupBall Ω u r₁)..(essSupBall Ω u r₂), targetIntegrand21 φ g t :=
  lemma_3_8_of_barrier_bound hsys hsol.2.1 hr_star hr_star_ge hMr_star
    (lemma_3_4 hsys hsol hbdry hr_star hMr_star)

private lemma leOnBoundary_zero_of_vanishesOnBoundary_of_nonneg {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbdry : VanishesOnBoundary Ω u) (hu_nn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) :
    LeOnBoundary Ω u 0 := by
  intro γ hγ_cd hγ_supp
  obtain ⟨w, hw⟩ := hbdry γ hγ_cd hγ_supp
  refine ⟨w, ?_⟩
  filter_upwards [hw, hu_nn] with x hwx hux
  rw [hwx, Pi.zero_apply, sub_zero, max_eq_left hux]

end UnconditionalAnnularLemmas

/-! ### 2. Local and tail integrability helpers -/

section IntegrabilityHelpers

private lemma omegaBall_nonempty_of_gt_r₀ {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {r₀ r : ℝ} (hsphere : ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 r₀).Nonempty)
    (hr : r₀ < r) :
    (omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
  obtain ⟨x, hxΩ, hxs⟩ := hsphere
  refine ⟨x, hxΩ, ?_⟩
  rw [coe_openBallOpens, Metric.mem_ball, dist_zero_right]
  rw [Metric.mem_sphere, dist_zero_right] at hxs
  linarith

private lemma one_lt_sqrt_of_one_lt {σ : ℝ} (hσ : 1 < σ) : 1 < Real.sqrt σ := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one hσ

private lemma sqrt_lt_self_of_one_lt {σ : ℝ} (hσ : 1 < σ) : Real.sqrt σ < σ := by
  have h1 : 1 < Real.sqrt σ := one_lt_sqrt_of_one_lt hσ
  have hsq : Real.sqrt σ * Real.sqrt σ = σ := Real.mul_self_sqrt (zero_le_one.trans hσ.le)
  nlinarith

private lemma etaTransform_zero_eq (φ : ℝ → ℝ) : etaTransform φ 0 = 0 := by
  simp [etaTransform_def, Subadditive.conjScaleTransform_def]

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

private lemma monotone_etaTransform_of_profile {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ) :
    Monotone (etaTransform φ) := by
  intro t₁ t₂ hle
  rcases le_or_gt t₁ 0 with ht₁ | ht₁
  · have h1 : etaTransform φ t₁ ≤ 0 := by
      rw [etaTransform_def, Subadditive.conjScaleTransform_def]
      exact div_nonpos_of_nonpos_of_nonneg ht₁ (phiInv_nonneg hφ _)
    rcases le_or_gt t₂ 0 with ht₂ | ht₂
    · have ht₂_nonpos : 1 / t₂ ≤ 0 := one_div_nonpos.mpr ht₂
      have ht₁_nonpos : 1 / t₁ ≤ 0 := one_div_nonpos.mpr ht₁
      rw [etaTransform_def, Subadditive.conjScaleTransform_def,
        phiInv_of_nonpos φ ht₁_nonpos, div_zero,
        etaTransform_def, Subadditive.conjScaleTransform_def,
        phiInv_of_nonpos φ ht₂_nonpos, div_zero]
    · exact h1.trans (etaTransform_pos_of_profile hφ ht₂).le
  · exact (strictMonoOn_etaTransform_of_profile hφ).monotoneOn ht₁ (ht₁.trans_le hle) hle

private lemma etaTransform_nonneg_of_profile {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ etaTransform φ t := by
  rw [← etaTransform_zero_eq φ]
  exact monotone_etaTransform_of_profile hφ ht

private lemma etaTransform_etaInv_of_profile {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    {y : ℝ} (hy : 0 < y) : etaTransform φ (etaInv φ y) = y :=
  Subadditive.conjScaleTransform_conjScaleInv (bijOn_phiInv hφ) (strictMonoOn_phiInv hφ) hy

private lemma thm21SourceIntegrand_eq_div {φ f : ℝ → ℝ} (r : ℝ) :
    thm21SourceIntegrand φ f r =
      etaTransform φ (r / etaInv φ (phiInv φ (1 / f r))) / r := by
  by_cases hfr : f r = 0
  · simp [thm21SourceIntegrand_of_eq_zero, hfr, etaInv_def, etaTransform_zero_eq]
  · exact thm21SourceIntegrand_of_ne_zero φ f hfr

private lemma thm22SourceIntegrand_eq_min {φ f : ℝ → ℝ} (r : ℝ) :
    thm22SourceIntegrand φ f r =
      min (etaTransform φ r / (r * phiInv φ (1 / f r)))
        (1 / etaInv φ (phiInv φ (1 / f r))) := by
  by_cases hfr : f r = 0
  · simp [thm22SourceIntegrand_of_eq_zero, hfr, etaInv_def]
  · exact thm22SourceIntegrand_of_ne_zero φ f hfr

private lemma thm21SourceIntegrand_nonneg {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) : 0 ≤ thm21SourceIntegrand φ f r := by
  rw [thm21SourceIntegrand_eq_div]
  exact div_nonneg (etaTransform_nonneg_of_profile hφ
    (div_nonneg hr.le (etaInv_nonneg_of_profile hφ _))) hr.le

private lemma thm22SourceIntegrand_nonneg {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) : 0 ≤ thm22SourceIntegrand φ f r := by
  rw [thm22SourceIntegrand_eq_min]
  refine le_min ?_ ?_
  · exact div_nonneg (etaTransform_pos_of_profile hφ hr).le
      (mul_nonneg hr.le (phiInv_nonneg hφ _))
  · exact one_div_nonneg.mpr (etaInv_nonneg_of_profile hφ _)

private lemma targetIntegrand21_nonneg' {n : ℕ} {φ g : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    {t : ℝ} (ht : 0 < t) : 0 ≤ targetIntegrand21 φ g t := by
  rw [targetIntegrand21_def]
  exact div_nonneg (etaInv_nonneg_of_profile hφ _) ht.le

private lemma targetIntegrand22_nonneg {n : ℕ} {φ g : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    (t : ℝ) : 0 ≤ targetIntegrand22 φ g t := by
  rw [targetIntegrand22_def]
  exact one_div_nonneg.mpr (phiInv_nonneg hφ _)

private lemma aestronglyMeasurable_thm21SourceIntegrand {n : ℕ} {φ f : ℝ → ℝ} {r₀ : ℝ}
    (hφ : IsPhiProfile n φ) (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi r₀))) :
    AEStronglyMeasurable (thm21SourceIntegrand φ f) (volume.restrict (Ioi r₀)) := by
  have heq : thm21SourceIntegrand φ f =
      fun r ↦ etaTransform φ (r / etaInv φ (phiInv φ (1 / f r))) / r :=
    funext thm21SourceIntegrand_eq_div
  rw [heq]
  exact (((monotone_etaTransform_of_profile hφ).measurable.comp_aemeasurable
    (measurable_id.aemeasurable.div
      ((monotone_etaInv_of_profile hφ).measurable.comp_aemeasurable
        ((monotone_phiInv_of_profile hφ).measurable.comp_aemeasurable
          (aemeasurable_const.div hf_meas.aemeasurable))))).div
    measurable_id.aemeasurable).aestronglyMeasurable

private lemma aestronglyMeasurable_thm22SourceIntegrand {n : ℕ} {φ f : ℝ → ℝ} {r₀ : ℝ}
    (hφ : IsPhiProfile n φ) (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi r₀))) :
    AEStronglyMeasurable (thm22SourceIntegrand φ f) (volume.restrict (Ioi r₀)) := by
  have heq : thm22SourceIntegrand φ f =
      fun r ↦ min (etaTransform φ r / (r * phiInv φ (1 / f r)))
        (1 / etaInv φ (phiInv φ (1 / f r))) :=
    funext thm22SourceIntegrand_eq_min
  rw [heq]
  have h1 : AEStronglyMeasurable
      (fun r ↦ etaTransform φ r / (r * phiInv φ (1 / f r))) (volume.restrict (Ioi r₀)) :=
    (((monotone_etaTransform_of_profile hφ).measurable.aemeasurable).div
      (measurable_id.aemeasurable.mul
        ((monotone_phiInv_of_profile hφ).measurable.comp_aemeasurable
          (aemeasurable_const.div hf_meas.aemeasurable)))).aestronglyMeasurable
  have h2 : AEStronglyMeasurable
      (fun r ↦ 1 / etaInv φ (phiInv φ (1 / f r))) (volume.restrict (Ioi r₀)) :=
    (aemeasurable_const.div
      ((monotone_etaInv_of_profile hφ).measurable.comp_aemeasurable
        ((monotone_phiInv_of_profile hφ).measurable.comp_aemeasurable
          (aemeasurable_const.div hf_meas.aemeasurable)))).aestronglyMeasurable
  exact h1.inf h2

private lemma integrableOn_thm21SourceIntegrand_Ioc {n : ℕ} {φ f : ℝ → ℝ} {r₀ R : ℝ}
    (hφ : IsPhiProfile n φ) (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi r₀)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ r ∂volume.restrict (Icc r₀ R), f r ≤ M) :
    IntegrableOn (thm21SourceIntegrand φ f) (Ioc r₀ R) volume := by
  obtain ⟨M₀, hM₀⟩ := hf_bdd
  set M := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφM_pos : 0 < phiInv φ (1 / M) := phiInv_pos hφ (one_div_pos.mpr hM_pos)
  have hηinvM_pos : 0 < etaInv φ (phiInv φ (1 / M)) := etaInv_pos_of_profile hφ hφM_pos
  have hB_nn : 0 ≤ etaTransform φ (R / etaInv φ (phiInv φ (1 / M))) / r₀ :=
    div_nonneg (etaTransform_nonneg_of_profile hφ
      (div_nonneg (hr₀.trans_le hr₀R).le hηinvM_pos.le)) hr₀.le
  set B := etaTransform φ (R / etaInv φ (phiInv φ (1 / M))) / r₀
  have hdom : IntegrableOn (fun _ : ℝ ↦ B) (Ioc r₀ R) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hmeas_Ioc : AEStronglyMeasurable (thm21SourceIntegrand φ f) (volume.restrict (Ioc r₀ R)) :=
    (aestronglyMeasurable_thm21SourceIntegrand hφ hf_meas).mono_measure
      (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
  have hae_Ioc : ∀ᵐ r ∂volume.restrict (Ioc r₀ R), f r ≤ M :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
      (hM₀.mono fun r hr ↦ hr.trans (le_max_left _ _))
  refine hdom.mono' hmeas_Ioc ?_
  filter_upwards [hae_Ioc, ae_restrict_mem measurableSet_Ioc] with r hfr hr
  have hr_pos : 0 < r := hr₀.trans hr.1
  rw [Real.norm_of_nonneg (thm21SourceIntegrand_nonneg hφ f hr_pos)]
  by_cases hfr0 : f r = 0
  · rw [thm21SourceIntegrand_of_eq_zero φ f hfr0]
    exact hB_nn
  · rw [thm21SourceIntegrand_of_ne_zero φ f hfr0]
    have hη_le : etaTransform φ (r / etaInv φ (phiInv φ (1 / f r))) ≤
        etaTransform φ (R / etaInv φ (phiInv φ (1 / M))) := by
      rcases lt_or_gt_of_ne hfr0 with hlt | hgt
      · have h0 : etaInv φ (phiInv φ (1 / f r)) = 0 := by
          rw [phiInv_of_nonpos φ (one_div_nonpos.mpr hlt.le), etaInv_def,
            Subadditive.conjScaleInv_of_nonpos _ le_rfl]
        rw [h0, div_zero, etaTransform_zero_eq]
        exact etaTransform_nonneg_of_profile hφ
          (div_nonneg (hr₀.trans_le hr₀R).le hηinvM_pos.le)
      · have h1 : 1 / M ≤ 1 / f r := one_div_le_one_div_of_le hgt hfr
        have h2 : etaInv φ (phiInv φ (1 / M)) ≤ etaInv φ (phiInv φ (1 / f r)) :=
          monotone_etaInv_of_profile hφ (monotone_phiInv_of_profile hφ h1)
        exact monotone_etaTransform_of_profile hφ
          (div_le_div₀ (hr₀.trans_le hr₀R).le hr.2 hηinvM_pos h2)
    exact div_le_div₀ (etaTransform_nonneg_of_profile hφ
      (div_nonneg (hr₀.trans_le hr₀R).le hηinvM_pos.le)) hη_le hr₀ hr.1.le

private lemma intervalIntegrable_thm21SourceIntegrand_of_Ioc {n : ℕ} {φ f : ℝ → ℝ} {r₀ a b : ℝ}
    (hφ : IsPhiProfile n φ) (hr₀ : 0 < r₀) (hr₀a : r₀ ≤ a) (hab : a ≤ b)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi r₀)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ r ∂volume.restrict (Icc r₀ b), f r ≤ M) :
    IntervalIntegrable (thm21SourceIntegrand φ f) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (integrableOn_thm21SourceIntegrand_Ioc hφ hr₀ (hr₀a.trans hab) hf_meas hf_bdd).mono_set
    (Ioc_subset_Ioc_left hr₀a)

private lemma integrableOn_thm22SourceIntegrand_Ioc {n : ℕ} {φ f : ℝ → ℝ} {r₀ R : ℝ}
    (hφ : IsPhiProfile n φ) (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi r₀)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ r ∂volume.restrict (Icc r₀ R), f r ≤ M) :
    IntegrableOn (thm22SourceIntegrand φ f) (Ioc r₀ R) volume := by
  obtain ⟨M₀, hM₀⟩ := hf_bdd
  set M := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφM_pos : 0 < phiInv φ (1 / M) := phiInv_pos hφ (one_div_pos.mpr hM_pos)
  set B := etaTransform φ R / (r₀ * phiInv φ (1 / M))
  have hB_nn : 0 ≤ B := div_nonneg (etaTransform_pos_of_profile hφ (hr₀.trans_le hr₀R)).le
    (mul_nonneg hr₀.le hφM_pos.le)
  have hdom : IntegrableOn (fun _ : ℝ ↦ B) (Ioc r₀ R) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hmeas_Ioc : AEStronglyMeasurable (thm22SourceIntegrand φ f) (volume.restrict (Ioc r₀ R)) :=
    (aestronglyMeasurable_thm22SourceIntegrand hφ hf_meas).mono_measure
      (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
  have hae_Ioc : ∀ᵐ r ∂volume.restrict (Ioc r₀ R), f r ≤ M :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
      (hM₀.mono fun r hr ↦ hr.trans (le_max_left _ _))
  refine hdom.mono' hmeas_Ioc ?_
  filter_upwards [hae_Ioc, ae_restrict_mem measurableSet_Ioc] with r hfr hr
  have hr_pos : 0 < r := hr₀.trans hr.1
  rw [Real.norm_of_nonneg (thm22SourceIntegrand_nonneg hφ f hr_pos)]
  rcases le_or_gt (f r) 0 with hfr_le | hfr_pos
  · by_cases hfr0 : f r = 0
    · rw [thm22SourceIntegrand_of_eq_zero φ f hfr0]
      exact hB_nn
    · rw [thm22SourceIntegrand_of_ne_zero φ f hfr0]
      have h0 : phiInv φ (1 / f r) = 0 := phiInv_of_nonpos φ (one_div_nonpos.mpr hfr_le)
      rw [h0, mul_zero, div_zero]
      exact (min_le_left _ _).trans hB_nn
  · rw [thm22SourceIntegrand_of_ne_zero φ f hfr_pos.ne']
    refine (min_le_left _ _).trans ?_
    have h1 : 1 / M ≤ 1 / f r := one_div_le_one_div_of_le hfr_pos hfr
    have h2 : phiInv φ (1 / M) ≤ phiInv φ (1 / f r) := monotone_phiInv_of_profile hφ h1
    exact div_le_div₀ (etaTransform_pos_of_profile hφ (hr₀.trans_le hr₀R)).le
      (monotone_etaTransform_of_profile hφ hr.2) (mul_pos hr₀ hφM_pos)
      (mul_le_mul hr.1.le h2 hφM_pos.le hr_pos.le)

private lemma intervalIntegrable_thm22SourceIntegrand_of_Ioc {n : ℕ} {φ f : ℝ → ℝ} {r₀ a b : ℝ}
    (hφ : IsPhiProfile n φ) (hr₀ : 0 < r₀) (hr₀a : r₀ ≤ a) (hab : a ≤ b)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi r₀)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ r ∂volume.restrict (Icc r₀ b), f r ≤ M) :
    IntervalIntegrable (thm22SourceIntegrand φ f) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (integrableOn_thm22SourceIntegrand_Ioc hφ hr₀ (hr₀a.trans hab) hf_meas hf_bdd).mono_set
    (Ioc_subset_Ioc_left hr₀a)

private lemma intervalIntegrable_targetIntegrand22_of_compact {n : ℕ} {φ g : ℝ → ℝ}
    (hφ : IsPhiProfile n φ) (hg_meas : Measurable g)
    (hg_compact : ∀ a b : ℝ, 0 < a → a ≤ b → ∃ m M : ℝ, 0 < m ∧ ∀ t ∈ Icc a b, m ≤ g t ∧ g t ≤ M)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (targetIntegrand22 φ g) volume a b := by
  obtain ⟨m_g, _, hm_pos, hm_le⟩ := hg_compact a b ha hab
  have hmeas : Measurable (targetIntegrand22 φ g) :=
    measurable_const.div ((monotone_phiInv_of_profile hφ).measurable.comp hg_meas)
  have hφm_pos : 0 < phiInv φ m_g := phiInv_pos hφ hm_pos
  have hdom : IntervalIntegrable (fun _ : ℝ ↦ (phiInv φ m_g)⁻¹) volume a b :=
    intervalIntegrable_const
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hdom ⊢
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht_Icc : t ∈ Icc a b := Ioc_subset_Icc_self ht
  have hgt : m_g ≤ g t := (hm_le t ht_Icc).1
  rw [Real.norm_of_nonneg (targetIntegrand22_nonneg hφ t), targetIntegrand22_def, one_div]
  exact inv_anti₀ hφm_pos (monotone_phiInv_of_profile hφ hgt)

private lemma integrableOn_targetIntegrand21_Ioi {n : ℕ} {φ g : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    (hg_meas : Measurable g)
    (hg_compact : ∀ a b : ℝ, 0 < a → a ≤ b → ∃ m M : ℝ, 0 < m ∧ ∀ t ∈ Icc a b, m ≤ g t ∧ g t ≤ M)
    (ht211 : IntegrableOn (targetIntegrand21 φ g) (Ioi 1) volume)
    {Mstar : ℝ} (hMstar : 0 < Mstar) :
    IntegrableOn (targetIntegrand21 φ g) (Ioi Mstar) volume := by
  rcases le_or_gt Mstar 1 with hle1 | hgt1
  · obtain ⟨m_g, _, hm_pos, hm_le⟩ := hg_compact Mstar 1 hMstar hle1
    have hmeas : Measurable (targetIntegrand21 φ g) :=
      ((monotone_etaInv_of_profile hφ).measurable.comp
        (measurable_id.div ((monotone_phiInv_of_profile hφ).measurable.comp hg_meas))).div
        measurable_id
    have hφm_pos : 0 < phiInv φ m_g := phiInv_pos hφ hm_pos
    set M_top := etaInv φ (1 / phiInv φ m_g) / Mstar
    have hdom : IntegrableOn (fun _ : ℝ ↦ M_top) (Ioc Mstar 1) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hIoc : IntegrableOn (targetIntegrand21 φ g) (Ioc Mstar 1) volume := by
      refine hdom.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_Icc : t ∈ Icc Mstar 1 := Ioc_subset_Icc_self ht
      have ht_pos : 0 < t := hMstar.trans_le ht_Icc.1
      have hgt : m_g ≤ g t := (hm_le t ht_Icc).1
      have hφgt : phiInv φ m_g ≤ phiInv φ (g t) := monotone_phiInv_of_profile hφ hgt
      have hquot_le : t / phiInv φ (g t) ≤ 1 / phiInv φ m_g :=
        div_le_div₀ zero_le_one ht_Icc.2 hφm_pos hφgt
      rw [Real.norm_of_nonneg (targetIntegrand21_nonneg' hφ ht_pos), targetIntegrand21_def]
      exact div_le_div₀ (etaInv_nonneg_of_profile hφ _)
        (monotone_etaInv_of_profile hφ hquot_le) hMstar ht_Icc.1
    rw [← Ioc_union_Ioi_eq_Ioi hle1]
    exact hIoc.union ht211
  · exact ht211.mono_set (Ioi_subset_Ioi hgt1.le)

private lemma integrableOn_targetIntegrand22_Ioi {n : ℕ} {φ g : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    (hg_meas : Measurable g)
    (hg_compact : ∀ a b : ℝ, 0 < a → a ≤ b → ∃ m M : ℝ, 0 < m ∧ ∀ t ∈ Icc a b, m ≤ g t ∧ g t ≤ M)
    (ht221 : IntegrableOn (targetIntegrand22 φ g) (Ioi 1) volume)
    {Mstar : ℝ} (hMstar : 0 < Mstar) :
    IntegrableOn (targetIntegrand22 φ g) (Ioi Mstar) volume := by
  rcases le_or_gt Mstar 1 with hle1 | hgt1
  · have hIoc : IntegrableOn (targetIntegrand22 φ g) (Ioc Mstar 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle1).mp
        (intervalIntegrable_targetIntegrand22_of_compact hφ hg_meas hg_compact hMstar hle1)
    rw [← Ioc_union_Ioi_eq_Ioi hle1]
    exact hIoc.union ht221
  · exact ht221.mono_set (Ioi_subset_Ioi hgt1.le)

private lemma exists_bisection_doubling_subinterval {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLploc Ω (⊤ : ENNReal) u) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hne₁ : (omegaBall Ω r₁ : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hM₁ : 0 < essSupBall Ω u r₁) :
    ∃ a' b' : ℝ, r₁ ≤ a' ∧ a' < b' ∧ b' ≤ r₂ ∧
      essSupBall Ω u b' ≤ 2 * essSupBall Ω u a' := by
  by_contra! hno
  let midSeq : ℕ → ℝ := fun k ↦ r₁ + (r₂ - r₁) / (2 : ℝ) ^ k
  have hmid_gt : ∀ k : ℕ, r₁ < midSeq k := fun k ↦ by
    dsimp [midSeq]
    linarith [div_pos (sub_pos.mpr hr₁₂) (pow_pos (zero_lt_two : (0 : ℝ) < 2) k)]
  have hmid_le : ∀ k : ℕ, midSeq k ≤ r₂ := fun k ↦ by
    dsimp [midSeq]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    have hdiv : (r₂ - r₁) / (2 : ℝ) ^ k ≤ r₂ - r₁ :=
      div_le_self (sub_pos.mpr hr₁₂).le hpow
    linarith
  have hpow_bound : ∀ k : ℕ, (2 : ℝ) ^ k * essSupBall Ω u (midSeq k) ≤ essSupBall Ω u r₂ := by
    intro k
    induction k with
    | zero =>
      have h0 : midSeq 0 = r₂ := by dsimp [midSeq]; ring
      rw [h0, pow_zero, one_mul]
    | succ k ih =>
      have hlt_step : midSeq (k + 1) < midSeq k := by
        dsimp [midSeq]
        have h1 : (r₂ - r₁) / (2 : ℝ) ^ (k + 1) < (r₂ - r₁) / (2 : ℝ) ^ k :=
          div_lt_div_of_pos_left (sub_pos.mpr hr₁₂) (by positivity)
            (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self k))
        linarith
      have hstep := hno (midSeq (k + 1)) (midSeq k) (hmid_gt (k + 1)).le hlt_step (hmid_le k)
      calc (2 : ℝ) ^ (k + 1) * essSupBall Ω u (midSeq (k + 1))
          = (2 : ℝ) ^ k * (2 * essSupBall Ω u (midSeq (k + 1))) := by ring
        _ ≤ (2 : ℝ) ^ k * essSupBall Ω u (midSeq k) :=
            mul_le_mul_of_nonneg_left hstep.le (by positivity)
        _ ≤ essSupBall Ω u r₂ := ih
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (essSupBall Ω u r₂ / essSupBall Ω u r₁) one_lt_two
  have hMN : essSupBall Ω u r₁ ≤ essSupBall Ω u (midSeq N) :=
    essSupBall_mono hu (hr₁.trans (hmid_gt N)) (hmid_gt N).le hne₁
  have h1 : (2 : ℝ) ^ N * essSupBall Ω u r₁ ≤ essSupBall Ω u r₂ :=
    (mul_le_mul_of_nonneg_left hMN (by positivity)).trans (hpow_bound N)
  have h2 : (2 : ℝ) ^ N ≤ essSupBall Ω u r₂ / essSupBall Ω u r₁ := (le_div_iff₀ hM₁).mpr h1
  linarith

private lemma phiSupFun_bddAbove_and_intervalIntegrable_on_step {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {φ : ℝ → ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {r₀ σ : ℝ} {f g : ℝ → ℝ} (hsys : IsKonkovSystem n Ω φ F r₀ σ f g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsWeakPhiSuperSol Ω φ F u gradU) (hbdry : LeOnBoundary Ω u 0)
    {rstar : ℝ} (hr_star : r₀ < rstar) (hr_star_ge : Real.sqrt σ * r₀ ≤ rstar)
    (hMr_star : 0 < essSupBall Ω u rstar)
    {r₁ r₂ : ℝ} (hr₁ : rstar ≤ r₁) (hr₁₂ : r₁ < r₂) (hr₂_eq : r₂ = Real.sqrt σ * r₁) :
    (∀ r ∈ Ioo r₁ r₂,
      BddAbove ((fun s ↦ s / etaInv φ (phiInv φ (1 / f s))) ''
        Ioo (r / Real.sqrt σ) (r * Real.sqrt σ))) ∧
    IntervalIntegrable (fun r ↦ phiSupFun σ φ f r / r) volume r₁ r₂ := by
  have hsys' := hsys
  have hu := hsol.2.1
  obtain ⟨_, hφ, hφInv, _, hr₀, hsphere, hσ, _, _, _, _, hg, _, _⟩ := hsys
  obtain ⟨C₀, hC₀, h34_bound⟩ := lemma_3_4 hsys' hsol hbdry hr_star hMr_star
  obtain ⟨C₅, hC₅, h35_bound⟩ := lemma_3_5 hφ hφInv
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have hsqrt_gt1 : 1 < Real.sqrt σ := one_lt_sqrt_of_one_lt hσ
  have hsqrt_pos : 0 < Real.sqrt σ := zero_lt_one.trans hsqrt_gt1
  have hsqrt_lt : Real.sqrt σ < σ := sqrt_lt_self_of_one_lt hσ
  have hsqrt_sq : Real.sqrt σ * Real.sqrt σ = σ := Real.mul_self_sqrt hσ_pos.le
  have hr₁_pos : 0 < r₁ := (hr₀.trans hr_star).trans_le hr₁
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁₂
  have hne₁ : (omegaBall Ω r₁ : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
    omegaBall_nonempty_of_gt_r₀ (hsphere r₀ le_rfl) (hr_star.trans_le hr₁)
  have hM₁_pos : 0 < essSupBall Ω u r₁ :=
    hMr_star.trans_le (essSupBall_mono hu hr₁_pos hr₁
      (omegaBall_nonempty_of_gt_r₀ (hsphere r₀ le_rfl) hr_star))
  obtain ⟨a', b', hra', ha'b', hb'r₂, hdouble'⟩ :=
    exists_bisection_doubling_subinterval hu hr₁_pos hr₁₂ hne₁ hM₁_pos
  have ha'_pos : 0 < a' := hr₁_pos.trans_le hra'
  have hb'_pos : 0 < b' := ha'_pos.trans ha'b'
  have hne_a' : (omegaBall Ω a' : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
    omegaBall_nonempty_of_gt_r₀ (hsphere r₀ le_rfl) (hr_star.trans_le (hr₁.trans hra'))
  have hMa'_pos : 0 < essSupBall Ω u a' :=
    hM₁_pos.trans_le (essSupBall_mono hu ha'_pos hra' hne₁)
  have hMa'b' : essSupBall Ω u a' ≤ essSupBall Ω u b' :=
    essSupBall_mono hu hb'_pos ha'b'.le hne_a'
  have hMb'_pos : 0 < essSupBall Ω u b' := hMa'_pos.trans_le hMa'b'
  have hb'_le_σa' : b' ≤ σ * a' := by
    calc b' ≤ r₂ := hb'r₂
      _ = Real.sqrt σ * r₁ := hr₂_eq
      _ ≤ σ * r₁ := mul_le_mul_of_nonneg_right hsqrt_lt.le hr₁_pos.le
      _ ≤ σ * a' := mul_le_mul_of_nonneg_left hra' hσ_pos.le
  set τ₀ := essSupBall Ω u b'
  have hτ₀_mem : τ₀ ∈ Icc (essSupBall Ω u a' / 2) (2 * essSupBall Ω u b') :=
    ⟨by linarith [hMa'_pos, hMa'b'], by linarith [hMb'_pos]⟩
  have hφgτ₀_pos : 0 < phiInv φ (g τ₀) := phiInv_pos hφ (hg.pos hMb'_pos)
  obtain ⟨d₁, hd₁_pos, _, _, hd₁_bound⟩ :=
    Subadditive.exists_dilation_bounds_conjScaleInv (bijOn_phiInv hφ)
      (strictMonoOn_phiInv hφ) hφInv hC₅
  obtain ⟨_, _, d₂, hd₂_pos, hd₂_bound⟩ :=
    Subadditive.exists_dilation_bounds_conjScaleInv (bijOn_phiInv hφ)
      (strictMonoOn_phiInv hφ) hφInv (inv_pos.mpr hC₀)
  set K₀ := (r₂ * Real.sqrt σ / (b' - a')) * (d₂ / d₁) *
    etaInv φ ((essSupBall Ω u b' - essSupBall Ω u a') / phiInv φ (g τ₀))
  have hK₀_nn : 0 ≤ K₀ := by
    refine mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hr₂_pos.le hsqrt_pos.le)
      (sub_pos.mpr ha'b').le) (div_nonneg hd₂_pos.le hd₁_pos.le)) ?_
    exact etaInv_nonneg_of_profile hφ _
  have hs_le_K₀ : ∀ r ∈ Ioo r₁ r₂, ∀ s ∈ Ioo (r / Real.sqrt σ) (r * Real.sqrt σ),
      s / etaInv φ (phiInv φ (1 / f s)) ≤ K₀ := by
    intro r hr s hs
    rcases le_or_gt (f s) 0 with hfs_le | hfs_pos
    · have h0 : etaInv φ (phiInv φ (1 / f s)) = 0 := by
        rw [phiInv_of_nonpos φ (one_div_nonpos.mpr hfs_le), etaInv_def,
          Subadditive.conjScaleInv_of_nonpos _ le_rfl]
      rw [h0, div_zero]
      exact hK₀_nn
    · have hs_gt_r₀ : r₀ < s := by
        have h1 : r₀ ≤ r₁ / Real.sqrt σ := by
          rw [le_div_iff₀ hsqrt_pos, mul_comm]
          exact hr_star_ge.trans hr₁
        have h2 : r₁ / Real.sqrt σ < r / Real.sqrt σ :=
          div_lt_div_of_pos_right hr.1 hsqrt_pos
        linarith [hs.1]
      have hs_gt_b'σ : b' / σ < s := by
        have h1 : b' / σ ≤ r₁ / Real.sqrt σ := by
          rw [div_le_div_iff₀ hσ_pos hsqrt_pos]
          calc b' * Real.sqrt σ ≤ r₂ * Real.sqrt σ := mul_le_mul_of_nonneg_right hb'r₂ hsqrt_pos.le
            _ = r₁ * (Real.sqrt σ * Real.sqrt σ) := by rw [hr₂_eq]; ring
            _ = r₁ * σ := by rw [hsqrt_sq]
        have h2 : r₁ / Real.sqrt σ < r / Real.sqrt σ :=
          div_lt_div_of_pos_right hr.1 hsqrt_pos
        linarith [hs.1]
      have hs_lt_σa' : s < σ * a' := by
        have h1 : r * Real.sqrt σ < r₂ * Real.sqrt σ := mul_lt_mul_of_pos_right hr.2 hsqrt_pos
        have h2 : r₂ * Real.sqrt σ = σ * r₁ := by
          rw [hr₂_eq]; calc (Real.sqrt σ * r₁) * Real.sqrt σ
              = (Real.sqrt σ * Real.sqrt σ) * r₁ := by ring
            _ = σ * r₁ := by rw [hsqrt_sq]
        have h3 : σ * r₁ ≤ σ * a' := mul_le_mul_of_nonneg_left hra' hσ_pos.le
        linarith [hs.2]
      have hs_mem : s ∈ Icc (max r₀ (b' / σ)) (σ * a') :=
        ⟨max_le hs_gt_r₀.le hs_gt_b'σ.le, hs_lt_σa'.le⟩
      have h34s := h34_bound a' b' (hr₁.trans hra') ha'b' hb'_le_σa' hdouble'
        s hs_mem τ₀ hτ₀_mem
      have hφs_pos : 0 < phiInv φ (1 / f s) := phiInv_pos hφ (one_div_pos.mpr hfs_pos)
      set Y := (b' - a') / etaInv φ (phiInv φ (1 / f s))
      have hY_pos : 0 < Y := div_pos (sub_pos.mpr ha'b') (etaInv_pos_of_profile hφ hφs_pos)
      have h35_app := h35_bound (b' - a') (sub_pos.mpr ha'b')
        (1 / phiInv φ (1 / f s)) (one_div_pos.mpr hφs_pos)
      rw [one_div_one_div] at h35_app
      have hηY_le : C₅ * etaTransform φ Y ≤
          C₀⁻¹ * ((essSupBall Ω u b' - essSupBall Ω u a') / phiInv φ (g τ₀)) := by
        rw [inv_mul_eq_div, le_div_iff₀' hC₀]
        calc C₀ * (C₅ * etaTransform φ Y)
            ≤ C₀ * (etaTransform φ (b' - a') * (1 / phiInv φ (1 / f s))) :=
              mul_le_mul_of_nonneg_left h35_app hC₀.le
          _ = C₀ * etaTransform φ (b' - a') / phiInv φ (1 / f s) := by ring
          _ ≤ (essSupBall Ω u b' - essSupBall Ω u a') / phiInv φ (g τ₀) := h34s
      have hηinv_mono := monotone_etaInv_of_profile hφ hηY_le
      have hleft_dil : d₁ * Y ≤ etaInv φ (C₅ * etaTransform φ Y) := by
        have h1 := (hd₁_bound (etaTransform φ Y) (etaTransform_pos_of_profile hφ hY_pos)).1
        rw [etaTransform_def] at h1 ⊢
        rw [etaInv_def]
        rw [Subadditive.conjScaleInv_conjScaleTransform (bijOn_phiInv hφ)
          (strictMonoOn_phiInv hφ) hY_pos] at h1
        exact h1
      have hdiffM_pos : 0 < essSupBall Ω u b' - essSupBall Ω u a' := by
        by_contra! hleM
        have heqM : essSupBall Ω u b' = essSupBall Ω u a' := le_antisymm (by linarith) hMa'b'
        rw [heqM, sub_self, zero_div] at h34s
        have hpos_lhs : 0 < C₀ * etaTransform φ (b' - a') / phiInv φ (1 / f s) :=
          div_pos (mul_pos hC₀ (etaTransform_pos_of_profile hφ (sub_pos.mpr ha'b'))) hφs_pos
        linarith
      have hright_dil :
          etaInv φ (C₀⁻¹ * ((essSupBall Ω u b' - essSupBall Ω u a') / phiInv φ (g τ₀))) ≤
          d₂ * etaInv φ ((essSupBall Ω u b' - essSupBall Ω u a') / phiInv φ (g τ₀)) :=
        (hd₂_bound ((essSupBall Ω u b' - essSupBall Ω u a') / phiInv φ (g τ₀))
          (div_pos hdiffM_pos hφgτ₀_pos)).2
      have hY_le : Y ≤ (d₂ / d₁) *
          etaInv φ ((essSupBall Ω u b' - essSupBall Ω u a') / phiInv φ (g τ₀)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀' hd₁_pos]
        linarith
      have hs_pos : 0 < s := hr₀.trans hs_gt_r₀
      have hs_le_r2 : s ≤ r₂ * Real.sqrt σ :=
        hs.2.le.trans (mul_le_mul_of_nonneg_right hr.2.le hsqrt_pos.le)
      have h_eq : s / etaInv φ (phiInv φ (1 / f s)) = (s / (b' - a')) * Y := by
        dsimp only [Y]
        field_simp [(sub_pos.mpr ha'b').ne', (etaInv_pos_of_profile hφ hφs_pos).ne']
      rw [h_eq]
      calc (s / (b' - a')) * Y
          ≤ ((r₂ * Real.sqrt σ) / (b' - a')) *
              ((d₂ / d₁) *
                etaInv φ ((essSupBall Ω u b' - essSupBall Ω u a') / phiInv φ (g τ₀))) :=
            mul_le_mul (div_le_div_of_nonneg_right hs_le_r2 (sub_pos.mpr ha'b').le)
              hY_le hY_pos.le
              (div_nonneg (mul_nonneg hr₂_pos.le hsqrt_pos.le) (sub_pos.mpr ha'b').le)
        _ = K₀ := by dsimp only [K₀]; ring
  have hbdd : ∀ r ∈ Ioo r₁ r₂,
      BddAbove ((fun s ↦ s / etaInv φ (phiInv φ (1 / f s))) ''
        Ioo (r / Real.sqrt σ) (r * Real.sqrt σ)) := by
    intro r hr
    refine ⟨K₀, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hs_le_K₀ r hr s hs
  refine ⟨hbdd, ?_⟩
  have hmeas_Ioo : Measurable fun r ↦
      if r ∈ Ioo r₁ r₂ then phiSupFun σ φ f r else 0 := by
    refine measurable_of_Ioi fun y ↦ ?_
    have heq : ((fun r ↦ if r ∈ Ioo r₁ r₂ then phiSupFun σ φ f r else 0) ⁻¹' Ioi y) =
        (if y < 0 then (Ioo r₁ r₂)ᶜ else ∅) ∪
          (Ioo r₁ r₂ ∩ ⋃ s ∈ {s : ℝ | y < s / etaInv φ (phiInv φ (1 / f s))},
            Ioo (s / Real.sqrt σ) (s * Real.sqrt σ)) := by
      ext r
      simp only [mem_preimage, mem_Ioi, mem_ofPred_eq, mem_union, mem_inter_iff, mem_iUnion,
        exists_prop]
      by_cases hr : r ∈ Ioo r₁ r₂
      · have h_nonempty : ((fun s ↦ s / etaInv φ (phiInv φ (1 / f s))) ''
            Ioo (r / Real.sqrt σ) (r * Real.sqrt σ)).Nonempty :=
          ⟨r / etaInv φ (phiInv φ (1 / f r)),
            ⟨r, ⟨div_lt_self (hr₁_pos.trans hr.1) hsqrt_gt1,
              lt_mul_of_one_lt_right (hr₁_pos.trans hr.1) hsqrt_gt1⟩, rfl⟩⟩
        have h_sup_iff : y < phiSupFun σ φ f r ↔
            ∃ s, y < s / etaInv φ (phiInv φ (1 / f s)) ∧
              r ∈ Ioo (s / Real.sqrt σ) (s * Real.sqrt σ) := by
          rw [phiSupFun_def, lt_csSup_iff (hbdd r hr) h_nonempty]
          refine ⟨fun ⟨_, ⟨s, hs, rfl⟩, hys⟩ ↦ ⟨s, hys, ?_, ?_⟩,
            fun ⟨s, hys, hs1, hs2⟩ ↦ ⟨s / etaInv φ (phiInv φ (1 / f s)), ⟨s, ⟨?_, ?_⟩, rfl⟩, hys⟩⟩
          · rw [div_lt_iff₀ hsqrt_pos]; nlinarith [hs.2, hsqrt_pos]
          · have h1 := (div_lt_iff₀ hsqrt_pos).mp hs.1; nlinarith [h1, hsqrt_pos]
          · rw [div_lt_iff₀ hsqrt_pos]; nlinarith [hs2, hsqrt_pos]
          · have h1 := (div_lt_iff₀ hsqrt_pos).mp hs1; nlinarith [h1, hsqrt_pos]
        simp [hr, h_sup_iff]
      · simp only [hr, ↓reduceIte, false_and, or_false]
        split_ifs with hy
        · simp [hy, hr]
        · simp [hy]
    rw [heq]
    refine MeasurableSet.union ?_ (measurableSet_Ioo.inter ?_)
    · split_ifs
      · exact measurableSet_Ioo.compl
      · exact MeasurableSet.empty
    · exact IsOpen.measurableSet (isOpen_biUnion fun s _ ↦ isOpen_Ioo)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr₁₂.le]
  have hdom : IntegrableOn (fun _ : ℝ ↦ K₀ / r₁) (Ioo r₁ r₂) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hae_eq : (fun r ↦ phiSupFun σ φ f r / r) =ᵐ[volume.restrict (Ioo r₁ r₂)]
      (fun r ↦ (if r ∈ Ioo r₁ r₂ then phiSupFun σ φ f r else 0) / r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    simp only [hr, ↓reduceIte]
  have hdom_if : IntegrableOn
      (fun r ↦ (if r ∈ Ioo r₁ r₂ then phiSupFun σ φ f r else 0) / r) (Ioo r₁ r₂) volume := by
    refine hdom.mono' (hmeas_Ioo.div measurable_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr_pos : 0 < r := hr₁_pos.trans hr.1
    simp only [hr, ↓reduceIte]
    rw [Real.norm_of_nonneg (div_nonneg (phiSupFun_nonneg hφ hσ f hr_pos) hr_pos.le)]
    have hsup_le : phiSupFun σ φ f r ≤ K₀ := by
      rw [phiSupFun_def]
      refine csSup_le ⟨r / etaInv φ (phiInv φ (1 / f r)),
        ⟨r, ⟨div_lt_self hr_pos hsqrt_gt1, lt_mul_of_one_lt_right hr_pos hsqrt_gt1⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      exact hs_le_K₀ r hr s hs
    exact div_le_div₀ hK₀_nn hsup_le hr₁_pos hr.1.le
  exact hdom_if.congr_fun_ae hae_eq.symm

private lemma isCoboundedUnder_ge_ae_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ : μ ≠ 0) (f : α → ℝ) :
    IsCoboundedUnder (· ≥ ·) (ae μ) f := by
  have hne : NeBot (ae μ) := ae_neBot.mpr hμ
  by_contra hnot
  have hall : ∀ n : ℕ, ∀ᵐ x ∂μ, (n : ℝ) < f x := fun n ↦ by
    by_contra hfreq
    exact hnot (IsCoboundedUnder.of_frequently_le
      (by simpa only [not_eventually, not_lt] using hfreq))
  obtain ⟨x, hx⟩ := (ae_all_iff.mpr hall).exists
  obtain ⟨n, hn⟩ := exists_nat_gt (f x)
  exact (hx n).not_gt hn

private lemma integrableOn_Ioi_of_intervalIntegral_le {h : ℝ → ℝ} {rstar B : ℝ}
    (hmeas : AEStronglyMeasurable h (volume.restrict (Ioi rstar)))
    (hnn : ∀ r ∈ Ioi rstar, 0 ≤ h r)
    {rseq : ℕ → ℝ} (hr_ge : ∀ N : ℕ, rstar ≤ rseq N)
    (hr_mono : Monotone rseq) (htend : Tendsto rseq atTop atTop)
    (hint : ∀ N : ℕ, IntervalIntegrable h volume rstar (rseq N))
    (hbound : ∀ N : ℕ, ∫ r in rstar..(rseq N), h r ≤ B) :
    IntegrableOn h (Ioi rstar) volume := by
  refine ⟨hmeas, ?_⟩
  let hm : ℝ → ℝ := hmeas.mk h
  let fN : ℕ → ℝ → ℝ≥0∞ := fun N ↦ (Ioc rstar (rseq N)).indicator fun r ↦ ENNReal.ofReal (hm r)
  have hfN_meas : ∀ N : ℕ, Measurable (fN N) := fun _ ↦
    (ENNReal.measurable_ofReal.comp hmeas.measurable_mk).indicator measurableSet_Ioc
  have hfN_mono : Monotone fN := by
    intro m n hmn r
    by_cases hrm : r ∈ Ioc rstar (rseq m)
    · have hrn : r ∈ Ioc rstar (rseq n) := ⟨hrm.1, hrm.2.trans (hr_mono hmn)⟩
      simp only [fN, indicator_of_mem hrm, indicator_of_mem hrn, le_rfl]
    · simp only [fN, indicator_of_notMem hrm, zero_le]
  have hsup_eq : ∀ r ∈ Ioi rstar, (⨆ N : ℕ, fN N r) = ENNReal.ofReal (hm r) := by
    intro r hr
    obtain ⟨N₀, hN₀⟩ := (tendsto_atTop.mp htend r).exists
    have hrN₀ : r ∈ Ioc rstar (rseq N₀) := ⟨hr, hN₀⟩
    refine le_antisymm (iSup_le fun N ↦ ?_) ?_
    · by_cases hrN : r ∈ Ioc rstar (rseq N)
      · simp [fN, indicator_of_mem hrN]
      · simp [fN, indicator_of_notMem hrN]
    · have h0 : fN N₀ r = ENNReal.ofReal (hm r) := by simp [fN, indicator_of_mem hrN₀]
      exact h0.symm.trans_le (le_iSup (fun N ↦ fN N r) N₀)
  have hlint_eq : ∫⁻ r in Ioi rstar, ENNReal.ofReal (h r) =
      ⨆ N : ℕ, ∫⁻ r in Ioc rstar (rseq N), ENNReal.ofReal (h r) := by
    have h1 : ∫⁻ r in Ioi rstar, ENNReal.ofReal (h r) =
        ∫⁻ r in Ioi rstar, (⨆ N : ℕ, fN N r) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hmeas.ae_eq_mk, ae_restrict_mem measurableSet_Ioi] with r hr_eq hr_mem
      rw [hsup_eq r hr_mem]
      exact congrArg ENNReal.ofReal hr_eq
    rw [h1, lintegral_iSup hfN_meas fun m n hmn ↦ hfN_mono hmn]
    refine iSup_congr fun N ↦ ?_
    have h_ind_eq : ∫⁻ r in Ioi rstar, fN N r =
        ∫⁻ r in Ioc rstar (rseq N), ENNReal.ofReal (hm r) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
      congr 1
      ext r
      dsimp only [fN]
      by_cases hr_ioc : r ∈ Ioc rstar (rseq N)
      · rw [indicator_of_mem hr_ioc.1, indicator_of_mem hr_ioc]
      · simp [indicator_of_notMem hr_ioc]
    rw [h_ind_eq]
    refine lintegral_congr_ae ?_
    have hae_ioc := ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioi_self : Ioc rstar (rseq N) ⊆ Ioi rstar) hmeas.ae_eq_mk
    filter_upwards [hae_ioc] with r hr_eq
    exact congrArg ENNReal.ofReal hr_eq.symm
  rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioi).mono hnn), hlint_eq]
  refine lt_of_le_of_lt (iSup_le fun N ↦ ?_) (ENNReal.ofReal_lt_top (r := B))
  have hint_Ioc : IntegrableOn h (Ioc rstar (rseq N)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hr_ge N)).mp (hint N)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ hnn r hr.1),
    ← intervalIntegral.integral_of_le (hr_ge N)]
  exact ENNReal.ofReal_le_ofReal (hbound N)

end IntegrabilityHelpers

/-! ### 3. Theorem 2.1 (`\label{t2.1}`, `main.tex:576-617, 2814-3192`) -/

section Theorem21

/-- **Theorem 2.1** (`\label{t2.1}`, `main.tex:576-617`): suppose `IsKonkovSystem n Ω φ F r₀ σ f g`
holds, $\eta(t) = t / \varphi^{-1}(1/t)$ is convex on $[0, \infty)$, condition `(t2.1.1)` holds
($\int_1^\infty \eta^{-1}(t / \varphi^{-1}(g(t))) \, dt / t < \infty$), and condition `(t2.1.2)`
holds ($\int_{r_0}^\infty \eta(r / \eta^{-1}(\varphi^{-1}(1/f(r)))) \, dr / r = \infty$, with
integrand `0` where $f(r) = 0$ per Remark 2). Then any non-negative weak solution $u$ of
$\mathcal{L}_\varphi u \ge F(x, u)$ in $\Omega$ with $u = 0$ on $\partial\Omega$ satisfies
$u = 0$ a.e. in $\Omega$. -/
theorem theorem_2_1 {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {φ : ℝ → ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {r₀ σ : ℝ} {f g : ℝ → ℝ} (hsys : IsKonkovSystem n Ω φ F r₀ σ f g)
    (hconv : ConvexOn ℝ (Ici (0 : ℝ)) (etaTransform φ))
    (ht211 : IntegrableOn (targetIntegrand21 φ g) (Ioi 1) volume)
    (ht212 : ¬ IntegrableOn (thm21SourceIntegrand φ f) (Ioi r₀) volume)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsWeakPhiSuperSol Ω φ F u gradU) (hbdry : VanishesOnBoundary Ω u)
    (hu_nn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) :
    u =ᵐ[volume.restrict Ω] 0 := by
  have hsys' := hsys
  obtain ⟨_, hφ, hφInv, _, hr₀, hsphere, hσ, _, _, hf_meas, hf_bdd, hg, hg_meas, hg_compact⟩ :=
    hsys
  have hu : MemLploc Ω (⊤ : ENNReal) u := hsol.2.1
  have hle0 : LeOnBoundary Ω u 0 := leOnBoundary_zero_of_vanishesOnBoundary_of_nonneg hbdry hu_nn
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have hsqrt_gt1 : 1 < Real.sqrt σ := one_lt_sqrt_of_one_lt hσ
  have hsqrt_pos : 0 < Real.sqrt σ := zero_lt_one.trans hsqrt_gt1
  by_contra hne0
  have hnot_zero : ¬ ∀ r : ℝ, Real.sqrt σ * r₀ < r → essSupBall Ω u r = 0 :=
    fun h ↦ hne0 (ae_eq_zero_of_essSupBall_eq_zero hu hu_nn h)
  push Not at hnot_zero
  obtain ⟨rstar, hr_star_gt, hMr_star_ne⟩ := hnot_zero
  have hr_star : r₀ < rstar := (lt_mul_of_one_lt_left hr₀ hsqrt_gt1).trans hr_star_gt
  have hr_star_ge : Real.sqrt σ * r₀ ≤ rstar := hr_star_gt.le
  have hrstar_pos : 0 < rstar := hr₀.trans hr_star
  have hne_star : (omegaBall Ω rstar : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
    omegaBall_nonempty_of_gt_r₀ (hsphere r₀ le_rfl) hr_star
  have hMstar_pos : 0 < essSupBall Ω u rstar :=
    lt_of_le_of_ne (essSupBall_nonneg u hne_star) (Ne.symm hMr_star_ne)
  set Mstar := essSupBall Ω u rstar
  have hint_target : IntegrableOn (targetIntegrand21 φ g) (Ioi Mstar) volume :=
    integrableOn_targetIntegrand21_Ioi hφ hg_meas hg_compact ht211 hMstar_pos
  set I_target := ∫ t in Ioi Mstar, targetIntegrand21 φ g t
  have hI_target_nn : 0 ≤ I_target :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      targetIntegrand21_nonneg' hφ (hMstar_pos.trans ht)
  let rseq : ℕ → ℝ := fun i ↦ Real.sqrt σ ^ i * rstar
  let Mseq : ℕ → ℝ := fun i ↦ essSupBall Ω u (rseq i)
  have hrseq_zero : rseq 0 = rstar := by simp [rseq]
  have hrseq_succ : ∀ i : ℕ, rseq (i + 1) = Real.sqrt σ * rseq i := fun i ↦ by
    dsimp [rseq]
    rw [pow_succ']
    ring
  have hrseq_ge : ∀ i : ℕ, rstar ≤ rseq i := fun i ↦ by
    dsimp [rseq]
    exact le_mul_of_one_le_left hrstar_pos.le (one_le_pow₀ hsqrt_gt1.le)
  have hrseq_pos : ∀ i : ℕ, 0 < rseq i := fun i ↦ hrstar_pos.trans_le (hrseq_ge i)
  have hrseq_lt : ∀ i : ℕ, rseq i < rseq (i + 1) := fun i ↦ by
    rw [hrseq_succ i]
    exact lt_mul_of_one_lt_left (hrseq_pos i) hsqrt_gt1
  have hrseq_mono : Monotone rseq := monotone_nat_of_le_succ fun i ↦ (hrseq_lt i).le
  have hMseq_zero : Mseq 0 = Mstar := by dsimp [Mseq]; rw [hrseq_zero]
  have hMseq_ge : ∀ i : ℕ, Mstar ≤ Mseq i := fun i ↦ by
    dsimp only [Mstar, Mseq]
    exact essSupBall_mono hu (hrseq_pos i) (hrseq_ge i) hne_star
  have hMseq_pos : ∀ i : ℕ, 0 < Mseq i := fun i ↦ hMstar_pos.trans_le (hMseq_ge i)
  have hMseq_mono : ∀ i : ℕ, Mseq i ≤ Mseq (i + 1) := fun i ↦
    essSupBall_mono hu (hrseq_pos (i + 1)) (hrseq_lt i).le
      (omegaBall_nonempty_of_gt_r₀ (hsphere r₀ le_rfl) (hr_star.trans_le (hrseq_ge i)))
  obtain ⟨C₇, hC₇, h37⟩ := lemma_3_7 hsys' hsol hle0 hr_star hMstar_pos
  obtain ⟨C₈, hC₈, h38⟩ := lemma_3_8 hsys' hsol hle0 hr_star hr_star_ge hMstar_pos
  set A₂ := Convex.logJensenConstA 2 2
  set B₂ := Convex.logJensenConstB 2 2
  have hA₂_pos : 0 < A₂ := Convex.logJensenConstA_pos one_lt_two one_lt_two
  have hB₂_pos : 0 < B₂ := Convex.logJensenConstB_pos one_lt_two one_lt_two
  obtain ⟨_, Mg2, _, hMg2⟩ := hg_compact (1 / 2) 2 (by norm_num) (by norm_num)
  obtain ⟨cg2, hcg2_pos, hcg2_div⟩ :=
    hg.exists_le_of_div_mem_Icc (a := 1 / 2) (b := 2) (by norm_num) (by norm_num)
      fun t ht ↦ (hMg2 t ht).2
  obtain ⟨_, _, cφ2, hcφ2_pos, hcφ2_dil⟩ :=
    hφInv.exists_dilation_bounds (inv_pos.mpr hcg2_pos)
  have hc_arg_pos : 0 < (1 / 2) * cφ2⁻¹ := mul_pos (by norm_num) (inv_pos.mpr hcφ2_pos)
  obtain ⟨cηinv2, hcηinv2_pos, _, _, hcηinv2_dil⟩ :=
    Subadditive.exists_dilation_bounds_conjScaleInv (bijOn_phiInv hφ)
      (strictMonoOn_phiInv hφ) hφInv hc_arg_pos
  obtain ⟨cη2, hcη2_pos, _, _, hcη2_dil⟩ :=
    Subadditive.exists_dilation_bounds_conjScaleTransform hφInv (mul_pos hB₂_pos hcηinv2_pos)
  set Aσ := Convex.logJensenConstA (Real.sqrt σ) (Real.sqrt σ)
  set Bσ := Convex.logJensenConstB (Real.sqrt σ) (Real.sqrt σ)
  have hAσ_pos : 0 < Aσ := Convex.logJensenConstA_pos hsqrt_gt1 hsqrt_gt1
  have hBσ_pos : 0 < Bσ := Convex.logJensenConstB_pos hsqrt_gt1 hsqrt_gt1
  obtain ⟨cησ, hcησ_pos, _, _, hcησ_dil⟩ :=
    Subadditive.exists_dilation_bounds_conjScaleTransform hφInv hBσ_pos
  set B_total := etaTransform φ I_target / (C₇ * A₂ * cη2) +
    etaTransform φ (I_target / C₈) / (Aσ * cησ)
  have h_N_bound : ∀ N : ℕ, ∫ r in rstar..(rseq N), thm21SourceIntegrand φ f r ≤ B_total := by
    intro N
    set S₁ := (Finset.range N).filter fun i ↦ Mseq (i + 1) ≤ 2 * Mseq i
    set S₂ := (Finset.range N).filter fun i ↦ ¬ Mseq (i + 1) ≤ 2 * Mseq i
    have hS₁_sum_t :
        C₇ * ∑ i ∈ S₁, ∫ r in (rseq i)..(rseq (i + 1)), thm21SourceIntegrand φ f r ≤
          ∫ t in Mstar..(Mseq N), targetIntegrand22 φ g t := by
      have hterm : ∀ i ∈ S₁,
          C₇ * ∫ r in (rseq i)..(rseq (i + 1)), thm21SourceIntegrand φ f r ≤
            ∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand22 φ g t := by
        intro i hi
        exact h37 (rseq i) (rseq (i + 1)) (hrseq_ge i) (hrseq_lt i) (hrseq_succ i)
          (Finset.mem_filter.mp hi).2
      have hsum1 : C₇ * ∑ i ∈ S₁, ∫ r in (rseq i)..(rseq (i + 1)), thm21SourceIntegrand φ f r ≤
          ∑ i ∈ S₁, ∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand22 φ g t := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm
      have hsum2 : ∑ i ∈ S₁, ∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand22 φ g t ≤
          ∑ i ∈ Finset.range N, ∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand22 φ g t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦
          intervalIntegral.integral_nonneg (hMseq_mono i) fun t _ ↦ targetIntegrand22_nonneg hφ t
      have htel : ∑ i ∈ Finset.range N, ∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand22 φ g t =
          ∫ t in Mstar..(Mseq N), targetIntegrand22 φ g t := by
        rw [← hMseq_zero]
        exact intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
          intervalIntegrable_targetIntegrand22_of_compact hφ hg_meas hg_compact
            (hMseq_pos k) (hMseq_mono k)
      exact hsum1.trans (hsum2.trans_eq htel)
    set T := max (Mseq N) (2 * Mstar)
    have hMN_le_T : Mseq N ≤ T := le_max_left _ _
    have h2M_le_T : 2 * Mstar ≤ T := le_max_right _ _
    have hM_le_T : Mstar ≤ T := (by linarith : Mstar ≤ 2 * Mstar).trans h2M_le_T
    have hint_22_T : IntervalIntegrable (targetIntegrand22 φ g) volume Mstar T :=
      intervalIntegrable_targetIntegrand22_of_compact hφ hg_meas hg_compact hMstar_pos hM_le_T
    have h_t_ext : ∫ t in Mstar..(Mseq N), targetIntegrand22 φ g t ≤
        ∫ t in Mstar..T, targetIntegrand22 φ g t := by
      have h_adj : (∫ t in Mstar..(Mseq N), targetIntegrand22 φ g t) +
          (∫ t in (Mseq N)..T, targetIntegrand22 φ g t) =
          ∫ t in Mstar..T, targetIntegrand22 φ g t :=
        intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_targetIntegrand22_of_compact hφ hg_meas hg_compact
            hMstar_pos (hMseq_ge N))
          (intervalIntegrable_targetIntegrand22_of_compact hφ hg_meas hg_compact
            (hMseq_pos N) hMN_le_T)
      have hnn_tail : 0 ≤ ∫ t in (Mseq N)..T, targetIntegrand22 φ g t :=
        intervalIntegral.integral_nonneg hMN_le_T fun t _ ↦ targetIntegrand22_nonneg hφ t
      linarith
    set Φ₁ : ℝ → ℝ := fun s ↦ etaInv φ (s / phiInv φ (g s))
    have hΦ₁_div : (fun s ↦ Φ₁ s / s) = targetIntegrand21 φ g := rfl
    have hint_Φ₁ : IntervalIntegrable (fun s ↦ Φ₁ s / s) volume Mstar T := by
      rw [hΦ₁_div, intervalIntegrable_iff_integrableOn_Ioc_of_le hM_le_T]
      exact hint_target.mono_set Ioc_subset_Ioi_self
    have h39_app := lemma_3_9 one_lt_two one_lt_two hconv (etaTransform_zero_eq φ)
      (fun x hx ↦ etaTransform_nonneg_of_profile hφ hx) hMstar_pos h2M_le_T
      (fun s _ ↦ etaInv_nonneg_of_profile hφ _) hint_Φ₁
    set Ψ₂ := Convex.windowedEssInf 2 Mstar T Φ₁
    have hpt_Ψ₂ : ∀ t ∈ Ioo Mstar T,
        cη2 * targetIntegrand22 φ g t ≤ etaTransform φ (B₂ * Ψ₂ t) / t := by
      intro t ht
      have ht_pos : 0 < t := hMstar_pos.trans ht.1
      have hφgt_pos : 0 < phiInv φ (g t) := phiInv_pos hφ (hg.pos ht_pos)
      set W := Ioo (t / 2) (2 * t) ∩ Ioo Mstar T
      have hW_open : IsOpen W := isOpen_Ioo.inter isOpen_Ioo
      have hW_ne : W.Nonempty := ⟨t, ⟨⟨half_lt_self ht_pos, lt_two_mul_self ht_pos⟩, ht⟩⟩
      have hW_vol : volume.restrict W ≠ 0 :=
        Measure.restrict_eq_zero.not.mpr (hW_open.measure_ne_zero volume hW_ne)
      have : NeZero (volume.restrict W) := ⟨hW_vol⟩
      have hΨ₂_ge : cηinv2 * Φ₁ t ≤ Ψ₂ t := by
        dsimp only [Ψ₂]
        rw [Convex.windowedEssInf_def]
        refine le_essInf_of_ae_le (cηinv2 * Φ₁ t) ?_ (isCoboundedUnder_ge_ae_real hW_vol Φ₁)
        filter_upwards [ae_restrict_mem hW_open.measurableSet] with s hs
        have hs_pos : 0 < s := hMstar_pos.trans hs.2.1
        have hst_div : s / t ∈ Icc (1 / 2 : ℝ) 2 := by
          refine ⟨?_, ?_⟩
          · rw [le_div_iff₀ ht_pos]; linarith [hs.1.1]
          · rw [div_le_iff₀ ht_pos]; linarith [hs.1.2]
        have hgs_le : g s ≤ cg2⁻¹ * g t := by
          have h1 := hcg2_div s hs_pos t ht_pos hst_div
          rw [inv_mul_eq_div, le_div_iff₀' hcg2_pos]
          exact h1
        have hφgs_le : phiInv φ (g s) ≤ cφ2 * phiInv φ (g t) :=
          (monotone_phiInv_of_profile hφ hgs_le).trans (hcφ2_dil (g t) (hg.pos ht_pos)).2
        have hquot_ge : ((1 / 2) * cφ2⁻¹) * (t / phiInv φ (g t)) ≤ s / phiInv φ (g s) := by
          have h1 : (t / 2) / (cφ2 * phiInv φ (g t)) ≤ s / phiInv φ (g s) :=
            div_le_div₀ (by positivity) hs.1.1.le (phiInv_pos hφ (hg.pos hs_pos)) hφgs_le
          have h2 :
              ((1 / 2) * cφ2⁻¹) * (t / phiInv φ (g t)) = (t / 2) / (cφ2 * phiInv φ (g t)) := by
            field_simp [hcφ2_pos.ne', hφgt_pos.ne']
          linarith
        exact (hcηinv2_dil (t / phiInv φ (g t)) (div_pos ht_pos hφgt_pos)).1.trans
          (monotone_etaInv_of_profile hφ hquot_ge)
      have harg_le : (B₂ * cηinv2) * Φ₁ t ≤ B₂ * Ψ₂ t := by
        have h1 := mul_le_mul_of_nonneg_left hΨ₂_ge hB₂_pos.le
        linarith
      have hη_ge : cη2 * (t / phiInv φ (g t)) ≤ etaTransform φ (B₂ * Ψ₂ t) := by
        have h1 := (hcη2_dil (Φ₁ t) (etaInv_pos_of_profile hφ (div_pos ht_pos hφgt_pos))).1
        have h2 : Subadditive.conjScaleTransform (phiInv φ) (Φ₁ t) = t / phiInv φ (g t) := by
          dsimp only [Φ₁]
          exact etaTransform_etaInv_of_profile hφ (div_pos ht_pos hφgt_pos)
        rw [h2] at h1
        exact h1.trans (monotone_etaTransform_of_profile hφ harg_le)
      rw [targetIntegrand22_def]
      calc cη2 * (1 / phiInv φ (g t))
          = (cη2 * (t / phiInv φ (g t))) / t := by field_simp [ht_pos.ne', hφgt_pos.ne']
        _ ≤ etaTransform φ (B₂ * Ψ₂ t) / t := div_le_div_of_nonneg_right hη_ge ht_pos.le
    have h_int_Ψ₂ : A₂ * cη2 * ∫ t in Mstar..T, targetIntegrand22 φ g t ≤
        etaTransform φ I_target := by
      have hint_Ψ₂ : IntervalIntegrable (fun t ↦ etaTransform φ (B₂ * Ψ₂ t) / t) volume Mstar T :=
        Convex.intervalIntegrable_convex_windowedEssInf_div one_lt_two one_lt_two hconv
          (etaTransform_zero_eq φ) (fun x hx ↦ etaTransform_nonneg_of_profile hφ hx)
          hMstar_pos h2M_le_T (fun _ _ ↦ etaInv_nonneg_of_profile hφ _) hint_Φ₁
      have hae_Ioc : (fun t ↦ cη2 * targetIntegrand22 φ g t) ≤ᵐ[volume.restrict (Ioc Mstar T)]
          (fun t ↦ etaTransform φ (B₂ * Ψ₂ t) / t) := by
        have h_diff : volume.restrict (Ioc Mstar T) = volume.restrict (Ioo Mstar T) :=
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
        rw [h_diff]
        exact (ae_restrict_mem measurableSet_Ioo).mono hpt_Ψ₂
      have hmono_int : ∫ t in Mstar..T, cη2 * targetIntegrand22 φ g t ≤
          ∫ t in Mstar..T, etaTransform φ (B₂ * Ψ₂ t) / t := by
        rw [intervalIntegral.integral_of_le hM_le_T, intervalIntegral.integral_of_le hM_le_T]
        exact setIntegral_mono_ae_restrict
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hM_le_T).mp (hint_22_T.const_mul cη2))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hM_le_T).mp hint_Ψ₂) hae_Ioc
      rw [intervalIntegral.integral_const_mul] at hmono_int
      have h_rhs_le : etaTransform φ (∫ s in Mstar..T, Φ₁ s / s) ≤ etaTransform φ I_target := by
        refine monotone_etaTransform_of_profile hφ ?_
        rw [hΦ₁_div, intervalIntegral.integral_of_le hM_le_T]
        exact setIntegral_mono_set hint_target
          ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
            targetIntegrand21_nonneg' hφ (hMstar_pos.trans hs)) Ioc_subset_Ioi_self.eventuallySubset
      have hmul := mul_le_mul_of_nonneg_left hmono_int hA₂_pos.le
      linarith
    have hS₁_bound :
        ∑ i ∈ S₁, ∫ r in (rseq i)..(rseq (i + 1)), thm21SourceIntegrand φ f r ≤
          etaTransform φ I_target / (C₇ * A₂ * cη2) := by
      rw [le_div_iff₀' (by positivity)]
      have h1 : (C₇ * A₂ * cη2) *
          ∑ i ∈ S₁, ∫ r in (rseq i)..(rseq (i + 1)), thm21SourceIntegrand φ f r =
          (A₂ * cη2) * (C₇ *
            ∑ i ∈ S₁, ∫ r in (rseq i)..(rseq (i + 1)), thm21SourceIntegrand φ f r) := by ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_left (hS₁_sum_t.trans h_t_ext) (by positivity)).trans h_int_Ψ₂
    have hS₂_sum_phi :
        C₈ * ∑ i ∈ S₂, ∫ r in (rseq i)..(rseq (i + 1)), phiSupFun σ φ f r / r ≤ I_target := by
      have hterm : ∀ i ∈ S₂,
          C₈ * ∫ r in (rseq i)..(rseq (i + 1)), phiSupFun σ φ f r / r ≤
            ∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand21 φ g t := by
        intro i hi
        have hi_fast : 2 * Mseq i ≤ Mseq (i + 1) := le_of_not_ge (Finset.mem_filter.mp hi).2
        exact h38 (rseq i) (rseq (i + 1)) (hrseq_ge i) (hrseq_lt i) (hrseq_succ i) hi_fast
      have hsum1 : C₈ * ∑ i ∈ S₂, ∫ r in (rseq i)..(rseq (i + 1)), phiSupFun σ φ f r / r ≤
          ∑ i ∈ S₂, ∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand21 φ g t := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm
      have hsum2 : ∑ i ∈ S₂, ∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand21 φ g t ≤
          ∑ i ∈ Finset.range N, ∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand21 φ g t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦
          intervalIntegral.integral_nonneg (hMseq_mono i) fun t ht ↦
            targetIntegrand21_nonneg' hφ ((hMseq_pos i).trans_le ht.1)
      have htel : ∑ i ∈ Finset.range N, ∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand21 φ g t =
          ∫ t in Mstar..(Mseq N), targetIntegrand21 φ g t := by
        rw [← hMseq_zero]
        refine intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ ?_
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hMseq_mono k)]
        exact hint_target.mono_set ((Ioc_subset_Ioc_left (hMseq_ge k)).trans Ioc_subset_Ioi_self)
      have h_Ioi : ∫ t in Mstar..(Mseq N), targetIntegrand21 φ g t ≤ I_target := by
        rw [intervalIntegral.integral_of_le (hMseq_ge N)]
        exact setIntegral_mono_set hint_target
          ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
            targetIntegrand21_nonneg' hφ (hMstar_pos.trans ht)) Ioc_subset_Ioi_self.eventuallySubset
      exact hsum1.trans (hsum2.trans (htel.trans_le h_Ioi))
    have hS₂_term_eta : ∀ i ∈ S₂,
        Aσ * cησ * ∫ r in (rseq i)..(rseq (i + 1)), thm21SourceIntegrand φ f r ≤
          etaTransform φ (∫ r in (rseq i)..(rseq (i + 1)), phiSupFun σ φ f r / r) := by
      intro i _
      obtain ⟨hbdd_i, hint_phiSup_i⟩ := phiSupFun_bddAbove_and_intervalIntegrable_on_step
        hsys' hsol hle0 hr_star hr_star_ge hMstar_pos (hrseq_ge i) (hrseq_lt i) (hrseq_succ i)
      have h39_i := lemma_3_9 hsqrt_gt1 hsqrt_gt1 hconv (etaTransform_zero_eq φ)
        (fun x hx ↦ etaTransform_nonneg_of_profile hφ hx) (hrseq_pos i) (hrseq_succ i).ge
        (fun r hr ↦ phiSupFun_nonneg hφ hσ f ((hrseq_pos i).trans hr.1))
        hint_phiSup_i
      set Ψi := Convex.windowedEssInf (Real.sqrt σ) (rseq i) (rseq (i + 1)) (phiSupFun σ φ f)
      have hpt_Ψi : ∀ r ∈ Ioo (rseq i) (rseq (i + 1)),
          cησ * thm21SourceIntegrand φ f r ≤ etaTransform φ (Bσ * Ψi r) / r := by
        intro r hr
        have hr_pos : 0 < r := (hrseq_pos i).trans hr.1
        set Wi := Ioo (r / Real.sqrt σ) (Real.sqrt σ * r) ∩ Ioo (rseq i) (rseq (i + 1))
        have hWi_open : IsOpen Wi := isOpen_Ioo.inter isOpen_Ioo
        have hWi_ne : Wi.Nonempty :=
          ⟨r, ⟨⟨div_lt_self hr_pos hsqrt_gt1, lt_mul_of_one_lt_left hr_pos hsqrt_gt1⟩, hr⟩⟩
        have hWi_vol : volume.restrict Wi ≠ 0 :=
          Measure.restrict_eq_zero.not.mpr (hWi_open.measure_ne_zero volume hWi_ne)
        have : NeZero (volume.restrict Wi) := ⟨hWi_vol⟩
        set q := r / etaInv φ (phiInv φ (1 / f r))
        have hq_nn : 0 ≤ q := div_nonneg hr_pos.le (etaInv_nonneg_of_profile hφ _)
        have hΨi_ge : q ≤ Ψi r := by
          dsimp only [Ψi]
          rw [Convex.windowedEssInf_def]
          refine le_essInf_of_ae_le q ?_ (isCoboundedUnder_ge_ae_real hWi_vol (phiSupFun σ φ f))
          filter_upwards [ae_restrict_mem hWi_open.measurableSet] with s hs
          have hr_in_s : r ∈ Ioo (s / Real.sqrt σ) (s * Real.sqrt σ) := by
            refine ⟨?_, ?_⟩
            · rw [div_lt_iff₀ hsqrt_pos]; nlinarith [hs.1.2, hsqrt_pos]
            · have h1 := (div_lt_iff₀ hsqrt_pos).mp hs.1.1; nlinarith [h1, hsqrt_pos]
          exact le_phiSupFun φ f hr_in_s (hbdd_i s hs.2)
        have harg_le : Bσ * q ≤ Bσ * Ψi r := mul_le_mul_of_nonneg_left hΨi_ge hBσ_pos.le
        have hη_ge : cησ * etaTransform φ q ≤ etaTransform φ (Bσ * Ψi r) := by
          rcases hq_nn.eq_or_lt with hq0 | hq_pos
          · rw [← hq0, etaTransform_zero_eq, mul_zero]
            exact etaTransform_nonneg_of_profile hφ (mul_nonneg hBσ_pos.le (hq0 ▸ hΨi_ge))
          · exact (hcησ_dil q hq_pos).1.trans (monotone_etaTransform_of_profile hφ harg_le)
        rw [thm21SourceIntegrand_eq_div]
        calc cησ * (etaTransform φ q / r)
            = (cησ * etaTransform φ q) / r := by ring
          _ ≤ etaTransform φ (Bσ * Ψi r) / r := div_le_div_of_nonneg_right hη_ge hr_pos.le
      have hint_Ψi : IntervalIntegrable
          (fun r ↦ etaTransform φ (Bσ * Ψi r) / r) volume (rseq i) (rseq (i + 1)) :=
        Convex.intervalIntegrable_convex_windowedEssInf_div hsqrt_gt1 hsqrt_gt1 hconv
          (etaTransform_zero_eq φ) (fun x hx ↦ etaTransform_nonneg_of_profile hφ hx)
          (hrseq_pos i) (hrseq_succ i).ge
          (fun r hr ↦ phiSupFun_nonneg hφ hσ f ((hrseq_pos i).trans hr.1)) hint_phiSup_i
      have hae_Ioc : (fun r ↦ cησ * thm21SourceIntegrand φ f r)
          ≤ᵐ[volume.restrict (Ioc (rseq i) (rseq (i + 1)))]
          (fun r ↦ etaTransform φ (Bσ * Ψi r) / r) := by
        have h_diff : volume.restrict (Ioc (rseq i) (rseq (i + 1))) =
            volume.restrict (Ioo (rseq i) (rseq (i + 1))) :=
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
        rw [h_diff]
        exact (ae_restrict_mem measurableSet_Ioo).mono hpt_Ψi
      have hint_lhs_i := (intervalIntegrable_thm21SourceIntegrand_of_Ioc hφ hr₀
        (hr_star.le.trans (hrseq_ge i)) (hrseq_lt i).le hf_meas
        (hf_bdd (rseq (i + 1)) (hr_star.le.trans (hrseq_ge (i + 1))))).const_mul cησ
      have hmono_int : ∫ r in (rseq i)..(rseq (i + 1)), cησ * thm21SourceIntegrand φ f r ≤
          ∫ r in (rseq i)..(rseq (i + 1)), etaTransform φ (Bσ * Ψi r) / r := by
        rw [intervalIntegral.integral_of_le (hrseq_lt i).le,
          intervalIntegral.integral_of_le (hrseq_lt i).le]
        exact setIntegral_mono_ae_restrict
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hrseq_lt i).le).mp hint_lhs_i)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hrseq_lt i).le).mp hint_Ψi) hae_Ioc
      rw [intervalIntegral.integral_const_mul] at hmono_int
      have hmul := mul_le_mul_of_nonneg_left hmono_int hAσ_pos.le
      linarith
    have hS₂_bound :
        ∑ i ∈ S₂, ∫ r in (rseq i)..(rseq (i + 1)), thm21SourceIntegrand φ f r ≤
          etaTransform φ (I_target / C₈) / (Aσ * cησ) := by
      have hsum1 : Aσ * cησ *
          ∑ i ∈ S₂, ∫ r in (rseq i)..(rseq (i + 1)), thm21SourceIntegrand φ f r ≤
          ∑ i ∈ S₂, etaTransform φ (∫ r in (rseq i)..(rseq (i + 1)), phiSupFun σ φ f r / r) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hS₂_term_eta
      have hconv_sum :
          ∑ i ∈ S₂, etaTransform φ (∫ r in (rseq i)..(rseq (i + 1)), phiSupFun σ φ f r / r) ≤
            etaTransform φ
              (∑ i ∈ S₂, ∫ r in (rseq i)..(rseq (i + 1)), phiSupFun σ φ f r / r) :=
        Convex.convexOn_Ici_sum_le hconv (etaTransform_zero_eq φ) S₂ fun i _ ↦
          intervalIntegral.integral_nonneg (hrseq_lt i).le fun r hr ↦
            div_nonneg (phiSupFun_nonneg hφ hσ f ((hrseq_pos i).trans_le hr.1))
              ((hrseq_pos i).trans_le hr.1).le
      have h_arg_le : ∑ i ∈ S₂, ∫ r in (rseq i)..(rseq (i + 1)), phiSupFun σ φ f r / r ≤
          I_target / C₈ := (le_div_iff₀' hC₈).mpr hS₂_sum_phi
      rw [le_div_iff₀' (by positivity)]
      exact hsum1.trans (hconv_sum.trans (monotone_etaTransform_of_profile hφ h_arg_le))
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range N)
      (fun i ↦ Mseq (i + 1) ≤ 2 * Mseq i)
      (fun i ↦ ∫ r in (rseq i)..(rseq (i + 1)), thm21SourceIntegrand φ f r)
    have htel_r : ∑ i ∈ Finset.range N,
        ∫ r in (rseq i)..(rseq (i + 1)), thm21SourceIntegrand φ f r =
        ∫ r in rstar..(rseq N), thm21SourceIntegrand φ f r := by
      rw [← hrseq_zero]
      exact intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
        intervalIntegrable_thm21SourceIntegrand_of_Ioc hφ hr₀
          (hr_star.le.trans (hrseq_ge k)) (hrseq_lt k).le hf_meas
          (hf_bdd (rseq (k + 1)) (hr_star.le.trans (hrseq_ge (k + 1))))
    linarith
  have htender : Tendsto rseq atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hsqrt_gt1).atTop_mul_const hrstar_pos
  have hint_Ioi_star : IntegrableOn (thm21SourceIntegrand φ f) (Ioi rstar) volume :=
    integrableOn_Ioi_of_intervalIntegral_le
      ((aestronglyMeasurable_thm21SourceIntegrand hφ hf_meas).mono_measure
        (Measure.restrict_mono (Ioi_subset_Ioi hr_star.le) le_rfl))
      (fun r hr ↦ thm21SourceIntegrand_nonneg hφ f (hrstar_pos.trans hr))
      hrseq_ge hrseq_mono htender
      (fun N ↦ intervalIntegrable_thm21SourceIntegrand_of_Ioc hφ hr₀ hr_star.le
        (hrseq_ge N) hf_meas (hf_bdd (rseq N) (hr_star.le.trans (hrseq_ge N))))
      h_N_bound
  have hint_Ioc_star : IntegrableOn (thm21SourceIntegrand φ f) (Ioc r₀ rstar) volume :=
    integrableOn_thm21SourceIntegrand_Ioc hφ hr₀ hr_star.le hf_meas (hf_bdd rstar hr_star.le)
  have hint_all : IntegrableOn (thm21SourceIntegrand φ f) (Ioi r₀) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi hr_star.le]
    exact hint_Ioc_star.union hint_Ioi_star
  exact ht212 hint_all

end Theorem21

/-! ### 4. Theorem 2.2 (`\label{t2.2}`, `main.tex:619-673, 3194-3426`) -/

section Theorem22

/-- **Theorem 2.2** (`\label{t2.2}`, `main.tex:619-673`): suppose `IsKonkovSystem n Ω φ F r₀ σ f g`
holds, condition `(t2.1.1)` holds
($\int_1^\infty \eta^{-1}(t / \varphi^{-1}(g(t))) \, dt / t < \infty$), condition `(t2.2.1)` holds
($\int_1^\infty dt / \varphi^{-1}(g(t)) < \infty$), and condition `(t2.2.2)` holds
($\int_{r_0}^\infty \min\{\eta(r) / (r \varphi^{-1}(1/f(r))),
1 / \eta^{-1}(\varphi^{-1}(1/f(r)))\} \, dr = \infty$, with integrand `0` where $f(r) = 0$ per
Remark 2). Then any non-negative weak solution $u$ of $\mathcal{L}_\varphi u \ge F(x, u)$ in
$\Omega$ with $u = 0$ on $\partial\Omega$ satisfies $u = 0$ a.e. in $\Omega$. -/
theorem theorem_2_2 {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {φ : ℝ → ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {r₀ σ : ℝ} {f g : ℝ → ℝ} (hsys : IsKonkovSystem n Ω φ F r₀ σ f g)
    (ht211 : IntegrableOn (targetIntegrand21 φ g) (Ioi 1) volume)
    (ht221 : IntegrableOn (targetIntegrand22 φ g) (Ioi 1) volume)
    (ht222 : ¬ IntegrableOn (thm22SourceIntegrand φ f) (Ioi r₀) volume)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsWeakPhiSuperSol Ω φ F u gradU) (hbdry : VanishesOnBoundary Ω u)
    (hu_nn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) :
    u =ᵐ[volume.restrict Ω] 0 := by
  have hsys' := hsys
  obtain ⟨_, hφ, _, _, hr₀, hsphere, hσ, _, _, hf_meas, hf_bdd, _, hg_meas, hg_compact⟩ := hsys
  have hu : MemLploc Ω (⊤ : ENNReal) u := hsol.2.1
  have hle0 : LeOnBoundary Ω u 0 := leOnBoundary_zero_of_vanishesOnBoundary_of_nonneg hbdry hu_nn
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have hsqrt_gt1 : 1 < Real.sqrt σ := one_lt_sqrt_of_one_lt hσ
  have hsqrt_pos : 0 < Real.sqrt σ := zero_lt_one.trans hsqrt_gt1
  by_contra hne0
  have hnot_zero : ¬ ∀ r : ℝ, Real.sqrt σ * r₀ < r → essSupBall Ω u r = 0 :=
    fun h ↦ hne0 (ae_eq_zero_of_essSupBall_eq_zero hu hu_nn h)
  push Not at hnot_zero
  obtain ⟨rstar, hr_star_gt, hMr_star_ne⟩ := hnot_zero
  have hr_star : r₀ < rstar := (lt_mul_of_one_lt_left hr₀ hsqrt_gt1).trans hr_star_gt
  have hr_star_ge : Real.sqrt σ * r₀ ≤ rstar := hr_star_gt.le
  have hrstar_pos : 0 < rstar := hr₀.trans hr_star
  have hne_star : (omegaBall Ω rstar : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
    omegaBall_nonempty_of_gt_r₀ (hsphere r₀ le_rfl) hr_star
  have hMstar_pos : 0 < essSupBall Ω u rstar :=
    lt_of_le_of_ne (essSupBall_nonneg u hne_star) (Ne.symm hMr_star_ne)
  set Mstar := essSupBall Ω u rstar
  have hint_21 : IntegrableOn (targetIntegrand21 φ g) (Ioi Mstar) volume :=
    integrableOn_targetIntegrand21_Ioi hφ hg_meas hg_compact ht211 hMstar_pos
  have hint_22 : IntegrableOn (targetIntegrand22 φ g) (Ioi Mstar) volume :=
    integrableOn_targetIntegrand22_Ioi hφ hg_meas hg_compact ht221 hMstar_pos
  set I_21 := ∫ t in Ioi Mstar, targetIntegrand21 φ g t
  set I_22 := ∫ t in Ioi Mstar, targetIntegrand22 φ g t
  have hI_21_nn : 0 ≤ I_21 := setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    targetIntegrand21_nonneg' hφ (hMstar_pos.trans ht)
  have hI_22_nn : 0 ≤ I_22 :=
    setIntegral_nonneg measurableSet_Ioi fun t _ ↦ targetIntegrand22_nonneg hφ t
  let rseq : ℕ → ℝ := fun i ↦ Real.sqrt σ ^ i * rstar
  let Mseq : ℕ → ℝ := fun i ↦ essSupBall Ω u (rseq i)
  have hrseq_zero : rseq 0 = rstar := by simp [rseq]
  have hrseq_succ : ∀ i : ℕ, rseq (i + 1) = Real.sqrt σ * rseq i := fun i ↦ by
    dsimp [rseq]
    rw [pow_succ']
    ring
  have hrseq_ge : ∀ i : ℕ, rstar ≤ rseq i := fun i ↦ by
    dsimp [rseq]
    exact le_mul_of_one_le_left hrstar_pos.le (one_le_pow₀ hsqrt_gt1.le)
  have hrseq_pos : ∀ i : ℕ, 0 < rseq i := fun i ↦ hrstar_pos.trans_le (hrseq_ge i)
  have hrseq_lt : ∀ i : ℕ, rseq i < rseq (i + 1) := fun i ↦ by
    rw [hrseq_succ i]
    exact lt_mul_of_one_lt_left (hrseq_pos i) hsqrt_gt1
  have hrseq_mono : Monotone rseq := monotone_nat_of_le_succ fun i ↦ (hrseq_lt i).le
  have hMseq_zero : Mseq 0 = Mstar := by dsimp [Mseq]; rw [hrseq_zero]
  have hMseq_ge : ∀ i : ℕ, Mstar ≤ Mseq i := fun i ↦ by
    dsimp only [Mstar, Mseq]
    exact essSupBall_mono hu (hrseq_pos i) (hrseq_ge i) hne_star
  have hMseq_pos : ∀ i : ℕ, 0 < Mseq i := fun i ↦ hMstar_pos.trans_le (hMseq_ge i)
  have hMseq_mono : ∀ i : ℕ, Mseq i ≤ Mseq (i + 1) := fun i ↦
    essSupBall_mono hu (hrseq_pos (i + 1)) (hrseq_lt i).le
      (omegaBall_nonempty_of_gt_r₀ (hsphere r₀ le_rfl) (hr_star.trans_le (hrseq_ge i)))
  obtain ⟨C₆, hC₆, h36⟩ := lemma_3_6 hsys' hsol hle0 hr_star hMstar_pos
  obtain ⟨C₈, hC₈, h38⟩ := lemma_3_8 hsys' hsol hle0 hr_star hr_star_ge hMstar_pos
  set C_min := min C₆ C₈
  have hC_min_pos : 0 < C_min := lt_min hC₆ hC₈
  have h_step_bound : ∀ i : ℕ,
      C_min * ∫ r in (rseq i)..(rseq (i + 1)), thm22SourceIntegrand φ f r ≤
        (∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand22 φ g t) +
          (∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand21 φ g t) := by
    intro i
    have hint_22_i : IntervalIntegrable (thm22SourceIntegrand φ f) volume (rseq i) (rseq (i + 1)) :=
      intervalIntegrable_thm22SourceIntegrand_of_Ioc hφ hr₀
        (hr_star.le.trans (hrseq_ge i)) (hrseq_lt i).le hf_meas
        (hf_bdd (rseq (i + 1)) (hr_star.le.trans (hrseq_ge (i + 1))))
    have hnn_21_i : 0 ≤ ∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand21 φ g t :=
      intervalIntegral.integral_nonneg (hMseq_mono i) fun t ht ↦
        targetIntegrand21_nonneg' hφ ((hMseq_pos i).trans_le ht.1)
    have hnn_22_i : 0 ≤ ∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand22 φ g t :=
      intervalIntegral.integral_nonneg (hMseq_mono i) fun t _ ↦ targetIntegrand22_nonneg hφ t
    rcases le_or_gt (Mseq (i + 1)) (2 * Mseq i) with hslow | hfast
    · have h36_i := h36 (rseq i) (rseq (i + 1)) (hrseq_ge i) (hrseq_lt i) (hrseq_succ i) hslow
      have hint_branch1 :
          IntervalIntegrable (thm22FirstBranch φ f) volume (rseq i) (rseq (i + 1)) := by
        obtain ⟨M₀, hM₀⟩ := hf_bdd (rseq (i + 1)) (hr_star.le.trans (hrseq_ge (i + 1)))
        set M := max M₀ 1
        have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hφM_pos : 0 < phiInv φ (1 / M) := phiInv_pos hφ (one_div_pos.mpr hM_pos)
        set B := etaTransform φ (rseq (i + 1)) / (rseq i * phiInv φ (1 / M))
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hrseq_lt i).le]
        have hdom : IntegrableOn (fun _ : ℝ ↦ B) (Ioc (rseq i) (rseq (i + 1))) volume :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        have hmeas_b1 : AEStronglyMeasurable (thm22FirstBranch φ f)
            (volume.restrict (Ioc (rseq i) (rseq (i + 1)))) := by
          have heq : thm22FirstBranch φ f =
              fun r ↦ etaTransform φ r / (r * phiInv φ (1 / f r)) :=
            funext (thm22FirstBranch_eq_div φ f)
          rw [heq]
          exact (((monotone_etaTransform_of_profile hφ).measurable.aemeasurable).div
            (measurable_id.aemeasurable.mul
              ((monotone_phiInv_of_profile hφ).measurable.comp_aemeasurable
                (aemeasurable_const.div
                  (hf_meas.mono_measure (Measure.restrict_mono
                    ((Ioc_subset_Ioc_left (hr_star.le.trans (hrseq_ge i))).trans
                      Ioc_subset_Ioi_self) le_rfl)).aemeasurable)))).aestronglyMeasurable
        have hae_M : ∀ᵐ r ∂volume.restrict (Ioc (rseq i) (rseq (i + 1))), f r ≤ M :=
          ae_restrict_of_ae_restrict_of_subset
            ((Ioc_subset_Ioc_left (hr_star.le.trans (hrseq_ge i))).trans Ioc_subset_Icc_self)
            (hM₀.mono fun r hr ↦ hr.trans (le_max_left _ _))
        refine hdom.mono' hmeas_b1 ?_
        filter_upwards [hae_M, ae_restrict_mem measurableSet_Ioc] with r hfr hr
        have hr_pos : 0 < r := (hrseq_pos i).trans hr.1
        rw [thm22FirstBranch_eq_div, Real.norm_of_nonneg (div_nonneg
          (etaTransform_pos_of_profile hφ hr_pos).le (mul_nonneg hr_pos.le (phiInv_nonneg hφ _)))]
        rcases le_or_gt (f r) 0 with hfr_le | hfr_pos
        · rw [phiInv_of_nonpos φ (one_div_nonpos.mpr hfr_le), mul_zero, div_zero]
          exact div_nonneg (etaTransform_pos_of_profile hφ (hrseq_pos (i + 1))).le
            (mul_nonneg (hrseq_pos i).le hφM_pos.le)
        · have h1 : 1 / M ≤ 1 / f r := one_div_le_one_div_of_le hfr_pos hfr
          exact div_le_div₀ (etaTransform_pos_of_profile hφ (hrseq_pos (i + 1))).le
            (monotone_etaTransform_of_profile hφ hr.2) (mul_pos (hrseq_pos i) hφM_pos)
            (mul_le_mul hr.1.le (monotone_phiInv_of_profile hφ h1) hφM_pos.le hr_pos.le)
      have hmono_b1 : ∫ r in (rseq i)..(rseq (i + 1)), thm22SourceIntegrand φ f r ≤
          ∫ r in (rseq i)..(rseq (i + 1)), thm22FirstBranch φ f r := by
        refine intervalIntegral.integral_mono_on (hrseq_lt i).le hint_22_i hint_branch1 fun r _ ↦ ?_
        by_cases hfr0 : f r = 0
        · simp [thm22SourceIntegrand_of_eq_zero, thm22FirstBranch_of_eq_zero, hfr0]
        · rw [thm22SourceIntegrand_of_ne_zero φ f hfr0, thm22FirstBranch_of_ne_zero φ f hfr0]
          exact min_le_left _ _
      calc C_min * ∫ r in (rseq i)..(rseq (i + 1)), thm22SourceIntegrand φ f r
          ≤ C₆ * ∫ r in (rseq i)..(rseq (i + 1)), thm22FirstBranch φ f r :=
            mul_le_mul (min_le_left _ _) hmono_b1
              (intervalIntegral.integral_nonneg (hrseq_lt i).le fun r hr ↦
                thm22SourceIntegrand_nonneg hφ f ((hrseq_pos i).trans_le hr.1)) hC₆.le
        _ ≤ ∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand22 φ g t := h36_i
        _ ≤ (∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand22 φ g t) +
              (∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand21 φ g t) :=
            le_add_of_nonneg_right hnn_21_i
    · have h38_i := h38 (rseq i) (rseq (i + 1)) (hrseq_ge i) (hrseq_lt i) (hrseq_succ i) hfast.le
      obtain ⟨hbdd_i, hint_phiSup_i⟩ := phiSupFun_bddAbove_and_intervalIntegrable_on_step
        hsys' hsol hle0 hr_star hr_star_ge hMstar_pos (hrseq_ge i) (hrseq_lt i) (hrseq_succ i)
      have hae_b2 : thm22SourceIntegrand φ f ≤ᵐ[volume.restrict (Ioc (rseq i) (rseq (i + 1)))]
          (fun r ↦ phiSupFun σ φ f r / r) := by
        have h_diff : volume.restrict (Ioc (rseq i) (rseq (i + 1))) =
            volume.restrict (Ioo (rseq i) (rseq (i + 1))) :=
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
        rw [h_diff]
        refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_
        have hr_pos : 0 < r := (hrseq_pos i).trans hr.1
        by_cases hfr0 : f r = 0
        · rw [thm22SourceIntegrand_of_eq_zero φ f hfr0]
          exact div_nonneg (phiSupFun_nonneg hφ hσ f hr_pos) hr_pos.le
        · rw [thm22SourceIntegrand_of_ne_zero φ f hfr0]
          refine (min_le_right _ _).trans ?_
          have hr_in : r ∈ Ioo (r / Real.sqrt σ) (r * Real.sqrt σ) :=
            ⟨div_lt_self hr_pos hsqrt_gt1, lt_mul_of_one_lt_right hr_pos hsqrt_gt1⟩
          have hsup := le_phiSupFun φ f hr_in (hbdd_i r hr)
          have hfr_pos : 0 < f r := lt_of_le_of_ne
            (hsys'.2.2.2.2.2.2.2.2.1 r (hr_star.le.trans ((hrseq_ge i).trans hr.1.le)))
            (Ne.symm hfr0)
          have hη_pos : 0 < etaInv φ (phiInv φ (1 / f r)) :=
            etaInv_pos_of_profile hφ (phiInv_pos hφ (one_div_pos.mpr hfr_pos))
          calc 1 / etaInv φ (phiInv φ (1 / f r))
              = (r / etaInv φ (phiInv φ (1 / f r))) / r := by field_simp [hη_pos.ne', hr_pos.ne']
            _ ≤ phiSupFun σ φ f r / r := div_le_div_of_nonneg_right hsup hr_pos.le
      have hmono_b2 : ∫ r in (rseq i)..(rseq (i + 1)), thm22SourceIntegrand φ f r ≤
          ∫ r in (rseq i)..(rseq (i + 1)), phiSupFun σ φ f r / r := by
        rw [intervalIntegral.integral_of_le (hrseq_lt i).le,
          intervalIntegral.integral_of_le (hrseq_lt i).le]
        exact setIntegral_mono_ae_restrict
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hrseq_lt i).le).mp hint_22_i)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hrseq_lt i).le).mp hint_phiSup_i)
          hae_b2
      calc C_min * ∫ r in (rseq i)..(rseq (i + 1)), thm22SourceIntegrand φ f r
          ≤ C₈ * ∫ r in (rseq i)..(rseq (i + 1)), phiSupFun σ φ f r / r :=
            mul_le_mul (min_le_right _ _) hmono_b2
              (intervalIntegral.integral_nonneg (hrseq_lt i).le fun r hr ↦
                thm22SourceIntegrand_nonneg hφ f ((hrseq_pos i).trans_le hr.1)) hC₈.le
        _ ≤ ∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand21 φ g t := h38_i
        _ ≤ (∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand22 φ g t) +
              (∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand21 φ g t) :=
            le_add_of_nonneg_left hnn_22_i
  set B_total := (I_22 + I_21) / C_min
  have h_N_bound : ∀ N : ℕ, ∫ r in rstar..(rseq N), thm22SourceIntegrand φ f r ≤ B_total := by
    intro N
    have hsum1 : C_min * ∑ i ∈ Finset.range N,
        ∫ r in (rseq i)..(rseq (i + 1)), thm22SourceIntegrand φ f r ≤
        (∑ i ∈ Finset.range N, ∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand22 φ g t) +
          (∑ i ∈ Finset.range N, ∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand21 φ g t) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ h_step_bound i
    have htel_r : ∑ i ∈ Finset.range N,
        ∫ r in (rseq i)..(rseq (i + 1)), thm22SourceIntegrand φ f r =
        ∫ r in rstar..(rseq N), thm22SourceIntegrand φ f r := by
      rw [← hrseq_zero]
      exact intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
        intervalIntegrable_thm22SourceIntegrand_of_Ioc hφ hr₀
          (hr_star.le.trans (hrseq_ge k)) (hrseq_lt k).le hf_meas
          (hf_bdd (rseq (k + 1)) (hr_star.le.trans (hrseq_ge (k + 1))))
    have htel_22 : ∑ i ∈ Finset.range N,
        ∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand22 φ g t =
        ∫ t in Mstar..(Mseq N), targetIntegrand22 φ g t := by
      rw [← hMseq_zero]
      exact intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
        intervalIntegrable_targetIntegrand22_of_compact hφ hg_meas hg_compact
          (hMseq_pos k) (hMseq_mono k)
    have htel_21 : ∑ i ∈ Finset.range N,
        ∫ t in (Mseq i)..(Mseq (i + 1)), targetIntegrand21 φ g t =
        ∫ t in Mstar..(Mseq N), targetIntegrand21 φ g t := by
      rw [← hMseq_zero]
      refine intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ ?_
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hMseq_mono k)]
      exact hint_21.mono_set ((Ioc_subset_Ioc_left (hMseq_ge k)).trans Ioc_subset_Ioi_self)
    have h_Ioi_22 : ∫ t in Mstar..(Mseq N), targetIntegrand22 φ g t ≤ I_22 := by
      rw [intervalIntegral.integral_of_le (hMseq_ge N)]
      exact setIntegral_mono_set hint_22
        ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ targetIntegrand22_nonneg hφ t)
        Ioc_subset_Ioi_self.eventuallySubset
    have h_Ioi_21 : ∫ t in Mstar..(Mseq N), targetIntegrand21 φ g t ≤ I_21 := by
      rw [intervalIntegral.integral_of_le (hMseq_ge N)]
      exact setIntegral_mono_set hint_21
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
          targetIntegrand21_nonneg' hφ (hMstar_pos.trans ht)) Ioc_subset_Ioi_self.eventuallySubset
    rw [htel_r, htel_22, htel_21] at hsum1
    have h1 : C_min * ∫ r in rstar..(rseq N), thm22SourceIntegrand φ f r ≤ I_22 + I_21 := by
      linarith
    exact (le_div_iff₀' hC_min_pos).mpr h1
  have htender : Tendsto rseq atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hsqrt_gt1).atTop_mul_const hrstar_pos
  have hint_Ioi_star : IntegrableOn (thm22SourceIntegrand φ f) (Ioi rstar) volume :=
    integrableOn_Ioi_of_intervalIntegral_le
      ((aestronglyMeasurable_thm22SourceIntegrand hφ hf_meas).mono_measure
        (Measure.restrict_mono (Ioi_subset_Ioi hr_star.le) le_rfl))
      (fun r hr ↦ thm22SourceIntegrand_nonneg hφ f (hrstar_pos.trans hr))
      hrseq_ge hrseq_mono htender
      (fun N ↦ intervalIntegrable_thm22SourceIntegrand_of_Ioc hφ hr₀ hr_star.le
        (hrseq_ge N) hf_meas (hf_bdd (rseq N) (hr_star.le.trans (hrseq_ge N))))
      h_N_bound
  have hint_Ioc_star : IntegrableOn (thm22SourceIntegrand φ f) (Ioc r₀ rstar) volume :=
    integrableOn_thm22SourceIntegrand_Ioc hφ hr₀ hr_star.le hf_meas (hf_bdd rstar hr_star.le)
  have hint_all : IntegrableOn (thm22SourceIntegrand φ f) (Ioi r₀) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi hr_star.le]
    exact hint_Ioc_star.union hint_Ioi_star
  exact ht222 hint_all

end Theorem22

end Papers.arxiv_2212_13493


