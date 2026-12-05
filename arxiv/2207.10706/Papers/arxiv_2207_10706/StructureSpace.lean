module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mateusz Krukowski, "From Schwartz space to Mellin transform", arXiv:2207.10706 (v1),
https://arxiv.org/abs/2207.10706. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Topology.Algebra.Module.Spaces.CharacterSpace
public import Papers.arxiv_2207_10706.Basic
public import Papers.arxiv_2207_10706.MellinConvolution

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.RealVectorSpace
import Papers.arxiv_2207_10706.FrechetSpace
import Papers.arxiv_2207_10706.NotNormableAndDensity

/-!
# Structure Space of the Positive-Real Schwartz Algebra

This module proves the algebraic and topological properties of the multiplicative dilation
operators $D_x$ on $\mathcal{S}(\mathbb{R}_+)$ and establishes the bijective correspondence
between the structure space $\Delta(\mathcal{S}(\mathbb{R}_+), \star)$ (realized as
`WeakDual.characterSpace ℝ SchwartzPos`) and $\mathbb{R}$ via the real-parameter Mellin
transform functionals $m_s(f) = \int_0^\infty x^{s-1} f(x)\,dx$.

## Main declarations

* `Papers.arxiv_2207_10706.dilate_mellinConv_dilate`,
  `Papers.arxiv_2207_10706.dilatePos_mul_dilatePos`: multiplicative convolution identity
  $D_y g \star D_x g = g \star D_{xy} g$ for $x, y > 0$.
* `Papers.arxiv_2207_10706.continuousOn_dilate`,
  `Papers.arxiv_2207_10706.continuous_dilatePos`: continuity of $x \mapsto D_x g$ from
  $(0, \infty)$ into `SchwartzPos`.
* `Papers.arxiv_2207_10706.mellinCharacterFun`,
  `Papers.arxiv_2207_10706.mellinCharacterCLM`,
  `Papers.arxiv_2207_10706.mellinCharacter_mul`,
  `Papers.arxiv_2207_10706.mellinCharacter_ne_zero`,
  `Papers.arxiv_2207_10706.mellinCharacter`: the real-parameter Mellin character
  $m_s \in \Delta(\mathcal{S}(\mathbb{R}_+), \star)$ for each $s \in \mathbb{R}$.
* `Papers.arxiv_2207_10706.exists_unique_mellinCharacter`,
  `Papers.arxiv_2207_10706.structureSpaceToReal`,
  `Papers.arxiv_2207_10706.structureSpaceEquiv`: bijective correspondence
  $\Delta(\mathcal{S}(\mathbb{R}_+), \star) \simeq \mathbb{R}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.10706`, Section 4, lines 660–904):

* Section 4 (`\label{powerproperty}`, lines 671–697):
  `Papers.arxiv_2207_10706.dilate_mellinConv_dilate`,
  `Papers.arxiv_2207_10706.dilatePos_mul_dilatePos`.
* Section 4 (`\label{continuityofDxg}`, lines 699–782):
  `Papers.arxiv_2207_10706.continuousOn_dilate`,
  `Papers.arxiv_2207_10706.continuous_dilatePos`.
* Section 4 (`\label{mellinbijection}`, lines 788–904):
  `Papers.arxiv_2207_10706.mellinCharacterFun`,
  `Papers.arxiv_2207_10706.mellinCharacterCLM`,
  `Papers.arxiv_2207_10706.mellinCharacter_mul`,
  `Papers.arxiv_2207_10706.mellinCharacter_ne_zero`,
  `Papers.arxiv_2207_10706.mellinCharacter`,
  `Papers.arxiv_2207_10706.exists_unique_mellinCharacter`,
  `Papers.arxiv_2207_10706.structureSpaceToReal`,
  `Papers.arxiv_2207_10706.structureSpaceEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_10706

open Filter Set Topology
open scoped ContDiff NNReal Topology

/-! ### Multiplicative convolution identity for dilations -/

/-- Lemma `\label{powerproperty}`: for all `x, y > 0` and `g : SchwartzPos`,
`D_y g ⋆ D_x g = g ⋆ D_{xy} g`. -/
theorem dilate_mellinConv_dilate {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (g : SchwartzPos) :
    dilate y hy g * dilate x hx g = g * dilate (x * y) (mul_pos hx hy) g := by
  ext u hu
  have hu0 : 0 < u := Set.mem_Ioi.mp hu
  rw [mul_apply_of_pos _ _ hu0, mul_apply_of_pos _ _ hu0]
  let φ : ℝ → ℝ := fun v ↦ v⁻¹ * dilate y hy g (u / v) * dilate x hx g v
  have hsub := MeasureTheory.integral_comp_mul_right_Ioi φ 0 (inv_pos.mpr hy)
  rw [zero_mul, smul_eq_mul, inv_inv] at hsub
  have hint : ∫ v : ℝ in Set.Ioi 0, φ v = y⁻¹ * ∫ w : ℝ in Set.Ioi 0, φ (w * y⁻¹) := by
    rw [hsub, ← mul_assoc, inv_mul_cancel₀ hy.ne', one_mul]
  change ∫ v : ℝ in Set.Ioi 0, φ v = _
  rw [hint, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  have hw0 : 0 < w := Set.mem_Ioi.mp hw
  dsimp only [φ]
  rw [dilate_apply, dilate_apply, dilate_apply]
  have h1 : y⁻¹ * (w * y⁻¹)⁻¹ = w⁻¹ := by
    rw [mul_inv, inv_inv, ← mul_assoc, mul_right_comm, inv_mul_cancel₀ hy.ne', one_mul]
  have h2 : u / (w * y⁻¹) / y = u / w := by
    rw [div_div, mul_assoc, inv_mul_cancel₀ hy.ne', mul_one]
  have h3 : (w * y⁻¹) / x = w / (x * y) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_comm x⁻¹ y⁻¹, mul_assoc]
  rw [← mul_assoc, ← mul_assoc, h1, h2, h3]

/-- Subtype-indexed version of `dilate_mellinConv_dilate` on `Set.Ioi (0 : ℝ)`. -/
theorem dilatePos_mul_dilatePos (x y : Set.Ioi (0 : ℝ)) (g : SchwartzPos) :
    dilatePos y g * dilatePos x g = g * dilatePos ⟨x.1 * y.1, mul_pos x.2 y.2⟩ g := by
  simp only [dilatePos_def]
  exact dilate_mellinConv_dilate x.2 y.2 g

/-! ### Continuity of the dilation map `x ↦ D_x g` -/

private theorem iteratedDeriv_eq_zero_of_notMem_Icc {g : SchwartzPos} {a b : ℝ}
    (hsupp : ∀ x, x ∉ Set.Icc a b → g x = 0) (β : ℕ) {v : ℝ} (hv : v ∉ Set.Icc a b) :
    iteratedDeriv β g v = 0 := by
  have hev : g =ᶠ[𝓝 v] (0 : ℝ → ℝ) :=
    Filter.eventuallyEq_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hv) fun w hw ↦ hsupp w hw
  rw [hev.iteratedDeriv_eq β, iteratedDeriv_const_zero]

private theorem uniformContinuous_zpow_mul_iteratedDeriv_of_Icc {g : SchwartzPos} (α : ℤ)
    (β : ℕ) {a b : ℝ} (ha : 0 < a) (hsupp : ∀ x, x ∉ Set.Icc a b → g x = 0) :
    UniformContinuous (fun v : ℝ ↦ if 0 < v then v ^ α * iteratedDeriv β g v else 0) := by
  let F : ℝ → ℝ := fun v ↦ if 0 < v then v ^ α * iteratedDeriv β g v else 0
  have hF_zero : ∀ v, v ∉ Set.Icc a b → F v = 0 := by
    intro v hv
    dsimp only [F]
    split_ifs with hv0
    · rw [iteratedDeriv_eq_zero_of_notMem_Icc hsupp β hv, mul_zero]
    · rfl
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro v
    rcases lt_or_ge 0 v with hv0 | hv0
    · have hcongr : F =ᶠ[𝓝 v] fun t : ℝ ↦ t ^ α * iteratedDeriv β g t := by
        filter_upwards [isOpen_Ioi.mem_nhds hv0] with t ht
        exact ite_eq_left_iff.mpr fun h ↦ absurd ht h
      have hcont : ContinuousAt (fun t : ℝ ↦ t ^ α * iteratedDeriv β g t) v :=
        ((continuousAt_id.zpow₀ α (Or.inl hv0.ne')).mul (g.continuousAt_iteratedDeriv β hv0))
      exact hcont.congr hcongr.symm
    · have hv_lt : v < a := lt_of_le_of_lt hv0 ha
      have hcongr : F =ᶠ[𝓝 v] (0 : ℝ → ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hv_lt] with t ht
        exact hF_zero t fun hmem ↦ not_lt.mpr hmem.1 ht
      exact continuousAt_const.congr hcongr.symm
  have hF_supp : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv ↦ by
      by_contra hmem
      exact hv (hF_zero v hmem)
  exact hF_supp.uniformContinuous_of_continuous hF_cont

private theorem seminorm_dilate_sub_le_of_hasCompactPosSupport {g : SchwartzPos}
    (hg : HasCompactPosSupport g) (α : ℤ) (β : ℕ) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {t : ℝ} (ht : 0 < t), |t - x₀| < δ →
      seminorm α β (dilate t ht g - dilate x₀ hx₀ g) < ε := by
  obtain ⟨a, b, ha, hab, hsupp⟩ := (hasCompactPosSupport_iff_exists_Icc g).mp hg
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let F : ℝ → ℝ := fun v ↦ if 0 < v then v ^ α * iteratedDeriv β g v else 0
  have hunifF : UniformContinuous F :=
    uniformContinuous_zpow_mul_iteratedDeriv_of_Icc α β ha hsupp
  have hx₀_pow : 0 < x₀ ^ (α - (β : ℤ)) := zpow_pos hx₀ _
  let η : ℝ := ε / (3 * x₀ ^ (α - (β : ℤ)))
  have hη : 0 < η := by positivity
  obtain ⟨δF, hδF_pos, hδF⟩ := Metric.uniformContinuous_iff.mp hunifF η hη
  have hy_cont : ContinuousAt (fun y : ℝ ↦ |y ^ ((β : ℤ) - α) - 1| * seminorm α β g) 1 := by
    have h1 : ContinuousAt (fun y : ℝ ↦ y ^ ((β : ℤ) - α)) 1 :=
      continuousAt_id.zpow₀ _ (Or.inl one_ne_zero)
    exact ((h1.sub continuousAt_const).abs).mul continuousAt_const
  obtain ⟨δy, hδy_pos, hδy⟩ := Metric.continuousAt_iff.mp hy_cont η hη
  have hratio_cont : ContinuousAt (fun t : ℝ ↦ x₀ / t) x₀ :=
    continuousAt_const.div continuousAt_id hx₀.ne'
  let δratio : ℝ := min (1 / 2) (min (δF / (3 * b)) δy)
  have hδratio : 0 < δratio := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hratio_cont δratio hδratio
  refine ⟨δ, hδ_pos, fun {t} ht htx₀ ↦ ?_⟩
  have hr := hδ (by simpa [Real.dist_eq] using htx₀)
  rw [Real.dist_eq, div_self hx₀.ne'] at hr
  set y : ℝ := x₀ / t
  have hy_pos : 0 < y := div_pos hx₀ ht
  have hy_half : 1 / 2 ≤ y := by linarith [(abs_lt.mp (lt_of_lt_of_le hr (min_le_left _ _))).1]
  have hy_δF : |y - 1| < δF / (3 * b) :=
    lt_of_lt_of_le hr ((min_le_right _ _).trans (min_le_left _ _))
  have hy_δy : |y - 1| < δy :=
    lt_of_lt_of_le hr ((min_le_right _ _).trans (min_le_right _ _))
  have hy_pow_bound : |y ^ ((β : ℤ) - α) - 1| * seminorm α β g < η := by
    have h := hδy (by simpa [Real.dist_eq] using hy_δy)
    simpa [Real.dist_eq, one_zpow, sub_self, abs_zero, zero_mul] using h
  have hseminorm_le : seminorm α β (dilate t ht g - dilate x₀ hx₀ g) ≤
      x₀ ^ (α - (β : ℤ)) * (|y ^ ((β : ℤ) - α) - 1| * seminorm α β g + η) := by
    rw [seminorm_le_iff]
    intro u hu
    have hu0 : 0 < u := Set.mem_Ioi.mp hu
    let v : ℝ := u / x₀
    have hv0 : 0 < v := div_pos hu0 hx₀
    have huv : u / t = v * y := by
      dsimp only [v, y]
      field_simp [hx₀.ne', ht.ne']
    have hderiv_eq :
        |u ^ α * iteratedDeriv β (dilate t ht g - dilate x₀ hx₀ g) u| =
          x₀ ^ (α - (β : ℤ)) *
            |v ^ α * (y ^ (β : ℤ) * iteratedDeriv β g (v * y) - iteratedDeriv β g v)| := by
      rw [SchwartzPos.iteratedDeriv_sub_apply _ _ β hu, iteratedDeriv_dilate ht g β hu,
        iteratedDeriv_dilate hx₀ g β hu, huv]
      have hu_eq : u = x₀ * v := (mul_div_cancel₀ u hx₀.ne').symm
      have hy_eq : y ^ (β : ℤ) = x₀ ^ (β : ℤ) * t ^ (-(β : ℤ)) := by
        dsimp only [y]
        rw [div_eq_mul_inv, mul_zpow, inv_zpow', zpow_neg]
      have hfactor :
          u ^ α * (t ^ (-(β : ℤ)) * iteratedDeriv β g (v * y) -
            x₀ ^ (-(β : ℤ)) * iteratedDeriv β g v) =
          x₀ ^ (α - (β : ℤ)) *
            (v ^ α * (y ^ (β : ℤ) * iteratedDeriv β g (v * y) - iteratedDeriv β g v)) := by
        rw [hu_eq, mul_zpow, hy_eq, sub_eq_add_neg (α : ℤ) (β : ℤ), zpow_add₀ hx₀.ne']
        have hx0_id : x₀ ^ (-(β : ℤ)) * x₀ ^ (β : ℤ) = 1 := by
          rw [← zpow_add₀ hx₀.ne', neg_add_cancel, zpow_zero]
        calc
          (x₀ ^ α * v ^ α) * (t ^ (-(β : ℤ)) * iteratedDeriv β g (v * y) -
              x₀ ^ (-(β : ℤ)) * iteratedDeriv β g v)
              = (x₀ ^ α * (x₀ ^ (-(β : ℤ)) * x₀ ^ (β : ℤ))) *
                  (v ^ α * (t ^ (-(β : ℤ)) * iteratedDeriv β g (v * y))) -
                (x₀ ^ α * x₀ ^ (-(β : ℤ))) * (v ^ α * iteratedDeriv β g v) := by
                rw [hx0_id, mul_one]; ring
          _ = (x₀ ^ α * x₀ ^ (-(β : ℤ))) *
                (v ^ α * (x₀ ^ (β : ℤ) * t ^ (-(β : ℤ)) * iteratedDeriv β g (v * y) -
                  iteratedDeriv β g v)) := by ring
      rw [hfactor, abs_mul, abs_of_pos hx₀_pow]
    rw [hderiv_eq]
    refine mul_le_mul_of_nonneg_left ?_ hx₀_pow.le
    have hsplit :
        v ^ α * (y ^ (β : ℤ) * iteratedDeriv β g (v * y) - iteratedDeriv β g v) =
          (y ^ ((β : ℤ) - α) - 1) * ((v * y) ^ α * iteratedDeriv β g (v * y)) +
            (F (v * y) - F v) := by
      have hFvy : F (v * y) = (v * y) ^ α * iteratedDeriv β g (v * y) :=
        ite_eq_left_iff.mpr fun h ↦ absurd (mul_pos hv0 hy_pos) h
      have hFv : F v = v ^ α * iteratedDeriv β g v :=
        ite_eq_left_iff.mpr fun h ↦ absurd hv0 h
      rw [hFvy, hFv, mul_zpow]
      have hyexp : y ^ ((β : ℤ) - α) * y ^ α = y ^ (β : ℤ) := by
        rw [← zpow_add₀ hy_pos.ne', sub_add_cancel]
      calc
        v ^ α * (y ^ (β : ℤ) * iteratedDeriv β g (v * y) - iteratedDeriv β g v)
            = v ^ α * ((y ^ ((β : ℤ) - α) * y ^ α) * iteratedDeriv β g (v * y) -
                iteratedDeriv β g v) := by rw [hyexp]
        _ = (y ^ ((β : ℤ) - α) - 1) * ((v ^ α * y ^ α) * iteratedDeriv β g (v * y)) +
              ((v ^ α * y ^ α) * iteratedDeriv β g (v * y) - v ^ α * iteratedDeriv β g v) := by
              ring
    rw [hsplit]
    have hterm1 :
        |(y ^ ((β : ℤ) - α) - 1) * ((v * y) ^ α * iteratedDeriv β g (v * y))| ≤
          |y ^ ((β : ℤ) - α) - 1| * seminorm α β g := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (le_seminorm α β g (mul_pos hv0 hy_pos)) (abs_nonneg _)
    have hterm2 : |F (v * y) - F v| ≤ η := by
      by_cases hv_le : v ≤ 2 * b
      · have hdist : dist (v * y) v < δF := by
          rw [Real.dist_eq, show v * y - v = v * (y - 1) by ring, abs_mul, abs_of_pos hv0]
          calc
            v * |y - 1| ≤ (2 * b) * (δF / (3 * b)) :=
              mul_le_mul hv_le hy_δF.le (abs_nonneg _) (by positivity)
            _ = (2 / 3) * δF := by field_simp [hb.ne']
            _ < δF := by linarith
        exact (by simpa [Real.dist_eq] using hδF hdist : |F (v * y) - F v| < η).le
      · push Not at hv_le
        have hv_not : v ∉ Set.Icc a b := fun hmem ↦ by linarith [hmem.2]
        have hvy_gt : b < v * y := by nlinarith
        have hvy_not : v * y ∉ Set.Icc a b := fun hmem ↦ by linarith [hmem.2]
        have hFv0 : F v = 0 := by
          dsimp only [F]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv0 h),
            iteratedDeriv_eq_zero_of_notMem_Icc hsupp β hv_not, mul_zero]
        have hFvy0 : F (v * y) = 0 := by
          dsimp only [F]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (mul_pos hv0 hy_pos) h),
            iteratedDeriv_eq_zero_of_notMem_Icc hsupp β hvy_not, mul_zero]
        rw [hFvy0, hFv0, sub_zero, abs_zero]
        exact hη.le
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  calc
    seminorm α β (dilate t ht g - dilate x₀ hx₀ g)
        ≤ x₀ ^ (α - (β : ℤ)) * (|y ^ ((β : ℤ) - α) - 1| * seminorm α β g + η) := hseminorm_le
    _ ≤ x₀ ^ (α - (β : ℤ)) * (η + η) := by gcongr
    _ = (2 / 3) * ε := by
        dsimp only [η]
        field_simp [hx₀_pow.ne']
        ring
    _ < ε := by linarith

/-- Lemma `\label{continuityofDxg}`: the dilation map `x ↦ D_x g` is continuous on `(0, ∞)`
into `SchwartzPos` for every `g : SchwartzPos`. -/
theorem continuousOn_dilate (g : SchwartzPos) :
    ContinuousOn (fun x : ℝ ↦ if hx : 0 < x then dilate x hx g else 0) (Set.Ioi 0) := by
  intro x₀ hx₀
  have hx₀_pos : 0 < x₀ := Set.mem_Ioi.mp hx₀
  have hval₀ : (if hx : 0 < x₀ then dilate x₀ hx g else 0) = dilate x₀ hx₀_pos g := by
    split_ifs
    rfl
  rw [ContinuousWithinAt, hval₀, tendsto_iff_forall_seminorm_tendsto]
  intro α β
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hx₀_pow : 0 < x₀ ^ (α - (β : ℤ)) := zpow_pos hx₀_pos _
  let η : ℝ := ε / (4 * x₀ ^ (α - (β : ℤ)) + 2)
  have hη : 0 < η := by positivity
  have hopen_ball : IsOpen {h : SchwartzPos | seminorm α β (g - h) < η} := by
    have h1 : Continuous (fun h : SchwartzPos ↦ schwartzSeminormFamily (α, β) (g - h)) :=
      (withSeminorms_schwartzSeminormFamily.continuous_seminorm (α, β)).comp
        (continuous_const.sub continuous_id)
    have hcont_s : Continuous (fun h : SchwartzPos ↦ seminorm α β (g - h)) := by
      simpa only [schwartzSeminormFamily_apply] using h1
    exact isOpen_lt hcont_s continuous_const
  obtain ⟨h, hh_close, hh_supp⟩ :=
    dense_hasCompactPosSupport.inter_open_nonempty _ hopen_ball ⟨g, by simpa using hη⟩
  have hpow_cont : ContinuousAt (fun t : ℝ ↦ t ^ (α - (β : ℤ))) x₀ :=
    continuousAt_id.zpow₀ _ (Or.inl hx₀_pos.ne')
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hpow_cont 1 zero_lt_one
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    seminorm_dilate_sub_le_of_hasCompactPosSupport hh_supp α β hx₀_pos (half_pos hε)
  have hmin_pos : 0 < min δ₁ δ₂ := lt_min hδ₁_pos hδ₂_pos
  have hIoo : Set.Ioo (x₀ - min δ₁ δ₂) (x₀ + min δ₁ δ₂) ∈ 𝓝 x₀ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hnhds : Set.Ioi (0 : ℝ) ∩ Set.Ioo (x₀ - min δ₁ δ₂) (x₀ + min δ₁ δ₂) ∈ 𝓝[Set.Ioi 0] x₀ :=
    inter_mem_nhdsWithin (Set.Ioi 0) hIoo
  filter_upwards [hnhds] with t ht
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht.1
  have htx₀ : |t - x₀| < min δ₁ δ₂ := abs_lt.mpr ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩
  have hval_t : (if hx : 0 < t then dilate t hx g else 0) = dilate t ht_pos g := by
    split_ifs
    rfl
  rw [hval_t, Real.dist_eq, sub_zero, abs_of_nonneg (seminorm_nonneg α β _)]
  have hdecomp : dilate t ht_pos g - dilate x₀ hx₀_pos g =
      dilate t ht_pos (g - h) + (dilate t ht_pos h - dilate x₀ hx₀_pos h) -
        dilate x₀ hx₀_pos (g - h) := by
    rw [dilate_sub, dilate_sub]
    abel
  have htri :
      seminorm α β (dilate t ht_pos g - dilate x₀ hx₀_pos g) ≤
        seminorm α β (dilate t ht_pos (g - h)) +
          seminorm α β (dilate t ht_pos h - dilate x₀ hx₀_pos h) +
          seminorm α β (dilate x₀ hx₀_pos (g - h)) := by
    rw [hdecomp]
    exact (map_sub_le_add (seminorm α β) _ _).trans
      (add_le_add_left (map_add_le_add (seminorm α β) _ _) _)
  rw [seminorm_dilate α β ht_pos (g - h), seminorm_dilate α β hx₀_pos (g - h)] at htri
  have ht_pow_le : t ^ (α - (β : ℤ)) ≤ x₀ ^ (α - (β : ℤ)) + 1 := by
    have h := hδ₁ (by simpa [Real.dist_eq] using lt_of_lt_of_le htx₀ (min_le_left _ _))
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  have hstep1 : t ^ (α - (β : ℤ)) * seminorm α β (g - h) ≤ (x₀ ^ (α - (β : ℤ)) + 1) * η :=
    mul_le_mul ht_pow_le hh_close.le (seminorm_nonneg _ _ _) (by positivity)
  have hstep2 : seminorm α β (dilate t ht_pos h - dilate x₀ hx₀_pos h) < ε / 2 :=
    hδ₂ ht_pos (lt_of_lt_of_le htx₀ (min_le_right _ _))
  have hstep3 : x₀ ^ (α - (β : ℤ)) * seminorm α β (g - h) ≤ x₀ ^ (α - (β : ℤ)) * η :=
    mul_le_mul_of_nonneg_left hh_close.le hx₀_pow.le
  have hsum_η : (2 * x₀ ^ (α - (β : ℤ)) + 1) * η = ε / 2 := by
    dsimp only [η]
    have hden : (4 * x₀ ^ (α - (β : ℤ)) + 2 : ℝ) ≠ 0 := by positivity
    field_simp [hden]
    ring
  linarith

/-- Continuity of `dilatePos · g : Set.Ioi (0 : ℝ) → SchwartzPos` for every `g : SchwartzPos`. -/
theorem continuous_dilatePos (g : SchwartzPos) :
    Continuous (fun x : Set.Ioi (0 : ℝ) ↦ dilatePos x g) := by
  have heq : (fun x : Set.Ioi (0 : ℝ) ↦ dilatePos x g) =
      (Set.Ioi (0 : ℝ)).domRestrict (fun x : ℝ ↦ if hx : 0 < x then dilate x hx g else 0) := by
    ext x u
    have hx : 0 < (x : ℝ) := x.2
    simp only [Set.domRestrict_apply, dilatePos_apply]
    rw [dite_eq_left hx, dilate_apply]
  rw [heq]
  exact continuousOn_iff_continuous_domRestrict.mp (continuousOn_dilate g)

/-! ### Real-parameter Mellin characters -/

/-- Pointwise evaluation of the Mellin character `m_s(f) = ∫_0^∞ x^{s-1} f(x) dx`. -/
noncomputable def mellinCharacterFun (s : ℝ) (f : SchwartzPos) : ℝ :=
  ∫ x : ℝ in Set.Ioi 0, x ^ (s - 1) * f x

/-- Unfolding formula for `Papers.arxiv_2207_10706.mellinCharacterFun`. -/
theorem mellinCharacterFun_def (s : ℝ) (f : SchwartzPos) :
    mellinCharacterFun s f = ∫ x : ℝ in Set.Ioi 0, x ^ (s - 1) * f x := by rfl

/-- Evaluation of `mellinCharacterFun` on `0 : SchwartzPos`. -/
@[simp]
theorem mellinCharacterFun_zero (s : ℝ) : mellinCharacterFun s 0 = 0 := by
  simp [mellinCharacterFun_def]

/-- Additivity of `mellinCharacterFun s`. -/
theorem mellinCharacterFun_add (s : ℝ) (f g : SchwartzPos) :
    mellinCharacterFun s (f + g) = mellinCharacterFun s f + mellinCharacterFun s g := by
  simp only [mellinCharacterFun_def, SchwartzPos.add_apply, mul_add]
  have hf := f.integrableOn_rpow_mul_iteratedDeriv (s - 1) 0
  have hg := g.integrableOn_rpow_mul_iteratedDeriv (s - 1) 0
  simp only [iteratedDeriv_zero] at hf hg
  exact MeasureTheory.integral_add hf hg

/-- Real scalar homogeneity of `mellinCharacterFun s`. -/
theorem mellinCharacterFun_smul (s c : ℝ) (f : SchwartzPos) :
    mellinCharacterFun s (c • f) = c * mellinCharacterFun s f := by
  simp only [mellinCharacterFun_def, SchwartzPos.smul_apply]
  rw [← MeasureTheory.integral_const_mul]
  congr 1 with x
  ring

private theorem abs_mellinCharacterFun_le (s : ℝ) (f : SchwartzPos) :
    |mellinCharacterFun s f| ≤ seminorm ⌊s - 1⌋ 0 f + seminorm (⌈s - 1⌉ + 2) 0 f := by
  rw [mellinCharacterFun_def]
  have hint := f.integrableOn_rpow_mul_iteratedDeriv (s - 1) 0
  simp only [iteratedDeriv_zero] at hint
  have hsplit :
      (∫ x : ℝ in Set.Ioi 0, x ^ (s - 1) * f x) =
        (∫ x : ℝ in Set.Ioc 0 1, x ^ (s - 1) * f x) +
          (∫ x : ℝ in Set.Ioi 1, x ^ (s - 1) * f x) := by
    rw [← MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self)
      (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
      Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [hsplit]
  have hIoc : ‖∫ x : ℝ in Set.Ioc 0 1, x ^ (s - 1) * f x‖ ≤ seminorm ⌊s - 1⌋ 0 f := by
    refine (MeasureTheory.norm_integral_le_of_norm_le_const (C := seminorm ⌊s - 1⌋ 0 f) ?_).trans ?_
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx.1 _)]
      have hle : x ^ (s - 1) ≤ x ^ (⌊s - 1⌋ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (Int.floor_le _)
      rw [Real.rpow_intCast] at hle
      have hsem := le_seminorm ⌊s - 1⌋ 0 f hx.1
      rw [iteratedDeriv_zero, abs_mul, abs_of_pos (zpow_pos hx.1 _)] at hsem
      exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans hsem
    · simp
  have hIoi : ‖∫ x : ℝ in Set.Ioi 1, x ^ (s - 1) * f x‖ ≤ seminorm (⌈s - 1⌉ + 2) 0 f := by
    have hdom_int : MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ seminorm (⌈s - 1⌉ + 2) 0 f * x ^ (-2 : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine (MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hdom_int ?_).trans ?_
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 < x := Set.mem_Ioi.mp hx
      have hx0 : 0 < x := zero_lt_one.trans hx1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
      have hle : x ^ (s - 1) ≤ x ^ (⌈s - 1⌉ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1.le (Int.le_ceil _)
      rw [Real.rpow_intCast] at hle
      have hsem := le_seminorm (⌈s - 1⌉ + 2) 0 f hx0
      rw [iteratedDeriv_zero, abs_mul, abs_of_pos (zpow_pos hx0 _), zpow_add₀ hx0.ne'] at hsem
      have hmul := mul_le_mul_of_nonneg_right hsem (zpow_pos hx0 (-2)).le
      have hcancel : (x ^ ⌈s - 1⌉ * x ^ (2 : ℤ)) * |f x| * x ^ (-2 : ℤ) =
          x ^ ⌈s - 1⌉ * |f x| := by
        calc (x ^ ⌈s - 1⌉ * x ^ (2 : ℤ)) * |f x| * x ^ (-2 : ℤ) =
              (x ^ ⌈s - 1⌉ * |f x|) * (x ^ (2 : ℤ) * x ^ (-2 : ℤ)) := by ring
          _ = x ^ ⌈s - 1⌉ * |f x| := by rw [← zpow_add₀ hx0.ne', add_neg_cancel, zpow_zero, mul_one]
      rw [hcancel] at hmul
      have hrpow2 : x ^ (-2 : ℤ) = x ^ (-2 : ℝ) := by norm_cast
      rw [hrpow2] at hmul
      exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans hmul
    · rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
      norm_num
  rw [← Real.norm_eq_abs]
  exact (norm_add_le _ _).trans (add_le_add hIoc hIoi)

/-- The continuous linear functional `m_s : SchwartzPos →L[ℝ] ℝ` given by the Mellin transform
at exponent `s : ℝ`. -/
noncomputable def mellinCharacterCLM (s : ℝ) : SchwartzPos →L[ℝ] ℝ :=
  let L : SchwartzPos →ₗ[ℝ] ℝ :=
    { toFun := mellinCharacterFun s
      map_add' := mellinCharacterFun_add s
      map_smul' := fun c f ↦ by simp [mellinCharacterFun_smul] }
  { toLinearMap := L
    cont := WithSeminorms.continuous_normedSpace_rng ℝ withSeminorms_schwartzSeminormFamily L
      ⟨{(⌊s - 1⌋, 0), (⌈s - 1⌉ + 2, 0)}, 2, fun f ↦ by
        change |mellinCharacterFun s f| ≤ _
        have h1 : seminorm ⌊s - 1⌋ 0 f ≤ (({(⌊s - 1⌋, 0), (⌈s - 1⌉ + 2, 0)} :
            Finset (ℤ × ℕ)).sup schwartzSeminormFamily) f := by
          simpa only [schwartzSeminormFamily_apply] using Seminorm.le_def.1
            (Finset.le_sup (f := schwartzSeminormFamily) (by simp) :
              schwartzSeminormFamily (⌊s - 1⌋, 0) ≤ _) f
        have h2 : seminorm (⌈s - 1⌉ + 2) 0 f ≤ (({(⌊s - 1⌋, 0), (⌈s - 1⌉ + 2, 0)} :
            Finset (ℤ × ℕ)).sup schwartzSeminormFamily) f := by
          simpa only [schwartzSeminormFamily_apply] using Seminorm.le_def.1
            (Finset.le_sup (f := schwartzSeminormFamily) (by simp) :
              schwartzSeminormFamily (⌈s - 1⌉ + 2, 0) ≤ _) f
        have hsmul : ((2 : NNReal) • (({(⌊s - 1⌋, 0), (⌈s - 1⌉ + 2, 0)} :
            Finset (ℤ × ℕ)).sup schwartzSeminormFamily)) f =
            2 * (({(⌊s - 1⌋, 0), (⌈s - 1⌉ + 2, 0)} : Finset (ℤ × ℕ)).sup
              schwartzSeminormFamily) f := by simp [NNReal.smul_def, smul_eq_mul]
        rw [hsmul]
        linarith [abs_mellinCharacterFun_le s f]⟩ }

/-- Evaluation of `mellinCharacterCLM s` agrees with `mellinCharacterFun s`. -/
@[simp]
theorem mellinCharacterCLM_apply (s : ℝ) (f : SchwartzPos) :
    mellinCharacterCLM s f = mellinCharacterFun s f := by rfl

private theorem integrableOn_rpow_mul_abs_div (f : SchwartzPos) (s y : ℝ) (hy : 0 < y) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * |f (x / y)|) (Set.Ioi 0) := by
  have h1 := ((dilate y hy f).integrableOn_rpow_mul_iteratedDeriv (s - 1) 0).norm
  refine h1.congr ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs, abs_mul, iteratedDeriv_zero, dilate_apply,
    abs_of_pos (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hx) _)]

private theorem integral_Ioi_rpow_mul_div (φ : ℝ → ℝ) (s y : ℝ) (hy : 0 < y) :
    (∫ x : ℝ in Set.Ioi 0, x ^ (s - 1) * φ (x / y)) =
      y ^ s * ∫ z : ℝ in Set.Ioi 0, z ^ (s - 1) * φ z := by
  have hsub := MeasureTheory.integral_comp_mul_right_Ioi
    (fun x : ℝ ↦ x ^ (s - 1) * φ (x / y)) 0 hy
  rw [zero_mul, smul_eq_mul] at hsub
  have h1 : (∫ x : ℝ in Set.Ioi 0, x ^ (s - 1) * φ (x / y)) =
      y * ∫ z : ℝ in Set.Ioi 0, (z * y) ^ (s - 1) * φ ((z * y) / y) := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hy.ne', one_mul]
  rw [h1, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
  have hz0 : 0 < z := Set.mem_Ioi.mp hz
  rw [mul_div_cancel_right₀ z hy.ne', Real.mul_rpow hz0.le hy.le]
  have hyexp : y * y ^ (s - 1) = y ^ s := by
    conv_lhs => lhs; rw [← Real.rpow_one y]
    rw [← Real.rpow_add hy 1 (s - 1), add_sub_cancel]
  rw [show y * (z ^ (s - 1) * y ^ (s - 1) * φ z) =
      (y * y ^ (s - 1)) * (z ^ (s - 1) * φ z) by ring, hyexp]

/-- Multiplicativity of `mellinCharacterFun s` with respect to Mellin convolution. -/
theorem mellinCharacter_mul (s : ℝ) (f g : SchwartzPos) :
    mellinCharacterFun s (f * g) = mellinCharacterFun s f * mellinCharacterFun s g := by
  let μ₀ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi 0)
  let F : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ (s - 1) * (p.2⁻¹ * f (p.1 / p.2) * g p.2)
  have hF_meas : MeasureTheory.AEStronglyMeasurable F (μ₀.prod μ₀) := by
    rw [MeasureTheory.Measure.prod_restrict]
    have hcont : ContinuousOn F (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
      have hp1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (s - 1))
          (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
        continuousOn_fst.rpow_const fun _ hp ↦ Or.inl (Set.mem_Ioi.mp hp.1).ne'
      have hp2 : ContinuousOn (fun p : ℝ × ℝ ↦ p.2⁻¹) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
        continuousOn_snd.inv₀ fun _ hp ↦ (Set.mem_Ioi.mp hp.2).ne'
      have hf1 : ContinuousOn (fun p : ℝ × ℝ ↦ f (p.1 / p.2))
          (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
        f.continuousOn.comp
          (continuousOn_fst.div continuousOn_snd fun _ hp ↦ (Set.mem_Ioi.mp hp.2).ne')
          fun _ hp ↦ div_pos hp.1 hp.2
      have hg1 : ContinuousOn (fun p : ℝ × ℝ ↦ g p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
        g.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2
      exact hp1.mul ((hp2.mul hf1).mul hg1)
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  have hg_abs : MeasureTheory.Integrable (fun y : ℝ ↦ y ^ (s - 1) * |g y|) μ₀ := by
    have h0 := (g.integrableOn_rpow_mul_iteratedDeriv (s - 1) 0).norm
    refine h0.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_mul, iteratedDeriv_zero,
      abs_of_pos (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hy) _)]
  have hF_int : MeasureTheory.Integrable F (μ₀.prod μ₀) := by
    rw [MeasureTheory.integrable_prod_iff' hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := Set.mem_Ioi.mp hy
      have h1 := ((integrableOn_rpow_mul_abs_div f s y hy0).const_mul (y⁻¹ * |g y|))
      refine h1.mono' ?_ ?_
      · have hFx_cont : ContinuousOn (fun x : ℝ ↦ F (x, y)) (Set.Ioi 0) := by
          dsimp only [F]
          exact (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne').mul
            ((continuousOn_const.mul (f.continuousOn.comp
              (continuousOn_id.div_const y) fun _ hx ↦ div_pos hx hy0)).mul continuousOn_const)
        exact hFx_cont.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := Set.mem_Ioi.mp hx
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hx0 _), abs_of_pos (inv_pos.mpr hy0)]
        ring_nf
        exact le_rfl
    · have hint_y : MeasureTheory.Integrable
          (fun y : ℝ ↦ (∫ z : ℝ in Set.Ioi 0, z ^ (s - 1) * |f z|) * (y ^ (s - 1) * |g y|)) μ₀ :=
        hg_abs.const_mul _
      refine hint_y.congr ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := Set.mem_Ioi.mp hy
      have hnorm_eq :
          (∫ x in Set.Ioi (0 : ℝ), ‖F (x, y)‖) =
            (y⁻¹ * |g y|) * ∫ x : ℝ in Set.Ioi 0, x ^ (s - 1) * |f (x / y)| := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        have hx0 : 0 < x := Set.mem_Ioi.mp hx
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hx0 _), abs_of_pos (inv_pos.mpr hy0)]
        ring
      have hyexp2 : y⁻¹ * y ^ s = y ^ (s - 1) := by
        rw [← Real.rpow_neg_one y, ← Real.rpow_add hy0 (-1) s, neg_add_eq_sub]
      rw [hnorm_eq, integral_Ioi_rpow_mul_div (fun z ↦ |f z|) s y hy0, ← hyexp2]
      ring
  rw [mellinCharacterFun_def, mellinCharacterFun_def, mellinCharacterFun_def]
  have hlhs :
      (∫ x : ℝ in Set.Ioi 0, x ^ (s - 1) * (f * g) x) =
        ∫ x : ℝ in Set.Ioi 0, ∫ y : ℝ in Set.Ioi 0, F (x, y) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    rw [mul_apply_of_pos f g hx0, ← MeasureTheory.integral_const_mul]
  rw [hlhs, MeasureTheory.integral_integral_swap hF_int]
  have hrhs :
      (∫ y : ℝ in Set.Ioi 0, ∫ x : ℝ in Set.Ioi 0, F (x, y)) =
        ∫ y : ℝ in Set.Ioi 0, (∫ z : ℝ in Set.Ioi 0, z ^ (s - 1) * f z) * (y ^ (s - 1) * g y) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    have hinner :
        (∫ x : ℝ in Set.Ioi 0, F (x, y)) =
          (y⁻¹ * g y) * ∫ x : ℝ in Set.Ioi 0, x ^ (s - 1) * f (x / y) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp only [F]
      ring
    have hyexp2 : y⁻¹ * y ^ s = y ^ (s - 1) := by
      rw [← Real.rpow_neg_one y, ← Real.rpow_add hy0 (-1) s, neg_add_eq_sub]
    rw [hinner, integral_Ioi_rpow_mul_div f s y hy0, ← hyexp2]
    ring
  rw [hrhs, MeasureTheory.integral_const_mul]

private theorem setIntegral_Ioi_pos_of_Ioc {φ : ℝ → ℝ}
    (hint : MeasureTheory.IntegrableOn φ (Set.Ioi 0))
    (hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ φ x)
    (hcont : ContinuousOn φ (Set.Icc (3 / 2) (5 / 2)))
    (hpos : ∀ x ∈ Set.Icc (3 / 2 : ℝ) (5 / 2), 0 < φ x) :
    0 < ∫ x : ℝ in Set.Ioi 0, φ x := by
  have hsub : Set.Ioc (3 / 2 : ℝ) (5 / 2) ⊆ Set.Ioi 0 := fun x hx ↦ by
    rcases hx with ⟨hlo, _⟩
    exact lt_trans (by norm_num) hlo
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨2, by norm_num, by norm_num⟩ hcont
  have hc_pos : 0 < φ x₀ := hpos x₀ hx₀_mem
  have hmono_set :
      (∫ x : ℝ in Set.Ioc (3 / 2) (5 / 2), φ x) ≤ ∫ x : ℝ in Set.Ioi 0, φ x := by
    refine MeasureTheory.setIntegral_mono_set hint ?_ hsub.eventuallySubset
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    exact hnonneg x hx
  have hconst_le :
      (∫ _x : ℝ in Set.Ioc (3 / 2 : ℝ) (5 / 2), φ x₀) ≤
        ∫ x : ℝ in Set.Ioc (3 / 2 : ℝ) (5 / 2), φ x := by
    refine MeasureTheory.setIntegral_mono_on
      (MeasureTheory.integrableOn_const (by simp))
      (hint.mono_set hsub) measurableSet_Ioc fun x hx ↦ by
        rcases hx with ⟨hlo, hhi⟩
        exact hx₀_min ⟨hlo.le, hhi⟩
  rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hconst_le
  have hvol : MeasureTheory.volume.real (Set.Ioc (3 / 2 : ℝ) (5 / 2)) = 1 := by simp; norm_num
  rw [hvol, one_mul] at hconst_le
  linarith

/-- Every Mellin character `m_s` is nonzero, witnessed by `smoothBumpOneThree`. -/
theorem mellinCharacterFun_smoothBumpOneThree_pos (s : ℝ) :
    0 < mellinCharacterFun s smoothBumpOneThree := by
  rw [mellinCharacterFun_def]
  have hint := smoothBumpOneThree.integrableOn_rpow_mul_iteratedDeriv (s - 1) 0
  simp only [iteratedDeriv_zero] at hint
  refine setIntegral_Ioi_pos_of_Ioc hint
    (fun x hx ↦ mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hx).le _)
      (smoothBumpOneThree_nonneg x))
    (((continuousOn_id.rpow_const fun x hx ↦
        Or.inl (by rcases hx with ⟨hlo, _⟩; exact (lt_of_lt_of_le (by norm_num) hlo).ne')).mul
      (smoothBumpOneThree.continuousOn.mono fun x hx ↦ by
        rcases hx with ⟨hlo, _⟩; exact lt_of_lt_of_le (by norm_num) hlo)))
    (fun x hx ↦ by
      rcases hx with ⟨hlo, hhi⟩
      exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
        (smoothBumpOneThree_pos ⟨by linarith, by linarith⟩))

/-- Every Mellin character `m_s` is nonzero in `WeakDual ℝ SchwartzPos`. -/
theorem mellinCharacter_ne_zero (s : ℝ) :
    (StrongDual.toWeakDual (mellinCharacterCLM s) : WeakDual ℝ SchwartzPos) ≠ 0 := by
  intro h0
  have heval := DFunLike.congr_fun h0 smoothBumpOneThree
  rw [StrongDual.toWeakDual_apply, mellinCharacterCLM_apply] at heval
  have hzero : ((0 : WeakDual ℝ SchwartzPos) : SchwartzPos → ℝ) smoothBumpOneThree = 0 := rfl
  rw [hzero] at heval
  linarith [mellinCharacterFun_smoothBumpOneThree_pos s]

/-- The Mellin character `m_s` as an element of the structure space
`WeakDual.characterSpace ℝ SchwartzPos`. -/
noncomputable def mellinCharacter (s : ℝ) : WeakDual.characterSpace ℝ SchwartzPos :=
  ⟨StrongDual.toWeakDual (mellinCharacterCLM s), mellinCharacter_ne_zero s, fun f g ↦ by
    simpa only [StrongDual.toWeakDual_apply, mellinCharacterCLM_apply] using
      mellinCharacter_mul s f g⟩

/-- Evaluation of `mellinCharacter s` at `f : SchwartzPos` equals `mellinCharacterFun s f`. -/
@[simp]
theorem mellinCharacter_apply (s : ℝ) (f : SchwartzPos) :
    mellinCharacter s f = mellinCharacterFun s f := mellinCharacterCLM_apply s f

/-! ### Cauchy functional equation on `(0, ∞)` and Riemann-sum representation -/

private theorem exists_rpow_of_continuous_mul_Ioi {φ : ℝ → ℝ} (hφ1 : φ 1 = 1)
    (hφ_cont : ContinuousOn φ (Set.Ioi 0))
    (hφ_mul : ∀ {x y : ℝ}, 0 < x → 0 < y → φ (y * x) = φ y * φ x) :
    ∃ s : ℝ, ∀ {x : ℝ}, 0 < x → φ x = x ^ s := by
  have hφ_pos : ∀ {x : ℝ}, 0 < x → 0 < φ x := by
    intro x hx
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hnonneg : 0 ≤ φ x := by
      have hmul := hφ_mul hsq_pos hsq_pos
      rw [Real.mul_self_sqrt hx.le, ← sq] at hmul
      rw [hmul]
      exact sq_nonneg _
    have hne : φ x ≠ 0 := by
      intro h0
      have h1 := hφ_mul hx (inv_pos.mpr hx)
      rw [inv_mul_cancel₀ hx.ne', hφ1, h0, mul_zero] at h1
      exact one_ne_zero h1
    exact lt_of_le_of_ne hnonneg hne.symm
  let ψAdd : ℝ →+ ℝ :=
    { toFun := fun t ↦ Real.log (φ (Real.exp t))
      map_zero' := by simp [hφ1]
      map_add' := fun t₁ t₂ ↦ by
        rw [Real.exp_add, hφ_mul (Real.exp_pos t₂) (Real.exp_pos t₁),
          Real.log_mul (hφ_pos (Real.exp_pos t₁)).ne' (hφ_pos (Real.exp_pos t₂)).ne'] }
  have hψ_cont : Continuous ψAdd := by
    have hcomp : ContinuousOn φ (Real.exp '' Set.univ) :=
      hφ_cont.mono fun _ ⟨t, _, ht⟩ ↦ ht ▸ Real.exp_pos t
    exact (hcomp.comp_continuous Real.continuous_exp fun t ↦ Set.mem_image_of_mem _ trivial).log
      fun t ↦ (hφ_pos (Real.exp_pos t)).ne'
  let ψLin : ℝ →L[ℝ] ℝ := ψAdd.toRealLinearMap hψ_cont
  refine ⟨ψLin 1, fun {x} hx ↦ ?_⟩
  have hlog : Real.log (φ x) = ψLin 1 * Real.log x := by
    have h1 : ψLin (Real.log x) = ψLin ((Real.log x) • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
    rw [map_smul, smul_eq_mul, mul_comm] at h1
    have h2 : ψLin (Real.log x) = Real.log (φ x) := by
      change Real.log (φ (Real.exp (Real.log x))) = Real.log (φ x)
      rw [Real.exp_log hx]
    exact h2.symm.trans h1
  rw [← Real.exp_log (hφ_pos hx), hlog, Real.rpow_def_of_pos hx, mul_comm]

private noncomputable def partitionPt (a b : ℝ) (N k : ℕ) : ℝ :=
  a + (k : ℝ) * ((b - a) / (N : ℝ))

private noncomputable def partitionMid (a b : ℝ) (N k : ℕ) : ℝ :=
  a + ((k : ℝ) + 1 / 2) * ((b - a) / (N : ℝ))

private theorem partitionPt_zero (a b : ℝ) (N : ℕ) : partitionPt a b N 0 = a := by
  simp [partitionPt]

private theorem partitionPt_self (a b : ℝ) {N : ℕ} (hN : 0 < N) : partitionPt a b N N = b := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  dsimp only [partitionPt]
  rw [mul_div_cancel₀ _ hN0, add_sub_cancel]

private theorem partitionPt_mem_Icc {a b : ℝ} (hab : a ≤ b) {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    partitionPt a b N k ∈ Set.Icc a b := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hk_le : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
  dsimp only [partitionPt]
  refine ⟨by nlinarith [div_nonneg (sub_nonneg.mpr hab) hN_pos.le], ?_⟩
  have hmul : (k : ℝ) * ((b - a) / (N : ℝ)) ≤ b - a := by
    rw [← mul_div_assoc, div_le_iff₀ hN_pos]
    nlinarith
  linarith

private theorem partitionMid_mem_subinterval {a b : ℝ} (hab : a ≤ b) {N : ℕ} (k : ℕ) (hN : 0 < N) :
    partitionMid a b N k ∈ Set.Icc (partitionPt a b N k) (partitionPt a b N (k + 1)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hh_nonneg : 0 ≤ (b - a) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hab) hN_pos.le
  dsimp only [partitionMid, partitionPt]
  push_cast
  refine ⟨by nlinarith, by nlinarith⟩

private theorem partitionMid_mem_Icc {a b : ℝ} (hab : a ≤ b) {N k : ℕ} (hN : 0 < N) (hk : k < N) :
    partitionMid a b N k ∈ Set.Icc a b := by
  have hsub := partitionMid_mem_subinterval hab k hN
  have hlo := partitionPt_mem_Icc hab hN hk.le
  have hhi := partitionPt_mem_Icc hab hN (Nat.succ_le_of_lt hk)
  exact ⟨hlo.1.trans hsub.1, hsub.2.trans hhi.2⟩

private theorem abs_sub_partitionMid_le {a b : ℝ} (hab : a ≤ b) {N k : ℕ} (hN : 0 < N)
    {y : ℝ} (hy : y ∈ Set.Icc (partitionPt a b N k) (partitionPt a b N (k + 1))) :
    |y - partitionMid a b N k| ≤ (b - a) / (N : ℝ) := by
  have hmid := partitionMid_mem_subinterval hab k hN
  have hdiff : partitionPt a b N (k + 1) - partitionPt a b N k = (b - a) / (N : ℝ) := by
    dsimp only [partitionPt]; push_cast; ring
  rw [abs_le]
  refine ⟨by linarith [hy.1, hmid.2], by linarith [hy.2, hmid.1]⟩

private theorem riemannMidpoint_sub_integral_le {a b : ℝ} (M : ℝ) (hab : a ≤ b)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc a b)) {N : ℕ} (hN : 0 < N)
    (hbound : ∀ k < N, ∀ y ∈ Set.Icc (partitionPt a b N k) (partitionPt a b N (k + 1)),
      |F (partitionMid a b N k) - F y| ≤ M) :
    |∑ k ∈ Finset.range N, ((b - a) / (N : ℝ)) * F (partitionMid a b N k) -
      ∫ y in a..b, F y| ≤ M * (b - a) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hadj :
      (∑ k ∈ Finset.range N, ∫ y in (partitionPt a b N k)..(partitionPt a b N (k + 1)), F y) =
        ∫ y in a..b, F y := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (a := partitionPt a b N) (f := F) (n := N) fun k hk ↦ ?_
    · rw [partitionPt_zero, partitionPt_self a b hN] at h; exact h
    · exact (hF.mono fun y hy ↦ by
        rw [Set.uIcc_of_le (by
          dsimp only [partitionPt]; push_cast
          nlinarith [div_nonneg (sub_nonneg.mpr hab) hN_pos.le])] at hy
        exact ⟨(partitionPt_mem_Icc hab hN hk.le).1.trans hy.1,
          hy.2.trans (partitionPt_mem_Icc hab hN (Nat.succ_le_of_lt hk)).2⟩).intervalIntegrable
  have hconst_sum :
      (∑ k ∈ Finset.range N, ((b - a) / (N : ℝ)) * F (partitionMid a b N k)) =
        ∑ k ∈ Finset.range N,
          ∫ _y in (partitionPt a b N k)..(partitionPt a b N (k + 1)), F (partitionMid a b N k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hdiff : partitionPt a b N (k + 1) - partitionPt a b N k = (b - a) / (N : ℝ) := by
      dsimp only [partitionPt]; push_cast; ring
    rw [hdiff]
  rw [← hadj, hconst_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range N,
      |(∫ _y in (partitionPt a b N k)..(partitionPt a b N (k + 1)), F (partitionMid a b N k)) -
        (∫ y in (partitionPt a b N k)..(partitionPt a b N (k + 1)), F y)| ≤
        M * ((b - a) / (N : ℝ)) := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hle_pt : partitionPt a b N k ≤ partitionPt a b N (k + 1) := by
      dsimp only [partitionPt]; push_cast; nlinarith [div_nonneg (sub_nonneg.mpr hab) hN_pos.le]
    have hsub_int :
        (∫ _y in (partitionPt a b N k)..(partitionPt a b N (k + 1)), F (partitionMid a b N k)) -
          (∫ y in (partitionPt a b N k)..(partitionPt a b N (k + 1)), F y) =
        ∫ y in (partitionPt a b N k)..(partitionPt a b N (k + 1)),
          (F (partitionMid a b N k) - F y) := by
      refine (intervalIntegral.integral_sub continuousOn_const.intervalIntegrable ?_).symm
      exact (hF.mono fun y hy ↦ by
        rw [Set.uIcc_of_le hle_pt] at hy
        exact ⟨(partitionPt_mem_Icc hab hN hkN.le).1.trans hy.1,
          hy.2.trans (partitionPt_mem_Icc hab hN (Nat.succ_le_of_lt hkN)).2⟩).intervalIntegrable
    rw [hsub_int, ← Real.norm_eq_abs]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y ↦ F (partitionMid a b N k) - F y)
      (a := partitionPt a b N k) (b := partitionPt a b N (k + 1)) (C := M) fun y hy ↦ ?_
    · have hdiff : |partitionPt a b N (k + 1) - partitionPt a b N k| = (b - a) / (N : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hle_pt)]
        dsimp only [partitionPt]; push_cast; ring
      rwa [hdiff] at hnorm
    · rw [Set.uIoc_of_le hle_pt] at hy; rw [Real.norm_eq_abs]
      exact hbound k hkN y ⟨hy.1.le, hy.2⟩
  calc
    (∑ k ∈ Finset.range N,
        |(∫ _y in (partitionPt a b N k)..(partitionPt a b N (k + 1)), F (partitionMid a b N k)) -
          (∫ y in (partitionPt a b N k)..(partitionPt a b N (k + 1)), F y)|)
        ≤ ∑ _k ∈ Finset.range N, M * ((b - a) / (N : ℝ)) := Finset.sum_le_sum hterm
    _ = (N : ℝ) * (M * ((b - a) / (N : ℝ))) := by simp
    _ = M * (b - a) := by
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        field_simp [hN0]

private theorem zpow_mul_iteratedDeriv_dilate {y u : ℝ} (hy : 0 < y) (hu : 0 < u)
    (g : SchwartzPos) (α : ℤ) (β : ℕ) :
    u ^ α * iteratedDeriv β (dilate y hy g) u =
      y ^ (α - (β : ℤ)) * ((u / y) ^ α * iteratedDeriv β g (u / y)) := by
  rw [iteratedDeriv_dilate hy g β hu]
  have hu_eq : u = y * (u / y) := (mul_div_cancel₀ u hy.ne').symm
  conv_lhs => arg 1; rw [hu_eq, mul_zpow]
  have hyexp : y ^ α * y ^ (-(β : ℤ)) = y ^ (α - (β : ℤ)) := by
    rw [← zpow_add₀ hy.ne', ← sub_eq_add_neg]
  calc
    y ^ α * (u / y) ^ α * (y ^ (-(β : ℤ)) * iteratedDeriv β g (u / y))
        = (y ^ α * y ^ (-(β : ℤ))) * ((u / y) ^ α * iteratedDeriv β g (u / y)) := by ring
    _ = y ^ (α - (β : ℤ)) * ((u / y) ^ α * iteratedDeriv β g (u / y)) := by rw [hyexp]

private theorem setIntegral_Ioi_eq_Ioc_of_Icc {Φ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hΦ : ∀ y, y ∉ Set.Icc a b → Φ y = 0) :
    (∫ y : ℝ in Set.Ioi 0, Φ y) = ∫ y : ℝ in Set.Ioc a b, Φ y := by
  have hIcc : (∫ y : ℝ in Set.Ioi 0, Φ y) = ∫ y : ℝ in Set.Icc a b, Φ y := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    congr 1 with y
    by_cases hy_mem : y ∈ Set.Icc a b
    · have hy_Ioi : y ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le ha hy_mem.1
      rw [Set.indicator_of_mem hy_mem, Set.indicator_of_mem hy_Ioi]
    · rw [Set.indicator_of_notMem hy_mem]
      by_cases hy_Ioi : y ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hy_Ioi, hΦ y hy_mem]
      · rw [Set.indicator_of_notMem hy_Ioi]
  exact hIcc.trans MeasureTheory.integral_Icc_eq_integral_Ioc

private noncomputable def riemannDilate (g_star f : SchwartzPos) (a b : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (N : ℕ) (hN : 0 < N) : SchwartzPos :=
  ∑ k ∈ (Finset.range N).attach,
    (((b - a) / (N : ℝ)) * (partitionMid a b N k.1)⁻¹ * f (partitionMid a b N k.1)) •
      dilate (partitionMid a b N k.1)
        (lt_of_lt_of_le ha (partitionMid_mem_Icc hab hN (Finset.mem_range.mp k.2)).1) g_star

private theorem abs_zpow_mul_iteratedDeriv_dilate_sub_le (g_star : SchwartzPos) (α : ℤ) (β : ℕ)
    {a b u y₁ y₂ : ℝ} (ha : 0 < a) (hu : 0 < u) (hy₁ : y₁ ∈ Set.Icc a b) (hy₂ : y₂ ∈ Set.Icc a b) :
    |u ^ α * iteratedDeriv β (⇑(dilate y₁ (lt_of_lt_of_le ha hy₁.1) g_star)) u -
      u ^ α * iteratedDeriv β (⇑(dilate y₂ (lt_of_lt_of_le ha hy₂.1) g_star)) u| ≤
      max (a ^ (α - (β : ℤ) - 1)) (b ^ (α - (β : ℤ) - 1)) *
        ((|(α - (β : ℤ) : ℝ)| + |(α : ℝ)|) * seminorm α β g_star +
          seminorm (α + 1) (β + 1) g_star) * |y₁ - y₂| := by
  let Mpow : ℝ := max (a ^ (α - (β : ℤ) - 1)) (b ^ (α - (β : ℤ) - 1))
  let L : ℝ := Mpow *
    ((|(α - (β : ℤ) : ℝ)| + |(α : ℝ)|) * seminorm α β g_star +
      seminorm (α + 1) (β + 1) g_star)
  have hMpow_nonneg : 0 ≤ Mpow := (zpow_pos ha _).le.trans (le_max_left _ _)
  let ψ : ℝ → ℝ := fun y ↦ y ^ (α - (β : ℤ)) * ((u / y) ^ α * iteratedDeriv β g_star (u / y))
  let ψ' : ℝ → ℝ := fun y ↦
    y ^ (α - (β : ℤ) - 1) *
      ((((α - (β : ℤ) : ℝ) - (α : ℝ)) * ((u / y) ^ α * iteratedDeriv β g_star (u / y))) -
        ((u / y) ^ (α + 1) * iteratedDeriv (β + 1) g_star (u / y)))
  have hψ_deriv : ∀ y ∈ Set.Icc a b, HasDerivWithinAt ψ (ψ' y) (Set.Icc a b) y := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
    have huy0 : 0 < u / y := div_pos hu hy0
    have hd_ypow : HasDerivAt (fun t : ℝ ↦ t ^ (α - (β : ℤ)))
        (((α - (β : ℤ) : ℝ)) * y ^ (α - (β : ℤ) - 1)) y :=
      (hasDerivAt_zpow (α - (β : ℤ)) y (Or.inl hy0.ne')).congr_deriv (by push_cast; ring)
    have hd_div : HasDerivAt (fun t : ℝ ↦ u / t) (-(u / y ^ 2)) y := by
      have h1 : HasDerivAt (fun t : ℝ ↦ u / t) (u * -(y ^ 2)⁻¹) y := by
        simpa only [div_eq_mul_inv] using (hasDerivAt_inv hy0.ne').const_mul u
      exact h1.congr_deriv (by ring)
    have hd_prod : HasDerivAt (fun z : ℝ ↦ z ^ α * iteratedDeriv β g_star z)
        ((α : ℝ) * (u / y) ^ (α - 1) * iteratedDeriv β g_star (u / y) +
          (u / y) ^ α * iteratedDeriv (β + 1) g_star (u / y)) (u / y) :=
      (hasDerivAt_zpow α (u / y) (Or.inl huy0.ne')).mul
        (g_star.hasDerivAt_iteratedDeriv β huy0)
    have hd_full := hd_ypow.mul (hd_prod.comp y hd_div)
    have hval :
        (((α - (β : ℤ) : ℝ)) * y ^ (α - (β : ℤ) - 1)) *
            ((u / y) ^ α * iteratedDeriv β g_star (u / y)) +
          y ^ (α - (β : ℤ)) *
            (((α : ℝ) * (u / y) ^ (α - 1) * iteratedDeriv β g_star (u / y) +
              (u / y) ^ α * iteratedDeriv (β + 1) g_star (u / y)) * (-(u / y ^ 2))) =
          ψ' y := by
      have hz1 : (u / y) ^ (α - 1) * (u / y) = (u / y) ^ α := by
        conv_rhs => rw [← sub_add_cancel α 1, zpow_add₀ huy0.ne', zpow_one]
      have hz2 : (u / y) ^ α * (u / y) = (u / y) ^ (α + 1) := by
        rw [zpow_add₀ huy0.ne', zpow_one]
      have hu_split : -(u / y ^ 2) = -(y⁻¹) * (u / y) := by field_simp [hy0.ne']
      have hy_split : y ^ (α - (β : ℤ)) * y⁻¹ = y ^ (α - (β : ℤ) - 1) := by
        rw [← zpow_neg_one, ← zpow_add₀ hy0.ne', ← sub_eq_add_neg]
      rw [hu_split]
      dsimp only [ψ']
      calc
        (((α - (β : ℤ) : ℝ)) * y ^ (α - (β : ℤ) - 1)) *
            ((u / y) ^ α * iteratedDeriv β g_star (u / y)) +
          y ^ (α - (β : ℤ)) *
            (((α : ℝ) * (u / y) ^ (α - 1) * iteratedDeriv β g_star (u / y) +
              (u / y) ^ α * iteratedDeriv (β + 1) g_star (u / y)) * (-(y⁻¹) * (u / y)))
            = y ^ (α - (β : ℤ) - 1) *
                (((α - (β : ℤ) : ℝ)) * ((u / y) ^ α * iteratedDeriv β g_star (u / y))) -
              (y ^ (α - (β : ℤ)) * y⁻¹) *
                ((α : ℝ) * ((u / y) ^ (α - 1) * (u / y)) * iteratedDeriv β g_star (u / y) +
                  ((u / y) ^ α * (u / y)) * iteratedDeriv (β + 1) g_star (u / y)) := by ring
        _ = y ^ (α - (β : ℤ) - 1) *
              ((((α - (β : ℤ) : ℝ) - (α : ℝ)) * ((u / y) ^ α * iteratedDeriv β g_star (u / y))) -
                ((u / y) ^ (α + 1) * iteratedDeriv (β + 1) g_star (u / y))) := by
            rw [hy_split, hz1, hz2]; ring
    dsimp only [Function.comp_def] at hd_full
    rw [hval] at hd_full
    exact hd_full.hasDerivWithinAt
  have hψ'_bound : ∀ y ∈ Set.Icc a b, ‖ψ' y‖ ≤ L := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
    have huy0 : 0 < u / y := div_pos hu hy0
    dsimp only [ψ', L]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (zpow_pos hy0 _)]
    have hpow_le : y ^ (α - (β : ℤ) - 1) ≤ Mpow := by
      dsimp only [Mpow]
      rw [← Real.rpow_intCast y, ← Real.rpow_intCast a, ← Real.rpow_intCast b]
      rcases le_or_gt (0 : ℝ) ((α - (β : ℤ) - 1 : ℤ) : ℝ) with hexp | hexp
      · exact (Real.rpow_le_rpow hy0.le hy.2 hexp).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos ha hy.1 hexp.le).trans (le_max_left _ _)
    have hcoeff_le : |((α - (β : ℤ) : ℝ) - (α : ℝ))| ≤ |(α - (β : ℤ) : ℝ)| + |(α : ℝ)| := by
      simpa [sub_eq_add_neg] using abs_add_le ((α - (β : ℤ) : ℝ)) (-(α : ℝ))
    have hterm1 :
        |(((α - (β : ℤ) : ℝ) - (α : ℝ)) * ((u / y) ^ α * iteratedDeriv β g_star (u / y)))| ≤
          (|(α - (β : ℤ) : ℝ)| + |(α : ℝ)|) * seminorm α β g_star := by
      rw [abs_mul]
      exact mul_le_mul hcoeff_le (le_seminorm α β g_star huy0) (abs_nonneg _) (by positivity)
    have hsum :
        |((((α - (β : ℤ) : ℝ) - (α : ℝ)) * ((u / y) ^ α * iteratedDeriv β g_star (u / y))) -
            ((u / y) ^ (α + 1) * iteratedDeriv (β + 1) g_star (u / y)))| ≤
          (|(α - (β : ℤ) : ℝ)| + |(α : ℝ)|) * seminorm α β g_star +
            seminorm (α + 1) (β + 1) g_star := by
      simpa [sub_eq_add_neg] using
        (abs_add_le
          (((α - (β : ℤ) : ℝ) - (α : ℝ)) * ((u / y) ^ α * iteratedDeriv β g_star (u / y)))
          (-((u / y) ^ (α + 1) * iteratedDeriv (β + 1) g_star (u / y)))).trans
          (add_le_add hterm1
            (by simpa [abs_neg] using le_seminorm (α + 1) (β + 1) g_star huy0))
    exact mul_le_mul hpow_le hsum (abs_nonneg _) hMpow_nonneg
  have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    hψ_deriv hψ'_bound hy₂ hy₁
  rw [Real.norm_eq_abs] at hmvt
  rw [zpow_mul_iteratedDeriv_dilate (lt_of_lt_of_le ha hy₁.1) hu g_star α β,
    zpow_mul_iteratedDeriv_dilate (lt_of_lt_of_le ha hy₂.1) hu g_star α β]
  exact hmvt

private theorem u_zpow_mul_iteratedDeriv_riemannDilate_eq (g_star f : SchwartzPos) (α : ℤ) (β : ℕ)
    {a b u : ℝ} (ha : 0 < a) (hab : a ≤ b) (hu : 0 < u) {N : ℕ} (hN : 0 < N) :
    u ^ α * iteratedDeriv β (riemannDilate g_star f a b ha hab N hN) u =
      ∑ k ∈ Finset.range N, ((b - a) / (N : ℝ)) *
        (if hy : 0 < partitionMid a b N k then
          (partitionMid a b N k)⁻¹ * f (partitionMid a b N k) *
            (u ^ α * iteratedDeriv β (dilate (partitionMid a b N k) hy g_star) u)
        else 0) := by
  dsimp only [riemannDilate]
  have hiter_sum : ∀ (s : Finset ↥(Finset.range N)) (g : ↥(Finset.range N) → SchwartzPos),
      iteratedDeriv β (⇑(∑ k ∈ s, g k)) u = ∑ k ∈ s, iteratedDeriv β (⇑(g k)) u := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      change iteratedDeriv β (0 : ℝ → ℝ) u = 0
      rw [iteratedDeriv_const_zero]
    | insert x s hx_not ih =>
      rw [Finset.sum_insert hx_not, SchwartzPos.iteratedDeriv_add_apply (g x) _ β hu, ih,
        Finset.sum_insert hx_not]
  rw [hiter_sum, Finset.mul_sum]
  have hrewrite :
      (∑ x ∈ (Finset.range N).attach,
          u ^ α * iteratedDeriv β
            ((((b - a) / (N : ℝ)) * (partitionMid a b N x.1)⁻¹ * f (partitionMid a b N x.1)) •
              dilate (partitionMid a b N x.1)
                (lt_of_lt_of_le ha (partitionMid_mem_Icc hab hN (Finset.mem_range.mp x.2)).1)
                g_star) u) =
        ∑ x ∈ (Finset.range N).attach, ((b - a) / (N : ℝ)) *
          (if hy : 0 < partitionMid a b N x.1 then
            (partitionMid a b N x.1)⁻¹ * f (partitionMid a b N x.1) *
              (u ^ α * iteratedDeriv β (dilate (partitionMid a b N x.1) hy g_star) u)
          else 0) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmid0 : 0 < partitionMid a b N k.1 :=
      lt_of_lt_of_le ha (partitionMid_mem_Icc hab hN (Finset.mem_range.mp k.2)).1
    rw [SchwartzPos.iteratedDeriv_smul_apply]
    simp only [hmid0, ↓reduceDIte]
    ring
  rw [hrewrite]
  exact Finset.sum_attach (Finset.range N) fun k ↦
    ((b - a) / (N : ℝ)) *
      (if hy : 0 < partitionMid a b N k then
        (partitionMid a b N k)⁻¹ * f (partitionMid a b N k) *
          (u ^ α * iteratedDeriv β (dilate (partitionMid a b N k) hy g_star) u)
      else 0)

private theorem u_zpow_mul_iteratedDeriv_mul_eq_integral (g_star f : SchwartzPos) (α : ℤ) (β : ℕ)
    {a b u : ℝ} (ha : 0 < a) (hab : a ≤ b) (hu : 0 < u)
    (hsupp : ∀ x, x ∉ Set.Icc a b → f x = 0) :
    u ^ α * iteratedDeriv β (g_star * f) u =
      ∫ y in a..b,
        if hy : 0 < y then
          y⁻¹ * f y * (u ^ α * iteratedDeriv β (dilate y hy g_star) u)
        else 0 := by
  change u ^ α * iteratedDeriv β (mellinConv g_star f) u = _
  rw [iteratedDeriv_mellinConv g_star f β hu, ← MeasureTheory.integral_const_mul]
  have hIoi_eq :
      (∫ y : ℝ in Set.Ioi 0,
          u ^ α * (y ^ (-((β : ℤ) + 1)) * iteratedDeriv β g_star (u / y) * f y)) =
        ∫ y : ℝ in Set.Ioc a b,
          u ^ α * (y ^ (-((β : ℤ) + 1)) * iteratedDeriv β g_star (u / y) * f y) :=
    setIntegral_Ioi_eq_Ioc_of_Icc ha fun y hy ↦ by rw [hsupp y hy, mul_zero, mul_zero]
  rw [hIoi_eq, ← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le hab] at hy
  have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
  simp only [hy0, ↓reduceDIte]
  rw [iteratedDeriv_dilate hy0 g_star β hu]
  have hyexp : y ^ (-((β : ℤ) + 1)) = y⁻¹ * y ^ (-(β : ℤ)) := by
    rw [← zpow_neg_one, ← zpow_add₀ hy0.ne']; congr 1; ring
  rw [hyexp]; ring

private theorem tendsto_riemannDilate (g_star f : SchwartzPos) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hsupp : ∀ x, x ∉ Set.Icc a b → f x = 0) :
    Tendsto (fun N : ℕ ↦ if hN : 0 < N then riemannDilate g_star f a b ha hab N hN else 0)
      atTop (𝓝 (g_star * f)) := by
  rw [tendsto_iff_forall_seminorm_tendsto]
  intro α β
  rw [Metric.tendsto_nhds]
  intro ε hε
  let Mpow0 : ℝ := max (a ^ (α - (β : ℤ))) (b ^ (α - (β : ℤ)))
  let L : ℝ := max (a ^ (α - (β : ℤ) - 1)) (b ^ (α - (β : ℤ) - 1)) *
    ((|(α - (β : ℤ) : ℝ)| + |(α : ℝ)|) * seminorm α β g_star +
      seminorm (α + 1) (β + 1) g_star)
  have hMpow0_nonneg : 0 ≤ Mpow0 := (zpow_pos ha _).le.trans (le_max_left _ _)
  have hL_nonneg : 0 ≤ L := by positivity
  let coeff : ℝ → ℝ := fun y ↦ y⁻¹ * f y
  have hcoeff_cont : ContinuousOn coeff (Set.Icc a b) :=
    ((continuousOn_id.inv₀ fun (y : ℝ) (hy : y ∈ Set.Icc a b) ↦
        (lt_of_lt_of_le ha hy.1).ne').mul
      (f.continuousOn.mono fun (y : ℝ) (hy : y ∈ Set.Icc a b) ↦ lt_of_lt_of_le ha hy.1))
  obtain ⟨Mcoeff, hMcoeff_pos, hMcoeff⟩ : ∃ M > 0, ∀ y ∈ Set.Icc a b, |coeff y| ≤ M := by
    obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hcoeff_cont.abs
    refine ⟨|coeff y₀| + 1, by positivity, fun y hy ↦ (hy₀ hy).trans (lt_add_one _).le⟩
  let η : ℝ := ε / (2 * (b - a + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δc, hδc_pos, hδc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcoeff_cont)
    (η / (2 * (Mpow0 * seminorm α β g_star + 1))) (by positivity)
  let δ : ℝ := min δc (η / (2 * Mcoeff * (L + 1)))
  have hδ : 0 < δ := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
  refine eventually_atTop.mpr ⟨max N₀ 1, fun N hN_ge ↦ ?_⟩
  have hN : 0 < N := lt_of_lt_of_le zero_lt_one ((le_max_right N₀ 1).trans hN_ge)
  simp only [hN, ↓reduceDIte, Real.dist_eq, sub_zero, abs_of_nonneg (seminorm_nonneg α β _)]
  have hstep_le : (b - a) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN)]
    have h1 : (b - a) / δ < N := hN₀.trans_le (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hN_ge))
    rw [div_lt_iff₀ hδ] at h1
    linarith
  have hsem_le : seminorm α β (riemannDilate g_star f a b ha hab N hN - g_star * f) ≤
      η * (b - a) := by
    rw [seminorm_le_iff]
    intro u hu
    have hu0 : 0 < u := Set.mem_Ioi.mp hu
    let F_u : ℝ → ℝ := fun y ↦
      if hy : 0 < y then coeff y * (u ^ α * iteratedDeriv β (dilate y hy g_star) u) else 0
    have hFu_cont : ContinuousOn F_u (Set.Icc a b) := by
      have heq : Set.EqOn F_u
          (fun y : ℝ ↦ coeff y *
            (y ^ (α - (β : ℤ)) * ((u / y) ^ α * iteratedDeriv β g_star (u / y))))
          (Set.Icc a b) := by
        intro y hy
        have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
        dsimp only [F_u]; simp only [hy0, ↓reduceDIte]
        rw [zpow_mul_iteratedDeriv_dilate hy0 hu0 g_star α β]
      refine ContinuousOn.congr ?_ heq
      have hdiv_cont : ContinuousOn (fun y : ℝ ↦ u / y) (Set.Icc a b) :=
        continuousOn_const.div continuousOn_id fun (y : ℝ) (hy : y ∈ Set.Icc a b) ↦
          (lt_of_lt_of_le ha hy.1).ne'
      have hdiv_maps : Set.MapsTo (fun y : ℝ ↦ u / y) (Set.Icc a b) (Set.Ioi 0) :=
        fun (y : ℝ) (hy : y ∈ Set.Icc a b) ↦ div_pos hu0 (lt_of_lt_of_le ha hy.1)
      have hzpow : ContinuousOn (fun z : ℝ ↦ z ^ α) (Set.Ioi 0) :=
        continuousOn_id.zpow₀ α fun z hz ↦ Or.inl (Set.mem_Ioi.mp hz).ne'
      have hypow : ContinuousOn (fun y : ℝ ↦ y ^ (α - (β : ℤ))) (Set.Icc a b) :=
        continuousOn_id.zpow₀ _ fun (y : ℝ) (hy : y ∈ Set.Icc a b) ↦
          Or.inl (lt_of_lt_of_le ha hy.1).ne'
      exact hcoeff_cont.mul
        (hypow.mul ((hzpow.mul (g_star.continuousOn_iteratedDeriv β)).comp hdiv_cont hdiv_maps))
    rw [SchwartzPos.iteratedDeriv_sub_apply _ _ β hu, mul_sub,
      u_zpow_mul_iteratedDeriv_riemannDilate_eq g_star f α β ha hab hu hN,
      u_zpow_mul_iteratedDeriv_mul_eq_integral g_star f α β ha hab hu hsupp]
    refine riemannMidpoint_sub_integral_le η hab hFu_cont hN fun k hkN y hy ↦ ?_
    have hmid_Icc := partitionMid_mem_Icc hab hN hkN
    have hy_Icc : y ∈ Set.Icc a b :=
      ⟨(partitionPt_mem_Icc hab hN hkN.le).1.trans hy.1,
        hy.2.trans (partitionPt_mem_Icc hab hN (Nat.succ_le_of_lt hkN)).2⟩
    have hmid0 : 0 < partitionMid a b N k := lt_of_lt_of_le ha hmid_Icc.1
    have hy0 : 0 < y := lt_of_lt_of_le ha hy_Icc.1
    dsimp only [F_u]; simp only [hmid0, hy0, ↓reduceDIte]
    set y_mid : ℝ := partitionMid a b N k
    set g1 : ℝ := u ^ α * iteratedDeriv β (dilate y_mid hmid0 g_star) u
    set g2 : ℝ := u ^ α * iteratedDeriv β (dilate y hy0 g_star) u
    have hg1_le : |g1| ≤ Mpow0 * seminorm α β g_star := by
      have hsem : |g1| ≤ y_mid ^ (α - (β : ℤ)) * seminorm α β g_star := by
        dsimp only [g1]; rw [← seminorm_dilate α β hmid0 g_star]; exact le_seminorm α β _ hu
      have hpow0 : y_mid ^ (α - (β : ℤ)) ≤ Mpow0 := by
        dsimp only [Mpow0]
        rw [← Real.rpow_intCast y_mid, ← Real.rpow_intCast a, ← Real.rpow_intCast b]
        rcases le_or_gt (0 : ℝ) ((α - (β : ℤ) : ℤ) : ℝ) with hexp | hexp
        · exact (Real.rpow_le_rpow hmid0.le hmid_Icc.2 hexp).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos ha hmid_Icc.1 hexp.le).trans (le_max_left _ _)
      exact hsem.trans (mul_le_mul_of_nonneg_right hpow0 (seminorm_nonneg α β g_star))
    rw [show coeff y_mid * g1 - coeff y * g2 = (coeff y_mid - coeff y) * g1 + coeff y * (g1 - g2)
      by ring]
    have hdist_y : |y - y_mid| < δ := (abs_sub_partitionMid_le hab hN hy).trans_lt hstep_le
    have hterm1 : |(coeff y_mid - coeff y) * g1| ≤ η / 2 := by
      rw [abs_mul]
      have hc_diff : |coeff y_mid - coeff y| ≤ η / (2 * (Mpow0 * seminorm α β g_star + 1)) := by
        have h := hδc y_mid hmid_Icc y hy_Icc
          (by rw [Real.dist_eq, abs_sub_comm]; exact lt_of_lt_of_le hdist_y (min_le_left _ _))
        rw [Real.dist_eq] at h; exact h.le
      calc
        |coeff y_mid - coeff y| * |g1|
            ≤ (η / (2 * (Mpow0 * seminorm α β g_star + 1))) * (Mpow0 * seminorm α β g_star) :=
              mul_le_mul hc_diff hg1_le (abs_nonneg _) (by positivity)
        _ ≤ η / 2 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
              nlinarith [seminorm_nonneg α β g_star]
    have hterm2 : |coeff y * (g1 - g2)| ≤ η / 2 := by
      rw [abs_mul]
      have hg_diff : |g1 - g2| ≤ L * |y_mid - y| :=
        abs_zpow_mul_iteratedDeriv_dilate_sub_le g_star α β ha hu0 hmid_Icc hy_Icc
      have hdiff_lt : |y_mid - y| < η / (2 * Mcoeff * (L + 1)) := by
        rw [abs_sub_comm]; exact lt_of_lt_of_le hdist_y (min_le_right _ _)
      calc
        |coeff y| * |g1 - g2|
            ≤ Mcoeff * (L * (η / (2 * Mcoeff * (L + 1)))) :=
              mul_le_mul (hMcoeff y hy_Icc)
                (hg_diff.trans (mul_le_mul_of_nonneg_left hdiff_lt.le (by positivity)))
                (abs_nonneg _) hMcoeff_pos.le
        _ ≤ η / 2 := by
              have hden : 0 < 2 * Mcoeff * (L + 1) := by positivity
              rw [← mul_assoc, mul_div_assoc', div_le_div_iff₀ hden zero_lt_two]; nlinarith
    exact (abs_add_le _ _).trans (by linarith)
  calc
    seminorm α β (riemannDilate g_star f a b ha hab N hN - g_star * f)
        ≤ η * (b - a) := hsem_le
    _ < ε := by
        dsimp only [η]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith

private theorem tendsto_apply_riemannDilate (m : WeakDual.characterSpace ℝ SchwartzPos)
    (g_star f : SchwartzPos) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto
      (fun N : ℕ ↦ if hN : 0 < N then m (riemannDilate g_star f a b ha hab N hN) else 0)
      atTop
      (𝓝 (∫ y in a..b,
        y⁻¹ * f y * (if hy : 0 < y then m (dilate y hy g_star) else 0))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let F : ℝ → ℝ := fun y ↦ y⁻¹ * f y * (if hy : 0 < y then m (dilate y hy g_star) else 0)
  have hIcc_pos : Set.Icc a b ⊆ Set.Ioi 0 := fun _ hy ↦ lt_of_lt_of_le ha hy.1
  have hF_cont : ContinuousOn F (Set.Icc a b) := by
    have h1 : ContinuousOn (fun y : ℝ ↦ y⁻¹ * f y) (Set.Icc a b) :=
      (continuousOn_id.inv₀ fun y hy ↦ (hIcc_pos hy).ne').mul
        (f.continuousOn.mono hIcc_pos)
    have h2 : ContinuousOn (fun y : ℝ ↦ if hy : 0 < y then m (dilate y hy g_star) else 0)
        (Set.Icc a b) := by
      have hm_cont : Continuous (fun g : SchwartzPos ↦ m g) :=
        (WeakDual.CharacterSpace.toCLM m).cont
      refine (hm_cont.comp_continuousOn ((continuousOn_dilate g_star).mono hIcc_pos)).congr
        fun y hy ↦ ?_
      have hy0 : 0 < y := hIcc_pos hy
      dsimp only [Function.comp_apply]
      split_ifs
      rfl
    exact h1.mul h2
  let η : ℝ := ε / (2 * (b - a + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hF_cont) η hη
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
  refine eventually_atTop.mpr ⟨max N₀ 1, fun N hN_ge ↦ ?_⟩
  have hN : 0 < N := lt_of_lt_of_le zero_lt_one ((le_max_right N₀ 1).trans hN_ge)
  have hstep_le : (b - a) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN)]
    have h1 : (b - a) / δ < N := hN₀.trans_le (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hN_ge))
    rw [div_lt_iff₀ hδ_pos] at h1
    linarith
  simp only [hN, ↓reduceDIte, Real.dist_eq]
  have hm_sum :
      m (riemannDilate g_star f a b ha hab N hN) =
        ∑ k ∈ Finset.range N, ((b - a) / (N : ℝ)) * F (partitionMid a b N k) := by
    dsimp only [riemannDilate]
    rw [map_sum]
    have hrewrite :
        (∑ x ∈ (Finset.range N).attach,
            m ((((b - a) / (N : ℝ)) * (partitionMid a b N x.1)⁻¹ *
                  f (partitionMid a b N x.1)) •
                dilate (partitionMid a b N x.1)
                  (lt_of_lt_of_le ha (partitionMid_mem_Icc hab hN (Finset.mem_range.mp x.2)).1)
                  g_star)) =
          ∑ x ∈ (Finset.range N).attach, ((b - a) / (N : ℝ)) * F (partitionMid a b N x.1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hkN : k.1 < N := Finset.mem_range.mp k.2
      have hmid0 : 0 < partitionMid a b N k.1 :=
        lt_of_lt_of_le ha (partitionMid_mem_Icc hab hN hkN).1
      rw [map_smul, smul_eq_mul]
      dsimp only [F]
      simp only [hmid0, ↓reduceDIte]
      ring
    rw [hrewrite]
    exact Finset.sum_attach (Finset.range N)
      (fun k ↦ ((b - a) / (N : ℝ)) * F (partitionMid a b N k))
  rw [hm_sum]
  have hle := riemannMidpoint_sub_integral_le η hab hF_cont hN fun k hkN y hy ↦ ?_
  · exact hle.trans_lt (by
      dsimp only [η]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith)
  · have hmid_Icc := partitionMid_mem_Icc hab hN hkN
    have hy_Icc : y ∈ Set.Icc a b :=
      ⟨(partitionPt_mem_Icc hab hN hkN.le).1.trans hy.1,
        hy.2.trans (partitionPt_mem_Icc hab hN (Nat.succ_le_of_lt hkN)).2⟩
    have hdist_y : |y - partitionMid a b N k| < δ :=
      (abs_sub_partitionMid_le hab hN hy).trans_lt hstep_le
    have h := hδ (partitionMid a b N k) hmid_Icc y hy_Icc
      (by simpa [Real.dist_eq, abs_sub_comm] using hdist_y)
    rw [Real.dist_eq] at h
    exact h.le

private theorem m_mul_eq_mul_mellinCharacter_of_hasCompactPosSupport
    (m : WeakDual.characterSpace ℝ SchwartzPos) (g_star : SchwartzPos) {s : ℝ}
    (hφ : ∀ {y : ℝ} (hy : 0 < y), m (dilate y hy g_star) = m g_star * y ^ s)
    {f : SchwartzPos} (hf : HasCompactPosSupport f) :
    m (g_star * f) = m g_star * mellinCharacterFun s f := by
  obtain ⟨a, b, ha, hab, hsupp⟩ := (hasCompactPosSupport_iff_exists_Icc f).mp hf
  have hm_cont : Continuous (fun g : SchwartzPos ↦ m g) :=
    (WeakDual.CharacterSpace.toCLM m).cont
  have ht1 : Tendsto
      (fun N : ℕ ↦ if hN : 0 < N then m (riemannDilate g_star f a b ha hab N hN) else 0)
      atTop (𝓝 (m (g_star * f))) := by
    have h0 := hm_cont.continuousAt.tendsto.comp (tendsto_riemannDilate g_star f ha hab hsupp)
    refine h0.congr fun N ↦ ?_
    dsimp only [Function.comp_def]
    split_ifs with hN
    · rfl
    · exact map_zero m
  have ht2 := tendsto_apply_riemannDilate m g_star f ha hab
  have heq_int : m (g_star * f) =
      ∫ y in a..b, y⁻¹ * f y * (if hy : 0 < y then m (dilate y hy g_star) else 0) :=
    tendsto_nhds_unique ht1 ht2
  rw [heq_int, intervalIntegral.integral_of_le hab]
  have hIoc_eq :
      (∫ y : ℝ in Set.Ioc a b, y⁻¹ * f y * (if hy : 0 < y then m (dilate y hy g_star) else 0)) =
        ∫ y : ℝ in Set.Ioi 0, m g_star * (y ^ (s - 1) * f y) := by
    have hcongr :
        (∫ y : ℝ in Set.Ioc a b, y⁻¹ * f y * (if hy : 0 < y then m (dilate y hy g_star) else 0)) =
          ∫ y : ℝ in Set.Ioc a b, m g_star * (y ^ (s - 1) * f y) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      have hy0 : 0 < y := lt_trans ha hy.1
      simp only [hy0, ↓reduceDIte]
      rw [hφ hy0]
      have hyexp : y⁻¹ * y ^ s = y ^ (s - 1) := by
        rw [← Real.rpow_neg_one y, ← Real.rpow_add hy0]
        ring_nf
      calc
        y⁻¹ * f y * (m g_star * y ^ s) = m g_star * ((y⁻¹ * y ^ s) * f y) := by ring
        _ = m g_star * (y ^ (s - 1) * f y) := by rw [hyexp]
    rw [hcongr]
    exact (setIntegral_Ioi_eq_Ioc_of_Icc ha fun y hy ↦ by
      rw [hsupp y hy, mul_zero, mul_zero]).symm
  rw [hIoc_eq, MeasureTheory.integral_const_mul, mellinCharacterFun_def]

/-! ### Bijection between the structure space and `ℝ` -/

private theorem mellinCharacterFun_smoothBumpOneThree_lt_of_lt {s s' : ℝ} (hlt : s < s') :
    mellinCharacterFun s smoothBumpOneThree < mellinCharacterFun s' smoothBumpOneThree := by
  have h1 := smoothBumpOneThree.integrableOn_rpow_mul_iteratedDeriv (s - 1) 0
  have h2 := smoothBumpOneThree.integrableOn_rpow_mul_iteratedDeriv (s' - 1) 0
  simp only [iteratedDeriv_zero] at h1 h2
  have hint_diff : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (x ^ (s' - 1) - x ^ (s - 1)) * smoothBumpOneThree x) (Set.Ioi 0) :=
    (h2.sub h1).congr_fun (fun x _ ↦ (sub_mul _ _ _).symm) measurableSet_Ioi
  have hdiff_pos : 0 < ∫ x : ℝ in Set.Ioi 0,
      (x ^ (s' - 1) - x ^ (s - 1)) * smoothBumpOneThree x := by
    refine setIntegral_Ioi_pos_of_Ioc hint_diff (fun x _ ↦ ?_) ?_ (fun x hx ↦ ?_)
    · rcases le_or_gt x 1 with hx1 | hx1
      · rw [smoothBumpOneThree_eq_zero_of_notMem_Ioo fun h ↦ not_lt.mpr hx1 h.1, mul_zero]
      · exact mul_nonneg
          (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)))
          (smoothBumpOneThree_nonneg x)
    · have hpow1 : ContinuousOn (fun x : ℝ ↦ x ^ (s' - 1)) (Set.Icc (3 / 2) (5 / 2)) :=
        continuousOn_id.rpow_const fun x hx ↦
          Or.inl (by rcases hx with ⟨hlo, _⟩; exact (lt_of_lt_of_le (by norm_num) hlo).ne')
      have hpow2 : ContinuousOn (fun x : ℝ ↦ x ^ (s - 1)) (Set.Icc (3 / 2) (5 / 2)) :=
        continuousOn_id.rpow_const fun x hx ↦
          Or.inl (by rcases hx with ⟨hlo, _⟩; exact (lt_of_lt_of_le (by norm_num) hlo).ne')
      exact (hpow1.sub hpow2).mul
        (smoothBumpOneThree.continuousOn.mono fun x hx ↦ by
          rcases hx with ⟨hlo, _⟩; exact lt_of_lt_of_le (by norm_num) hlo)
    · rcases hx with ⟨hlo, hhi⟩
      have hx1 : 1 < x := by linarith
      have hx3 : x < 3 := by linarith
      exact mul_pos
        (sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt hx1 (by linarith)))
        (smoothBumpOneThree_pos ⟨hx1, hx3⟩)
  have hsub_eq :
      (∫ x : ℝ in Set.Ioi 0, (x ^ (s' - 1) - x ^ (s - 1)) * smoothBumpOneThree x) =
        mellinCharacterFun s' smoothBumpOneThree - mellinCharacterFun s smoothBumpOneThree := by
    simp only [mellinCharacterFun_def, sub_mul]
    exact MeasureTheory.integral_sub h2 h1
  linarith

/-- Theorem `\label{mellinbijection}`: every character `m ∈ WeakDual.characterSpace ℝ SchwartzPos`
is uniquely of the form `mellinCharacter s` for some `s : ℝ`. -/
theorem exists_unique_mellinCharacter (m : WeakDual.characterSpace ℝ SchwartzPos) :
    ∃! s : ℝ, m = mellinCharacter s := by
  have hg_exists : ∃ g_star : SchwartzPos, m g_star ≠ 0 := by
    by_contra hall
    push Not at hall
    exact m.prop.1 (ContinuousLinearMap.ext fun g ↦ hall g)
  obtain ⟨g_star, hg_star⟩ := hg_exists
  let φ : ℝ → ℝ := fun x ↦ if hx : 0 < x then m (dilate x hx g_star) / m g_star else 0
  have hφ1 : φ 1 = 1 := by
    simp [φ, dilate_one, div_self hg_star]
  have hφ_cont : ContinuousOn φ (Set.Ioi 0) := by
    have hm_cont : Continuous (fun g : SchwartzPos ↦ m g) :=
      (WeakDual.CharacterSpace.toCLM m).cont
    have hcomp := (hm_cont.comp_continuousOn (continuousOn_dilate g_star)).div_const (m g_star)
    refine hcomp.congr fun x hx ↦ ?_
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    simp [φ, hx0]
  have hφ_mul : ∀ {x y : ℝ}, 0 < x → 0 < y → φ (y * x) = φ y * φ x := by
    intro x y hx hy
    have hxy : 0 < x * y := mul_pos hx hy
    have hyx : 0 < y * x := mul_pos hy hx
    have hconv := dilate_mellinConv_dilate hx hy g_star
    have hm_conv : m (dilate y hy g_star) * m (dilate x hx g_star) =
        m g_star * m (dilate (x * y) hxy g_star) := by
      rw [← map_mul m, ← map_mul m, hconv]
    simp only [φ, hyx, hy, hx, ↓reduceDIte]
    have hcomm : dilate (y * x) hyx g_star = dilate (x * y) hxy g_star := by
      ext u _
      simp [mul_comm]
    rw [hcomm, div_mul_div_comm, hm_conv, mul_div_mul_left _ _ hg_star]
  obtain ⟨s, hφ_rpow⟩ := exists_rpow_of_continuous_mul_Ioi hφ1 hφ_cont hφ_mul
  have hφ_eq : ∀ {y : ℝ} (hy : 0 < y), m (dilate y hy g_star) = m g_star * y ^ s := by
    intro y hy
    have h1 := hφ_rpow hy
    simp only [φ, hy, ↓reduceDIte] at h1
    rw [div_eq_iff hg_star, mul_comm] at h1
    exact h1
  have hm_eq_all : ∀ f : SchwartzPos, m f = mellinCharacterFun s f := by
    have hdense_eq : ∀ f : SchwartzPos, m (g_star * f) = m g_star * mellinCharacterFun s f := by
      have hcont_lhs : Continuous (fun f : SchwartzPos ↦ m (g_star * f)) :=
        (WeakDual.CharacterSpace.toCLM m).cont.comp
          (continuous_mellinConv.comp (continuous_const.prodMk continuous_id))
      have hcont_rhs : Continuous (fun f : SchwartzPos ↦ m g_star * mellinCharacterFun s f) := by
        have hms : Continuous (mellinCharacterFun s) := by
          have heq : mellinCharacterFun s = fun f : SchwartzPos ↦ mellinCharacterCLM s f :=
            funext fun f ↦ (mellinCharacterCLM_apply s f).symm
          rw [heq]
          exact (mellinCharacterCLM s).cont
        exact continuous_const.mul hms
      intro f
      obtain ⟨u, hu_supp, hu_tend⟩ := mem_closure_iff_seq_limit.mp (dense_hasCompactPosSupport f)
      have ht_lhs := (hcont_lhs.tendsto f).comp hu_tend
      have ht_rhs := ((hcont_rhs.tendsto f).comp hu_tend).congr fun n ↦
        (m_mul_eq_mul_mellinCharacter_of_hasCompactPosSupport m g_star hφ_eq (hu_supp n)).symm
      exact tendsto_nhds_unique ht_lhs ht_rhs
    intro f
    have hmul := hdense_eq f
    rw [map_mul m] at hmul
    exact mul_left_cancel₀ hg_star hmul
  refine ⟨s, WeakDual.CharacterSpace.ext fun f ↦ by simp only [mellinCharacter_apply, hm_eq_all f],
    fun s' hs' ↦ ?_⟩
  have hbump_eq : mellinCharacterFun s smoothBumpOneThree =
      mellinCharacterFun s' smoothBumpOneThree := by
    have h1 := DFunLike.congr_fun hs' smoothBumpOneThree
    rw [hm_eq_all smoothBumpOneThree, mellinCharacter_apply] at h1
    exact h1
  by_contra hne
  rcases lt_trichotomy s s' with hlt | heq | hgt
  · linarith [mellinCharacterFun_smoothBumpOneThree_lt_of_lt hlt]
  · exact hne heq.symm
  · linarith [mellinCharacterFun_smoothBumpOneThree_lt_of_lt hgt]

/-- The inverse map `ω : Δ(𝒮(ℝ₊), ⋆) → ℝ` sending each character `m` to the unique `s : ℝ`
with `m = m_s`. -/
noncomputable def structureSpaceToReal (m : WeakDual.characterSpace ℝ SchwartzPos) : ℝ :=
  Classical.choose (exists_unique_mellinCharacter m)

/-- Defining property of `structureSpaceToReal`: `m = mellinCharacter (structureSpaceToReal m)`. -/
theorem eq_mellinCharacter_structureSpaceToReal (m : WeakDual.characterSpace ℝ SchwartzPos) :
    m = mellinCharacter (structureSpaceToReal m) :=
  (Classical.choose_spec (exists_unique_mellinCharacter m)).1

/-- Left-inverse property `structureSpaceToReal (mellinCharacter s) = s`. -/
@[simp]
theorem structureSpaceToReal_mellinCharacter (s : ℝ) :
    structureSpaceToReal (mellinCharacter s) = s :=
  ((Classical.choose_spec (exists_unique_mellinCharacter (mellinCharacter s))).2 s rfl).symm

/-- Bijective equivalence `WeakDual.characterSpace ℝ SchwartzPos ≃ ℝ` induced by the Mellin
characters `s ↦ m_s`. -/
noncomputable def structureSpaceEquiv : WeakDual.characterSpace ℝ SchwartzPos ≃ ℝ where
  toFun := structureSpaceToReal
  invFun := mellinCharacter
  left_inv m := (eq_mellinCharacter_structureSpaceToReal m).symm
  right_inv := structureSpaceToReal_mellinCharacter

/-- Evaluation of `structureSpaceEquiv` agrees with `structureSpaceToReal`. -/
@[simp] theorem structureSpaceEquiv_apply (m : WeakDual.characterSpace ℝ SchwartzPos) :
    structureSpaceEquiv m = structureSpaceToReal m := by rfl

/-- Evaluation of `structureSpaceEquiv.symm` agrees with `mellinCharacter`. -/
@[simp] theorem structureSpaceEquiv_symm_apply (s : ℝ) :
    structureSpaceEquiv.symm s = mellinCharacter s := by rfl
end Papers.arxiv_2207_10706
