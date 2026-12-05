module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Mariconda, "Avoidance of the
   Lavrentiev gap for one-dimensional non autonomous functionals with state constraints",
   arXiv:2201.07222 (v1), https://arxiv.org/abs/2201.07222. Original paper copyright (c) 2022
   Carlo Mariconda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2201_07222.GrowthMBt

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Differentiable-Velocity Lavrentiev Gap Avoidance (Section 6, Remark 6.1(2))

This module formalizes the differentiable-velocity perspective derivative estimates and resulting
Theorem 3.2 counterparts from Section 6, Remark 6.1(2) (`Lavrentiev_1DIM_CONVEX2.tex:1587`) of
Carlo Mariconda, *Avoidance of the Lavrentiev gap for one-dimensional non autonomous functionals
with state constraints* (`arXiv:2201.07222v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.07222».perspect_hasDerivAt_of_hasFDerivAt`,
  `Papers.«arxiv-2201.07222».highSpeed_lagrangian_mul_le_of_hasFDerivAt`,
  `Papers.«arxiv-2201.07222».lowSpeed_lagrangian_mul_le_of_hasFDerivAt`:
  perspective derivative formula `d/dr [r Λ(s, z, r⁻¹ v)] = Λ(s, z, r⁻¹ v) - D_v Λ(r⁻¹ v)(r⁻¹ v)`
  and resulting high- and low-speed reparametrization estimates without radial convexity.
* `Papers.«arxiv-2201.07222».noLavrentievGapAt_oneEndpointTraj_of_hasFDerivAt`,
  `Papers.«arxiv-2201.07222».noLavrentievGapAt_rightEndpointTraj_of_hasFDerivAt`,
  `Papers.«arxiv-2201.07222».noLavrentievGapAt_twoEndpointTraj_of_hasFDerivAt`:
  differentiable-velocity counterparts of Theorem 3.2 (Claims 1 and 2, plus terminal-endpoint
  variant), replacing `(A_c)` by existence of `D_v Λ` on `Dom(Λ)` and Growth Condition `(M_B^t)`
  for `P(s, z, v) = Λ(s, z, v) - D_v Λ(s, z, v)(v)`.

## Formalization notes

In Remark 6.1(2) (`Lavrentiev_1DIM_CONVEX2.tex:1587`), the printed formula writes
`L(s, z, v) - D_v Λ(s, z, v)` for `Λ(s, z, v) - D_v Λ(s, z, v)(v)` (evaluating the Fréchet
derivative linear functional at `v`, matching the parenthetical `L(s, z, v) - v · ∇_v Λ(s, z, v)`
in the same sentence).
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07222

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Perspective Derivative and Mean-Value Speed Estimates -/

section PerspectiveDerivative

/-- Derivative of the radial perspective map `r ↦ r * (Λ (s, z, r⁻¹ • v)).toReal` at `r₀ > 0`
whenever `w ↦ (Λ (s, z, w)).toReal` is Fréchet-differentiable at `r₀⁻¹ • v` with derivative `f'`:
the derivative equals `(Λ (s, z, r₀⁻¹ • v)).toReal - f' (r₀⁻¹ • v)`. -/
theorem perspect_hasDerivAt_of_hasFDerivAt {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {s r₀ : ℝ} {z v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hr₀ : 0 < r₀)
    (hf : HasFDerivAt (fun w ↦ (Λ (s, z, w)).toReal) f' (r₀⁻¹ • v)) :
    HasDerivAt (fun r : ℝ ↦ r * (Λ (s, z, r⁻¹ • v)).toReal)
      ((Λ (s, z, r₀⁻¹ • v)).toReal - f' (r₀⁻¹ • v)) r₀ := by
  have hinv : HasDerivAt (fun r : ℝ ↦ r⁻¹) (-(r₀ ^ 2)⁻¹) r₀ := hasDerivAt_inv hr₀.ne'
  have hvel : HasDerivAt (fun r : ℝ ↦ r⁻¹ • v) (-(r₀ ^ 2)⁻¹ • v) r₀ := hinv.smul_const v
  have hcomp : HasDerivAt (fun r : ℝ ↦ (Λ (s, z, r⁻¹ • v)).toReal) (f' (-(r₀ ^ 2)⁻¹ • v)) r₀ := by
    simpa [Function.comp_def] using hf.comp_hasDerivAt r₀ hvel
  have hprod := (hasDerivAt_id' r₀).mul hcomp
  have hder : 1 * (Λ (s, z, r₀⁻¹ • v)).toReal + r₀ * f' (-(r₀ ^ 2)⁻¹ • v) =
      (Λ (s, z, r₀⁻¹ • v)).toReal - f' (r₀⁻¹ • v) := by
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hmul : r₀ * (-(r₀ ^ 2)⁻¹ * f' v) = -(r₀⁻¹ * f' v) := by
      field_simp [hr₀.ne']
    linarith
  change HasDerivAt (fun r : ℝ ↦ r * (Λ (s, z, r⁻¹ • v)).toReal)
    (1 * (Λ (s, z, r₀⁻¹ • v)).toReal + r₀ * f' (-(r₀ ^ 2)⁻¹ • v)) r₀ at hprod
  rwa [hder] at hprod

/-- Differentiable-velocity high-speed reparametrization estimate: under star-shaped velocity
domain, Fréchet differentiability of `w ↦ (Λ(s, z, w)).toReal` on `effectiveDom t T Λ`, and the
high-speed bound `P(s, z, w) ≤ M_sup` for `ν₀ ≤ ‖w‖`, we have for `ν₀ ≤ ν < ‖v‖`:
`(Λ(s, z, (ν / ‖v‖) • v)).toReal * (‖v‖ / ν) ≤ (Λ(s, z, v)).toReal + M_sup * (‖v‖ / ν - 1)`. -/
theorem highSpeed_lagrangian_mul_le_of_hasFDerivAt {t T ν₀ ν M_sup s : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {z v : EuclideanSpace ℝ (Fin n)}
    (hstar : HasStarShapedVelDom t T Λ) (hν₀ : 0 < ν₀) (hν : ν₀ ≤ ν)
    (hDiff : ∀ w : EuclideanSpace ℝ (Fin n), (s, z, w) ∈ effectiveDom t T Λ →
      HasFDerivAt (fun u ↦ (Λ (s, z, u)).toReal) (Dv w) w)
    (hMsup : ∀ w : EuclideanSpace ℝ (Fin n), ν₀ ≤ ‖w‖ → (s, z, w) ∈ effectiveDom t T Λ →
      (Λ (s, z, w)).toReal - Dv w w ≤ M_sup)
    (hv : (s, z, v) ∈ effectiveDom t T Λ) (hv_norm : ν < ‖v‖) :
    (Λ (s, z, (ν / ‖v‖) • v)).toReal * (‖v‖ / ν) ≤
      (Λ (s, z, v)).toReal + M_sup * (‖v‖ / ν - 1) := by
  obtain ⟨hs, hv_fin⟩ := mem_effectiveDom_iff.mp hv
  have hν_pos : 0 < ν := hν₀.trans_le hν
  have hv_pos : 0 < ‖v‖ := hν_pos.trans hv_norm
  let m : ℝ := ‖v‖ / ν
  have hm_gt : 1 < m := (one_lt_div hν_pos).mpr hv_norm
  let g : ℝ → ℝ := fun r ↦ r * (Λ (s, z, r⁻¹ • v)).toReal
  let g' : ℝ → ℝ := fun r ↦ (Λ (s, z, r⁻¹ • v)).toReal - Dv (r⁻¹ • v) (r⁻¹ • v)
  have hderiv_on : ∀ r ∈ Icc 1 m, HasDerivAt g (g' r) r := by
    intro r hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr.1
    have hinv_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
    have hinv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr.1
    have hfin_r : Λ (s, z, r⁻¹ • v) < ⊤ :=
      hasStarShapedVelDom_iff.mp hstar s hs z v r⁻¹ hv_fin hinv_pos hinv_le
    have hdom_r : (s, z, r⁻¹ • v) ∈ effectiveDom t T Λ := mem_effectiveDom_iff.mpr ⟨hs, hfin_r⟩
    exact perspect_hasDerivAt_of_hasFDerivAt hr_pos (hDiff (r⁻¹ • v) hdom_r)
  have hcont : ContinuousOn g (Icc 1 m) :=
    fun r hr ↦ (hderiv_on r hr).continuousAt.continuousWithinAt
  have hderiv : ∀ r ∈ Ioo 1 m, HasDerivAt g (g' r) r :=
    fun r hr ↦ hderiv_on r (Ioo_subset_Icc_self hr)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hm_gt hcont hderiv
  have hc_pos : 0 < c := zero_lt_one.trans hc_mem.1
  have hc_dom : (s, z, c⁻¹ • v) ∈ effectiveDom t T Λ :=
    mem_effectiveDom_iff.mpr ⟨hs, hasStarShapedVelDom_iff.mp hstar s hs z v c⁻¹ hv_fin
      (inv_pos.mpr hc_pos) (inv_le_one_of_one_le₀ hc_mem.1.le)⟩
  have hc_norm : ν₀ ≤ ‖c⁻¹ • v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos)]
    have hc_le : c ≤ ‖v‖ / ν := hc_mem.2.le
    have h1 : ν / ‖v‖ ≤ c⁻¹ := (le_inv_comm₀ (div_pos hν_pos hv_pos) hc_pos).mpr
      (by simpa [one_div, inv_div] using hc_le)
    calc ν₀ ≤ ν := hν
      _ = (ν / ‖v‖) * ‖v‖ := (div_mul_cancel₀ ν hv_pos.ne').symm
      _ ≤ c⁻¹ * ‖v‖ := mul_le_mul_of_nonneg_right h1 hv_pos.le
  have hslope_le : (g m - g 1) / (m - 1) ≤ M_sup := hc_eq ▸ hMsup (c⁻¹ • v) hc_norm hc_dom
  have hm_sub : 0 < m - 1 := sub_pos.mpr hm_gt
  have hdiff_le : g m - g 1 ≤ M_sup * (m - 1) := (div_le_iff₀ hm_sub).mp hslope_le
  have hgm : g m = (Λ (s, z, (ν / ‖v‖) • v)).toReal * (‖v‖ / ν) := by
    dsimp [g, m]
    rw [inv_div, mul_comm]
  have hg1 : g 1 = (Λ (s, z, v)).toReal := by simp [g]
  linarith

/-- Differentiable-velocity low-speed reparametrization estimate: for `0 < μ < 1`, if
`(s, z, μ⁻¹ • v) ∈ effectiveDom t T Λ`, `HasStarShapedVelDom t T Λ`, `w ↦ (Λ (s, z, w)).toReal`
is Fréchet-differentiable on `effectiveDom t T Λ`, and `m_inf ≤ P(s, z, r⁻¹ • v)` for all
`r ∈ Ioo μ 1`, then `μ * (Λ(s, z, μ⁻¹ • v)).toReal ≤ (Λ(s, z, v)).toReal + (-m_inf) * (1 - μ)`. -/
theorem lowSpeed_lagrangian_mul_le_of_hasFDerivAt {t T μ m_inf s : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {z v : EuclideanSpace ℝ (Fin n)}
    (hstar : HasStarShapedVelDom t T Λ) (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hDiff : ∀ w : EuclideanSpace ℝ (Fin n), (s, z, w) ∈ effectiveDom t T Λ →
      HasFDerivAt (fun u ↦ (Λ (s, z, u)).toReal) (Dv w) w)
    (hMinf : ∀ r ∈ Ioo μ 1, (s, z, r⁻¹ • v) ∈ effectiveDom t T Λ →
      m_inf ≤ (Λ (s, z, r⁻¹ • v)).toReal - Dv (r⁻¹ • v) (r⁻¹ • v))
    (hw_dom : (s, z, μ⁻¹ • v) ∈ effectiveDom t T Λ) :
    μ * (Λ (s, z, μ⁻¹ • v)).toReal ≤ (Λ (s, z, v)).toReal + (-m_inf) * (1 - μ) := by
  obtain ⟨hs, hw_fin⟩ := mem_effectiveDom_iff.mp hw_dom
  let g : ℝ → ℝ := fun r ↦ r * (Λ (s, z, r⁻¹ • v)).toReal
  let g' : ℝ → ℝ := fun r ↦ (Λ (s, z, r⁻¹ • v)).toReal - Dv (r⁻¹ • v) (r⁻¹ • v)
  have hdom_on : ∀ r ∈ Icc μ 1, (s, z, r⁻¹ • v) ∈ effectiveDom t T Λ := by
    intro r hr
    have hr_pos : 0 < r := hμ₀.trans_le hr.1
    have hscale_pos : 0 < μ / r := div_pos hμ₀ hr_pos
    have hscale_le : μ / r ≤ 1 := (div_le_one hr_pos).mpr hr.1
    have hsmul : (μ / r) • (μ⁻¹ • v) = r⁻¹ • v := by
      rw [smul_smul]
      congr 1
      field_simp [hμ₀.ne', hr_pos.ne']
    have hfin := hasStarShapedVelDom_iff.mp hstar s hs z (μ⁻¹ • v) (μ / r) hw_fin
      hscale_pos hscale_le
    rw [hsmul] at hfin
    exact mem_effectiveDom_iff.mpr ⟨hs, hfin⟩
  have hderiv_on : ∀ r ∈ Icc μ 1, HasDerivAt g (g' r) r := fun r hr ↦
    perspect_hasDerivAt_of_hasFDerivAt (hμ₀.trans_le hr.1) (hDiff (r⁻¹ • v) (hdom_on r hr))
  have hcont : ContinuousOn g (Icc μ 1) :=
    fun r hr ↦ (hderiv_on r hr).continuousAt.continuousWithinAt
  have hderiv : ∀ r ∈ Ioo μ 1, HasDerivAt g (g' r) r :=
    fun r hr ↦ hderiv_on r (Ioo_subset_Icc_self hr)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hμ₁ hcont hderiv
  have hslope_ge : m_inf ≤ (g 1 - g μ) / (1 - μ) :=
    hc_eq ▸ hMinf c hc_mem (hdom_on c (Ioo_subset_Icc_self hc_mem))
  have hsub_pos : 0 < 1 - μ := sub_pos.mpr hμ₁
  have hdiff_ge : m_inf * (1 - μ) ≤ g 1 - g μ := (le_div_iff₀ hsub_pos).mp hslope_ge
  have hgμ : g μ = μ * (Λ (s, z, μ⁻¹ • v)).toReal := rfl
  have hg1 : g 1 = (Λ (s, z, v)).toReal := by simp [g]
  linarith

end PerspectiveDerivative

/-! ### 2. Differentiable-Velocity Theorem 3.2 (Remark 6.1(2)) -/

section DiffVelTheorem32

private lemma oneEndpoint_reparam_of_hasFDerivAt_core {p t T a ν₀ M_sup : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Dv : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hS : HasConditionSOn p t T Λ) (hstar : HasStarShapedVelDom t T Λ)
    (hyW : MemW1pInterval p t T y) (hy_img : y '' Icc t T ⊆ S) (haI : a ∈ Icc t T)
    (hΛ_int : (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) < ⊤)
    (hBΨ : ∃ MΨ : ℝ, 0 ≤ MΨ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, Ψ (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ z ∈ y '' Icc t T, ContinuousOn (fun s ↦ Ψ (s, z)) (Icc t T))
    (hDiff : ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ w, (s, z, w) ∈ effectiveDom t T Λ →
      HasFDerivAt (fun u ↦ (Λ (s, z, u)).toReal) (Dv s z w) w)
    (hν₀ : 0 < ν₀)
    (hMsup : ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ w, ν₀ ≤ ‖w‖ →
      (s, z, w) ∈ effectiveDom t T Λ → (Λ (s, z, w)).toReal - Dv s z w w ≤ M_sup)
    (reparam : (ℝ → ℝ) → ℝ → ℝ)
    (hrep_ac : ∀ w, IntegrableOn w (Icc t T) volume →
      AbsolutelyContinuousOnInterval (reparam w) t T)
    (hrep_deriv : ∀ w, IntegrableOn w (Icc t T) volume →
      deriv (reparam w) =ᵐ[volume.restrict (Icc t T)] w)
    (hrep_surj : ∀ w, IntegrableOn w (Icc t T) volume →
      (∀ᵐ τ ∂volume.restrict (Icc t T), 1 ≤ w τ) → Icc t T ⊆ reparam w '' Icc t T)
    (hrep_dev : ∀ w, IntegrableOn w (Icc t T) volume →
      ∀ τ ∈ Icc t T, |reparam w τ - τ| ≤ ∫ u in Icc t T, |w u - 1|)
    (hrep_self : ∀ w, reparam w a = a) :
    ∃ ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n),
      (∀ h, IsLipschitzCurveOn t T (ySeq h) ∧ MemW1pInterval p t T (ySeq h) ∧
        ySeq h a = y a ∧ ySeq h '' Icc t T ⊆ S) ∧
      Filter.limsup (fun h ↦ factoredEnergy t T Λ Ψ (ySeq h)) atTop ≤
        factoredEnergy t T Λ Ψ y ∧
      TendstoInW1pInterval p t T ySeq y := by
  obtain ⟨hy_ac, -⟩ := memW1pInterval_iff.mp hyW
  have hy_int := hyW.integrableOn_deriv hp htT
  let u_mk := hy_int.aestronglyMeasurable.mk (deriv y)
  have hu_sm : StronglyMeasurable u_mk := hy_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hu_ae : deriv y =ᵐ[volume.restrict (Icc t T)] u_mk := hy_int.aestronglyMeasurable.ae_eq_mk
  let ν : ℕ → ℝ := fun h ↦ (h : ℝ) + 1
  have hν_ge : ∀ h, 1 ≤ ν h := fun h ↦ by dsimp [ν]; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have hν_pos : ∀ h, 0 < ν h := fun h ↦ zero_lt_one.trans_le (hν_ge h)
  have hν_top : Tendsto ν atTop atTop :=
    Filter.tendsto_atTop_mono (fun h ↦ by dsimp [ν]; linarith) tendsto_natCast_atTop_atTop
  let Sh : ℕ → Set ℝ := fun h ↦ {τ ∈ Icc t T | ν h < ‖u_mk τ‖}
  let w : ℕ → ℝ → ℝ := fun h ↦ reparamSpeed u_mk (Sh h) ∅ 1 (ν h)
  let φ : ℕ → ℝ → ℝ := fun h ↦ reparam (w h)
  have hprops := fun h ↦ reparamSpeed_props htT hy_int hu_sm hu_ae le_rfl (hν_pos h)
    MeasurableSet.empty (empty_subset _) (disjoint_empty _) (fun _ hτ ↦ False.elim hτ)
  have hw_int : ∀ h, IntegrableOn (w h) (Icc t T) volume := fun h ↦ (hprops h).2.2.1
  have hφ_ac : ∀ h, AbsolutelyContinuousOnInterval (φ h) t T := fun h ↦ hrep_ac (w h) (hw_int h)
  have hφ_deriv : ∀ h, deriv (φ h) =ᵐ[volume.restrict (Icc t T)] w h :=
    fun h ↦ hrep_deriv (w h) (hw_int h)
  have hw_ge1 : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), 1 ≤ w h τ := fun h ↦
    Filter.Eventually.of_forall fun τ ↦ (hprops h).2.2.2.2.2.2.2.2.1 τ
  have hφ_ge1 : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), 1 ≤ deriv (φ h) τ := fun h ↦
    (hφ_deriv h).mono fun τ hτ ↦ hτ.symm ▸ (hprops h).2.2.2.2.2.2.2.2.1 τ
  have hφ_pos : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv (φ h) τ := fun h ↦
    (hφ_ge1 h).mono fun _ h1 ↦ zero_lt_one.trans_le h1
  have hφ_surj : ∀ h, Icc t T ⊆ Icc (φ h t) (φ h T) := fun h ↦ by
    rw [← image_Icc_eq_of_ac_ae_deriv_pos htT (hφ_ac h) (hφ_pos h)]
    exact hrep_surj (w h) (hw_int h) (hw_ge1 h)
  have hy_speed : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), ‖deriv y τ‖ ≤ ν h * deriv (φ h) τ :=
    fun h ↦ by
      filter_upwards [(hprops h).2.2.2.2.2.2.2.2.2, hφ_deriv h] with τ h1 h2 using h2.symm ▸ h1
  let ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun h ↦ y ∘ reparamInvOn (φ h) t T
  refine ⟨ySeq, fun h ↦ ?_, ?_, ?_⟩
  · have hW := memW1pInterval_comp_reparamInvOn (p := p) htT htT hy_ac (hφ_ac h) zero_lt_one
      (hν_pos h).le (hφ_ge1 h) (hy_speed h) (hφ_surj h)
    obtain ⟨hinv, -, -, -, -⟩ := invOn_and_bijOn_reparamInvOn htT (hφ_ac h) (hφ_pos h)
    have hψa : reparamInvOn (φ h) t T a = a := by
      have h1 := hinv.1 haI; rwa [show φ h a = a from hrep_self (w h)] at h1
    exact ⟨hW.1, hW.2.1, show y (reparamInvOn (φ h) t T a) = y a by rw [hψa], hW.2.2.2.trans hy_img⟩
  · let M_high : ℝ := max M_sup 0
    have hM_high_nn : 0 ≤ M_high := le_max_right _ _
    refine factoredEnergy_reparam_bound_of_mul_bounds htT hp hBasic hS hstar hyW hu_sm hu_ae
      hΛ_int hBΨ hCΨ hν₀ hM_high_nn le_rfl zero_lt_one le_rfl le_rfl zero_lt_one hν_ge
      hν_top (fun _ ↦ MeasurableSet.empty) (fun _ ↦ empty_subset _) (fun _ ↦ disjoint_empty _)
      (fun _ _ hτ ↦ False.elim hτ) (by simp) (fun _ _ ↦ rfl) (fun _ _ hτ ↦ False.elim hτ)
      (fun _ _ hτ ↦ False.elim hτ) (fun _ _ hτ ↦ False.elim hτ) ?_ ?_ hφ_ac hφ_deriv hφ_surj
      (fun h τ hτ ↦ hrep_dev (w h) (hw_int h) τ hτ)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s₂ hs₂
      intro z hz v νh hνh hgt hfin
      have hdom : (s₂, z, v) ∈ effectiveDom t T Λ := mem_effectiveDom_iff.mpr ⟨hs₂, hfin⟩
      exact highSpeed_lagrangian_mul_le_of_hasFDerivAt hstar hν₀ hνh (hDiff s₂ hs₂ z hz)
        (fun w hw_norm hw_dom ↦ (hMsup s₂ hs₂ z hz w hw_norm hw_dom).trans (le_max_left _ _))
        hdom hgt
    · intro _
      exact Filter.Eventually.of_forall fun _ _ hμ1 _ _ ↦ (lt_irrefl (1 : ℝ) hμ1).elim
  · exact tendstoInW1pInterval_reparam htT hp hyW hu_sm hu_ae zero_lt_one le_rfl hν_pos hν_top
      (fun _ ↦ MeasurableSet.empty) (fun _ ↦ empty_subset _) (fun _ ↦ disjoint_empty _)
      (fun _ _ hτ ↦ False.elim hτ) (by simp) hφ_ac hφ_deriv hφ_surj
      (fun h τ hτ ↦ hrep_dev (w h) (hw_int h) τ hτ)

/-- Differentiable-velocity Claim 1 of Theorem 3.2 (Remark 6.1(2)): replaces radial convexity
`(A_c)` and `(B^w_{y,Λ})` by `HasStarShapedVelDom`, Fréchet differentiability `D_v Λ` on
`effectiveDom`, and `\eqref{tag:MMsupREM}` for `P(s, z, v) = Λ(s, z, v) - D_v Λ(s, z, v)(v)`. -/
theorem noLavrentievGapAt_oneEndpointTraj_of_hasFDerivAt {p t T ν₀ M_sup : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Dv : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {X : EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hS : HasConditionSOn p t T Λ) (hstar : HasStarShapedVelDom t T Λ)
    (hy : y ∈ oneEndpointTraj p t T X S)
    (hΛ_int : (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) < ⊤)
    (hBΨ : ∃ MΨ : ℝ, 0 ≤ MΨ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, Ψ (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ z ∈ y '' Icc t T, ContinuousOn (fun s ↦ Ψ (s, z)) (Icc t T))
    (hDiff : ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ w, (s, z, w) ∈ effectiveDom t T Λ →
      HasFDerivAt (fun u ↦ (Λ (s, z, u)).toReal) (Dv s z w) w)
    (hν₀ : 0 < ν₀)
    (hMsup : ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ w, ν₀ ≤ ‖w‖ →
      (s, z, w) ∈ effectiveDom t T Λ → (Λ (s, z, w)).toReal - Dv s z w w ≤ M_sup) :
    NoLavrentievGapAt p t T Λ Ψ (oneEndpointTraj p t T X S) y := by
  obtain ⟨hyW, hy_t, hy_img⟩ := mem_oneEndpointTraj_iff.mp hy
  obtain ⟨ySeq, hseq, hlim, htend⟩ := oneEndpoint_reparam_of_hasFDerivAt_core htT hp hBasic hS
    hstar hyW hy_img (left_mem_Icc.mpr htT) hΛ_int hBΨ hCΨ hDiff hν₀ hMsup (reparamFromLeft t)
    (fun _ hw ↦ absolutelyContinuousOnInterval_reparamFromLeft htT hw)
    (fun _ hw ↦ ae_deriv_reparamFromLeft htT hw)
    (fun _ hw hge ↦ subset_image_reparamFromLeft_of_one_le htT hw hge)
    (fun _ hw _ hτ ↦ abs_reparamFromLeft_sub_self_le hw hτ) (reparamFromLeft_self t)
  exact noLavrentievGapAt_iff.mpr ⟨ySeq, fun h ↦ ⟨(hseq h).1,
    mem_oneEndpointTraj_iff.mpr ⟨(hseq h).2.1, (hseq h).2.2.1.trans hy_t, (hseq h).2.2.2⟩⟩,
    hlim, htend⟩

/-- Differentiable-velocity terminal-endpoint counterpart to Theorem 3.2 Claim 1
(`rightEndpointTraj`, Remark 6.1(2)). -/
theorem noLavrentievGapAt_rightEndpointTraj_of_hasFDerivAt {p t T ν₀ M_sup : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Dv : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {Y : EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hS : HasConditionSOn p t T Λ) (hstar : HasStarShapedVelDom t T Λ)
    (hy : y ∈ rightEndpointTraj p t T Y S)
    (hΛ_int : (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) < ⊤)
    (hBΨ : ∃ MΨ : ℝ, 0 ≤ MΨ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, Ψ (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ z ∈ y '' Icc t T, ContinuousOn (fun s ↦ Ψ (s, z)) (Icc t T))
    (hDiff : ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ w, (s, z, w) ∈ effectiveDom t T Λ →
      HasFDerivAt (fun u ↦ (Λ (s, z, u)).toReal) (Dv s z w) w)
    (hν₀ : 0 < ν₀)
    (hMsup : ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ w, ν₀ ≤ ‖w‖ →
      (s, z, w) ∈ effectiveDom t T Λ → (Λ (s, z, w)).toReal - Dv s z w w ≤ M_sup) :
    NoLavrentievGapAt p t T Λ Ψ (rightEndpointTraj p t T Y S) y := by
  obtain ⟨hyW, hy_T, hy_img⟩ := mem_rightEndpointTraj_iff.mp hy
  obtain ⟨ySeq, hseq, hlim, htend⟩ := oneEndpoint_reparam_of_hasFDerivAt_core htT hp hBasic hS
    hstar hyW hy_img (right_mem_Icc.mpr htT) hΛ_int hBΨ hCΨ hDiff hν₀ hMsup (reparamFromRight T)
    (fun _ hw ↦ absolutelyContinuousOnInterval_reparamFromRight htT hw)
    (fun _ hw ↦ ae_deriv_reparamFromRight htT hw)
    (fun _ hw hge ↦ subset_image_reparamFromRight_of_one_le htT hw hge)
    (fun _ hw _ hτ ↦ abs_reparamFromRight_sub_self_le hw hτ) (reparamFromRight_self T)
  exact noLavrentievGapAt_iff.mpr ⟨ySeq, fun h ↦ ⟨(hseq h).1,
    mem_rightEndpointTraj_iff.mpr ⟨(hseq h).2.1, (hseq h).2.2.1.trans hy_T, (hseq h).2.2.2⟩⟩,
    hlim, htend⟩

private lemma twoEndpoint_slowdown_set_of_hasFDerivAt {p t T lam : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {Dv : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {y u_mk : ℝ → EuclideanSpace ℝ (Fin n)}
    (hlt : t < T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hd : IsDistanceLikeOn t T d) (hyW : MemW1pInterval p t T y)
    (hu_sm : StronglyMeasurable u_mk) (hu_ae : deriv y =ᵐ[volume.restrict (Icc t T)] u_mk)
    (hΛ_int : (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) < ⊤)
    (hlam_gt : (∫ s in Icc t T, ‖deriv y s‖) / (T - t) < lam)
    (hinf : ∀ ρ : ℝ, 0 < ρ → ∃ m_inf : ℝ,
      ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ v : EuclideanSpace ℝ (Fin n),
        ‖v‖ < lam → (s, z, v) ∈ effectiveDom t T Λ →
        ENNReal.ofReal ρ ≤ setDistLike d (s, z, v) (ambientDomCompl t T Λ) →
        m_inf ≤ (Λ (s, z, v)).toReal - Dv s z v v)
    (hDiff : ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ w, (s, z, w) ∈ effectiveDom t T Λ →
      HasFDerivAt (fun u ↦ (Λ (s, z, u)).toReal) (Dv s z w) w)
    (hDom : (∀ s ∈ Icc t T, ∀ z v, Λ (s, z, v) < ⊤) ∨
      TendstoTopAtDomBoundary t T Λ d (Icc t T ×ˢ (y '' Icc t T))) :
    ∃ (lam₁ μ m_inf M_b : ℝ) (Ω : Set ℝ),
      0 < lam₁ ∧ lam₁ < lam ∧ 0 < μ ∧ μ < 1 ∧ 0 ≤ M_b ∧
      MeasurableSet Ω ∧ Ω ⊆ Icc t T ∧ 0 < (volume Ω).toReal ∧
      ∀ τ ∈ Ω, deriv y τ = u_mk τ ∧ ‖u_mk τ‖ < μ * lam₁ ∧
        Λ (τ, y τ, μ⁻¹ • deriv y τ) < ⊤ ∧
        (Λ (τ, y τ, μ⁻¹ • deriv y τ)).toReal ≤ M_b ∧
        ∀ r ∈ Ioo μ 1, (τ, y τ, r⁻¹ • deriv y τ) ∈ effectiveDom t T Λ →
          m_inf ≤ (Λ (τ, y τ, r⁻¹ • deriv y τ)).toReal -
            Dv τ (y τ) (r⁻¹ • deriv y τ) (r⁻¹ • deriv y τ) := by
  have htT : t ≤ T := hlt.le
  have hT_pos : 0 < T - t := sub_pos.mpr hlt
  have hy_cont := hyW.continuousOn htT
  have hy_int := hyW.integrableOn_deriv hp htT
  let I_norm : ℝ := ∫ s in Icc t T, ‖deriv y s‖
  have hI_nn : 0 ≤ I_norm := integral_nonneg fun _ ↦ norm_nonneg _
  let lam₁ : ℝ := (I_norm / (T - t) + lam) / 2
  have hlam₁_gt_avg : I_norm / (T - t) < lam₁ := by dsimp [lam₁, I_norm]; linarith
  have hlam₁_lt : lam₁ < lam := by dsimp [lam₁, I_norm]; linarith
  have hlam₁_pos : 0 < lam₁ := (div_nonneg hI_nn hT_pos.le).trans_lt hlam₁_gt_avg
  have hI_lt : I_norm < lam₁ * (T - t) := (div_lt_iff₀ hT_pos).mp hlam₁_gt_avg
  let μ₀ : ℝ := (I_norm / (lam₁ * (T - t)) + 1) / 2
  have hμ₀_pos : 0 < μ₀ := by
    have : 0 ≤ I_norm / (lam₁ * (T - t)) := div_nonneg hI_nn (mul_pos hlam₁_pos hT_pos).le
    dsimp [μ₀]; linarith
  have hμ₀_lt1 : μ₀ < 1 := by
    have : I_norm / (lam₁ * (T - t)) < 1 := (div_lt_one (mul_pos hlam₁_pos hT_pos)).mpr hI_lt
    dsimp [μ₀]; linarith
  have hratio_lt_μ₀ : I_norm / (lam₁ * (T - t)) < μ₀ := by
    have : I_norm / (lam₁ * (T - t)) < 1 := (div_lt_one (mul_pos hlam₁_pos hT_pos)).mpr hI_lt
    dsimp [μ₀]; linarith
  let θ : ℝ := I_norm / (μ₀ * lam₁ * (T - t))
  have hθ_lt1 : θ < 1 := by
    rw [div_lt_one (by positivity : 0 < μ₀ * lam₁ * (T - t))]
    have h1 := (div_lt_iff₀ (mul_pos hlam₁_pos hT_pos)).mp hratio_lt_μ₀
    linarith
  have h1θ_pos : 0 < (1 - θ) * (T - t) := mul_pos (sub_pos.mpr hθ_lt1) hT_pos
  have hu_int : IntegrableOn (fun τ ↦ ‖u_mk τ‖) (Icc t T) volume :=
    hy_int.norm.congr (hu_ae.mono fun _ h ↦ by simp [h])
  have hu_eq_int : ∫ τ in Icc t T, ‖u_mk τ‖ = I_norm :=
    integral_congr_ae (hu_ae.mono fun _ h ↦ by simp [h])
  have hΩμ_vol : ∀ μ : ℝ, μ₀ ≤ μ →
      (1 - θ) * (T - t) ≤ (volume {τ ∈ Icc t T | ‖u_mk τ‖ < μ * lam₁}).toReal := by
    intro μ hμ
    have hμ_pos : 0 < μ := hμ₀_pos.trans_le hμ
    let A := {τ ∈ Icc t T | ‖u_mk τ‖ < μ * lam₁}
    let Ac := {τ ∈ Icc t T | μ * lam₁ ≤ ‖u_mk τ‖}
    have hAc_meas : MeasurableSet Ac :=
      measurableSet_Icc.inter (measurableSet_le measurable_const hu_sm.norm.measurable)
    have hAc_sub : Ac ⊆ Icc t T := fun _ h ↦ h.1
    have hAc_fin : volume Ac ≠ ⊤ := ((measure_mono hAc_sub).trans_lt measure_Icc_lt_top).ne
    have hA_fin : volume A ≠ ⊤ := ((measure_mono (fun _ h ↦ h.1 : A ⊆ Icc t T)).trans_lt
      measure_Icc_lt_top).ne
    have hmarkov : μ * lam₁ * (volume Ac).toReal ≤ I_norm := by
      have h1 := setIntegral_mono_on (integrableOn_const (hs := hAc_fin))
        (hu_int.mono_set hAc_sub) hAc_meas fun _ h ↦ h.2
      have h2 := setIntegral_mono_set hu_int (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall hAc_sub)
      rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm] at h1
      exact h1.trans (h2.trans_eq hu_eq_int)
    have hAc_le : (volume Ac).toReal ≤ θ * (T - t) := by
      have h1 : (volume Ac).toReal ≤ I_norm / (μ * lam₁) :=
        (le_div_iff₀' (mul_pos hμ_pos hlam₁_pos)).mpr hmarkov
      have h2 : I_norm / (μ * lam₁) ≤ I_norm / (μ₀ * lam₁) :=
        div_le_div_of_nonneg_left hI_nn (mul_pos hμ₀_pos hlam₁_pos)
          (mul_le_mul_of_nonneg_right hμ hlam₁_pos.le)
      have h3 : I_norm / (μ₀ * lam₁) = θ * (T - t) := by
        dsimp [θ]; field_simp [hT_pos.ne', hμ₀_pos.ne', hlam₁_pos.ne']
      exact h1.trans (h2.trans_eq h3)
    have hunion : Icc t T = A ∪ Ac := by
      ext τ; simp only [A, Ac, mem_union, mem_ofPred_eq]
      exact ⟨fun hτ ↦ (lt_or_ge ‖u_mk τ‖ (μ * lam₁)).imp (fun h ↦ ⟨hτ, h⟩) (fun h ↦ ⟨hτ, h⟩),
        fun h ↦ h.elim (·.1) (·.1)⟩
    have hdisj : Disjoint A Ac := Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans_le h2.2).false
    have hvol_sum : (T - t) = (volume A).toReal + (volume Ac).toReal := by
      have hvol : volume (Icc t T) = volume A + volume Ac := by
        rw [hunion, measure_union hdisj hAc_meas]
      have hreal := congrArg ENNReal.toReal hvol
      rw [Real.volume_Icc, ENNReal.toReal_ofReal hT_pos.le, ENNReal.toReal_add hA_fin hAc_fin]
        at hreal
      exact hreal
    linarith
  have hne_null : volume {τ ∈ Icc t T | deriv y τ ≠ u_mk τ} = 0 := by
    have h0 : (volume.restrict (Icc t T)) {τ | deriv y τ ≠ u_mk τ} = 0 := ae_iff.mp hu_ae
    rwa [Measure.restrict_apply' measurableSet_Icc, inter_comm] at h0
  have hΛ_meas := (isFactoredLagrangianOn_iff.mp hBasic).1
  let y_cut : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ y (max t (min T τ))
  have hy_cut_cont : Continuous y_cut :=
    hy_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun τ ↦ ⟨le_max_left _ _, max_le htT (min_le_left _ _)⟩
  have hy_cut_eq : ∀ τ ∈ Icc t T, y_cut τ = y τ := fun τ hτ ↦ by
    dsimp [y_cut]; rw [min_eq_right hτ.2, max_eq_right hτ.1]
  rcases hDom with hReal | hL
  · obtain ⟨N, hN_sub, hN_meas, hN_vol⟩ := exists_measurable_superset_of_null hne_null
    obtain ⟨m_inf, hm_inf⟩ := hinf 1 zero_lt_one
    have hemp : ambientDomCompl t T Λ = ∅ := by
      ext ω; simp only [mem_ambientDomCompl_iff, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; exact (hReal ω.1 h1 ω.2.1 ω.2.2).ne h2
    let A := {τ ∈ Icc t T | ‖u_mk τ‖ < μ₀ * lam₁}
    let Ω₀ := A \ N
    have hA_meas : MeasurableSet A :=
      measurableSet_Icc.inter (measurableSet_lt hu_sm.norm.measurable measurable_const)
    have hΩ₀_meas : MeasurableSet Ω₀ := hA_meas.diff hN_meas
    have hΩ₀_sub : Ω₀ ⊆ Icc t T := fun _ h ↦ h.1.1
    have hΩ₀_vol_pos : 0 < (volume Ω₀).toReal :=
      h1θ_pos.trans_le ((measure_sdiff_null hN_vol).symm ▸ hΩμ_vol μ₀ le_rfl)
    let h_fn : ℝ → ℝ≥0∞ := fun τ ↦ Λ (τ, y_cut τ, μ₀⁻¹ • u_mk τ)
    have hh_meas : Measurable h_fn :=
      hΛ_meas.comp (measurable_id.prodMk (hy_cut_cont.measurable.prodMk
        (hu_sm.measurable.const_smul μ₀⁻¹)))
    let E : ℕ → Set ℝ := fun k ↦ {τ ∈ Ω₀ | h_fn τ ≤ (k : ℝ≥0∞)}
    have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
      hΩ₀_meas.inter (measurableSet_le hh_meas measurable_const)
    have hΩ₀_cov : Ω₀ ⊆ ⋃ k : ℕ, E k := by
      intro τ hτ
      have hh_lt : h_fn τ < ⊤ := hReal τ (hΩ₀_sub hτ) _ _
      obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hh_lt.ne
      exact mem_iUnion.mpr ⟨k, hτ, hk.le⟩
    have hΩ₀_ne0 : volume Ω₀ ≠ 0 := fun h0 ↦ by
      rw [h0, ENNReal.toReal_zero] at hΩ₀_vol_pos; exact lt_irrefl 0 hΩ₀_vol_pos
    have hk_ex : ∃ k : ℕ, volume (E k) ≠ 0 := by
      by_contra! hall
      exact hΩ₀_ne0 (measure_mono_null hΩ₀_cov (measure_iUnion_null hall))
    obtain ⟨k, hk_ne0⟩ := hk_ex
    let Ω : Set ℝ := E k
    have hΩ_sub : Ω ⊆ Icc t T := fun _ h ↦ hΩ₀_sub h.1
    have hΩ_fin : volume Ω ≠ ⊤ := ((measure_mono hΩ_sub).trans_lt measure_Icc_lt_top).ne
    refine ⟨lam₁, μ₀, m_inf, (k : ℝ), Ω, hlam₁_pos, hlam₁_lt, hμ₀_pos, hμ₀_lt1,
      Nat.cast_nonneg k, hE_meas k, hΩ_sub, ENNReal.toReal_pos hk_ne0 hΩ_fin, fun τ hτ ↦ ?_⟩
    have hτI : τ ∈ Icc t T := hΩ_sub hτ
    have hτ_eq : deriv y τ = u_mk τ := by
      by_contra hne; exact hτ.1.2 (hN_sub ⟨hτI, hne⟩)
    have hτ_norm : ‖u_mk τ‖ < μ₀ * lam₁ := hτ.1.1.2
    have hle_k : Λ (τ, y τ, μ₀⁻¹ • deriv y τ) ≤ ENNReal.ofReal (k : ℝ) := by
      have h1 := hτ.2
      dsimp [h_fn] at h1
      rw [← hy_cut_eq τ hτI, hτ_eq]
      simpa only [ENNReal.ofReal_natCast] using h1
    refine ⟨hτ_eq, hτ_norm, hReal τ hτI _ _,
      ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg k) hle_k, fun r hr hdom ↦ ?_⟩
    have hr_norm : ‖r⁻¹ • deriv y τ‖ < lam := by
      have hr_pos : 0 < r := hμ₀_pos.trans hr.1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), hτ_eq]
      have h1 : r⁻¹ * ‖u_mk τ‖ < r⁻¹ * (μ₀ * lam₁) :=
        mul_lt_mul_of_pos_left hτ_norm (inv_pos.mpr hr_pos)
      have h2 : r⁻¹ * μ₀ ≤ 1 := by
        rw [inv_mul_eq_div]
        exact (div_le_one hr_pos).mpr hr.1.le
      have h3 : r⁻¹ * (μ₀ * lam₁) ≤ lam₁ := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_left hlam₁_pos.le h2
      exact (h1.trans_le h3).trans hlam₁_lt
    have hdist_top : ENNReal.ofReal 1 ≤
        setDistLike d (τ, y τ, r⁻¹ • deriv y τ) (ambientDomCompl t T Λ) := by
      rw [setDistLike_apply, hemp, image_empty, sInf_empty]; exact le_top
    exact hm_inf τ hτI (y τ) ⟨τ, hτI, rfl⟩ (r⁻¹ • deriv y τ) hr_norm hdom hdist_top
  · have hLu : TendstoTopAtDomBoundary t T Λ velDistLike (Icc t T ×ˢ (y '' Icc t T)) :=
      hL.to_velDistLike hd
    have hhy_aem : AEMeasurable (fun τ ↦ y τ) (volume.restrict (Icc t T)) :=
      (hy_cont.aestronglyMeasurable measurableSet_Icc).aemeasurable
    have hΛy_aem : AEMeasurable (fun τ ↦ Λ (τ, y τ, deriv y τ)) (volume.restrict (Icc t T)) :=
      hΛ_meas.comp_aemeasurable
        (aemeasurable_id.prodMk (hhy_aem.prodMk hy_int.aestronglyMeasurable.aemeasurable))
    let f_mk : ℝ → ℝ≥0∞ := hΛy_aem.mk (fun τ ↦ Λ (τ, y τ, deriv y τ))
    have hf_meas : Measurable f_mk := hΛy_aem.measurable_mk
    have hf_ae : (fun τ ↦ Λ (τ, y τ, deriv y τ)) =ᵐ[volume.restrict (Icc t T)] f_mk :=
      hΛy_aem.ae_eq_mk
    have hf_ne_null : volume {τ ∈ Icc t T | Λ (τ, y τ, deriv y τ) ≠ f_mk τ} = 0 := by
      have h0 : (volume.restrict (Icc t T)) {τ | Λ (τ, y τ, deriv y τ) ≠ f_mk τ} = 0 :=
        ae_iff.mp hf_ae
      rwa [Measure.restrict_apply' measurableSet_Icc, inter_comm] at h0
    obtain ⟨N, hN_sub, hN_meas, hN_vol⟩ :=
      exists_measurable_superset_of_null (measure_union_null hne_null hf_ne_null)
    let L_val : ℝ := (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)).toReal
    let r : ℝ := (L_val + 1) / (((1 - θ) / 2) * (T - t)) + 1
    have hhalf_pos : 0 < ((1 - θ) / 2) * (T - t) := by linarith
    have hr_pos : 0 < r := by
      have : 0 ≤ L_val := ENNReal.toReal_nonneg
      dsimp [r]; positivity
    have hL_div_r : L_val / r < ((1 - θ) / 2) * (T - t) := by
      rw [div_lt_iff₀ hr_pos]
      have h1 : (L_val + 1) / (((1 - θ) / 2) * (T - t)) < r := by dsimp [r]; linarith
      have h2 := (div_lt_iff₀ hhalf_pos).mp h1
      linarith
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_bound⟩ := tendstoTopAtDomBoundary_iff.mp hLu r hr_pos
    let ρ : ℝ := ρ₀ / 2
    have hρ_pos : 0 < ρ := by positivity
    let μ : ℝ := max μ₀ (lam₁ / (lam₁ + ρ))
    have hμ_ge_μ₀ : μ₀ ≤ μ := le_max_left _ _
    have hμ_ge_frac : lam₁ / (lam₁ + ρ) ≤ μ := le_max_right _ _
    have hμ_pos : 0 < μ := hμ₀_pos.trans_le hμ_ge_μ₀
    have hμ_lt1 : μ < 1 := max_lt hμ₀_lt1 ((div_lt_one (by positivity)).mpr (by linarith))
    have hμ_shift : (μ⁻¹ - 1) * lam₁ ≤ ρ := by
      have h1 : lam₁ ≤ μ * (lam₁ + ρ) := (div_le_iff₀ (by positivity)).mp hμ_ge_frac
      have h2 : μ⁻¹ * lam₁ ≤ lam₁ + ρ := (inv_mul_le_iff₀ hμ_pos).mpr (by linarith)
      linarith
    let J := {τ ∈ Icc t T | f_mk τ < ENNReal.ofReal r}
    let Jc := {τ ∈ Icc t T | ENNReal.ofReal r ≤ f_mk τ}
    have hJ_meas : MeasurableSet J :=
      measurableSet_Icc.inter (measurableSet_lt hf_meas measurable_const)
    have hJc_meas : MeasurableSet Jc :=
      measurableSet_Icc.inter (measurableSet_le measurable_const hf_meas)
    have hJc_sub : Jc ⊆ Icc t T := fun _ h ↦ h.1
    have hJc_vol_lt : (volume Jc).toReal < ((1 - θ) / 2) * (T - t) := by
      have hmark : ENNReal.ofReal r * volume Jc ≤ ∫⁻ s in Icc t T, Λ (s, y s, deriv y s) := by
        calc ENNReal.ofReal r * volume Jc
            = ∫⁻ _ in Jc, ENNReal.ofReal r := by rw [setLIntegral_const]
          _ ≤ ∫⁻ τ in Jc, f_mk τ := setLIntegral_mono' hJc_meas fun _ h ↦ h.2
          _ ≤ ∫⁻ τ in Icc t T, f_mk τ := lintegral_mono_set hJc_sub
          _ = ∫⁻ τ in Icc t T, Λ (τ, y τ, deriv y τ) := lintegral_congr_ae hf_ae.symm
      have hreal := ENNReal.toReal_mono hΛ_int.ne hmark
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr_pos.le] at hreal
      exact ((le_div_iff₀' hr_pos).mpr hreal).trans_lt hL_div_r
    let A := {τ ∈ Icc t T | ‖u_mk τ‖ < μ * lam₁}
    let Ω₀ := (A ∩ J) \ N
    have hA_meas : MeasurableSet A :=
      measurableSet_Icc.inter (measurableSet_lt hu_sm.norm.measurable measurable_const)
    have hΩ₀_meas : MeasurableSet Ω₀ := (hA_meas.inter hJ_meas).diff hN_meas
    have hΩ₀_sub : Ω₀ ⊆ Icc t T := fun _ h ↦ h.1.1.1
    have hΩ₀_vol_pos : 0 < (volume Ω₀).toReal := by
      have hvol_eq : volume Ω₀ = volume (A ∩ J) := measure_sdiff_null hN_vol
      have hA_sub_union : A ⊆ (A ∩ J) ∪ Jc := by
        intro τ hτ
        by_cases hf : f_mk τ < ENNReal.ofReal r
        · exact Or.inl ⟨hτ, hτ.1, hf⟩
        · exact Or.inr ⟨hτ.1, not_lt.mp hf⟩
      have hA_fin : volume A ≠ ⊤ := ((measure_mono (fun _ h ↦ h.1 : A ⊆ Icc t T)).trans_lt
        measure_Icc_lt_top).ne
      have hAJ_fin : volume (A ∩ J) ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt
        hA_fin.lt_top).ne
      have hJc_fin : volume Jc ≠ ⊤ := ((measure_mono hJc_sub).trans_lt measure_Icc_lt_top).ne
      have hle_enn : volume A ≤ volume (A ∩ J) + volume Jc :=
        (measure_mono hA_sub_union).trans (measure_union_le _ _)
      have hle_real := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hAJ_fin, hJc_fin⟩) hle_enn
      rw [ENNReal.toReal_add hAJ_fin hJc_fin, ← hvol_eq] at hle_real
      linarith [hΩμ_vol μ hμ_ge_μ₀]
    have hΩ₀_ray : ∀ τ ∈ Ω₀, deriv y τ = u_mk τ ∧ ‖u_mk τ‖ < μ * lam₁ ∧
        ∀ s_r ∈ Icc μ 1, (τ, y τ, s_r⁻¹ • deriv y τ) ∈ effectiveDom t T Λ ∧
          ‖s_r⁻¹ • deriv y τ‖ < lam := by
      intro τ hτ
      have hτI : τ ∈ Icc t T := hτ.1.1.1
      have hτ_eq : deriv y τ = u_mk τ := by
        by_contra hne; exact hτ.2 (hN_sub (Or.inl ⟨hτI, hne⟩))
      have hτ_f : Λ (τ, y τ, deriv y τ) = f_mk τ := by
        by_contra hne; exact hτ.2 (hN_sub (Or.inr ⟨hτI, hne⟩))
      have hτ_norm : ‖u_mk τ‖ < μ * lam₁ := hτ.1.1.2
      have hΛ_lt_r : Λ (τ, y τ, deriv y τ) < ENNReal.ofReal r := hτ_f.symm ▸ hτ.1.2.2
      have hdom_τ : (τ, y τ, deriv y τ) ∈ effectiveDom t T Λ :=
        mem_effectiveDom_iff.mpr ⟨hτI, hΛ_lt_r.trans ENNReal.ofReal_lt_top⟩
      have hdist_ρ₀ : ENNReal.ofReal ρ₀ ≤
          setDistLike velDistLike (τ, y τ, deriv y τ) (ambientDomCompl t T Λ) := by
        by_contra! hlt_d
        have hge := hρ₀_bound τ (y τ) (deriv y τ) hdom_τ hlt_d.le ⟨hτI, τ, hτI, rfl⟩
        exact (hΛ_lt_r.trans_le hge).false
      have hdy_le : ‖deriv y τ‖ ≤ lam₁ := by
        rw [hτ_eq]; exact hτ_norm.le.trans (mul_le_of_le_one_left hlam₁_pos.le hμ_lt1.le)
      refine ⟨hτ_eq, hτ_norm, fun s_r hs_r ↦ ?_⟩
      have hs_r_pos : 0 < s_r := hμ_pos.trans_le hs_r.1
      have h1_le_inv : 1 ≤ s_r⁻¹ := (one_le_inv₀ hs_r_pos).mpr hs_r.2
      have hinv_le : s_r⁻¹ ≤ μ⁻¹ := inv_anti₀ hμ_pos hs_r.1
      have hshift : ‖s_r⁻¹ • deriv y τ - deriv y τ‖ ≤ ρ₀ / 2 := by
        have heq : s_r⁻¹ • deriv y τ - deriv y τ = (s_r⁻¹ - 1) • deriv y τ := by
          rw [sub_smul, one_smul]
        have h1pos : 0 ≤ s_r⁻¹ - 1 := sub_nonneg.mpr h1_le_inv
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1pos]
        calc (s_r⁻¹ - 1) * ‖deriv y τ‖ ≤ (s_r⁻¹ - 1) * lam₁ :=
              mul_le_mul_of_nonneg_left hdy_le h1pos
          _ ≤ (μ⁻¹ - 1) * lam₁ := mul_le_mul_of_nonneg_right (sub_le_sub_right hinv_le 1)
              hlam₁_pos.le
          _ ≤ ρ := hμ_shift
          _ = ρ₀ / 2 := rfl
      obtain ⟨hdom_sr, -⟩ := wellInside_shift_mem_and_dist isDistanceLikeOn_velDistLike
        hasVelTriangleOn_velDistLike hρ₀_pos hτI hdist_ρ₀ hshift
      have hnorm_sr : ‖s_r⁻¹ • deriv y τ‖ < lam := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_r_pos), hτ_eq]
        have h1 : s_r⁻¹ * ‖u_mk τ‖ < s_r⁻¹ * (μ * lam₁) :=
          mul_lt_mul_of_pos_left hτ_norm (inv_pos.mpr hs_r_pos)
        have h2 : s_r⁻¹ * μ ≤ 1 := by
          rw [inv_mul_eq_div]; exact (div_le_one hs_r_pos).mpr hs_r.1
        have h3 : s_r⁻¹ * (μ * lam₁) ≤ lam₁ := by
          rw [← mul_assoc]; exact mul_le_of_le_one_left hlam₁_pos.le h2
        exact (h1.trans_le h3).trans hlam₁_lt
      exact ⟨hdom_sr, hnorm_sr⟩
    let h_term : ℚ → ℝ → ℝ≥0∞ := fun q τ ↦
      if μ ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 then Λ (τ, y_cut τ, (q : ℝ)⁻¹ • u_mk τ) else 0
    let h_fn : ℝ → ℝ≥0∞ := fun τ ↦ ⨆ q : ℚ, h_term q τ
    have hh_meas : Measurable h_fn := by
      refine Measurable.iSup fun q ↦ ?_
      by_cases hq : μ ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1
      · simp only [h_term, hq, and_self, ↓reduceIte]
        exact hΛ_meas.comp (measurable_id.prodMk (hy_cut_cont.measurable.prodMk
          (hu_sm.measurable.const_smul (q : ℝ)⁻¹)))
      · simp only [h_term, hq, ↓reduceIte]; exact measurable_const
    let E : ℕ → Set ℝ := fun k ↦ {τ ∈ Ω₀ | h_fn τ ≤ (k : ℝ≥0∞)}
    have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
      hΩ₀_meas.inter (measurableSet_le hh_meas measurable_const)
    have h_cont_ray : ∀ τ ∈ Ω₀,
        ContinuousOn (fun q : ℝ ↦ (Λ (τ, y_cut τ, q⁻¹ • u_mk τ)).toReal) (Icc μ 1) := by
      intro τ hτ
      have hτI : τ ∈ Icc t T := hΩ₀_sub hτ
      obtain ⟨hτ_eq, -, hray⟩ := hΩ₀_ray τ hτ
      intro q hq
      have hq_pos : 0 < q := hμ_pos.trans_le hq.1
      have hdom_q := (hray q hq).1
      have hfderiv := hDiff τ hτI (y τ) ⟨τ, hτI, rfl⟩ (q⁻¹ • deriv y τ) hdom_q
      have hvel : ContinuousAt (fun r : ℝ ↦ r⁻¹ • deriv y τ) q :=
        (continuousAt_inv₀ hq_pos.ne').smul continuousAt_const
      have hcomp : ContinuousAt (fun r : ℝ ↦ (Λ (τ, y τ, r⁻¹ • deriv y τ)).toReal) q :=
        hfderiv.continuousAt.comp_of_eq hvel rfl
      rw [hy_cut_eq τ hτI, ← hτ_eq]
      exact hcomp.continuousWithinAt
    have hΩ₀_cov : Ω₀ ⊆ ⋃ k : ℕ, E k := by
      intro τ hτ
      have hτI : τ ∈ Icc t T := hΩ₀_sub hτ
      obtain ⟨hτ_eq, -, hray⟩ := hΩ₀_ray τ hτ
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (h_cont_ray τ hτ)
      have hh_le : h_fn τ ≤ ENNReal.ofReal (max C 0) := by
        refine iSup_le fun q ↦ ?_
        by_cases hq : μ ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1
        · simp only [h_term, hq, and_self, ↓reduceIte]
          have hdom_q := (hray (q : ℝ) hq).1
          have hfin_q : Λ (τ, y_cut τ, (q : ℝ)⁻¹ • u_mk τ) < ⊤ := by
            rw [hy_cut_eq τ hτI, ← hτ_eq]; exact (mem_effectiveDom_iff.mp hdom_q).2
          rw [← ENNReal.ofReal_toReal hfin_q.ne]
          exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC (q : ℝ) hq) |>.trans
            (le_max_left C 0))
        · simp only [h_term, hq, ↓reduceIte]
          exact bot_le
      obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt
        (hh_le.trans_lt ENNReal.ofReal_lt_top).ne
      exact mem_iUnion.mpr ⟨k, hτ, hk.le⟩
    have hΩ₀_ne0 : volume Ω₀ ≠ 0 := fun h0 ↦ by
      rw [h0, ENNReal.toReal_zero] at hΩ₀_vol_pos; exact lt_irrefl 0 hΩ₀_vol_pos
    have hk_ex : ∃ k : ℕ, volume (E k) ≠ 0 := by
      by_contra! hall
      exact hΩ₀_ne0 (measure_mono_null hΩ₀_cov (measure_iUnion_null hall))
    obtain ⟨k, hk_ne0⟩ := hk_ex
    let Ω : Set ℝ := E k
    have hΩ_sub : Ω ⊆ Icc t T := fun _ h ↦ hΩ₀_sub h.1
    have hΩ_fin : volume Ω ≠ ⊤ := ((measure_mono hΩ_sub).trans_lt measure_Icc_lt_top).ne
    obtain ⟨ρ_k, hρ_k_pos, hρ_k_bound⟩ :=
      tendstoTopAtDomBoundary_iff.mp hL ((k : ℝ) + 1) (by positivity)
    obtain ⟨m_inf, hm_inf⟩ := hinf ρ_k hρ_k_pos
    refine ⟨lam₁, μ, m_inf, (k : ℝ), Ω, hlam₁_pos, hlam₁_lt, hμ_pos, hμ_lt1,
      Nat.cast_nonneg k, hE_meas k, hΩ_sub, ENNReal.toReal_pos hk_ne0 hΩ_fin, fun τ hτ ↦ ?_⟩
    have hτI : τ ∈ Icc t T := hΩ_sub hτ
    obtain ⟨hτ_eq, hτ_norm, hray⟩ := hΩ₀_ray τ hτ.1
    have hle_k : ∀ s_r ∈ Icc μ 1, Λ (τ, y τ, s_r⁻¹ • deriv y τ) ≤ ENNReal.ofReal (k : ℝ) := by
      intro s_r hs_r
      have hfin_sr := (mem_effectiveDom_iff.mp (hray s_r hs_r).1).2
      rw [← ENNReal.ofReal_toReal hfin_sr.ne]
      refine ENNReal.ofReal_le_ofReal ?_
      by_contra! hlt_k
      have hcont_at : ContinuousWithinAt
          (fun q : ℝ ↦ (Λ (τ, y_cut τ, q⁻¹ • u_mk τ)).toReal) (Icc μ 1) s_r :=
        h_cont_ray τ hτ.1 s_r hs_r
      have hpre : (fun q : ℝ ↦ (Λ (τ, y_cut τ, q⁻¹ • u_mk τ)).toReal) ⁻¹' Ioi (k : ℝ) ∈
          𝓝[Icc μ 1] s_r :=
        hcont_at (isOpen_Ioi.mem_nhds (by
          simpa only [hy_cut_eq τ hτI, ← hτ_eq, mem_Ioi] using hlt_k))
      rw [Metric.mem_nhdsWithin_iff] at hpre
      obtain ⟨ε, hε, hball⟩ := hpre
      let a : ℝ := max (s_r - ε) μ
      let b : ℝ := min (s_r + ε) 1
      have ha_lt_b : a < b := by
        dsimp [a, b]
        exact lt_min (max_lt (by linarith) (by linarith [hs_r.1]))
          (max_lt (by linarith [hs_r.2]) hμ_lt1)
      obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn ha_lt_b
      have hq_mem : (q : ℝ) ∈ Icc μ 1 :=
        ⟨(le_max_right _ _).trans hqa.le, hqb.le.trans (min_le_right _ _)⟩
      have hq_dist : dist (q : ℝ) s_r < ε := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_left (s_r - ε) μ], by linarith [min_le_left (s_r + ε) 1]⟩
      have hgt_k : (k : ℝ) < (Λ (τ, y_cut τ, (q : ℝ)⁻¹ • u_mk τ)).toReal :=
        hball ⟨mem_ball.mpr hq_dist, hq_mem⟩
      have hle_fn : Λ (τ, y_cut τ, (q : ℝ)⁻¹ • u_mk τ) ≤ (k : ℝ≥0∞) := by
        have h1 : h_term q τ ≤ h_fn τ := le_iSup (fun q' ↦ h_term q' τ) q
        have h2 : h_term q τ = Λ (τ, y_cut τ, (q : ℝ)⁻¹ • u_mk τ) := by
          simp only [h_term, hq_mem.1, hq_mem.2, and_self, ↓reduceIte]
        exact (h2 ▸ h1).trans hτ.2
      have hle_real : (Λ (τ, y_cut τ, (q : ℝ)⁻¹ • u_mk τ)).toReal ≤ k :=
        ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg k)
          (by simpa only [ENNReal.ofReal_natCast] using hle_fn)
      linarith
    have hμ_mem : μ ∈ Icc μ 1 := ⟨le_rfl, hμ_lt1.le⟩
    have hμ_le_k := hle_k μ hμ_mem
    refine ⟨hτ_eq, hτ_norm, (mem_effectiveDom_iff.mp (hray μ hμ_mem).1).2,
      ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg k) hμ_le_k, fun s_r hs_r _ ↦ ?_⟩
    have hsr_icc : s_r ∈ Icc μ 1 := Ioo_subset_Icc_self hs_r
    have hsr_dom := (hray s_r hsr_icc).1
    have hsr_norm := (hray s_r hsr_icc).2
    have hsr_dist : ENNReal.ofReal ρ_k ≤
        setDistLike d (τ, y τ, s_r⁻¹ • deriv y τ) (ambientDomCompl t T Λ) := by
      by_contra! hlt_d
      have hge := hρ_k_bound τ (y τ) (s_r⁻¹ • deriv y τ) hsr_dom hlt_d.le ⟨hτI, τ, hτI, rfl⟩
      have hlt_k1 : ENNReal.ofReal (k : ℝ) < ENNReal.ofReal ((k : ℝ) + 1) :=
        ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
      exact ((hle_k s_r hsr_icc).trans_lt hlt_k1).not_ge hge
    exact hm_inf τ hτI (y τ) ⟨τ, hτI, rfl⟩ (s_r⁻¹ • deriv y τ) hsr_norm hsr_dom hsr_dist

/-- Differentiable-velocity Claim 2 of Theorem 3.2 (Remark 6.1(2)): replaces radial convexity
`(A_c)`, `(B^w_{y,Λ})`, and `(B'_{y,Λ})` by `HasStarShapedVelDom`, Fréchet differentiability `D_v Λ`
on `effectiveDom`, and `HasGrowthConditionMBt t T Λ d y (fun ω ↦ (Λ ω).toReal - Dv ... ω.2.2)`.
Requires neither `HasVelTriangleOn` nor `(D)`. -/
theorem noLavrentievGapAt_twoEndpointTraj_of_hasFDerivAt {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {Dv : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {X Y : EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hS : HasConditionSOn p t T Λ) (hstar : HasStarShapedVelDom t T Λ)
    (hd : IsDistanceLikeOn t T d)
    (hy : y ∈ twoEndpointTraj p t T X Y S)
    (hFy : factoredEnergy t T Λ Ψ y < ⊤)
    (hBΨ : ∃ MΨ : ℝ, 0 ≤ MΨ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, Ψ (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ z ∈ y '' Icc t T, ContinuousOn (fun s ↦ Ψ (s, z)) (Icc t T))
    (hPΨ : ∃ mΨ : ℝ, 0 < mΨ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ENNReal.ofReal mΨ ≤ Ψ (s, z))
    (hDiff : ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ w, (s, z, w) ∈ effectiveDom t T Λ →
      HasFDerivAt (fun u ↦ (Λ (s, z, u)).toReal) (Dv s z w) w)
    (hMBt : HasGrowthConditionMBt t T Λ d y
      (fun ω ↦ (Λ ω).toReal - Dv ω.1 ω.2.1 ω.2.2 ω.2.2))
    (hDom : (∀ s ∈ Icc t T, ∀ z v, Λ (s, z, v) < ⊤) ∨
      TendstoTopAtDomBoundary t T Λ d (Icc t T ×ˢ (y '' Icc t T))) :
    NoLavrentievGapAt p t T Λ Ψ (twoEndpointTraj p t T X Y S) y := by
  obtain ⟨hyW, hy_t, hy_T, hy_img⟩ := mem_twoEndpointTraj_iff.mp hy
  rcases htT.eq_or_lt with rfl | hlt
  · rw [noLavrentievGapAt_iff]
    refine ⟨fun _ _ ↦ y t, fun _ ↦ ?_, ?_, ?_⟩
    · have hlip : IsLipschitzCurveOn t t (fun _ ↦ y t) :=
        isLipschitzCurveOn_iff.mpr ⟨0, (LipschitzWith.const (y t)).lipschitzOnWith⟩
      refine ⟨hlip, mem_twoEndpointTraj_iff.mpr ⟨hlip.memW1pInterval le_rfl, hy_t, hy_T, ?_⟩⟩
      rintro _ ⟨s, hs, rfl⟩
      exact hy_img ⟨t, left_mem_Icc.mpr le_rfl, rfl⟩
    · simp [factoredEnergy_apply]
    · rw [tendstoInW1pInterval_iff]; exact ⟨by simp, by simp⟩
  · obtain ⟨mΨ, hmΨ, hPΨ'⟩ := hPΨ
    have hΛ_int : (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) < ⊤ :=
      (lintegral_lagrangian_le_div_of_psi_ge (Λ := Λ) hmΨ hPΨ').trans_lt
        (ENNReal.div_lt_top hFy.ne (ENNReal.ofReal_pos.mpr hmΨ).ne')
    obtain ⟨hy_ac, -⟩ := memW1pInterval_iff.mp hyW
    have hy_int := hyW.integrableOn_deriv hp htT
    let u_mk := hy_int.aestronglyMeasurable.mk (deriv y)
    have hu_sm : StronglyMeasurable u_mk := hy_int.aestronglyMeasurable.stronglyMeasurable_mk
    have hu_ae : deriv y =ᵐ[volume.restrict (Icc t T)] u_mk := hy_int.aestronglyMeasurable.ae_eq_mk
    obtain ⟨lam, hlam_gt, hinf, ν₀, hν₀, M_sup, hMsup⟩ := hasGrowthConditionMBt_iff.mp hMBt
    obtain ⟨lam₁, μ, m_inf, M_b, Ω, hlam₁_pos, _, hμ_pos, hμ_lt1, hM_nn, hΩ_meas, hΩ_sub,
      hΩ_vol_pos, hΩ_prop⟩ :=
      twoEndpoint_slowdown_set_of_hasFDerivAt hlt hp hBasic hd hyW hu_sm hu_ae hΛ_int hlam_gt
        hinf hDiff hDom
    let I_norm : ℝ := ∫ s in Icc t T, ‖deriv y s‖
    have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ_lt1
    let N₀ : ℝ := max lam₁ (I_norm / ((1 - μ) * (volume Ω).toReal))
    let ν : ℕ → ℝ := fun h ↦ N₀ + (h : ℝ) + 1
    have hν_ge_lam : ∀ h, lam₁ ≤ ν h := fun h ↦ by
      have h1 : lam₁ ≤ N₀ := le_max_left _ _
      dsimp [ν]; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
    have hν_pos : ∀ h, 0 < ν h := fun h ↦ hlam₁_pos.trans_le (hν_ge_lam h)
    have hν_top : Tendsto ν atTop atTop :=
      Filter.tendsto_atTop_mono (fun h ↦ by
        have hN0 : 0 ≤ N₀ := hlam₁_pos.le.trans (le_max_left _ _)
        dsimp [ν]; linarith) tendsto_natCast_atTop_atTop
    let Sh : ℕ → Set ℝ := fun h ↦ {τ ∈ Icc t T | ν h < ‖u_mk τ‖}
    let ε : ℕ → ℝ := fun h ↦ ∫ τ in Sh h, (‖u_mk τ‖ / ν h - 1)
    have hε_bounds : ∀ h, 0 ≤ ε h ∧ ε h ≤ I_norm / ν h := fun h ↦ by
      have hp0 := reparamSpeed_props htT hy_int hu_sm hu_ae hμ_lt1.le (hν_pos h)
        MeasurableSet.empty (empty_subset _) (disjoint_empty _) (fun _ hτ ↦ False.elim hτ)
      exact ⟨hp0.2.2.2.1, hp0.2.2.2.2.1⟩
    have hε_div_le : ∀ h, ε h / (1 - μ) ≤ (volume Ω).toReal := fun h ↦ by
      have h1 : I_norm / ((1 - μ) * (volume Ω).toReal) ≤ ν h := by
        have hN : I_norm / ((1 - μ) * (volume Ω).toReal) ≤ N₀ := le_max_right _ _
        dsimp [ν]; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
      have h2 : I_norm / ν h ≤ (1 - μ) * (volume Ω).toReal :=
        (div_le_iff₀ (hν_pos h)).mpr ((div_le_iff₀ (mul_pos h1μ_pos hΩ_vol_pos)).mp h1 |>.trans_eq
          (mul_comm _ _))
      exact (div_le_iff₀ h1μ_pos).mpr ((hε_bounds h).2.trans (h2.trans_eq (mul_comm _ _)))
    have hSig_ex : ∀ h, ∃ Sig : Set ℝ, MeasurableSet Sig ∧ Sig ⊆ Ω ∧
        (volume Sig).toReal = ε h / (1 - μ) := fun h ↦
      exists_measurable_subset_volume_eq htT hΩ_meas hΩ_sub
        (div_nonneg (hε_bounds h).1 h1μ_pos.le) (hε_div_le h)
    choose Sig hSig_meas hSig_subΩ hSig_vol_eq using hSig_ex
    have hSig_sub : ∀ h, Sig h ⊆ Icc t T := fun h ↦ (hSig_subΩ h).trans hΩ_sub
    have hSig_disj : ∀ h, Disjoint (Sh h) (Sig h) := fun h ↦
      Set.disjoint_left.mpr fun τ hτS hτSig ↦ by
        have hlt_u : ‖u_mk τ‖ < μ * lam₁ := (hΩ_prop τ (hSig_subΩ h hτSig)).2.1
        have hle_ν : μ * lam₁ ≤ ν h := (mul_le_of_le_one_left hlam₁_pos.le hμ_lt1.le).trans
          (hν_ge_lam h)
        linarith [hτS.2]
    have hSig_speed : ∀ h, ∀ τ ∈ Sig h, ‖u_mk τ‖ ≤ μ * ν h := fun h τ hτ ↦
      (hΩ_prop τ (hSig_subΩ h hτ)).2.1.le.trans (mul_le_mul_of_nonneg_left (hν_ge_lam h) hμ_pos.le)
    have hSig_vol : Tendsto (fun h ↦ volume (Sig h)) atTop (𝓝 0) := by
      have hreal_zero : Tendsto (fun h ↦ (volume (Sig h)).toReal) atTop (𝓝 0) := by
        have hI_div_zero : Tendsto (fun h ↦ I_norm / ν h / (1 - μ)) atTop (𝓝 0) := by
          simpa using ((tendsto_const_nhds (x := I_norm)).div_atTop hν_top).div_const (1 - μ)
        refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun h ↦ ?_) hI_div_zero
        rw [hSig_vol_eq h]
        exact div_le_div_of_nonneg_right (hε_bounds h).2 h1μ_pos.le
      have hof := (ENNReal.continuous_ofReal.tendsto 0).comp hreal_zero
      simp only [ENNReal.ofReal_zero] at hof
      refine hof.congr fun h ↦ ?_
      have hfin : volume (Sig h) ≠ ⊤ := ((measure_mono (hSig_sub h)).trans_lt measure_Icc_lt_top).ne
      exact ENNReal.ofReal_toReal hfin
    let w : ℕ → ℝ → ℝ := fun h ↦ reparamSpeed u_mk (Sh h) (Sig h) μ (ν h)
    let φ : ℕ → ℝ → ℝ := fun h ↦ reparamFromLeft t (w h)
    have hprops := fun h ↦ reparamSpeed_props htT hy_int hu_sm hu_ae hμ_lt1.le (hν_pos h)
      (hSig_meas h) (hSig_sub h) (hSig_disj h) (hSig_speed h)
    have hw_int : ∀ h, IntegrableOn (w h) (Icc t T) volume := fun h ↦ (hprops h).2.2.1
    have hw_total : ∀ h, (∫ τ in Icc t T, w h τ) = T - t := fun h ↦ by
      rw [(hprops h).2.2.2.2.2.2.1, hSig_vol_eq h]
      field_simp [h1μ_pos.ne']; ring
    have hφ_ac : ∀ h, AbsolutelyContinuousOnInterval (φ h) t T :=
      fun h ↦ absolutelyContinuousOnInterval_reparamFromLeft htT (hw_int h)
    have hφ_deriv : ∀ h, deriv (φ h) =ᵐ[volume.restrict (Icc t T)] w h :=
      fun h ↦ ae_deriv_reparamFromLeft htT (hw_int h)
    have hφ_ge : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), μ ≤ deriv (φ h) τ := fun h ↦
      (hφ_deriv h).mono fun τ hτ ↦ hτ.symm ▸ (hprops h).2.2.2.2.2.2.2.2.1 τ
    have hφ_pos : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv (φ h) τ := fun h ↦
      (hφ_ge h).mono fun _ hμτ ↦ hμ_pos.trans_le hμτ
    have hy_speed : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), ‖deriv y τ‖ ≤ ν h * deriv (φ h) τ :=
      fun h ↦ by
        filter_upwards [(hprops h).2.2.2.2.2.2.2.2.2, hφ_deriv h] with τ h1 h2 using h2.symm ▸ h1
    have hφ_t : ∀ h, φ h t = t := fun h ↦ reparamFromLeft_self t (w h)
    have hφ_T : ∀ h, φ h T = T := fun h ↦ by
      dsimp [φ]
      rw [reparamFromLeft_apply, intervalIntegral.integral_of_le htT,
        ← integral_Icc_eq_integral_Ioc, hw_total h]
      ring
    have hφ_surj : ∀ h, Icc t T ⊆ Icc (φ h t) (φ h T) := fun h ↦ by rw [hφ_t h, hφ_T h]
    let ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun h ↦ y ∘ reparamInvOn (φ h) t T
    rw [noLavrentievGapAt_iff]
    refine ⟨ySeq, fun h ↦ ?_, ?_, ?_⟩
    · have hW := memW1pInterval_comp_reparamInvOn (p := p) htT htT hy_ac (hφ_ac h) hμ_pos
        (hν_pos h).le (hφ_ge h) (hy_speed h) (hφ_surj h)
      obtain ⟨hinv, -, -, -, -⟩ := invOn_and_bijOn_reparamInvOn htT (hφ_ac h) (hφ_pos h)
      have hψt : reparamInvOn (φ h) t T t = t := by
        have h1 := hinv.1 (left_mem_Icc.mpr htT); rwa [hφ_t h] at h1
      have hψT : reparamInvOn (φ h) t T T = T := by
        have h1 := hinv.1 (right_mem_Icc.mpr htT); rwa [hφ_T h] at h1
      exact ⟨hW.1, mem_twoEndpointTraj_iff.mpr ⟨hW.2.1,
        show y (reparamInvOn (φ h) t T t) = X by rw [hψt, hy_t],
        show y (reparamInvOn (φ h) t T T) = Y by rw [hψT, hy_T], hW.2.2.2.trans hy_img⟩⟩
    · let M_high : ℝ := max M_sup 0
      let C_low : ℝ := max (-m_inf) 0
      refine factoredEnergy_reparam_bound_of_mul_bounds htT hp hBasic hS hstar hyW hu_sm hu_ae
        hΛ_int hBΨ hCΨ hν₀ (le_max_right M_sup 0) (le_max_right (-m_inf) 0) hμ_pos hμ_lt1.le hM_nn
        hlam₁_pos hν_ge_lam hν_top hSig_meas hSig_sub hSig_disj hSig_speed hSig_vol
        (fun hμ1 ↦ (hμ_lt1.ne hμ1).elim)
        (fun h τ hτ ↦ (hΩ_prop τ (hSig_subΩ h hτ)).2.2.1)
        (fun h τ hτ ↦ (hΩ_prop τ (hSig_subΩ h hτ)).2.2.2.1)
        (fun h τ hτ ↦ by
          have hpτ := hΩ_prop τ (hSig_subΩ h hτ)
          rw [hpτ.1]
          exact hpτ.2.1.le.trans (mul_le_of_le_one_left hlam₁_pos.le hμ_lt1.le))
        ?_ ?_ hφ_ac hφ_deriv hφ_surj (fun h τ hτ ↦ abs_reparamFromLeft_sub_self_le (hw_int h) hτ)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s₂ hs₂
        intro z hz v νh hνh hgt hfin
        have hdom : (s₂, z, v) ∈ effectiveDom t T Λ := mem_effectiveDom_iff.mpr ⟨hs₂, hfin⟩
        exact highSpeed_lagrangian_mul_le_of_hasFDerivAt hstar hν₀ hνh (hDiff s₂ hs₂ z hz)
          (fun w hw_norm hw_dom ↦ (hMsup s₂ hs₂ z hz w hw_norm hw_dom).trans (le_max_left _ _))
          hdom hgt
      · intro h
        refine Filter.Eventually.of_forall fun τ hτSig hμ_lt _ _ ↦ ?_
        have hτΩ : τ ∈ Ω := hSig_subΩ h hτSig
        have hτI : τ ∈ Icc t T := hΩ_sub hτΩ
        have hpτ := hΩ_prop τ hτΩ
        have hw_dom : (τ, y τ, μ⁻¹ • deriv y τ) ∈ effectiveDom t T Λ :=
          mem_effectiveDom_iff.mpr ⟨hτI, hpτ.2.2.1⟩
        have hlow := lowSpeed_lagrangian_mul_le_of_hasFDerivAt hstar hμ_pos hμ_lt
          (hDiff τ hτI (y τ) ⟨τ, hτI, rfl⟩) (fun r hr hdom ↦ hpτ.2.2.2.2 r hr hdom) hw_dom
        have hneg : -m_inf ≤ C_low := le_max_left _ _
        have h1μ_nn : 0 ≤ 1 - μ := sub_nonneg.mpr hμ_lt1.le
        exact hlow.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hneg h1μ_nn))
    · exact tendstoInW1pInterval_reparam htT hp hyW hu_sm hu_ae hμ_pos hμ_lt1.le hν_pos hν_top
        hSig_meas hSig_sub hSig_disj hSig_speed hSig_vol hφ_ac hφ_deriv hφ_surj
        (fun h τ hτ ↦ abs_reparamFromLeft_sub_self_le (hw_int h) hτ)

end DiffVelTheorem32

end Papers.arxiv_2201_07222
