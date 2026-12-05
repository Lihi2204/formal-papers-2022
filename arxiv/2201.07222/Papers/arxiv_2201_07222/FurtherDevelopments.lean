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

public import Papers.arxiv_2201_07222.DiffVelGap

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Velocity-Lipschitz Growth Criterion and Sharpness Witnesses (Section 6, Remark 6.1(2))

This module formalizes the bounded well-inside velocity-Lipschitz criterion from Section 6,
Remark 6.1(2) (`Lavrentiev_1DIM_CONVEX2.tex:1587`) of Carlo Mariconda, *Avoidance of the
Lavrentiev gap for one-dimensional non autonomous functionals with state constraints*
(`arXiv:2201.07222v1`), together with sharpness and joint non-vacuity witnesses, proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.07222».bddBelow_diffVel_perspective_of_velLipschitzOn`,
  `Papers.«arxiv-2201.07222».bddBelow_diffVel_perspective_of_velLipschitzOn_realValued`,
  `Papers.«arxiv-2201.07222».hasGrowthConditionMBt_of_velLipschitzOn`,
  `Papers.«arxiv-2201.07222».noLavrentievGapAt_twoEndpointTraj_of_velLipschitzOn`:
  sufficient velocity-Lipschitz regularity criterion on bounded well-inside sets for the lower
  bound `\eqref{tag:MMinfREM}` of `(M_B^t)` and resulting differentiable-velocity Theorem 3.2
  corollary.
* `Papers.«arxiv-2201.07222».exists_smooth_bdd_velLipschitz_not_MMsup`,
  `Papers.«arxiv-2201.07222».exists_nonConvex_diffVel_witness`:
  sharpness example (`1 + sin²(v₀)`) showing bounded-set velocity Lipschitzness alone does not
  imply `\eqref{tag:MMsupREM}`, and a concrete extended-valued non-radially-convex witness jointly
  inhabiting every hypothesis of both differentiable-velocity Theorem 3.2 variants.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07222

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Velocity-Lipschitz Criterion and Sharpness Witnesses (Remark 6.1(2)) -/

section VelLipschitzAndWitnesses

/-- Lower bound `\eqref{tag:MMinfREM}` for `P(s, z, v) = (Λ(s, z, v)).toReal - D_v Λ(s, z, v)(v)`
on `ρ`-well-inside subsets of `[t, T] × K × B_{lam₁}` (`0 < lam₁ < lam`) when `HasVelTriangleOn`
holds and `w ↦ (Λ(s, z, w)).toReal` is uniformly `L`-Lipschitz on `(ρ / 2)`-well-inside subsets
of `[t, T] × K × B_{lam}`. -/
theorem bddBelow_diffVel_perspective_of_velLipschitzOn {t T lam₁ lam ρ L s : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {Dv : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {z v : EuclideanSpace ℝ (Fin n)}
    (hd : IsDistanceLikeOn t T d) (htri : HasVelTriangleOn t T d)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hLip : ∀ s' ∈ Icc t T, ∀ z' ∈ K,
      LipschitzOnWith (Real.toNNReal L) (fun w ↦ (Λ (s', z', w)).toReal)
        {w | (s', z', w) ∈ effectiveDom t T Λ ∧ ‖w‖ ≤ lam ∧
          ENNReal.ofReal (ρ / 2) ≤ setDistLike d (s', z', w) (ambientDomCompl t T Λ)})
    (hDiff : (s, z, v) ∈ effectiveDom t T Λ →
      HasFDerivAt (fun u ↦ (Λ (s, z, u)).toReal) (Dv s z v) v)
    (hv : (s, z, v) ∈ effectiveDom t T Λ) (hz : z ∈ K) (hv_norm : ‖v‖ ≤ lam₁)
    (hv_dist : ENNReal.ofReal ρ ≤ setDistLike d (s, z, v) (ambientDomCompl t T Λ)) :
    -(L * lam₁) ≤ (Λ (s, z, v)).toReal - Dv s z v v := by
  have hs : s ∈ Icc t T := (mem_effectiveDom_iff.mp hv).1
  have hΛ_nn : 0 ≤ (Λ (s, z, v)).toReal := ENNReal.toReal_nonneg
  by_cases hv0 : v = 0
  · subst hv0; simp only [map_zero, sub_zero]; linarith [mul_nonneg hL hlam₁.le]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let δ : ℝ := min ((lam - lam₁) / lam₁) (ρ / (2 * lam₁))
    have hδ_pos : 0 < δ :=
      lt_min (div_pos (sub_pos.mpr hlam) hlam₁) (div_pos hρ (by positivity))
    have hf := hDiff hv
    have hline : HasDerivAt (fun τ : ℝ ↦ (Λ (s, z, (1 + τ) • v)).toReal) (Dv s z v v) 0 := by
      have hγ : HasDerivAt (fun τ : ℝ ↦ v + τ • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add v
      have hfc : HasFDerivAt (fun u ↦ (Λ (s, z, u)).toReal) (Dv s z v) (v + (0 : ℝ) • v) := by
        simpa using hf
      have hres := hfc.comp_hasDerivAt 0 hγ
      have hfun : ((fun u ↦ (Λ (s, z, u)).toReal) ∘ fun τ : ℝ ↦ v + τ • v) =
          fun τ : ℝ ↦ (Λ (s, z, (1 + τ) • v)).toReal := by
        ext τ; simp only [Function.comp_apply]; congr 3; rw [add_smul, one_smul]
      exact hfun ▸ hres
    have hmem₀ : (1 + 0 : ℝ) • v ∈ {w | (s, z, w) ∈ effectiveDom t T Λ ∧ ‖w‖ ≤ lam ∧
        ENNReal.ofReal (ρ / 2) ≤ setDistLike d (s, z, w) (ambientDomCompl t T Λ)} := by
      rw [add_zero, one_smul]
      exact ⟨hv, hv_norm.trans hlam.le,
        (ENNReal.ofReal_le_ofReal (by linarith : ρ / 2 ≤ ρ)).trans hv_dist⟩
    have hseq_pos : Tendsto (fun k : ℕ ↦ δ / ((k : ℝ) + 1)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall fun k ↦ div_pos hδ_pos (by positivity))
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hslope_le : Dv s z v v ≤ L * ‖v‖ := by
      refine le_of_tendsto ((hline.tendsto_slope_zero_right).comp hseq_pos)
        (Filter.Eventually.of_forall fun k ↦ ?_)
      let τ : ℝ := δ / ((k : ℝ) + 1)
      have hτ_pos : 0 < τ := div_pos hδ_pos (by positivity)
      have hτ_le_δ : τ ≤ δ :=
        div_le_self hδ_pos.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      have hshift_norm : ‖(1 + τ) • v - v‖ ≤ ρ / 2 := by
        have heq : (1 + τ) • v - v = τ • v := by rw [add_smul, one_smul, add_sub_cancel_left]
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hτ_pos]
        have hδ_rho : δ * (2 * lam₁) ≤ ρ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
        nlinarith [mul_le_mul_of_nonneg_left hv_norm hτ_pos.le]
      obtain ⟨hdom_τ, hdist_τ⟩ := wellInside_shift_mem_and_dist hd htri hρ hs hv_dist hshift_norm
      have hnorm_τ : ‖(1 + τ) • v‖ ≤ lam := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have hδ_lam : δ * lam₁ ≤ lam - lam₁ := (le_div_iff₀ hlam₁).mp (min_le_left _ _)
        nlinarith [mul_le_mul_of_nonneg_left hv_norm (by linarith : 0 ≤ 1 + τ)]
      have hmem_τ : (1 + τ) • v ∈ {w | (s, z, w) ∈ effectiveDom t T Λ ∧ ‖w‖ ≤ lam ∧
          ENNReal.ofReal (ρ / 2) ≤ setDistLike d (s, z, w) (ambientDomCompl t T Λ)} :=
        ⟨hdom_τ, hnorm_τ, hdist_τ⟩
      have hdist_lip := (hLip s hs z hz).dist_le_mul _ hmem_τ _ hmem₀
      rw [Real.dist_eq, add_zero, one_smul, Real.coe_toNNReal L hL, dist_eq_norm] at hdist_lip
      have hdiff_eq : (1 + τ) • v - v = τ • v := by rw [add_smul, one_smul, add_sub_cancel_left]
      rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hτ_pos] at hdist_lip
      have hle_abs := (le_abs_self _).trans hdist_lip
      simp only [Function.comp_apply, zero_add, add_zero, one_smul, smul_eq_mul]
      rw [inv_mul_le_iff₀ hτ_pos]
      nlinarith
    have hDv_le : Dv s z v v ≤ L * lam₁ := hslope_le.trans (mul_le_mul_of_nonneg_left hv_norm hL)
    linarith

/-- Real-valued counterpart of `bddBelow_diffVel_perspective_of_velLipschitzOn`: when `Λ` is
finite everywhere on `[t, T] × ℝⁿ × ℝⁿ`, `HasVelTriangleOn` is unnecessary. -/
theorem bddBelow_diffVel_perspective_of_velLipschitzOn_realValued {t T lam₁ lam L s : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Dv : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {z v : EuclideanSpace ℝ (Fin n)}
    (hΛ_real : ∀ s' ∈ Icc t T, ∀ z' w, Λ (s', z', w) < ⊤)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam) (hL : 0 ≤ L)
    (hLip : ∀ s' ∈ Icc t T, ∀ z' ∈ K,
      LipschitzOnWith (Real.toNNReal L) (fun w ↦ (Λ (s', z', w)).toReal) (Metric.closedBall 0 lam))
    (hDiff : s ∈ Icc t T → HasFDerivAt (fun u ↦ (Λ (s, z, u)).toReal) (Dv s z v) v)
    (hs : s ∈ Icc t T) (hz : z ∈ K) (hv_norm : ‖v‖ ≤ lam₁) :
    -(L * lam₁) ≤ (Λ (s, z, v)).toReal - Dv s z v v := by
  refine bddBelow_diffVel_perspective_of_velLipschitzOn isDistanceLikeOn_velDistLike
    hasVelTriangleOn_velDistLike hlam₁ hlam zero_lt_one hL
    (fun s' hs' z' hz' ↦ (hLip s' hs' z' hz').mono fun w hw ↦
      mem_closedBall_zero_iff.mpr hw.2.1)
    (fun hdom ↦ hDiff (mem_effectiveDom_iff.mp hdom).1)
    (mem_effectiveDom_iff.mpr ⟨hs, hΛ_real s hs z v⟩) hz hv_norm ?_
  have hemp : ambientDomCompl t T Λ = ∅ := by
    ext ω; simp only [mem_ambientDomCompl_iff, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2; exact (hΛ_real ω.1 h1 ω.2.1 ω.2.2).ne h2
  rw [setDistLike_apply, hemp, image_empty, sInf_empty]; exact le_top

/-- Derivation of Growth Condition `(M_B^t)` along `y` for
`P(s, z, v) = (Λ(s, z, v)).toReal - Dv s z v v` from Fréchet differentiability, uniform velocity
Lipschitzness on bounded well-inside sets, and the high-velocity upper bound `\eqref{tag:MMsupREM}`
(Section 6, Remark 6.1(2)). -/
theorem hasGrowthConditionMBt_of_velLipschitzOn {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {Dv : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (htT : t ≤ T)
    (hd : IsDistanceLikeOn t T d)
    (htri : (∀ s ∈ Icc t T, ∀ z v, Λ (s, z, v) < ⊤) ∨ HasVelTriangleOn t T d)
    (hDiff : ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ w, (s, z, w) ∈ effectiveDom t T Λ →
      HasFDerivAt (fun u ↦ (Λ (s, z, u)).toReal) (Dv s z w) w)
    (hLip : ∃ lam : ℝ, (∫ s in Icc t T, ‖deriv y s‖) / (T - t) < lam ∧
      ∀ B, B ⊆ Icc t T ×ˢ ((y '' Icc t T) ×ˢ Metric.closedBall 0 lam) →
        IsWellInsideDom t T Λ d B → ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T,
          LipschitzOnWith (Real.toNNReal L) (fun w ↦ (Λ (s, z, w)).toReal)
            {w | (s, z, w) ∈ B})
    (hMsup : ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M_sup : ℝ,
      ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ w, ν₀ ≤ ‖w‖ →
        (s, z, w) ∈ effectiveDom t T Λ → (Λ (s, z, w)).toReal - Dv s z w w ≤ M_sup) :
    HasGrowthConditionMBt t T Λ d y (fun ω ↦ (Λ ω).toReal - Dv ω.1 ω.2.1 ω.2.2 ω.2.2) := by
  obtain ⟨lam, hlam_gt, hLip_bdd⟩ := hLip
  have havg_nn : 0 ≤ (∫ s in Icc t T, ‖deriv y s‖) / (T - t) :=
    div_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (sub_nonneg.mpr htT)
  let lam₁ : ℝ := ((∫ s in Icc t T, ‖deriv y s‖) / (T - t) + lam) / 2
  have hlam₁_gt : (∫ s in Icc t T, ‖deriv y s‖) / (T - t) < lam₁ := by dsimp [lam₁]; linarith
  have hlam₁_lt : lam₁ < lam := by dsimp [lam₁]; linarith
  have hlam₁_pos : 0 < lam₁ := havg_nn.trans_lt hlam₁_gt
  refine hasGrowthConditionMBt_iff.mpr ⟨lam₁, hlam₁_gt, fun ρ hρ ↦ ?_, hMsup⟩
  let B : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {ω | ω ∈ effectiveDom t T Λ ∧ ω.2.1 ∈ y '' Icc t T ∧ ‖ω.2.2‖ ≤ lam ∧
      ENNReal.ofReal (ρ / 2) ≤ setDistLike d ω (ambientDomCompl t T Λ)}
  have hB_sub : B ⊆ Icc t T ×ˢ ((y '' Icc t T) ×ˢ Metric.closedBall 0 lam) := fun _ hω ↦
    ⟨(mem_effectiveDom_iff.mp hω.1).1, hω.2.1, mem_closedBall_zero_iff.mpr hω.2.2.1⟩
  have hB_well : IsWellInsideDom t T Λ d B :=
    isWellInsideDom_iff.mpr ⟨fun _ hω ↦ hω.1, ρ / 2, half_pos hρ, fun _ hω ↦ hω.2.2.2⟩
  obtain ⟨L, hL, hL_lip⟩ := hLip_bdd B hB_sub hB_well
  rcases htri with hReal | htri_d
  · refine ⟨-(L * lam₁), fun s hs z hz v hv_lt _ _ ↦ ?_⟩
    exact bddBelow_diffVel_perspective_of_velLipschitzOn_realValued hReal hlam₁_pos hlam₁_lt hL
      (fun s' hs' z' hz' ↦ (hL_lip s' hs' z' hz').mono fun w hw ↦ by
        have hemp : ambientDomCompl t T Λ = ∅ := by
          ext ω; simp only [mem_ambientDomCompl_iff, mem_empty_iff_false, iff_false, not_and]
          intro h1 h2; exact (hReal ω.1 h1 ω.2.1 ω.2.2).ne h2
        refine ⟨mem_effectiveDom_iff.mpr ⟨hs', hReal s' hs' z' w⟩, hz',
          mem_closedBall_zero_iff.mp hw, ?_⟩
        rw [setDistLike_apply, hemp, image_empty, sInf_empty]; exact le_top)
      (fun hs' ↦ hDiff s hs' z hz v (mem_effectiveDom_iff.mpr ⟨hs', hReal s hs' z v⟩))
      hs hz hv_lt.le
  · refine ⟨-(L * lam₁), fun s hs z hz v hv_lt hdom hdist ↦ ?_⟩
    exact bddBelow_diffVel_perspective_of_velLipschitzOn hd htri_d hlam₁_pos hlam₁_lt hρ hL
      (fun s' hs' z' hz' ↦ (hL_lip s' hs' z' hz').mono fun w hw ↦ ⟨hw.1, hz', hw.2.1, hw.2.2⟩)
      (hDiff s hs z hz v) hdom hz hv_lt.le hdist

/-- Differentiable-velocity Claim 2 of Theorem 3.2 via the bounded well-inside velocity Lipschitz
criterion (Section 6, Remark 6.1(2)). -/
theorem noLavrentievGapAt_twoEndpointTraj_of_velLipschitzOn {p t T : ℝ} {n : ℕ}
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
    (htri : (∀ s ∈ Icc t T, ∀ z v, Λ (s, z, v) < ⊤) ∨ HasVelTriangleOn t T d)
    (hy : y ∈ twoEndpointTraj p t T X Y S)
    (hFy : factoredEnergy t T Λ Ψ y < ⊤)
    (hBΨ : ∃ MΨ : ℝ, 0 ≤ MΨ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, Ψ (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ z ∈ y '' Icc t T, ContinuousOn (fun s ↦ Ψ (s, z)) (Icc t T))
    (hPΨ : ∃ mΨ : ℝ, 0 < mΨ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ENNReal.ofReal mΨ ≤ Ψ (s, z))
    (hDiff : ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ w, (s, z, w) ∈ effectiveDom t T Λ →
      HasFDerivAt (fun u ↦ (Λ (s, z, u)).toReal) (Dv s z w) w)
    (hLip : ∃ lam : ℝ, (∫ s in Icc t T, ‖deriv y s‖) / (T - t) < lam ∧
      ∀ B, B ⊆ Icc t T ×ˢ ((y '' Icc t T) ×ˢ Metric.closedBall 0 lam) →
        IsWellInsideDom t T Λ d B → ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T,
          LipschitzOnWith (Real.toNNReal L) (fun w ↦ (Λ (s, z, w)).toReal)
            {w | (s, z, w) ∈ B})
    (hMsup : ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M_sup : ℝ,
      ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ w, ν₀ ≤ ‖w‖ →
        (s, z, w) ∈ effectiveDom t T Λ → (Λ (s, z, w)).toReal - Dv s z w w ≤ M_sup)
    (hDom : (∀ s ∈ Icc t T, ∀ z v, Λ (s, z, v) < ⊤) ∨
      TendstoTopAtDomBoundary t T Λ d (Icc t T ×ˢ (y '' Icc t T))) :
    NoLavrentievGapAt p t T Λ Ψ (twoEndpointTraj p t T X Y S) y :=
  noLavrentievGapAt_twoEndpointTraj_of_hasFDerivAt htT hp hBasic hS hstar hd hy hFy hBΨ hCΨ hPΨ
    hDiff (hasGrowthConditionMBt_of_velLipschitzOn htT hd htri hDiff hLip hMsup) hDom

private def velCoordCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 fun _ : Fin 1 ↦ ℝ)

/-- Sharpness counterexample illustrating why bounded-set velocity Lipschitzness alone does not
imply the high-velocity upper bound `\eqref{tag:MMsupREM}` of `(M_B^t)` without radial convexity:
on `[0, 1] × ℝ × ℝ`, `Λ(s, z, v) = 1 + sin²(v₀)` is smooth, globally `2`-Lipschitz in `v`, and
bounded in `[1, 2]`, yet `P(s, z, v) = Λ - D_v Λ(v) = 1 + sin²(v₀) - v₀ sin(2v₀)` is unbounded
above as `v₀ → +∞`. -/
theorem exists_smooth_bdd_velLipschitz_not_MMsup :
    ∃ (Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
      (Ψ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
      (Dv : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ),
      IsFactoredLagrangianOn 0 1 Λ Ψ ∧
      HasConditionSOn 1 0 1 Λ ∧
      HasStarShapedVelDom 0 1 Λ ∧
      (∀ s z w, HasFDerivAt (fun u ↦ (Λ (s, z, u)).toReal) (Dv s z w) w) ∧
      (∀ s z, LipschitzWith 2 (fun u ↦ (Λ (s, z, u)).toReal)) ∧
      (∀ ω, 1 ≤ (Λ ω).toReal ∧ (Λ ω).toReal ≤ 2) ∧
      ¬ ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M_sup : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z w,
        ν₀ ≤ ‖w‖ → (s, z, w) ∈ effectiveDom 0 1 Λ → (Λ (s, z, w)).toReal - Dv s z w w ≤ M_sup := by
  let Λ₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (1 + (Real.sin (p.2 0)) ^ 2)
  let Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun ω ↦ Λ₀ ω.2
  let Ψ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun _ ↦ 1
  let Dv : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := fun _ _ w ↦
    (2 * Real.sin (w 0) * Real.cos (w 0)) • velCoordCLM
  have hΛ_toReal : ∀ ω, (Λ ω).toReal = 1 + (Real.sin (ω.2.2 0)) ^ 2 := fun ω ↦ by
    dsimp [Λ, Λ₀]; exact ENNReal.toReal_ofReal (by positivity)
  have hΛ₀_cont : Continuous Λ₀ :=
    ENNReal.continuous_ofReal.comp
      (continuous_const.add ((Real.continuous_sin.comp
        ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 fun _ : Fin 1 ↦ ℝ) |>.comp
          continuous_snd)).pow 2))
  refine ⟨Λ, Ψ, Dv, ?_, hasConditionSOn_of_autonomous (Λ₀ := Λ₀) fun _ _ _ ↦ rfl, ?_, ?_, ?_, ?_,
    ?_⟩
  · exact isFactoredLagrangianOn_iff.mpr
      ⟨(hΛ₀_cont.comp continuous_snd).measurable, measurable_const, fun _ _ _ _ _ _ ↦ Iff.rfl⟩
  · refine hasStarShapedVelDom_iff.mpr fun s hs z v r _ _ _ ↦ ?_
    dsimp [Λ, Λ₀]; exact ENNReal.ofReal_lt_top
  · intro s z w
    have hsin : HasDerivAt (fun x : ℝ ↦ 1 + (Real.sin x) ^ 2)
        (2 * Real.sin (w 0) * Real.cos (w 0)) (w 0) := by
      have h1 := ((Real.hasDerivAt_sin (w 0)).pow 2).const_add 1
      simpa [mul_assoc, mul_comm, mul_left_comm] using h1
    have hcomp := hsin.comp_hasFDerivAt w velCoordCLM.hasFDerivAt
    have hfun : (fun u ↦ (Λ (s, z, u)).toReal) = fun u ↦ 1 + (Real.sin (u 0)) ^ 2 := by
      ext u; exact hΛ_toReal (s, z, u)
    rw [hfun]
    exact hcomp
  · intro s z
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [NNReal.coe_ofNat, Real.dist_eq, hΛ_toReal, hΛ_toReal]
    have hdiff : 1 + (Real.sin (u 0)) ^ 2 - (1 + (Real.sin (v 0)) ^ 2) =
        (Real.sin (u 0) - Real.sin (v 0)) * (Real.sin (u 0) + Real.sin (v 0)) := by ring
    rw [hdiff, abs_mul]
    have hsin_le : |Real.sin (u 0) - Real.sin (v 0)| ≤ |u 0 - v 0| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (u 0) (v 0)
    have hcoord_le : |u 0 - v 0| ≤ dist u v := by
      simpa [dist_eq_norm] using PiLp.norm_apply_le (u - v) 0
    have hsum_le : |Real.sin (u 0) + Real.sin (v 0)| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one (u 0), Real.abs_sin_le_one (v 0)])
    calc |Real.sin (u 0) - Real.sin (v 0)| * |Real.sin (u 0) + Real.sin (v 0)|
        ≤ dist u v * 2 := mul_le_mul (hsin_le.trans hcoord_le) hsum_le (abs_nonneg _) dist_nonneg
      _ = 2 * dist u v := mul_comm _ _
  · intro ω
    rw [hΛ_toReal]
    exact ⟨by linarith [sq_nonneg (Real.sin (ω.2.2 0))],
      by nlinarith [Real.sin_le_one (ω.2.2 0), Real.neg_one_le_sin (ω.2.2 0)]⟩
  · rintro ⟨ν₀, hν₀, M_sup, hM⟩
    let k : ℕ := Nat.ceil (max ν₀ M_sup + 2) + 1
    let x : ℝ := 2 * (k : ℝ) * Real.pi - Real.pi / 4
    have hk_ge : max ν₀ M_sup + 2 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by norm_cast; omega)
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by linarith [le_max_left ν₀ M_sup]
    have hx_gt : max ν₀ M_sup + 2 < x := by
      dsimp [x]
      nlinarith
    let w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 x
    have hx_pos : 0 < x := by linarith [le_max_left ν₀ M_sup]
    have hw_norm : ‖w‖ = x := by simp [w, abs_of_pos hx_pos]
    have hw_ge : ν₀ ≤ ‖w‖ := by rw [hw_norm]; linarith [le_max_left ν₀ M_sup]
    have hw_dom : (0, 0, w) ∈ effectiveDom 0 1 Λ := by
      rw [mem_effectiveDom_iff]; refine ⟨by norm_num, ?_⟩
      dsimp [Λ, Λ₀]; exact ENNReal.ofReal_lt_top
    have hbound := hM 0 (by norm_num) 0 w hw_ge hw_dom
    have hsin2 : 2 * Real.sin x * Real.cos x = -1 := by
      have h1 : 2 * Real.sin x * Real.cos x = Real.sin (2 * x) := (Real.sin_two_mul x).symm
      have h2 : 2 * x = -(Real.pi / 2) + (2 * k : ℕ) * (2 * Real.pi) := by
        dsimp [x]; push_cast; ring
      rw [h1, h2, Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
    have hw0 : w 0 = x := by simp [w]
    have hDv_val : Dv 0 0 w w = -x := by
      dsimp [Dv]
      rw [smul_apply, smul_eq_mul]
      have hvw : velCoordCLM w = x := hw0
      have hw0_lp : w.ofLp 0 = x := hw0
      rw [hvw, hw0_lp, hsin2]
      ring
    rw [hΛ_toReal, hDv_val] at hbound
    linarith [sq_nonneg (Real.sin (w 0)), le_max_right ν₀ M_sup]

/-- Concrete non-radially-convex, extended-valued witness jointly inhabiting every hypothesis of
`noLavrentievGapAt_twoEndpointTraj_of_hasFDerivAt` and
`noLavrentievGapAt_twoEndpointTraj_of_velLipschitzOn`: on `[0, 1] × ℝ¹ × ℝ¹`,
`Λ(s, z, v) = (1 - ‖z‖)⁻¹ + ‖v‖² / (1 + ‖v‖²)` for `‖z‖ < 1` and `⊤` otherwise, with `Ψ ≡ 1`,
`d = euclidDistLike`, and `y ≡ 0`. -/
theorem exists_nonConvex_diffVel_witness :
    ∃ (Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
      (Ψ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
      (Dv : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ),
      let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
      IsFactoredLagrangianOn 0 1 Λ Ψ ∧
      HasConditionSOn 1 0 1 Λ ∧
      HasStarShapedVelDom 0 1 Λ ∧
      HasVelTriangleOn (n := 1) 0 1 euclidDistLike ∧
      ¬ IsRadiallyConvexVelOn 0 1 Λ ∧
      y ∈ twoEndpointTraj 1 0 1 0 0 Set.univ ∧
      factoredEnergy 0 1 Λ Ψ y < ⊤ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ y '' Icc (0 : ℝ) 1, ∀ w, (s, z, w) ∈ effectiveDom 0 1 Λ →
        HasFDerivAt (fun u ↦ (Λ (s, z, u)).toReal) (Dv s z w) w) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ y '' Icc (0 : ℝ) 1,
        LipschitzWith 2 (fun w ↦ (Λ (s, z, w)).toReal)) ∧
      HasGrowthConditionMBt 0 1 Λ euclidDistLike y
        (fun ω ↦ (Λ ω).toReal - Dv ω.1 ω.2.1 ω.2.2 ω.2.2) ∧
      TendstoTopAtDomBoundary 0 1 Λ euclidDistLike (Icc (0 : ℝ) 1 ×ˢ (y '' Icc (0 : ℝ) 1)) ∧
      NoLavrentievGapAt 1 0 1 Λ Ψ (twoEndpointTraj 1 0 1 0 0 Set.univ) y := by
  let f₁ : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun z ↦
    if ‖z‖ < 1 then ENNReal.ofReal (1 - ‖z‖)⁻¹ else ⊤
  let f₂ : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun v ↦
    ENNReal.ofReal (‖v‖ ^ 2 / (1 + ‖v‖ ^ 2))
  let Λ₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun p ↦
    if ‖p.1‖ < 1 then ENNReal.ofReal ((1 - ‖p.1‖)⁻¹ + ‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2)) else ⊤
  let Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun ω ↦ Λ₀ ω.2
  let Ψ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun _ ↦ 1
  let Dv : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := fun _ _ w ↦
    (2 / (1 + ‖w‖ ^ 2) ^ 2) • innerSL ℝ w
  let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hΛ₀_eq : ∀ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      Λ₀ p = f₁ p.1 + f₂ p.2 := fun p ↦ by
    dsimp [Λ₀, f₁, f₂]
    by_cases hz : ‖p.1‖ < 1
    · simp only [hz, ↓reduceIte]
      exact ENNReal.ofReal_add (inv_nonneg.mpr (sub_pos.mpr hz).le) (by positivity)
    · simp only [hz, ↓reduceIte, top_add]
  have hf₁_lsc : LowerSemicontinuous f₁ := by
    refine lowerSemicontinuous_iff_isOpen_preimage.mpr fun r ↦ ?_
    rcases eq_or_ne r ⊤ with rfl | hr_ne
    · have hemp : f₁ ⁻¹' Ioi ⊤ = ∅ := by ext z; simp
      rw [hemp]; exact isOpen_empty
    · have hpre : f₁ ⁻¹' Ioi r = {z | r.toReal * (1 - ‖z‖) < 1} := by
        ext z
        simp only [mem_preimage, mem_Ioi, mem_ofPred_eq]
        dsimp [f₁]
        by_cases hz : ‖z‖ < 1
        · simp only [hz, ↓reduceIte]
          have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz
          rw [ENNReal.lt_ofReal_iff_toReal_lt hr_ne, inv_eq_one_div, lt_div_iff₀ h1z, mul_comm]
        · simp only [hz, ↓reduceIte]
          have h1z : 1 - ‖z‖ ≤ 0 := sub_nonpos.mpr (not_lt.mp hz)
          have hmul : r.toReal * (1 - ‖z‖) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg h1z
          exact ⟨fun _ ↦ hmul.trans_lt zero_lt_one, fun _ ↦ lt_top_iff_ne_top.mpr hr_ne⟩
      rw [hpre]
      exact isOpen_lt (continuous_const.mul (continuous_const.sub continuous_norm)) continuous_const
  have hf₂_cont : Continuous f₂ :=
    ENNReal.continuous_ofReal.comp ((continuous_norm.pow 2).div
      (continuous_const.add (continuous_norm.pow 2)) fun v ↦ by positivity)
  have hΛ₀_lsc : LowerSemicontinuous Λ₀ := by
    have hfun : Λ₀ = fun p ↦ f₁ p.1 + f₂ p.2 := funext hΛ₀_eq
    rw [hfun]
    exact (hf₁_lsc.comp continuous_fst).add (hf₂_cont.comp continuous_snd).lowerSemicontinuous
  have hBasic : IsFactoredLagrangianOn 0 1 Λ Ψ :=
    isFactoredLagrangianOn_iff.mpr
      ⟨hΛ₀_lsc.measurable.comp measurable_snd, measurable_const, fun _ _ _ _ _ _ ↦ Iff.rfl⟩
  have hS : HasConditionSOn 1 0 1 Λ := hasConditionSOn_of_autonomous (Λ₀ := Λ₀) fun _ _ _ ↦ rfl
  have hstar : HasStarShapedVelDom 0 1 Λ := by
    refine hasStarShapedVelDom_iff.mpr fun s hs z v r hv _ _ ↦ ?_
    dsimp [Λ, Λ₀] at hv ⊢
    by_cases hz : ‖z‖ < 1
    · simp [hz, ENNReal.ofReal_lt_top]
    · simp [hz] at hv
  have hnot_conv : ¬ IsRadiallyConvexVelOn 0 1 Λ := by
    intro hconv
    have hconv_ae := isRadiallyConvexVelOn_iff_ae_isRadiallyConvexAtTime.mp hconv
    have hex : ∃ s : ℝ, IsRadiallyConvexAtTime Λ s := by
      by_contra! hnot
      have hzero : (volume.restrict (Icc (0 : ℝ) 1)) univ = 0 := by
        have hsub : {s : ℝ | ¬ IsRadiallyConvexAtTime Λ s} = univ := eq_univ_of_forall hnot
        rw [← hsub]
        exact ae_iff.mp hconv_ae
      rw [Measure.restrict_apply_univ, Real.volume_Icc] at hzero
      simp at hzero
    obtain ⟨s, hconv_s⟩ := hex
    let v₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hv₁_norm : ‖v₁‖ = 1 := by simp [v₁]
    have hcv := isRadiallyConvexAtTime_iff.mp hconv_s 0 v₁ 1 zero_lt_one 3 (by norm_num)
      (1 / 2) (by norm_num) (1 / 2) (by norm_num) (by norm_num)
    have hin_eq : ∀ r : ℝ, 0 < r →
        Λ (s, 0, r • v₁) = ENNReal.ofReal (1 + r ^ 2 / (1 + r ^ 2)) := fun r hr ↦ by
      have h01 : (0 : ℝ) < 1 := zero_lt_one
      simp only [Λ, Λ₀, norm_zero, h01, ↓reduceIte, sub_zero, inv_one,
        norm_smul, hv₁_norm, Real.norm_eq_abs, abs_of_pos hr, mul_one]
    have hcomb : ((1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 3) • v₁ = (2 : ℝ) • v₁ := by
      congr 1; norm_num
    rw [hcomb, hin_eq 2 (by norm_num), hin_eq 1 (by norm_num), hin_eq 3 (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcv
    norm_num at hcv
  have hy_lip : IsLipschitzCurveOn 0 1 y :=
    isLipschitzCurveOn_iff.mpr ⟨0, (LipschitzWith.const 0).lipschitzOnWith⟩
  have hy_mem : y ∈ twoEndpointTraj 1 0 1 0 0 Set.univ :=
    mem_twoEndpointTraj_iff.mpr ⟨hy_lip.memW1pInterval zero_le_one, rfl, rfl, fun _ _ ↦ trivial⟩
  have hFy : factoredEnergy 0 1 Λ Ψ y < ⊤ := by
    rw [factoredEnergy_apply]
    have hpt : (fun s ↦ Λ (s, y s, deriv y s) * Ψ (s, y s)) = fun _ ↦ (1 : ℝ≥0∞) := by
      ext s
      have hderiv : deriv y s = 0 := by simp [y]
      have h0 : ‖(0 : EuclideanSpace ℝ (Fin 1))‖ < 1 := by simp
      simp only [y, Ψ, mul_one, hderiv, Λ, Λ₀, h0, ↓reduceIte]
      norm_num
    rw [hpt, setLIntegral_const, Real.volume_Icc]
    norm_num
  have hDiff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ y '' Icc (0 : ℝ) 1, ∀ w,
      (s, z, w) ∈ effectiveDom 0 1 Λ →
      HasFDerivAt (fun u ↦ (Λ (s, z, u)).toReal) (Dv s z w) w := by
    intro s _ z hz w hdom
    have hz_lt : ‖z‖ < 1 := by
      have hfin := (mem_effectiveDom_iff.mp hdom).2
      dsimp [Λ, Λ₀] at hfin
      by_contra hnot
      simp [hnot] at hfin
    have hfun : (fun u ↦ (Λ (s, z, u)).toReal) =
        fun u ↦ (1 - ‖z‖)⁻¹ + 1 - (1 + ‖u‖ ^ 2)⁻¹ := by
      ext u
      have hnn : 0 ≤ (1 - ‖z‖)⁻¹ + ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2) :=
        add_nonneg (inv_nonneg.mpr (sub_pos.mpr hz_lt).le) (by positivity)
      simp only [Λ, Λ₀, hz_lt, ↓reduceIte, ENNReal.toReal_ofReal hnn]
      have hpos : (0 : ℝ) < 1 + ‖u‖ ^ 2 := by positivity
      field_simp [hpos.ne']
      ring
    rw [hfun]
    have hsq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ ‖u‖ ^ 2)
        (2 • innerSL ℝ w) w := by
      simpa using TauCeti.hasFDerivAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 1)) w
    have hinv : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ (1 + ‖u‖ ^ 2)⁻¹)
        (-((1 + ‖w‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ w)) w :=
      (hasDerivAt_inv (by positivity : 1 + ‖w‖ ^ 2 ≠ 0)).comp_hasFDerivAt w (hsq.const_add (1 : ℝ))
    have hsub := hinv.const_sub ((1 - ‖z‖)⁻¹ + 1)
    have hder : -(-((1 + ‖w‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ w)) = Dv s z w := by
      ext u
      simp [Dv]
      ring
    rwa [hder] at hsub
  have hLip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ y '' Icc (0 : ℝ) 1,
      LipschitzWith 2 (fun w ↦ (Λ (s, z, w)).toReal) := by
    intro s _ z hz
    rcases hz with ⟨_, _, rfl⟩
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    have htoReal : ∀ w, (Λ (s, 0, w)).toReal = 1 + ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2) := fun w ↦ by
      have h01 : (0 : ℝ) < 1 := zero_lt_one
      simp only [Λ, Λ₀, norm_zero, h01, ↓reduceIte, sub_zero, inv_one]
      exact ENNReal.toReal_ofReal (by positivity)
    rw [NNReal.coe_ofNat, Real.dist_eq, htoReal, htoReal]
    have hu_pos : 0 < 1 + ‖u‖ ^ 2 := by positivity
    have hv_pos : 0 < 1 + ‖v‖ ^ 2 := by positivity
    have hden_pos : 0 < (1 + ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2) := mul_pos hu_pos hv_pos
    have hdiff_eq : (1 + ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2)) - (1 + ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2)) =
        (‖u‖ ^ 2 - ‖v‖ ^ 2) / ((1 + ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2)) := by
      field_simp [hu_pos.ne', hv_pos.ne']; ring
    rw [hdiff_eq, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have hfac : |‖u‖ ^ 2 - ‖v‖ ^ 2| = |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) := by
      rw [show ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))]
    have hsum_le : ‖u‖ + ‖v‖ ≤ 2 * ((1 + ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2)) := by
      have h1 : ‖u‖ ≤ 1 + ‖u‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - 1 / 2)]
      have h2 : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1 / 2)]
      nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]
    have hnorm_le : |‖u‖ - ‖v‖| ≤ dist u v := by
      rw [dist_eq_norm]; exact abs_norm_sub_norm_le u v
    rw [hfac]
    calc |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖)
        ≤ dist u v * (2 * ((1 + ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2))) :=
          mul_le_mul hnorm_le hsum_le (add_nonneg (norm_nonneg u) (norm_nonneg v)) dist_nonneg
      _ = 2 * dist u v * ((1 + ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2)) := by ring
  have hMBt : HasGrowthConditionMBt 0 1 Λ euclidDistLike y
      (fun ω ↦ (Λ ω).toReal - Dv ω.1 ω.2.1 ω.2.2 ω.2.2) := by
    refine hasGrowthConditionMBt_iff.mpr ⟨1, by simp [y], fun ρ _ ↦ ⟨0, ?_⟩, 1, zero_lt_one, 2, ?_⟩
    · intro s _ z hz v _ _ _
      rcases hz with ⟨_, _, rfl⟩
      have h01 : (0 : ℝ) < 1 := zero_lt_one
      have hΛ0 : (Λ (s, 0, v)).toReal = 1 + ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) := by
        simp only [Λ, Λ₀, norm_zero, h01, ↓reduceIte, sub_zero, inv_one]
        exact ENNReal.toReal_ofReal (by positivity)
      have hDv0 : Dv s 0 v v = 2 * ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) ^ 2 := by
        dsimp [Dv]
        rw [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq]
        ring
      rw [hΛ0, hDv0, sub_nonneg]
      have hden : 0 < (1 + ‖v‖ ^ 2) ^ 2 := by positivity
      calc 2 * ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) ^ 2
          ≤ 1 := (div_le_one hden).mpr (by nlinarith [sq_nonneg (‖v‖ ^ 2 - 1), sq_nonneg ‖v‖])
        _ ≤ 1 + ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) := le_add_of_nonneg_right (by positivity)
    · intro s _ z hz v _ _
      rcases hz with ⟨_, _, rfl⟩
      have h01 : (0 : ℝ) < 1 := zero_lt_one
      have hΛ0 : (Λ (s, 0, v)).toReal = 1 + ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) := by
        simp only [Λ, Λ₀, norm_zero, h01, ↓reduceIte, sub_zero, inv_one]
        exact ENNReal.toReal_ofReal (by positivity)
      have hDv0 : Dv s 0 v v = 2 * ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) ^ 2 := by
        dsimp [Dv]
        rw [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq]
        ring
      rw [hΛ0, hDv0]
      have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
      have h1 : (1 + ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2)) * (1 + ‖v‖ ^ 2) ^ 2 - 2 * ‖v‖ ^ 2 ≤
          2 * (1 + ‖v‖ ^ 2) ^ 2 := by
        have hid : ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) * (1 + ‖v‖ ^ 2) ^ 2 = ‖v‖ ^ 2 * (1 + ‖v‖ ^ 2) := by
          field_simp [hpos.ne']
        nlinarith [sq_nonneg ‖v‖]
      have h2 := (div_le_iff₀ (by positivity : 0 < (1 + ‖v‖ ^ 2) ^ 2)).mpr h1
      calc 1 + ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) - 2 * ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) ^ 2
          = ((1 + ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2)) * (1 + ‖v‖ ^ 2) ^ 2 - 2 * ‖v‖ ^ 2) /
              (1 + ‖v‖ ^ 2) ^ 2 := by field_simp [hpos.ne']
        _ ≤ 2 := h2
  have hL : TendstoTopAtDomBoundary 0 1 Λ euclidDistLike
      (Icc (0 : ℝ) 1 ×ˢ (y '' Icc (0 : ℝ) 1)) := by
    rw [tendstoTopAtDomBoundary_iff]
    intro r hr
    refine ⟨(r + 1)⁻¹, inv_pos.mpr (by linarith), fun s z v hdom hdist _ ↦ ?_⟩
    have hz_lt : ‖z‖ < 1 := by
      have hfin := (mem_effectiveDom_iff.mp hdom).2
      dsimp [Λ, Λ₀] at hfin
      by_contra hnot; simp [hnot] at hfin
    have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
    have h1z_le_dist :
        ENNReal.ofReal (1 - ‖z‖) ≤
          setDistLike euclidDistLike (s, z, v) (ambientDomCompl 0 1 Λ) := by
      rw [setDistLike_apply]
      refine le_sInf fun x hx ↦ ?_
      rcases hx with ⟨ω', hω', rfl⟩
      have hω'_top := (mem_ambientDomCompl_iff.mp hω').2
      have hω'_z : 1 ≤ ‖ω'.2.1‖ := by
        dsimp [Λ, Λ₀] at hω'_top
        by_contra! hlt
        simp [hlt] at hω'_top
      rw [euclidDistLike_apply]
      refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
      have hdz : 1 - ‖z‖ ≤ ‖ω'.2.1 - z‖ := by linarith [norm_sub_norm_le ω'.2.1 z]
      have hsq : (1 - ‖z‖) ^ 2 ≤ ‖ω'.2.1 - z‖ ^ 2 := pow_le_pow_left₀ h1z_pos.le hdz 2
      have hnn1 : 0 ≤ (ω'.1 - s) ^ 2 := sq_nonneg _
      have hnn2 : 0 ≤ ‖ω'.2.2 - v‖ ^ 2 := sq_nonneg _
      linarith
    have h1z_le_inv : 1 - ‖z‖ ≤ (r + 1)⁻¹ :=
      (ENNReal.ofReal_le_ofReal_iff (inv_pos.mpr (by linarith)).le).mp (h1z_le_dist.trans hdist)
    have hr1_le : r + 1 ≤ (1 - ‖z‖)⁻¹ :=
      (le_inv_comm₀ (by linarith : 0 < r + 1) h1z_pos).mpr h1z_le_inv
    simp only [Λ, Λ₀, hz_lt, ↓reduceIte]
    exact ENNReal.ofReal_le_ofReal
      (by linarith [show (0 : ℝ) ≤ ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) by positivity])
  exact ⟨Λ, Ψ, Dv, hBasic, hS, hstar, hasVelTriangleOn_euclidDistLike, hnot_conv, hy_mem, hFy,
    hDiff, hLip, hMBt, hL,
    noLavrentievGapAt_twoEndpointTraj_of_hasFDerivAt zero_le_one le_rfl hBasic hS hstar
      isDistanceLikeOn_euclidDistLike hy_mem hFy
      ⟨1, zero_le_one, fun _ _ _ _ ↦ by dsimp [Ψ]; norm_num⟩
      (fun _ _ ↦ continuousOn_const) ⟨1, zero_lt_one, fun _ _ _ _ ↦ by dsimp [Ψ]; norm_num⟩
      hDiff hMBt (Or.inr hL)⟩

end VelLipschitzAndWitnesses

end Papers.arxiv_2201_07222
