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

public import Papers.arxiv_2201_07222.FurtherDevelopments
public import Papers.arxiv_2201_07222.FiniteSumPhenomenon

import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Non-Degenerate Two-Dimensional Joint-Hypothesis Witnesses (Section 6, Remark 6.1(2)–(3))

This module constructs unconditional, non-degenerate joint-hypothesis witnesses in dimension `n = 2`
(`EuclideanSpace ℝ (Fin 2)`) over `[1, 3]` with `p = 2`, non-constant reference trajectory
`y(s) = s • EuclideanSpace.single 0 1`, and proper state constraint
`S = {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0}` (`S ≠ Set.univ`) for the main Section 6 results of
Carlo Mariconda, *Avoidance of the Lavrentiev gap for one-dimensional non autonomous functionals
with state constraints* (`arXiv:2201.07222v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.07222».exists_nonConvex_diffVel_witness_dim2`:
  non-degenerate `n = 2` witness jointly inhabiting every hypothesis of
  `noLavrentievGapAt_twoEndpointTraj_of_hasFDerivAt` and
  `noLavrentievGapAt_twoEndpointTraj_of_velLipschitzOn` (Section 6, Remark 6.1(2)) with
  non-constant weight `Ψ(s, z) = 1 + s` and extended-valued non-radially-convex Lagrangian
  `Λ(s, z, v) = (5 - ‖z‖)⁻¹ + ‖v‖² / (1 + ‖v‖²)` on `‖z‖ < 5`.
* `Papers.«arxiv-2201.07222».exists_finiteSum_witness_dim2`:
  non-degenerate `M = 2`, `n = 2` witness jointly inhabiting every hypothesis of
  `multiNoLavrentievGapAt_twoEndpointTraj` and
  `multiNoLavrentievPhenomenon_twoEndpointTraj_of_linearGrowth` (Section 6, Remark 6.1(3)) with
  real-valued `Λ₀(s, z, v) = (1 + s) ‖v‖²`, weight `Ψ₀(s, z) = 1 + s`, extended-valued
  `Λ₁(s, z, v) = ‖v‖² + (20 - ‖z‖)⁻¹` on `‖z‖ < 20`, and weight `Ψ₁(s, z) = 1`.

## Source correspondence

* Section 6 (Remark 6.1(2), `Lavrentiev_1DIM_CONVEX2.tex:1587`):
  `exists_nonConvex_diffVel_witness_dim2`.
* Section 6 (Remark 6.1(3), `Lavrentiev_1DIM_CONVEX2.tex:1588`):
  `exists_finiteSum_witness_dim2`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07222

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

section Dim2Witnesses

private noncomputable def dim2RefCurve : ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun s ↦ s • EuclideanSpace.single 0 1

private def dim2StateSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0}

private lemma dim2StateSet_ne_univ : dim2StateSet ≠ Set.univ := by
  intro h
  have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ dim2StateSet := h ▸ mem_univ _
  simp [dim2StateSet] at hmem

private lemma norm_dim2RefCurve {s : ℝ} (hs : 0 ≤ s) : ‖dim2RefCurve s‖ = s := by
  simp [dim2RefCurve, norm_smul, abs_of_nonneg hs]

private lemma deriv_dim2RefCurve (s : ℝ) : deriv dim2RefCurve s = EuclideanSpace.single 0 1 := by
  have hd : HasDerivAt dim2RefCurve (EuclideanSpace.single 0 (1 : ℝ)) s := by
    have h := (hasDerivAt_id' s).smul_const
      (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
    rwa [one_smul] at h
  exact hd.deriv

private lemma dim2RefCurve_isLipschitz : IsLipschitzCurveOn 1 3 dim2RefCurve := by
  refine isLipschitzCurveOn_iff.mpr ⟨1, LipschitzWith.lipschitzOnWith ?_⟩
  refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
  have hsub : dim2RefCurve s₁ - dim2RefCurve s₂ = (s₁ - s₂) • EuclideanSpace.single 0 1 := by
    dsimp [dim2RefCurve]; module
  rw [NNReal.coe_one, one_mul, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, Real.dist_eq]
  simp

private lemma dim2RefCurve_mem_twoEndpointTraj :
    dim2RefCurve ∈
      twoEndpointTraj 2 1 3 (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 3) dim2StateSet := by
  refine mem_twoEndpointTraj_iff.mpr
    ⟨dim2RefCurve_isLipschitz.memW1pInterval (by norm_num), ?_, ?_, ?_⟩
  · simp [dim2RefCurve]
  · ext i; fin_cases i <;> simp [dim2RefCurve]
  · rintro _ ⟨s, hs, rfl⟩
    simp only [dim2StateSet, dim2RefCurve, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
    have h0 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by simp
    rw [h0, mul_one]
    linarith [hs.1]

private lemma dim2RefCurve_image_subset_closedBall {K : ℝ} (hK : 3 ≤ K) :
    dim2RefCurve '' Icc (1 : ℝ) 3 ⊆ Metric.closedBall 0 K := by
  rintro _ ⟨s, hs, rfl⟩
  rw [mem_closedBall_zero_iff, norm_dim2RefCurve (by linarith [hs.1])]
  linarith [hs.2]

private lemma integral_norm_deriv_dim2RefCurve :
    (∫ s in Icc (1 : ℝ) 3, ‖deriv dim2RefCurve s‖) / (3 - 1) = 1 := by
  have hpt : (fun s ↦ ‖deriv dim2RefCurve s‖) = fun _ ↦ (1 : ℝ) := by
    ext s; simp [deriv_dim2RefCurve]
  rw [hpt, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private lemma lowerSemicontinuous_invBall (R : ℝ) :
    LowerSemicontinuous
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ if ‖z‖ < R then ENNReal.ofReal (R - ‖z‖)⁻¹ else ⊤) := by
  refine lowerSemicontinuous_iff_isOpen_preimage.mpr fun r ↦ ?_
  rcases eq_or_ne r ⊤ with rfl | hr_ne
  · have hemp :
        (fun z : EuclideanSpace ℝ (Fin 2) ↦
          if ‖z‖ < R then ENNReal.ofReal (R - ‖z‖)⁻¹ else ⊤) ⁻¹' Ioi ⊤ = ∅ := by
      ext z; simp
    rw [hemp]; exact isOpen_empty
  · have hpre :
        (fun z : EuclideanSpace ℝ (Fin 2) ↦
          if ‖z‖ < R then ENNReal.ofReal (R - ‖z‖)⁻¹ else ⊤) ⁻¹' Ioi r =
          {z | r.toReal * (R - ‖z‖) < 1} := by
      ext z
      simp only [mem_preimage, mem_Ioi, mem_ofPred_eq]
      by_cases hz : ‖z‖ < R
      · simp only [hz, ↓reduceIte]
        have hRz : 0 < R - ‖z‖ := sub_pos.mpr hz
        rw [ENNReal.lt_ofReal_iff_toReal_lt hr_ne, inv_eq_one_div, lt_div_iff₀ hRz, mul_comm]
      · simp only [hz, ↓reduceIte]
        have hRz : R - ‖z‖ ≤ 0 := sub_nonpos.mpr (not_lt.mp hz)
        have hmul : r.toReal * (R - ‖z‖) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg hRz
        exact ⟨fun _ ↦ hmul.trans_lt zero_lt_one, fun _ ↦ lt_top_iff_ne_top.mpr hr_ne⟩
    rw [hpre]
    exact isOpen_lt (continuous_const.mul (continuous_const.sub continuous_norm)) continuous_const

private lemma tendstoTopAtDomBoundary_invBall {R : ℝ} (_hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ∀ v, 0 ≤ f v)
    (G : Set (ℝ × EuclideanSpace ℝ (Fin 2))) :
    TendstoTopAtDomBoundary 1 3
      (fun ω : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        if ‖ω.2.1‖ < R then ENNReal.ofReal ((R - ‖ω.2.1‖)⁻¹ + f ω.2.2) else ⊤)
      euclidDistLike G := by
  rw [tendstoTopAtDomBoundary_iff]
  intro r hr
  refine ⟨(r + 1)⁻¹, inv_pos.mpr (by linarith), fun s z v hdom hdist _ ↦ ?_⟩
  have hz_lt : ‖z‖ < R := by
    have hfin := (mem_effectiveDom_iff.mp hdom).2
    dsimp at hfin
    by_contra hnot
    simp [hnot] at hfin
  have hRz_pos : 0 < R - ‖z‖ := sub_pos.mpr hz_lt
  have hRz_le_dist :
      ENNReal.ofReal (R - ‖z‖) ≤
        setDistLike euclidDistLike (s, z, v)
          (ambientDomCompl 1 3 fun ω ↦
            if ‖ω.2.1‖ < R then ENNReal.ofReal ((R - ‖ω.2.1‖)⁻¹ + f ω.2.2) else ⊤) := by
    rw [setDistLike_apply]
    refine le_sInf fun x hx ↦ ?_
    rcases hx with ⟨ω', hω', rfl⟩
    have hω'_top := (mem_ambientDomCompl_iff.mp hω').2
    have hω'_z : R ≤ ‖ω'.2.1‖ := by
      by_contra! hlt
      simp [hlt] at hω'_top
    rw [euclidDistLike_apply]
    refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
    have hdz : R - ‖z‖ ≤ ‖ω'.2.1 - z‖ := by linarith [norm_sub_norm_le ω'.2.1 z]
    have hsq : (R - ‖z‖) ^ 2 ≤ ‖ω'.2.1 - z‖ ^ 2 := pow_le_pow_left₀ hRz_pos.le hdz 2
    have hnn1 : 0 ≤ (ω'.1 - s) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ ‖ω'.2.2 - v‖ ^ 2 := sq_nonneg _
    linarith
  have hRz_le_inv : R - ‖z‖ ≤ (r + 1)⁻¹ :=
    (ENNReal.ofReal_le_ofReal_iff (inv_pos.mpr (by linarith)).le).mp (hRz_le_dist.trans hdist)
  have hr1_le : r + 1 ≤ (R - ‖z‖)⁻¹ :=
    (le_inv_comm₀ (by linarith : 0 < r + 1) hRz_pos).mpr hRz_le_inv
  simp only [hz_lt, ↓reduceIte]
  exact ENNReal.ofReal_le_ofReal (by linarith [hf v])

/-- Non-degenerate `n = 2` witness jointly inhabiting every hypothesis of
`noLavrentievGapAt_twoEndpointTraj_of_hasFDerivAt` and
`noLavrentievGapAt_twoEndpointTraj_of_velLipschitzOn` (Section 6, Remark 6.1(2)) on `[1, 3]` with
`p = 2`, non-constant trajectory `y(s) = s • EuclideanSpace.single 0 1`, proper state constraint
`S = {z | 0 < z 0}`, non-constant weight `Ψ(s, z) = ENNReal.ofReal (1 + s)`, and extended-valued
non-radially-convex Lagrangian
`Λ(s, z, v) = if ‖z‖ < 5 then ENNReal.ofReal ((5 - ‖z‖)⁻¹ + ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2)) else ⊤`. -/
theorem exists_nonConvex_diffVel_witness_dim2 :
    ∃ (Λ : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
      (Ψ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
      (Dv : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
      let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ s • EuclideanSpace.single 0 1
      let S : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < z 0}
      S ≠ Set.univ ∧
      IsFactoredLagrangianOn 1 3 Λ Ψ ∧
      HasConditionSOn 2 1 3 Λ ∧
      HasStarShapedVelDom 1 3 Λ ∧
      HasVelTriangleOn (n := 2) 1 3 euclidDistLike ∧
      ¬ IsRadiallyConvexVelOn 1 3 Λ ∧
      y ∈ twoEndpointTraj 2 1 3 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 3) S ∧
      factoredEnergy 1 3 Λ Ψ y < ⊤ ∧
      (∀ s ∈ Icc (1 : ℝ) 3, ∀ z ∈ y '' Icc (1 : ℝ) 3, ∀ w, (s, z, w) ∈ effectiveDom 1 3 Λ →
        HasFDerivAt (fun u ↦ (Λ (s, z, u)).toReal) (Dv s z w) w) ∧
      (∀ s ∈ Icc (1 : ℝ) 3, ∀ z ∈ y '' Icc (1 : ℝ) 3,
        LipschitzWith 2 (fun w ↦ (Λ (s, z, w)).toReal)) ∧
      HasGrowthConditionMBt 1 3 Λ euclidDistLike y
        (fun ω ↦ (Λ ω).toReal - Dv ω.1 ω.2.1 ω.2.2 ω.2.2) ∧
      TendstoTopAtDomBoundary 1 3 Λ euclidDistLike (Icc (1 : ℝ) 3 ×ˢ (y '' Icc (1 : ℝ) 3)) ∧
      NoLavrentievGapAt 2 1 3 Λ Ψ
        (twoEndpointTraj 2 1 3 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 3) S) y := by
  let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun z ↦
    if ‖z‖ < 5 then ENNReal.ofReal (5 - ‖z‖)⁻¹ else ⊤
  let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun v ↦
    ENNReal.ofReal (‖v‖ ^ 2 / (1 + ‖v‖ ^ 2))
  let Λ₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun p ↦
    if ‖p.1‖ < 5 then ENNReal.ofReal ((5 - ‖p.1‖)⁻¹ + ‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2)) else ⊤
  let Λ : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun ω ↦ Λ₀ ω.2
  let Ψ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (1 + p.1)
  let Dv : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun _ _ w ↦
    (2 / (1 + ‖w‖ ^ 2) ^ 2) • innerSL ℝ w
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ s • EuclideanSpace.single 0 1
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < z 0}
  have hΛ₀_eq : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      Λ₀ p = f₁ p.1 + f₂ p.2 := fun p ↦ by
    dsimp [Λ₀, f₁, f₂]
    by_cases hz : ‖p.1‖ < 5
    · simp only [hz, ↓reduceIte]
      exact ENNReal.ofReal_add (inv_nonneg.mpr (sub_pos.mpr hz).le) (by positivity)
    · simp only [hz, ↓reduceIte, top_add]
  have hf₂_cont : Continuous f₂ :=
    ENNReal.continuous_ofReal.comp ((continuous_norm.pow 2).div
      (continuous_const.add (continuous_norm.pow 2)) fun v ↦ by positivity)
  have hΛ₀_lsc : LowerSemicontinuous Λ₀ := by
    have hfun : Λ₀ = fun p ↦ f₁ p.1 + f₂ p.2 := funext hΛ₀_eq
    rw [hfun]
    exact ((lowerSemicontinuous_invBall 5).comp continuous_fst).add
      (hf₂_cont.comp continuous_snd).lowerSemicontinuous
  have hΨ_cont : Continuous Ψ :=
    ENNReal.continuous_ofReal.comp (continuous_const.add continuous_fst)
  have hBasic : IsFactoredLagrangianOn 1 3 Λ Ψ :=
    isFactoredLagrangianOn_iff.mpr
      ⟨hΛ₀_lsc.measurable.comp measurable_snd, hΨ_cont.measurable, fun _ _ _ _ _ _ ↦ Iff.rfl⟩
  have hS : HasConditionSOn 2 1 3 Λ := hasConditionSOn_of_autonomous (Λ₀ := Λ₀) fun _ _ _ ↦ rfl
  have hstar : HasStarShapedVelDom 1 3 Λ := by
    refine hasStarShapedVelDom_iff.mpr fun s hs z v r hv _ _ ↦ ?_
    dsimp [Λ, Λ₀] at hv ⊢
    by_cases hz : ‖z‖ < 5
    · simp [hz, ENNReal.ofReal_lt_top]
    · simp [hz] at hv
  have hnot_conv : ¬ IsRadiallyConvexVelOn 1 3 Λ := by
    intro hconv
    have hconv_ae := isRadiallyConvexVelOn_iff_ae_isRadiallyConvexAtTime.mp hconv
    have hex : ∃ s : ℝ, IsRadiallyConvexAtTime Λ s := by
      by_contra! hnot
      have hzero : (volume.restrict (Icc (1 : ℝ) 3)) univ = 0 := by
        have hsub : {s : ℝ | ¬ IsRadiallyConvexAtTime Λ s} = univ := eq_univ_of_forall hnot
        rw [← hsub]
        exact ae_iff.mp hconv_ae
      rw [Measure.restrict_apply_univ, Real.volume_Icc] at hzero
      simp at hzero
    obtain ⟨s, hconv_s⟩ := hex
    let v₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hv₁_norm : ‖v₁‖ = 1 := by simp [v₁]
    have hcv := isRadiallyConvexAtTime_iff.mp hconv_s 0 v₁ 1 zero_lt_one 3 (by norm_num)
      (1 / 2) (by norm_num) (1 / 2) (by norm_num) (by norm_num)
    have hin_eq : ∀ r : ℝ, 0 < r →
        Λ (s, 0, r • v₁) = ENNReal.ofReal (5⁻¹ + r ^ 2 / (1 + r ^ 2)) := fun r hr ↦ by
      have h05 : (0 : ℝ) < 5 := by norm_num
      simp only [Λ, Λ₀, norm_zero, h05, ↓reduceIte, sub_zero,
        norm_smul, hv₁_norm, Real.norm_eq_abs, abs_of_pos hr, mul_one]
    have hcomb : ((1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 3) • v₁ = (2 : ℝ) • v₁ := by
      congr 1; norm_num
    rw [hcomb, hin_eq 2 (by norm_num), hin_eq 1 (by norm_num), hin_eq 3 (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcv
    norm_num at hcv
  have hy_mem : y ∈ twoEndpointTraj 2 1 3 (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 0 3) S :=
    dim2RefCurve_mem_twoEndpointTraj
  have hz_ball : ∀ z ∈ y '' Icc (1 : ℝ) 3, ‖z‖ ≤ 3 := fun z hz ↦ by
    have hmem : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 :=
      dim2RefCurve_image_subset_closedBall le_rfl hz
    simpa [mem_closedBall_zero_iff] using hmem
  have hFy : factoredEnergy 1 3 Λ Ψ y < ⊤ := by
    rw [factoredEnergy_apply]
    have hle :
        (∫⁻ s in Icc (1 : ℝ) 3, Λ (s, y s, deriv y s) * Ψ (s, y s)) ≤
          ∫⁻ _ in Icc (1 : ℝ) 3, (4 : ℝ≥0∞) := by
      refine setLIntegral_mono' measurableSet_Icc fun s hs ↦ ?_
      have hys_norm : ‖y s‖ = s := norm_dim2RefCurve (by linarith [hs.1])
      have hys_lt : ‖y s‖ < 5 := by linarith [hs.2]
      have hderiv : deriv y s = EuclideanSpace.single 0 1 := deriv_dim2RefCurve s
      have hΛ_le : Λ (s, y s, deriv y s) ≤ 1 := by
        dsimp [Λ, Λ₀]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hys_lt).elim, hys_norm, hderiv]
        have hsingle : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
        rw [hsingle, one_pow, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have hinv : (5 - s)⁻¹ ≤ 1 / 2 := by
          rw [inv_eq_one_div, div_le_div_iff₀ (by linarith [hs.2]) zero_lt_two]
          linarith [hs.2]
        linarith
      have hΨ_le : Ψ (s, y s) ≤ 4 := by
        dsimp [Ψ]
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
        exact ENNReal.ofReal_le_ofReal (by linarith [hs.2])
      calc Λ (s, y s, deriv y s) * Ψ (s, y s)
          ≤ 1 * 4 := mul_le_mul' hΛ_le hΨ_le
        _ = 4 := one_mul 4
    refine hle.trans_lt ?_
    rw [setLIntegral_const, Real.volume_Icc]
    norm_num
  have hDiff : ∀ s ∈ Icc (1 : ℝ) 3, ∀ z ∈ y '' Icc (1 : ℝ) 3, ∀ w,
      (s, z, w) ∈ effectiveDom 1 3 Λ →
      HasFDerivAt (fun u ↦ (Λ (s, z, u)).toReal) (Dv s z w) w := by
    intro s _ z _ w hdom
    have hz_lt : ‖z‖ < 5 := by
      have hfin := (mem_effectiveDom_iff.mp hdom).2
      dsimp [Λ, Λ₀] at hfin
      by_contra hnot
      simp [hnot] at hfin
    have hfun : (fun u ↦ (Λ (s, z, u)).toReal) =
        fun u ↦ (5 - ‖z‖)⁻¹ + 1 - (1 + ‖u‖ ^ 2)⁻¹ := by
      ext u
      have hnn : 0 ≤ (5 - ‖z‖)⁻¹ + ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2) :=
        add_nonneg (inv_nonneg.mpr (sub_pos.mpr hz_lt).le) (by positivity)
      simp only [Λ, Λ₀, hz_lt, ↓reduceIte, ENNReal.toReal_ofReal hnn]
      have hpos : (0 : ℝ) < 1 + ‖u‖ ^ 2 := by positivity
      field_simp [hpos.ne']
      ring
    rw [hfun]
    have hsq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖u‖ ^ 2)
        (2 • innerSL ℝ w) w := by
      simpa using TauCeti.hasFDerivAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 2)) w
    have hinv : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖u‖ ^ 2)⁻¹)
        (-((1 + ‖w‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ w)) w :=
      (hasDerivAt_inv (by positivity : 1 + ‖w‖ ^ 2 ≠ 0)).comp_hasFDerivAt w (hsq.const_add (1 : ℝ))
    have hsub := hinv.const_sub ((5 - ‖z‖)⁻¹ + 1)
    have hder : -(-((1 + ‖w‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ w)) = Dv s z w := by
      ext u
      simp [Dv]
      ring
    rwa [hder] at hsub
  have hLip : ∀ s ∈ Icc (1 : ℝ) 3, ∀ z ∈ y '' Icc (1 : ℝ) 3,
      LipschitzWith 2 (fun w ↦ (Λ (s, z, w)).toReal) := by
    intro s _ z hz
    have hz_lt : ‖z‖ < 5 := by linarith [hz_ball z hz]
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    have htoReal : ∀ w, (Λ (s, z, w)).toReal = (5 - ‖z‖)⁻¹ + ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2) := fun w ↦ by
      simp only [Λ, Λ₀, hz_lt, ↓reduceIte]
      exact ENNReal.toReal_ofReal
        (add_nonneg (inv_nonneg.mpr (sub_pos.mpr hz_lt).le) (by positivity))
    rw [NNReal.coe_ofNat, Real.dist_eq, htoReal, htoReal]
    have hu_pos : 0 < 1 + ‖u‖ ^ 2 := by positivity
    have hv_pos : 0 < 1 + ‖v‖ ^ 2 := by positivity
    have hden_pos : 0 < (1 + ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2) := mul_pos hu_pos hv_pos
    have hdiff_eq :
        ((5 - ‖z‖)⁻¹ + ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2)) - ((5 - ‖z‖)⁻¹ + ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2)) =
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
  have hMBt : HasGrowthConditionMBt 1 3 Λ euclidDistLike y
      (fun ω ↦ (Λ ω).toReal - Dv ω.1 ω.2.1 ω.2.2 ω.2.2) := by
    have havg : (∫ s in Icc (1 : ℝ) 3, ‖deriv y s‖) / (3 - 1) = 1 :=
      integral_norm_deriv_dim2RefCurve
    refine hasGrowthConditionMBt_iff.mpr ⟨2, by linarith, fun ρ _ ↦ ⟨0, ?_⟩, 1, zero_lt_one, 2, ?_⟩
    · intro s _ z hz v _ _ _
      have hz_le3 : ‖z‖ ≤ 3 := hz_ball z hz
      have hz_lt : ‖z‖ < 5 := by linarith
      have hinv_ge : 1 / 5 ≤ (5 - ‖z‖)⁻¹ := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith [norm_nonneg z]
      have hΛz : (Λ (s, z, v)).toReal = (5 - ‖z‖)⁻¹ + ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) := by
        simp only [Λ, Λ₀, hz_lt, ↓reduceIte]
        exact ENNReal.toReal_ofReal
          (add_nonneg (inv_nonneg.mpr (sub_pos.mpr hz_lt).le) (by positivity))
      have hDvz : Dv s z v v = 2 * ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) ^ 2 := by
        dsimp [Dv]
        rw [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq]
        ring
      rw [hΛz, hDvz]
      have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
      have hden : 0 < (1 + ‖v‖ ^ 2) ^ 2 := by positivity
      have hrat : -(1 / 8 : ℝ) ≤
          ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) - 2 * ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) ^ 2 := by
        have hrew :
            ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) - 2 * ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) ^ 2 =
              (‖v‖ ^ 4 - ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2) ^ 2 := by
          field_simp [hpos.ne']; ring
        rw [hrew, le_div_iff₀ hden]
        nlinarith [sq_nonneg (3 * ‖v‖ ^ 2 - 1)]
      linarith
    · intro s _ z hz v _ _
      have hz_le3 : ‖z‖ ≤ 3 := hz_ball z hz
      have hz_lt : ‖z‖ < 5 := by linarith
      have hinv_le : (5 - ‖z‖)⁻¹ ≤ 1 := by
        rw [inv_eq_one_div, div_le_one (by linarith)]
        linarith
      have hΛz : (Λ (s, z, v)).toReal = (5 - ‖z‖)⁻¹ + ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) := by
        simp only [Λ, Λ₀, hz_lt, ↓reduceIte]
        exact ENNReal.toReal_ofReal
          (add_nonneg (inv_nonneg.mpr (sub_pos.mpr hz_lt).le) (by positivity))
      have hDvz : Dv s z v v = 2 * ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) ^ 2 := by
        dsimp [Dv]
        rw [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq]
        ring
      rw [hΛz, hDvz]
      have hvel_le : ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) ≤ 1 :=
        (div_le_one (by positivity : 0 < 1 + ‖v‖ ^ 2)).mpr (by linarith)
      have hdv_nn : 0 ≤ 2 * ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) ^ 2 := by positivity
      linarith
  have hL : TendstoTopAtDomBoundary 1 3 Λ euclidDistLike
      (Icc (1 : ℝ) 3 ×ˢ (y '' Icc (1 : ℝ) 3)) :=
    tendstoTopAtDomBoundary_invBall (R := 5)
      (f := fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2))
      (by norm_num) (fun v ↦ by positivity) _
  exact ⟨Λ, Ψ, Dv, dim2StateSet_ne_univ, hBasic, hS, hstar, hasVelTriangleOn_euclidDistLike,
    hnot_conv, hy_mem, hFy, hDiff, hLip, hMBt, hL,
    noLavrentievGapAt_twoEndpointTraj_of_hasFDerivAt (by norm_num) (by norm_num) hBasic hS hstar
      isDistanceLikeOn_euclidDistLike hy_mem hFy
      ⟨4, by norm_num, fun s hs _ _ ↦ by
        dsimp [Ψ]; exact ENNReal.ofReal_le_ofReal (by linarith [hs.2])⟩
      (fun _ _ ↦ (ENNReal.continuous_ofReal.comp
        (continuous_const.add continuous_id)).continuousOn)
      ⟨2, zero_lt_two, fun s hs _ _ ↦ by
        dsimp [Ψ]; exact ENNReal.ofReal_le_ofReal (by linarith [hs.1])⟩
      hDiff hMBt (Or.inr hL)⟩

/-- Non-degenerate `M = 2`, `n = 2` witness jointly inhabiting every hypothesis of
`multiNoLavrentievGapAt_twoEndpointTraj` and
`multiNoLavrentievPhenomenon_twoEndpointTraj_of_linearGrowth` (Section 6, Remark 6.1(3)) over
`[1, 3]` with `p = 2`, non-constant trajectory `y(s) = s • EuclideanSpace.single 0 1`, proper state
constraint `S = {z | 0 < z 0}`, real-valued `Λ 0 (s, z, v) = ENNReal.ofReal ((1 + s) * ‖v‖ ^ 2)`
with `Ψ 0 (s, z) = ENNReal.ofReal (1 + s)`, and extended-valued
`Λ 1 (s, z, v) = if ‖z‖ < 20 then ENNReal.ofReal (‖v‖ ^ 2 + (20 - ‖z‖)⁻¹) else ⊤` with
`Ψ 1 (s, z) = 1`. -/
theorem exists_finiteSum_witness_dim2 :
    ∃ (Λ : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
      (Ψ : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
      (d : Fin 2 → (ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →
        (ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞)
      (α d_g mΨ : Fin 2 → ℝ)
      (K lam : ℝ),
      let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ s • EuclideanSpace.single 0 1
      let X : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      let Y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 3
      let S : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < z 0}
      S ≠ Set.univ ∧
      (∀ i : Fin 2, IsFactoredLagrangianOn 1 3 (Λ i) (Ψ i)) ∧
      (∀ i : Fin 2, HasConditionSOn 2 1 3 (Λ i)) ∧
      (∀ i : Fin 2, HasStructurePropsOn 1 3 (Λ i)) ∧
      (∀ i : Fin 2, IsDistanceLikeOn 1 3 (d i)) ∧
      (∀ i : Fin 2, HasLinearGrowthBelow 1 3 (Λ i) (α i) (d_g i)) ∧
      (∀ i : Fin 2, 0 < mΨ i) ∧
      (∀ i : Fin 2, ∀ s ∈ Icc (1 : ℝ) 3, ∀ z, ENNReal.ofReal (mΨ i) ≤ Ψ i (s, z)) ∧
      y ∈ twoEndpointTraj 2 1 3 X Y S ∧
      multiFactoredEnergy 1 3 Λ Ψ y < ⊤ ∧
      sInf (multiFactoredEnergy 1 3 Λ Ψ ''
        {u | MemW1pInterval 2 1 3 u ∧ u ∈ twoEndpointTraj 2 1 3 X Y S}) < ⊤ ∧
      ‖X‖ + ((sInf (multiFactoredEnergy 1 3 Λ Ψ ''
          {u | MemW1pInterval 2 1 3 u ∧ u ∈ twoEndpointTraj 2 1 3 X Y S})).toReal +
          (∑ i : Fin 2, mΨ i * d_g i) * (3 - 1)) / (∑ i : Fin 2, mΨ i * α i) < K ∧
      ((sInf (multiFactoredEnergy 1 3 Λ Ψ ''
          {u | MemW1pInterval 2 1 3 u ∧ u ∈ twoEndpointTraj 2 1 3 X Y S})).toReal +
          (∑ i : Fin 2, mΨ i * d_g i) * (3 - 1)) / ((∑ i : Fin 2, mΨ i * α i) * (3 - 1)) < lam ∧
      (∀ i : Fin 2, ∃ MΨ : ℝ, 0 ≤ MΨ ∧
        ∀ s ∈ Icc (1 : ℝ) 3, ∀ z ∈ Metric.closedBall 0 K, Ψ i (s, z) ≤ ENNReal.ofReal MΨ) ∧
      (∀ i : Fin 2, ∀ z ∈ Metric.closedBall 0 K,
        ContinuousOn (fun s ↦ Ψ i (s, z)) (Icc (1 : ℝ) 3)) ∧
      (∀ i : Fin 2, ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
        ∀ s ∈ Icc (1 : ℝ) 3, ∀ z ∈ Metric.closedBall 0 K, ∀ v,
          ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom 1 3 (Λ i) → (Λ i (s, z, v)).toReal ≤ M₀) ∧
      (∀ i : Fin 2, ∀ B,
        B ⊆ Icc (1 : ℝ) 3 ×ˢ (Metric.closedBall 0 K ×ˢ Metric.closedBall 0 lam) →
        IsWellInsideDom 1 3 (Λ i) (d i) B → ∃ M_b : ℝ, ∀ ω ∈ B, (Λ i ω).toReal ≤ M_b) ∧
      (∀ i : Fin 2, (∀ s ∈ Icc (1 : ℝ) 3, ∀ z v, Λ i (s, z, v) < ⊤) ∨
        TendstoTopAtDomBoundary 1 3 (Λ i) (d i) (Icc (1 : ℝ) 3 ×ˢ Metric.closedBall 0 K)) ∧
      MultiNoLavrentievGapAt 2 1 3 Λ Ψ (twoEndpointTraj 2 1 3 X Y S) y ∧
      MultiNoLavrentievPhenomenon 2 1 3 Λ Ψ (twoEndpointTraj 2 1 3 X Y S) := by
  let Λ₀ : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal ((1 + ω.1) * ‖ω.2.2‖ ^ 2)
  let Ψ₀ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (1 + p.1)
  let Λ₁_aut : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun p ↦
    if ‖p.1‖ < 20 then ENNReal.ofReal (‖p.2‖ ^ 2 + (20 - ‖p.1‖)⁻¹) else ⊤
  let Λ₁ : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun ω ↦ Λ₁_aut ω.2
  let Ψ₁ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun _ ↦ 1
  let Λ : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun i ↦
    if i = 0 then Λ₀ else Λ₁
  let Ψ : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun i ↦
    if i = 0 then Ψ₀ else Ψ₁
  let d : Fin 2 → (ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →
      (ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞ := fun _ ↦ euclidDistLike
  let α : Fin 2 → ℝ := fun _ ↦ 1
  let d_g : Fin 2 → ℝ := fun _ ↦ 1
  let mΨ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
  let K : ℝ := 16
  let lam : ℝ := 8
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ s • EuclideanSpace.single 0 1
  let X : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let Y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 3
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < z 0}
  have hΛ₀_cont : Continuous Λ₀ :=
    ENNReal.continuous_ofReal.comp
      ((continuous_const.add continuous_fst).mul
        ((continuous_norm.pow 2).comp (continuous_snd.comp continuous_snd)))
  have hΨ₀_cont : Continuous Ψ₀ :=
    ENNReal.continuous_ofReal.comp (continuous_const.add continuous_fst)
  have hΛ₁_aut_eq : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      Λ₁_aut p =
        (if ‖p.1‖ < 20 then ENNReal.ofReal (20 - ‖p.1‖)⁻¹ else ⊤) +
          ENNReal.ofReal (‖p.2‖ ^ 2) := fun p ↦ by
    dsimp [Λ₁_aut]
    by_cases hz : ‖p.1‖ < 20
    · simp only [hz, ↓reduceIte]
      rw [add_comm (‖p.2‖ ^ 2)]
      exact ENNReal.ofReal_add (inv_nonneg.mpr (sub_pos.mpr hz).le) (by positivity)
    · simp only [hz, ↓reduceIte, top_add]
  have hΛ₁_aut_lsc : LowerSemicontinuous Λ₁_aut := by
    have hfun : Λ₁_aut = fun p ↦
        (if ‖p.1‖ < 20 then ENNReal.ofReal (20 - ‖p.1‖)⁻¹ else ⊤) +
          ENNReal.ofReal (‖p.2‖ ^ 2) := funext hΛ₁_aut_eq
    rw [hfun]
    exact ((lowerSemicontinuous_invBall 20).comp continuous_fst).add
      ((ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).comp
        continuous_snd).lowerSemicontinuous
  have hBasic : ∀ i : Fin 2, IsFactoredLagrangianOn 1 3 (Λ i) (Ψ i) := by
    intro i
    fin_cases i
    · refine isFactoredLagrangianOn_iff.mpr ⟨hΛ₀_cont.measurable, hΨ₀_cont.measurable, ?_⟩
      intro _ _ _ _ _ _
      simp [Λ, Λ₀]
    · refine isFactoredLagrangianOn_iff.mpr
        ⟨hΛ₁_aut_lsc.measurable.comp measurable_snd, measurable_const, ?_⟩
      intro _ _ _ _ _ _
      rfl
  have hS : ∀ i : Fin 2, HasConditionSOn 2 1 3 (Λ i) := by
    intro i
    fin_cases i
    · rw [hasConditionSOn_iff]
      rintro K' -
      refine ⟨0, le_rfl, 1, zero_le_one, fun _ ↦ 0, integrableOn_zero, 1, zero_lt_one, ?_⟩
      refine Filter.Eventually.of_forall fun s s₁ hs₁ s₂ hs₂ z _ v _ ↦ ?_
      have hnn1 : 0 ≤ (1 + s₁) * ‖v‖ ^ 2 := mul_nonneg (by linarith [hs₁.2.1]) (sq_nonneg _)
      have hnn2 : 0 ≤ (1 + s₂) * ‖v‖ ^ 2 := mul_nonneg (by linarith [hs₂.2.1]) (sq_nonneg _)
      change |(Λ₀ (s₂, z, v)).toReal - (Λ₀ (s₁, z, v)).toReal| ≤
        (0 * (Λ₀ (s, z, v)).toReal + 1 * ‖v‖ ^ 2 + 0) * |s₂ - s₁|
      simp only [Λ₀, ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2,
        zero_mul, one_mul, zero_add, add_zero]
      have hdiff : (1 + s₂) * ‖v‖ ^ 2 - (1 + s₁) * ‖v‖ ^ 2 = (s₂ - s₁) * ‖v‖ ^ 2 := by ring
      rw [hdiff, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖), mul_comm]
      norm_num
    · exact hasConditionSOn_of_autonomous (Λ₀ := Λ₁_aut) fun _ _ _ ↦ rfl
  have hStruct : ∀ i : Fin 2, HasStructurePropsOn 1 3 (Λ i) := by
    intro i
    fin_cases i
    · rw [hasStructurePropsOn_iff, hasStarShapedVelDom_iff, isRadiallyConvexVelOn_iff]
      refine ⟨fun _ _ _ _ _ _ _ _ ↦ by simp [Λ, Λ₀], ?_⟩
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun s hs z v r₁ hr₁ r₂ hr₂ a ha b hb hab ↦ ?_
      have hs1 : 0 ≤ 1 + s := by linarith [hs.1]
      have hr : 0 ≤ a * r₁ + b * r₂ := by positivity
      change Λ₀ (s, z, (a * r₁ + b * r₂) • v) ≤
        ENNReal.ofReal a * Λ₀ (s, z, r₁ • v) + ENNReal.ofReal b * Λ₀ (s, z, r₂ • v)
      simp only [Λ₀, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
        abs_of_pos hr₁, abs_of_pos hr₂]
      rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)]
      have hconv_sq : (a * r₁ + b * r₂) ^ 2 ≤ a * r₁ ^ 2 + b * r₂ ^ 2 := by
        have hdiff : a * r₁ ^ 2 + b * r₂ ^ 2 - (a * r₁ + b * r₂) ^ 2 =
            a * b * (r₁ - r₂) ^ 2 + (1 - (a + b)) * (a * r₁ ^ 2 + b * r₂ ^ 2) := by ring
        rw [hab, sub_self, zero_mul, add_zero] at hdiff
        have hnonneg : 0 ≤ a * b * (r₁ - r₂) ^ 2 := by positivity
        linarith
      have hmul := mul_le_mul_of_nonneg_right hconv_sq (mul_nonneg hs1 (sq_nonneg ‖v‖))
      linarith [show (1 + s) * ((a * r₁ + b * r₂) * ‖v‖) ^ 2 =
          (a * r₁ + b * r₂) ^ 2 * ((1 + s) * ‖v‖ ^ 2) by ring,
        show a * ((1 + s) * (r₁ * ‖v‖) ^ 2) + b * ((1 + s) * (r₂ * ‖v‖) ^ 2) =
          (a * r₁ ^ 2 + b * r₂ ^ 2) * ((1 + s) * ‖v‖ ^ 2) by ring]
    · rw [hasStructurePropsOn_iff, hasStarShapedVelDom_iff, isRadiallyConvexVelOn_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun s z v r₁ hr₁ r₂ hr₂ a ha b hb hab ↦ ?_⟩
      · intro s _ z v r hv _ _
        dsimp [Λ, Λ₁, Λ₁_aut] at hv ⊢
        by_cases hz : ‖z‖ < 20
        · simp [hz, ENNReal.ofReal_lt_top]
        · simp [hz] at hv
      · dsimp [Λ, Λ₁, Λ₁_aut]
        by_cases hz : ‖z‖ < 20
        · simp only [hz, ↓reduceIte, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (by positivity : 0 ≤ a * r₁ + b * r₂),
            abs_of_pos hr₁, abs_of_pos hr₂]
          have hinv_nn : 0 ≤ (20 - ‖z‖)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hz).le
          rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_le_ofReal_iff (by positivity)]
          have hconv_sq : (a * r₁ + b * r₂) ^ 2 ≤ a * r₁ ^ 2 + b * r₂ ^ 2 := by
            have hdiff : a * r₁ ^ 2 + b * r₂ ^ 2 - (a * r₁ + b * r₂) ^ 2 =
                a * b * (r₁ - r₂) ^ 2 + (1 - (a + b)) * (a * r₁ ^ 2 + b * r₂ ^ 2) := by ring
            rw [hab, sub_self, zero_mul, add_zero] at hdiff
            have hnonneg : 0 ≤ a * b * (r₁ - r₂) ^ 2 := by positivity
            linarith
          have hinv_eq : (20 - ‖z‖)⁻¹ = a * (20 - ‖z‖)⁻¹ + b * (20 - ‖z‖)⁻¹ := by
            calc (20 - ‖z‖)⁻¹ = (a + b) * (20 - ‖z‖)⁻¹ := by rw [hab, one_mul]
              _ = a * (20 - ‖z‖)⁻¹ + b * (20 - ‖z‖)⁻¹ := by ring
          nlinarith [sq_nonneg ‖v‖]
        · simp only [hz, ↓reduceIte]
          by_cases ha0 : a = 0
          · have hb1 : b = 1 := by linarith
            simp [ha0, hb1]
          · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha_pos).ne', top_add]
  have hd : ∀ i : Fin 2, IsDistanceLikeOn 1 3 (d i) := fun _ ↦ isDistanceLikeOn_euclidDistLike
  have hG : ∀ i : Fin 2, HasLinearGrowthBelow 1 3 (Λ i) (α i) (d_g i) := by
    intro i
    fin_cases i
    · rw [hasLinearGrowthBelow_iff]
      refine ⟨zero_lt_one, zero_le_one, ?_⟩
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun s hs z v ↦ ?_
      change ENNReal.ofReal (1 * ‖v‖ - 1) ≤ Λ₀ (s, z, v)
      dsimp [Λ₀]
      refine ENNReal.ofReal_le_ofReal ?_
      have hquad : ‖v‖ - 1 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1 / 2)]
      nlinarith [hs.1, sq_nonneg ‖v‖]
    · rw [hasLinearGrowthBelow_iff]
      refine ⟨zero_lt_one, zero_le_one, Filter.Eventually.of_forall fun s z v ↦ ?_⟩
      change ENNReal.ofReal (1 * ‖v‖ - 1) ≤ Λ₁ (s, z, v)
      dsimp [Λ₁, Λ₁_aut]
      by_cases hz : ‖z‖ < 20
      · simp only [hz, ↓reduceIte]
        refine ENNReal.ofReal_le_ofReal ?_
        have hinv_nn : 0 ≤ (20 - ‖z‖)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hz).le
        nlinarith [sq_nonneg (‖v‖ - 1 / 2)]
      · simp [hz]
  have hmΨ : ∀ i : Fin 2, 0 < mΨ i := by
    intro i; fin_cases i <;> simp [mΨ]
  have hPΨ : ∀ i : Fin 2, ∀ s ∈ Icc (1 : ℝ) 3, ∀ z, ENNReal.ofReal (mΨ i) ≤ Ψ i (s, z) := by
    intro i s hs z
    fin_cases i
    · change ENNReal.ofReal 2 ≤ Ψ₀ (s, z)
      dsimp [Ψ₀]
      exact ENNReal.ofReal_le_ofReal (by linarith [hs.1])
    · simp [mΨ, Ψ, Ψ₁]
  have hy_mem : y ∈ twoEndpointTraj 2 1 3 X Y S := dim2RefCurve_mem_twoEndpointTraj
  have hFy_le36 : multiFactoredEnergy 1 3 Λ Ψ y ≤ 36 := by
    rw [multiFactoredEnergy_def]
    have hpt :
        (∫⁻ s in Icc (1 : ℝ) 3, ∑ i : Fin 2, Λ i (s, y s, deriv y s) * Ψ i (s, y s)) ≤
          ∫⁻ _ in Icc (1 : ℝ) 3, (18 : ℝ≥0∞) := by
      refine setLIntegral_mono' measurableSet_Icc fun s hs ↦ ?_
      rw [Fin.sum_univ_two]
      have hys_norm : ‖y s‖ = s := norm_dim2RefCurve (by linarith [hs.1])
      have hderiv : deriv y s = EuclideanSpace.single 0 1 := deriv_dim2RefCurve s
      have hsingle : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
      have hterm0 : Λ 0 (s, y s, deriv y s) * Ψ 0 (s, y s) ≤ 16 := by
        change Λ₀ (s, y s, deriv y s) * Ψ₀ (s, y s) ≤ 16
        dsimp [Λ₀, Ψ₀]
        rw [hderiv, hsingle, one_pow, mul_one, ← ENNReal.ofReal_mul (by linarith [hs.1]),
          show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [hs.1, hs.2])
      have hterm1 : Λ 1 (s, y s, deriv y s) * Ψ 1 (s, y s) ≤ 2 := by
        have hys_lt : ‖y s‖ < 20 := by linarith [hs.2]
        change Λ₁ (s, y s, deriv y s) * Ψ₁ (s, y s) ≤ 2
        dsimp [Λ₁, Λ₁_aut, Ψ₁]
        rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hys_lt).elim), hys_norm, hderiv, hsingle, one_pow,
          mul_one, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
        refine ENNReal.ofReal_le_ofReal ?_
        have hinv : (20 - s)⁻¹ ≤ 1 := by
          rw [inv_eq_one_div, div_le_one (by linarith [hs.2])]
          linarith [hs.2]
        linarith
      calc Λ 0 (s, y s, deriv y s) * Ψ 0 (s, y s) + Λ 1 (s, y s, deriv y s) * Ψ 1 (s, y s)
          ≤ 16 + 2 := add_le_add hterm0 hterm1
        _ = 18 := by norm_num
    refine hpt.trans ?_
    rw [setLIntegral_const, Real.volume_Icc]
    norm_num
  have hFy : multiFactoredEnergy 1 3 Λ Ψ y < ⊤ :=
    hFy_le36.trans_lt (by norm_num)
  let admSet : Set (ℝ → EuclideanSpace ℝ (Fin 2)) :=
    {u | MemW1pInterval 2 1 3 u ∧ u ∈ twoEndpointTraj 2 1 3 X Y S}
  have hy_adm : y ∈ admSet := ⟨(mem_twoEndpointTraj_iff.mp hy_mem).1, hy_mem⟩
  have hinf_le36 : sInf (multiFactoredEnergy 1 3 Λ Ψ '' admSet) ≤ 36 :=
    (sInf_le (mem_image_of_mem _ hy_adm)).trans hFy_le36
  have hinf : sInf (multiFactoredEnergy 1 3 Λ Ψ '' admSet) < ⊤ :=
    hinf_le36.trans_lt (by norm_num)
  have hinf_toReal : (sInf (multiFactoredEnergy 1 3 Λ Ψ '' admSet)).toReal ≤ 36 := by
    have h := ENNReal.toReal_mono (by norm_num) hinf_le36
    simpa using h
  have hsum_d : ∑ i : Fin 2, mΨ i * d_g i = 3 := by
    rw [Fin.sum_univ_two]; simp [mΨ, d_g]; norm_num
  have hsum_α : ∑ i : Fin 2, mΨ i * α i = 3 := by
    rw [Fin.sum_univ_two]; simp [mΨ, α]; norm_num
  have hK : ‖X‖ + ((sInf (multiFactoredEnergy 1 3 Λ Ψ '' admSet)).toReal +
      (∑ i : Fin 2, mΨ i * d_g i) * (3 - 1)) / (∑ i : Fin 2, mΨ i * α i) < K := by
    have hX : ‖X‖ = 1 := by simp [X]
    rw [hX, hsum_d]
    dsimp [K]
    linarith
  have hlam : ((sInf (multiFactoredEnergy 1 3 Λ Ψ '' admSet)).toReal +
      (∑ i : Fin 2, mΨ i * d_g i) * (3 - 1)) / ((∑ i : Fin 2, mΨ i * α i) * (3 - 1)) < lam := by
    rw [hsum_d]
    dsimp [lam]
    linarith
  have hBΨ_ball : ∀ i : Fin 2, ∃ MΨ : ℝ, 0 ≤ MΨ ∧
      ∀ s ∈ Icc (1 : ℝ) 3, ∀ z ∈ Metric.closedBall 0 K, Ψ i (s, z) ≤ ENNReal.ofReal MΨ := by
    intro i
    fin_cases i
    · refine ⟨4, by norm_num, fun s hs _ _ ↦ ?_⟩
      change Ψ₀ (s, _) ≤ ENNReal.ofReal 4
      dsimp [Ψ₀]
      exact ENNReal.ofReal_le_ofReal (by linarith [hs.2])
    · refine ⟨1, zero_le_one, fun _ _ _ _ ↦ ?_⟩
      simp [Ψ, Ψ₁]
  have hCΨ_ball : ∀ i : Fin 2, ∀ z ∈ Metric.closedBall 0 K,
      ContinuousOn (fun s ↦ Ψ i (s, z)) (Icc (1 : ℝ) 3) := by
    intro i z _
    fin_cases i
    · change ContinuousOn (fun s ↦ Ψ₀ (s, z)) (Icc (1 : ℝ) 3)
      dsimp [Ψ₀]
      exact (ENNReal.continuous_ofReal.comp
        (continuous_const.add continuous_id)).continuousOn
    · change ContinuousOn (fun _ ↦ (1 : ℝ≥0∞)) (Icc (1 : ℝ) 3)
      exact continuousOn_const
  have hBw_ball : ∀ i : Fin 2, ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ s ∈ Icc (1 : ℝ) 3, ∀ z ∈ Metric.closedBall 0 K, ∀ v,
        ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom 1 3 (Λ i) → (Λ i (s, z, v)).toReal ≤ M₀ := by
    intro i
    fin_cases i
    · refine ⟨1, zero_lt_one, 4, by norm_num, fun s hs z _ v hv _ ↦ ?_⟩
      change (Λ₀ (s, z, v)).toReal ≤ 4
      dsimp [Λ₀]
      rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith [hs.1]) (sq_nonneg _))]
      have hv_sq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
      nlinarith [hs.1, hs.2]
    · refine ⟨1, zero_lt_one, 2, by norm_num, fun s _ z hz v hv _ ↦ ?_⟩
      rw [mem_closedBall_zero_iff] at hz
      have hz_lt : ‖z‖ < 20 := by dsimp [K] at hz; linarith
      change (Λ₁ (s, z, v)).toReal ≤ 2
      dsimp [Λ₁, Λ₁_aut]
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hz_lt).elim),
        ENNReal.toReal_ofReal (add_nonneg (sq_nonneg _) (inv_nonneg.mpr (sub_pos.mpr hz_lt).le))]
      have hv_sq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
      have hinv : (20 - ‖z‖)⁻¹ ≤ 1 := by
        dsimp [K] at hz
        rw [inv_eq_one_div, div_le_one (by linarith)]
        linarith
      linarith
  have hB'_ball : ∀ i : Fin 2, ∀ B,
      B ⊆ Icc (1 : ℝ) 3 ×ˢ (Metric.closedBall 0 K ×ˢ Metric.closedBall 0 lam) →
      IsWellInsideDom 1 3 (Λ i) (d i) B → ∃ M_b : ℝ, ∀ ω ∈ B, (Λ i ω).toReal ≤ M_b := by
    intro i B hB _
    fin_cases i
    · refine ⟨256, fun ω hω ↦ ?_⟩
      rcases hB hω with ⟨hs, _, hv⟩
      rw [mem_closedBall_zero_iff] at hv
      dsimp [lam] at hv
      change (Λ₀ ω).toReal ≤ 256
      dsimp [Λ₀]
      rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith [hs.1]) (sq_nonneg _))]
      have hv_sq : ‖ω.2.2‖ ^ 2 ≤ 64 := by nlinarith [norm_nonneg ω.2.2]
      nlinarith [hs.1, hs.2]
    · refine ⟨65, fun ω hω ↦ ?_⟩
      rcases hB hω with ⟨_, hz, hv⟩
      rw [mem_closedBall_zero_iff] at hz hv
      dsimp [K, lam] at hz hv
      have hz_lt : ‖ω.2.1‖ < 20 := by linarith
      change (Λ₁ ω).toReal ≤ 65
      dsimp [Λ₁, Λ₁_aut]
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hz_lt).elim),
        ENNReal.toReal_ofReal (add_nonneg (sq_nonneg _) (inv_nonneg.mpr (sub_pos.mpr hz_lt).le))]
      have hv_sq : ‖ω.2.2‖ ^ 2 ≤ 64 := by nlinarith [norm_nonneg ω.2.2]
      have hinv : (20 - ‖ω.2.1‖)⁻¹ ≤ 1 := by
        rw [inv_eq_one_div, div_le_one (by linarith)]
        linarith
      linarith
  have hDom_ball : ∀ i : Fin 2, (∀ s ∈ Icc (1 : ℝ) 3, ∀ z v, Λ i (s, z, v) < ⊤) ∨
      TendstoTopAtDomBoundary 1 3 (Λ i) (d i) (Icc (1 : ℝ) 3 ×ˢ Metric.closedBall 0 K) := by
    intro i
    fin_cases i
    · left
      intro _ _ _ _
      simp [Λ, Λ₀]
    · right
      have hL1 := tendstoTopAtDomBoundary_invBall (R := 20) (by norm_num)
        (fun v ↦ sq_nonneg ‖v‖) (Icc (1 : ℝ) 3 ×ˢ Metric.closedBall 0 K)
      have hΛ1 : Λ 1 = fun ω ↦
          if ‖ω.2.1‖ < 20 then ENNReal.ofReal ((20 - ‖ω.2.1‖)⁻¹ + ‖ω.2.2‖ ^ 2) else ⊤ := by
        ext ω
        dsimp [Λ, Λ₁, Λ₁_aut]
        by_cases hz : ‖ω.2.1‖ < 20
        · simp only [hz, ↓reduceIte, add_comm]
        · simp only [hz, ↓reduceIte]
      change TendstoTopAtDomBoundary 1 3 (Λ 1) euclidDistLike
        (Icc (1 : ℝ) 3 ×ˢ Metric.closedBall 0 K)
      rwa [hΛ1]
  have hy_sub_ball : y '' Icc (1 : ℝ) 3 ⊆ Metric.closedBall 0 K :=
    dim2RefCurve_image_subset_closedBall (by dsimp [K]; norm_num)
  have hgap : MultiNoLavrentievGapAt 2 1 3 Λ Ψ (twoEndpointTraj 2 1 3 X Y S) y := by
    refine multiNoLavrentievGapAt_twoEndpointTraj (by norm_num) (by norm_num)
      hBasic hS hStruct hd hy_mem hFy
      (fun i ↦ let ⟨MΨ, hM0, hM⟩ :=
        hBΨ_ball i; ⟨MΨ, hM0, fun s hs z hz ↦ hM s hs z (hy_sub_ball hz)⟩)
      (fun i z hz ↦ hCΨ_ball i z (hy_sub_ball hz))
      (fun i ↦ ⟨mΨ i, hmΨ i, fun s hs z _ ↦ hPΨ i s hs z⟩)
      (fun i ↦ let ⟨ν₀, hν₀, M₀, hM₀, hM⟩ := hBw_ball i
        ⟨ν₀, hν₀, M₀, hM₀, fun s hs z hz v hv hdom ↦ hM s hs z (hy_sub_ball hz) v hv hdom⟩)
      (fun i ↦ ⟨lam, by
        change (∫ s in Icc (1 : ℝ) 3, ‖deriv dim2RefCurve s‖) / (3 - 1) < 8
        rw [integral_norm_deriv_dim2RefCurve]
        norm_num,
        fun B hB hwell ↦ hB'_ball i B (hB.trans (Set.prod_mono Subset.rfl
          (Set.prod_mono hy_sub_ball Subset.rfl))) hwell⟩)
      fun i ↦ (hDom_ball i).imp_right fun hL ↦
        tendstoTopAtDomBoundary_iff.mpr fun r hr ↦
          let ⟨ρ, hρ, h⟩ := tendstoTopAtDomBoundary_iff.mp hL r hr
          ⟨ρ, hρ, fun s z v hdom hdist hmem ↦
            h s z v hdom hdist (Set.prod_mono Subset.rfl hy_sub_ball hmem)⟩
  have hphen : MultiNoLavrentievPhenomenon 2 1 3 Λ Ψ (twoEndpointTraj 2 1 3 X Y S) :=
    multiNoLavrentievPhenomenon_twoEndpointTraj_of_linearGrowth (by norm_num) (by norm_num)
      (by norm_num) hBasic hS hStruct hd hG hmΨ hPΨ hinf hK hlam
      hBΨ_ball hCΨ_ball hBw_ball hB'_ball hDom_ball
  exact ⟨Λ, Ψ, d, α, d_g, mΨ, K, lam, dim2StateSet_ne_univ, hBasic, hS, hStruct, hd, hG, hmΨ,
    hPΨ, hy_mem, hFy, hinf, hK, hlam, hBΨ_ball, hCΨ_ball, hBw_ball, hB'_ball, hDom_ball,
    hgap, hphen⟩

end Dim2Witnesses

end Papers.arxiv_2201_07222
