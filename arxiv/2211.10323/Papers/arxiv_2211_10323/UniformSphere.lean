module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Antônio do Couto Fernandes,
   "Möbius inversion of surfaces in the Minkowski 3-space", arXiv:2211.10323,
   https://arxiv.org/abs/2211.10323. Original paper copyright (c) 2022 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2211_10323.HadamardConvexity

import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Uniform Containing Tangent Sphere for Ovaloids (`\ref{prop:R}`) and Closed Surface Inversion

This module formalizes Lemma `\ref{prop:R}` and the closedness/submanifold preservation lemma
used in Theorem `\ref{teo:inv_ov}` of Marco Antônio do Couto Fernandes, "Möbius inversion of
surfaces in the Minkowski 3-space" (`arXiv:2211.10323`):

1. **Uniform containing tangent sphere (`\ref{prop:R}`)**:
   `exists_uniform_containingSphere_of_isOvaloid` constructs `R > 0` such that for every `p ∈ S`,
   every `q ∈ S \ {p}` lies strictly inside the Euclidean sphere `S_p(R)` centered at
   `p + R • N_E(p)` of radius `R` (`dist q (p + R • N_E(p)) < R`).
2. **Closedness and translation invariance**: `isClosedSurface_mobiusInvSet`,
   `isClosedSurface_translate`, and `isOvaloid_translate`.

## Main declarations

- `Papers.arxiv_2211_10323.exists_uniform_containingSphere_of_isOvaloid` (Lemma `\ref{prop:R}`)
- `Papers.arxiv_2211_10323.isClosedSurface_mobiusInvSet`
- `Papers.arxiv_2211_10323.isClosedSurface_translate`,
  `Papers.arxiv_2211_10323.isOvaloid_translate`

## Source correspondence

- `arXiv:2211.10323`, Section 4:
  `exists_uniform_containingSphere_of_isOvaloid`.
- `arXiv:2211.10323`, Section 4 (`\label{teo:inv_ov}` proof step):
  `isClosedSurface_mobiusInvSet`, `isOvaloid_translate`.
-/

public section

open ParametricSurface
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Topology

namespace Papers.arxiv_2211_10323

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Uniform Containing Sphere Lemma (`\ref{prop:R}`) -/

section UniformSphere

private lemma dist_sq_tangentSphere_eq {p q ν : ℝ³} (hν : ‖ν‖ = 1) (r : ℝ) :
    dist q (p + r • ν) ^ 2 = r ^ 2 - 2 * r * ⟪q - p, ν⟫_ℝ + ‖q - p‖ ^ 2 := by
  have heq : q - (p + r • ν) = (q - p) - r • ν := by abel
  rw [dist_eq_norm, heq, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, hν, one_pow, mul_one]
  ring

private lemma local_diagonal_lower_bound {S : Set ℝ³} (hS : IsOvaloid S) {p₀ : ℝ³}
    (hp₀ : p₀ ∈ S) :
    ∃ U : Set ℝ³, IsOpen U ∧ p₀ ∈ U ∧ ∃ c > 0,
      ∀ p ∈ S ∩ U, ∀ q ∈ S ∩ U, ∀ hp : p ∈ S,
        c * ‖q - p‖ ^ 2 ≤ ⟪q - p, (inwardNormal S hS ⟨p, hp⟩ : ℝ³)⟫_ℝ := by
  obtain ⟨φ, δ, η, W, s, hη_pos, hη_le, hW_open, hp₀W, hφ0, _, hφ_cd, hφ_nc, hφ_bij,
    hinw_eq, hpd₀, τ, hτ_cont, hτ_φ, hφ_τ⟩ := exists_sliceChart_inwardNormal hS hp₀
  have hδ_pos : 0 < δ := hη_pos.trans_le hη_le
  have hφ_on : ContDiffOn ℝ 2 φ (Metric.ball (0 : ℝ²) δ) := fun u hu ↦
    (hφ_cd u hu).contDiffWithinAt
  have hd1_on : ContDiffOn ℝ 1 (fderiv ℝ φ) (Metric.ball (0 : ℝ²) δ) :=
    hφ_on.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hd1_cont : ContinuousOn (fderiv ℝ φ) (Metric.ball (0 : ℝ²) δ) := hd1_on.continuousOn
  have hd2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ φ)) (Metric.ball (0 : ℝ²) δ) :=
    hd1_on.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  have hun_cont : ContinuousOn (fun u ↦ s • unitNormal φ u) (Metric.ball (0 : ℝ²) δ) := by
    intro u hu
    exact ((contDiffAt_unitNormal (hφ_cd u hu) (hφ_nc u hu)).continuousAt.const_smul
      s).continuousWithinAt
  let Φ : (ℝ² × ℝ²) × ℝ² → ℝ := fun z ↦
    ⟪fderiv ℝ (fderiv ℝ φ) z.1.1 z.2 z.2, s • unitNormal φ z.1.2⟫_ℝ
  let dom : Set ((ℝ² × ℝ²) × ℝ²) :=
    ((Metric.ball (0 : ℝ²) δ) ×ˢ (Metric.ball (0 : ℝ²) δ)) ×ˢ (Set.univ : Set ℝ²)
  have hΦ_cont : ContinuousOn Φ dom := by
    have hfst : ContinuousOn (fun z : (ℝ² × ℝ²) × ℝ² ↦ fderiv ℝ (fderiv ℝ φ) z.1.1) dom :=
      hd2_cont.comp (continuous_fst.comp continuous_fst).continuousOn fun _ hz ↦ hz.1.1
    have h1 : ContinuousOn (fun z : (ℝ² × ℝ²) × ℝ² ↦ fderiv ℝ (fderiv ℝ φ) z.1.1 z.2) dom :=
      hfst.clm_apply continuous_snd.continuousOn
    have h2 : ContinuousOn (fun z : (ℝ² × ℝ²) × ℝ² ↦ fderiv ℝ (fderiv ℝ φ) z.1.1 z.2 z.2) dom :=
      h1.clm_apply continuous_snd.continuousOn
    have h3 : ContinuousOn (fun z : (ℝ² × ℝ²) × ℝ² ↦ s • unitNormal φ z.1.2) dom :=
      hun_cont.comp (continuous_snd.comp continuous_fst).continuousOn fun _ hz ↦ hz.1.2
    exact h2.inner h3
  have hΦ_pos₀ : ∀ w ∈ Metric.sphere (0 : ℝ²) 1, 0 < Φ ((0, 0), w) := fun w hw ↦ by
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hw
      norm_num at hw
    let ℓ : ℝ³ →L[ℝ] ℝ := innerSL ℝ (s • unitNormal φ 0)
    have hfun : (fun u ↦ ⟪φ u - p₀, s • unitNormal φ 0⟫_ℝ) =
        fun u ↦ ℓ (φ u) - ⟪p₀, s • unitNormal φ 0⟫_ℝ := by
      ext u
      simp only [ℓ, innerSL_apply_apply, inner_sub_left]
      rw [real_inner_comm (s • unitNormal φ 0) (φ u)]
    have hf_sub : fderiv ℝ (fun u ↦ ⟪φ u - p₀, s • unitNormal φ 0⟫_ℝ) = fderiv ℝ (ℓ ∘ φ) := by
      ext u v; rw [hfun, fderiv_sub_const]; rfl
    have hhess : TauCeti.hessianQuadraticForm (fun u ↦ ⟪φ u - p₀, s • unitNormal φ 0⟫_ℝ) 0 w =
        Φ ((0, 0), w) := by
      rw [TauCeti.hessianQuadraticForm_apply, hf_sub, ← TauCeti.hessianQuadraticForm_apply,
        ℓ.hessianQuadraticForm_comp_left_apply (hφ_cd 0 (Metric.mem_ball_self hδ_pos)) w]
      dsimp only [Φ, ℓ]
      rw [innerSL_apply_apply, real_inner_comm]
    rw [← hhess]
    exact lt_of_le_of_ne (hpd₀.nonneg w) (Ne.symm fun h0 ↦ hw_ne (hpd₀.anisotropic w h0))
  have hS1_compact : IsCompact (Metric.sphere (0 : ℝ²) 1) := isCompact_sphere 0 1
  have hnh_prod : ∃ ρ > 0, ρ < η ∧
      ∀ u₁ ∈ Metric.closedBall (0 : ℝ²) ρ, ∀ u₂ ∈ Metric.closedBall (0 : ℝ²) ρ,
        ∀ w ∈ Metric.sphere (0 : ℝ²) 1, 0 < Φ ((u₁, u₂), w) := by
    have hΦ_open : ∀ w ∈ Metric.sphere (0 : ℝ²) 1,
        ∃ r > 0, r < η ∧
          ∀ z ∈ (Metric.ball (0 : ℝ²) r ×ˢ Metric.ball (0 : ℝ²) r) ×ˢ Metric.ball w r,
            0 < Φ z := by
      intro w _
      have hdom_open : IsOpen dom :=
        ((Metric.isOpen_ball.prod Metric.isOpen_ball).prod isOpen_univ)
      have hca : ContinuousAt Φ ((0, 0), w) :=
        hΦ_cont.continuousAt (hdom_open.mem_nhds
          ⟨⟨Metric.mem_ball_self hδ_pos, Metric.mem_ball_self hδ_pos⟩, trivial⟩)
      have hev := hca.eventually (isOpen_Ioi.mem_nhds (hΦ_pos₀ w ‹_›))
      rw [nhds_prod_eq] at hev
      obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := Filter.mem_prod_iff.mp hev
      rw [nhds_prod_eq] at hU₁
      obtain ⟨U₁₁, hU₁₁, U₁₂, hU₁₂, hsub₁⟩ := Filter.mem_prod_iff.mp hU₁
      obtain ⟨r₁, hr₁, hB₁⟩ := Metric.mem_nhds_iff.mp hU₁₁
      obtain ⟨r₂, hr₂, hB₂⟩ := Metric.mem_nhds_iff.mp hU₁₂
      obtain ⟨r₃, hr₃, hB₃⟩ := Metric.mem_nhds_iff.mp hU₂
      let r := min (min r₁ r₂) (min r₃ (η / 2))
      refine ⟨r, by positivity, ?_, fun z ⟨⟨hz11, hz12⟩, hz2⟩ ↦
          hsub ⟨hsub₁ ⟨hB₁ ?_, hB₂ ?_⟩, hB₃ ?_⟩⟩
      · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη_pos)
      · exact (Metric.mem_ball.mp hz11).trans_le ((min_le_left _ _).trans (min_le_left _ _))
      · exact (Metric.mem_ball.mp hz12).trans_le ((min_le_left _ _).trans (min_le_right _ _))
      · exact (Metric.mem_ball.mp hz2).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    choose r hr_pos hr_lt hr_prop using fun w : Metric.sphere (0 : ℝ²) 1 ↦ hΦ_open w.1 w.2
    have hcov : Metric.sphere (0 : ℝ²) 1 ⊆
        ⋃ w : Metric.sphere (0 : ℝ²) 1, Metric.ball w.1 (r w) :=
      fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hr_pos ⟨w, hw⟩)⟩
    obtain ⟨F, hF_cov⟩ := hS1_compact.elim_finite_subcover _ (fun _ ↦ Metric.isOpen_ball) hcov
    have hF_ne : F.Nonempty := by
      have hw0 : (!₂[1, 0] : ℝ²) ∈ Metric.sphere (0 : ℝ²) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        have hsq : ‖(!₂[1, 0] : ℝ²)‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
        nlinarith [norm_nonneg (!₂[1, 0] : ℝ²)]
      obtain ⟨w, hw_F, _⟩ := Set.mem_iUnion₂.mp (hF_cov hw0)
      exact ⟨w, hw_F⟩
    let rmin := F.inf' hF_ne r
    have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff hF_ne).mpr fun w _ ↦ hr_pos w
    have hrmin_lt : rmin < η := by
      obtain ⟨w, hwF⟩ := hF_ne
      exact (Finset.inf'_le r hwF).trans_lt (hr_lt w)
    refine ⟨rmin / 2, half_pos hrmin_pos, (half_lt_self hrmin_pos).trans hrmin_lt,
      fun u₁ hu₁ u₂ hu₂ w hw ↦ ?_⟩
    obtain ⟨w₀, hw₀_F, hw_ball⟩ := Set.mem_iUnion₂.mp (hF_cov hw)
    have hrmin_le : rmin ≤ r w₀ := Finset.inf'_le r hw₀_F
    refine hr_prop w₀ ((u₁, u₂), w) ⟨⟨?_, ?_⟩, hw_ball⟩
    · rw [Metric.mem_ball, dist_zero_right]
      have hu₁_le : ‖u₁‖ ≤ rmin / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu₁
      linarith
    · rw [Metric.mem_ball, dist_zero_right]
      have hu₂_le : ‖u₂‖ ≤ rmin / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu₂
      linarith
  obtain ⟨ρ, hρ_pos, hρ_lt, hΦ_pos⟩ := hnh_prod
  have hρ_sub_η : Metric.closedBall (0 : ℝ²) ρ ⊆ Metric.ball (0 : ℝ²) η :=
    Metric.closedBall_subset_ball hρ_lt
  have hρ_sub_δ : Metric.closedBall (0 : ℝ²) ρ ⊆ Metric.ball (0 : ℝ²) δ :=
    hρ_sub_η.trans (Metric.ball_subset_ball hη_le)
  have he0_mem : (!₂[1, 0] : ℝ²) ∈ Metric.sphere (0 : ℝ²) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖(!₂[1, 0] : ℝ²)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (!₂[1, 0] : ℝ²)]
  let Kdom : Set ((ℝ² × ℝ²) × ℝ²) :=
    (Metric.closedBall (0 : ℝ²) ρ ×ˢ Metric.closedBall (0 : ℝ²) ρ) ×ˢ Metric.sphere (0 : ℝ²) 1
  have hK_ne : Kdom.Nonempty :=
    ⟨((0, 0), !₂[1, 0]), ⟨Metric.mem_closedBall_self hρ_pos.le,
      Metric.mem_closedBall_self hρ_pos.le⟩, he0_mem⟩
  have hK_compact : IsCompact Kdom :=
    ((isCompact_closedBall 0 ρ).prod (isCompact_closedBall 0 ρ)).prod hS1_compact
  have hΦ_K : ContinuousOn Φ Kdom :=
    hΦ_cont.mono (Set.prod_mono (Set.prod_mono hρ_sub_δ hρ_sub_δ) (Set.subset_univ _))
  obtain ⟨zₘ, hzₘ_mem, hzₘ_min⟩ := hK_compact.exists_isMinOn hK_ne hΦ_K
  let m : ℝ := Φ zₘ
  have hm_pos : 0 < m := hΦ_pos zₘ.1.1 hzₘ_mem.1.1 zₘ.1.2 hzₘ_mem.1.2 zₘ.2 hzₘ_mem.2
  have hΦ_ge_m : ∀ u₁ ∈ Metric.closedBall (0 : ℝ²) ρ, ∀ u₂ ∈ Metric.closedBall (0 : ℝ²) ρ,
      ∀ w : ℝ², m * ‖w‖ ^ 2 ≤ Φ ((u₁, u₂), w) := fun u₁ hu₁ u₂ hu₂ w ↦ by
    by_cases hw0 : w = 0
    · simp [hw0, Φ]
    · have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
      let w₁ : ℝ² := (‖w‖⁻¹) • w
      have hw₁_mem : w₁ ∈ Metric.sphere (0 : ℝ²) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_cancel₀ hnw]
      have hw_eq : w = ‖w‖ • w₁ := by
        rw [smul_smul, mul_inv_cancel₀ hnw, one_smul]
      have hscale : Φ ((u₁, u₂), w) = Φ ((u₁, u₂), w₁) * ‖w‖ ^ 2 := by
        dsimp only [Φ]
        conv_lhs => rw [hw_eq]
        simp only [map_smul, smul_apply, real_inner_smul_left]
        ring
      have hmin_w1 : m ≤ Φ ((u₁, u₂), w₁) := hzₘ_min ⟨⟨hu₁, hu₂⟩, hw₁_mem⟩
      rw [hscale]
      exact mul_le_mul_of_nonneg_right hmin_w1 (sq_nonneg ‖w‖)
  obtain ⟨uₗ, huₗ_mem, huₗ_max⟩ := (isCompact_closedBall (0 : ℝ²) ρ).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hρ_pos.le⟩
    (hd1_cont.norm.mono hρ_sub_δ)
  let L : ℝ := ‖fderiv ℝ φ uₗ‖ + 1
  have hL_pos : 0 < L := by positivity
  have hL_bound : ∀ u ∈ Metric.closedBall (0 : ℝ²) ρ, ‖fderiv ℝ φ u‖ ≤ L := fun u hu ↦
    (huₗ_max hu).trans (by linarith)
  have hlip : ∀ u ∈ Metric.closedBall (0 : ℝ²) ρ, ∀ v ∈ Metric.closedBall (0 : ℝ²) ρ,
      ‖φ v - φ u‖ ≤ L * ‖v - u‖ := fun u hu v hv ↦ by
    refine (convex_closedBall (0 : ℝ²) ρ).norm_image_sub_le_of_norm_fderiv_le ?_ hL_bound hu hv
    intro z hz
    exact (hφ_cd z (hρ_sub_δ hz)).differentiableAt (by norm_num)
  let U : Set ℝ³ := W ∩ τ ⁻¹' Metric.ball (0 : ℝ²) ρ
  have hU_open : IsOpen U := hτ_cont.isOpen_inter_preimage hW_open Metric.isOpen_ball
  have hp₀U : p₀ ∈ U := by
    refine ⟨hp₀W, ?_⟩
    have hτ0 : τ p₀ = 0 := by rw [← hφ0]; exact hτ_φ 0 (Metric.mem_ball_self hδ_pos)
    simp [hτ0, hρ_pos]
  refine ⟨U, hU_open, hp₀U, m / (2 * L ^ 2), by positivity, fun p hpU q hqU hpS ↦ ?_⟩
  let u := τ p
  let v := τ q
  have hu_ball : u ∈ Metric.ball (0 : ℝ²) ρ := hpU.2.2
  have hv_ball : v ∈ Metric.ball (0 : ℝ²) ρ := hqU.2.2
  have hu_cball : u ∈ Metric.closedBall (0 : ℝ²) ρ := Metric.ball_subset_closedBall hu_ball
  have hv_cball : v ∈ Metric.closedBall (0 : ℝ²) ρ := Metric.ball_subset_closedBall hv_ball
  have hφu : φ u = p := hφ_τ p ⟨hpU.1, hpU.2.1⟩
  have hφv : φ v = q := hφ_τ q ⟨hqU.1, hqU.2.1⟩
  have hqp_norm : ‖q - p‖ ≤ L * ‖v - u‖ := by
    rw [← hφv, ← hφu]
    exact hlip u hu_cball v hv_cball
  have hinw_p : (inwardNormal S hS ⟨p, hpS⟩ : ℝ³) = s • unitNormal φ u := by
    have hu_eq : ⟨φ u, hφu.symm ▸ hpS⟩ = (⟨p, hpS⟩ : ↥S) := Subtype.ext hφu
    rw [← hu_eq]
    exact hinw_eq u (hρ_sub_η hu_cball) (hφu.symm ▸ hpS)
  rw [hinw_p]
  by_cases huv : v = u
  · have hqp0 : q = p := by rw [← hφv, ← hφu, huv]
    simp [hqp0]
  have hlower_uv : (m / 2) * ‖v - u‖ ^ 2 ≤ ⟪φ v - φ u, s • unitNormal φ u⟫_ℝ := by
    let g : ℝ → ℝ := fun t ↦ ⟪φ (u + t • (v - u)) - φ u, s • unitNormal φ u⟫_ℝ
    let g' : ℝ → ℝ := fun t ↦ ⟪fderiv ℝ φ (u + t • (v - u)) (v - u), s • unitNormal φ u⟫_ℝ
    let g'' : ℝ → ℝ := fun t ↦ Φ ((u + t • (v - u), u), v - u)
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, u + t • (v - u) ∈ Metric.closedBall (0 : ℝ²) ρ :=
      fun t ht ↦ by
        have hconv := (convex_closedBall (0 : ℝ²) ρ) hu_cball hv_cball
          (sub_nonneg.mpr ht.2) ht.1 (by ring)
        have hlin : (1 - t) • u + t • v = u + t • (v - u) := by
          rw [sub_smul, one_smul, smul_sub]
          abel
        rwa [hlin] at hconv
    have hseg_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 φ (u + t • (v - u)) := fun t ht ↦
      hφ_cd _ (hρ_sub_δ (hseg t ht))
    let ℓ : ℝ³ →L[ℝ] ℝ := innerSL ℝ (s • unitNormal φ u)
    have hg_d1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
      have hline : HasDerivAt (fun t : ℝ ↦ u + t • (v - u)) (v - u) t := by
        simpa using ((hasDerivAt_id t).smul_const (v - u)).const_add u
      have hcomp := (ℓ.hasFDerivAt.comp (u + t • (v - u))
        ((hseg_cd t ht).differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt t hline
      have hfun : g = fun t ↦ ℓ (φ (u + t • (v - u))) - ⟪φ u, s • unitNormal φ u⟫_ℝ := by
        ext t
        simp only [g, ℓ, innerSL_apply_apply, inner_sub_left]
        rw [real_inner_comm (s • unitNormal φ u)]
      rw [hfun]
      have hsub := hcomp.sub_const ⟪φ u, s • unitNormal φ u⟫_ℝ
      refine hsub.congr_deriv ?_
      dsimp only [g', ℓ]
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
    have hg_d2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t := fun t ht ↦ by
      have hline : HasDerivAt (fun t : ℝ ↦ u + t • (v - u)) (v - u) t := by
        simpa using ((hasDerivAt_id t).smul_const (v - u)).const_add u
      have hfd : HasFDerivAt (fun z ↦ fderiv ℝ φ z (v - u))
          ((fderiv ℝ (fderiv ℝ φ) (u + t • (v - u))).flip (v - u)) (u + t • (v - u)) :=
        (hseg_cd t ht).hasFDerivAt_fderiv_apply (by norm_num) (v - u)
      have hcomp := (ℓ.hasFDerivAt.comp (u + t • (v - u)) hfd)
      have hcompd := hcomp.comp_hasDerivAt t hline
      have hfun : g' = fun t ↦ ℓ (fderiv ℝ φ (u + t • (v - u)) (v - u)) := by
        ext t
        simp only [g', ℓ, innerSL_apply_apply]
        rw [real_inner_comm]
      rw [hfun]
      refine hcompd.congr_deriv ?_
      dsimp only [g'', Φ, ℓ]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        innerSL_apply_apply, real_inner_comm]
    have hg0 : g 0 = 0 := by simp [g]
    have hg'0 : g' 0 = 0 := by
      dsimp only [g']
      simp only [zero_smul, add_zero]
      have horth := unitNormal_mem_orthogonal_range_fderiv φ u
      have horth' := (fderiv ℝ φ u).rangeᗮ.smul_mem s horth
      rw [Submodule.mem_orthogonal] at horth'
      exact horth' (fderiv ℝ φ u (v - u)) ⟨v - u, rfl⟩
    let k : ℝ → ℝ := fun t ↦ g t - g 1 * t ^ 2
    let k' : ℝ → ℝ := fun t ↦ g' t - g 1 * (2 * t)
    have hk_cont : ContinuousOn k (Set.Icc 0 1) := fun t ht ↦
      ((hg_d1 t ht).continuousAt.sub
        (continuousAt_const.mul (continuousAt_id.pow 2))).continuousWithinAt
    have hk_eq : k 0 = k 1 := by simp [k, hg0]
    have hk_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt k (k' t) t := fun t ht ↦
      (hg_d1 t ⟨ht.1.le, ht.2.le⟩).sub (((hasDerivAt_pow 2 t).const_mul (g 1)).congr_deriv (by
        simp))
    obtain ⟨ξ, hξ, hk'ξ⟩ := exists_hasDerivAt_eq_zero zero_lt_one hk_cont hk_eq hk_deriv
    have hg'ξ : g' ξ = 2 * g 1 * ξ := by
      dsimp only [k'] at hk'ξ
      linarith
    have hg'_cont : ContinuousOn g' (Set.Icc 0 ξ) := fun t ht ↦
      (hg_d2 t ⟨ht.1, ht.2.trans hξ.2.le⟩).continuousAt.continuousWithinAt
    have hg'_d : ∀ t ∈ Set.Ioo 0 ξ, HasDerivAt g' (g'' t) t := fun t ht ↦
      hg_d2 t ⟨ht.1.le, ht.2.le.trans hξ.2.le⟩
    obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope g' g'' hξ.1 hg'_cont hg'_d
    have hθ1 : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2.le.trans hξ.2.le⟩
    have h2g1 : g'' θ = 2 * g 1 := by
      rw [hslope, hg'ξ, hg'0, sub_zero, sub_zero, mul_div_cancel_right₀ _ hξ.1.ne']
    have hge := hΦ_ge_m (u + θ • (v - u)) (hseg θ hθ1) u hu_cball (v - u)
    have hg1 : g 1 = ⟪φ v - φ u, s • unitNormal φ u⟫_ℝ := by simp [g]
    rw [← hg1]
    change m * ‖v - u‖ ^ 2 ≤ g'' θ at hge
    linarith
  have hsq_norm : ‖q - p‖ ^ 2 ≤ L ^ 2 * ‖v - u‖ ^ 2 := by
    calc ‖q - p‖ ^ 2 ≤ (L * ‖v - u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hqp_norm 2
      _ = L ^ 2 * ‖v - u‖ ^ 2 := by ring
  have hdiv : (m / (2 * L ^ 2)) * ‖q - p‖ ^ 2 ≤ (m / 2) * ‖v - u‖ ^ 2 := by
    have hL2 : (0 : ℝ) < L ^ 2 := sq_pos_of_ne_zero hL_pos.ne'
    calc (m / (2 * L ^ 2)) * ‖q - p‖ ^ 2
        ≤ (m / (2 * L ^ 2)) * (L ^ 2 * ‖v - u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_norm (by positivity)
      _ = (m / 2) * ‖v - u‖ ^ 2 := by field_simp [hL2.ne']
  rw [hφv, hφu] at hlower_uv
  exact hdiv.trans hlower_uv

/-- **Lemma `\ref{prop:R}`**: For every ovaloid `S ⊆ ℝ³`, there exists a uniform radius `R > 0`
such that for all `p ∈ S`, every `q ∈ S \ {p}` lies strictly inside the tangent sphere `S_p(R)`
centered at `p + R • N_E(p)` of radius `R`. -/
theorem exists_uniform_containingSphere_of_isOvaloid {S : Set ℝ³} (hS : IsOvaloid S) :
    ∃ R > 0, ∀ (p : ℝ³) (hp : p ∈ S) (q : ℝ³), q ∈ S → q ≠ p →
      dist q (p + R • (inwardNormal S hS ⟨p, hp⟩ : ℝ³)) < R := by
  have hcov_open : ∀ p₀ ∈ S, ∃ U : Set ℝ³, IsOpen U ∧ p₀ ∈ U ∧ ∃ c > 0,
      ∀ p ∈ S ∩ U, ∀ q ∈ S ∩ U, ∀ hp : p ∈ S,
        c * ‖q - p‖ ^ 2 ≤ ⟪q - p, (inwardNormal S hS ⟨p, hp⟩ : ℝ³)⟫_ℝ := fun p₀ hp₀ ↦
    local_diagonal_lower_bound hS hp₀
  choose U hUo hp₀U c hc_pos hc_bound using fun p₀ : ↥S ↦ hcov_open p₀.1 p₀.2
  have hS_cov : S ⊆ ⋃ p₀ : ↥S, U p₀ := fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hp₀U ⟨p, hp⟩⟩
  obtain ⟨F, hF_cov⟩ := hS.isCompact.elim_finite_subcover U hUo hS_cov
  have hF_ne : F.Nonempty := by
    obtain ⟨p, hpS⟩ := hS.nonempty
    obtain ⟨i, hiF, _⟩ := Set.mem_iUnion₂.mp (hF_cov hpS)
    exact ⟨i, hiF⟩
  let c₀ : ℝ := F.inf' hF_ne c
  have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff hF_ne).mpr fun i _ ↦ hc_pos i
  let K : Set (ℝ³ × ℝ³) := (S ×ˢ S) \ ⋃ i ∈ F, U i ×ˢ U i
  have hK_compact : IsCompact K := by
    refine (hS.isCompact.prod hS.isCompact).diff ?_
    exact isOpen_biUnion fun i _ ↦ (hUo i).prod (hUo i)
  have hK_ne_diag : ∀ z ∈ K, z.1 ≠ z.2 := fun ⟨p, q⟩ hz hEq ↦ by
    dsimp at hEq
    subst hEq
    obtain ⟨hpS, _⟩ := hz.1
    obtain ⟨i, hiF, hpUi⟩ := Set.mem_iUnion₂.mp (hF_cov hpS)
    exact hz.2 (Set.mem_biUnion hiF ⟨hpUi, hpUi⟩)
  let Φ_inn : ↥S × ℝ³ → ℝ := fun z ↦ ⟪z.2 - z.1.1, (inwardNormal S hS z.1 : ℝ³)⟫_ℝ
  have hΦ_cont : Continuous Φ_inn :=
    (continuous_snd.sub (continuous_subtype_val.comp continuous_fst)).inner
      (continuous_subtype_val.comp ((continuous_inwardNormal hS).comp continuous_fst))
  let K_sub : Set (↥S × ℝ³) := {z | (z.1.1, z.2) ∈ K}
  have hK_sub_compact : IsCompact K_sub := by
    let e : ↥S × ℝ³ → ℝ³ × ℝ³ := fun z ↦ (z.1.1, z.2)
    have he_ind : Topology.IsInducing e :=
      Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.id
    have he_img : e '' K_sub = K := by
      ext ⟨a, b⟩
      simp only [Set.mem_image, K_sub, Set.mem_ofPred_eq, e, Prod.exists, Subtype.exists]
      constructor
      · rintro ⟨x, hx, y, hxy, heq⟩; rcases heq; exact hxy
      · intro hxy; exact ⟨a, hxy.1.1, b, hxy, rfl⟩
    exact (he_ind.isCompact_iff).mpr (by rw [he_img]; exact hK_compact)
  let C_diag : ℝ := 1 / (2 * c₀) + 1
  have hC_diag_pos : 0 < C_diag := by positivity
  by_cases hK_empty : K = ∅
  · refine ⟨C_diag, hC_diag_pos, fun p hp q hq hqp ↦ ?_⟩
    have hpq_notK : (p, q) ∉ K := by rw [hK_empty]; exact Set.notMem_empty _
    have hpq_mem : (p, q) ∈ ⋃ i ∈ F, U i ×ˢ U i := by
      by_contra hnot
      exact hpq_notK ⟨⟨hp, hq⟩, hnot⟩
    obtain ⟨i, _, hpUi, hqUi⟩ := Set.mem_iUnion₂.mp hpq_mem
    have hlow : c₀ * ‖q - p‖ ^ 2 ≤ ⟪q - p, (inwardNormal S hS ⟨p, hp⟩ : ℝ³)⟫_ℝ :=
      (mul_le_mul_of_nonneg_right (Finset.inf'_le c ‹i ∈ F›) (sq_nonneg _)).trans
        (hc_bound i p ⟨hp, hpUi⟩ q ⟨hq, hqUi⟩ hp)
    have hqp_pos : 0 < ‖q - p‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hqp))
    have hnorm_inw := norm_inwardNormal hS ⟨p, hp⟩
    have hdsq := @dist_sq_tangentSphere_eq p q _ hnorm_inw C_diag
    have hsub : -2 * C_diag * ⟪q - p, (inwardNormal S hS ⟨p, hp⟩ : ℝ³)⟫_ℝ + ‖q - p‖ ^ 2 < 0 := by
      have h1 : 2 * C_diag * c₀ > 1 := by
        dsimp only [C_diag]
        field_simp [hc₀_pos.ne']
        nlinarith
      have h2 : 2 * C_diag * ⟪q - p, (inwardNormal S hS ⟨p, hp⟩ : ℝ³)⟫_ℝ ≥
          (2 * C_diag * c₀) * ‖q - p‖ ^ 2 := by
        calc 2 * C_diag * ⟪q - p, (inwardNormal S hS ⟨p, hp⟩ : ℝ³)⟫_ℝ
            ≥ 2 * C_diag * (c₀ * ‖q - p‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hlow (by positivity)
          _ = (2 * C_diag * c₀) * ‖q - p‖ ^ 2 := by ring
      nlinarith
    have hlt_sq : dist q (p + C_diag • (inwardNormal S hS ⟨p, hp⟩ : ℝ³)) ^ 2 < C_diag ^ 2 := by
      linarith
    exact (sq_lt_sq₀ dist_nonneg hC_diag_pos.le).mp hlt_sq
  · have hK_sub_ne : K_sub.Nonempty := by
      obtain ⟨⟨a, b⟩, hab⟩ := Set.nonempty_iff_ne_empty.mpr hK_empty
      exact ⟨(⟨a, hab.1.1⟩, b), hab⟩
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hK_sub_compact.exists_isMinOn hK_sub_ne hΦ_cont.continuousOn
    let δ₀ : ℝ := Φ_inn z₀
    have hδ₀_pos : 0 < δ₀ :=
      strictly_convex_of_isOvaloid hS z₀.1.2 hz₀_mem.1.2 (hK_ne_diag (z₀.1.1, z₀.2) hz₀_mem)
    obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := hK_compact.exists_isMaxOn
      (Set.nonempty_iff_ne_empty.mpr hK_empty)
      ((continuous_snd.sub continuous_fst).norm.pow 2).continuousOn
    let D₀ : ℝ := ‖w₀.2 - w₀.1‖ ^ 2 + 1
    have hD₀_pos : 0 < D₀ := by positivity
    let R : ℝ := max C_diag (D₀ / (2 * δ₀) + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le hC_diag_pos (le_max_left _ _)
    refine ⟨R, hR_pos, fun p hp q hq hqp ↦ ?_⟩
    have hnorm_inw := norm_inwardNormal hS ⟨p, hp⟩
    have hdsq := @dist_sq_tangentSphere_eq p q _ hnorm_inw R
    have hlt_sq : dist q (p + R • (inwardNormal S hS ⟨p, hp⟩ : ℝ³)) ^ 2 < R ^ 2 := by
      by_cases hpqK : (p, q) ∈ K
      · have hinn : δ₀ ≤ ⟪q - p, (inwardNormal S hS ⟨p, hp⟩ : ℝ³)⟫_ℝ :=
          hz₀_min (show ((⟨p, hp⟩, q) : ↥S × ℝ³) ∈ K_sub from hpqK)
        have hdist : ‖q - p‖ ^ 2 ≤ D₀ :=
          (hw₀_max hpqK).trans (by dsimp [D₀]; linarith)
        have hR_ge : D₀ / (2 * δ₀) + 1 ≤ R := le_max_right _ _
        have hmul : D₀ + 2 * δ₀ ≤ 2 * R * δ₀ := by
          calc D₀ + 2 * δ₀ = 2 * (D₀ / (2 * δ₀) + 1) * δ₀ := by field_simp [hδ₀_pos.ne']
            _ ≤ 2 * R * δ₀ := by nlinarith
        have hsub : -2 * R * ⟪q - p, (inwardNormal S hS ⟨p, hp⟩ : ℝ³)⟫_ℝ + ‖q - p‖ ^ 2 < 0 := by
          have h1 : 2 * R * δ₀ ≤ 2 * R * ⟪q - p, (inwardNormal S hS ⟨p, hp⟩ : ℝ³)⟫_ℝ :=
            mul_le_mul_of_nonneg_left hinn (by positivity)
          linarith
        linarith
      · have hpq_mem : (p, q) ∈ ⋃ i ∈ F, U i ×ˢ U i := by
          by_contra hnot
          exact hpqK ⟨⟨hp, hq⟩, hnot⟩
        obtain ⟨i, hiF, hpUi, hqUi⟩ := Set.mem_iUnion₂.mp hpq_mem
        have hlow : c₀ * ‖q - p‖ ^ 2 ≤ ⟪q - p, (inwardNormal S hS ⟨p, hp⟩ : ℝ³)⟫_ℝ :=
          (mul_le_mul_of_nonneg_right (Finset.inf'_le c hiF) (sq_nonneg _)).trans
            (hc_bound i p ⟨hp, hpUi⟩ q ⟨hq, hqUi⟩ hp)
        have hqp_pos : 0 < ‖q - p‖ ^ 2 :=
          sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hqp))
        have hR_ge : C_diag ≤ R := le_max_left _ _
        have h1 : 2 * R * c₀ > 1 := by
          have hc1 : 2 * C_diag * c₀ > 1 := by
            dsimp only [C_diag]
            field_simp [hc₀_pos.ne']
            nlinarith
          nlinarith [hc₀_pos, hR_ge]
        have h2 : (2 * R * c₀) * ‖q - p‖ ^ 2 ≤
            2 * R * ⟪q - p, (inwardNormal S hS ⟨p, hp⟩ : ℝ³)⟫_ℝ := by
          calc (2 * R * c₀) * ‖q - p‖ ^ 2 = 2 * R * (c₀ * ‖q - p‖ ^ 2) := by ring
            _ ≤ 2 * R * ⟪q - p, (inwardNormal S hS ⟨p, hp⟩ : ℝ³)⟫_ℝ :=
              mul_le_mul_of_nonneg_left hlow (by positivity)
        have hsub : -2 * R * ⟪q - p, (inwardNormal S hS ⟨p, hp⟩ : ℝ³)⟫_ℝ + ‖q - p‖ ^ 2 < 0 := by
          nlinarith
        linarith
    exact (sq_lt_sq₀ dist_nonneg hR_pos.le).mp hlt_sq

end UniformSphere

/-! ### 2. Closed Surface Inversion and Translation Invariance -/

section ClosedInversionAndTranslation

/-- If `S ⊆ ℝ³` is a closed surface disjoint from the light cone `lightCone`, then its Möbius
inversion `mobiusInvSet S` is also a closed surface. -/
theorem isClosedSurface_mobiusInvSet {S : Set ℝ³} (hS : IsClosedSurface S)
    (hdisj : Disjoint S lightCone) :
    IsClosedSurface (mobiusInvSet S) := by
  have himg : mobiusInvSet S = mobiusInv '' S := by
    rw [mobiusInvSet_eq_image_of_isCompact hS.isCompact, hdisj.sdiff_eq_left]
  have hcont : ContinuousOn mobiusInv S := fun p hp ↦
    (contDiffAt_mobiusInv (Set.disjoint_left.mp hdisj hp)).continuousAt.continuousWithinAt
  have hne : (mobiusInvSet S).Nonempty := by
    obtain ⟨p, hp⟩ := hS.nonempty
    exact ⟨mobiusInv p, himg ▸ ⟨p, hp, rfl⟩⟩
  have hcomp : IsCompact (mobiusInvSet S) := himg ▸ hS.isCompact.image_of_continuousOn hcont
  have hconn : IsConnected (mobiusInvSet S) := himg ▸ hS.isConnected.image mobiusInv hcont
  have hsub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) ∞ 2 (mobiusInvSet S) := by
    have hopen_lc : IsOpen (lightConeᶜ : Set ℝ³) := isClosed_lightCone.isOpen_compl
    have hS_open := Manifold.isEmbeddedSubmanifold_inter_isOpen hS.isEmbeddedSubmanifold hopen_lc
    rw [Manifold.isEmbeddedSubmanifold_iff]
    refine ⟨by simp, fun q hq ↦ ?_⟩
    have hqLC : q ∉ lightCone := Set.disjoint_left.mp
      (disjoint_mobiusInvSet_lightCone_of_isCompact hS.isCompact) hq
    have hpS : mobiusInv q ∈ S := by
      rw [himg] at hq
      obtain ⟨p, hp, hpq⟩ := hq
      have hpLC : p ∉ lightCone := Set.disjoint_left.mp hdisj hp
      rwa [← hpq, mobiusInv_mobiusInv hpLC]
    let p := mobiusInv q
    have hpLC : p ∉ lightCone := mobiusInv_mem_compl_lightCone hqLC
    obtain ⟨_, he_charts⟩ := (Manifold.isEmbeddedSubmanifold_iff 𝓘(ℝ, ℝ³) ∞ 2 _).mp hS_open
    obtain ⟨e, hpsrc, hslice, he, hesymm⟩ := he_charts p ⟨hpS, hpLC⟩
    let U := (lightConeᶜ : Set ℝ³) ∩ mobiusInv ⁻¹' (e.source ∩ lightConeᶜ)
    have hcont_mob : ContinuousOn mobiusInv lightConeᶜ := fun z hz ↦
      (contDiffAt_mobiusInv hz).continuousAt.continuousWithinAt
    have hU_open : IsOpen U :=
      hcont_mob.isOpen_inter_preimage hopen_lc (e.open_source.inter hopen_lc)
    have hmem_pre : ∀ z, z ∈ U ↔ z ∉ lightCone ∧ mobiusInv z ∈ e.source := fun z ↦ by
      refine ⟨fun ⟨hzLC, hze, _⟩ ↦ ⟨hzLC, hze⟩, fun ⟨hzLC, hze⟩ ↦
        ⟨hzLC, hze, mobiusInv_mem_compl_lightCone hzLC⟩⟩
    let V := e.target ∩ e.symm ⁻¹' (e.source ∩ lightConeᶜ)
    have hV_open : IsOpen V :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target (e.open_source.inter hopen_lc)
    let e' : OpenPartialHomeomorph ℝ³ ((Fin 2 → ℝ) × (Fin (Module.finrank ℝ ℝ³ - 2) → ℝ)) :=
      { toFun := fun z ↦ e (mobiusInv z)
        invFun := fun w ↦ mobiusInv (e.symm w)
        source := U
        target := V
        map_source' := fun z hz ↦ by
          obtain ⟨hzLC, hze⟩ := (hmem_pre z).mp hz
          refine ⟨e.map_source hze, ?_⟩
          simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff]
          rw [e.left_inv hze]
          exact ⟨hze, mobiusInv_mem_compl_lightCone hzLC⟩
        map_target' := fun w hw ↦ by
          obtain ⟨_, hw_src, hw_lc⟩ := hw
          rw [hmem_pre]
          refine ⟨mobiusInv_mem_compl_lightCone hw_lc, ?_⟩
          rwa [mobiusInv_mobiusInv hw_lc]
        left_inv' := fun z hz ↦ by
          obtain ⟨hzLC, hze⟩ := (hmem_pre z).mp hz
          rw [e.left_inv hze, mobiusInv_mobiusInv hzLC]
        right_inv' := fun w hw ↦ by
          obtain ⟨hw_tgt, _, hw_lc⟩ := hw
          change e (mobiusInv (mobiusInv (e.symm w))) = w
          rw [mobiusInv_mobiusInv hw_lc, e.right_inv hw_tgt]
        open_source := hU_open
        open_target := hV_open
        continuousOn_toFun :=
          e.continuousOn.comp (hcont_mob.mono fun z hz ↦ hz.1) fun z hz ↦ hz.2.1
        continuousOn_invFun :=
          hcont_mob.comp (e.continuousOn_symm.mono fun _ h ↦ h.1) fun w hw ↦ hw.2.2 }
    refine ⟨e', (hmem_pre q).mpr ⟨hqLC, hpsrc⟩, fun z hz ↦ ?_, ?_, ?_⟩
    · obtain ⟨hzLC, hze⟩ := (hmem_pre z).mp hz
      change z ∈ mobiusInvSet S ↔ (e (mobiusInv z)).2 = 0
      have hhs := (hslice (mobiusInv z) hze).mp
      constructor
      · intro hzS
        rw [himg] at hzS
        obtain ⟨w, hwS, hwz⟩ := hzS
        have hwLC : w ∉ lightCone := Set.disjoint_left.mp hdisj hwS
        have hmz : mobiusInv z = w := by rw [← hwz, mobiusInv_mobiusInv hwLC]
        exact hhs ⟨hmz ▸ hwS, mobiusInv_mem_compl_lightCone hzLC⟩
      · intro h0
        have hmem := (hslice (mobiusInv z) hze).mpr h0
        rw [himg]
        exact ⟨mobiusInv z, hmem.1, mobiusInv_mobiusInv hzLC⟩
    · intro z hz
      have hze := ((hmem_pre z).mp hz).2
      have hzLC := ((hmem_pre z).mp hz).1
      have he_cd := he.contMDiffAt (e.open_source.mem_nhds hze)
      have hm_cd : ContMDiffAt 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ³) ∞ mobiusInv z :=
        ((contDiffAt_mobiusInv hzLC).of_le le_top).contMDiffAt
      exact (he_cd.comp z hm_cd).contMDiffWithinAt
    · intro w hw
      have hw_tgt := hw.1
      have hw_lc : e.symm w ∉ lightCone := hw.2.2
      have hm_cd : ContMDiffAt 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ³) ∞ mobiusInv (e.symm w) :=
        ((contDiffAt_mobiusInv hw_lc).of_le le_top).contMDiffAt
      have hes_cd := hesymm.contMDiffAt (e.open_target.mem_nhds hw_tgt)
      exact (hm_cd.comp w hes_cd).contMDiffWithinAt
  exact ⟨hne, hcomp, hconn, hsub⟩

/-- A translation `(· + v) '' S` of a closed surface `S ⊆ ℝ³` is a closed surface. -/
theorem isClosedSurface_translate {S : Set ℝ³} (hS : IsClosedSurface S) (v : ℝ³) :
    IsClosedSurface ((· + v) '' S) := by
  have htr : Continuous fun x : ℝ³ ↦ x + v := continuous_id.add continuous_const
  have hne : ((· + v) '' S).Nonempty := hS.nonempty.image (· + v)
  have hcomp : IsCompact ((· + v) '' S) := hS.isCompact.image htr
  have hconn : IsConnected ((· + v) '' S) := hS.isConnected.image _ htr.continuousOn
  have hsub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) ∞ 2 ((· + v) '' S) := by
    obtain ⟨_, he_charts⟩ := (Manifold.isEmbeddedSubmanifold_iff 𝓘(ℝ, ℝ³) ∞ 2 S).mp
      hS.isEmbeddedSubmanifold
    rw [Manifold.isEmbeddedSubmanifold_iff]
    refine ⟨by simp, fun q hq ↦ ?_⟩
    obtain ⟨p, hpS, rfl⟩ := hq
    obtain ⟨e, hpsrc, hslice, he, hesymm⟩ := he_charts p hpS
    let e' : OpenPartialHomeomorph ℝ³ ((Fin 2 → ℝ) × (Fin (Module.finrank ℝ ℝ³ - 2) → ℝ)) :=
      { toFun := fun z ↦ e (z - v)
        invFun := fun w ↦ e.symm w + v
        source := (fun z ↦ z - v) ⁻¹' e.source
        target := e.target
        map_source' := fun z hz ↦ e.map_source hz
        map_target' := fun w hw ↦ by
          change e.symm w + v - v ∈ e.source
          rw [add_sub_cancel_right]
          exact e.map_target hw
        left_inv' := fun z hz ↦ by
          rw [e.left_inv hz, sub_add_cancel]
        right_inv' := fun w hw ↦ by
          change e (e.symm w + v - v) = w
          rw [add_sub_cancel_right, e.right_inv hw]
        open_source := e.open_source.preimage (continuous_id.sub continuous_const)
        open_target := e.open_target
        continuousOn_toFun :=
          e.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
            fun _ h ↦ h
        continuousOn_invFun :=
          (e.continuousOn_symm.add continuousOn_const) }
    refine ⟨e', by change p + v - v ∈ e.source; rwa [add_sub_cancel_right], fun z hz ↦ ?_,
      ?_, ?_⟩
    · have hz' : z - v ∈ e.source := hz
      change z ∈ (· + v) '' S ↔ (e (z - v)).2 = 0
      rw [← hslice (z - v) hz']
      constructor
      · rintro ⟨w, hwS, rfl⟩; simpa using hwS
      · intro hw; exact ⟨z - v, hw, sub_add_cancel z v⟩
    · intro z hz
      have he_cd := he.contMDiffAt (e.open_source.mem_nhds hz)
      have hsub_cd : ContMDiffAt 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ³) ∞ (fun w ↦ w - v) z :=
        (contDiff_id.sub contDiff_const).contDiffAt.contMDiffAt
      exact (he_cd.comp z hsub_cd).contMDiffWithinAt
    · intro w hw
      have hes_cd := hesymm.contMDiffAt (e.open_target.mem_nhds hw)
      have hadd_cd : ContMDiffAt 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ³) ∞ (fun x ↦ x + v) (e.symm w) :=
        (contDiff_id.add contDiff_const).contDiffAt.contMDiffAt
      exact (hadd_cd.comp w hes_cd).contMDiffWithinAt
  exact ⟨hne, hcomp, hconn, hsub⟩

/-- A translation `(· + v) '' S` of an ovaloid `S ⊆ ℝ³` is an ovaloid. -/
theorem isOvaloid_translate {S : Set ℝ³} (hS : IsOvaloid S) (v : ℝ³) :
    IsOvaloid ((· + v) '' S) := by
  have hclosed := isClosedSurface_translate hS.isClosedSurface v
  have hS2 : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) 2 2 S :=
    Manifold.isEmbeddedSubmanifold_mono_regularity (by simp) hS.isEmbeddedSubmanifold
  have hSv2 : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) 2 2 ((· + v) '' S) :=
    Manifold.isEmbeddedSubmanifold_mono_regularity (by simp) hclosed.isEmbeddedSubmanifold
  refine ⟨hclosed, ?_⟩
  rintro q ⟨p, hpS, rfl⟩
  obtain ⟨φ, δ, _, hδ_pos, _, _, hφ0, hφ_cd, hφ_nc, hφ_bij, _⟩ :=
    exists_sliceChart_param le_rfl hS2 hpS
  have hφ_cd0 := hφ_cd 0 (Metric.mem_ball_self hδ_pos)
  have hφ_nc0 := hφ_nc 0 (Metric.mem_ball_self hδ_pos)
  have hφS : ∀ᶠ u in 𝓝 0, φ u ∈ S :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun u hu ↦ (hφ_bij.mapsTo hu).1
  let ψ : ℝ² → ℝ³ := fun u ↦ φ u + v
  have hψ_cd : ContDiffAt ℝ 2 ψ 0 := hφ_cd0.add contDiffAt_const
  have hψ0 : ψ 0 = p + v := by simp [ψ, hφ0]
  have hfderiv : fderiv ℝ ψ = fderiv ℝ φ := by
    ext u w
    have h : ψ = fun z ↦ φ z + v := rfl
    rw [h, fderiv_add_const]
  have hpt : ∀ i : Fin 2, paramTangent ψ 0 i = paramTangent φ 0 i := fun i ↦ by
    simp [paramTangent_def, hfderiv]
  have hψ_nc : normalCross ψ 0 ≠ 0 := by
    simpa [normalCross_def, hpt 0, hpt 1] using hφ_nc0
  have hun : unitNormal ψ 0 = unitNormal φ 0 := by
    simp [unitNormal_def, normalCross_def, hpt 0, hpt 1]
  have hψS : ∀ᶠ u in 𝓝 0, ψ u ∈ (· + v) '' S := by
    filter_upwards [hφS] with u hu
    exact ⟨φ u, hu, rfl⟩
  have hheight : (fun u ↦ ⟪ψ u - (p + v), unitNormal ψ 0⟫_ℝ) =
      fun u ↦ ⟪φ u - p, unitNormal φ 0⟫_ℝ := by
    ext u
    simp [ψ, hun, add_sub_add_right_eq_sub]
  have hA1 := hS.hasA1PlusContactAt hpS
  rw [hasA1PlusContactAt_iff_morseIndex_of_unitNormal le_rfl hS2 hφ_cd0 hφ0 hφ_nc0 hφS
    (unitNormal_mem_orthogonal_range_fderiv φ 0) (norm_unitNormal_of_ne_zero hφ_nc0)] at hA1
  rw [hasA1PlusContactAt_iff_morseIndex_of_unitNormal le_rfl hSv2 hψ_cd hψ0 hψ_nc hψS
    (unitNormal_mem_orthogonal_range_fderiv ψ 0) (norm_unitNormal_of_ne_zero hψ_nc)]
  simpa [hheight] using hA1

end ClosedInversionAndTranslation

end Papers.arxiv_2211_10323
