module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, Xiaoxi Jia, Christian
   Kanzow, Patrick Mehlitz, "Constrained composite optimization and augmented Lagrangian
   methods", arXiv:2203.05276 (v1), https://arxiv.org/abs/2203.05276, DOI:
   https://doi.org/10.1007/s10107-022-01922-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2203_05276.Defs
import PaperLib.Optimization.VariationalAnalysis.AsplundEnvelope
import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient

/-!
# Preliminaries, Squared Distance Smoothness, and Augmented Lagrangian Structure

Variational-analytic preliminaries on metric projections and limiting normal cones, smoothness and
gradient calculus of the squared distance composition (`lem:squared_distance`), subdifferential and
slack-elimination properties of the augmented Lagrangian (`eq:dLS`, `eq:z`, `eq:L`,
`rem:convex_rhs`), and structural regularity and proximal separability of the inner subproblem
decomposition (`eq:fz`, `eq:gz`) from De Marchi–Jia–Kanzow–Mehlitz (`arXiv:2203.05276v1`), proved
under standard Lean axioms.

## Main declarations

- `sub_mem_innerLimitingNormalCone_of_mem_nearestPts`,
  `sub_mem_innerLimitingNormalCone_iff_mem_nearestPts_of_convex`,
  `innerLimitingNormalCone_eq_outerLimit_cone_sub_nearestPts`.
- `squaredDistComp`, `hasGradientAt_half_infDist_sq_of_convex`,
  `contDiff_one_half_infDist_sq_of_convex`,
  `lipschitzWith_one_gradient_half_infDist_sq_of_convex`, `lem_squared_distance`,
  `locallyLipschitz_gradient_squaredDistComp`.
- `mem_innerLimitingSubdiff_augLagSlack_iff`, `isMinOn_augLagSlack_snd_iff_mem_nearestPts`,
  `augLag_eq_iInf_augLagSlack`, `isGlobalMin_augLag_iff`, `isLocalMin_augLag_iff`,
  `augLagSmooth`, `contDiff_one_augLagSmooth_of_convex`,
  `locallyLipschitz_gradient_augLagSmooth_of_convex`.
- `contDiff_one_augLagSlackSmooth`, `locallyLipschitz_gradient_augLagSlackSmooth`,
  `isProperPotential_augLagSlackNonsmooth`, `lowerSemicontinuous_augLagSlackNonsmooth`,
  `highOrderProxThreshold_augLagSlackNonsmooth_eq`,
  `mem_highOrderProxOp_augLagSlackNonsmooth_iff`.

## Source correspondence

Anchored to `arXiv:2203.05276v1`:

- `eq:projcone` (`TeX/Text/Preliminaries.tex:89-103`):
  `sub_mem_innerLimitingNormalCone_of_mem_nearestPts`,
  `sub_mem_innerLimitingNormalCone_iff_mem_nearestPts_of_convex`,
  `innerLimitingNormalCone_eq_outerLimit_cone_sub_nearestPts`.
- `lem:squared_distance` (`TeX/Text/Preliminaries.tex:115-139`): `squaredDistComp`,
  `hasGradientAt_half_infDist_sq_of_convex`, `contDiff_one_half_infDist_sq_of_convex`,
  `lipschitzWith_one_gradient_half_infDist_sq_of_convex`, `lem_squared_distance`,
  `locallyLipschitz_gradient_squaredDistComp`.
- `eq:dLS`, `eq:z`, `eq:L` (`TeX/Text/ALM/ALM.tex:75-122`):
  `mem_innerLimitingSubdiff_augLagSlack_iff`, `isMinOn_augLagSlack_snd_iff_mem_nearestPts`,
  `augLag_eq_iInf_augLagSlack`, `isGlobalMin_augLag_iff`, `isLocalMin_augLag_iff`.
- `rem:convex_rhs` (`TeX/Text/ALM/ALM.tex:124-138`): `augLagSmooth`,
  `contDiff_one_augLagSmooth_of_convex`, `locallyLipschitz_gradient_augLagSmooth_of_convex`.
- `eq:fz`, `eq:gz` (`TeX/Text/FB/ALMinner.tex:5-56`): `contDiff_one_augLagSlackSmooth`,
  `locallyLipschitz_gradient_augLagSlackSmooth`, `isProperPotential_augLagSlackNonsmooth`,
  `lowerSemicontinuous_augLagSlackNonsmooth`, `highOrderProxThreshold_augLagSlackNonsmooth_eq`,
  `mem_highOrderProxOp_augLagSlackNonsmooth_iff`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level errata.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2203_05276

/-! ### Private Local-Lipschitz and Moreau Helpers -/

section PrivateHelpers

private lemma locallyLipschitzAt_bilin {E G₁ G₂ G₃ : Type*}
    [PseudoMetricSpace E] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [NormedAddCommGroup G₃] [NormedSpace ℝ G₃]
    (B : G₁ →L[ℝ] G₂ →L[ℝ] G₃) {u : E → G₁} {v : E → G₂} {x : E}
    (hu : LocallyLipschitzAt u x) (hv : LocallyLipschitzAt v x) :
    LocallyLipschitzAt (fun z ↦ B (u z) (v z)) x := by
  obtain ⟨Ku, U, hU, hlu⟩ := hu
  obtain ⟨Kv, V, hV, hlv⟩ := hv
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU hV)
  let r₀ : ℝ := min r 1
  have hr₀ : 0 < r₀ := lt_min hr zero_lt_one
  have hsub : Metric.ball x r₀ ⊆ U ∩ V := fun z hz ↦
    hball (Metric.ball_subset_ball (min_le_left _ _) hz)
  let Mu : ℝ := ‖u x‖ + (Ku : ℝ) * r₀
  let Mv : ℝ := ‖v x‖ + (Kv : ℝ) * r₀
  have hMu : ∀ z ∈ Metric.ball x r₀, ‖u z‖ ≤ Mu := fun z hz ↦ by
    have hd : dist (u z) (u x) ≤ (Ku : ℝ) * dist z x :=
      hlu.dist_le_mul z (hsub hz).1 x (hsub (Metric.mem_ball_self hr₀)).1
    have hzx : dist z x ≤ r₀ := (Metric.mem_ball.1 hz).le
    have htr : ‖u z‖ ≤ ‖u x‖ + dist (u z) (u x) := by
      rw [dist_eq_norm]
      simpa [add_sub_cancel] using norm_add_le (u x) (u z - u x)
    have hmul := mul_le_mul_of_nonneg_left hzx Ku.coe_nonneg
    dsimp only [Mu]; linarith
  have hMv : ∀ z ∈ Metric.ball x r₀, ‖v z‖ ≤ Mv := fun z hz ↦ by
    have hd : dist (v z) (v x) ≤ (Kv : ℝ) * dist z x :=
      hlv.dist_le_mul z (hsub hz).2 x (hsub (Metric.mem_ball_self hr₀)).2
    have hzx : dist z x ≤ r₀ := (Metric.mem_ball.1 hz).le
    have htr : ‖v z‖ ≤ ‖v x‖ + dist (v z) (v x) := by
      rw [dist_eq_norm]
      simpa [add_sub_cancel] using norm_add_le (v x) (v z - v x)
    have hmul := mul_le_mul_of_nonneg_left hzx Kv.coe_nonneg
    dsimp only [Mv]; linarith
  let K : ℝ≥0 := (‖B‖ * ((Ku : ℝ) * Mv + Mu * (Kv : ℝ))).toNNReal
  refine ⟨K, Metric.ball x r₀, Metric.ball_mem_nhds x hr₀,
    lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ ?_⟩
  have hsplit : B (u y) (v y) - B (u z) (v z) =
      B (u y - u z) (v y) + B (u z) (v y - v z) := by
    simp only [map_sub, sub_apply]
    abel
  rw [dist_eq_norm, hsplit]
  have h1 : ‖B (u y - u z) (v y)‖ ≤ ‖B‖ * ‖u y - u z‖ * Mv := by
    calc ‖B (u y - u z) (v y)‖ ≤ ‖B (u y - u z)‖ * ‖v y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖B‖ * ‖u y - u z‖) * Mv :=
        mul_le_mul (ContinuousLinearMap.le_opNorm B _) (hMv y hy) (norm_nonneg _)
          (mul_nonneg (norm_nonneg B) (norm_nonneg _))
      _ = ‖B‖ * ‖u y - u z‖ * Mv := by ring
  have h2 : ‖B (u z) (v y - v z)‖ ≤ ‖B‖ * Mu * ‖v y - v z‖ := by
    calc ‖B (u z) (v y - v z)‖ ≤ ‖B (u z)‖ * ‖v y - v z‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖B‖ * ‖u z‖) * ‖v y - v z‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm B _) (norm_nonneg _)
      _ ≤ (‖B‖ * Mu) * ‖v y - v z‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hMu z hz) (norm_nonneg B)) (norm_nonneg _)
      _ = ‖B‖ * Mu * ‖v y - v z‖ := by ring
  have hdu : ‖u y - u z‖ ≤ (Ku : ℝ) * dist y z := by
    rw [← dist_eq_norm]
    exact hlu.dist_le_mul y (hsub hy).1 z (hsub hz).1
  have hdv : ‖v y - v z‖ ≤ (Kv : ℝ) * dist y z := by
    rw [← dist_eq_norm]
    exact hlv.dist_le_mul y (hsub hy).2 z (hsub hz).2
  have hMv_nn : 0 ≤ Mv := (norm_nonneg _).trans (hMv x (Metric.mem_ball_self hr₀))
  have hMu_nn : 0 ≤ Mu := (norm_nonneg _).trans (hMu x (Metric.mem_ball_self hr₀))
  have hK_nn : 0 ≤ ‖B‖ * ((Ku : ℝ) * Mv + Mu * (Kv : ℝ)) := by positivity
  have hK_eq : (K : ℝ) = ‖B‖ * ((Ku : ℝ) * Mv + Mu * (Kv : ℝ)) := Real.coe_toNNReal _ hK_nn
  rw [hK_eq]
  calc ‖B (u y - u z) (v y) + B (u z) (v y - v z)‖
      ≤ ‖B (u y - u z) (v y)‖ + ‖B (u z) (v y - v z)‖ := norm_add_le _ _
    _ ≤ ‖B‖ * ‖u y - u z‖ * Mv + ‖B‖ * Mu * ‖v y - v z‖ := add_le_add h1 h2
    _ ≤ ‖B‖ * ((Ku : ℝ) * dist y z) * Mv + ‖B‖ * Mu * ((Kv : ℝ) * dist y z) := by
      refine add_le_add ?_ ?_
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdu (norm_nonneg B)) hMv_nn
      · exact mul_le_mul_of_nonneg_left hdv (mul_nonneg (norm_nonneg B) hMu_nn)
    _ = ‖B‖ * ((Ku : ℝ) * Mv + Mu * (Kv : ℝ)) * dist y z := by ring

private lemma locallyLipschitzAt_adjoint_apply {E X Y : Type*}
    [PseudoMetricSpace E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {L : E → X →L[ℝ] Y} {v : E → Y} {x : E}
    (hL : LocallyLipschitzAt L x) (hv : LocallyLipschitzAt v x) :
    LocallyLipschitzAt (fun z ↦ (L z).adjoint (v z)) x := by
  have hadj_lip : LipschitzWith 1 (ContinuousLinearMap.adjoint : (X →L[ℝ] Y) → Y →L[ℝ] X) :=
    ContinuousLinearMap.adjoint.isometry.lipschitzWith
  have hL_adj : LocallyLipschitzAt (fun z ↦ (L z).adjoint) x :=
    (hadj_lip.locallyLipschitzAt (L x)).comp hL
  exact locallyLipschitzAt_bilin (ContinuousLinearMap.id ℝ (Y →L[ℝ] X)) hL_adj hv

private lemma convex_epigraph_charIndicator {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    {D : Set Y} (hD : Convex ℝ D) :
    Convex ℝ {q : Y × ℝ | charIndicator D q.1 ≤ (q.2 : EReal)} := by
  rintro ⟨y₁, r₁⟩ hy₁ ⟨y₂, r₂⟩ hy₂ a b ha hb hab
  change charIndicator D (a • y₁ + b • y₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
  have hmem₁ : y₁ ∈ D := by
    by_contra h1
    have htop : charIndicator D y₁ = ⊤ := charIndicator_of_notMem h1
    change charIndicator D y₁ ≤ (r₁ : EReal) at hy₁
    rw [htop] at hy₁
    exact EReal.coe_ne_top r₁ (top_le_iff.mp hy₁)
  have hmem₂ : y₂ ∈ D := by
    by_contra h2
    have htop : charIndicator D y₂ = ⊤ := charIndicator_of_notMem h2
    change charIndicator D y₂ ≤ (r₂ : EReal) at hy₂
    rw [htop] at hy₂
    exact EReal.coe_ne_top r₂ (top_le_iff.mp hy₂)
  change charIndicator D y₁ ≤ (r₁ : EReal) at hy₁
  change charIndicator D y₂ ≤ (r₂ : EReal) at hy₂
  rw [charIndicator_of_mem hmem₁, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hy₁
  rw [charIndicator_of_mem hmem₂, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hy₂
  rw [charIndicator_of_mem (hD hmem₁ hmem₂ ha hb hab), ← EReal.coe_zero, EReal.coe_le_coe_iff]
  positivity

private lemma highOrderMoreauEnv_two_eq_moreauYosida_one {Y : Type*} [SeminormedAddCommGroup Y]
    (ψ : Y → EReal) (y : Y) :
    highOrderMoreauEnv ψ 2 1 y = TauCeti.moreauYosida ψ 1 y := by
  rw [highOrderMoreauEnv_eq_iInf, TauCeti.moreauYosida_eq_iInf]
  refine iInf_congr fun z ↦ ?_
  rw [highOrderProxObj_apply, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one y z,
    Real.rpow_two, dist_eq_norm, NNReal.coe_one]

private lemma highOrderProxOp_two_one_eq_singleton_proximalOp {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ψ : Y → EReal} (hψ : IsProperPotential ψ)
    (hconv : Convex ℝ {q : Y × ℝ | ψ q.1 ≤ (q.2 : EReal)})
    (hlsc : LowerSemicontinuous ψ) (y : Y) :
    highOrderProxOp ψ 2 1 y = {proximalOp ψ 1 y} := by
  rw [← moreauYosidaResolvent_eq_singleton_proximalOp hψ hconv hlsc zero_lt_one y]
  ext z
  rw [mem_highOrderProxOp_iff, TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida,
    highOrderMoreauEnv_two_eq_moreauYosida_one ψ y]
  have hbot := moreauYosida_ne_bot hψ hconv hlsc zero_lt_one y
  have htop := moreauYosida_ne_top hψ zero_lt_one y
  simp only [ne_eq, hbot, not_false_eq_true, htop, edist_ne_top, true_and]
  rw [highOrderProxObj_apply, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one y z,
    Real.rpow_two, dist_eq_norm, NNReal.coe_one]

end PrivateHelpers

/-! ### Projection and Limiting Normal Cone Preliminaries -/

section ProjectionNormalCone

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Every projection residual `v - z` from `z ∈ nearestPts D v` belongs to the limiting normal cone
`innerLimitingNormalCone D z` (`eq:projcone`). -/
theorem sub_mem_innerLimitingNormalCone_of_mem_nearestPts {D : Set Y} {v z : Y}
    (hz : z ∈ nearestPts D v) :
    v - z ∈ innerLimitingNormalCone D z := by
  rw [mem_nearestPts_iff] at hz
  refine sub_mem_innerLimitingNormalCone_of_isMinOn_norm hz.1 fun y hy ↦ ?_
  simpa only [dist_eq_norm] using hz.2 y hy

/-- For a closed convex set `D`, `z ∈ nearestPts D v` holds if and only if `v - z` lies in
`innerLimitingNormalCone D z`. -/
theorem sub_mem_innerLimitingNormalCone_iff_mem_nearestPts_of_convex {D : Set Y}
    (hD_cl : IsClosed D) (hD_conv : Convex ℝ D) {v z : Y} :
    z ∈ nearestPts D v ↔ v - z ∈ innerLimitingNormalCone D z := by
  constructor
  · exact sub_mem_innerLimitingNormalCone_of_mem_nearestPts
  · intro hmem
    rw [mem_innerLimitingNormalCone_iff] at hmem
    have hzD : z ∈ D := mem_of_isClosed_of_nonempty_limitingNormalCone hD_cl ⟨_, hmem⟩
    rw [limitingNormalCone_eq_frechetNormalCone_of_convex hD_conv hzD,
      mem_frechetNormalCone_iff_of_convex hD_conv hzD] at hmem
    rw [mem_nearestPts_iff_inner_le_zero_of_convex hD_conv]
    exact ⟨hzD, fun y hy ↦ hmem y hy⟩

/-- Outer-limit proximal-normal representation of the limiting normal cone to a closed set `D` in a
finite-dimensional real Hilbert space: for `z ∈ D`, `v ∈ innerLimitingNormalCone D z` holds if and
only if `v` is a limit of nonnegative scalar multiples `t_k • (u_k - p_k)` with `u_k → z` and
`p_k ∈ nearestPts D (u_k)`. -/
theorem innerLimitingNormalCone_eq_outerLimit_cone_sub_nearestPts [FiniteDimensional ℝ Y]
    {D : Set Y} (hD : IsClosed D) {z : Y} (hz : z ∈ D) (v : Y) :
    v ∈ innerLimitingNormalCone D z ↔
      ∃ (u p : ℕ → Y) (t : ℕ → ℝ),
        (∀ k, 0 ≤ t k) ∧
        (∀ k, p k ∈ nearestPts D (u k)) ∧
        Tendsto u atTop (𝓝 z) ∧
        Tendsto (fun k ↦ t k • (u k - p k)) atTop (𝓝 v) := by
  constructor
  · intro hv
    obtain ⟨xSeq, wSeq, hxD, hx_lim, hw_lim, hw_fr⟩ :=
      mem_innerLimitingNormalCone_iff_exists_seq.mp hv
    have hprox : ∀ k : ℕ, ∃ (u₀ p₀ : Y) (t₀ : ℝ),
        0 ≤ t₀ ∧ p₀ ∈ nearestPts D u₀ ∧ ‖u₀ - xSeq k‖ < (1 : ℝ) / ((k : ℝ) + 1) ∧
        ‖t₀ • (u₀ - p₀) - wSeq k‖ < (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
      set ε : ℝ := (1 : ℝ) / (4 * ((k : ℝ) + 1))
      have hε : 0 < ε := by positivity
      obtain ⟨δ, hδ, hball⟩ :=
        (mem_innerFrechetNormalCone_iff_exists_pos.mp (hw_fr k)).2 ε hε
      let r : ℝ := min (δ / 2) ((1 : ℝ) / (2 * ((k : ℝ) + 1)))
      have hr : 0 < r := lt_min (half_pos hδ) (by positivity)
      let t₀ : ℝ := r / (2 * (‖wSeq k‖ + 1))
      have ht₀ : 0 < t₀ := div_pos hr (by positivity)
      let u₀ : Y := xSeq k + t₀ • wSeq k
      have hu₀_sub : u₀ - xSeq k = t₀ • wSeq k := add_sub_cancel_left _ _
      have hu₀_lt_r : ‖u₀ - xSeq k‖ < r := by
        rw [hu₀_sub, norm_smul, Real.norm_of_nonneg ht₀.le]
        calc t₀ * ‖wSeq k‖ < t₀ * (‖wSeq k‖ + 1) :=
              mul_lt_mul_of_pos_left (lt_add_one _) ht₀
          _ = r / 2 := by dsimp only [t₀]; field_simp
          _ < r := half_lt_self hr
      obtain ⟨p₀, hp₀⟩ := nonempty_nearestPts_of_isClosed ⟨z, hz⟩ hD u₀
      have hp₀D : p₀ ∈ D := (mem_nearestPts_iff.mp hp₀).1
      have hp₀_le : ‖u₀ - p₀‖ ≤ ‖u₀ - xSeq k‖ := by
        simpa only [dist_eq_norm] using (mem_nearestPts_iff.mp hp₀).2 (xSeq k) (hxD k)
      have hp₀_ball : ‖p₀ - xSeq k‖ < δ := by
        calc ‖p₀ - xSeq k‖ = ‖(u₀ - xSeq k) - (u₀ - p₀)‖ := by congr 1; abel
          _ ≤ ‖u₀ - xSeq k‖ + ‖u₀ - p₀‖ := norm_sub_le _ _
          _ ≤ ‖u₀ - xSeq k‖ + ‖u₀ - xSeq k‖ := add_le_add_right hp₀_le _
          _ < r + r := add_lt_add hu₀_lt_r hu₀_lt_r
          _ ≤ δ / 2 + δ / 2 := add_le_add (min_le_left _ _) (min_le_left _ _)
          _ = δ := add_halves δ
      have hineq : ⟪wSeq k, p₀ - xSeq k⟫ ≤ ε * ‖p₀ - xSeq k‖ := hball p₀ hp₀D hp₀_ball
      have hsq : ‖p₀ - xSeq k‖ ^ 2 ≤ 2 * t₀ * ε * ‖p₀ - xSeq k‖ := by
        have hmin_sq : ‖u₀ - p₀‖ ^ 2 ≤ ‖u₀ - xSeq k‖ ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (u₀ - p₀), norm_nonneg (u₀ - xSeq k)]) hp₀_le
        have hrearr : u₀ - p₀ = t₀ • wSeq k - (p₀ - xSeq k) := by
          dsimp only [u₀]; abel
        rw [hrearr, hu₀_sub, norm_sub_sq_real, inner_smul_left, RCLike.conj_to_real] at hmin_sq
        nlinarith
      have hp₀_bound : ‖p₀ - xSeq k‖ ≤ 2 * t₀ * ε := by
        by_cases hpz : ‖p₀ - xSeq k‖ = 0
        · rw [hpz]; positivity
        · have hp_pos : 0 < ‖p₀ - xSeq k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hpz)
          nlinarith
      refine ⟨u₀, p₀, t₀⁻¹, inv_nonneg.mpr ht₀.le, hp₀, ?_, ?_⟩
      · refine hu₀_lt_r.trans_le ((min_le_right _ _).trans ?_)
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        exact div_le_div_of_nonneg_left zero_le_one hk_pos (by linarith)
      · have hdiff : t₀⁻¹ • (u₀ - p₀) - wSeq k = -(t₀⁻¹ • (p₀ - xSeq k)) := by
          have hsub_eq : u₀ - p₀ = t₀ • wSeq k - (p₀ - xSeq k) := by dsimp only [u₀]; abel
          rw [hsub_eq, smul_sub, inv_smul_smul₀ ht₀.ne', sub_sub_cancel_left]
        rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht₀.le)]
        have hle_2ε : t₀⁻¹ * ‖p₀ - xSeq k‖ ≤ 2 * ε := by
          calc t₀⁻¹ * ‖p₀ - xSeq k‖ ≤ t₀⁻¹ * (2 * t₀ * ε) :=
                mul_le_mul_of_nonneg_left hp₀_bound (inv_nonneg.mpr ht₀.le)
            _ = 2 * ε := by field_simp [ht₀.ne']
        have h2ε_lt : 2 * ε < 1 / ((k : ℝ) + 1) := by
          dsimp only [ε]
          have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have heq : 2 * (1 / (4 * ((k : ℝ) + 1))) = (1 / 2) * (1 / ((k : ℝ) + 1)) := by
            field_simp [hk_pos.ne']; ring
          rw [heq]
          linarith [one_div_pos.mpr hk_pos]
        exact hle_2ε.trans_lt h2ε_lt
    choose u p t ht hp hu_dist hw_dist using hprox
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨u, p, t, ht, hp, ?_, ?_⟩
    · rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp hx_lim) (ε / 2) (half_pos hε),
        (Metric.tendsto_nhds.mp hinv) (ε / 2) (half_pos hε)] with k hk1 hk2
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk2
      calc dist (u k) z ≤ dist (u k) (xSeq k) + dist (xSeq k) z := dist_triangle _ _ _
        _ = ‖u k - xSeq k‖ + dist (xSeq k) z := by rw [dist_eq_norm]
        _ < 1 / ((k : ℝ) + 1) + ε / 2 := add_lt_add (hu_dist k) hk1
        _ < ε / 2 + ε / 2 := add_lt_add_left hk2 _
        _ = ε := add_halves ε
    · rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp hw_lim) (ε / 2) (half_pos hε),
        (Metric.tendsto_nhds.mp hinv) (ε / 2) (half_pos hε)] with k hk1 hk2
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk2
      calc dist (t k • (u k - p k)) v
          ≤ dist (t k • (u k - p k)) (wSeq k) + dist (wSeq k) v := dist_triangle _ _ _
        _ = ‖t k • (u k - p k) - wSeq k‖ + dist (wSeq k) v := by rw [dist_eq_norm]
        _ < 1 / ((k : ℝ) + 1) + ε / 2 := add_lt_add (hw_dist k) hk1
        _ < ε / 2 + ε / 2 := add_lt_add_left hk2 _
        _ = ε := add_halves ε
  · rintro ⟨u, p, t, ht, hp, hu, hlim⟩
    have hp_lim : Tendsto p atTop (𝓝 z) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp hu) (ε / 2) (half_pos hε)] with k hk
      have hle : dist (u k) (p k) ≤ dist (u k) z := (mem_nearestPts_iff.mp (hp k)).2 z hz
      calc dist (p k) z ≤ dist (p k) (u k) + dist (u k) z := dist_triangle _ _ _
        _ = dist (u k) (p k) + dist (u k) z := by rw [dist_comm (p k) (u k)]
        _ ≤ dist (u k) z + dist (u k) z := add_le_add hle le_rfl
        _ < ε / 2 + ε / 2 := add_lt_add hk hk
        _ = ε := add_halves ε
    refine innerLimitingNormalCone_robust hp_lim hlim fun k ↦ ?_
    exact smul_mem_innerLimitingNormalCone (ht k)
      (sub_mem_innerLimitingNormalCone_of_mem_nearestPts (hp k))

end ProjectionNormalCone

/-! ### Squared Distance Smoothness and Gradient Calculus -/

section SquaredDistanceDef

variable {X Y : Type*} [PseudoMetricSpace Y]

/-- The half-squared distance composition `ϑ(x) = (1/2) dist_D²(c(x))` (`lem:squared_distance`). -/
noncomputable def squaredDistComp (c : X → Y) (D : Set Y) (x : X) : ℝ :=
  (1 / 2) * Metric.infDist (c x) D ^ 2

/-- Definitional unfolding of `squaredDistComp`. -/
theorem squaredDistComp_def (c : X → Y) (D : Set Y) :
    squaredDistComp c D = fun x ↦ (1 / 2) * Metric.infDist (c x) D ^ 2 := by rfl

@[simp]
theorem squaredDistComp_apply (c : X → Y) (D : Set Y) (x : X) :
    squaredDistComp c D x = (1 / 2) * Metric.infDist (c x) D ^ 2 := by rfl

end SquaredDistanceDef

section SquaredDistance

private lemma half_infDist_sq_eq_toReal_moreauYosida {Y : Type*} [NormedAddCommGroup Y]
    {D : Set Y} (hD_ne : D.Nonempty) :
    (fun z : Y ↦ (1 / 2) * Metric.infDist z D ^ 2) =
      fun z : Y ↦ (TauCeti.moreauYosida (charIndicator D) 1 z).toReal := by
  ext z
  rw [← highOrderMoreauEnv_two_eq_moreauYosida_one (charIndicator D) z,
    toReal_highOrderMoreauEnv_charIndicator hD_ne zero_lt_one z]
  ring

private lemma isProperPotential_charIndicator {Y : Type*} {D : Set Y} (hD_ne : D.Nonempty) :
    IsProperPotential (charIndicator D) := by
  rcases hD_ne with ⟨d₀, hd₀⟩
  exact ⟨charIndicator_ne_bot D, d₀, by rw [charIndicator_of_mem hd₀]; exact EReal.coe_ne_top 0⟩

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma proximalOp_charIndicator_one_eq_of_mem_nearestPts {D : Set Y}
    (hD_ne : D.Nonempty) (hD_cl : IsClosed D) (hD_conv : Convex ℝ D)
    {y p : Y} (hp : p ∈ nearestPts D y) :
    proximalOp (charIndicator D) 1 y = p := by
  have hprox_eq := highOrderProxOp_two_one_eq_singleton_proximalOp
    (isProperPotential_charIndicator hD_ne) (convex_epigraph_charIndicator hD_conv)
    (isClosed_lowerSemicontinuous_charIndicator hD_cl) y
  rw [highOrderProxOp_charIndicator hD_ne zero_lt_one y,
    ← nearestPts_eq_setOf_dist_eq_infDist D y] at hprox_eq
  have hp_mem : p ∈ ({proximalOp (charIndicator D) 1 y} : Set Y) := hprox_eq ▸ hp
  exact (Set.mem_singleton_iff.mp hp_mem).symm

/-- For a nonempty closed convex set `D` in a real Hilbert space and `p ∈ nearestPts D y`, the
function `z ↦ (1/2) dist_D²(z)` has gradient `y - p` at `y`. -/
theorem hasGradientAt_half_infDist_sq_of_convex {D : Set Y}
    (hD_ne : D.Nonempty) (hD_cl : IsClosed D) (hD_conv : Convex ℝ D)
    {y p : Y} (hp : p ∈ nearestPts D y) :
    HasGradientAt (fun z ↦ (1 / 2) * Metric.infDist z D ^ 2) (y - p) y := by
  rw [half_infDist_sq_eq_toReal_moreauYosida hD_ne]
  have hgrad := hasGradientAt_toReal_moreauYosida (isProperPotential_charIndicator hD_ne)
    (convex_epigraph_charIndicator hD_conv) (isClosed_lowerSemicontinuous_charIndicator hD_cl)
    zero_lt_one y
  rw [NNReal.coe_one, inv_one, one_smul,
    proximalOp_charIndicator_one_eq_of_mem_nearestPts hD_ne hD_cl hD_conv hp] at hgrad
  exact hgrad

/-- For a nonempty closed convex set `D` in a real Hilbert space, the gradient of
`z ↦ (1/2) dist_D²(z)` is `1`-Lipschitz continuous. -/
theorem lipschitzWith_one_gradient_half_infDist_sq_of_convex {D : Set Y}
    (hD_ne : D.Nonempty) (hD_cl : IsClosed D) (hD_conv : Convex ℝ D) :
    LipschitzWith 1 (gradient (fun z ↦ (1 / 2) * Metric.infDist z D ^ 2)) := by
  rw [half_infDist_sq_eq_toReal_moreauYosida hD_ne]
  simpa only [inv_one] using lipschitzWith_gradient_toReal_moreauYosida
    (isProperPotential_charIndicator hD_ne) (convex_epigraph_charIndicator hD_conv)
    (isClosed_lowerSemicontinuous_charIndicator hD_cl) zero_lt_one

/-- For a nonempty closed convex set `D` in a real Hilbert space, `z ↦ (1/2) dist_D²(z)` is
continuously differentiable (`C¹`). -/
theorem contDiff_one_half_infDist_sq_of_convex {D : Set Y}
    (hD_ne : D.Nonempty) (hD_cl : IsClosed D) (hD_conv : Convex ℝ D) :
    ContDiff ℝ 1 (fun z ↦ (1 / 2) * Metric.infDist z D ^ 2) := by
  rw [contDiff_one_iff_fderiv]
  have hdiff : Differentiable ℝ (fun z ↦ (1 / 2) * Metric.infDist z D ^ 2) := fun y ↦ by
    obtain ⟨p, hp, _⟩ := existsUnique_mem_nearestPts_of_isClosed_convex hD_ne hD_cl hD_conv y
    exact (hasGradientAt_half_infDist_sq_of_convex hD_ne hD_cl hD_conv hp).differentiableAt
  refine ⟨hdiff, ?_⟩
  have hfderiv_eq : fderiv ℝ (fun z ↦ (1 / 2) * Metric.infDist z D ^ 2) =
      fun y ↦ InnerProductSpace.toDual ℝ Y
        (gradient (fun z ↦ (1 / 2) * Metric.infDist z D ^ 2) y) := by
    ext y v
    rw [(hdiff y).hasGradientAt.hasFDerivAt.fderiv]
  rw [hfderiv_eq]
  exact (InnerProductSpace.toDual ℝ Y).continuous.comp
    (lipschitzWith_one_gradient_half_infDist_sq_of_convex hD_ne hD_cl hD_conv).continuous

/-- Smoothness and explicit gradient of the squared-distance composition
`ϑ(x) = (1/2) dist_D²(c(x))` for nonempty closed convex `D` and `C¹` mapping `c`
(`lem:squared_distance`). -/
theorem lem_squared_distance {c : X → Y} {D : Set Y}
    (hD_ne : D.Nonempty) (hD_cl : IsClosed D) (hD_conv : Convex ℝ D) (hc : ContDiff ℝ 1 c) :
    ContDiff ℝ 1 (squaredDistComp c D) ∧
      ∀ (x : X) {p : Y}, p ∈ nearestPts D (c x) →
        HasGradientAt (squaredDistComp c D) ((fderiv ℝ c x).adjoint (c x - p)) x ∧
        gradient (squaredDistComp c D) x = (fderiv ℝ c x).adjoint (c x - p) := by
  have hψ_c1 : ContDiff ℝ 1 (fun z : Y ↦ (1 / 2) * Metric.infDist z D ^ 2) :=
    contDiff_one_half_infDist_sq_of_convex hD_ne hD_cl hD_conv
  have hcomp_c1 : ContDiff ℝ 1 (squaredDistComp c D) := by
    rw [squaredDistComp_def]
    exact hψ_c1.comp hc
  refine ⟨hcomp_c1, fun x {p} hp ↦ ?_⟩
  have hgrad_x : HasGradientAt (squaredDistComp c D) ((fderiv ℝ c x).adjoint (c x - p)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hψ_fd := hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_half_infDist_sq_of_convex hD_ne hD_cl hD_conv hp)
    have hc_fd := (hc.differentiable one_ne_zero x).hasFDerivAt
    have hchain := hψ_fd.comp x hc_fd
    refine hchain.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      InnerProductSpace.toDual_apply_apply]
    exact (ContinuousLinearMap.adjoint_inner_left (fderiv ℝ c x) v (c x - p)).symm
  exact ⟨hgrad_x, hgrad_x.gradient⟩

/-- If `D` is nonempty closed convex and `c` is `C¹` with locally Lipschitz derivative, then
`gradient (squaredDistComp c D)` is locally Lipschitz continuous. -/
theorem locallyLipschitz_gradient_squaredDistComp {c : X → Y} {D : Set Y}
    (hD_ne : D.Nonempty) (hD_cl : IsClosed D) (hD_conv : Convex ℝ D)
    (hc : ContDiff ℝ 1 c) (hc_lip : LocallyLipschitz (fderiv ℝ c)) :
    LocallyLipschitz (gradient (squaredDistComp c D)) := by
  set ψ : Y → ℝ := fun z ↦ (1 / 2) * Metric.infDist z D ^ 2
  have hgrad_eq : gradient (squaredDistComp c D) =
      fun x ↦ (fderiv ℝ c x).adjoint (gradient ψ (c x)) := by
    ext x
    obtain ⟨p, hp, _⟩ := existsUnique_mem_nearestPts_of_isClosed_convex hD_ne hD_cl hD_conv (c x)
    have hp_grad : gradient ψ (c x) = c x - p :=
      (hasGradientAt_half_infDist_sq_of_convex hD_ne hD_cl hD_conv hp).gradient
    rw [hp_grad]
    exact ((lem_squared_distance hD_ne hD_cl hD_conv hc).2 x hp).2
  rw [hgrad_eq]
  have hψ_lip : LipschitzWith 1 (gradient ψ) :=
    lipschitzWith_one_gradient_half_infDist_sq_of_convex hD_ne hD_cl hD_conv
  intro x
  exact locallyLipschitzAt_adjoint_apply (hc_lip.locallyLipschitzAt x)
    ((hψ_lip.locallyLipschitzAt (c x)).comp hc.contDiffAt.locallyLipschitzAt)

end SquaredDistance

/-! ### Augmented Lagrangian Subdifferential, Slack Elimination, and Convex Case -/

section AugmentedLagrangianSlackElimination

variable {X Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Explicit minimization of `augLagSlack f g c D μ y` with respect to the slack variable `s`
yields `nearestPts D (c x + μ • y)` (`eq:z`). -/
theorem isMinOn_augLagSlack_snd_iff_mem_nearestPts
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y} {μ : ℝ} {y : Y} {x : X} {s : Y}
    (hμ : 0 < μ) (hx : x ∈ effDomain (compositeObj f g)) (hD_ne : D.Nonempty) :
    IsMinOn (fun s' ↦ augLagSlack f g c D μ y (WithLp.toLp 2 (x, s'))) Set.univ s ↔
      s ∈ nearestPts D (c x + μ • y) := by
  have hg_dom : x ∈ effDomain g := mem_effDomain_compositeObj_iff.mp hx
  have hg_bot : g x ≠ ⊥ := (mem_effDomain_iff.mp hg_dom).1
  have hg_top : g x ≠ ⊤ := (mem_effDomain_iff.mp hg_dom).2
  have hmem_val : ∀ {s' : Y}, s' ∈ D →
      augLagSlack f g c D μ y (WithLp.toLp 2 (x, s')) =
        ((f x + (g x).toReal + (1 / (2 * μ)) * ‖(c x + μ • y) - s'‖ ^ 2 -
          (μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := fun {s'} hs' ↦ by
    rw [augLagSlack_eq_compositeObj f g c D hμ.ne' y, augLagSlackSmooth_apply,
      augLagSlackNonsmooth_apply]
    change (((f x + (1 / (2 * μ)) * ‖(c x + μ • y) - s'‖ ^ 2 - (μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) +
      (g x + charIndicator D s') = _
    rw [charIndicator_of_mem hs', add_zero]
    conv_lhs => rw [← EReal.coe_toReal hg_top hg_bot]
    rw [← EReal.coe_add]
    congr 1; ring
  have hnot_val : ∀ {s' : Y}, s' ∉ D →
      augLagSlack f g c D μ y (WithLp.toLp 2 (x, s')) = ⊤ := fun {s'} hs' ↦ by
    rw [augLagSlack_eq_compositeObj f g c D hμ.ne' y, augLagSlackSmooth_apply,
      augLagSlackNonsmooth_apply]
    change (((f x + (1 / (2 * μ)) * ‖(c x + μ • y) - s'‖ ^ 2 - (μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) +
      (g x + charIndicator D s') = ⊤
    rw [charIndicator_of_notMem hs', EReal.add_top_of_ne_bot hg_bot,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  rw [isMinOn_univ_iff, mem_nearestPts_iff]
  constructor
  · intro hmin
    have hsD : s ∈ D := by
      rcases hD_ne with ⟨d₀, hd₀⟩
      by_contra hs
      have hle := hmin d₀
      rw [hnot_val hs, hmem_val hd₀] at hle
      exact EReal.coe_ne_top _ (top_le_iff.mp hle)
    refine ⟨hsD, fun z hz ↦ ?_⟩
    have hle := hmin z
    rw [hmem_val hsD, hmem_val hz, EReal.coe_le_coe_iff] at hle
    have hsq : ‖(c x + μ • y) - s‖ ^ 2 ≤ ‖(c x + μ • y) - z‖ ^ 2 := by
      have hpos : 0 < 1 / (2 * μ) := by positivity
      nlinarith
    rw [dist_eq_norm, dist_eq_norm]
    nlinarith [norm_nonneg ((c x + μ • y) - s), norm_nonneg ((c x + μ • y) - z)]
  · rintro ⟨hsD, hdist⟩ z
    by_cases hzD : z ∈ D
    · rw [hmem_val hsD, hmem_val hzD, EReal.coe_le_coe_iff]
      have hd_le : ‖(c x + μ • y) - s‖ ≤ ‖(c x + μ • y) - z‖ := by
        simpa only [dist_eq_norm] using hdist z hzD
      have hsq : ‖(c x + μ • y) - s‖ ^ 2 ≤ ‖(c x + μ • y) - z‖ ^ 2 := by
        nlinarith [norm_nonneg ((c x + μ • y) - s), norm_nonneg ((c x + μ • y) - z)]
      have hnn : 0 ≤ 1 / (2 * μ) := by positivity
      nlinarith
    · rw [hnot_val hzD]; exact le_top

/-- Marginalization identity `augLag f g c D μ y x = ⨅ s, augLagSlack f g c D μ y (x, s)` (`eq:L`).
-/
theorem augLag_eq_iInf_augLagSlack
    (f : X → ℝ) (g : X → EReal) (c : X → Y) (D : Set Y) {μ : ℝ} (hμ : 0 < μ) (y : Y) (x : X)
    (hD_ne : D.Nonempty) :
    augLag f g c D μ y x = ⨅ s : Y, augLagSlack f g c D μ y (WithLp.toLp 2 (x, s)) := by
  rcases hD_ne with ⟨d₀, hd₀⟩
  by_cases hg_bot : g x = ⊥
  · have hq_bot : compositeObj f g x = ⊥ := by
      rw [compositeObj_apply, hg_bot, EReal.add_bot]
    have hlhs : augLag f g c D μ y x = ⊥ := by
      rw [augLag_apply, hq_bot, EReal.bot_add]
    have hrhs_d0 : augLagSlack f g c D μ y (WithLp.toLp 2 (x, d₀)) = ⊥ := by
      rw [augLagSlack_apply]
      change compositeObj f g x + charIndicator D d₀ + _ = ⊥
      rw [hq_bot, charIndicator_of_mem hd₀, EReal.bot_add, EReal.bot_add]
    rw [hlhs]
    exact (le_bot_iff.mp (hrhs_d0 ▸ iInf_le _ d₀)).symm
  · by_cases hg_top : g x = ⊤
    · have hq_top : compositeObj f g x = ⊤ := by
        rw [compositeObj_apply, hg_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      have hlhs : augLag f g c D μ y x = ⊤ := by
        rw [augLag_apply, hq_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      rw [hlhs]
      refine le_antisymm (le_iInf fun s ↦ ?_) le_top
      rw [augLagSlack_apply]
      change compositeObj f g x + charIndicator D s + _ ≥ ⊤
      rw [hq_top, EReal.top_add_of_ne_bot (charIndicator_ne_bot D s),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    · have hfx_eq : ∀ s : Y, augLagSlack f g c D μ y (WithLp.toLp 2 (x, s)) =
          ((f x + (g x).toReal - (μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) +
            highOrderProxObj (charIndicator D) 2 μ (c x + μ • y) s := fun s ↦ by
        rw [augLagSlack_eq_compositeObj f g c D hμ.ne' y, augLagSlackSmooth_apply,
          augLagSlackNonsmooth_apply, highOrderProxObj_apply]
        change (((f x + (1 / (2 * μ)) * ‖(c x + μ • y) - s‖ ^ 2 - (μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) +
          (g x + charIndicator D s) = _
        conv_lhs => rw [← EReal.coe_toReal hg_top hg_bot]
        rw [Real.rpow_two]
        by_cases hsD : s ∈ D
        · rw [charIndicator_of_mem hsD, add_zero, zero_add, ← EReal.coe_add, ← EReal.coe_add]
          congr 1; ring
        · rw [charIndicator_of_notMem hsD, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
            EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_coe,
            EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      have haug_eq : augLag f g c D μ y x =
          ((f x + (g x).toReal +
            ((1 / (2 * μ)) * Metric.infDist (c x + μ • y) D ^ 2 - (μ / 2) * ‖y‖ ^ 2) : ℝ) :
            EReal) := by
        rw [augLag_apply, compositeObj_apply]
        conv_lhs => rw [← EReal.coe_toReal hg_top hg_bot]
        rw [← EReal.coe_add, ← EReal.coe_add]
      refine le_antisymm (le_iInf fun s ↦ ?_) ?_
      · rw [hfx_eq s, haug_eq]
        have hle_env := highOrderMoreauEnv_le (charIndicator D) 2 μ (c x + μ • y) s
        rw [highOrderMoreauEnv_charIndicator ⟨d₀, hd₀⟩ hμ] at hle_env
        have hadd := add_le_add_right hle_env ((f x + (g x).toReal - (μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)
        refine le_trans ?_ hadd
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith [show (1 / (2 * μ)) * Metric.infDist (c x + μ • y) D ^ 2 =
          Metric.infDist (c x + μ • y) D ^ 2 / (2 * μ) by ring]
      · refine EReal.le_of_forall_lt_iff_le.mp fun r hr ↦ ?_
        rw [haug_eq, EReal.coe_lt_coe_iff] at hr
        set base : ℝ := f x + (g x).toReal - (μ / 2) * ‖y‖ ^ 2
        have hlt_env : highOrderMoreauEnv (charIndicator D) 2 μ (c x + μ • y) <
            ((r - base : ℝ) : EReal) := by
          rw [highOrderMoreauEnv_charIndicator ⟨d₀, hd₀⟩ hμ, EReal.coe_lt_coe_iff]
          dsimp only [base]
          linarith [show (1 / (2 * μ)) * Metric.infDist (c x + μ • y) D ^ 2 =
            Metric.infDist (c x + μ • y) D ^ 2 / (2 * μ) by ring]
        rw [highOrderMoreauEnv_eq_iInf, iInf_lt_iff] at hlt_env
        obtain ⟨s, hs⟩ := hlt_env
        refine (iInf_le (fun s' ↦ augLagSlack f g c D μ y (WithLp.toLp 2 (x, s'))) s).trans ?_
        rw [hfx_eq s]
        have hs_top : highOrderProxObj (charIndicator D) 2 μ (c x + μ • y) s ≠ ⊤ :=
          ne_top_of_lt hs
        have hs_bot : highOrderProxObj (charIndicator D) 2 μ (c x + μ • y) s ≠ ⊥ := by
          intro hb
          rw [highOrderProxObj_apply] at hb
          rcases EReal.add_eq_bot_iff.mp hb with h1 | h2
          · exact charIndicator_ne_bot D s h1
          · exact EReal.coe_ne_bot _ h2
        conv_lhs =>
          arg 2
          rw [← EReal.coe_toReal hs_top hs_bot]
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        rw [← EReal.coe_toReal hs_top hs_bot, EReal.coe_lt_coe_iff] at hs
        linarith

private lemma augLagSlack_at_nearestPts_eq_augLag
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y} {μ : ℝ} (hμ : μ ≠ 0) {y : Y}
    {x : X} {s : Y} (hs : s ∈ nearestPts D (c x + μ • y)) :
    augLagSlack f g c D μ y (WithLp.toLp 2 (x, s)) = augLag f g c D μ y x := by
  obtain ⟨hsD, hdist⟩ := mem_nearestPts_iff_dist_eq_infDist.mp hs
  rw [dist_eq_norm] at hdist
  rw [augLagSlack_eq_compositeObj f g c D hμ y, augLagSlackSmooth_apply,
    augLagSlackNonsmooth_apply, augLag_apply, compositeObj_apply]
  change (((f x + (1 / (2 * μ)) * ‖(c x + μ • y) - s‖ ^ 2 - (μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) +
    (g x + charIndicator D s) = _
  rw [charIndicator_of_mem hsD, add_zero, hdist]
  have hcoe :
      ((f x + (1 / (2 * μ)) * Metric.infDist (c x + μ • y) D ^ 2 - (μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) =
        (f x : EReal) +
          (((1 / (2 * μ)) * Metric.infDist (c x + μ • y) D ^ 2 - (μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) :=
    by rw [← EReal.coe_add]; congr 1; ring
  rw [hcoe]; abel

/-- Equivalence of global minimizers between `augLag f g c D μ y` and `augLagSlack f g c D μ y`. -/
theorem isGlobalMin_augLag_iff [FiniteDimensional ℝ Y]
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y} {μ : ℝ} {y : Y} {xStar : X}
    (hμ : 0 < μ) (hD_ne : D.Nonempty) (hD_cl : IsClosed D) :
    IsMinOn (augLag f g c D μ y) Set.univ xStar ↔
      ∀ sStar ∈ nearestPts D (c xStar + μ • y),
        IsMinOn (augLagSlack f g c D μ y) Set.univ (WithLp.toLp 2 (xStar, sStar)) := by
  constructor
  · intro hmin sStar hsStar
    rw [isMinOn_univ_iff] at hmin ⊢
    intro q
    rw [augLagSlack_at_nearestPts_eq_augLag hμ.ne' hsStar]
    refine (hmin q.fst).trans ?_
    rw [augLag_eq_iInf_augLagSlack f g c D hμ y q.fst hD_ne]
    have hq_eta : WithLp.toLp 2 (q.fst, q.snd) = q := rfl
    simpa only [hq_eta] using
      iInf_le (fun s ↦ augLagSlack f g c D μ y (WithLp.toLp 2 (q.fst, s))) q.snd
  · intro hall
    obtain ⟨sStar, hsStar⟩ := nonempty_nearestPts_of_isClosed hD_ne hD_cl (c xStar + μ • y)
    have hmin_slack := isMinOn_univ_iff.mp (hall sStar hsStar)
    rw [isMinOn_univ_iff]
    intro x
    obtain ⟨sx, hsx⟩ := nonempty_nearestPts_of_isClosed hD_ne hD_cl (c x + μ • y)
    rw [← augLagSlack_at_nearestPts_eq_augLag hμ.ne' hsStar,
      ← augLagSlack_at_nearestPts_eq_augLag hμ.ne' hsx]
    exact hmin_slack (WithLp.toLp 2 (x, sx))

/-- Smooth proximal augmented Lagrangian `L_μ(x, y)` in the smooth-objective, convex-constraint
setting (`rem:convex_rhs`). -/
noncomputable def augLagSmooth (f : X → ℝ) (c : X → Y) (D : Set Y) (μ : ℝ) (y : Y) (x : X) : ℝ :=
  f x + (1 / (2 * μ)) * Metric.infDist (c x + μ • y) D ^ 2 - (μ / 2) * ‖y‖ ^ 2

/-- Definitional unfolding of `augLagSmooth`. -/
theorem augLagSmooth_def (f : X → ℝ) (c : X → Y) (D : Set Y) (μ : ℝ) (y : Y) :
    augLagSmooth f c D μ y = fun x ↦
      f x + (1 / (2 * μ)) * Metric.infDist (c x + μ • y) D ^ 2 - (μ / 2) * ‖y‖ ^ 2 := by rfl

@[simp]
theorem augLagSmooth_apply (f : X → ℝ) (c : X → Y) (D : Set Y) (μ : ℝ) (y : Y) (x : X) :
    augLagSmooth f c D μ y x =
      f x + (1 / (2 * μ)) * Metric.infDist (c x + μ • y) D ^ 2 - (μ / 2) * ‖y‖ ^ 2 := by rfl

/-- When `g = 0`, `augLag f 0 c D μ y x` coincides with `(augLagSmooth f c D μ y x : EReal)`. -/
theorem augLag_zero_eq_coe_augLagSmooth (f : X → ℝ) (c : X → Y) (D : Set Y) (μ : ℝ) (y : Y)
    (x : X) :
    augLag f 0 c D μ y x = (augLagSmooth f c D μ y x : EReal) := by
  rw [augLag_apply, compositeObj_apply, Pi.zero_apply, augLagSmooth_apply, add_zero,
    ← EReal.coe_add]
  congr 1; ring

end AugmentedLagrangianSlackElimination

section AugmentedLagrangianLocalMin

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Equivalence of local minimizers between `augLag f g c D μ y` and `augLagSlack f g c D μ y`
when `c` is continuous at `xStar` and `Y` is finite-dimensional. -/
theorem isLocalMin_augLag_iff
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y} {μ : ℝ} {y : Y} {xStar : X}
    (hμ : 0 < μ) (hc : ContinuousAt c xStar) (hD_ne : D.Nonempty) (hD_cl : IsClosed D) :
    IsLocalMin (augLag f g c D μ y) xStar ↔
      ∀ sStar ∈ nearestPts D (c xStar + μ • y),
        IsLocalMin (augLagSlack f g c D μ y) (WithLp.toLp 2 (xStar, sStar)) := by
  constructor
  · intro hloc sStar hsStar
    have hcont_fst : Continuous (@WithLp.fst 2 X Y) := WithLp.continuous_fst 2 X Y
    filter_upwards [(hcont_fst.tendsto (WithLp.toLp 2 (xStar, sStar))).eventually hloc] with q hq
    rw [augLagSlack_at_nearestPts_eq_augLag hμ.ne' hsStar]
    refine hq.trans ?_
    rw [augLag_eq_iInf_augLagSlack f g c D hμ y q.fst hD_ne]
    have hq_eta : WithLp.toLp 2 (q.fst, q.snd) = q := rfl
    simpa only [hq_eta] using
      iInf_le (fun s ↦ augLagSlack f g c D μ y (WithLp.toLp 2 (q.fst, s))) q.snd
  · intro hall
    by_contra hnot
    have hseq_ex : ∀ k : ℕ, ∃ xk : X, dist xk xStar < (1 : ℝ) / ((k : ℝ) + 1) ∧
        augLag f g c D μ y xk < augLag f g c D μ y xStar := fun k ↦ by
      by_contra hno
      push Not at hno
      apply hnot
      filter_upwards [Metric.ball_mem_nhds xStar (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))]
        with x hx
      exact hno x (Metric.mem_ball.mp hx)
    choose xk hxk_dist hxk_lt using hseq_ex
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hxk_lim : Tendsto xk atTop (𝓝 xStar) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp hinv) ε hε] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk
      exact (hxk_dist k).trans hk
    have hsk_ex : ∀ k : ℕ, ∃ sk : Y, sk ∈ nearestPts D (c (xk k) + μ • y) := fun k ↦
      nonempty_nearestPts_of_isClosed hD_ne hD_cl (c (xk k) + μ • y)
    choose sk hsk using hsk_ex
    obtain ⟨s₀, hs₀⟩ := nonempty_nearestPts_of_isClosed hD_ne hD_cl (c xStar + μ • y)
    have hs₀D : s₀ ∈ D := (mem_nearestPts_iff.mp hs₀).1
    have hcx_lim : Tendsto (fun k ↦ c (xk k) + μ • y) atTop (𝓝 (c xStar + μ • y)) :=
      (hc.tendsto.comp hxk_lim).add_const (μ • y)
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hcx_lim 1 zero_lt_one
    set R : ℝ := 1 + dist (c xStar + μ • y) s₀ + 1
    have hsk_bdd : ∀ k ≥ K₀, sk k ∈ Metric.closedBall (c xStar + μ • y) R := fun k hk ↦ by
      rw [Metric.mem_closedBall]
      have hd1 : dist (c (xk k) + μ • y) (c xStar + μ • y) < 1 := hK₀ k hk
      have hd2 : dist (c (xk k) + μ • y) (sk k) ≤ dist (c (xk k) + μ • y) s₀ :=
        (mem_nearestPts_iff.mp (hsk k)).2 s₀ hs₀D
      have hd3 : dist (c (xk k) + μ • y) s₀ ≤
          dist (c (xk k) + μ • y) (c xStar + μ • y) + dist (c xStar + μ • y) s₀ :=
        dist_triangle _ _ _
      have hd4 : dist (sk k) (c xStar + μ • y) ≤
          dist (sk k) (c (xk k) + μ • y) + dist (c (xk k) + μ • y) (c xStar + μ • y) :=
        dist_triangle _ _ _
      rw [dist_comm (sk k) (c (xk k) + μ • y)] at hd4
      dsimp only [R]; linarith
    obtain ⟨sStar, _, φ, hφ_mono, hsk_sub⟩ :=
      (isCompact_closedBall (c xStar + μ • y) R).tendsto_subseq fun j ↦
        hsk_bdd (j + K₀) (Nat.le_add_left K₀ j)
    let ψIdx : ℕ → ℕ := fun j ↦ φ j + K₀
    have hψ_tendsto : Tendsto ψIdx atTop atTop :=
      tendsto_atTop.mpr fun b ↦
        (tendsto_atTop.mp hφ_mono.tendsto_atTop b).mono fun j hj ↦ hj.trans (Nat.le_add_right _ _)
    have hsStar_mem : sStar ∈ nearestPts D (c xStar + μ • y) := by
      rw [mem_nearestPts_iff]
      have hsD_lim : sStar ∈ D := hD_cl.mem_of_tendsto hsk_sub
        (Eventually.of_forall fun j ↦ (mem_nearestPts_iff.mp (hsk (ψIdx j))).1)
      refine ⟨hsD_lim, fun z hz ↦ ?_⟩
      have hleft : Tendsto (fun j ↦ dist (c (xk (ψIdx j)) + μ • y) (sk (ψIdx j))) atTop
          (𝓝 (dist (c xStar + μ • y) sStar)) :=
        (hcx_lim.comp hψ_tendsto).dist hsk_sub
      have hright : Tendsto (fun j ↦ dist (c (xk (ψIdx j)) + μ • y) z) atTop
          (𝓝 (dist (c xStar + μ • y) z)) :=
        (hcx_lim.comp hψ_tendsto).dist tendsto_const_nhds
      exact le_of_tendsto_of_tendsto hleft hright
        (Eventually.of_forall fun j ↦ (mem_nearestPts_iff.mp (hsk (ψIdx j))).2 z hz)
    have htoLp_cont : Continuous (fun q : X × Y ↦ WithLp.toLp 2 q) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.continuous
    have hpair_lim : Tendsto (fun j ↦ WithLp.toLp 2 (xk (ψIdx j), sk (ψIdx j))) atTop
        (𝓝 (WithLp.toLp 2 (xStar, sStar))) :=
      (htoLp_cont.tendsto (xStar, sStar)).comp ((hxk_lim.comp hψ_tendsto).prodMk_nhds hsk_sub)
    have hev_ge := hpair_lim.eventually (hall sStar hsStar_mem)
    obtain ⟨j, hj⟩ := hev_ge.exists
    rw [augLagSlack_at_nearestPts_eq_augLag hμ.ne' hsStar_mem,
      augLagSlack_at_nearestPts_eq_augLag hμ.ne' (hsk (ψIdx j))] at hj
    exact not_lt_of_ge hj (hxk_lt (ψIdx j))

end AugmentedLagrangianLocalMin

section AugmentedLagrangianCalculus

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Exact limiting subdifferential of the slack-augmented Lagrangian `augLagSlack f g c D μ y` with
respect to `(x, s)` (`eq:dLS`). -/
theorem mem_innerLimitingSubdiff_augLagSlack_iff
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y} {μ : ℝ} {y : Y}
    {p v : WithLp 2 (X × Y)}
    (hf : ContDiff ℝ 1 f) (hc : ContDiff ℝ 1 c) (hD : IsClosed D) (hμ : μ ≠ 0) :
    v ∈ innerLimitingSubdiff (augLagSlack f g c D μ y) p ↔
      v.fst - μ⁻¹ • (fderiv ℝ c p.fst).adjoint (c p.fst + μ • y - p.snd) ∈
        innerLimitingSubdiff (compositeObj f g) p.fst ∧
      v.snd + μ⁻¹ • (c p.fst + μ • y - p.snd) ∈ innerLimitingNormalCone D p.snd := by
  have hdecomp : augLagSlack f g c D μ y =
      fun q ↦ (augLagSlackSmooth f c μ y q : EReal) + augLagSlackNonsmooth g D q := by
    ext q; exact augLagSlack_eq_compositeObj f g c D hμ y q
  have hcont_fst : ContDiff ℝ 1 (fun q : WithLp 2 (X × Y) ↦ q.fst) :=
    ((ContinuousLinearMap.fst ℝ X Y).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).toContinuousLinearMap).contDiff
  have hcont_snd : ContDiff ℝ 1 (fun q : WithLp 2 (X × Y) ↦ q.snd) :=
    ((ContinuousLinearMap.snd ℝ X Y).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).toContinuousLinearMap).contDiff
  have hsmooth_c1 : ContDiff ℝ 1 (augLagSlackSmooth f c μ y) := by
    rw [augLagSlackSmooth_def]
    have hr_c1 : ContDiff ℝ 1 (fun q : WithLp 2 (X × Y) ↦ c q.fst + μ • y - q.snd) :=
      ((hc.comp hcont_fst).add contDiff_const).sub hcont_snd
    exact ((hf.comp hcont_fst).add (contDiff_const.mul (hr_c1.norm_sq ℝ))).sub contDiff_const
  have hgrad_smooth : gradient (augLagSlackSmooth f c μ y) p =
      WithLp.toLp 2
        (gradient f p.fst + μ⁻¹ • (fderiv ℝ c p.fst).adjoint (c p.fst + μ • y - p.snd),
          -(μ⁻¹ • (c p.fst + μ • y - p.snd))) :=
    (hasGradientAt_augLagSlackSmooth hμ y
      (hf.differentiable one_ne_zero p.fst) (hc.differentiable one_ne_zero p.fst)).gradient
  rw [hdecomp, mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt hsmooth_c1.contDiffAt,
    mem_innerLimitingSubdiff_separable_charIndicator_iff hD, hgrad_smooth]
  have hfst_sub : (v - WithLp.toLp 2
      (gradient f p.fst + μ⁻¹ • (fderiv ℝ c p.fst).adjoint (c p.fst + μ • y - p.snd),
        -(μ⁻¹ • (c p.fst + μ • y - p.snd)))).fst =
      (v.fst - μ⁻¹ • (fderiv ℝ c p.fst).adjoint (c p.fst + μ • y - p.snd)) - gradient f p.fst := by
    change v.fst - (gradient f p.fst + μ⁻¹ • (fderiv ℝ c p.fst).adjoint (c p.fst + μ • y - p.snd)) =
      _
    abel
  have hsnd_sub : (v - WithLp.toLp 2
      (gradient f p.fst + μ⁻¹ • (fderiv ℝ c p.fst).adjoint (c p.fst + μ • y - p.snd),
        -(μ⁻¹ • (c p.fst + μ • y - p.snd)))).snd =
      v.snd + μ⁻¹ • (c p.fst + μ • y - p.snd) := by
    change v.snd - -(μ⁻¹ • (c p.fst + μ • y - p.snd)) = _
    abel
  rw [hfst_sub, hsnd_sub, compositeObj_def,
    ← mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt hf.contDiffAt]

/-- When `D` is nonempty, closed, and convex and `f, c` are `C¹`, `augLagSmooth f c D μ y` is `C¹`
(`rem:convex_rhs`). -/
theorem contDiff_one_augLagSmooth_of_convex {f : X → ℝ} {c : X → Y} {D : Set Y}
    (hD_ne : D.Nonempty) (hD_cl : IsClosed D) (hD_conv : Convex ℝ D)
    (hf : ContDiff ℝ 1 f) (hc : ContDiff ℝ 1 c) (μ : ℝ) (y : Y) :
    ContDiff ℝ 1 (augLagSmooth f c D μ y) := by
  have hshift_c1 : ContDiff ℝ 1 (fun x : X ↦ c x + μ • y) := hc.add contDiff_const
  have hdist_c1 := (lem_squared_distance hD_ne hD_cl hD_conv hshift_c1).1
  have heq : augLagSmooth f c D μ y =
      fun x ↦ f x + μ⁻¹ * squaredDistComp (fun z ↦ c z + μ • y) D x - (μ / 2) * ‖y‖ ^ 2 := by
    ext x
    rw [augLagSmooth_apply, squaredDistComp_apply]
    ring
  rw [heq]
  exact (hf.add (contDiff_const.mul hdist_c1)).sub contDiff_const

/-- When `D` is nonempty, closed, and convex and `f, c` are `C¹` with locally Lipschitz
derivatives, `augLagSmooth f c D μ y` has locally Lipschitz continuous gradient
(`rem:convex_rhs`). -/
theorem locallyLipschitz_gradient_augLagSmooth_of_convex {f : X → ℝ} {c : X → Y} {D : Set Y}
    {μ : ℝ} {y : Y}
    (hD_ne : D.Nonempty) (hD_cl : IsClosed D) (hD_conv : Convex ℝ D)
    (hf : ContDiff ℝ 1 f) (hc : ContDiff ℝ 1 c)
    (hf_lip : LocallyLipschitz (gradient f)) (hc_lip : LocallyLipschitz (fderiv ℝ c)) :
    LocallyLipschitz (gradient (augLagSmooth f c D μ y)) := by
  set cShift : X → Y := fun x ↦ c x + μ • y
  have hcShift_c1 : ContDiff ℝ 1 cShift := hc.add contDiff_const
  have hcShift_fderiv : fderiv ℝ cShift = fderiv ℝ c := by
    ext x v
    have hfd := ((hc.differentiable one_ne_zero x).hasFDerivAt.add_const (μ • y)).fderiv
    exact congrArg (· v) hfd
  have hcShift_lip : LocallyLipschitz (fderiv ℝ cShift) := hcShift_fderiv.symm ▸ hc_lip
  have hdist_lip : LocallyLipschitz (gradient (squaredDistComp cShift D)) :=
    locallyLipschitz_gradient_squaredDistComp hD_ne hD_cl hD_conv hcShift_c1 hcShift_lip
  have hdist_c1 : ContDiff ℝ 1 (squaredDistComp cShift D) :=
    (lem_squared_distance hD_ne hD_cl hD_conv hcShift_c1).1
  have hgrad_eq : gradient (augLagSmooth f c D μ y) =
      fun x ↦ gradient f x + μ⁻¹ • gradient (squaredDistComp cShift D) x := by
    ext x
    have hf_grad := (hf.differentiable one_ne_zero x).hasGradientAt
    have hd_grad := (hdist_c1.differentiable one_ne_zero x).hasGradientAt
    have htot : HasGradientAt (augLagSmooth f c D μ y)
        (gradient f x + μ⁻¹ • gradient (squaredDistComp cShift D) x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hfd1 := hasGradientAt_iff_hasFDerivAt.mp hf_grad
      have hfd2 := (hasGradientAt_iff_hasFDerivAt.mp hd_grad).const_smul μ⁻¹
      have hfd := (hfd1.add hfd2).sub_const ((μ / 2) * ‖y‖ ^ 2)
      have hfun : (fun z ↦ (f + μ⁻¹ • squaredDistComp cShift D) z - (μ / 2) * ‖y‖ ^ 2) =
          augLagSmooth f c D μ y := by
        ext z
        simp only [Pi.add_apply, Pi.smul_apply, augLagSmooth_apply, squaredDistComp_apply,
          smul_eq_mul, cShift]
        ring
      rw [hfun] at hfd
      refine hfd.congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
        inner_add_left, inner_smul_left, RCLike.conj_to_real]
    exact htot.gradient
  rw [hgrad_eq]
  intro x
  exact (hf_lip.locallyLipschitzAt x).add ((hdist_lip.locallyLipschitzAt x).smul μ⁻¹)

end AugmentedLagrangianCalculus

/-! ### Inner Subproblem Smoothness, Properness, and Proximal Separability -/

section InnerSubproblemC1

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Under `C¹` smoothness of `f` and `c`, the smooth subproblem term `augLagSlackSmooth f c μ y`
is continuously differentiable (`C¹`) on `WithLp 2 (X × Y)` (`eq:fz`). -/
theorem contDiff_one_augLagSlackSmooth {f : X → ℝ} {c : X → Y}
    (hf : ContDiff ℝ 1 f) (hc : ContDiff ℝ 1 c) (μ : ℝ) (y : Y) :
    ContDiff ℝ 1 (augLagSlackSmooth f c μ y) := by
  have hcont_fst : ContDiff ℝ 1 (fun q : WithLp 2 (X × Y) ↦ q.fst) :=
    ((ContinuousLinearMap.fst ℝ X Y).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).toContinuousLinearMap).contDiff
  have hcont_snd : ContDiff ℝ 1 (fun q : WithLp 2 (X × Y) ↦ q.snd) :=
    ((ContinuousLinearMap.snd ℝ X Y).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).toContinuousLinearMap).contDiff
  rw [augLagSlackSmooth_def]
  have hr_c1 : ContDiff ℝ 1 (fun q : WithLp 2 (X × Y) ↦ c q.fst + μ • y - q.snd) :=
    ((hc.comp hcont_fst).add contDiff_const).sub hcont_snd
  exact ((hf.comp hcont_fst).add (contDiff_const.mul (hr_c1.norm_sq ℝ))).sub contDiff_const

end InnerSubproblemC1

section InnerSubproblemSmooth

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- When `f` and `c` are `C¹` with locally Lipschitz continuous derivatives and `μ ≠ 0`,
`augLagSlackSmooth f c μ y` has locally Lipschitz continuous gradient (`eq:fz`). -/
theorem locallyLipschitz_gradient_augLagSlackSmooth {f : X → ℝ} {c : X → Y} {μ : ℝ} {y : Y}
    (hf : ContDiff ℝ 1 f) (hc : ContDiff ℝ 1 c)
    (hf_lip : LocallyLipschitz (gradient f)) (hc_lip : LocallyLipschitz (fderiv ℝ c))
    (hμ : μ ≠ 0) :
    LocallyLipschitz (gradient (augLagSlackSmooth f c μ y)) := by
  have hgrad_eq : gradient (augLagSlackSmooth f c μ y) =
      fun p : WithLp 2 (X × Y) ↦ WithLp.toLp 2
        (gradient f p.fst + μ⁻¹ • (fderiv ℝ c p.fst).adjoint (c p.fst + μ • y - p.snd),
          -(μ⁻¹ • (c p.fst + μ • y - p.snd))) := by
    ext p
    exact (hasGradientAt_augLagSlackSmooth hμ y
      (hf.differentiable one_ne_zero p.fst) (hc.differentiable one_ne_zero p.fst)).gradient
  rw [hgrad_eq]
  let pFst : WithLp 2 (X × Y) →L[ℝ] X :=
    (ContinuousLinearMap.fst ℝ X Y).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).toContinuousLinearMap
  let pSnd : WithLp 2 (X × Y) →L[ℝ] Y :=
    (ContinuousLinearMap.snd ℝ X Y).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).toContinuousLinearMap
  let eInv : (X × Y) →L[ℝ] WithLp 2 (X × Y) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap
  have hfst_lip : LipschitzWith ‖pFst‖₊ (fun p : WithLp 2 (X × Y) ↦ p.fst) := pFst.lipschitzWith
  have hsnd_lip : LipschitzWith ‖pSnd‖₊ (fun p : WithLp 2 (X × Y) ↦ p.snd) := pSnd.lipschitzWith
  have heInv_lip : LipschitzWith ‖eInv‖₊ eInv := eInv.lipschitzWith
  intro p
  have hp_fst : LocallyLipschitzAt (fun q : WithLp 2 (X × Y) ↦ q.fst) p :=
    hfst_lip.locallyLipschitzAt p
  have hp_snd : LocallyLipschitzAt (fun q : WithLp 2 (X × Y) ↦ q.snd) p :=
    hsnd_lip.locallyLipschitzAt p
  have hr_c1 : ContDiff ℝ 1 (fun q : WithLp 2 (X × Y) ↦ c q.fst + μ • y - q.snd) :=
    ((hc.comp pFst.contDiff).add contDiff_const).sub pSnd.contDiff
  have hr_lip : LocallyLipschitzAt (fun q : WithLp 2 (X × Y) ↦ c q.fst + μ • y - q.snd) p :=
    hr_c1.contDiffAt.locallyLipschitzAt
  have hgf_lip : LocallyLipschitzAt (fun q : WithLp 2 (X × Y) ↦ gradient f q.fst) p :=
    (hf_lip.locallyLipschitzAt p.fst).comp hp_fst
  have hfc_lip : LocallyLipschitzAt (fun q : WithLp 2 (X × Y) ↦ fderiv ℝ c q.fst) p :=
    (hc_lip.locallyLipschitzAt p.fst).comp hp_fst
  have hadj_lip : LocallyLipschitzAt
      (fun q : WithLp 2 (X × Y) ↦ (fderiv ℝ c q.fst).adjoint (c q.fst + μ • y - q.snd)) p :=
    locallyLipschitzAt_adjoint_apply hfc_lip hr_lip
  have hcomp1 : LocallyLipschitzAt
      (fun q : WithLp 2 (X × Y) ↦
        gradient f q.fst + μ⁻¹ • (fderiv ℝ c q.fst).adjoint (c q.fst + μ • y - q.snd)) p :=
    hgf_lip.add (hadj_lip.smul μ⁻¹)
  have hcomp2 : LocallyLipschitzAt
      (fun q : WithLp 2 (X × Y) ↦ -(μ⁻¹ • (c q.fst + μ • y - q.snd))) p :=
    (hr_lip.smul μ⁻¹).neg
  obtain ⟨K₁, U₁, hU₁, hl₁⟩ := hcomp1
  obtain ⟨K₂, U₂, hU₂, hl₂⟩ := hcomp2
  have hprod : LocallyLipschitzAt
      (fun q : WithLp 2 (X × Y) ↦
        (gradient f q.fst + μ⁻¹ • (fderiv ℝ c q.fst).adjoint (c q.fst + μ • y - q.snd),
          -(μ⁻¹ • (c q.fst + μ • y - q.snd)))) p :=
    ⟨max K₁ K₂, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂,
      (hl₁.mono inter_subset_left).prodMk (hl₂.mono inter_subset_right)⟩
  exact (heInv_lip.locallyLipschitzAt _).comp hprod

end InnerSubproblemSmooth

section InnerSubproblemNonsmooth

/-- If `g` is proper and `D` is nonempty, then `augLagSlackNonsmooth g D` is a proper potential
(`eq:gz`). -/
theorem isProperPotential_augLagSlackNonsmooth {X Y : Type*} {g : X → EReal} {D : Set Y}
    (hg : IsProperPotential g) (hD_ne : D.Nonempty) :
    IsProperPotential (augLagSlackNonsmooth g D) := by
  rcases hg.exists_ne_top with ⟨x₀, hx₀⟩
  rcases hD_ne with ⟨s₀, hs₀⟩
  refine ⟨fun p ↦ ?_, WithLp.toLp 2 (x₀, s₀), ?_⟩
  · intro hb
    rw [augLagSlackNonsmooth_apply] at hb
    rcases EReal.add_eq_bot_iff.mp hb with h1 | h2
    · exact hg.ne_bot p.fst h1
    · exact charIndicator_ne_bot D p.snd h2
  · rw [augLagSlackNonsmooth_apply]
    change g x₀ + charIndicator D s₀ ≠ ⊤
    rw [charIndicator_of_mem hs₀, add_zero]
    exact hx₀

/-- If `g` is proper and lower semicontinuous and `D` is closed, then `augLagSlackNonsmooth g D` is
lower semicontinuous on `WithLp 2 (X × Y)` (`eq:gz`). -/
theorem lowerSemicontinuous_augLagSlackNonsmooth {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {g : X → EReal} (hg_prop : IsProperPotential g) (hg_lsc : LowerSemicontinuous g)
    {D : Set Y} (hD_cl : IsClosed D) :
    LowerSemicontinuous (augLagSlackNonsmooth g D) := by
  have h1 : LowerSemicontinuous (fun p : WithLp 2 (X × Y) ↦ g p.fst) :=
    hg_lsc.comp (WithLp.continuous_fst 2 X Y)
  have h2 : LowerSemicontinuous (fun p : WithLp 2 (X × Y) ↦ charIndicator D p.snd) :=
    (isClosed_lowerSemicontinuous_charIndicator hD_cl).comp (WithLp.continuous_snd 2 X Y)
  rw [augLagSlackNonsmooth_def]
  refine h1.add' h2 fun p ↦ ?_
  exact EReal.continuousAt_add (.inr (charIndicator_ne_bot D p.snd)) (.inl (hg_prop.ne_bot p.fst))

private lemma highOrderProxObj_augLagSlackNonsmooth_two_eq {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (g : X → EReal) (D : Set Y) (γ : ℝ) (p q : WithLp 2 (X × Y)) :
    highOrderProxObj (augLagSlackNonsmooth g D) 2 γ p q =
      highOrderProxObj g 2 γ p.fst q.fst +
        highOrderProxObj (charIndicator D) 2 γ p.snd q.snd := by
  have hnorm_sq : ‖p - q‖ ^ (2 : ℝ) = ‖p.fst - q.fst‖ ^ (2 : ℝ) + ‖p.snd - q.snd‖ ^ (2 : ℝ) := by
    rw [Real.rpow_two, Real.rpow_two, Real.rpow_two, WithLp.prod_norm_eq_of_L2]
    have hnn : 0 ≤ ‖(p - q).fst‖ ^ 2 + ‖(p - q).snd‖ ^ 2 := by positivity
    exact Real.sq_sqrt hnn
  have hdiv : ((‖p - q‖ ^ (2 : ℝ) / (2 * γ) : ℝ) : EReal) =
      ((‖p.fst - q.fst‖ ^ (2 : ℝ) / (2 * γ) : ℝ) : EReal) +
        ((‖p.snd - q.snd‖ ^ (2 : ℝ) / (2 * γ) : ℝ) : EReal) := by
    rw [hnorm_sq, add_div, EReal.coe_add]
  rw [highOrderProxObj_apply, augLagSlackNonsmooth_apply, hdiv,
    highOrderProxObj_apply, highOrderProxObj_apply]
  abel

private lemma highOrderMoreauEnv_augLagSlackNonsmooth_two_eq {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (g : X → EReal) {D : Set Y} (hD_ne : D.Nonempty) {γ : ℝ} (hγ : 0 < γ)
    (p : WithLp 2 (X × Y)) :
    highOrderMoreauEnv (augLagSlackNonsmooth g D) 2 γ p =
      highOrderMoreauEnv g 2 γ p.fst +
        highOrderMoreauEnv (charIndicator D) 2 γ p.snd := by
  refine le_antisymm ?_ ?_
  · rw [highOrderMoreauEnv_charIndicator hD_ne hγ p.snd]
    by_cases hbot : highOrderMoreauEnv g 2 γ p.fst = ⊥
    · rw [hbot, EReal.bot_add, le_bot_iff, highOrderMoreauEnv_eq_iInf, iInf_eq_bot]
      intro b hb
      rcases hD_ne with ⟨s₀, hs₀⟩
      let c : ℝ := ‖p.snd - s₀‖ ^ (2 : ℝ) / (2 * γ)
      have hb' : ⊥ < b - (c : EReal) := by
        induction b with
        | bot => exact False.elim (lt_irrefl ⊥ hb)
        | coe r =>
          rw [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add]
          exact EReal.bot_lt_coe _
        | top =>
          rw [sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_coe]
          exact bot_lt_top
      have h_inf := hbot
      rw [highOrderMoreauEnv_eq_iInf, iInf_eq_bot] at h_inf
      obtain ⟨x, hx⟩ := h_inf (b - (c : EReal)) hb'
      refine ⟨WithLp.toLp 2 (x, s₀), ?_⟩
      rw [highOrderProxObj_augLagSlackNonsmooth_two_eq]
      change highOrderProxObj g 2 γ p.fst x + highOrderProxObj (charIndicator D) 2 γ p.snd s₀ < b
      have hs₀_val : highOrderProxObj (charIndicator D) 2 γ p.snd s₀ = (c : EReal) := by
        rw [highOrderProxObj_apply, charIndicator_of_mem hs₀, zero_add]
      rw [hs₀_val]
      induction b with
      | bot => exact False.elim (lt_irrefl ⊥ hb)
      | coe r =>
        have hx' : highOrderProxObj g 2 γ p.fst x < ((r - c : ℝ) : EReal) := by
          simpa [sub_eq_add_neg, EReal.coe_add] using hx
        have htop_x : highOrderProxObj g 2 γ p.fst x ≠ ⊤ := ne_top_of_lt hx'
        by_cases hbot_x : highOrderProxObj g 2 γ p.fst x = ⊥
        · rw [hbot_x, EReal.bot_add]; exact EReal.bot_lt_coe r
        · rw [← EReal.coe_toReal htop_x hbot_x, ← EReal.coe_add, EReal.coe_lt_coe_iff]
          rw [← EReal.coe_toReal htop_x hbot_x, EReal.coe_lt_coe_iff] at hx'
          linarith
      | top =>
        have htop_x : highOrderProxObj g 2 γ p.fst x ≠ ⊤ := ne_top_of_lt hx
        exact EReal.add_lt_top htop_x (EReal.coe_ne_top c)
    · by_cases htop : highOrderMoreauEnv g 2 γ p.fst = ⊤
      · rw [htop, EReal.top_add_coe]; exact le_top
      · refine EReal.le_of_forall_lt_iff_le.mp fun r hr ↦ ?_
        rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hr
        set m₁ : ℝ := (highOrderMoreauEnv g 2 γ p.fst).toReal
        set m₂ : ℝ := Metric.infDist p.snd D ^ 2 / (2 * γ)
        have hε : 0 < (r - (m₁ + m₂)) / 2 := by linarith
        have hlt₁ : highOrderMoreauEnv g 2 γ p.fst < ((m₁ + (r - (m₁ + m₂)) / 2 : ℝ) : EReal) := by
          rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff]; linarith
        have hlt₂ : highOrderMoreauEnv (charIndicator D) 2 γ p.snd <
            ((m₂ + (r - (m₁ + m₂)) / 2 : ℝ) : EReal) := by
          rw [highOrderMoreauEnv_charIndicator hD_ne hγ p.snd, EReal.coe_lt_coe_iff]; linarith
        rw [highOrderMoreauEnv_eq_iInf, iInf_lt_iff] at hlt₁ hlt₂
        obtain ⟨x, hx⟩ := hlt₁
        obtain ⟨s, hs⟩ := hlt₂
        refine (highOrderMoreauEnv_le (augLagSlackNonsmooth g D) 2 γ p
          (WithLp.toLp 2 (x, s))).trans ?_
        rw [highOrderProxObj_augLagSlackNonsmooth_two_eq]
        change highOrderProxObj g 2 γ p.fst x + highOrderProxObj (charIndicator D) 2 γ p.snd s ≤
          (r : EReal)
        refine (add_le_add hx.le hs.le).trans ?_
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
  · refine le_highOrderMoreauEnv_iff.mpr fun q ↦ ?_
    rw [highOrderProxObj_augLagSlackNonsmooth_two_eq]
    exact add_le_add (highOrderMoreauEnv_le g 2 γ p.fst q.fst)
      (highOrderMoreauEnv_le (charIndicator D) 2 γ p.snd q.snd)

/-- For nonempty `D`, `highOrderProxThreshold (augLagSlackNonsmooth g D) 2` coincides with
`highOrderProxThreshold g 2` (`eq:gz`). -/
theorem highOrderProxThreshold_augLagSlackNonsmooth_eq {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (g : X → EReal) {D : Set Y} (hD_ne : D.Nonempty) :
    highOrderProxThreshold (augLagSlackNonsmooth g D) 2 = highOrderProxThreshold g 2 := by
  rw [highOrderProxThreshold_def, highOrderProxThreshold_def]
  congr 1
  ext t
  refine exists_congr fun γ ↦ and_congr_right fun hγ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨p, hp⟩
    rw [highOrderMoreauEnv_augLagSlackNonsmooth_two_eq g hD_ne hγ p,
      highOrderMoreauEnv_charIndicator hD_ne hγ p.snd] at hp
    refine ⟨p.fst, bot_lt_iff_ne_bot.mpr fun hb ↦ ?_⟩
    rw [hb, EReal.bot_add] at hp
    exact lt_irrefl ⊥ hp
  · rintro ⟨x, hx⟩
    obtain ⟨s₀, hs₀⟩ := hD_ne
    refine ⟨WithLp.toLp 2 (x, s₀), ?_⟩
    rw [highOrderMoreauEnv_augLagSlackNonsmooth_two_eq g ⟨s₀, hs₀⟩ hγ,
      highOrderMoreauEnv_charIndicator ⟨s₀, hs₀⟩ hγ]
    change ⊥ < highOrderMoreauEnv g 2 γ x + ((Metric.infDist s₀ D ^ 2 / (2 * γ) : ℝ) : EReal)
    refine bot_lt_iff_ne_bot.mpr fun hb ↦ ?_
    rcases EReal.add_eq_bot_iff.mp hb with h1 | h2
    · exact (bot_lt_iff_ne_bot.mp hx) h1
    · exact EReal.coe_ne_bot _ h2

/-- Separable proximal mapping formula for `augLagSlackNonsmooth g D`: for `0 < γ` below the
prox-boundedness threshold of `g`, `q ∈ highOrderProxOp (augLagSlackNonsmooth g D) 2 γ p` holds if
and only if `q.fst ∈ highOrderProxOp g 2 γ p.fst` and `q.snd ∈ nearestPts D p.snd` (`eq:gz`). -/
theorem mem_highOrderProxOp_augLagSlackNonsmooth_iff {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y]
    {g : X → EReal} {D : Set Y} {γ : ℝ} {p q : WithLp 2 (X × Y)}
    (hγ : 0 < γ) (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold g 2)
    (hg_prop : IsProperPotential g) (hD_ne : D.Nonempty) :
    q ∈ highOrderProxOp (augLagSlackNonsmooth g D) 2 γ p ↔
      q.fst ∈ highOrderProxOp g 2 γ p.fst ∧ q.snd ∈ nearestPts D p.snd := by
  have hm₁_bot : highOrderMoreauEnv g 2 γ p.fst ≠ ⊥ :=
    highOrderMoreauEnv_two_ne_bot hg_prop hγ hγ_lt p.fst
  have hm₁_top : highOrderMoreauEnv g 2 γ p.fst ≠ ⊤ :=
    highOrderMoreauEnv_ne_top hg_prop 2 γ p.fst
  have hm₂_eq := highOrderMoreauEnv_charIndicator hD_ne hγ p.snd
  have hm₂_bot : highOrderMoreauEnv (charIndicator D) 2 γ p.snd ≠ ⊥ := by
    rw [hm₂_eq]; exact EReal.coe_ne_bot _
  have hm₂_top : highOrderMoreauEnv (charIndicator D) 2 γ p.snd ≠ ⊤ := by
    rw [hm₂_eq]; exact EReal.coe_ne_top _
  have henv_eq := highOrderMoreauEnv_augLagSlackNonsmooth_two_eq g hD_ne hγ p
  have henv_bot : highOrderMoreauEnv (augLagSlackNonsmooth g D) 2 γ p ≠ ⊥ := by
    rw [henv_eq, ← EReal.coe_toReal hm₁_top hm₁_bot, hm₂_eq, ← EReal.coe_add]
    exact EReal.coe_ne_bot _
  have henv_top : highOrderMoreauEnv (augLagSlackNonsmooth g D) 2 γ p ≠ ⊤ := by
    rw [henv_eq, ← EReal.coe_toReal hm₁_top hm₁_bot, hm₂_eq, ← EReal.coe_add]
    exact EReal.coe_ne_top _
  have hprox_D : nearestPts D p.snd = highOrderProxOp (charIndicator D) 2 γ p.snd := by
    rw [nearestPts_eq_setOf_dist_eq_infDist, highOrderProxOp_charIndicator hD_ne hγ p.snd]
  rw [hprox_D, mem_highOrderProxOp_iff, mem_highOrderProxOp_iff, mem_highOrderProxOp_iff]
  simp only [ne_eq, henv_bot, henv_top, hm₁_bot, hm₁_top, hm₂_bot, hm₂_top, not_false_eq_true,
    true_and]
  rw [highOrderProxObj_augLagSlackNonsmooth_two_eq, henv_eq]
  constructor
  · intro heq
    have hle₁ := highOrderMoreauEnv_le g 2 γ p.fst q.fst
    have hle₂ := highOrderMoreauEnv_le (charIndicator D) 2 γ p.snd q.snd
    have ho₁_bot : highOrderProxObj g 2 γ p.fst q.fst ≠ ⊥ :=
      ne_bot_of_le_ne_bot hm₁_bot hle₁
    have ho₂_bot : highOrderProxObj (charIndicator D) 2 γ p.snd q.snd ≠ ⊥ :=
      ne_bot_of_le_ne_bot hm₂_bot hle₂
    have ho₁_top : highOrderProxObj g 2 γ p.fst q.fst ≠ ⊤ := by
      intro ht
      rw [ht, EReal.top_add_of_ne_bot ho₂_bot] at heq
      exact henv_top (henv_eq.trans heq.symm)
    have ho₂_top : highOrderProxObj (charIndicator D) 2 γ p.snd q.snd ≠ ⊤ := by
      intro ht
      rw [ht, EReal.add_top_of_ne_bot ho₁_bot] at heq
      exact henv_top (henv_eq.trans heq.symm)
    rw [← EReal.coe_toReal ho₁_top ho₁_bot, ← EReal.coe_toReal ho₂_top ho₂_bot,
      ← EReal.coe_toReal hm₁_top hm₁_bot, ← EReal.coe_toReal hm₂_top hm₂_bot] at heq ⊢
    rw [← EReal.coe_toReal ho₁_top ho₁_bot, ← EReal.coe_toReal hm₁_top hm₁_bot,
      EReal.coe_le_coe_iff] at hle₁
    rw [← EReal.coe_toReal ho₂_top ho₂_bot, ← EReal.coe_toReal hm₂_top hm₂_bot,
      EReal.coe_le_coe_iff] at hle₂
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
    rw [EReal.coe_eq_coe_iff, EReal.coe_eq_coe_iff]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

end InnerSubproblemNonsmooth

end Papers.arxiv_2203_05276
