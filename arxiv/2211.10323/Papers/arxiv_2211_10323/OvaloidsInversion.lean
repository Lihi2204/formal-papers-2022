module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Antônio do Couto Fernandes,
   "Möbius inversion of surfaces in the Minkowski 3-space", arXiv:2211.10323,
   https://arxiv.org/abs/2211.10323. Original paper copyright (c) 2022 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2211_10323.UniformSphere

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Möbius Inversion of Ovaloids (`\ref{teo:inv_ov}`, `\ref{fig:convex}`)

This module completes Section 4 of Marco Antônio do Couto Fernandes, "Möbius inversion of
surfaces in the Minkowski 3-space" (`arXiv:2211.10323`):

1. **Theorem `\ref{teo:inv_ov}`**: `exists_translation_isOvaloid_mobiusInvSet` proves that for
   every ovaloid `S ⊆ ℝ³`, there exists a translation `v : ℝ³` such that
   `mobiusInvSet ((· + v) '' S)` is an ovaloid. Following the paper, after taking the uniform
   containing radius `R > 0` from Lemma `\ref{prop:R}`, a large vertical translation
   `T(x) = x + (0, 0, K₀)` places `T(S)` and all tangent spheres `T(S_p(R))` inside `regionR2`
   far from the light cone so that `i_M(T(S_p(R)))` is an ovaloid (Corollary `\ref{cor:mSac_ov}`),
   `i_M(T(S))` is a closed surface, and comparison along the bounding sphere
   `‖i_M(y) - T(c_p)‖² ≤ R²` forces $A_1^+$ contact at every point.
2. **Concrete examples (`\ref{fig:inv_esfera}`, `\ref{fig:convex}`)**:
   `isClosedSurface_invertedSphere_example` and `not_isOvaloid_invertedSphere_example` verify that
   `invertedSphere (2, 0, 0) 1` is a closed surface that is not an ovaloid, while
   `isOvaloid_invertedSphere_example` verifies that translating `euclidSphere (2, 0, 0) 1` by
   `(2, 0, 0)` turns its Möbius inversion into an ovaloid.

## Main declarations

- `Papers.arxiv_2211_10323.exists_translation_isOvaloid_mobiusInvSet` (Theorem `\ref{teo:inv_ov}`)
- `Papers.arxiv_2211_10323.isOvaloid_invertedSphere_example` (Example `\ref{fig:convex}`)
- `Papers.arxiv_2211_10323.isClosedSurface_invertedSphere_example`,
  `Papers.arxiv_2211_10323.not_isOvaloid_invertedSphere_example` (Example `\ref{fig:inv_esfera}`)

## Source correspondence

- `arXiv:2211.10323v1`, Section 4:
  `exists_translation_isOvaloid_mobiusInvSet`.
- `arXiv:2211.10323v1`, Section 4:
  `isClosedSurface_invertedSphere_example`, `not_isOvaloid_invertedSphere_example`,
  `isOvaloid_invertedSphere_example`.
-/

public section

open ParametricSurface
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Topology

namespace Papers.arxiv_2211_10323

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Second-Derivative Bounds for Möbius Inversion in `regionR2` -/

section MobiusSecondDerivBounds

private lemma abs_minkowskiInner_le_norm_mul (u v : ℝ³) :
    |minkowskiInner u v| ≤ ‖u‖ * ‖v‖ := by
  let u' : ℝ³ := !₂[u 0, u 1, -u 2]
  have hu' : ‖u'‖ = ‖u‖ := by
    have hsq : ‖u'‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [u']
    nlinarith [norm_nonneg u', norm_nonneg u, hsq]
  have hinn : minkowskiInner u v = ⟪u', v⟫_ℝ := by
    rw [minkowskiInner_apply, PiLp.inner_apply, Fin.sum_univ_three]
    simp [u']
    ring
  rw [hinn, ← hu']
  exact abs_real_inner_le_norm u' v

private lemma norm_lorentzRefl_le_of_le {q : ℝ³} (hq : q ∉ lightCone) {C : ℝ}
    (hC : ‖q‖ ^ 2 / |minkowskiInner q q| ≤ C) (v : ℝ³) :
    ‖lorentzRefl q v‖ ≤ (1 + 2 * C) * ‖v‖ := by
  rw [lorentzRefl_apply]
  have htri : ‖v - (2 * minkowskiInner q v / minkowskiInner q q) • q‖ ≤
      ‖v‖ + ‖(2 * minkowskiInner q v / minkowskiInner q q) • q‖ := norm_sub_le _ _
  have hsmul : ‖(2 * minkowskiInner q v / minkowskiInner q q) • q‖ =
      2 * (|minkowskiInner q v| / |minkowskiInner q q|) * ‖q‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_two]
    ring
  have hbd : 2 * (|minkowskiInner q v| / |minkowskiInner q q|) * ‖q‖ ≤ 2 * C * ‖v‖ := by
    have h1 : |minkowskiInner q v| ≤ ‖q‖ * ‖v‖ := abs_minkowskiInner_le_norm_mul q v
    have hden : 0 < |minkowskiInner q q| := abs_pos.mpr hq
    have h2 : |minkowskiInner q v| / |minkowskiInner q q| * ‖q‖ ≤
        (‖q‖ * ‖v‖) / |minkowskiInner q q| * ‖q‖ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hden.le) (norm_nonneg q)
    have h3 : (‖q‖ * ‖v‖) / |minkowskiInner q q| * ‖q‖ =
        (‖q‖ ^ 2 / |minkowskiInner q q|) * ‖v‖ := by ring
    have h4 : (‖q‖ ^ 2 / |minkowskiInner q q|) * ‖v‖ ≤ C * ‖v‖ :=
      mul_le_mul_of_nonneg_right hC (norm_nonneg v)
    linarith
  linarith

private lemma norm_lorentzRefl_lower {q : ℝ³} (hq : q ∉ lightCone) {C : ℝ}
    (hC : ‖q‖ ^ 2 / |minkowskiInner q q| ≤ C) (v : ℝ³) :
    ‖v‖ ≤ (1 + 2 * C) * ‖lorentzRefl q v‖ := by
  calc ‖v‖ = ‖lorentzRefl q (lorentzRefl q v)‖ := by rw [lorentzRefl_lorentzRefl hq]
    _ ≤ (1 + 2 * C) * ‖lorentzRefl q v‖ := norm_lorentzRefl_le_of_le hq hC (lorentzRefl q v)

private lemma fderiv_fderiv_mobiusInv_norm_le {q : ℝ³} (hq : q ∉ lightCone) {C : ℝ}
    (hC : ‖q‖ ^ 2 / |minkowskiInner q q| ≤ C) (w : ℝ³) :
    ‖fderiv ℝ (fderiv ℝ mobiusInv) q w w‖ ≤
      ((6 + 8 * C) * (‖q‖ / minkowskiInner q q ^ 2)) * ‖w‖ ^ 2 := by
  let Q : ℝ³ → ℝ := fun y ↦ minkowskiInner y y
  let A : ℝ³ → ℝ := fun y ↦ (Q y)⁻¹
  let B : ℝ³ → ℝ := fun y ↦ 2 * minkowskiInner y w
  let Cfn : ℝ³ → ℝ := fun y ↦ (Q y ^ 2)⁻¹
  let A' : ℝ³ →L[ℝ] ℝ :=
    (-ContinuousLinearMap.mulLeftRight ℝ ℝ (Q q)⁻¹ (Q q)⁻¹).comp
      ((2 : ℝ) • minkowskiBilinCLM q)
  let B' : ℝ³ →L[ℝ] ℝ := (2 : ℝ) • minkowskiBilinCLM.flip w
  let Cfn' : ℝ³ →L[ℝ] ℝ :=
    (-ContinuousLinearMap.mulLeftRight ℝ ℝ (Q q ^ 2)⁻¹ (Q q ^ 2)⁻¹).comp
      ((2 * Q q) • ((2 : ℝ) • minkowskiBilinCLM q))
  have hQ_ne : Q q ≠ 0 := hq
  have hQ_cd : ContDiff ℝ ⊤ Q := contDiff_minkowskiInner_self ⊤
  have hQ_ev : ∀ᶠ y in 𝓝 q, Q y ≠ 0 :=
    hQ_cd.continuous.continuousAt.eventually_ne hQ_ne
  have hQ_deriv : ∀ y, HasFDerivAt Q ((2 : ℝ) • minkowskiBilinCLM y) y :=
    hasFDerivAt_minkowskiInner_self
  have hA_deriv : HasFDerivAt A A' q := (hasFDerivAt_inv' hQ_ne).comp q (hQ_deriv q)
  have hB_deriv : HasFDerivAt B B' q := by
    have h1 : HasFDerivAt (fun y : ℝ³ ↦ minkowskiBilinCLM.flip w y) (minkowskiBilinCLM.flip w) q :=
      (minkowskiBilinCLM.flip w).hasFDerivAt
    have h2 : HasFDerivAt B ((2 : ℝ) • minkowskiBilinCLM.flip w) q := by
      simpa [B, minkowskiInner_comm] using h1.const_mul (2 : ℝ)
    exact h2
  have hCfn_deriv : HasFDerivAt Cfn Cfn' q := by
    have hpow : HasFDerivAt (fun y ↦ Q y ^ 2)
        ((2 * Q q) • ((2 : ℝ) • minkowskiBilinCLM q)) q := by
      simpa [two_mul, add_smul, smul_add] using (hQ_deriv q).pow 2
    exact (hasFDerivAt_inv' (pow_ne_zero 2 hQ_ne)).comp q hpow
  have hev : (fun y ↦ fderiv ℝ mobiusInv y w) =ᶠ[𝓝 q]
      fun y ↦ A y • w - (Cfn y * B y) • y := by
    filter_upwards [hQ_ev] with y hy
    have hfd := (hasFDerivAt_mobiusInv hy).fderiv
    rw [hfd, smul_apply, lorentzRefl_apply, smul_sub, smul_smul]
    congr 1
    congr 1
    dsimp only [A, Cfn, B, Q]
    field_simp [hy]
  have hCB_deriv : HasFDerivAt (fun y ↦ Cfn y * B y) (Cfn q • B' + B q • Cfn') q :=
    hCfn_deriv.mul hB_deriv
  have hterm1 : HasFDerivAt (fun y ↦ A y • w) (A'.smulRight w) q := hA_deriv.smul_const w
  have hterm2 : HasFDerivAt (fun y ↦ (Cfn y * B y) • y)
      ((Cfn q * B q) • ContinuousLinearMap.id ℝ ℝ³ + (Cfn q • B' + B q • Cfn').smulRight q) q :=
    hCB_deriv.smul (hasFDerivAt_id q)
  have hfull := (hterm1.sub hterm2).congr_of_eventuallyEq hev
  have hcd_mob : ContDiffAt ℝ 2 mobiusInv q := (contDiffAt_mobiusInv hq).of_le (by simp)
  have hfd_w : HasFDerivAt (fun y ↦ fderiv ℝ mobiusInv y w)
      ((fderiv ℝ (fderiv ℝ mobiusInv) q).flip w) q :=
    hcd_mob.hasFDerivAt_fderiv_apply le_rfl w
  have heq_fderiv : (fderiv ℝ (fderiv ℝ mobiusInv) q).flip w =
      A'.smulRight w -
        ((Cfn q * B q) • ContinuousLinearMap.id ℝ ℝ³ + (Cfn q • B' + B q • Cfn').smulRight q) :=
    hfd_w.unique hfull
  have heval : fderiv ℝ (fderiv ℝ mobiusInv) q w w =
      ((-2 * minkowskiInner q w / Q q ^ 2) • w - (Cfn q * B q) • w) -
        ((2 * minkowskiInner w w / Q q ^ 2) • q -
          (8 * minkowskiInner q w ^ 2 / Q q ^ 3) • q) := by
    have h0 := congrArg (fun L : ℝ³ →L[ℝ] ℝ³ ↦ L w) heq_fderiv
    change fderiv ℝ (fderiv ℝ mobiusInv) q w w = _ at h0
    rw [h0]
    simp only [A', B', Cfn', sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
      ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.flip_apply, minkowskiBilinCLM_apply,
      smul_eq_mul]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, B, Cfn]
    rw [minkowskiInner_comm w w]
    field_simp [hQ_ne]
    ring
  rw [heval]
  have h_inn_qw : |minkowskiInner q w| ≤ ‖q‖ * ‖w‖ := abs_minkowskiInner_le_norm_mul q w
  have h_inn_ww : |minkowskiInner w w| ≤ ‖w‖ * ‖w‖ := abs_minkowskiInner_le_norm_mul w w
  have hQ_pos : 0 < Q q ^ 2 := sq_pos_of_ne_zero hQ_ne
  have hQ_abs_pos : 0 < |Q q| := abs_pos.mpr hQ_ne
  have hQ_abs_sq : |Q q ^ 2| = Q q ^ 2 := abs_of_pos hQ_pos
  have ht1 : ‖(-2 * minkowskiInner q w / Q q ^ 2) • w‖ ≤
      2 * (‖q‖ / Q q ^ 2) * ‖w‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_two, hQ_abs_sq]
    calc (2 * |minkowskiInner q w| / Q q ^ 2) * ‖w‖
        ≤ (2 * (‖q‖ * ‖w‖) / Q q ^ 2) * ‖w‖ := by gcongr
      _ = 2 * (‖q‖ / Q q ^ 2) * ‖w‖ ^ 2 := by ring
  have ht2 : ‖(Cfn q * B q) • w‖ ≤ 2 * (‖q‖ / Q q ^ 2) * ‖w‖ ^ 2 := by
    have hcb : Cfn q * B q = 2 * minkowskiInner q w / Q q ^ 2 := by
      dsimp only [Cfn, B]; field_simp [hQ_ne]
    rw [hcb, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_two, hQ_abs_sq]
    calc (2 * |minkowskiInner q w| / Q q ^ 2) * ‖w‖
        ≤ (2 * (‖q‖ * ‖w‖) / Q q ^ 2) * ‖w‖ := by gcongr
      _ = 2 * (‖q‖ / Q q ^ 2) * ‖w‖ ^ 2 := by ring
  have ht3a : ‖(2 * minkowskiInner w w / Q q ^ 2) • q‖ ≤
      2 * (‖q‖ / Q q ^ 2) * ‖w‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_two, hQ_abs_sq]
    calc (2 * |minkowskiInner w w| / Q q ^ 2) * ‖q‖
        ≤ (2 * (‖w‖ * ‖w‖) / Q q ^ 2) * ‖q‖ := by gcongr
      _ = 2 * (‖q‖ / Q q ^ 2) * ‖w‖ ^ 2 := by ring
  have ht3b : ‖(8 * minkowskiInner q w ^ 2 / Q q ^ 3) • q‖ ≤
      (8 * C) * (‖q‖ / Q q ^ 2) * ‖w‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_pow, abs_pow,
      show |Q q| ^ 3 = Q q ^ 2 * |Q q| by rw [pow_succ, sq_abs]]
    have hqw_sq : |minkowskiInner q w| ^ 2 ≤ ‖q‖ ^ 2 * ‖w‖ ^ 2 := by
      calc |minkowskiInner q w| ^ 2 ≤ (‖q‖ * ‖w‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h_inn_qw 2
        _ = ‖q‖ ^ 2 * ‖w‖ ^ 2 := by ring
    calc (8 * |minkowskiInner q w| ^ 2 / (Q q ^ 2 * |Q q|)) * ‖q‖
        ≤ (8 * (‖q‖ ^ 2 * ‖w‖ ^ 2) / (Q q ^ 2 * |Q q|)) * ‖q‖ := by gcongr
      _ = 8 * (‖q‖ ^ 2 / |Q q|) * (‖q‖ / Q q ^ 2) * ‖w‖ ^ 2 := by
            field_simp [hQ_ne]
      _ ≤ 8 * C * (‖q‖ / Q q ^ 2) * ‖w‖ ^ 2 := by gcongr
  have htri1 : ‖((-2 * minkowskiInner q w / Q q ^ 2) • w - (Cfn q * B q) • w)‖ ≤
      4 * (‖q‖ / Q q ^ 2) * ‖w‖ ^ 2 := by
    have h1 := norm_sub_le ((-2 * minkowskiInner q w / Q q ^ 2) • w) ((Cfn q * B q) • w)
    linarith
  have htri2 : ‖((2 * minkowskiInner w w / Q q ^ 2) • q -
        (8 * minkowskiInner q w ^ 2 / Q q ^ 3) • q)‖ ≤
      (2 + 8 * C) * (‖q‖ / Q q ^ 2) * ‖w‖ ^ 2 := by
    have h1 := norm_sub_le ((2 * minkowskiInner w w / Q q ^ 2) • q)
      ((8 * minkowskiInner q w ^ 2 / Q q ^ 3) • q)
    linarith
  have htri := norm_sub_le
    ((-2 * minkowskiInner q w / Q q ^ 2) • w - (Cfn q * B q) • w)
    ((2 * minkowskiInner w w / Q q ^ 2) • q - (8 * minkowskiInner q w ^ 2 / Q q ^ 3) • q)
  linarith

end MobiusSecondDerivBounds

/-! ### 2. Möbius Inversion of Ovaloids (`\ref{teo:inv_ov}`) and Example (`\ref{fig:convex}`) -/

section OvaloidInversion

private lemma hasA1PlusContactAt_mobiusInv_of_tangentSphere {S' : Set ℝ³}
    (hS' : IsClosedSurface S') (hdisj : Disjoint S' lightCone)
    (hclosed_inv : IsClosedSurface (mobiusInvSet S')) {p' c : ℝ³} (hp' : p' ∈ S')
    (hR_pos : 0 < ‖c - p'‖) (hR_bound : ∀ x ∈ S', dist x c ≤ ‖c - p'‖)
    (hdom : ∃ K : ℝ, 100 ≤ K ∧ K ^ 2 / 2 ≤ |minkowskiInner p' p'| ∧ ‖p'‖ ≤ 2 * K ∧
      6000000 * ‖c - p'‖ ≤ K) :
    HasA1PlusContactAt (mobiusInvSet S') (mobiusInv p') := by
  obtain ⟨K, hK_ge, hQp'_ge, hp'_le, hRK_le⟩ := hdom
  have hp'LC : p' ∉ lightCone := Set.disjoint_left.mp hdisj hp'
  set q : ℝ³ := mobiusInv p'
  have hqLC : q ∉ lightCone := mobiusInv_mem_compl_lightCone hp'LC
  have hqp' : mobiusInv q = p' := mobiusInv_mobiusInv hp'LC
  have hS'2 : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) 2 2 S' :=
    Manifold.isEmbeddedSubmanifold_mono_regularity (by simp) hS'.isEmbeddedSubmanifold
  have hSinv2 : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) 2 2 (mobiusInvSet S') :=
    Manifold.isEmbeddedSubmanifold_mono_regularity (by simp) hclosed_inv.isEmbeddedSubmanifold
  obtain ⟨φ, δ, _, hδ_pos, _, _, hφ0, hφ_cd, hφ_nc, hφ_bij, _⟩ :=
    exists_sliceChart_param le_rfl hS'2 hp'
  have hφ_cd0 : ContDiffAt ℝ 2 φ 0 := hφ_cd 0 (Metric.mem_ball_self hδ_pos)
  have hφ_nc0 : normalCross φ 0 ≠ 0 := hφ_nc 0 (Metric.mem_ball_self hδ_pos)
  have hφS' : ∀ᶠ u in 𝓝 0, φ u ∈ S' :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun u hu ↦ (hφ_bij.mapsTo hu).1
  let ψ : ℝ² → ℝ³ := mobiusInv ∘ φ
  have hψ0 : ψ 0 = q := by simp [ψ, hφ0, q]
  have hm_cd_p' : ContDiffAt ℝ 2 mobiusInv p' := (contDiffAt_mobiusInv hp'LC).of_le (by simp)
  have hψ_cd0 : ContDiffAt ℝ 2 ψ 0 := (hφ0.symm ▸ hm_cd_p').comp 0 hφ_cd0
  have hψ_nc0 : normalCross ψ 0 ≠ 0 :=
    (normalCross_mobiusInv_ne_zero_iff (hφ_cd0.differentiableAt (by norm_num))
      (hφ0.symm ▸ hp'LC)).mpr hφ_nc0
  have hψS : ∀ᶠ u in 𝓝 0, ψ u ∈ mobiusInvSet S' := by
    rw [mobiusInvSet_eq_image_of_isCompact hS'.isCompact, hdisj.sdiff_eq_left]
    filter_upwards [hφS'] with u hu
    exact ⟨φ u, hu, rfl⟩
  let R : ℝ := ‖c - p'‖
  let F₀ : ℝ³ → ℝ := fun x ↦ ‖x - c‖ ^ 2 - R ^ 2
  let F : ℝ³ → ℝ := F₀ ∘ mobiusInv
  have hF₀_cd : ContDiff ℝ 2 F₀ :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const
  have hm_cd_q : ContDiffAt ℝ 2 mobiusInv q := (contDiffAt_mobiusInv hqLC).of_le (by simp)
  have hF_cd : ContDiffAt ℝ 2 F q :=
    (hqp'.symm ▸ hF₀_cd.contDiffAt (x := p')).comp q hm_cd_q
  have hF₀_deriv : ∀ x : ℝ³,
      HasFDerivAt F₀ ((2 : ℝ) • innerSL ℝ (x - c)) x := fun x ↦ by
    have hd := ((hasFDerivAt_id x).sub_const c).norm_sq
    refine (hd.sub_const (R ^ 2)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [nsmul_eq_mul]
  have hF₀_d2 : ∀ (x v : ℝ³),
      fderiv ℝ (fderiv ℝ F₀) x v v = 2 * ‖v‖ ^ 2 := fun x v ↦ by
    have hfd_eq : fderiv ℝ F₀ = fun y ↦ (2 : ℝ) • innerSL ℝ (y - c) :=
      funext fun y ↦ (hF₀_deriv y).fderiv
    let L : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ := (2 : ℝ) • (innerSL ℝ : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ)
    have hL : HasFDerivAt (fun y ↦ (2 : ℝ) • innerSL ℝ (y - c)) L x := by
      have h1 := ((innerSL ℝ : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const c)).const_smul (2 : ℝ)
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ ?_)
      simp [L]
    rw [hfd_eq, hL.fderiv]
    dsimp only [L]
    rw [smul_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have hF_max : IsLocalMax (F ∘ ψ) 0 := by
    have hopen_lc : IsOpen (lightConeᶜ : Set ℝ³) := isClosed_lightCone.isOpen_compl
    have hφ_nlc : ∀ᶠ u in 𝓝 0, φ u ∉ lightCone :=
      hφ_cd0.continuousAt.eventually (hφ0.symm ▸ hopen_lc.mem_nhds hp'LC)
    filter_upwards [hφS', hφ_nlc] with u huS huLC
    have hinv : mobiusInv (ψ u) = φ u := mobiusInv_mobiusInv huLC
    have hdist : ‖φ u - c‖ ≤ R := by
      simpa [dist_eq_norm, R] using hR_bound (φ u) huS
    have hsq : ‖φ u - c‖ ^ 2 - R ^ 2 ≤ 0 := by nlinarith [norm_nonneg (φ u - c), hR_pos]
    have h0 : (F ∘ ψ) 0 = 0 := by
      simp only [Function.comp_apply, F, F₀, ψ, hφ0]
      rw [mobiusInv_mobiusInv hp'LC]
      have hnorm : ‖p' - c‖ = R := by rw [← norm_neg (p' - c), neg_sub]
      rw [hnorm, sub_self]
    change F (ψ u) ≤ (F ∘ ψ) 0
    rw [h0]
    change ‖mobiusInv (ψ u) - c‖ ^ 2 - R ^ 2 ≤ 0
    rwa [hinv]
  have hFψ_cd : ContDiffAt ℝ 2 (F ∘ ψ) 0 := (hψ0.symm ▸ hF_cd).comp 0 hψ_cd0
  have hHess_le : ∀ z : ℝ², TauCeti.hessianQuadraticForm (F ∘ ψ) 0 z ≤ 0 := fun z ↦
    hessianQuadraticForm_nonpos_of_isLocalMax hFψ_cd hF_max z
  have hQ_q_val : minkowskiInner q q = (minkowskiInner p' p')⁻¹ :=
    minkowskiInner_mobiusInv p'
  have hQ_q_abs : |minkowskiInner q q| = |minkowskiInner p' p'|⁻¹ := by
    rw [hQ_q_val, abs_inv]
  have hnorm_q : ‖q‖ = |minkowskiInner p' p'|⁻¹ * ‖p'‖ := by
    rw [show q = (minkowskiInner p' p')⁻¹ • p' from rfl, norm_smul, Real.norm_eq_abs, abs_inv]
  have hratio_C : ‖q‖ ^ 2 / |minkowskiInner q q| ≤ 8 := by
    have h1 : ‖q‖ ^ 2 / |minkowskiInner q q| = ‖p'‖ ^ 2 / |minkowskiInner p' p'| := by
      rw [hnorm_q, hQ_q_abs, mul_pow, inv_pow]
      have hpos : |minkowskiInner p' p'| ≠ 0 := (abs_pos.mpr hp'LC).ne'
      field_simp [hpos]
    rw [h1]
    have hnum : ‖p'‖ ^ 2 ≤ 4 * K ^ 2 := by nlinarith [norm_nonneg p', hp'_le]
    have hKpos : 0 < K ^ 2 := by nlinarith
    rw [div_le_iff₀ (abs_pos.mpr hp'LC)]
    nlinarith
  have hq_norm_bound : ‖q‖ ≤ 4 / K := by
    rw [hnorm_q]
    have hinv_le : |minkowskiInner p' p'|⁻¹ ≤ 2 / K ^ 2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (abs_pos.mpr hp'LC) (by positivity)]
      linarith
    have hKpos : 0 < K := by linarith
    calc |minkowskiInner p' p'|⁻¹ * ‖p'‖
        ≤ (2 / K ^ 2) * (2 * K) := by gcongr
      _ = 4 / K := by field_simp [hKpos.ne']; norm_num
  have hF_d2_pos : ∀ w : ℝ³, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ F) q w w := fun w hw ↦ by
    have hF₀_cd_q : ContDiffAt ℝ 2 F₀ (mobiusInv q) := hF₀_cd.contDiffAt
    have hcomp := TauCeti.fderiv_fderiv_comp_apply hF₀_cd_q hm_cd_q w w
    change fderiv ℝ (fderiv ℝ F) q w w = _ at hcomp
    rw [hcomp, hqp', hF₀_d2, (hF₀_deriv p').fderiv]
    let dm : ℝ³ := fderiv ℝ mobiusInv q w
    have hdm_eq : dm = (minkowskiInner q q)⁻¹ • lorentzRefl q w := by
      dsimp only [dm]
      rw [(hasFDerivAt_mobiusInv hqLC).fderiv, smul_apply]
    have hdm_lower : (K ^ 2 / 34) * ‖w‖ ≤ ‖dm‖ := by
      rw [hdm_eq, norm_smul, Real.norm_eq_abs, abs_inv]
      have hl := norm_lorentzRefl_lower hqLC hratio_C w
      have h17 : ‖w‖ ≤ 17 * ‖lorentzRefl q w‖ := by
        calc ‖w‖ ≤ (1 + 2 * 8) * ‖lorentzRefl q w‖ := hl
          _ = 17 * ‖lorentzRefl q w‖ := by norm_num
      have hinv_eq : |minkowskiInner q q|⁻¹ = |minkowskiInner p' p'| := by
        rw [hQ_q_abs, inv_inv]
      rw [hinv_eq]
      calc (K ^ 2 / 34) * ‖w‖ = (K ^ 2 / 2) * (‖w‖ / 17) := by ring
        _ ≤ |minkowskiInner p' p'| * ‖lorentzRefl q w‖ := by
            gcongr; linarith
    have h2dm_sq : (K ^ 4 / 578) * ‖w‖ ^ 2 ≤ 2 * ‖dm‖ ^ 2 := by
      have hsq : ((K ^ 2 / 34) * ‖w‖) ^ 2 ≤ ‖dm‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdm_lower 2
      have heq : 2 * ((K ^ 2 / 34) * ‖w‖) ^ 2 = (K ^ 4 / 578) * ‖w‖ ^ 2 := by ring
      linarith
    have hq_den : ‖q‖ / minkowskiInner q q ^ 2 ≤ 64 * K ^ 3 := by
      have hq_sq_inv : (minkowskiInner q q ^ 2)⁻¹ = minkowskiInner p' p' ^ 2 := by
        rw [hQ_q_val, inv_pow, inv_inv]
      have hQ_sq_le : minkowskiInner p' p' ^ 2 ≤ 16 * K ^ 4 := by
        have h1 : |minkowskiInner p' p'| ≤ ‖p'‖ ^ 2 := abs_minkowskiInner_self_le_norm_sq p'
        have h2 : |minkowskiInner p' p'| ≤ 4 * K ^ 2 := by
          nlinarith [norm_nonneg p', hp'_le]
        have h3 : |minkowskiInner p' p'| ^ 2 ≤ (4 * K ^ 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h2 2
        rw [sq_abs] at h3
        linarith
      rw [div_eq_mul_inv, hq_sq_inv]
      calc ‖q‖ * minkowskiInner p' p' ^ 2
          ≤ (4 / K) * (16 * K ^ 4) := by gcongr
        _ = 64 * K ^ 3 := by
            have hKpos : K ≠ 0 := by linarith
            field_simp [hKpos]
            ring
    have hsec_bound :
        |((2 : ℝ) • innerSL ℝ (p' - c)) (fderiv ℝ (fderiv ℝ mobiusInv) q w w)| ≤
          (8960 * R * K ^ 3) * ‖w‖ ^ 2 := by
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      have hcs : |2 * ⟪p' - c, fderiv ℝ (fderiv ℝ mobiusInv) q w w⟫_ℝ| ≤
          2 * ‖p' - c‖ * ‖fderiv ℝ (fderiv ℝ mobiusInv) q w w‖ := by
        rw [abs_mul, abs_two, mul_assoc]
        gcongr
        exact abs_real_inner_le_norm _ _
      have hpc_norm : ‖p' - c‖ = R := by
        rw [← norm_neg (p' - c), neg_sub]
      have hmob := fderiv_fderiv_mobiusInv_norm_le hqLC hratio_C w
      have h1 : ‖fderiv ℝ (fderiv ℝ mobiusInv) q w w‖ ≤ (70 * (64 * K ^ 3)) * ‖w‖ ^ 2 := by
        have h70 : (6 + 8 * 8 : ℝ) = 70 := by norm_num
        rw [h70] at hmob
        have : 70 * (‖q‖ / minkowskiInner q q ^ 2) ≤ 70 * (64 * K ^ 3) := by gcongr
        exact hmob.trans (mul_le_mul_of_nonneg_right this (sq_nonneg ‖w‖))
      rw [hpc_norm] at hcs
      calc |2 * ⟪p' - c, fderiv ℝ (fderiv ℝ mobiusInv) q w w⟫_ℝ|
          ≤ 2 * R * ‖fderiv ℝ (fderiv ℝ mobiusInv) q w w‖ := hcs
        _ ≤ 2 * R * ((70 * (64 * K ^ 3)) * ‖w‖ ^ 2) := by gcongr
        _ = (8960 * R * K ^ 3) * ‖w‖ ^ 2 := by ring
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw)
    have hK_strict : 8960 * R * K ^ 3 < K ^ 4 / 578 := by
      have hK3_pos : 0 < K ^ 3 := by positivity
      have h1 : 8960 * R < K / 578 := by linarith
      calc 8960 * R * K ^ 3 < (K / 578) * K ^ 3 := by gcongr
        _ = K ^ 4 / 578 := by ring
    have hlow := (abs_le.mp hsec_bound).1
    nlinarith
  let f : ℝ³ →L[ℝ] ℝ := fderiv ℝ F q
  let nF : ℝ³ := (InnerProductSpace.toDual ℝ ℝ³).symm f
  have hf_eq : ∀ u : ℝ³, f u = ⟪nF, u⟫_ℝ := fun u ↦ by
    dsimp only [nF]
    rw [InnerProductSpace.toDual_symm_apply]
  have hf_comp_eq : f = ((2 : ℝ) • innerSL ℝ (p' - c)).comp (fderiv ℝ mobiusInv q) := by
    have hm_diff := hm_cd_q.differentiableAt (by norm_num)
    have hd := (hF₀_deriv (mobiusInv q)).comp q hm_diff.hasFDerivAt
    have hfeq := hd.fderiv
    change fderiv ℝ F q = ((2 : ℝ) • innerSL ℝ (mobiusInv q - c)).comp (fderiv ℝ mobiusInv q)
      at hfeq
    rwa [hqp'] at hfeq
  have hcomp_zero : ∀ z : ℝ², f (fderiv ℝ ψ 0 z) = 0 := fun z ↦ by
    have hmax_deriv : fderiv ℝ (F ∘ ψ) 0 = 0 := hF_max.fderiv_eq_zero
    have hd_comp : HasFDerivAt (F ∘ ψ) ((fderiv ℝ F (ψ 0)).comp (fderiv ℝ ψ 0)) 0 :=
      (hψ0.symm ▸ hF_cd.differentiableAt (by norm_num)).hasFDerivAt.comp 0
        (hψ_cd0.differentiableAt (by norm_num)).hasFDerivAt
    have hd_eq : fderiv ℝ F (ψ 0) = f := by rw [hψ0]
    rw [hd_eq] at hd_comp
    have heq := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L z) (hd_comp.fderiv.symm.trans hmax_deriv)
    simpa [f] using heq
  have hnF_orth : nF ∈ (fderiv ℝ ψ 0).rangeᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨z, rfl⟩
    rw [real_inner_comm, ← hf_eq]
    exact hcomp_zero z
  have hnF_ne : nF ≠ 0 := fun h0 ↦ by
    have hf0 : f = 0 := by
      ext u
      rw [hf_eq, h0, inner_zero_left, zero_apply]
    have hval := congrArg (fun L : ℝ³ →L[ℝ] ℝ ↦ L (lorentzRefl q (p' - c)))
      (hf0.symm.trans hf_comp_eq)
    simp only [zero_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul] at hval
    have hdm : fderiv ℝ mobiusInv q (lorentzRefl q (p' - c)) =
        (minkowskiInner q q)⁻¹ • (p' - c) := by
      rw [(hasFDerivAt_mobiusInv hqLC).fderiv, smul_apply, lorentzRefl_lorentzRefl hqLC]
    rw [hdm, real_inner_smul_right, real_inner_self_eq_norm_sq] at hval
    have hq_inv_ne : (minkowskiInner q q)⁻¹ ≠ 0 := inv_ne_zero hqLC
    have hpc_sq : 0 < ‖p' - c‖ ^ 2 := by
      have hpcR : ‖p' - c‖ = R := by rw [← norm_neg (p' - c), neg_sub]
      rw [hpcR]; positivity
    have hval' : (2 * (minkowskiInner q q)⁻¹) * ‖p' - c‖ ^ 2 = 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hq_inv_ne) hpc_sq.ne' hval'
  let νq : ℝ³ := -(‖nF‖⁻¹ • nF)
  have hνq_norm : ‖νq‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg nF)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hnF_ne)]
  have hνq_orth : νq ∈ (fderiv ℝ ψ 0).rangeᗮ :=
    (fderiv ℝ ψ 0).rangeᗮ.neg_mem ((fderiv ℝ ψ 0).rangeᗮ.smul_mem _ hnF_orth)
  have hhess_pos : ∀ z : ℝ², z ≠ 0 →
      0 < TauCeti.hessianQuadraticForm (fun u ↦ ⟪ψ u - q, νq⟫_ℝ) 0 z := fun z hz ↦ by
    have hψ_inj : Function.Injective (fderiv ℝ ψ 0) :=
      (injective_fderiv_iff_normalCross_ne_zero ψ 0).mpr hψ_nc0
    have hdz_ne : fderiv ℝ ψ 0 z ≠ 0 := fun h0 ↦ hz (hψ_inj (h0.trans (map_zero _).symm))
    have hF_d2_z : 0 < fderiv ℝ (fderiv ℝ F) q (fderiv ℝ ψ 0 z) (fderiv ℝ ψ 0 z) :=
      hF_d2_pos (fderiv ℝ ψ 0 z) hdz_ne
    have hcomp_hess := TauCeti.fderiv_fderiv_comp_apply (hψ0.symm ▸ hF_cd) hψ_cd0 z z
    have hle_z : fderiv ℝ (fderiv ℝ F) q (fderiv ℝ ψ 0 z) (fderiv ℝ ψ 0 z) +
        f (fderiv ℝ (fderiv ℝ ψ) 0 z z) ≤ 0 := by
      have h0 := hHess_le z
      rw [TauCeti.hessianQuadraticForm_apply, hcomp_hess, hψ0] at h0
      exact h0
    have hf_neg : f (fderiv ℝ (fderiv ℝ ψ) 0 z z) < 0 := by linarith
    let ℓ : ℝ³ →L[ℝ] ℝ := innerSL ℝ νq
    have hfun : (fun u ↦ ⟪ψ u - q, νq⟫_ℝ) = fun u ↦ ℓ (ψ u) - ⟪q, νq⟫_ℝ := by
      ext u; simp [ℓ, inner_sub_left, real_inner_comm]
    have hf_sub : fderiv ℝ (fun u ↦ ℓ (ψ u) - ⟪q, νq⟫_ℝ) = fderiv ℝ (ℓ ∘ ψ) := by
      ext u w; rw [fderiv_sub_const]; rfl
    rw [hfun, TauCeti.hessianQuadraticForm_apply, hf_sub, ← TauCeti.hessianQuadraticForm_apply,
      ℓ.hessianQuadraticForm_comp_left_apply hψ_cd0 z]
    dsimp only [ℓ, νq]
    rw [innerSL_apply_apply, inner_neg_left, real_inner_smul_left, ← hf_eq]
    have hnF_pos : 0 < ‖nF‖ := norm_pos_iff.mpr hnF_ne
    have hneg_pos : 0 < -(‖nF‖⁻¹ * f (fderiv ℝ (fderiv ℝ ψ) 0 z z)) := by
      have hmul : ‖nF‖⁻¹ * f (fderiv ℝ (fderiv ℝ ψ) 0 z z) < 0 :=
        mul_neg_of_pos_of_neg (inv_pos.mpr hnF_pos) hf_neg
      linarith
    simpa [neg_mul] using hneg_pos
  have hQ_pd : (TauCeti.hessianQuadraticForm (fun u ↦ ⟪ψ u - q, νq⟫_ℝ) 0).PosDef := by
    rw [QuadraticMap.posDef_iff_nonneg]
    refine ⟨fun z ↦ ?_, fun z hz ↦ ?_⟩
    · by_cases hz0 : z = 0
      · simp [hz0]
      · exact (hhess_pos z hz0).le
    · by_contra hz0
      have hpos := hhess_pos z hz0
      linarith
  have hmorse : TauCeti.morseIndex (fun u ↦ ⟪ψ u - q, νq⟫_ℝ) 0 = 0 :=
    TauCeti.morseIndex_eq_zero_of_posDef hQ_pd
  have hnd : TauCeti.IsNondegenerateCriticalPoint (fun u ↦ ⟪ψ u - q, νq⟫_ℝ) 0 := by
    rw [TauCeti.isNondegenerateCriticalPoint_iff_hessianQuadraticForm_nondegenerate]
    refine ⟨(hψ_cd0.sub contDiffAt_const).inner ℝ contDiffAt_const, ?_,
      hQ_pd.anisotropic.nondegenerate⟩
    let ℓ : ℝ³ →L[ℝ] ℝ := innerSL ℝ νq
    have hfun : (fun u ↦ ⟪ψ u - q, νq⟫_ℝ) = fun u ↦ ℓ (ψ u) - ⟪q, νq⟫_ℝ := by
      ext u; simp [ℓ, inner_sub_left, real_inner_comm]
    have hd : HasFDerivAt (fun u ↦ ⟪ψ u - q, νq⟫_ℝ) (ℓ.comp (fderiv ℝ ψ 0)) 0 := by
      rw [hfun]
      exact (ℓ.hasFDerivAt.comp 0 (hψ_cd0.differentiableAt (by norm_num)).hasFDerivAt).sub_const _
    rw [hd.fderiv]
    ext v
    simp only [ContinuousLinearMap.comp_apply, zero_apply, ℓ, innerSL_apply_apply]
    rw [Submodule.mem_orthogonal] at hνq_orth
    rw [real_inner_comm]
    exact hνq_orth (fderiv ℝ ψ 0 v) ⟨v, rfl⟩
  exact (hasA1PlusContactAt_iff_morseIndex_of_unitNormal le_rfl hSinv2 hψ_cd0 hψ0 hψ_nc0
    hψS hνq_orth hνq_norm).mpr ⟨hnd, Or.inl hmorse⟩

/-- **Theorem `\ref{teo:inv_ov}`**: For every ovaloid `S ⊆ ℝ³`, there exists a translation `v : ℝ³`
such that the Möbius inversion `mobiusInvSet ((· + v) '' S)` is also an ovaloid. -/
theorem exists_translation_isOvaloid_mobiusInvSet {S : Set ℝ³} (hS : IsOvaloid S) :
    ∃ v : ℝ³, IsOvaloid (mobiusInvSet ((· + v) '' S)) := by
  obtain ⟨R, hR_pos, hR⟩ := exists_uniform_containingSphere_of_isOvaloid hS
  obtain ⟨p₀, hp₀S, hp₀_max⟩ :=
    hS.isCompact.exists_isMaxOn hS.nonempty continuous_norm.continuousOn
  let M : ℝ := ‖p₀‖
  have hM_nn : 0 ≤ M := norm_nonneg p₀
  have hS_norm : ∀ x ∈ S, ‖x‖ ≤ M := fun x hx ↦ hp₀_max hx
  have hS_coord : ∀ x ∈ S, ∀ i : Fin 3, |x i| ≤ M := fun x hx i ↦ by
    have hle := (PiLp.norm_apply_le x i).trans (hS_norm x hx)
    simpa [Real.norm_eq_abs] using hle
  let K : ℝ := 12000000 * (M + R + 1)
  have hK_ge : 12000000 ≤ K := by nlinarith
  have hK_pos : 0 < K := by linarith
  let v : ℝ³ := !₂[0, 0, K + M]
  let S' : Set ℝ³ := (· + v) '' S
  have hS'_ov : IsOvaloid S' := isOvaloid_translate hS v
  have hdisj : Disjoint S' lightCone := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hpS, rfl⟩ hpLC
    have hp0 : |p 0| ≤ M := hS_coord p hpS 0
    have hp1 : |p 1| ≤ M := hS_coord p hpS 1
    have hp2 : |p 2| ≤ M := hS_coord p hpS 2
    have h0_sq : (p + v) 0 ^ 2 ≤ M ^ 2 := by
      have h : |(p + v) 0| ≤ M := by simpa [v] using hp0
      rw [← sq_abs ((p + v) 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have h1_sq : (p + v) 1 ^ 2 ≤ M ^ 2 := by
      have h : |(p + v) 1| ≤ M := by simpa [v] using hp1
      rw [← sq_abs ((p + v) 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have h2_ge : K ≤ (p + v) 2 := by
      have := (abs_le.mp hp2).1
      have : (p + v) 2 = p 2 + (K + M) := by simp [v]
      linarith
    have h2_sq : K ^ 2 ≤ (p + v) 2 ^ 2 := by nlinarith
    have hM_le : 1000 * M ≤ K := by dsimp [K]; nlinarith
    have hmink : minkowskiInner (p + v) (p + v) < 0 := by
      rw [minkowskiInner_apply]
      nlinarith
    exact hmink.ne hpLC
  have hclosed_inv : IsClosedSurface (mobiusInvSet S') :=
    isClosedSurface_mobiusInvSet hS'_ov.isClosedSurface hdisj
  have himg_inv : mobiusInvSet S' = mobiusInv '' S' := by
    rw [mobiusInvSet_eq_image_of_isCompact hS'_ov.isCompact, hdisj.sdiff_eq_left]
  refine ⟨v, hclosed_inv, fun q hq ↦ ?_⟩
  rw [himg_inv] at hq
  obtain ⟨p', hp'S', rfl⟩ := hq
  obtain ⟨p, hpS, rfl⟩ := hp'S'
  let ν : ℝ³ := (inwardNormal S hS ⟨p, hpS⟩ : ℝ³)
  have hν_norm : ‖ν‖ = 1 := norm_inwardNormal hS ⟨p, hpS⟩
  let c₀ : ℝ³ := p + R • ν
  let c : ℝ³ := c₀ + v
  have hc_sub : c - (p + v) = R • ν := by
    dsimp only [c, c₀]
    abel
  have hR_norm : ‖c - (p + v)‖ = R := by
    rw [hc_sub, norm_smul, Real.norm_of_nonneg hR_pos.le, hν_norm, mul_one]
  have hR_bound : ∀ x' ∈ S', dist x' c ≤ ‖c - (p + v)‖ := fun x' hx' ↦ by
    rw [hR_norm]
    obtain ⟨x, hxS, rfl⟩ := hx'
    rw [show dist (x + v) (c₀ + v) = dist x c₀ by simp [dist_eq_norm]]
    by_cases hxp : x = p
    · subst hxp
      have heq : dist x (x + R • ν) = R := by
        rw [dist_eq_norm, show x - (x + R • ν) = -(R • ν) by abel, norm_neg, norm_smul,
          Real.norm_of_nonneg hR_pos.le, hν_norm, mul_one]
      exact heq.le
    · exact (hR p hpS x hxS hxp).le
  have hp0 : |p 0| ≤ M := hS_coord p hpS 0
  have hp1 : |p 1| ≤ M := hS_coord p hpS 1
  have hp2 : |p 2| ≤ M := hS_coord p hpS 2
  have hQp'_ge : K ^ 2 / 2 ≤ |minkowskiInner (p + v) (p + v)| := by
    have h0_sq : (p + v) 0 ^ 2 ≤ M ^ 2 := by
      have h : |(p + v) 0| ≤ M := by simpa [v] using hp0
      rw [← sq_abs ((p + v) 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have h1_sq : (p + v) 1 ^ 2 ≤ M ^ 2 := by
      have h : |(p + v) 1| ≤ M := by simpa [v] using hp1
      rw [← sq_abs ((p + v) 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have h2_ge : K ≤ (p + v) 2 := by
      have := (abs_le.mp hp2).1
      have : (p + v) 2 = p 2 + (K + M) := by simp [v]
      linarith
    have h2_sq : K ^ 2 ≤ (p + v) 2 ^ 2 := by nlinarith
    have hM_le : 1000 * M ≤ K := by dsimp [K]; nlinarith
    have hmink_le : minkowskiInner (p + v) (p + v) ≤ -(K ^ 2 / 2) := by
      rw [minkowskiInner_apply]
      nlinarith
    exact (le_neg.mpr hmink_le).trans (neg_le_abs _)
  have hp'_le : ‖p + v‖ ≤ 2 * K := by
    have hv_norm : ‖v‖ = K + M := by
      have hsq : ‖v‖ ^ 2 = (K + M) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
        simp [v]
      have hKM : 0 ≤ K + M := by linarith
      nlinarith [norm_nonneg v, hsq]
    have htri : ‖p + v‖ ≤ ‖p‖ + ‖v‖ := norm_add_le p v
    have hp_le : ‖p‖ ≤ M := hS_norm p hpS
    dsimp [K] at *
    linarith
  have hRK_le : 6000000 * ‖c - (p + v)‖ ≤ K := by
    rw [hR_norm]
    dsimp [K]
    nlinarith
  exact hasA1PlusContactAt_mobiusInv_of_tangentSphere hS'_ov.isClosedSurface hdisj hclosed_inv
    ⟨p, hpS, rfl⟩ (hR_norm.symm ▸ hR_pos) hR_bound
    ⟨K, by linarith, hQp'_ge, hp'_le, hRK_le⟩

/-- **Concrete example (`\ref{fig:convex}`)**: Translating the Euclidean sphere
`euclidSphere (2, 0, 0) 1` (whose un-translated Möbius inversion has parabolic points, as
shown by `invSphereExPoint_mem_parabolicSet`) by `(2, 0, 0)` moves it to `euclidSphere (4, 0, 0) 1`,
whose Möbius inversion is an ovaloid. -/
theorem isOvaloid_invertedSphere_example :
    IsOvaloid (mobiusInvSet ((· + (!₂[2, 0, 0] : ℝ³)) '' euclidSphere (!₂[2, 0, 0] : ℝ³) 1)) := by
  have himg : (· + (!₂[2, 0, 0] : ℝ³)) '' euclidSphere (!₂[2, 0, 0] : ℝ³) 1 =
      euclidSphere (!₂[4, 0, 0] : ℝ³) 1 := by
    ext q
    simp only [Set.mem_image, mem_euclidSphere_iff, dist_eq_norm]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have heq : p + !₂[2, 0, 0] - !₂[4, 0, 0] = p - !₂[2, 0, 0] := by
        ext i; fin_cases i <;> simp; ring
      rwa [heq]
    · intro hq
      refine ⟨q - !₂[2, 0, 0], ?_, sub_add_cancel q _⟩
      have heq : q - !₂[2, 0, 0] - !₂[2, 0, 0] = q - !₂[4, 0, 0] := by
        ext i; fin_cases i <;> simp; ring
      rwa [heq]
  rw [himg, ← invertedSphere_def, isOvaloid_invertedSphere_iff !₂[4, 0, 0] one_pos]
  left
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 : Real.sqrt ((0 : ℝ) ^ 2 + 1 ^ 2) = 1 := by norm_num
  have h4 : Real.sqrt ((4 : ℝ) ^ 2 + 0 ^ 2) = 4 := by
    rw [show (4 : ℝ) ^ 2 + 0 ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- **Closedness of the Figure `\ref{fig:inv_esfera}` surface** (`M_bius_Inversion.tex:482`):
the inverted sphere `S_M((2, 0, 0), 1)` is a closed surface. -/
theorem isClosedSurface_invertedSphere_example :
    IsClosedSurface (invertedSphere (!₂[2, 0, 0] : ℝ³) 1) := by
  rw [invertedSphere_def]
  apply isClosedSurface_mobiusInvSet (isClosedSurface_euclidSphere _ one_pos)
  rw [disjoint_euclidSphere_lightCone_iff _ one_pos]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h2 : Real.sqrt ((2 : ℝ) ^ 2 + 0 ^ 2) = 2 := by
    rw [show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2]
  norm_num

/-- **Non-ovaloid witness (`M_bius_Inversion.tex:584`)**: before translation, the closed inverted
sphere `S_M((2, 0, 0), 1)` is not an ovaloid. -/
theorem not_isOvaloid_invertedSphere_example :
    ¬ IsOvaloid (invertedSphere (!₂[2, 0, 0] : ℝ³) 1) := by
  intro hov
  have hemp := (isOvaloid_iff_parabolicSet_eq_empty isClosedSurface_invertedSphere_example).mp hov
  exact Set.not_nonempty_iff_eq_empty.mpr hemp euclidSphere_not_preserve_parabolicSet.2

end OvaloidInversion

end Papers.arxiv_2211_10323
