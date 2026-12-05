module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Misha Bialy, "Effective rigidity away from the boundary for centrally-symmetric billiards",
arXiv:2209.12743, https://arxiv.org/abs/2209.12743 (published in Ergodic Theory and Dynamical
Systems, https://doi.org/10.1017/etds.2023.70). Original paper copyright (c) 2022 Misha Bialy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2209_12743.ArclengthJacobiDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Second Variation of Chord-Length Action and Discrete Picone Theorem

This module establishes the discrete $L$-Jacobi equation for tangent orbits, the second-variation
characterization of locally maximizing orbits $\mathcal{M}_L$ in arclength coordinates, and the
discrete Picone negativity theorem for positive $L$-Jacobi fields in Misha Bialy's paper
*Effective rigidity away from the boundary for centrally-symmetric billiards* (`arXiv:2209.12743`).

## Main declarations

- `Papers.arxiv_2209_12743.isChordJacobiField_of_tangentOrbit`: every $DT$-invariant tangent
  orbit induces an $L$-Jacobi field $w_n = ds(z_n)(V_n)$.
- `Papers.arxiv_2209_12743.chordJacobiQuadForm_nonpos_of_isLocallyMaxOrbitL`,
  `Papers.arxiv_2209_12743.chordJacobiQuadForm_neg_of_forall_nonpos`,
  `Papers.arxiv_2209_12743.isLocallyMaxOrbitL_of_forall_chordJacobiQuadForm_neg`: second-variation
  characterization of local maximality for $\mathcal{L}\{s_n\}$.
- `Papers.arxiv_2209_12743.chordJacobiQuadForm_neg_of_pos_chordJacobiField`: discrete Picone
  theorem showing that a strictly positive $L$-Jacobi field forces strict negative definiteness of
  every finite-segment $L$-Jacobi quadratic form.
-/

public section

namespace Papers.arxiv_2209_12743

open Filter Function Set Topology
open scoped ContDiff

/-! ### Part 1: Partial Derivatives of `chordLengthGenFunc` on the Open Strip -/

private def chordStrip (γ : Geometry.SupportConvexCurve) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.2 - p.1 ∈ Ioo 0 γ.perimeter}

private lemma isOpen_chordStrip (γ : Geometry.SupportConvexCurve) : IsOpen (chordStrip γ) :=
  isOpen_Ioo.preimage (continuous_snd.sub continuous_fst)

private noncomputable def chordL1 (γ : Geometry.SupportConvexCurve) (a b : ℝ) : ℝ :=
  deriv (fun t ↦ chordLengthGenFunc γ t b) a

private noncomputable def chordL2 (γ : Geometry.SupportConvexCurve) (a b : ℝ) : ℝ :=
  deriv (fun t ↦ chordLengthGenFunc γ a t) b

private noncomputable def chordL11Fun (γ : Geometry.SupportConvexCurve) (a b : ℝ) : ℝ :=
  deriv (fun t ↦ chordL1 γ t b) a

private noncomputable def chordL12Fun (γ : Geometry.SupportConvexCurve) (a b : ℝ) : ℝ :=
  deriv (fun t ↦ chordL1 γ a t) b

private noncomputable def chordL21Fun (γ : Geometry.SupportConvexCurve) (a b : ℝ) : ℝ :=
  deriv (fun t ↦ chordL2 γ t b) a

private noncomputable def chordL22Fun (γ : Geometry.SupportConvexCurve) (a b : ℝ) : ℝ :=
  deriv (fun t ↦ chordL2 γ a t) b

private lemma contDiffAt_chordLengthGenFunc (γ : Geometry.SupportConvexCurve) {p : ℝ × ℝ}
    (hp : p ∈ chordStrip γ) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ chordLengthGenFunc γ q.1 q.2) p :=
  (contDiffOn_chordLengthGenFunc γ p hp).contDiffAt ((isOpen_chordStrip γ).mem_nhds hp)

private lemma chordL1_eq_fderiv (γ : Geometry.SupportConvexCurve) {p : ℝ × ℝ}
    (hp : p ∈ chordStrip γ) :
    chordL1 γ p.1 p.2 = fderiv ℝ (fun q : ℝ × ℝ ↦ chordLengthGenFunc γ q.1 q.2) p (1, 0) := by
  have hL := ((contDiffAt_chordLengthGenFunc γ hp).differentiableAt (by decide)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ (t, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hL.comp_hasDerivAt p.1 hline).deriv

private lemma chordL2_eq_fderiv (γ : Geometry.SupportConvexCurve) {p : ℝ × ℝ}
    (hp : p ∈ chordStrip γ) :
    chordL2 γ p.1 p.2 = fderiv ℝ (fun q : ℝ × ℝ ↦ chordLengthGenFunc γ q.1 q.2) p (0, 1) := by
  have hL := ((contDiffAt_chordLengthGenFunc γ hp).differentiableAt (by decide)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ (p.1, t)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hL.comp_hasDerivAt p.2 hline).deriv

private lemma contDiffAt_chordL1 (γ : Geometry.SupportConvexCurve) {p : ℝ × ℝ}
    (hp : p ∈ chordStrip γ) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ chordL1 γ q.1 q.2) p := by
  have hcd := (contDiffAt_chordLengthGenFunc γ hp).fderiv_right (m := 1) (by norm_num)
  have hev : (fun q : ℝ × ℝ ↦ chordL1 γ q.1 q.2) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ chordLengthGenFunc γ r.1 r.2) q (1, 0) := by
    filter_upwards [(isOpen_chordStrip γ).mem_nhds hp] with q hq
    exact chordL1_eq_fderiv γ hq
  exact (hcd.clm_apply contDiffAt_const).congr_of_eventuallyEq hev

private lemma contDiffAt_chordL2 (γ : Geometry.SupportConvexCurve) {p : ℝ × ℝ}
    (hp : p ∈ chordStrip γ) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ chordL2 γ q.1 q.2) p := by
  have hcd := (contDiffAt_chordLengthGenFunc γ hp).fderiv_right (m := 1) (by norm_num)
  have hev : (fun q : ℝ × ℝ ↦ chordL2 γ q.1 q.2) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ chordLengthGenFunc γ r.1 r.2) q (0, 1) := by
    filter_upwards [(isOpen_chordStrip γ).mem_nhds hp] with q hq
    exact chordL2_eq_fderiv γ hq
  exact (hcd.clm_apply contDiffAt_const).congr_of_eventuallyEq hev

private lemma chordL11Fun_eq_fderiv (γ : Geometry.SupportConvexCurve) {p : ℝ × ℝ}
    (hp : p ∈ chordStrip γ) :
    chordL11Fun γ p.1 p.2 = fderiv ℝ (fun q : ℝ × ℝ ↦ chordL1 γ q.1 q.2) p (1, 0) := by
  have hd := ((contDiffAt_chordL1 γ hp).differentiableAt one_ne_zero).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ (t, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hd.comp_hasDerivAt p.1 hline).deriv

private lemma chordL12Fun_eq_fderiv (γ : Geometry.SupportConvexCurve) {p : ℝ × ℝ}
    (hp : p ∈ chordStrip γ) :
    chordL12Fun γ p.1 p.2 = fderiv ℝ (fun q : ℝ × ℝ ↦ chordL1 γ q.1 q.2) p (0, 1) := by
  have hd := ((contDiffAt_chordL1 γ hp).differentiableAt one_ne_zero).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ (p.1, t)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hd.comp_hasDerivAt p.2 hline).deriv

private lemma chordL21Fun_eq_fderiv (γ : Geometry.SupportConvexCurve) {p : ℝ × ℝ}
    (hp : p ∈ chordStrip γ) :
    chordL21Fun γ p.1 p.2 = fderiv ℝ (fun q : ℝ × ℝ ↦ chordL2 γ q.1 q.2) p (1, 0) := by
  have hd := ((contDiffAt_chordL2 γ hp).differentiableAt one_ne_zero).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ (t, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hd.comp_hasDerivAt p.1 hline).deriv

private lemma chordL22Fun_eq_fderiv (γ : Geometry.SupportConvexCurve) {p : ℝ × ℝ}
    (hp : p ∈ chordStrip γ) :
    chordL22Fun γ p.1 p.2 = fderiv ℝ (fun q : ℝ × ℝ ↦ chordL2 γ q.1 q.2) p (0, 1) := by
  have hd := ((contDiffAt_chordL2 γ hp).differentiableAt one_ne_zero).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ (p.1, t)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hd.comp_hasDerivAt p.2 hline).deriv

private lemma chordL21Fun_eq_chordL12Fun (γ : Geometry.SupportConvexCurve) {p : ℝ × ℝ}
    (hp : p ∈ chordStrip γ) :
    chordL21Fun γ p.1 p.2 = chordL12Fun γ p.1 p.2 := by
  have hL := contDiffAt_chordLengthGenFunc γ hp
  have hsymm := hL.isSymmSndFDerivAt (by norm_num)
  have hdL1 := (hL.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev1 : (fun q : ℝ × ℝ ↦ chordL1 γ q.1 q.2) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ chordLengthGenFunc γ r.1 r.2) q (1, 0) := by
    filter_upwards [(isOpen_chordStrip γ).mem_nhds hp] with q hq
    exact chordL1_eq_fderiv γ hq
  have hev2 : (fun q : ℝ × ℝ ↦ chordL2 γ q.1 q.2) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ chordLengthGenFunc γ r.1 r.2) q (0, 1) := by
    filter_upwards [(isOpen_chordStrip γ).mem_nhds hp] with q hq
    exact chordL2_eq_fderiv γ hq
  rw [chordL21Fun_eq_fderiv γ hp, chordL12Fun_eq_fderiv γ hp,
    Filter.EventuallyEq.fderiv_eq hev2, Filter.EventuallyEq.fderiv_eq hev1]
  have hf1 : fderiv ℝ
      (fun q : ℝ × ℝ ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ chordLengthGenFunc γ r.1 r.2) q (0, 1)) p
      (1, 0) =
      fderiv ℝ (fderiv ℝ (fun r : ℝ × ℝ ↦ chordLengthGenFunc γ r.1 r.2)) p (1, 0) (0, 1) := by
    simpa using DFunLike.congr_fun
      (hdL1.hasFDerivAt.clm_apply (hasFDerivAt_const (0, 1) p)).fderiv (1, 0)
  have hf2 : fderiv ℝ
      (fun q : ℝ × ℝ ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ chordLengthGenFunc γ r.1 r.2) q (1, 0)) p
      (0, 1) =
      fderiv ℝ (fderiv ℝ (fun r : ℝ × ℝ ↦ chordLengthGenFunc γ r.1 r.2)) p (0, 1) (1, 0) := by
    simpa using DFunLike.congr_fun
      (hdL1.hasFDerivAt.clm_apply (hasFDerivAt_const (1, 0) p)).fderiv (0, 1)
  rw [hf1, hf2]
  exact hsymm (1, 0) (0, 1)

private lemma continuousAt_chordL11Fun (γ : Geometry.SupportConvexCurve) {p : ℝ × ℝ}
    (hp : p ∈ chordStrip γ) :
    ContinuousAt (fun q : ℝ × ℝ ↦ chordL11Fun γ q.1 q.2) p := by
  have hc := ((contDiffAt_chordL1 γ hp).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
    (continuousAt_const (y := (1, 0)))
  refine hc.congr ?_
  filter_upwards [(isOpen_chordStrip γ).mem_nhds hp] with q hq
  exact (chordL11Fun_eq_fderiv γ hq).symm

private lemma continuousAt_chordL12Fun (γ : Geometry.SupportConvexCurve) {p : ℝ × ℝ}
    (hp : p ∈ chordStrip γ) :
    ContinuousAt (fun q : ℝ × ℝ ↦ chordL12Fun γ q.1 q.2) p := by
  have hc := ((contDiffAt_chordL1 γ hp).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
    (continuousAt_const (y := (0, 1)))
  refine hc.congr ?_
  filter_upwards [(isOpen_chordStrip γ).mem_nhds hp] with q hq
  exact (chordL12Fun_eq_fderiv γ hq).symm

private lemma continuousAt_chordL22Fun (γ : Geometry.SupportConvexCurve) {p : ℝ × ℝ}
    (hp : p ∈ chordStrip γ) :
    ContinuousAt (fun q : ℝ × ℝ ↦ chordL22Fun γ q.1 q.2) p := by
  have hc := ((contDiffAt_chordL2 γ hp).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
    (continuousAt_const (y := (0, 1)))
  refine hc.congr ?_
  filter_upwards [(isOpen_chordStrip γ).mem_nhds hp] with q hq
  exact (chordL22Fun_eq_fderiv γ hq).symm

private lemma fderiv_pair_apply {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (v : ℝ × ℝ) :
    fderiv ℝ F p v = fderiv ℝ F p (1, 0) * v.1 + fderiv ℝ F p (0, 1) * v.2 := by
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm v.1, mul_comm v.2]

private lemma hasDerivAt_chordLengthGenFunc_comp (γ : Geometry.SupportConvexCurve)
    {a b : ℝ → ℝ} {da db t₀ : ℝ}
    (ha : HasDerivAt a da t₀) (hb : HasDerivAt b db t₀)
    (hp : (a t₀, b t₀) ∈ chordStrip γ) :
    HasDerivAt (fun t ↦ chordLengthGenFunc γ (a t) (b t))
      (chordL1 γ (a t₀) (b t₀) * da + chordL2 γ (a t₀) (b t₀) * db) t₀ := by
  have hdiff := (contDiffAt_chordLengthGenFunc γ hp).differentiableAt (by decide)
  refine (hdiff.hasFDerivAt.comp t₀ (ha.prodMk hb)).hasDerivAt.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [fderiv_pair_apply, chordL1_eq_fderiv γ hp, chordL2_eq_fderiv γ hp]

private lemma hasDerivAt_chordL1_comp (γ : Geometry.SupportConvexCurve)
    {a b : ℝ → ℝ} {da db t₀ : ℝ}
    (ha : HasDerivAt a da t₀) (hb : HasDerivAt b db t₀)
    (hp : (a t₀, b t₀) ∈ chordStrip γ) :
    HasDerivAt (fun t ↦ chordL1 γ (a t) (b t))
      (chordL11Fun γ (a t₀) (b t₀) * da + chordL12Fun γ (a t₀) (b t₀) * db) t₀ := by
  have hdiff := (contDiffAt_chordL1 γ hp).differentiableAt one_ne_zero
  refine (hdiff.hasFDerivAt.comp t₀ (ha.prodMk hb)).hasDerivAt.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [fderiv_pair_apply, chordL11Fun_eq_fderiv γ hp, chordL12Fun_eq_fderiv γ hp]

private lemma hasDerivAt_chordL2_comp (γ : Geometry.SupportConvexCurve)
    {a b : ℝ → ℝ} {da db t₀ : ℝ}
    (ha : HasDerivAt a da t₀) (hb : HasDerivAt b db t₀)
    (hp : (a t₀, b t₀) ∈ chordStrip γ) :
    HasDerivAt (fun t ↦ chordL2 γ (a t) (b t))
      (chordL12Fun γ (a t₀) (b t₀) * da + chordL22Fun γ (a t₀) (b t₀) * db) t₀ := by
  have hdiff := (contDiffAt_chordL2 γ hp).differentiableAt one_ne_zero
  refine (hdiff.hasFDerivAt.comp t₀ (ha.prodMk hb)).hasDerivAt.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [fderiv_pair_apply]
  have h21 := chordL21Fun_eq_fderiv γ hp
  have h22 := chordL22Fun_eq_fderiv γ hp
  have hsymm := chordL21Fun_eq_chordL12Fun γ hp
  dsimp only at h21 h22 hsymm ⊢
  rw [← h21, ← h22, hsymm]

private lemma hasFDerivAt_chordL1_comp (γ : Geometry.SupportConvexCurve)
    {f g : ℝ × ℝ → ℝ} {df dg : ℝ × ℝ →L[ℝ] ℝ} {y₀ : ℝ × ℝ}
    (hf : HasFDerivAt f df y₀) (hg : HasFDerivAt g dg y₀)
    (hp : (f y₀, g y₀) ∈ chordStrip γ) :
    HasFDerivAt (fun y ↦ chordL1 γ (f y) (g y))
      (chordL11Fun γ (f y₀) (g y₀) • df + chordL12Fun γ (f y₀) (g y₀) • dg) y₀ := by
  have hdiff := (contDiffAt_chordL1 γ hp).differentiableAt one_ne_zero
  refine (hdiff.hasFDerivAt.comp y₀ (hf.prodMk hg)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
    smul_apply, smul_eq_mul]
  rw [fderiv_pair_apply, chordL11Fun_eq_fderiv γ hp, chordL12Fun_eq_fderiv γ hp]

private lemma hasFDerivAt_chordL2_comp (γ : Geometry.SupportConvexCurve)
    {f g : ℝ × ℝ → ℝ} {df dg : ℝ × ℝ →L[ℝ] ℝ} {y₀ : ℝ × ℝ}
    (hf : HasFDerivAt f df y₀) (hg : HasFDerivAt g dg y₀)
    (hp : (f y₀, g y₀) ∈ chordStrip γ) :
    HasFDerivAt (fun y ↦ chordL2 γ (f y) (g y))
      (chordL12Fun γ (f y₀) (g y₀) • df + chordL22Fun γ (f y₀) (g y₀) • dg) y₀ := by
  have hdiff := (contDiffAt_chordL2 γ hp).differentiableAt one_ne_zero
  refine (hdiff.hasFDerivAt.comp y₀ (hf.prodMk hg)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
    smul_apply, smul_eq_mul]
  rw [fderiv_pair_apply]
  have h21 := chordL21Fun_eq_fderiv γ hp
  have h22 := chordL22Fun_eq_fderiv γ hp
  have hsymm := chordL21Fun_eq_chordL12Fun γ hp
  dsimp only at h21 h22 hsymm ⊢
  rw [← h21, ← h22, hsymm]

private lemma orbit_arclength_mem_chordStrip (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    (arclengthCoord γ z, arclengthCoord γ (Dynamics.billiardMap γ.h z)) ∈ chordStrip γ := by
  simpa [chordStrip, arclengthCoord_apply] using
    (chord_vec_eq_length_smul_unitTangent γ hz).2.2.1

private lemma chordL1_step (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    chordL1 γ (arclengthCoord γ z) (arclengthCoord γ (Dynamics.billiardMap γ.h z)) =
      -Real.cos (Dynamics.angularOfSymplectic γ.h z).2 :=
  (hasDerivAt_chordLengthGenFunc_fst_step γ hz).deriv

private lemma chordL2_step (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    chordL2 γ (arclengthCoord γ z) (arclengthCoord γ (Dynamics.billiardMap γ.h z)) =
      Real.cos (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).2 :=
  (hasDerivAt_chordLengthGenFunc_snd_step γ hz).deriv

private lemma chordL11Fun_step (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    chordL11Fun γ (arclengthCoord γ z) (arclengthCoord γ (Dynamics.billiardMap γ.h z)) =
      chordL11 γ z :=
  (hasDerivAt_deriv_chordLengthGenFunc_fst_fst_step γ hz).deriv

private lemma chordL12Fun_step (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    chordL12Fun γ (arclengthCoord γ z) (arclengthCoord γ (Dynamics.billiardMap γ.h z)) =
      chordL12 γ z :=
  (hasDerivAt_deriv_chordLengthGenFunc_fst_snd_step γ hz).deriv

private lemma chordL22Fun_step (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    chordL22Fun γ (arclengthCoord γ z) (arclengthCoord γ (Dynamics.billiardMap γ.h z)) =
      chordL22 γ z :=
  (hasDerivAt_deriv_chordLengthGenFunc_snd_snd_step γ hz).deriv

/-! ### Part 2: Discrete `L`-Jacobi Equation for Tangent Orbits -/

/-- Every $DT$-invariant tangent orbit $V_{n+1} = DT(z_n) V_n$ induces a discrete $L$-Jacobi
field $w_n = ds(z_n)(V_n)$ along $z_n = T^n z \in \mathbf{A}$. -/
theorem isChordJacobiField_of_tangentOrbit {γ : Geometry.SupportConvexCurve}
    {z : ℝ × ℝ} (hz : z ∈ Dynamics.billiardPhaseSpace γ.h)
    {V : ℤ → ℝ × ℝ}
    (hV : ∀ n : ℤ, V (n + 1) =
      fderiv ℝ (Dynamics.billiardMap γ.h) (Dynamics.billiardOrbit γ.h z n) (V n)) :
    IsChordJacobiField γ z
      (fun n : ℤ ↦ fderiv ℝ (arclengthCoord γ) (Dynamics.billiardOrbit γ.h z n) (V n)) := by
  intro n
  have hU_open := Dynamics.isOpen_billiardPhaseSpace γ.continuous_h
  set ym1 := Dynamics.billiardOrbit γ.h z (n - 1)
  set y0 := Dynamics.billiardOrbit γ.h z n
  set y1 := Dynamics.billiardOrbit γ.h z (n + 1)
  have hym1 : ym1 ∈ Dynamics.billiardPhaseSpace γ.h :=
    Dynamics.billiardOrbit_mem_phaseSpace γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz _
  have hy0 : y0 ∈ Dynamics.billiardPhaseSpace γ.h :=
    Dynamics.billiardOrbit_mem_phaseSpace γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz _
  have hy1 : y1 ∈ Dynamics.billiardPhaseSpace γ.h :=
    Dynamics.billiardOrbit_mem_phaseSpace γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz _
  have hTym1 : Dynamics.billiardMap γ.h ym1 = y0 := by
    have h1 := Dynamics.billiardOrbit_add_one γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz
      (n - 1)
    rw [show n - 1 + 1 = n by ring] at h1
    exact h1.symm
  have hTinv_y0 : Dynamics.billiardMapInv γ.h y0 = ym1 :=
    (Dynamics.billiardOrbit_sub_one γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz n).symm
  have hTy0 : Dynamics.billiardMap γ.h y0 = y1 :=
    (Dynamics.billiardOrbit_add_one γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz n).symm
  have hT_diff_y0 : HasFDerivAt (Dynamics.billiardMap γ.h)
      (fderiv ℝ (Dynamics.billiardMap γ.h) y0) y0 :=
    (((Dynamics.contDiffOn_billiardMap γ.contDiff_h γ.radiusOfCurvature_pos).contDiffAt
      (hU_open.mem_nhds hy0)).differentiableAt one_ne_zero).hasFDerivAt
  have hTinv_diff_y0 : HasFDerivAt (Dynamics.billiardMapInv γ.h)
      (fderiv ℝ (Dynamics.billiardMapInv γ.h) y0) y0 :=
    (((Dynamics.contDiffOn_billiardMapInv γ.contDiff_h γ.periodic_h
      γ.radiusOfCurvature_pos).contDiffAt
      (hU_open.mem_nhds hy0)).differentiableAt one_ne_zero).hasFDerivAt
  have hsm1_diff : HasFDerivAt (arclengthCoord γ) (fderiv ℝ (arclengthCoord γ) ym1) ym1 :=
    (hasFDerivAt_arclengthCoord γ hym1).1.hasFDerivAt
  have hs0_diff : HasFDerivAt (arclengthCoord γ) (fderiv ℝ (arclengthCoord γ) y0) y0 :=
    (hasFDerivAt_arclengthCoord γ hy0).1.hasFDerivAt
  have hs1_diff : HasFDerivAt (arclengthCoord γ) (fderiv ℝ (arclengthCoord γ) y1) y1 :=
    (hasFDerivAt_arclengthCoord γ hy1).1.hasFDerivAt
  have hcompm1 : HasFDerivAt (fun y ↦ arclengthCoord γ (Dynamics.billiardMapInv γ.h y))
      ((fderiv ℝ (arclengthCoord γ) ym1).comp (fderiv ℝ (Dynamics.billiardMapInv γ.h) y0)) y0 :=
    HasFDerivAt.comp y0 (hTinv_y0 ▸ hsm1_diff) hTinv_diff_y0
  have hcomp1 : HasFDerivAt (fun y ↦ arclengthCoord γ (Dynamics.billiardMap γ.h y))
      ((fderiv ℝ (arclengthCoord γ) y1).comp (fderiv ℝ (Dynamics.billiardMap γ.h) y0)) y0 :=
    HasFDerivAt.comp y0 (hTy0 ▸ hs1_diff) hT_diff_y0
  have hpm1 : (arclengthCoord γ (Dynamics.billiardMapInv γ.h y0), arclengthCoord γ y0) ∈
      chordStrip γ := by
    rw [hTinv_y0, ← hTym1]
    exact orbit_arclength_mem_chordStrip γ hym1
  have hp0 : (arclengthCoord γ y0, arclengthCoord γ (Dynamics.billiardMap γ.h y0)) ∈
      chordStrip γ :=
    orbit_arclength_mem_chordStrip γ hy0
  let Φ : ℝ × ℝ → ℝ := fun y ↦
    chordL2 γ (arclengthCoord γ (Dynamics.billiardMapInv γ.h y)) (arclengthCoord γ y) +
      chordL1 γ (arclengthCoord γ y) (arclengthCoord γ (Dynamics.billiardMap γ.h y))
  have hΦ_zero : Φ =ᶠ[𝓝 y0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hU_open.mem_nhds hy0] with y hy
    have hTinv_y : Dynamics.billiardMapInv γ.h y ∈ Dynamics.billiardPhaseSpace γ.h :=
      (Dynamics.bijOn_billiardMapInv γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos).mapsTo hy
    have hTTinv : Dynamics.billiardMap γ.h (Dynamics.billiardMapInv γ.h y) = y :=
      Dynamics.billiardMap_billiardMapInv γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hy
    dsimp only [Φ]
    have h2 := chordL2_step γ hTinv_y
    rw [hTTinv] at h2
    rw [h2, chordL1_step γ hy, add_neg_cancel]
  have hΦ_fderiv : HasFDerivAt Φ _ y0 := (hasFDerivAt_chordL2_comp γ hcompm1 hs0_diff hpm1).add
    (hasFDerivAt_chordL1_comp γ hs0_diff hcomp1 hp0)
  have hder0 : fderiv ℝ Φ y0 (V n) = 0 := by
    have h0 := hΦ_fderiv.unique ((hasFDerivAt_const (0 : ℝ) y0).congr_of_eventuallyEq hΦ_zero)
    rw [hΦ_fderiv.fderiv, h0]
    simp
  have hTinv_V : fderiv ℝ (Dynamics.billiardMapInv γ.h) y0 (V n) = V (n - 1) := by
    have hT_diff_ym1 : HasFDerivAt (Dynamics.billiardMap γ.h)
        (fderiv ℝ (Dynamics.billiardMap γ.h) ym1) ym1 :=
      (((Dynamics.contDiffOn_billiardMap γ.contDiff_h γ.radiusOfCurvature_pos).contDiffAt
        (hU_open.mem_nhds hym1)).differentiableAt one_ne_zero).hasFDerivAt
    have hTinv_diff_y0' : HasFDerivAt (Dynamics.billiardMapInv γ.h)
        (fderiv ℝ (Dynamics.billiardMapInv γ.h) (Dynamics.billiardMap γ.h ym1))
        (Dynamics.billiardMap γ.h ym1) :=
      hTym1.symm ▸ hTinv_diff_y0
    have hid : (fun y ↦ Dynamics.billiardMapInv γ.h (Dynamics.billiardMap γ.h y)) =ᶠ[𝓝 ym1]
        id := by
      filter_upwards [hU_open.mem_nhds hym1] with y hy
      exact Dynamics.billiardMapInv_billiardMap γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hy
    have hcomp := (hTinv_diff_y0'.comp ym1 hT_diff_ym1).unique
      ((hasFDerivAt_id ym1).congr_of_eventuallyEq hid)
    have hVn : fderiv ℝ (Dynamics.billiardMap γ.h) ym1 (V (n - 1)) = V n := by
      have h1 := hV (n - 1)
      rw [show n - 1 + 1 = n by ring] at h1
      exact h1.symm
    have happ := DFunLike.congr_fun hcomp (V (n - 1))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hTym1, hVn] at happ
    exact happ
  have hT_V : fderiv ℝ (Dynamics.billiardMap γ.h) y0 (V n) = V (n + 1) := (hV n).symm
  rw [hΦ_fderiv.fderiv] at hder0
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    hTinv_V, hT_V] at hder0
  have hc12m1 : chordL12Fun γ (arclengthCoord γ (Dynamics.billiardMapInv γ.h y0))
      (arclengthCoord γ y0) = chordJacobiOff γ z (n - 1) := by
    rw [hTinv_y0, ← hTym1, chordL12Fun_step γ hym1, chordJacobiOff_apply]
  have hc22m1 : chordL22Fun γ (arclengthCoord γ (Dynamics.billiardMapInv γ.h y0))
      (arclengthCoord γ y0) = chordL22 γ ym1 := by
    rw [hTinv_y0, ← hTym1, chordL22Fun_step γ hym1]
  have hc110 : chordL11Fun γ (arclengthCoord γ y0)
      (arclengthCoord γ (Dynamics.billiardMap γ.h y0)) = chordL11 γ y0 :=
    chordL11Fun_step γ hy0
  have hc120 : chordL12Fun γ (arclengthCoord γ y0)
      (arclengthCoord γ (Dynamics.billiardMap γ.h y0)) = chordJacobiOff γ z n := by
    rw [chordL12Fun_step γ hy0, chordJacobiOff_apply]
  rw [hc12m1, hc22m1, hc110, hc120] at hder0
  rw [chordJacobiDiag_apply]
  dsimp only [ym1, y0, y1] at hder0
  linarith

/-! ### Part 3: Second-Variation Characterization of `IsLocallyMaxOrbitL` -/

private lemma extendEndpoints_add_smul (aL aR c : ℝ) {K : ℕ} (x w : Fin K → ℝ)
    (r : Fin (K + 2)) :
    Dynamics.extendEndpoints aL aR (x + c • w) r =
      Dynamics.extendEndpoints aL aR x r + c * Dynamics.extendEndpoints 0 0 w r := by
  rw [Dynamics.extendEndpoints_def, Dynamics.extendEndpoints_def, Dynamics.extendEndpoints_def]
  split_ifs <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma extendEndpoints_zero_vec {K : ℕ} (r : Fin (K + 2)) :
    Dynamics.extendEndpoints 0 0 (0 : Fin K → ℝ) r = 0 := by
  rw [Dynamics.extendEndpoints_def]; split_ifs <;> simp

private noncomputable def chordActionLineDeriv (γ : Geometry.SupportConvexCurve) (sL sR : ℝ)
    {K : ℕ} (x w : Fin K → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin (K + 1),
    let a := Dynamics.extendEndpoints sL sR x (Fin.castSucc j) +
      t * Dynamics.extendEndpoints 0 0 w (Fin.castSucc j)
    let b := Dynamics.extendEndpoints sL sR x j.succ +
      t * Dynamics.extendEndpoints 0 0 w j.succ
    chordL1 γ a b * Dynamics.extendEndpoints 0 0 w (Fin.castSucc j) +
      chordL2 γ a b * Dynamics.extendEndpoints 0 0 w j.succ

private noncomputable def chordActionHessian (γ : Geometry.SupportConvexCurve) (sL sR : ℝ)
    {K : ℕ} (y w : Fin K → ℝ) : ℝ :=
  ∑ j : Fin (K + 1),
    let a := Dynamics.extendEndpoints sL sR y (Fin.castSucc j)
    let b := Dynamics.extendEndpoints sL sR y j.succ
    let da := Dynamics.extendEndpoints 0 0 w (Fin.castSucc j)
    let db := Dynamics.extendEndpoints 0 0 w j.succ
    chordL11Fun γ a b * da ^ 2 + 2 * chordL12Fun γ a b * da * db + chordL22Fun γ a b * db ^ 2

private lemma hasDerivAt_chordAction_line (γ : Geometry.SupportConvexCurve) (sL sR : ℝ)
    {K : ℕ} (x w : Fin K → ℝ) {t : ℝ}
    (ht : ∀ j : Fin (K + 1),
      (Dynamics.extendEndpoints sL sR (x + t • w) (Fin.castSucc j),
        Dynamics.extendEndpoints sL sR (x + t • w) j.succ) ∈ chordStrip γ) :
    HasDerivAt (fun s ↦ arclengthFiniteAction γ sL sR (x + s • w))
      (chordActionLineDeriv γ sL sR x w t) t := by
  have hd := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ by
    have ha : HasDerivAt (fun s : ℝ ↦
        Dynamics.extendEndpoints sL sR x (Fin.castSucc j) +
          s * Dynamics.extendEndpoints 0 0 w (Fin.castSucc j))
        (Dynamics.extendEndpoints 0 0 w (Fin.castSucc j)) t := by
      simpa using ((hasDerivAt_id t).mul_const
        (Dynamics.extendEndpoints 0 0 w (Fin.castSucc j))).const_add
          (Dynamics.extendEndpoints sL sR x (Fin.castSucc j))
    have hb : HasDerivAt (fun s : ℝ ↦
        Dynamics.extendEndpoints sL sR x j.succ +
          s * Dynamics.extendEndpoints 0 0 w j.succ)
        (Dynamics.extendEndpoints 0 0 w j.succ) t := by
      simpa using ((hasDerivAt_id t).mul_const
        (Dynamics.extendEndpoints 0 0 w j.succ)).const_add
          (Dynamics.extendEndpoints sL sR x j.succ)
    have hp := ht j
    rw [extendEndpoints_add_smul, extendEndpoints_add_smul] at hp
    exact hasDerivAt_chordLengthGenFunc_comp γ ha hb hp
  have hfun : (∑ j ∈ Finset.univ, fun s ↦ chordLengthGenFunc γ
      (Dynamics.extendEndpoints sL sR x (Fin.castSucc j) +
        s * Dynamics.extendEndpoints 0 0 w (Fin.castSucc j))
      (Dynamics.extendEndpoints sL sR x j.succ +
        s * Dynamics.extendEndpoints 0 0 w j.succ)) =
      fun s ↦ arclengthFiniteAction γ sL sR (x + s • w) := by
    ext s
    simp [Finset.sum_apply, arclengthFiniteAction_def, extendEndpoints_add_smul]
  rwa [hfun] at hd

private lemma hasDerivAt_chordActionLineDeriv (γ : Geometry.SupportConvexCurve) (sL sR : ℝ)
    {K : ℕ} (x w : Fin K → ℝ) {t : ℝ}
    (ht : ∀ j : Fin (K + 1),
      (Dynamics.extendEndpoints sL sR (x + t • w) (Fin.castSucc j),
        Dynamics.extendEndpoints sL sR (x + t • w) j.succ) ∈ chordStrip γ) :
    HasDerivAt (chordActionLineDeriv γ sL sR x w) (chordActionHessian γ sL sR (x + t • w) w) t := by
  have hd := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ by
    have ha : HasDerivAt (fun s : ℝ ↦
        Dynamics.extendEndpoints sL sR x (Fin.castSucc j) +
          s * Dynamics.extendEndpoints 0 0 w (Fin.castSucc j))
        (Dynamics.extendEndpoints 0 0 w (Fin.castSucc j)) t := by
      simpa using ((hasDerivAt_id t).mul_const
        (Dynamics.extendEndpoints 0 0 w (Fin.castSucc j))).const_add
          (Dynamics.extendEndpoints sL sR x (Fin.castSucc j))
    have hb : HasDerivAt (fun s : ℝ ↦
        Dynamics.extendEndpoints sL sR x j.succ +
          s * Dynamics.extendEndpoints 0 0 w j.succ)
        (Dynamics.extendEndpoints 0 0 w j.succ) t := by
      simpa using ((hasDerivAt_id t).mul_const
        (Dynamics.extendEndpoints 0 0 w j.succ)).const_add
          (Dynamics.extendEndpoints sL sR x j.succ)
    have hp := ht j
    rw [extendEndpoints_add_smul, extendEndpoints_add_smul] at hp
    exact ((hasDerivAt_chordL1_comp γ ha hb hp).mul_const
      (Dynamics.extendEndpoints 0 0 w (Fin.castSucc j))).add
      ((hasDerivAt_chordL2_comp γ ha hb hp).mul_const
        (Dynamics.extendEndpoints 0 0 w j.succ))
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  · simp [Finset.sum_apply, chordActionLineDeriv]
  · simp only [extendEndpoints_add_smul]
    ring

private lemma extendEndpoints_arclength_orbit (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ)
    (M : ℤ) (K : ℕ) (r : Fin (K + 2)) :
    Dynamics.extendEndpoints
      (arclengthCoord γ (Dynamics.billiardOrbit γ.h z M))
      (arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + K + 1)))
      (fun i : Fin K ↦ arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + 1 + (i : ℕ)))) r =
      arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + (r : ℕ))) := by
  rw [Dynamics.extendEndpoints_def]
  split_ifs with h0 hK
  · simp [h0]
  · simp [hK]; ring_nf
  · congr 2
    have h1 : 1 ≤ (r : ℕ) := Nat.one_le_iff_ne_zero.mpr h0
    zify [h1]; ring

private lemma orbit_extendEndpoints_mem_chordStrip (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) (M : ℤ) (K : ℕ) (j : Fin (K + 1)) :
    (Dynamics.extendEndpoints
        (arclengthCoord γ (Dynamics.billiardOrbit γ.h z M))
        (arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + K + 1)))
        (fun i : Fin K ↦ arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + 1 + (i : ℕ))))
        (Fin.castSucc j),
      Dynamics.extendEndpoints
        (arclengthCoord γ (Dynamics.billiardOrbit γ.h z M))
        (arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + K + 1)))
        (fun i : Fin K ↦ arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + 1 + (i : ℕ))))
        j.succ) ∈ chordStrip γ := by
  rw [extendEndpoints_arclength_orbit, extendEndpoints_arclength_orbit, Fin.val_castSucc]
  have hzj := Dynamics.billiardOrbit_mem_phaseSpace γ.contDiff_h γ.periodic_h
    γ.radiusOfCurvature_pos hz (M + (j : ℕ))
  have hnext : Dynamics.billiardOrbit γ.h z (M + ((j.succ : ℕ) : ℤ)) =
      Dynamics.billiardMap γ.h (Dynamics.billiardOrbit γ.h z (M + (j : ℕ))) := by
    rw [show M + ((j.succ : ℕ) : ℤ) = (M + (j : ℕ)) + 1 by simp [Fin.val_succ]; ring,
      Dynamics.billiardOrbit_add_one γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz]
  rw [hnext]
  exact orbit_arclength_mem_chordStrip γ hzj

private lemma continuous_extendEndpoints {K : ℕ} (aL aR : ℝ) (r : Fin (K + 2)) :
    Continuous fun y : Fin K → ℝ ↦ Dynamics.extendEndpoints aL aR y r := by
  have heq : (fun y : Fin K → ℝ ↦ Dynamics.extendEndpoints aL aR y r) =
      if h0 : (r : ℕ) = 0 then fun _ ↦ aL
      else if hK : (r : ℕ) = K + 1 then fun _ ↦ aR
      else fun y ↦ y ⟨(r : ℕ) - 1, by omega⟩ := by
    ext y; rw [Dynamics.extendEndpoints_def]; split_ifs <;> rfl
  rw [heq]; split_ifs <;>
    [exact continuous_const; exact continuous_const; exact continuous_apply _]

private lemma exists_ball_chordStrip (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) (M : ℤ) (K : ℕ) :
    ∃ δ > 0, ∀ y ∈ Metric.ball
      (fun i : Fin K ↦ arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + 1 + (i : ℕ)))) δ,
      ∀ j : Fin (K + 1),
        (Dynamics.extendEndpoints
            (arclengthCoord γ (Dynamics.billiardOrbit γ.h z M))
            (arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + K + 1))) y (Fin.castSucc j),
          Dynamics.extendEndpoints
            (arclengthCoord γ (Dynamics.billiardOrbit γ.h z M))
            (arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + K + 1))) y j.succ) ∈
          chordStrip γ := by
  set sL := arclengthCoord γ (Dynamics.billiardOrbit γ.h z M)
  set sR := arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + K + 1))
  set x₀ : Fin K → ℝ := fun i ↦ arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + 1 + (i : ℕ)))
  have hopen_all : IsOpen {y : Fin K → ℝ | ∀ j : Fin (K + 1),
      (Dynamics.extendEndpoints sL sR y (Fin.castSucc j),
        Dynamics.extendEndpoints sL sR y j.succ) ∈ chordStrip γ} := by
    rw [show {y : Fin K → ℝ | ∀ j : Fin (K + 1),
        (Dynamics.extendEndpoints sL sR y (Fin.castSucc j),
          Dynamics.extendEndpoints sL sR y j.succ) ∈ chordStrip γ} =
        ⋂ j : Fin (K + 1), {y : Fin K → ℝ |
          (Dynamics.extendEndpoints sL sR y (Fin.castSucc j),
            Dynamics.extendEndpoints sL sR y j.succ) ∈ chordStrip γ} by ext; simp]
    refine isOpen_iInter_of_finite fun j ↦ (isOpen_chordStrip γ).preimage ?_
    exact (continuous_extendEndpoints sL sR (Fin.castSucc j)).prodMk
      (continuous_extendEndpoints sL sR j.succ)
  exact Metric.isOpen_iff.mp hopen_all x₀ (orbit_extendEndpoints_mem_chordStrip γ hz M K)

private lemma sum_sub_fin_succ {m : ℕ} (f : Fin (m + 1) → ℝ) :
    (∑ j : Fin m, (f j.succ - f (Fin.castSucc j))) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcongr : (∑ i : Fin m, (f (Fin.castSucc i).succ - f (Fin.castSucc (Fin.castSucc i)))) =
        ∑ j : Fin m, (f (Fin.castSucc j.succ) - f (Fin.castSucc (Fin.castSucc j))) :=
      Finset.sum_congr rfl fun j _ ↦ by
        have h1 : (Fin.castSucc j).succ = Fin.castSucc j.succ := by ext; simp [Fin.val_castSucc]
        rw [h1]
    rw [hcongr, ih (fun r ↦ f (Fin.castSucc r))]; simp only [Fin.castSucc_zero]
    have hl : (Fin.last m).succ = Fin.last (m + 1) := rfl; rw [hl]; ring

private lemma chordActionLineDeriv_orbit_zero (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) (M : ℤ) {K : ℕ} (w : Fin K → ℝ) :
    chordActionLineDeriv γ
      (arclengthCoord γ (Dynamics.billiardOrbit γ.h z M))
      (arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + K + 1)))
      (fun i ↦ arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + 1 + (i : ℕ)))) w 0 = 0 := by
  set sL := arclengthCoord γ (Dynamics.billiardOrbit γ.h z M)
  set sR := arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + K + 1))
  set x₀ : Fin K → ℝ := fun i ↦ arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + 1 + (i : ℕ)))
  let f : Fin (K + 2) → ℝ := fun r ↦
    Real.cos (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardOrbit γ.h z (M + (r : ℕ)))).2 *
      Dynamics.extendEndpoints 0 0 w r
  have hsum : chordActionLineDeriv γ sL sR x₀ w 0 =
      ∑ j : Fin (K + 1), (f j.succ - f (Fin.castSucc j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f]
    rw [zero_mul, add_zero, zero_mul, add_zero,
      extendEndpoints_arclength_orbit, extendEndpoints_arclength_orbit, Fin.val_castSucc]
    set zj := Dynamics.billiardOrbit γ.h z (M + (j : ℕ))
    have hzj := Dynamics.billiardOrbit_mem_phaseSpace γ.contDiff_h γ.periodic_h
      γ.radiusOfCurvature_pos hz (M + (j : ℕ))
    have hnext : Dynamics.billiardOrbit γ.h z (M + ((j.succ : ℕ) : ℤ)) =
        Dynamics.billiardMap γ.h zj := by
      rw [show M + ((j.succ : ℕ) : ℤ) = (M + (j : ℕ)) + 1 by simp [Fin.val_succ]; ring,
        Dynamics.billiardOrbit_add_one γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz]
    rw [hnext, chordL1_step γ hzj, chordL2_step γ hzj]
    ring
  rw [hsum, sum_sub_fin_succ]
  simp [f]

private lemma chordActionHessian_orbit (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) (M : ℤ) {K : ℕ} (v : Fin K → ℝ) :
    chordActionHessian γ
      (arclengthCoord γ (Dynamics.billiardOrbit γ.h z M))
      (arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + K + 1)))
      (fun i ↦ arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + 1 + (i : ℕ)))) v =
      chordJacobiQuadForm γ z M K v := by
  set sL := arclengthCoord γ (Dynamics.billiardOrbit γ.h z M)
  set sR := arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + K + 1))
  set x₀ : Fin K → ℝ := fun i ↦ arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + 1 + (i : ℕ)))
  have hterm : ∀ j : Fin (K + 1),
      (chordL11Fun γ (Dynamics.extendEndpoints sL sR x₀ (Fin.castSucc j))
          (Dynamics.extendEndpoints sL sR x₀ j.succ) *
        Dynamics.extendEndpoints 0 0 v (Fin.castSucc j) ^ 2 +
      2 * chordL12Fun γ (Dynamics.extendEndpoints sL sR x₀ (Fin.castSucc j))
          (Dynamics.extendEndpoints sL sR x₀ j.succ) *
        Dynamics.extendEndpoints 0 0 v (Fin.castSucc j) *
        Dynamics.extendEndpoints 0 0 v j.succ +
      chordL22Fun γ (Dynamics.extendEndpoints sL sR x₀ (Fin.castSucc j))
          (Dynamics.extendEndpoints sL sR x₀ j.succ) *
        Dynamics.extendEndpoints 0 0 v j.succ ^ 2) =
        chordL11 γ (Dynamics.billiardOrbit γ.h z (M + (j : ℕ))) *
          Dynamics.extendEndpoints 0 0 v (Fin.castSucc j) ^ 2 +
        2 * chordL12 γ (Dynamics.billiardOrbit γ.h z (M + (j : ℕ))) *
          Dynamics.extendEndpoints 0 0 v (Fin.castSucc j) *
          Dynamics.extendEndpoints 0 0 v j.succ +
        chordL22 γ (Dynamics.billiardOrbit γ.h z (M + (j : ℕ))) *
          Dynamics.extendEndpoints 0 0 v j.succ ^ 2 := by
    intro j
    rw [extendEndpoints_arclength_orbit, extendEndpoints_arclength_orbit, Fin.val_castSucc]
    set zj := Dynamics.billiardOrbit γ.h z (M + (j : ℕ))
    have hzj := Dynamics.billiardOrbit_mem_phaseSpace γ.contDiff_h γ.periodic_h
      γ.radiusOfCurvature_pos hz (M + (j : ℕ))
    have hnext : Dynamics.billiardOrbit γ.h z (M + ((j.succ : ℕ) : ℤ)) =
        Dynamics.billiardMap γ.h zj := by
      rw [show M + ((j.succ : ℕ) : ℤ) = (M + (j : ℕ)) + 1 by simp [Fin.val_succ]; ring,
        Dynamics.billiardOrbit_add_one γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz]
    rw [hnext, chordL11Fun_step γ hzj, chordL12Fun_step γ hzj, chordL22Fun_step γ hzj]
  simp_rw [chordActionHessian, hterm]
  rcases K with _ | m
  · rw [Fin.sum_univ_one, chordJacobiQuadForm_zero_len,
      show Fin.castSucc (0 : Fin 1) = (0 : Fin 2) from rfl,
      show (0 : Fin 1).succ = Fin.last 1 from rfl,
      Dynamics.extendEndpoints_zero, Dynamics.extendEndpoints_last]
    ring
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hs11 : (∑ j : Fin (m + 2), chordL11 γ (Dynamics.billiardOrbit γ.h z (M + (j : ℕ))) *
          Dynamics.extendEndpoints 0 0 v (Fin.castSucc j) ^ 2) =
        ∑ i : Fin (m + 1),
          chordL11 γ (Dynamics.billiardOrbit γ.h z (M + 1 + (i : ℕ))) * v i ^ 2 := by
      rw [Fin.sum_univ_succ, show Fin.castSucc (0 : Fin (m + 2)) = 0 from rfl,
        Dynamics.extendEndpoints_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc : Fin.castSucc i.succ = (Fin.castSucc i).succ := by ext; simp [Fin.val_castSucc]
      rw [hc, Dynamics.extendEndpoints_succ_castSucc,
        show M + ((i.succ : ℕ) : ℤ) = M + 1 + (i : ℕ) by simp [Fin.val_succ]; ring]
    have hs22 : (∑ j : Fin (m + 2), chordL22 γ (Dynamics.billiardOrbit γ.h z (M + (j : ℕ))) *
          Dynamics.extendEndpoints 0 0 v j.succ ^ 2) =
        ∑ i : Fin (m + 1),
          chordL22 γ (Dynamics.billiardOrbit γ.h z ((M + 1 + (i : ℕ)) - 1)) * v i ^ 2 := by
      rw [Fin.sum_univ_castSucc, show (Fin.last (m + 1)).succ = Fin.last (m + 2) from rfl,
        Dynamics.extendEndpoints_last]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Dynamics.extendEndpoints_succ_castSucc,
          show M + ((Fin.castSucc i : ℕ) : ℤ) = (M + 1 + (i : ℕ)) - 1 by
            simp [Fin.val_castSucc]; ring]
    have hs12 : (∑ j : Fin (m + 2), 2 * chordL12 γ (Dynamics.billiardOrbit γ.h z (M + (j : ℕ))) *
          Dynamics.extendEndpoints 0 0 v (Fin.castSucc j) *
          Dynamics.extendEndpoints 0 0 v j.succ) =
        2 * ∑ i : Fin m,
          chordJacobiOff γ z (M + 1 + (i : ℕ)) * v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ := by
      rw [Fin.sum_univ_succ, show Fin.castSucc (0 : Fin (m + 2)) = 0 from rfl,
        Dynamics.extendEndpoints_zero, mul_zero, zero_mul, zero_add, Fin.sum_univ_castSucc,
        show (Fin.last m).succ.succ = Fin.last (m + 2) by ext; simp,
        Dynamics.extendEndpoints_last, mul_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hca : Fin.castSucc (Fin.castSucc i).succ = (Fin.castSucc (Fin.castSucc i)).succ := by
        ext; simp [Fin.val_castSucc]
      have hcb : (Fin.castSucc i).succ.succ = (Fin.castSucc i.succ).succ := by
        ext; simp [Fin.val_castSucc]
      rw [hca, hcb, Dynamics.extendEndpoints_succ_castSucc, Dynamics.extendEndpoints_succ_castSucc,
        show M + (((Fin.castSucc i).succ : ℕ) : ℤ) = M + 1 + (i : ℕ) by
          simp [Fin.val_succ, Fin.val_castSucc]; ring, ← chordJacobiOff_apply]
      change 2 * chordJacobiOff γ z (M + 1 + (i : ℕ)) * v ⟨i.1, _⟩ * v ⟨i.1 + 1, _⟩ = _; ring
    have hrhs : chordJacobiQuadForm γ z M (m + 1) v =
        (∑ i : Fin (m + 1), chordJacobiDiag γ z (M + 1 + (i : ℕ)) * v i ^ 2) +
          2 * ∑ i : Fin m,
            chordJacobiOff γ z (M + 1 + (i : ℕ)) * v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ :=
      rfl
    have hdiag_sum : (∑ i : Fin (m + 1),
          chordL11 γ (Dynamics.billiardOrbit γ.h z (M + 1 + (i : ℕ))) * v i ^ 2) +
        (∑ i : Fin (m + 1),
          chordL22 γ (Dynamics.billiardOrbit γ.h z ((M + 1 + (i : ℕ)) - 1)) * v i ^ 2) =
        ∑ i : Fin (m + 1), chordJacobiDiag γ z (M + 1 + (i : ℕ)) * v i ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [chordJacobiDiag_apply]; ring
    rw [hs11, hs22, hs12, hrhs]; linarith

/-- Necessary condition for local maximality: along any locally maximizing orbit
`IsLocallyMaxOrbitL γ z`, every finite-segment second-variation quadratic form
`chordJacobiQuadForm γ z M K v` is nonpositive. -/
theorem chordJacobiQuadForm_nonpos_of_isLocallyMaxOrbitL {γ : Geometry.SupportConvexCurve}
    {z : ℝ × ℝ} (hz : IsLocallyMaxOrbitL γ z) (M : ℤ) (K : ℕ) (v : Fin K → ℝ) :
    chordJacobiQuadForm γ z M K v ≤ 0 := by
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · simp
  set sL := arclengthCoord γ (Dynamics.billiardOrbit γ.h z M)
  set sR := arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + K + 1))
  set x₀ : Fin K → ℝ := fun i ↦ arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + 1 + (i : ℕ)))
  set g : ℝ → ℝ := fun t ↦ arclengthFiniteAction γ sL sR (x₀ + t • v)
  have hline_cont : Continuous (fun t : ℝ ↦ x₀ + t • v) := by fun_prop
  have htend : Tendsto (fun t : ℝ ↦ x₀ + t • v) (𝓝 0) (𝓝 x₀) := by
    have h1 := (hline_cont.continuousAt (x := (0 : ℝ))).tendsto
    rwa [zero_smul, add_zero] at h1
  have hlmax_g : IsLocalMax g 0 := by
    simpa [IsLocalMax, IsMaxFilter, g] using htend.eventually (hz.2 M K hKpos)
  obtain ⟨δ₀, hδ₀_pos, hball_strip⟩ := exists_ball_chordStrip γ hz.1 M K
  have hev_strip : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j : Fin (K + 1),
      (Dynamics.extendEndpoints sL sR (x₀ + t • v) (Fin.castSucc j),
        Dynamics.extendEndpoints sL sR (x₀ + t • v) j.succ) ∈ chordStrip γ := by
    filter_upwards [htend.eventually (Metric.ball_mem_nhds x₀ hδ₀_pos)] with t ht
    exact hball_strip _ ht
  rw [Metric.eventually_nhds_iff] at hev_strip
  rcases hev_strip with ⟨δ₃, hδ₃_pos, hstrip_on⟩
  set g' := chordActionLineDeriv γ sL sR x₀ v
  have hg_deriv : ∀ t : ℝ, dist t 0 < δ₃ → HasDerivAt g (g' t) t := fun t ht ↦
    hasDerivAt_chordAction_line γ sL sR x₀ v (hstrip_on ht)
  have hg'0 : g' 0 = 0 := chordActionLineDeriv_orbit_zero γ hz.1 M v
  have hg''0 : HasDerivAt g' (chordJacobiQuadForm γ z M K v) 0 := by
    have hd := hasDerivAt_chordActionLineDeriv γ sL sR x₀ v
      (hstrip_on (Metric.mem_ball_self hδ₃_pos))
    rwa [zero_smul, add_zero, chordActionHessian_orbit γ hz.1 M v] at hd
  by_contra hpos; push Not at hpos
  have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (g' t - g' 0) := by
    simpa [smul_eq_mul] using hg''0.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
  rcases hev_pos with ⟨δ₁, hδ₁, hpos_on⟩
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hlmax_g
  rcases hlmax_g with ⟨δ₂, hδ₂, hle_on⟩
  set t₀ := min (min (δ₁ / 2) (δ₂ / 2)) (δ₃ / 2)
  have ht₀_pos : 0 < t₀ :=
    lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (half_pos hδ₃_pos)
  have ht₀_lt_δ₃ : t₀ < δ₃ :=
    (min_le_right _ _).trans_lt (half_lt_self hδ₃_pos)
  have hg_cont : ContinuousOn g (Icc 0 t₀) := fun t ht ↦ by
    have hdist : dist t 0 < δ₃ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt ht₀_lt_δ₃
    exact (hg_deriv t hdist).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn g (Icc 0 t₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) t₀) hg_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht0 : 0 < t := ht.1
    have htt0 : t < t₀ := ht.2
    have hdist₃ : dist t 0 < δ₃ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact lt_trans htt0 ht₀_lt_δ₃
    rw [(hg_deriv t hdist₃).deriv]
    have ht_dist : dist t 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact lt_of_lt_of_le htt0 (((min_le_left _ _).trans (min_le_left _ _)).trans
        (half_le_self hδ₁.le))
    have hmul := hpos_on ht_dist ht0
    rw [hg'0, sub_zero] at hmul
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr ht0)).mp hmul
  have hlt : g 0 < g t₀ :=
    hmono (left_mem_Icc.mpr ht₀_pos.le) (right_mem_Icc.mpr ht₀_pos.le) ht₀_pos
  have ht₀_dist : dist t₀ 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂)
  exact not_le_of_gt hlt (hle_on ht₀_dist)

/-- Tridiagonal strictness upgrade: if every finite-segment quadratic form `chordJacobiQuadForm`
along an orbit in `Dynamics.billiardPhaseSpace` is nonpositive, then every nonzero variation
$v \ne 0$ on $K \ge 1$ vertices has strictly negative quadratic form. -/
theorem chordJacobiQuadForm_neg_of_forall_nonpos {γ : Geometry.SupportConvexCurve}
    {z : ℝ × ℝ} (hz : z ∈ Dynamics.billiardPhaseSpace γ.h)
    (hnonpos : ∀ (M : ℤ) (K : ℕ) (v : Fin K → ℝ), chordJacobiQuadForm γ z M K v ≤ 0)
    (M : ℤ) {K : ℕ} (_hK : 1 ≤ K) {v : Fin K → ℝ} (hv : v ≠ 0) :
    chordJacobiQuadForm γ z M K v < 0 := by
  have hzero_imp : ∀ (L : ℕ) (N : ℤ) (u : Fin L → ℝ),
      chordJacobiQuadForm γ z N L u = 0 → u = 0 := by
    intro L; induction L with
    | zero => intro _ u _; exact Subsingleton.elim u 0
    | succ k ih =>
      intro N u hu0
      set b := chordJacobiOff γ z (N + 1 + (k : ℤ))
      set a := chordJacobiDiag γ z (N + 2 + (k : ℤ))
      have hb : 0 < b := chordJacobiOff_pos γ hz (N + 1 + (k : ℤ))
      have hquad : ∀ t : ℝ, 2 * b * u (Fin.last k) * t + a * t ^ 2 ≤ 0 := fun t ↦ by
        let w : Fin (k + 2) → ℝ := fun r ↦ if hr : (r : ℕ) < k + 1 then u ⟨r, hr⟩ else t
        have hw_le := hnonpos N (k + 2) w
        rw [chordJacobiQuadForm_succ_right] at hw_le
        have hinit : (fun i : Fin (k + 1) ↦ w (Fin.castSucc i)) = u := by
          ext i; dsimp only [w]; split_ifs with hr <;> [rfl; exact absurd i.2 hr]
        have hwk : w ⟨k, by omega⟩ = u (Fin.last k) := by simp [w]; rfl
        have hwlast : w (Fin.last (k + 1)) = t := by simp [w]
        rwa [hinit, hwk, hwlast, hu0, zero_add] at hw_le
      have hulast : u (Fin.last k) = 0 := by
        set c := 2 * b * u (Fin.last k)
        have hc0 : c = 0 := by
          by_contra hcne
          set s := c / (2 * (|a| + 1))
          have hden : 0 < 2 * (|a| + 1) := by positivity
          have hsq : 0 < c ^ 2 := sq_pos_of_ne_zero hcne
          have hval := hquad s
          have heq : c * s + a * s ^ 2 =
              c ^ 2 * (2 * (|a| + 1) + a) / (2 * (|a| + 1)) ^ 2 := by
            simp only [s]; field_simp [hden.ne']
          have hnum : 0 < 2 * (|a| + 1) + a := by linarith [neg_abs_le a]
          have hgt : 0 < c * s + a * s ^ 2 := by rw [heq]; positivity
          linarith
        exact (mul_eq_zero.mp (show (2 * b) * u (Fin.last k) = 0 from hc0)).resolve_left
          (by positivity)
      rcases k with _ | m
      · ext i; fin_cases i; exact hulast
      · have hu_split := chordJacobiQuadForm_succ_right γ z N m u
        rw [hu0, hulast] at hu_split
        simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero] at hu_split
        have hinit0 := ih N (fun i ↦ u (Fin.castSucc i)) hu_split.symm
        ext i; exact Fin.lastCases hulast (fun j ↦ congrFun hinit0 j) i
  exact lt_of_le_of_ne (hnonpos M K v) fun heq ↦ hv (hzero_imp K M v heq)

private lemma quad_perturbation_le_abs {a b c u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    a * u ^ 2 + 2 * b * u * v + c * v ^ 2 ≤ |a| + 2 * |b| + |c| := by
  have hsq1 : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  have hsq2 : v ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg v]
  have hprod : |u * v| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg u, abs_nonneg v]
  have habs := le_abs_self (b * (u * v)); rw [abs_mul] at habs
  nlinarith [le_abs_self a, le_abs_self c, sq_nonneg u, sq_nonneg v,
    abs_nonneg a, abs_nonneg b, abs_nonneg c]

private lemma exists_ball_chordActionHessian_nonpos (γ : Geometry.SupportConvexCurve)
    {z : ℝ × ℝ} (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) (M : ℤ) {K : ℕ} (hK : 1 ≤ K)
    (hH_neg : ∀ u : Fin K → ℝ, u ≠ 0 →
      chordActionHessian γ
        (arclengthCoord γ (Dynamics.billiardOrbit γ.h z M))
        (arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + K + 1)))
        (fun i ↦ arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + 1 + (i : ℕ)))) u < 0) :
    ∃ δ > 0,
      (∀ y ∈ Metric.ball
        (fun i : Fin K ↦ arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + 1 + (i : ℕ)))) δ,
        ∀ j : Fin (K + 1),
          (Dynamics.extendEndpoints
              (arclengthCoord γ (Dynamics.billiardOrbit γ.h z M))
              (arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + K + 1))) y (Fin.castSucc j),
            Dynamics.extendEndpoints
              (arclengthCoord γ (Dynamics.billiardOrbit γ.h z M))
              (arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + K + 1))) y j.succ) ∈
            chordStrip γ) ∧
      (∀ y ∈ Metric.ball
        (fun i : Fin K ↦ arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + 1 + (i : ℕ)))) δ,
        ∀ u : Fin K → ℝ, (∑ i : Fin K, u i ^ 2 = 1) →
          chordActionHessian γ
            (arclengthCoord γ (Dynamics.billiardOrbit γ.h z M))
            (arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + K + 1))) y u ≤ 0) := by
  set sL := arclengthCoord γ (Dynamics.billiardOrbit γ.h z M)
  set sR := arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + K + 1))
  set x₀ : Fin K → ℝ := fun i ↦ arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + 1 + (i : ℕ)))
  set H := chordActionHessian γ sL sR
  set S : Set (Fin K → ℝ) := {u | ∑ i : Fin K, u i ^ 2 = 1}
  have hS_sub : S ⊆ Metric.closedBall (0 : Fin K → ℝ) 1 := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]; intro i
    have hle := Finset.single_le_sum (fun r _ ↦ sq_nonneg (u r)) (Finset.mem_univ i)
    rw [hu, ← sq_abs] at hle; rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (u i)]
  have hS_comp : IsCompact S :=
    (isCompact_closedBall (0 : Fin K → ℝ) 1).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) hS_sub
  have hS_ne : S.Nonempty := by
    classical
    let e₀ : Fin K → ℝ := fun i ↦ if i = ⟨0, by omega⟩ then 1 else 0
    refine ⟨e₀, ?_⟩; change (∑ i : Fin K, e₀ i ^ 2) = 1
    rw [Finset.sum_eq_single ⟨0, by omega⟩] <;>
      [simp [e₀]; (intro i _ hi; simp [e₀, hi]); (intro h; exact (h (Finset.mem_univ _)).elim)]
  have hH0_cont : Continuous (fun u : Fin K → ℝ ↦ H x₀ u) := by
    have h_each : ∀ j : Fin (K + 1), Continuous fun u : Fin K → ℝ ↦
        chordL11Fun γ (Dynamics.extendEndpoints sL sR x₀ (Fin.castSucc j))
            (Dynamics.extendEndpoints sL sR x₀ j.succ) *
          Dynamics.extendEndpoints 0 0 u (Fin.castSucc j) ^ 2 +
        2 * chordL12Fun γ (Dynamics.extendEndpoints sL sR x₀ (Fin.castSucc j))
            (Dynamics.extendEndpoints sL sR x₀ j.succ) *
          Dynamics.extendEndpoints 0 0 u (Fin.castSucc j) *
          Dynamics.extendEndpoints 0 0 u j.succ +
        chordL22Fun γ (Dynamics.extendEndpoints sL sR x₀ (Fin.castSucc j))
            (Dynamics.extendEndpoints sL sR x₀ j.succ) *
          Dynamics.extendEndpoints 0 0 u j.succ ^ 2 := fun j ↦ by
      have ha := continuous_extendEndpoints (K := K) 0 0 (Fin.castSucc j)
      have hb := continuous_extendEndpoints (K := K) 0 0 j.succ
      fun_prop
    simp only [H, chordActionHessian]; fun_prop
  obtain ⟨u_max, hu_max_S, hu_max⟩ := hS_comp.exists_isMaxOn hS_ne hH0_cont.continuousOn
  have hu_max_ne : u_max ≠ 0 := fun h0 ↦ by
    have h1 : (∑ i : Fin K, u_max i ^ 2) = 1 := hu_max_S; simp [h0] at h1
  have hmax_neg : H x₀ u_max < 0 := hH_neg u_max hu_max_ne
  set c := -H x₀ u_max / 2; have hc_pos : 0 < c := by simp only [c]; linarith
  obtain ⟨δ₀, hδ₀_pos, hball_strip⟩ := exists_ball_chordStrip γ hz M K
  set coeff11 : (Fin K → ℝ) → Fin (K + 1) → ℝ := fun y j ↦
    chordL11Fun γ (Dynamics.extendEndpoints sL sR y (Fin.castSucc j))
      (Dynamics.extendEndpoints sL sR y j.succ)
  set coeff12 : (Fin K → ℝ) → Fin (K + 1) → ℝ := fun y j ↦
    chordL12Fun γ (Dynamics.extendEndpoints sL sR y (Fin.castSucc j))
      (Dynamics.extendEndpoints sL sR y j.succ)
  set coeff22 : (Fin K → ℝ) → Fin (K + 1) → ℝ := fun y j ↦
    chordL22Fun γ (Dynamics.extendEndpoints sL sR y (Fin.castSucc j))
      (Dynamics.extendEndpoints sL sR y j.succ)
  set err : (Fin K → ℝ) → ℝ := fun y ↦ ∑ j : Fin (K + 1),
    (|coeff11 y j - coeff11 x₀ j| + 2 * |coeff12 y j - coeff12 x₀ j| + |coeff22 y j - coeff22 x₀ j|)
  have herr_contAt : ContinuousAt err x₀ := by
    let F11 : ℝ × ℝ → ℝ := fun q ↦ chordL11Fun γ q.1 q.2
    let F12 : ℝ × ℝ → ℝ := fun q ↦ chordL12Fun γ q.1 q.2
    let F22 : ℝ × ℝ → ℝ := fun q ↦ chordL22Fun γ q.1 q.2
    have h_each : ∀ j : Fin (K + 1), ContinuousAt (fun y : Fin K → ℝ ↦
        |coeff11 y j - coeff11 x₀ j| + 2 * |coeff12 y j - coeff12 x₀ j| +
          |coeff22 y j - coeff22 x₀ j|) x₀ := fun j ↦ by
      have hp₀ : (Dynamics.extendEndpoints sL sR x₀ (Fin.castSucc j),
          Dynamics.extendEndpoints sL sR x₀ j.succ) ∈ chordStrip γ :=
        orbit_extendEndpoints_mem_chordStrip γ hz M K j
      have hpair_cont : ContinuousAt (fun y : Fin K → ℝ ↦
          (Dynamics.extendEndpoints sL sR y (Fin.castSucc j),
            Dynamics.extendEndpoints sL sR y j.succ)) x₀ :=
        ((continuous_extendEndpoints sL sR (Fin.castSucc j)).prodMk
          (continuous_extendEndpoints sL sR j.succ)).continuousAt
      have hc11 : ContinuousAt (fun y ↦ coeff11 y j) x₀ :=
        ContinuousAt.comp_of_eq (g := F11) (continuousAt_chordL11Fun γ hp₀) hpair_cont rfl
      have hc12 : ContinuousAt (fun y ↦ coeff12 y j) x₀ :=
        ContinuousAt.comp_of_eq (g := F12) (continuousAt_chordL12Fun γ hp₀) hpair_cont rfl
      have hc22 : ContinuousAt (fun y ↦ coeff22 y j) x₀ :=
        ContinuousAt.comp_of_eq (g := F22) (continuousAt_chordL22Fun γ hp₀) hpair_cont rfl
      fun_prop
    simp only [err]; fun_prop
  have herr_x0 : err x₀ = 0 := by simp [err]
  rcases Metric.mem_nhds_iff.mp
    (herr_contAt.preimage_mem_nhds (herr_x0.symm ▸ Iio_mem_nhds hc_pos)) with
    ⟨δ₁, hδ₁_pos, hball₁⟩
  refine ⟨min δ₀ δ₁, lt_min hδ₀_pos hδ₁_pos,
    fun y hy ↦ hball_strip y (Metric.ball_subset_ball (min_le_left _ _) hy),
    fun y hy u hu ↦ ?_⟩
  have hW_le_one : ∀ r : Fin (K + 2), |Dynamics.extendEndpoints 0 0 u r| ≤ 1 := fun r ↦ by
    rw [Dynamics.extendEndpoints_def]; split_ifs
    · simp
    · simp
    · have hmem := hS_sub hu
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hmem
      simpa [Real.norm_eq_abs] using hmem _
  have herr_lt : err y < c := hball₁ (Metric.ball_subset_ball (min_le_right _ _) hy)
  have hdiff_le : H y u - H x₀ u ≤ err y := by
    have hsub : H y u - H x₀ u = ∑ j : Fin (K + 1),
        ((coeff11 y j - coeff11 x₀ j) * Dynamics.extendEndpoints 0 0 u (Fin.castSucc j) ^ 2 +
          2 * (coeff12 y j - coeff12 x₀ j) *
            Dynamics.extendEndpoints 0 0 u (Fin.castSucc j) *
            Dynamics.extendEndpoints 0 0 u j.succ +
          (coeff22 y j - coeff22 x₀ j) * Dynamics.extendEndpoints 0 0 u j.succ ^ 2) := by
      simp only [H, chordActionHessian, coeff11, coeff12, coeff22, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsub]
    exact Finset.sum_le_sum fun j _ ↦
      quad_perturbation_le_abs (hW_le_one (Fin.castSucc j)) (hW_le_one j.succ)
  have hm : H x₀ u ≤ H x₀ u_max := hu_max hu
  simp only [c] at herr_lt
  linarith

/-- Sufficient condition for local maximality: if $z \in \text{billiardPhaseSpace } \gamma.h$ and
every nonzero finite-segment variation has strictly negative `chordJacobiQuadForm`, then
`IsLocallyMaxOrbitL γ z`. -/
theorem isLocallyMaxOrbitL_of_forall_chordJacobiQuadForm_neg {γ : Geometry.SupportConvexCurve}
    {z : ℝ × ℝ} (hz : z ∈ Dynamics.billiardPhaseSpace γ.h)
    (hneg : ∀ (M : ℤ) (K : ℕ), 1 ≤ K →
      ∀ v : Fin K → ℝ, v ≠ 0 → chordJacobiQuadForm γ z M K v < 0) :
    IsLocallyMaxOrbitL γ z := by
  refine ⟨hz, fun M K hK ↦ ?_⟩
  set sL := arclengthCoord γ (Dynamics.billiardOrbit γ.h z M)
  set sR := arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + K + 1))
  set x₀ : Fin K → ℝ := fun i ↦ arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + 1 + (i : ℕ)))
  set H := chordActionHessian γ sL sR
  have hH_smul : ∀ (y : Fin K → ℝ) (c : ℝ) (v : Fin K → ℝ), H y (c • v) = c ^ 2 * H y v := by
    intro y c v; simp only [H, chordActionHessian]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hw : ∀ r : Fin (K + 2),
        Dynamics.extendEndpoints 0 0 (c • v) r = c * Dynamics.extendEndpoints 0 0 v r := by
      intro r
      have h1 := extendEndpoints_add_smul 0 0 c (0 : Fin K → ℝ) v r
      rwa [zero_add, extendEndpoints_zero_vec, zero_add] at h1
    rw [hw (Fin.castSucc j), hw j.succ]; ring
  obtain ⟨δ, hδ_pos, hstrip_ball, hH_neg_ball⟩ :=
    exists_ball_chordActionHessian_nonpos γ hz M hK fun u hu ↦ by
      rw [chordActionHessian_orbit γ hz M]; exact hneg M K hK u hu
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun {x} hx ↦ ?_⟩
  by_cases hwx : x = x₀
  · rw [hwx]
  set w := x - x₀
  have hsum_pos : 0 < ∑ i : Fin K, w i ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hwx)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun r _ ↦ sq_nonneg (w r)) (Finset.mem_univ i₀))
  set r := Real.sqrt (∑ i : Fin K, w i ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
  set u := r⁻¹ • w
  have hu_S : ∑ i : Fin K, u i ^ 2 = 1 := by
    change (∑ i : Fin K, (r⁻¹ * w i) ^ 2) = 1
    have hmul : (∑ i : Fin K, (r⁻¹ * w i) ^ 2) = (r⁻¹) ^ 2 * ∑ i : Fin K, w i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, inv_pow, Real.sq_sqrt hsum_pos.le, inv_mul_cancel₀ hsum_pos.ne']
  have hw_eq : w = r • u := by simp [u, smul_smul, mul_inv_cancel₀ hr_pos.ne']
  have hseg_ball : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • w ∈ Metric.ball x₀ δ := by
    intro t ht
    rw [show x₀ + t • w = (1 - t) • x₀ + t • x by simp [w, smul_sub, sub_smul]; abel]
    exact (convex_ball x₀ δ) (Metric.mem_ball_self hδ_pos) hx (by linarith [ht.2]) ht.1 (by ring)
  set g : ℝ → ℝ := fun t ↦ arclengthFiniteAction γ sL sR (x₀ + t • w)
  set g' := chordActionLineDeriv γ sL sR x₀ w
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦
    hasDerivAt_chordAction_line γ sL sR x₀ w (hstrip_ball _ (hseg_ball t ht))
  have hg'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g' (H (x₀ + t • w) w) t := fun t ht ↦
    hasDerivAt_chordActionLineDeriv γ sL sR x₀ w (hstrip_ball _ (hseg_ball t ht))
  have hg'0 : g' 0 = 0 := chordActionLineDeriv_orbit_zero γ hz M w
  have hg'_cont : ContinuousOn g' (Icc 0 1) := fun t ht ↦
    (hg'_deriv t ht).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Icc 0 1) := fun t ht ↦
    (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg'_anti : AntitoneOn g' (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hg'_cont
      (fun t ht ↦ (hg'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht_icc := interior_subset ht
    rw [(hg'_deriv t ht_icc).deriv, hw_eq, hH_smul]
    have hmem_ball : x₀ + t • r • u ∈ Metric.ball x₀ δ := by
      rw [← hw_eq]; exact hseg_ball t ht_icc
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (hH_neg_ball _ hmem_ball u hu_S)
  have hg_anti : AntitoneOn g (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hg_cont
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht_icc := interior_subset ht
    rw [(hg_deriv t ht_icc).deriv, ← hg'0]
    exact hg'_anti (left_mem_Icc.mpr zero_le_one) ht_icc ht_icc.1
  simpa [g, w] using hg_anti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_le_one

/-! ### Part 4: Discrete Picone Identity for Positive `L`-Jacobi Fields -/

private lemma chordJacobiQuadForm_picone (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    {w : ℤ → ℝ} (hw_jac : IsChordJacobiField γ z w) (hw_pos : ∀ n : ℤ, 0 < w n)
    (M : ℤ) {K : ℕ} (v : Fin K → ℝ) :
    chordJacobiQuadForm γ z M K v =
      -∑ j : Fin (K + 1),
        chordJacobiOff γ z (M + (j : ℕ)) * w (M + (j : ℕ)) * w (M + (j.succ : ℕ)) *
          (Dynamics.extendEndpoints 0 0 (fun i : Fin K ↦ v i / w (M + 1 + (i : ℕ))) j.succ -
            Dynamics.extendEndpoints 0 0
              (fun i : Fin K ↦ v i / w (M + 1 + (i : ℕ))) (Fin.castSucc j)) ^ 2 := by
  set c := Dynamics.extendEndpoints 0 0 (fun i : Fin K ↦ v i / w (M + 1 + (i : ℕ)))
  rcases K with _ | m
  · rw [chordJacobiQuadForm_zero_len, Fin.sum_univ_one]
    have h0 : Fin.castSucc (0 : Fin 1) = (0 : Fin 2) := rfl
    have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
    have hc0 : c 0 = 0 := Dynamics.extendEndpoints_zero _ _ _
    have hc1 : c (Fin.last 1) = 0 := Dynamics.extendEndpoints_last _ _ _
    rw [h0, h1, hc0, hc1]; ring
  · have hvc : ∀ i : Fin (m + 1), v i = c (Fin.castSucc i).succ * w (M + 1 + (i : ℕ)) := by
      intro i
      simp only [c, Dynamics.extendEndpoints_succ_castSucc]
      exact (div_mul_cancel₀ _ (hw_pos _).ne').symm
    have hdiag_jac : ∀ i : Fin (m + 1),
        chordJacobiDiag γ z (M + 1 + (i : ℕ)) * v i ^ 2 =
        -(chordJacobiOff γ z (M + (i : ℕ)) * w (M + (i : ℕ)) * w (M + 1 + (i : ℕ)) *
            c (Fin.castSucc i).succ ^ 2 +
          chordJacobiOff γ z (M + 1 + (i : ℕ)) * w (M + 1 + (i : ℕ)) * w (M + 2 + (i : ℕ)) *
            c (Fin.castSucc i).succ ^ 2) := by
      intro i
      have hj := hw_jac (M + 1 + (i : ℕ))
      rw [show M + 1 + (i : ℕ) - 1 = M + (i : ℕ) by ring,
        show M + 1 + (i : ℕ) + 1 = M + 2 + (i : ℕ) by ring] at hj
      have hmul : chordJacobiDiag γ z (M + 1 + (i : ℕ)) * w (M + 1 + (i : ℕ)) =
          -(chordJacobiOff γ z (M + (i : ℕ)) * w (M + (i : ℕ)) +
            chordJacobiOff γ z (M + 1 + (i : ℕ)) * w (M + 2 + (i : ℕ))) := by linarith
      rw [hvc i]
      calc chordJacobiDiag γ z (M + 1 + (i : ℕ)) *
            (c (Fin.castSucc i).succ * w (M + 1 + (i : ℕ))) ^ 2
          = (chordJacobiDiag γ z (M + 1 + (i : ℕ)) * w (M + 1 + (i : ℕ))) *
              w (M + 1 + (i : ℕ)) * c (Fin.castSucc i).succ ^ 2 := by ring
        _ = -(chordJacobiOff γ z (M + (i : ℕ)) * w (M + (i : ℕ)) * w (M + 1 + (i : ℕ)) *
              c (Fin.castSucc i).succ ^ 2 +
            chordJacobiOff γ z (M + 1 + (i : ℕ)) * w (M + 1 + (i : ℕ)) * w (M + 2 + (i : ℕ)) *
              c (Fin.castSucc i).succ ^ 2) := by rw [hmul]; ring
    have hrhs_expand : (∑ j : Fin (m + 2),
          chordJacobiOff γ z (M + (j : ℕ)) * w (M + (j : ℕ)) * w (M + (j.succ : ℕ)) *
            (c j.succ - c (Fin.castSucc j)) ^ 2) =
        (∑ j : Fin (m + 2),
          chordJacobiOff γ z (M + (j : ℕ)) * w (M + (j : ℕ)) * w (M + (j.succ : ℕ)) *
            c (Fin.castSucc j) ^ 2) +
        (∑ j : Fin (m + 2),
          chordJacobiOff γ z (M + (j : ℕ)) * w (M + (j : ℕ)) * w (M + (j.succ : ℕ)) *
            c j.succ ^ 2) -
        2 * ∑ j : Fin (m + 2),
          chordJacobiOff γ z (M + (j : ℕ)) * w (M + (j : ℕ)) * w (M + (j.succ : ℕ)) *
            c (Fin.castSucc j) * c j.succ := by
      have hpt : ∀ j : Fin (m + 2),
          chordJacobiOff γ z (M + (j : ℕ)) * w (M + (j : ℕ)) * w (M + (j.succ : ℕ)) *
            (c j.succ - c (Fin.castSucc j)) ^ 2 =
          chordJacobiOff γ z (M + (j : ℕ)) * w (M + (j : ℕ)) * w (M + (j.succ : ℕ)) *
            c (Fin.castSucc j) ^ 2 +
          chordJacobiOff γ z (M + (j : ℕ)) * w (M + (j : ℕ)) * w (M + (j.succ : ℕ)) *
            c j.succ ^ 2 -
          2 * (chordJacobiOff γ z (M + (j : ℕ)) * w (M + (j : ℕ)) * w (M + (j.succ : ℕ)) *
            c (Fin.castSucc j) * c j.succ) := fun _ ↦ by ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 : (∑ j : Fin (m + 2),
          chordJacobiOff γ z (M + (j : ℕ)) * w (M + (j : ℕ)) * w (M + (j.succ : ℕ)) *
            c (Fin.castSucc j) ^ 2) =
        ∑ i : Fin (m + 1),
          chordJacobiOff γ z (M + 1 + (i : ℕ)) * w (M + 1 + (i : ℕ)) * w (M + 2 + (i : ℕ)) *
            c (Fin.castSucc i).succ ^ 2 := by
      rw [Fin.sum_univ_succ, show Fin.castSucc (0 : Fin (m + 2)) = 0 from rfl]
      have hc0 : c 0 = 0 := Dynamics.extendEndpoints_zero _ _ _
      rw [hc0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show Fin.castSucc i.succ = (Fin.castSucc i).succ by ext; simp [Fin.val_castSucc],
        show M + ((i.succ : ℕ) : ℤ) = M + 1 + (i : ℕ) by simp [Fin.val_succ]; ring,
        show M + ((i.succ.succ : ℕ) : ℤ) = M + 2 + (i : ℕ) by simp [Fin.val_succ]; ring]
    have hs2 : (∑ j : Fin (m + 2),
          chordJacobiOff γ z (M + (j : ℕ)) * w (M + (j : ℕ)) * w (M + (j.succ : ℕ)) *
            c j.succ ^ 2) =
        ∑ i : Fin (m + 1),
          chordJacobiOff γ z (M + (i : ℕ)) * w (M + (i : ℕ)) * w (M + 1 + (i : ℕ)) *
            c (Fin.castSucc i).succ ^ 2 := by
      rw [Fin.sum_univ_castSucc, show (Fin.last (m + 1)).succ = Fin.last (m + 2) from rfl]
      have hcl : c (Fin.last (m + 2)) = 0 := Dynamics.extendEndpoints_last _ _ _
      rw [hcl]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show M + ((Fin.castSucc i : ℕ) : ℤ) = M + (i : ℕ) by simp [Fin.val_castSucc],
        show M + (((Fin.castSucc i).succ : ℕ) : ℤ) = M + 1 + (i : ℕ) by
          simp [Fin.val_succ, Fin.val_castSucc]; ring]
    have hs3 : (∑ j : Fin (m + 2),
          chordJacobiOff γ z (M + (j : ℕ)) * w (M + (j : ℕ)) * w (M + (j.succ : ℕ)) *
            c (Fin.castSucc j) * c j.succ) =
        ∑ i : Fin m,
          chordJacobiOff γ z (M + 1 + (i : ℕ)) * v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ := by
      rw [Fin.sum_univ_succ, show Fin.castSucc (0 : Fin (m + 2)) = 0 from rfl]
      have hc0 : c 0 = 0 := Dynamics.extendEndpoints_zero _ _ _
      rw [hc0, mul_zero, zero_mul, zero_add, Fin.sum_univ_castSucc,
        show (Fin.last m).succ.succ = Fin.last (m + 2) by ext; simp]
      have hcl : c (Fin.last (m + 2)) = 0 := Dynamics.extendEndpoints_last _ _ _
      rw [hcl, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hca : Fin.castSucc (Fin.castSucc i).succ = (Fin.castSucc (Fin.castSucc i)).succ := by
        ext; simp [Fin.val_castSucc]
      have hcb : (Fin.castSucc i).succ.succ = (Fin.castSucc i.succ).succ := by
        ext; simp [Fin.val_castSucc]
      have hm1 : M + (((Fin.castSucc i).succ : ℕ) : ℤ) = M + 1 + (i : ℕ) := by
        simp [Fin.val_succ, Fin.val_castSucc]; ring
      have hm2 : M + (((Fin.castSucc i).succ.succ : ℕ) : ℤ) = M + 1 + ((i.succ : ℕ) : ℤ) := by
        simp [Fin.val_succ, Fin.val_castSucc]; ring
      rw [hm1, hm2, hca, hcb]
      have hv_left : v ⟨i.1, by omega⟩ =
          c (Fin.castSucc (Fin.castSucc i)).succ * w (M + 1 + (i : ℕ)) := hvc (Fin.castSucc i)
      have hv_right : v ⟨i.1 + 1, by omega⟩ =
          c (Fin.castSucc i.succ).succ * w (M + 1 + ((i.succ : ℕ) : ℤ)) := hvc i.succ
      rw [hv_left, hv_right]; ring
    have hlhs : chordJacobiQuadForm γ z M (m + 1) v =
        (∑ i : Fin (m + 1), chordJacobiDiag γ z (M + 1 + (i : ℕ)) * v i ^ 2) +
          2 * ∑ i : Fin m,
            chordJacobiOff γ z (M + 1 + (i : ℕ)) * v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ :=
      chordJacobiQuadForm_def γ z M (m + 1) v
    have hdiag_sum : (∑ i : Fin (m + 1),
          chordJacobiDiag γ z (M + 1 + (i : ℕ)) * v i ^ 2) =
        -((∑ i : Fin (m + 1), chordJacobiOff γ z (M + (i : ℕ)) * w (M + (i : ℕ)) *
              w (M + 1 + (i : ℕ)) * c (Fin.castSucc i).succ ^ 2) +
          (∑ i : Fin (m + 1), chordJacobiOff γ z (M + 1 + (i : ℕ)) * w (M + 1 + (i : ℕ)) *
              w (M + 2 + (i : ℕ)) * c (Fin.castSucc i).succ ^ 2)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hdiag_jac i
    rw [hlhs, hdiag_sum, hrhs_expand, hs1, hs2, hs3]; ring

/-- Discrete Picone theorem: if the orbit of $z \in \text{billiardPhaseSpace } \gamma.h$ admits a
strictly positive discrete $L$-Jacobi field $w_n > 0$, then every nonzero finite-segment
variation has strictly negative `chordJacobiQuadForm`. -/
theorem chordJacobiQuadForm_neg_of_pos_chordJacobiField {γ : Geometry.SupportConvexCurve}
    {z : ℝ × ℝ} (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) {w : ℤ → ℝ}
    (hw_jac : IsChordJacobiField γ z w) (hw_pos : ∀ n : ℤ, 0 < w n)
    (M : ℤ) {K : ℕ} (_hK : 1 ≤ K) {v : Fin K → ℝ} (hv : v ≠ 0) :
    chordJacobiQuadForm γ z M K v < 0 := by
  rw [chordJacobiQuadForm_picone γ hw_jac hw_pos M v, Left.neg_neg_iff]
  set c := Dynamics.extendEndpoints 0 0 (fun i : Fin K ↦ v i / w (M + 1 + (i : ℕ)))
  have hnonneg : ∀ j : Fin (K + 1),
      0 ≤ chordJacobiOff γ z (M + (j : ℕ)) * w (M + (j : ℕ)) * w (M + (j.succ : ℕ)) *
        (c j.succ - c (Fin.castSucc j)) ^ 2 := fun j ↦
    mul_nonneg (mul_nonneg (mul_nonneg (chordJacobiOff_pos γ hz _).le (hw_pos _).le)
      (hw_pos _).le) (sq_nonneg _)
  by_contra hnotpos
  have hall0 : ∀ j : Fin (K + 1),
      chordJacobiOff γ z (M + (j : ℕ)) * w (M + (j : ℕ)) * w (M + (j.succ : ℕ)) *
        (c j.succ - c (Fin.castSucc j)) ^ 2 = 0 := by
    have hle0 : (∑ j : Fin (K + 1),
        chordJacobiOff γ z (M + (j : ℕ)) * w (M + (j : ℕ)) * w (M + (j.succ : ℕ)) *
          (c j.succ - c (Fin.castSucc j)) ^ 2) ≤ 0 := not_lt.mp hnotpos
    have hsum0 := le_antisymm hle0 (Finset.sum_nonneg fun j _ ↦ hnonneg j)
    exact fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hnonneg r).mp hsum0 j
      (Finset.mem_univ j)
  have hstep_eq : ∀ j : Fin (K + 1), c j.succ = c (Fin.castSucc j) := by
    intro j
    have hcoeff : 0 < chordJacobiOff γ z (M + (j : ℕ)) * w (M + (j : ℕ)) * w (M + (j.succ : ℕ)) :=
      mul_pos (mul_pos (chordJacobiOff_pos γ hz _) (hw_pos _)) (hw_pos _)
    have hsq := (mul_eq_zero.mp (hall0 j)).resolve_left hcoeff.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hc_zero : ∀ r : Fin (K + 2), c r = 0 := by
    intro ⟨r, hr⟩
    induction r with
    | zero => exact Dynamics.extendEndpoints_zero _ _ _
    | succ r ih =>
      have h1 := hstep_eq ⟨r, by omega⟩
      have hs : (⟨r, by omega⟩ : Fin (K + 1)).succ = ⟨r + 1, hr⟩ := rfl
      have hc : Fin.castSucc (⟨r, by omega⟩ : Fin (K + 1)) = ⟨r, by omega⟩ := rfl
      rw [hs, hc] at h1
      exact h1.trans (ih (by omega))
  apply hv
  ext i
  have hci : v i / w (M + 1 + (i : ℕ)) = 0 := by
    simpa [c] using hc_zero (Fin.castSucc i).succ
  exact (div_eq_zero_iff.mp hci).resolve_right (hw_pos _).ne'

end Papers.arxiv_2209_12743
