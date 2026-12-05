module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Antônio do Couto Fernandes,
   "Möbius inversion of surfaces in the Minkowski 3-space", arXiv:2211.10323,
   https://arxiv.org/abs/2211.10323. Original paper copyright (c) 2022 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Papers.arxiv_2211_10323.CurvatureLines

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.SecondFundamentalForm
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Inverted Euclidean Spheres, Theorem `\ref{teo:closed_surface}`, and Parabolic Set Definition

This module formalizes the first part of Section 4 (Euclidean spheres, inverted spheres,
Theorem `\ref{teo:closed_surface}`, and the parametrization-invariant parabolic set definition) of
Marco Antônio do Couto Fernandes, "Möbius inversion of surfaces in the Minkowski 3-space"
(`arXiv:2211.10323v1`):

1. **Euclidean spheres and inverted spheres (`\ref{teo:closed_surface}`)**: `euclidSphere`
   (`Metric.sphere p₀ r`), `invertedSphere p₀ r` (`mobiusInvSet (euclidSphere p₀ r)`), exact
   Euclidean distance `infDist_lightCone`, smooth `2`-submanifold structure of `euclidSphere` and
   `invertedSphere`, and Theorem `\ref{teo:closed_surface}` (`homeomorph_invertedSphere_iff`).
2. **Parabolic set on embedded `2`-submanifolds**: `parabolicSet S` and local `C²`
   reparametrization invariance `mem_parabolicSet_iff_of_submanifold`.

## Main declarations

- `Papers.arxiv_2211_10323.euclidSphere`, `Papers.arxiv_2211_10323.invertedSphere`
- `Papers.arxiv_2211_10323.infDist_lightCone`,
  `Papers.arxiv_2211_10323.disjoint_euclidSphere_lightCone_iff`,
  `Papers.arxiv_2211_10323.isEmbeddedSubmanifold_euclidSphere`,
  `Papers.arxiv_2211_10323.isEmbeddedSubmanifold_invertedSphere`,
  `Papers.arxiv_2211_10323.homeomorph_invertedSphere_iff`
- `Papers.arxiv_2211_10323.parabolicSet`,
  `Papers.arxiv_2211_10323.mem_parabolicSet_iff_of_submanifold`

## Source correspondence

- `arXiv:2211.10323v1`, Section 4: `euclidSphere`, `invertedSphere`,
  `infDist_lightCone`, `disjoint_euclidSphere_lightCone_iff`, `homeomorph_invertedSphere_iff`.
- `arXiv:2211.10323v1`, Sections 2 & 4 (parabolic set on surfaces): `parabolicSet`,
  `mem_parabolicSet_iff_of_submanifold`.
-/

@[expose] public section

open ParametricSurface
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Topology

namespace Papers.arxiv_2211_10323

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Euclidean Spheres, Light-Cone Distance, and Closedness (`\ref{teo:closed_surface}`) -/

section SpheresAndDistance

/-- Euclidean sphere `S(p₀, r) = Metric.sphere p₀ r` in `ℝ³`. -/
noncomputable def euclidSphere (p₀ : ℝ³) (r : ℝ) : Set ℝ³ := Metric.sphere p₀ r

/-- Definitional unfolding of `euclidSphere`. -/
theorem euclidSphere_def (p₀ : ℝ³) (r : ℝ) : euclidSphere p₀ r = Metric.sphere p₀ r := rfl

/-- Membership characterization for `euclidSphere`. -/
@[simp, grind =] theorem mem_euclidSphere_iff {p₀ p : ℝ³} {r : ℝ} :
    p ∈ euclidSphere p₀ r ↔ dist p p₀ = r := Iff.rfl

/-- Squared coordinate characterization of `euclidSphere` for `0 ≤ r`. -/
theorem mem_euclidSphere_iff_sq {p₀ p : ℝ³} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ euclidSphere p₀ r ↔
      (p 0 - p₀ 0) ^ 2 + (p 1 - p₀ 1) ^ 2 + (p 2 - p₀ 2) ^ 2 = r ^ 2 := by
  rw [mem_euclidSphere_iff, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hr,
    ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  ring_nf

/-- Inverted Euclidean sphere `S_M(p₀, r) = mobiusInvSet (euclidSphere p₀ r)`. -/
noncomputable def invertedSphere (p₀ : ℝ³) (r : ℝ) : Set ℝ³ :=
  mobiusInvSet (euclidSphere p₀ r)

/-- Definitional unfolding of `invertedSphere`. -/
theorem invertedSphere_def (p₀ : ℝ³) (r : ℝ) :
    invertedSphere p₀ r = mobiusInvSet (euclidSphere p₀ r) := rfl

/-- Compactness of `euclidSphere p₀ r`. -/
theorem isCompact_euclidSphere (p₀ : ℝ³) (r : ℝ) : IsCompact (euclidSphere p₀ r) :=
  isCompact_sphere p₀ r

/-- Because `euclidSphere p₀ r` is compact, `invertedSphere p₀ r` equals
`mobiusInv '' (euclidSphere p₀ r \ lightCone)`. -/
theorem invertedSphere_eq_image (p₀ : ℝ³) (r : ℝ) :
    invertedSphere p₀ r = mobiusInv '' (euclidSphere p₀ r \ lightCone) :=
  mobiusInvSet_eq_image_of_isCompact (isCompact_euclidSphere p₀ r)

/-- Membership characterization of `invertedSphere p₀ r` via involution `mobiusInv`. -/
theorem mem_invertedSphere_iff {p₀ q : ℝ³} {r : ℝ} :
    q ∈ invertedSphere p₀ r ↔ q ∉ lightCone ∧ mobiusInv q ∈ euclidSphere p₀ r := by
  rw [invertedSphere_eq_image]
  constructor
  · rintro ⟨p, ⟨hpS, hpLC⟩, rfl⟩
    exact ⟨mobiusInv_mem_compl_lightCone hpLC, by rwa [mobiusInv_mobiusInv hpLC]⟩
  · rintro ⟨hqLC, hqS⟩
    exact ⟨mobiusInv q, ⟨hqS, mobiusInv_mem_compl_lightCone hqLC⟩, mobiusInv_mobiusInv hqLC⟩

/-- Every Euclidean sphere `euclidSphere p₀ r` with `r > 0` is a smooth (`C^∞`) `2`-dimensional
embedded submanifold of `ℝ³`. -/
theorem isEmbeddedSubmanifold_euclidSphere (p₀ : ℝ³) {r : ℝ} (hr : 0 < r) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) ∞ 2 (euclidSphere p₀ r) := by
  let g : ℝ³ → ℝ := fun p ↦ ‖p - p₀‖ ^ 2
  have hg_cont : ContMDiff 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ) ∞ g :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).contMDiff
  have hpre : euclidSphere p₀ r = g ⁻¹' {r ^ 2} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_euclidSphere_iff, dist_eq_norm, g,
      sq_eq_sq₀ (norm_nonneg _) hr.le]
  have hreg : ∀ p ∈ euclidSphere p₀ r,
      Function.Surjective (mfderiv 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ) g p) := by
    intro p hp
    have hfp : HasFDerivAt g ((2 : ℝ) • innerSL ℝ (p - p₀)) p := by
      simpa [g, two_smul] using ((hasFDerivAt_id p).sub_const p₀).norm_sq
    have hmf : mfderiv 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ) g p = (2 : ℝ) • innerSL ℝ (p - p₀) := by
      ext v
      change (mfderiv 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ) g p) v = ((2 : ℝ) • innerSL ℝ (p - p₀)) v
      rw [mfderiv_eq_fderiv, hfp.fderiv]
      rfl
    have hp_ne : p - p₀ ≠ 0 := by
      rw [sub_ne_zero]; intro heq
      rw [mem_euclidSphere_iff, heq, dist_self] at hp
      linarith
    have hnorm_pos : 0 < ‖p - p₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hp_ne)
    intro y
    let yr : ℝ := y
    refine ⟨(yr / (2 * ‖p - p₀‖ ^ 2)) • (p - p₀), ?_⟩
    rw [hmf]
    change (((2 : ℝ) • innerSL ℝ (p - p₀))
      ((yr / (2 * ‖p - p₀‖ ^ 2)) • (p - p₀))) = yr
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq, smul_eq_mul]
    change 2 * (yr / (2 * ‖p - p₀‖ ^ 2) * ‖p - p₀‖ ^ 2) = yr
    field_simp [hnorm_pos.ne']
  rw [hpre]
  have hdim : Module.finrank ℝ ℝ³ - Module.finrank ℝ ℝ = 2 := by
    norm_num [finrank_euclideanSpace_fin]
  have hreg_val : TauCeti.IsRegularValue 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ) g (r ^ 2) :=
    TauCeti.isRegularValue_iff.mpr fun p hp ↦
      (TauCeti.isRegularPoint_iff (I := 𝓘(ℝ, ℝ³)) (J := 𝓘(ℝ, ℝ))).mpr (hreg p (hpre.symm ▸ hp))
  have hint_pt : 𝓘(ℝ, ℝ).IsInteriorPoint (r ^ 2) := by
    change r ^ 2 ∈ interior (Set.range (𝓘(ℝ, ℝ) : ℝ → ℝ))
    simp
  simpa [hdim] using
    Manifold.isEmbeddedSubmanifold_preimage_regularValue (M := ℝ³) (N := ℝ)
      (I := 𝓘(ℝ, ℝ³)) (J := 𝓘(ℝ, ℝ)) (r := ∞) (by simp) (f := g) (c := r ^ 2)
      hg_cont hint_pt hreg_val (by norm_num)

/-- For every `p₀ : ℝ³` and `r > 0`, `invertedSphere p₀ r` is a smooth (`C^∞`) `2`-dimensional
embedded submanifold of `ℝ³`. -/
theorem isEmbeddedSubmanifold_invertedSphere (p₀ : ℝ³) {r : ℝ} (hr : 0 < r) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) ∞ 2 (invertedSphere p₀ r) := by
  have hS := isEmbeddedSubmanifold_euclidSphere p₀ hr
  have hopen_lc : IsOpen (lightConeᶜ : Set ℝ³) := isClosed_lightCone.isOpen_compl
  have hS_open := Manifold.isEmbeddedSubmanifold_inter_isOpen hS hopen_lc
  rw [Manifold.isEmbeddedSubmanifold_iff]
  refine ⟨by simp, fun q hq ↦ ?_⟩
  obtain ⟨hqLC, hpS⟩ := mem_invertedSphere_iff.mp hq
  let p := mobiusInv q
  have hpLC : p ∉ lightCone := mobiusInv_mem_compl_lightCone hqLC
  have hqp : mobiusInv p = q := mobiusInv_mobiusInv hqLC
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
  refine ⟨e', (hmem_pre q).mpr ⟨hqLC, by simpa [p] using hpsrc⟩, fun z hz ↦ ?_, ?_, ?_⟩
  · obtain ⟨hzLC, hze⟩ := (hmem_pre z).mp hz
    rw [mem_invertedSphere_iff]
    change (z ∉ lightCone ∧ mobiusInv z ∈ euclidSphere p₀ r) ↔ (e (mobiusInv z)).2 = 0
    have hhs := (hslice (mobiusInv z) hze).mp
    constructor
    · rintro ⟨_, hS⟩; exact hhs ⟨hS, mobiusInv_mem_compl_lightCone hzLC⟩
    · intro h0
      have hmem := (hslice (mobiusInv z) hze).mpr h0
      exact ⟨hzLC, hmem.1⟩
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

/-- Lower bound on the squared Euclidean distance from `p₀` to any point `p ∈ lightCone`:
`((√(p₀ 0 ^ 2 + p₀ 1 ^ 2) - |p₀ 2|) ^ 2) / 2 ≤ dist p p₀ ^ 2`. -/
theorem dist_sq_ge_of_mem_lightCone (p₀ : ℝ³) {p : ℝ³} (hp : p ∈ lightCone) :
    (Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2) - |p₀ 2|) ^ 2 / 2 ≤ dist p p₀ ^ 2 := by
  have hlc : p 0 ^ 2 + p 1 ^ 2 = p 2 ^ 2 := by
    have h := mem_lightCone_iff.mp hp
    rw [minkowskiInner_apply] at h
    linarith
  set ρ : ℝ := |p 2|
  set s : ℝ := Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2)
  set t : ℝ := |p₀ 2|
  have hρ_sq : ρ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    simpa [ρ, sq_abs] using hlc.symm
  have hs_sq : s ^ 2 = p₀ 0 ^ 2 + p₀ 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : p 0 * p₀ 0 + p 1 * p₀ 1 ≤ ρ * s := by
    have h0 : (p 0 * p₀ 0 + p 1 * p₀ 1) ^ 2 ≤ (p 0 ^ 2 + p 1 ^ 2) * (p₀ 0 ^ 2 + p₀ 1 ^ 2) := by
      nlinarith [sq_nonneg (p 0 * p₀ 1 - p 1 * p₀ 0)]
    rw [← hρ_sq, ← hs_sq, ← mul_pow] at h0
    exact (abs_le_of_sq_le_sq' h0 (by positivity)).2
  have hxy : (ρ - s) ^ 2 ≤ (p 0 - p₀ 0) ^ 2 + (p 1 - p₀ 1) ^ 2 := by
    have h1 : (ρ - s) ^ 2 = ρ ^ 2 + s ^ 2 - 2 * (ρ * s) := by ring
    have h2 : (p 0 - p₀ 0) ^ 2 + (p 1 - p₀ 1) ^ 2 =
        (p 0 ^ 2 + p 1 ^ 2) + (p₀ 0 ^ 2 + p₀ 1 ^ 2) - 2 * (p 0 * p₀ 0 + p 1 * p₀ 1) := by ring
    linarith
  have hz : (ρ - t) ^ 2 ≤ (p 2 - p₀ 2) ^ 2 := by
    have hle : p 2 * p₀ 2 ≤ ρ * t := by
      simpa [ρ, t, abs_mul] using le_abs_self (p 2 * p₀ 2)
    have h1 : (ρ - t) ^ 2 = p 2 ^ 2 + p₀ 2 ^ 2 - 2 * (ρ * t) := by
      simp only [ρ, t, sub_sq, sq_abs]; ring
    have h2 : (p 2 - p₀ 2) ^ 2 = p 2 ^ 2 + p₀ 2 ^ 2 - 2 * (p 2 * p₀ 2) := by ring
    linarith
  have hdist : dist p p₀ ^ 2 = (p 0 - p₀ 0) ^ 2 + (p 1 - p₀ 1) ^ 2 + (p 2 - p₀ 2) ^ 2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    ring
  have hsum : (s - t) ^ 2 / 2 ≤ (ρ - s) ^ 2 + (ρ - t) ^ 2 := by
    nlinarith [sq_nonneg (2 * ρ - s - t)]
  linarith

/-- Explicit closest point on `lightCone` to `p₀`, realizing the distance
`d(p₀, LC) = |√(a² + b²) - |c|| / √2`. -/
noncomputable def lightConeClosestPoint (p₀ : ℝ³) : ℝ³ :=
  let s := Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2)
  let t := |p₀ 2|
  let ρ := (s + t) / 2
  let u₀ := if s = 0 then (1 : ℝ) else p₀ 0 / s
  let u₁ := if s = 0 then (0 : ℝ) else p₀ 1 / s
  let sgn := if 0 ≤ p₀ 2 then (1 : ℝ) else -1
  !₂[ρ * u₀, ρ * u₁, sgn * ρ]

/-- `lightConeClosestPoint p₀` lies on `lightCone`. -/
theorem lightConeClosestPoint_mem_lightCone (p₀ : ℝ³) :
    lightConeClosestPoint p₀ ∈ lightCone := by
  rw [mem_lightCone_iff, minkowskiInner_apply]
  dsimp only [lightConeClosestPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set s := Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2)
  set t := |p₀ 2|
  set ρ := (s + t) / 2
  have hu : (if s = 0 then (1 : ℝ) else p₀ 0 / s) ^ 2 +
      (if s = 0 then (0 : ℝ) else p₀ 1 / s) ^ 2 = 1 := by
    by_cases hs : s = 0
    · simp [hs]
    · simp only [hs, ↓reduceIte]
      have hs2 : s ^ 2 = p₀ 0 ^ 2 + p₀ 1 ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hs]
      nlinarith [hs2]
  have hsgn : (if 0 ≤ p₀ 2 then (1 : ℝ) else -1) ^ 2 = 1 := by
    split_ifs <;> norm_num
  nlinarith [hu, hsgn, sq_nonneg ρ]

/-- Squared Euclidean distance from `p₀` to `lightConeClosestPoint p₀` equals
`(√(p₀ 0 ^ 2 + p₀ 1 ^ 2) - |p₀ 2|) ^ 2 / 2`. -/
theorem dist_sq_lightConeClosestPoint (p₀ : ℝ³) :
    dist (lightConeClosestPoint p₀) p₀ ^ 2 =
      (Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2) - |p₀ 2|) ^ 2 / 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, lightConeClosestPoint,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set s := Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2)
  set t := |p₀ 2|
  set ρ := (s + t) / 2
  have hxy : ((ρ * if s = 0 then (1 : ℝ) else p₀ 0 / s) - p₀ 0) ^ 2 +
      ((ρ * if s = 0 then (0 : ℝ) else p₀ 1 / s) - p₀ 1) ^ 2 = (ρ - s) ^ 2 := by
    have hs2 : s ^ 2 = p₀ 0 ^ 2 + p₀ 1 ^ 2 := Real.sq_sqrt (by positivity)
    by_cases hs : s = 0
    · have h0 : p₀ 0 ^ 2 + p₀ 1 ^ 2 = 0 := by rw [← hs2, hs]; norm_num
      have hp0 : p₀ 0 = 0 := by nlinarith [sq_nonneg (p₀ 0), sq_nonneg (p₀ 1)]
      have hp1 : p₀ 1 = 0 := by nlinarith [sq_nonneg (p₀ 0), sq_nonneg (p₀ 1)]
      simp [hs, hp0, hp1]
    · simp only [hs, ↓reduceIte]
      field_simp [hs]
      nlinarith [hs2]
  have hz : ((if 0 ≤ p₀ 2 then (1 : ℝ) else -1) * ρ - p₀ 2) ^ 2 = (ρ - t) ^ 2 := by
    by_cases h2 : 0 ≤ p₀ 2
    · simp [h2, t, abs_of_nonneg h2]
    · have h2lt : p₀ 2 < 0 := lt_of_not_ge h2
      simp only [h2, ↓reduceIte, t, abs_of_neg h2lt]
      ring
  nlinarith [hxy, hz, show (ρ - s) ^ 2 + (ρ - t) ^ 2 = (s - t) ^ 2 / 2 by dsimp [ρ]; ring]

/-- Exact Euclidean distance from `p₀` to the light cone:
`Metric.infDist p₀ lightCone = |√(p₀ 0 ^ 2 + p₀ 1 ^ 2) - |p₀ 2|| / √2`. -/
theorem infDist_lightCone (p₀ : ℝ³) :
    Metric.infDist p₀ lightCone =
      abs (Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2) - abs (p₀ 2)) / Real.sqrt 2 := by
  have hne : lightCone.Nonempty := ⟨0, zero_mem_lightCone⟩
  have hval : dist p₀ (lightConeClosestPoint p₀) =
      abs (Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2) - abs (p₀ 2)) / Real.sqrt 2 := by
    rw [dist_comm, ← Real.sqrt_sq dist_nonneg, dist_sq_lightConeClosestPoint,
      Real.sqrt_div (sq_nonneg _) 2, Real.sqrt_sq_eq_abs]
  apply le_antisymm
  · exact hval ▸ Metric.infDist_le_dist_of_mem (lightConeClosestPoint_mem_lightCone p₀)
  · rw [← hval, dist_comm p₀ (lightConeClosestPoint p₀),
      ← Real.sqrt_sq (dist_nonneg (x := lightConeClosestPoint p₀) (y := p₀)),
      dist_sq_lightConeClosestPoint]
    refine (Metric.le_infDist hne).mpr fun p hp ↦ ?_
    rw [dist_comm p₀ p, ← Real.sqrt_sq (dist_nonneg (x := p) (y := p₀))]
    exact Real.sqrt_le_sqrt (dist_sq_ge_of_mem_lightCone p₀ hp)

/-- `euclidSphere p₀ r` is disjoint from `lightCone` if and only if
`(√(p₀ 0 ^ 2 + p₀ 1 ^ 2) - |p₀ 2|) ^ 2 > 2 * r ^ 2`. -/
theorem disjoint_euclidSphere_lightCone_iff (p₀ : ℝ³) {r : ℝ} (hr : 0 < r) :
    Disjoint (euclidSphere p₀ r) lightCone ↔
      2 * r ^ 2 < (Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2) - |p₀ 2|) ^ 2 := by
  set s := Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2)
  set t := |p₀ 2|
  constructor
  · intro hdisj
    by_contra hle
    push Not at hle
    let ρ : ℝ := ((s + t) + Real.sqrt (2 * r ^ 2 - (s - t) ^ 2)) / 2
    have hρ_nonneg : 0 ≤ ρ := by positivity
    let u₀ : ℝ := if s = 0 then (1 : ℝ) else p₀ 0 / s
    let u₁ : ℝ := if s = 0 then (0 : ℝ) else p₀ 1 / s
    let sgn : ℝ := if 0 ≤ p₀ 2 then (1 : ℝ) else -1
    let q : ℝ³ := !₂[ρ * u₀, ρ * u₁, sgn * ρ]
    have hq_lc : q ∈ lightCone := by
      rw [mem_lightCone_iff, minkowskiInner_apply]
      dsimp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hu : u₀ ^ 2 + u₁ ^ 2 = 1 := by
        by_cases hs : s = 0
        · simp [u₀, u₁, hs]
        · simp only [u₀, u₁, hs, ↓reduceIte]
          have hs2 : s ^ 2 = p₀ 0 ^ 2 + p₀ 1 ^ 2 := Real.sq_sqrt (by positivity)
          field_simp [hs]
          nlinarith [hs2]
      have hsgn : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      nlinarith [hu, hsgn, sq_nonneg ρ]
    have hq_sph : q ∈ euclidSphere p₀ r := by
      rw [mem_euclidSphere_iff_sq hr.le]
      dsimp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hxy : (ρ * u₀ - p₀ 0) ^ 2 + (ρ * u₁ - p₀ 1) ^ 2 = (ρ - s) ^ 2 := by
        have hs2 : s ^ 2 = p₀ 0 ^ 2 + p₀ 1 ^ 2 := Real.sq_sqrt (by positivity)
        by_cases hs : s = 0
        · have h0 : p₀ 0 ^ 2 + p₀ 1 ^ 2 = 0 := by rw [← hs2, hs]; norm_num
          have hp0 : p₀ 0 = 0 := by nlinarith [sq_nonneg (p₀ 0), sq_nonneg (p₀ 1)]
          have hp1 : p₀ 1 = 0 := by nlinarith [sq_nonneg (p₀ 0), sq_nonneg (p₀ 1)]
          simp [u₀, u₁, hs, hp0, hp1]
        · simp only [u₀, u₁, hs, ↓reduceIte]
          field_simp [hs]
          nlinarith [hs2]
      have hz : (sgn * ρ - p₀ 2) ^ 2 = (ρ - t) ^ 2 := by
        by_cases h2 : 0 ≤ p₀ 2
        · simp [sgn, h2, t, abs_of_nonneg h2]
        · have h2lt : p₀ 2 < 0 := lt_of_not_ge h2
          simp only [sgn, h2, ↓reduceIte, t, abs_of_neg h2lt]
          ring
      have hsqrt : Real.sqrt (2 * r ^ 2 - (s - t) ^ 2) ^ 2 = 2 * r ^ 2 - (s - t) ^ 2 :=
        Real.sq_sqrt (sub_nonneg.mpr hle)
      have hquad : (ρ - s) ^ 2 + (ρ - t) ^ 2 = r ^ 2 := by
        dsimp [ρ]
        nlinarith [hsqrt]
      linarith
    exact Set.disjoint_left.mp hdisj hq_sph hq_lc
  · intro hlt
    rw [Set.disjoint_left]
    intro p hpS hpLC
    have hge := dist_sq_ge_of_mem_lightCone p₀ hpLC
    rw [mem_euclidSphere_iff.mp hpS] at hge
    linarith

/-- **Theorem `\ref{teo:closed_surface}`**: For a Euclidean sphere `euclidSphere p₀ r` (`r > 0`),
`invertedSphere p₀ r` is homeomorphic to `euclidSphere p₀ r` if and only if
`2 * r ^ 2 < (√(p₀ 0 ^ 2 + p₀ 1 ^ 2) - |p₀ 2|) ^ 2`. -/
theorem homeomorph_invertedSphere_iff (p₀ : ℝ³) {r : ℝ} (hr : 0 < r) :
    Nonempty (invertedSphere p₀ r ≃ₜ euclidSphere p₀ r) ↔
      2 * r ^ 2 < (Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2) - |p₀ 2|) ^ 2 := by
  rw [← disjoint_euclidSphere_lightCone_iff p₀ hr]
  constructor
  · rintro ⟨e⟩
    have hcomp_sph : IsCompact (Set.univ : Set (euclidSphere p₀ r)) :=
      isCompact_iff_isCompact_univ.mp (isCompact_euclidSphere p₀ r)
    have hcomp_inv : IsCompact (invertedSphere p₀ r) := by
      rw [isCompact_iff_isCompact_univ]
      have himg : Set.range e.symm = (Set.univ : Set (invertedSphere p₀ r)) :=
        e.symm.surjective.range_eq
      rw [← himg, ← Set.image_univ]
      exact hcomp_sph.image e.symm.continuous
    exact (isBounded_mobiusInvSet_iff_disjoint_lightCone
      (isCompact_euclidSphere p₀ r)
      (Manifold.isEmbeddedSubmanifold_mono_regularity (by simp)
        (isEmbeddedSubmanifold_euclidSphere p₀ hr))).mp
      hcomp_inv.isBounded
  · intro hdisj
    have himg : invertedSphere p₀ r = mobiusInv '' euclidSphere p₀ r := by
      rw [invertedSphere_eq_image, hdisj.sdiff_eq_left]
    have hcont_S : ContinuousOn mobiusInv (euclidSphere p₀ r) := fun p hp ↦
      (contDiffAt_mobiusInv (Set.disjoint_left.mp hdisj hp)).continuousAt.continuousWithinAt
    have hdisj_inv : Disjoint (invertedSphere p₀ r) lightCone :=
      disjoint_mobiusInvSet_lightCone_of_isCompact (isCompact_euclidSphere p₀ r)
    have hcont_inv : ContinuousOn mobiusInv (invertedSphere p₀ r) := fun q hq ↦
      (contDiffAt_mobiusInv (Set.disjoint_left.mp hdisj_inv hq)).continuousAt.continuousWithinAt
    let toFun : invertedSphere p₀ r → euclidSphere p₀ r :=
      fun q ↦ ⟨mobiusInv q.1, (mem_invertedSphere_iff.mp q.2).2⟩
    let invFun : euclidSphere p₀ r → invertedSphere p₀ r :=
      fun p ↦ ⟨mobiusInv p.1, himg ▸ ⟨p.1, p.2, rfl⟩⟩
    have hleft : Function.LeftInverse invFun toFun := fun q ↦
      Subtype.ext (mobiusInv_mobiusInv (Set.disjoint_left.mp hdisj_inv q.2))
    have hright : Function.RightInverse invFun toFun := fun p ↦
      Subtype.ext (mobiusInv_mobiusInv (Set.disjoint_left.mp hdisj p.2))
    have hcont1 : Continuous toFun :=
      (hcont_inv.comp_continuous continuous_subtype_val fun q ↦ q.2).subtype_mk _
    have hcont2 : Continuous invFun :=
      (hcont_S.comp_continuous continuous_subtype_val fun p ↦ p.2).subtype_mk _
    exact ⟨⟨⟨toFun, invFun, hleft, hright⟩, hcont1, hcont2⟩⟩

end SpheresAndDistance

/-! ### 2. Parabolic Set, Reparametrization Invariance, and Sphere Orthonormal Chart -/

section ParabolicSetDefs

/-- A point `q ∈ S` lies in the **parabolic set** of `S` if `S` admits a `C²` regular local
parametrization `φ : ℝ² → ℝ³` around `0` (`φ 0 = q`, `normalCross φ 0 ≠ 0`, `∀ᶠ u in 𝓝 0, φ u ∈ S`)
at which `extParabolicFun φ 0 = 0` (equivalently `gaussCurvature φ 0 = 0`). -/
def parabolicSet (S : Set ℝ³) : Set ℝ³ :=
  {q ∈ S | ∃ φ : ℝ² → ℝ³,
    ContDiffAt ℝ 2 φ 0 ∧ φ 0 = q ∧ normalCross φ 0 ≠ 0 ∧
      (∀ᶠ u in 𝓝 0, φ u ∈ S) ∧ extParabolicFun φ 0 = 0}

/-- Definitional unfolding of `parabolicSet`. -/
theorem parabolicSet_def (S : Set ℝ³) :
    parabolicSet S =
      {q ∈ S | ∃ φ : ℝ² → ℝ³,
        ContDiffAt ℝ 2 φ 0 ∧ φ 0 = q ∧ normalCross φ 0 ≠ 0 ∧
          (∀ᶠ u in 𝓝 0, φ u ∈ S) ∧ extParabolicFun φ 0 = 0} := rfl

/-- Membership characterization for `parabolicSet`. -/
@[simp, grind =] theorem mem_parabolicSet_iff {S : Set ℝ³} {q : ℝ³} :
    q ∈ parabolicSet S ↔
      q ∈ S ∧ ∃ φ : ℝ² → ℝ³,
        ContDiffAt ℝ 2 φ 0 ∧ φ 0 = q ∧ normalCross φ 0 ≠ 0 ∧
          (∀ᶠ u in 𝓝 0, φ u ∈ S) ∧ extParabolicFun φ 0 = 0 := Iff.rfl

private lemma fderiv_congr_nhds_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} (hfg : f =ᶠ[𝓝 0] g) :
    fderiv ℝ f 0 = fderiv ℝ g 0 :=
  hfg.fderiv_eq

private lemma gaussCurvature_comp_diffeo {φ : ℝ² → ℝ³} {τ : ℝ² → ℝ²}
    (hφ : ContDiffAt ℝ 2 φ 0) (hτ : ContDiffAt ℝ 2 τ 0) (hτ0 : τ 0 = 0)
    (hφnc : normalCross φ 0 ≠ 0) (hτ_inj : Function.Injective (fderiv ℝ τ 0)) :
    gaussCurvature (φ ∘ τ) 0 = gaussCurvature φ 0 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hτ_surj : Function.Surjective (fderiv ℝ τ 0) :=
    LinearMap.injective_iff_surjective.mp hτ_inj
  have hφ_inj : Function.Injective (fderiv ℝ φ 0) :=
    (injective_fderiv_iff_normalCross_ne_zero φ 0).mpr hφnc
  have hφ0 : ContDiffAt ℝ 2 φ (τ 0) := by simpa [hτ0] using hφ
  have hcomp_deriv : HasFDerivAt (φ ∘ τ) ((fderiv ℝ φ 0).comp (fderiv ℝ τ 0)) 0 := by
    have h1 : HasFDerivAt φ (fderiv ℝ φ 0) (τ 0) := by
      rw [hτ0]
      exact (hφ.differentiableAt (by norm_num)).hasFDerivAt
    exact h1.comp 0 (hτ.differentiableAt (by norm_num)).hasFDerivAt
  have hcomp_fderiv : fderiv ℝ (φ ∘ τ) 0 = (fderiv ℝ φ 0).comp (fderiv ℝ τ 0) :=
    hcomp_deriv.fderiv
  have hcomp_inj : Function.Injective (fderiv ℝ (φ ∘ τ) 0) := by
    rw [hcomp_fderiv]
    exact hφ_inj.comp hτ_inj
  have hcomp_nc : normalCross (φ ∘ τ) 0 ≠ 0 :=
    (injective_fderiv_iff_normalCross_ne_zero (φ ∘ τ) 0).mp hcomp_inj
  have hrange_eq : (fderiv ℝ (φ ∘ τ) 0).range = (fderiv ℝ φ 0).range := by
    rw [hcomp_fderiv]
    change ((fderiv ℝ φ 0).toLinearMap.comp (fderiv ℝ τ 0).toLinearMap).range =
      (fderiv ℝ φ 0).toLinearMap.range
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hτ_surj, Submodule.map_top]
  have hν_orth : unitNormal (φ ∘ τ) 0 ∈ (fderiv ℝ φ 0).rangeᗮ := by
    rw [← hrange_eq]
    exact unitNormal_mem_orthogonal_range_fderiv (φ ∘ τ) 0
  set s : ℝ := ⟪unitNormal φ 0, unitNormal (φ ∘ τ) 0⟫_ℝ
  have hunit_eq : unitNormal (φ ∘ τ) 0 = s • unitNormal φ 0 :=
    eq_smul_unitNormal_of_mem_orthogonal hφnc hν_orth
  have hs_sq : s ^ 2 = 1 := by
    have h1 := inner_self_unitNormal_of_ne_zero hcomp_nc
    rw [hunit_eq, real_inner_smul_left, real_inner_smul_right,
      inner_self_unitNormal_of_ne_zero hφnc] at h1
    linarith
  have hφτ_cd : ContDiffAt ℝ 2 (φ ∘ τ) 0 := hφ0.comp 0 hτ
  let eτ : ℝ² ≃ₗ[ℝ] ℝ² := LinearEquiv.ofInjectiveEndo (fderiv ℝ τ 0).toLinearMap hτ_inj
  let A : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix b b eτ.toLinearMap
  have hA_det : A.det ≠ 0 := (LinearEquiv.isUnit_det eτ b b).ne_zero
  have hAe : ∀ k : Fin 2, fderiv ℝ τ 0 (EuclideanSpace.single k 1) =
      ∑ m : Fin 2, A m k • EuclideanSpace.single m 1 := fun k ↦ by
    have hrep := b.sum_repr (fderiv ℝ τ 0 (EuclideanSpace.single k 1))
    conv_lhs => rw [← hrep]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [A, eτ, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  have hI_eq : firstFundForm (φ ∘ τ) 0 = Aᵀ * firstFundForm φ 0 * A := by
    have expand : ∀ k : Fin 2, fderiv ℝ φ 0 (fderiv ℝ τ 0 (EuclideanSpace.single k 1)) =
        A 0 k • paramTangent φ 0 0 + A 1 k • paramTangent φ 0 1 := fun k ↦ by
      rw [hAe k, Fin.sum_univ_two, map_add, map_smul, map_smul, paramTangent_def,
        paramTangent_def]
    ext i j
    have hti : paramTangent (φ ∘ τ) 0 i =
        fderiv ℝ φ 0 (fderiv ℝ τ 0 (EuclideanSpace.single i 1)) := by
      rw [paramTangent_def, hcomp_fderiv, ContinuousLinearMap.comp_apply]
    have htj : paramTangent (φ ∘ τ) 0 j =
        fderiv ℝ φ 0 (fderiv ℝ τ 0 (EuclideanSpace.single j 1)) := by
      rw [paramTangent_def, hcomp_fderiv, ContinuousLinearMap.comp_apply]
    rw [firstFundForm_apply, hti, htj, expand i, expand j,
      inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, firstFundForm_apply]
    ring
  have hII_eq : secondFundFormMat (φ ∘ τ) 0 = s • (Aᵀ * secondFundFormMat φ 0 * A) := by
    have hAe2 : ∀ k : Fin 2, fderiv ℝ τ 0 (EuclideanSpace.single k 1) =
        A 0 k • EuclideanSpace.single 0 1 + A 1 k • EuclideanSpace.single 1 1 := fun k ↦ by
      rw [hAe k, Fin.sum_univ_two]
    ext i j
    have h0 : ContDiffAt ℝ 2 φ (τ 0) := hφ0
    rw [secondFundFormMat_apply_eq_inner_secondFundamentalForm hφτ_cd i j, hunit_eq,
      real_inner_smul_left, h0.secondFundamentalForm_comp hτ hτ_surj]
    have hsec : TauCeti.secondFundamentalForm ℝ φ (τ 0) =
        TauCeti.secondFundamentalForm ℝ φ 0 := by
      rw [hτ0]
    rw [hsec, hAe2 i, hAe2 j, map_add, map_smul, map_smul]
    simp only [add_apply, smul_apply, map_add, map_smul,
      inner_add_right, real_inner_smul_right,
      ← secondFundFormMat_apply_eq_inner_secondFundamentalForm hφ 0 0,
      ← secondFundFormMat_apply_eq_inner_secondFundamentalForm hφ 0 1,
      ← secondFundFormMat_apply_eq_inner_secondFundamentalForm hφ 1 0,
      ← secondFundFormMat_apply_eq_inner_secondFundamentalForm hφ 1 1,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      Fin.sum_univ_two]
    ring
  rw [gaussCurvature_eq_det_div hcomp_nc, gaussCurvature_eq_det_div hφnc, hII_eq, hI_eq,
    Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hs_sq, one_mul]
  field_simp [hA_det]

/-- Reparametrization invariance on any `C²` embedded `2`-dimensional submanifold `S ⊆ ℝ³`:
for any `q ∈ S` and any `C²` regular local parametrization `φ` at `q`, `q ∈ parabolicSet S`
if and only if `extParabolicFun φ 0 = 0` (equivalently `gaussCurvature φ 0 = 0`). -/
theorem mem_parabolicSet_iff_of_submanifold {r : ℕ∞ω} (hr : 2 ≤ r) {S : Set ℝ³}
    (hS : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) r 2 S) {q : ℝ³} {φ : ℝ² → ℝ³}
    (hφ : ContDiffAt ℝ 2 φ 0) (hφ0 : φ 0 = q) (hφnc : normalCross φ 0 ≠ 0)
    (hφS : ∀ᶠ u in 𝓝 0, φ u ∈ S) :
    q ∈ parabolicSet S ↔ extParabolicFun φ 0 = 0 := by
  have hqS : q ∈ S := hφ0 ▸ hφS.self_of_nhds
  refine ⟨?_, fun hzero ↦ ⟨hqS, φ, hφ, hφ0, hφnc, hφS, hzero⟩⟩
  rintro ⟨_, ψ, hψ, hψ0, hψnc, hψS, hψ_zero⟩
  obtain ⟨_, he_charts⟩ := (Manifold.isEmbeddedSubmanifold_iff 𝓘(ℝ, ℝ³) r 2 S).mp hS
  obtain ⟨e, hqsrc, hslice, he, hesymm⟩ := he_charts q hqS
  let toE : ℝ² ≃L[ℝ] (Fin 2 → ℝ) := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv
  let q₁ : Fin 2 → ℝ := (e q).1
  let g_add : ℝ² → (Fin 2 → ℝ) × (Fin (Module.finrank ℝ ℝ³ - 2) → ℝ) :=
    fun u ↦ (toE u + q₁, 0)
  let φ_e : ℝ² → ℝ³ := fun u ↦ e.symm (g_add u)
  have hq2 : (e q).2 = 0 := (hslice q hqsrc).mp hqS
  have heq : (q₁, (0 : Fin (Module.finrank ℝ ℝ³ - 2) → ℝ)) = e q := Prod.ext rfl hq2.symm
  have hqtgt : (q₁, (0 : Fin (Module.finrank ℝ ℝ³ - 2) → ℝ)) ∈ e.target :=
    heq ▸ e.map_source hqsrc
  have hg0 : g_add 0 = (q₁, (0 : Fin (Module.finrank ℝ ℝ³ - 2) → ℝ)) := by
    simp [g_add]
  have hφ_e0 : φ_e 0 = q := by
    dsimp [φ_e]
    rw [hg0, heq, e.left_inv hqsrc]
  have hφ_e_cd : ContDiffAt ℝ 2 φ_e 0 := by
    have hes_cd : ContDiffAt ℝ 2 e.symm (g_add 0) := by
      rw [hg0]
      exact contMDiffAt_iff_contDiffAt.mp
        ((hesymm.contMDiffAt (e.open_target.mem_nhds hqtgt)).of_le hr)
    have hadd : ContDiffAt ℝ 2 g_add 0 :=
      ((toE.contDiff.add contDiff_const).prodMk contDiff_const).contDiffAt
    exact hes_cd.comp 0 hadd
  have hφ_e_inj : Function.Injective (fderiv ℝ φ_e 0) := by
    have hcomp_ev : (fun u : ℝ² ↦ (e (φ_e u)).1 - q₁) =ᶠ[𝓝 0] toE := by
      have hcont_m : Continuous g_add :=
        (toE.continuous.add continuous_const).prodMk continuous_const
      have hmem : ∀ᶠ u in 𝓝 (0 : ℝ²), g_add u ∈ e.target :=
        hcont_m.continuousAt.preimage_mem_nhds (hg0 ▸ e.open_target.mem_nhds hqtgt)
      filter_upwards [hmem] with u hu
      dsimp [φ_e]
      rw [e.right_inv hu]
      simp [g_add]
    have he_cd : ContDiffAt ℝ 2 e q :=
      contMDiffAt_iff_contDiffAt.mp ((he.contMDiffAt (e.open_source.mem_nhds hqsrc)).of_le hr)
    have h1_cd : ContDiffAt ℝ 2 (fun z ↦ (e z).1 - q₁) q :=
      (contDiffAt_fst.comp q he_cd).sub contDiffAt_const
    have hd_comp : HasFDerivAt (fun u ↦ (e (φ_e u)).1 - q₁)
        ((fderiv ℝ (fun z ↦ (e z).1 - q₁) q).comp (fderiv ℝ φ_e 0)) 0 := by
      have h1 : HasFDerivAt (fun z ↦ (e z).1 - q₁) (fderiv ℝ (fun z ↦ (e z).1 - q₁) q) (φ_e 0) := by
        rw [hφ_e0]
        exact (h1_cd.differentiableAt (by norm_num)).hasFDerivAt
      exact h1.comp 0 (hφ_e_cd.differentiableAt (by norm_num)).hasFDerivAt
    have hdt : HasFDerivAt (fun u ↦ (e (φ_e u)).1 - q₁) toE.toContinuousLinearMap 0 :=
      toE.hasFDerivAt.congr_of_eventuallyEq hcomp_ev
    have heq_deriv := hd_comp.unique hdt
    intro v₁ v₂ hv
    apply toE.injective
    have h3 : ((fderiv ℝ (fun z ↦ (e z).1 - q₁) q).comp (fderiv ℝ φ_e 0)) v₁ =
        ((fderiv ℝ (fun z ↦ (e z).1 - q₁) q).comp (fderiv ℝ φ_e 0)) v₂ := by
      simp only [ContinuousLinearMap.comp_apply, hv]
    rw [heq_deriv] at h3
    exact h3
  have hφ_e_nc : normalCross φ_e 0 ≠ 0 :=
    (injective_fderiv_iff_normalCross_ne_zero φ_e 0).mp hφ_e_inj
  have hcongr_gauss : ∀ {χ : ℝ² → ℝ³},
      ContDiffAt ℝ 2 χ 0 → χ 0 = q → normalCross χ 0 ≠ 0 → (∀ᶠ u in 𝓝 0, χ u ∈ S) →
      gaussCurvature χ 0 = gaussCurvature φ_e 0 := by
    intro χ hχ hχ0 hχnc hχS
    let τ : ℝ² → ℝ² := fun u ↦ toE.symm ((e (χ u)).1 - q₁)
    have hτ0 : τ 0 = 0 := by simp [τ, hχ0, q₁]
    have hτ_cd : ContDiffAt ℝ 2 τ 0 := by
      have he_cd : ContDiffAt ℝ 2 e q :=
        contMDiffAt_iff_contDiffAt.mp ((he.contMDiffAt (e.open_source.mem_nhds hqsrc)).of_le hr)
      have he_χ0 : ContDiffAt ℝ 2 e (χ 0) := hχ0 ▸ he_cd
      have heχ : ContDiffAt ℝ 2 (fun u ↦ (e (χ u)).1 - q₁) 0 :=
        ((contDiffAt_fst.comp (χ 0) he_χ0).comp 0 hχ).sub contDiffAt_const
      exact toE.symm.contDiff.contDiffAt.comp 0 heχ
    have hχ_ev : χ =ᶠ[𝓝 0] φ_e ∘ τ := by
      have hsrc : ∀ᶠ u in 𝓝 0, χ u ∈ e.source :=
        (hχ.continuousAt.preimage_mem_nhds (hχ0 ▸ e.open_source.mem_nhds hqsrc))
      filter_upwards [hsrc, hχS] with u husrc huS
      dsimp [φ_e, g_add, τ, Function.comp_apply]
      have h2 : (e (χ u)).2 = 0 := (hslice (χ u) husrc).mp huS
      have hprod : ((e (χ u)).1, (0 : Fin (Module.finrank ℝ ℝ³ - 2) → ℝ)) = e (χ u) :=
        Prod.ext rfl h2.symm
      rw [toE.apply_symm_apply, sub_add_cancel, hprod, e.left_inv husrc]
    have hτ_inj : Function.Injective (fderiv ℝ τ 0) := by
      have hd_comp : HasFDerivAt (φ_e ∘ τ) ((fderiv ℝ φ_e 0).comp (fderiv ℝ τ 0)) 0 := by
        have h1 : HasFDerivAt φ_e (fderiv ℝ φ_e 0) (τ 0) := by
          rw [hτ0]
          exact (hφ_e_cd.differentiableAt (by norm_num)).hasFDerivAt
        exact h1.comp 0 (hτ_cd.differentiableAt (by norm_num)).hasFDerivAt
      have hd_χ := (hχ.differentiableAt (by norm_num)).hasFDerivAt.congr_of_eventuallyEq hχ_ev.symm
      have hfeq := hd_χ.unique hd_comp
      have hχ_inj : Function.Injective (fderiv ℝ χ 0) :=
        (injective_fderiv_iff_normalCross_ne_zero χ 0).mpr hχnc
      intro v₁ v₂ hv
      apply hχ_inj
      rw [hfeq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hv]
    have hK_eq := gaussCurvature_comp_diffeo hφ_e_cd hτ_cd hτ0 hφ_e_nc hτ_inj
    have hK_congr : gaussCurvature χ 0 = gaussCurvature (φ_e ∘ τ) 0 := by
      have hev_nc : normalCross χ 0 = normalCross (φ_e ∘ τ) 0 := by
        simp [normalCross_def, paramTangent_def, fderiv_congr_nhds_zero hχ_ev]
      have hev_I : firstFundForm χ 0 = firstFundForm (φ_e ∘ τ) 0 := by
        ext i j; simp [firstFundForm_apply, paramTangent_def, fderiv_congr_nhds_zero hχ_ev]
      have hev_II : secondFundFormMat χ 0 = secondFundFormMat (φ_e ∘ τ) 0 := by
        have hsd_eq : ∀ i j : Fin 2, paramSecondDeriv χ 0 i j = paramSecondDeriv (φ_e ∘ τ) 0 i j :=
          fun i j ↦ by
            have h1 : (fun u ↦ paramTangent χ u j) =ᶠ[𝓝 0] (fun u ↦ paramTangent (φ_e ∘ τ) u j) :=
              Filter.EventuallyEq.fun_comp
                (by
                  obtain ⟨s, hs_mem, hs_eq⟩ := Filter.eventually_iff_exists_mem.mp hχ_ev
                  obtain ⟨U, hUs, hUopen, h0U⟩ := mem_nhds_iff.mp hs_mem
                  exact Filter.eventually_of_mem (hUopen.mem_nhds h0U) fun y hy ↦ by
                    have hy_eq : χ =ᶠ[𝓝 y] φ_e ∘ τ :=
                      Filter.eventually_of_mem (hUopen.mem_nhds hy) fun z hz ↦ hs_eq z (hUs hz)
                    exact hy_eq.fderiv_eq)
                (fun L : ℝ² →L[ℝ] ℝ³ ↦ L (EuclideanSpace.single j 1))
            simp [paramSecondDeriv_def, h1.fderiv_eq]
        ext i j; simp [secondFundFormMat_apply, unitNormal_def, hev_nc, hsd_eq]
      simp [gaussCurvature_def, weingartenMatrix_def, hev_I, hev_II]
    exact hK_congr.trans hK_eq
  rw [extParabolicFun_eq_zero_iff_gaussCurvature_eq_zero hφ hφnc,
    hcongr_gauss hφ hφ0 hφnc hφS, ← hcongr_gauss hψ hψ0 hψnc hψS,
    ← extParabolicFun_eq_zero_iff_gaussCurvature_eq_zero hψ hψnc]
  exact hψ_zero

end ParabolicSetDefs

end Papers.arxiv_2211_10323
