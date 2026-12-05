module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongyang Deng, Tsung-wei Hu, Ming-Jun Lai,
   "The Harmonic GBC Function Map is a Bijection if the Target Domain is Convex",
   arXiv:2204.09769, https://arxiv.org/abs/2204.09769. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Topology.Circle.MapDegree
public import Papers.arxiv_2204_09769.HarmonicPrelims
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Convex
import TauCeti.Topology.Covering.Proper

/-!
# Boundary Orientation, Surjectivity, Finite Fibers, and Covering Injectivity

Boundary orientation-preservation on bounded Jordan domains via Carathéodory's theorem,
surjectivity onto convex Jordan targets (`Lemma \ref{onto}`), fiber finiteness on compact sets
(`Lemma \ref{finite}`), automatic interior confinement and constant-fiber-cardinality under proper
boundary preservation (`Lemma \ref{l2}`), and global injectivity of orientation-preserving boundary
homeomorphisms with nonvanishing interior Jacobian (`Theorem \ref{thm1b}`).

## Main declarations

* `Papers.«arxiv-2204.09769».frontierHomeomorphOfBijOn`,
  `Papers.«arxiv-2204.09769».boundaryHomeomorphOfCaratheodory`,
  `Papers.«arxiv-2204.09769».dirCircleMap`: boundary circle parametrizations
  `Circle ≃ₜ frontier Ω` induced by a Carathéodory extension of the Riemann map of a Jordan
  domain `Ω`, and normalized direction loops around interior points.
* `Papers.«arxiv-2204.09769».IsOrientationPreservingOnBoundary`,
  `Papers.«arxiv-2204.09769».isOrientationPreservingOnBoundary_iff_dirLoop`,
  `Papers.«arxiv-2204.09769».isOrientationPreservingOnBoundary_of_circleHomeomorph`,
  `Papers.«arxiv-2204.09769».isOrientationPreservingOnBoundary_id`: orientation-preserving boundary
  homeomorphism between two Jordan domains, degree characterization, and identity witness.
* `Papers.«arxiv-2204.09769».mapsTo_closure_of_harmonicOnNhd_of_convex`: maximum-principle
  confinement `F '' closure V ⊆ closure W` for harmonic maps with convex target.
* `Papers.«arxiv-2204.09769».surjOn_of_harmonicOnNhd_of_convex`: surjectivity `F '' closure V =
  closure W` and `F '' V = W` (`Lemma \ref{onto}`).
* `Papers.«arxiv-2204.09769».finite_preimage_of_isLocalHomeomorphOn`: fiber finiteness on compact
  domains (`Lemma \ref{finite}`).
* `Papers.«arxiv-2204.09769».mapsTo_closure_of_isLocalHomeomorphOn_of_frontier_mapsTo`,
  `Papers.«arxiv-2204.09769».isCoveringMap_of_isLocalHomeomorphOn_of_frontier_mapsTo`,
  `Papers.«arxiv-2204.09769».ncard_preimage_eq_const_of_isLocalHomeomorphOn`: automatic closure
  confinement and repaired constant fiber cardinality (`Lemma \ref{l2}`).
* `Papers.«arxiv-2204.09769».injOn_closure_of_isLocalHomeomorphOn_of_frontier_bijOn`,
  `Papers.«arxiv-2204.09769».injOn_closure_of_harmonicOnNhd_of_det_ne_zero`: global injectivity
  when the interior Jacobian determinant never vanishes (`Theorem \ref{thm1b}`).

## Source correspondence

* `DHLpaper.tex` (`arXiv:2204.09769v1`):
  - Assumption (1) (`lines 301-303`): `IsOrientationPreservingOnBoundary`.
  - Lemma 2.3 (`lines 320-323`): `mapsTo_closure_of_harmonicOnNhd_of_convex`,
    `surjOn_of_harmonicOnNhd_of_convex`.
  - Lemma 2.12 (`lines 616-621`): `finite_preimage_of_isLocalHomeomorphOn`.
  - Amended Lemma 2.13 (`lines 632-637`):
    `mapsTo_closure_of_isLocalHomeomorphOn_of_frontier_mapsTo`,
    `isCoveringMap_of_isLocalHomeomorphOn_of_frontier_mapsTo`,
    `ncard_preimage_eq_const_of_isLocalHomeomorphOn`.
  - Theorem 2.15 (`lines 708-716`):
    `injOn_closure_of_isLocalHomeomorphOn_of_frontier_bijOn`,
    `injOn_closure_of_harmonicOnNhd_of_det_ne_zero`.

## Formalization notes

* Lemma 2.13 (`lines 632-637`) states constant preimage cardinality over all of `\mathring{W}`
  under only the local-homeomorphism hypothesis of Lemma 2.12; here it is amended with properness /
  boundary preservation (`F '' frontier V ⊆ frontier W`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2204_09769

open Complex Filter InnerProductSpace Metric Real Set TauCeti Topology
open scoped unitInterval

section BoundaryOrientation

/-- A continuous bijection between `frontier V` and `frontier W` for compact boundaries induces a
homeomorphism `frontier V ≃ₜ frontier W`. -/
noncomputable def frontierHomeomorphOfBijOn {V W : Set ℂ} (hV : IsJordanDomain V)
    {F : ℂ → ℂ} (hFc : ContinuousOn F (closure V))
    (hFbij : BijOn F (frontier V) (frontier W)) :
    frontier V ≃ₜ frontier W :=
  have : CompactSpace (frontier V) :=
    isCompact_iff_compactSpace.mp hV.isJordanCurve_frontier.isCompact
  Continuous.homeoOfEquivCompactToT2 (f := hFbij.equiv F)
    ((hFc.mono frontier_subset_closure).mapsToRestrict hFbij.mapsTo)

@[simp]
theorem coe_frontierHomeomorphOfBijOn_apply {V W : Set ℂ} (hV : IsJordanDomain V)
    {F : ℂ → ℂ} (hFc : ContinuousOn F (closure V))
    (hFbij : BijOn F (frontier V) (frontier W)) (x : frontier V) :
    ((frontierHomeomorphOfBijOn hV hFc hFbij x : frontier W) : ℂ) = F x := rfl

/-- Given a Carathéodory homeomorphism `e : closedBall (0 : ℂ) 1 ≃ₜ closure Ω` extending a
biholomorphism `g : ball 0 1 → Ω`, restrict `e` to a boundary homeomorphism
`Circle ≃ₜ frontier Ω`. -/
noncomputable def boundaryHomeomorphOfCaratheodory {Ω : Set ℂ} (hΩ : IsJordanDomain Ω)
    {g : ℂ → ℂ} (hg_bij : BijOn g (ball 0 1) Ω)
    (e : closedBall (0 : ℂ) 1 ≃ₜ closure Ω)
    (he : ∀ z : closedBall (0 : ℂ) 1, (e z : ℂ) = g z) :
    Circle ≃ₜ frontier Ω := by
  have himg : e '' ((Subtype.val : closedBall (0 : ℂ) 1 → ℂ) ⁻¹' sphere 0 1) =
      ((Subtype.val : closure Ω → ℂ) ⁻¹' frontier Ω) := by
    ext ⟨y, hy⟩
    simp only [mem_image, mem_preimage, Subtype.exists]
    constructor
    · rintro ⟨z, hzcb, hzs, hze⟩
      have hyz : (e ⟨z, hzcb⟩ : ℂ) = y := congrArg Subtype.val hze
      refine ⟨hy, fun hyΩ ↦ ?_⟩
      have hzb : z ∉ ball (0 : ℂ) 1 := fun hb ↦
        (sphere_disjoint_ball.notMem_of_mem_left hzs) hb
      obtain ⟨w, hwb, hgw⟩ := hg_bij.surjOn (interior_subset hyΩ)
      have hwe : e ⟨w, ball_subset_closedBall hwb⟩ = e ⟨z, hzcb⟩ := by
        ext; rw [he, hgw, ← hyz]
      have hwz : w = z := congrArg Subtype.val (e.injective hwe)
      exact hzb (hwz ▸ hwb)
    · intro hyfr
      have hyl : y ∈ closure Ω := hy
      obtain ⟨⟨z, hzcb⟩, hze⟩ := e.surjective ⟨y, hyl⟩
      refine ⟨z, hzcb, ?_, hze⟩
      have hze_val : g z = y := by
        simpa [he] using congrArg Subtype.val hze
      refine closedBall_sdiff_ball (x := (0 : ℂ)) (ε := 1) ▸ ⟨hzcb, fun hzb ↦ ?_⟩
      have hyΩ : y ∈ Ω := hze_val ▸ hg_bij.mapsTo hzb
      exact (hΩ.isOpen.frontier_eq ▸ hyfr).2 hyΩ
  let e_sph : (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) ⁻¹' sphere 0 1 ≃ₜ
      (Subtype.val : closure Ω → ℂ) ⁻¹' frontier Ω :=
    e.image _ |>.trans (Homeomorph.setCongr himg)
  let c1 : Circle ≃ₜ (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) ⁻¹' sphere 0 1 :=
    { toFun := fun u ↦ ⟨⟨(u : ℂ), sphere_subset_closedBall u.2⟩, u.2⟩
      invFun := fun z ↦ ⟨(z.1 : ℂ), z.2⟩
      left_inv := fun u ↦ by ext; rfl
      right_inv := fun z ↦ by ext; rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let c2 : (Subtype.val : closure Ω → ℂ) ⁻¹' frontier Ω ≃ₜ frontier Ω :=
    { toFun := fun z ↦ ⟨(z.1 : ℂ), z.2⟩
      invFun := fun y ↦ ⟨⟨(y : ℂ), frontier_subset_closure y.2⟩, y.2⟩
      left_inv := fun z ↦ by ext; rfl
      right_inv := fun y ↦ by ext; rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (c1.trans e_sph).trans c2

@[simp]
theorem coe_boundaryHomeomorphOfCaratheodory_apply {Ω : Set ℂ} (hΩ : IsJordanDomain Ω)
    {g : ℂ → ℂ} (hg_bij : BijOn g (ball 0 1) Ω)
    (e : closedBall (0 : ℂ) 1 ≃ₜ closure Ω)
    (he : ∀ z : closedBall (0 : ℂ) 1, (e z : ℂ) = g z) (u : Circle) :
    (boundaryHomeomorphOfCaratheodory hΩ hg_bij e he u : ℂ) = g u :=
  he ⟨(u : ℂ), sphere_subset_closedBall u.2⟩

/-- Normalized unit-circle direction map `u ↦ (φ u - p) / ‖φ u - p‖` along a continuous loop
`φ : C(Circle, ℂ)` avoiding `p`. -/
noncomputable def dirCircleMap (φ : C(Circle, ℂ)) (p : ℂ) (hne : ∀ u : Circle, φ u ≠ p) :
    C(Circle, Circle) where
  toFun u := ⟨(φ u - p) / ‖φ u - p‖, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne u)))])⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.div (φ.continuous.sub continuous_const)
      (Complex.continuous_ofReal.comp (φ.continuous.sub continuous_const).norm) fun u ↦ ?_) _
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne u)))

/-- Definitional unfolding of `dirCircleMap` evaluated in `ℂ`. -/
theorem dirCircleMap_def (φ : C(Circle, ℂ)) (p : ℂ) (hne : ∀ u : Circle, φ u ≠ p)
    (u : Circle) : (dirCircleMap φ p hne u : ℂ) = (φ u - p) / ‖φ u - p‖ := rfl

@[simp, grind =]
theorem coe_dirCircleMap_apply (φ : C(Circle, ℂ)) (p : ℂ) (hne : ∀ u : Circle, φ u ≠ p)
    (u : Circle) : (dirCircleMap φ p hne u : ℂ) = (φ u - p) / ‖φ u - p‖ := rfl

theorem dirCircleMap_comp (φ : C(Circle, ℂ)) (h : C(Circle, Circle)) (p : ℂ)
    (hne : ∀ u : Circle, φ u ≠ p) :
    dirCircleMap (φ.comp h) p (fun u ↦ hne (h u)) = (dirCircleMap φ p hne).comp h := by
  ext u; simp

/-- The continuous planar loop `Circle → ℂ` underlying a boundary homeomorphism
`γ : Circle ≃ₜ frontier Ω`. -/
def frontierLoop {Ω : Set ℂ} (γ : Circle ≃ₜ frontier Ω) : C(Circle, ℂ) :=
  ⟨fun u ↦ (γ u : ℂ), continuous_subtype_val.comp γ.continuous⟩

/-- Definitional unfolding of `frontierLoop`. -/
theorem frontierLoop_def {Ω : Set ℂ} (γ : Circle ≃ₜ frontier Ω) :
    frontierLoop γ = ⟨fun u ↦ (γ u : ℂ), continuous_subtype_val.comp γ.continuous⟩ := rfl

@[simp, grind =]
theorem frontierLoop_apply {Ω : Set ℂ} (γ : Circle ≃ₜ frontier Ω) (u : Circle) :
    frontierLoop γ u = (γ u : ℂ) := rfl

/-- Any interior point `p ∈ Ω` of a Jordan domain avoids `frontierLoop γ` for every
`γ : Circle ≃ₜ frontier Ω`. -/
theorem frontierLoop_ne_of_mem {Ω : Set ℂ} (hΩ : IsJordanDomain Ω) {p : ℂ} (hp : p ∈ Ω)
    (γ : Circle ≃ₜ frontier Ω) (u : Circle) : frontierLoop γ u ≠ p := by
  intro h
  have hfr : (γ u : ℂ) ∈ closure Ω \ Ω := hΩ.isOpen.frontier_eq ▸ (γ u).2
  have hval : (γ u : ℂ) = p := h
  exact hfr.2 (hval ▸ hp)

/-- **Direction degree of a Carathéodory parametrization**: for a holomorphic Carathéodory
extension `e` of a biholomorphism `g : ball 0 1 → Ω` onto a Jordan domain `Ω`, the boundary
direction loop around any `p ∈ Ω` has mapping degree `+1`. -/
theorem circleDegree_dirLoop_caratheodory_eq_one {Ω : Set ℂ} (hΩ : IsJordanDomain Ω)
    {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (ball 0 1)) (hg_bij : BijOn g (ball 0 1) Ω)
    (e : closedBall (0 : ℂ) 1 ≃ₜ closure Ω)
    (he : ∀ z : closedBall (0 : ℂ) 1, (e z : ℂ) = g z) {p : ℂ} (hp : p ∈ Ω) :
    (dirCircleMap (frontierLoop (boundaryHomeomorphOfCaratheodory hΩ hg_bij e he)) p
      (frontierLoop_ne_of_mem hΩ hp _)).circleDegree = 1 := by
  let b := boundaryHomeomorphOfCaratheodory hΩ hg_bij e he
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg0_mem : g 0 ∈ Ω := hg_bij.mapsTo h0b
  have hd₀ : deriv g 0 ≠ 0 := deriv_ne_zero_of_injOn hg_diff isOpen_ball hg_bij.injOn h0b
  have hhas : HasDerivAt g (deriv g 0) 0 :=
    (hg_diff.differentiableAt (isOpen_ball.mem_nhds h0b)).hasDerivAt
  have hlo : ∀ᶠ z in 𝓝 (0 : ℂ), ‖g (0 + z) - g 0 - z • deriv g 0‖ ≤ (‖deriv g 0‖ / 2) * ‖z‖ :=
    Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp hhas)
      (half_pos (norm_pos_iff.mpr hd₀))
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.eventually_nhds_iff.mp hlo
  let r₀ : ℝ := min (1 / 2) (δ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (half_pos hδ)
  have hr₀_lt_one : r₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hr₀_lt_δ : r₀ < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  let r : I → ℝ := fun s ↦ r₀ + (1 - r₀) * (s : ℝ)
  have hr_pos (s : I) : 0 < r s := by
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have h1r : 0 < 1 - r₀ := sub_pos.mpr hr₀_lt_one
    dsimp [r]; nlinarith
  have hr_le_one (s : I) : r s ≤ 1 := by
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have h1r : 0 < 1 - r₀ := sub_pos.mpr hr₀_lt_one
    dsimp [r]; nlinarith
  let pts : I × I → closedBall (0 : ℂ) 1 := fun q ↦
    ⟨(r q.1 : ℂ) * (Circle.expLoop q.2 : ℂ), by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hr_pos q.1).le, Circle.norm_coe, mul_one]
      exact hr_le_one q.1⟩
  have hpts_cont : Continuous pts :=
    Continuous.subtype_mk
      ((Complex.continuous_ofReal.comp
        (continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_fst))))
        |>.mul (continuous_subtype_val.comp (Circle.expLoop.continuous.comp continuous_snd))) _
  have hpts_ne0 (q : I × I) : (pts q : ℂ) ≠ 0 := by
    intro h0
    have hn : ‖(pts q : ℂ)‖ = r q.1 := by
      dsimp [pts]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_pos q.1).le, Circle.norm_coe,
        mul_one]
    rw [h0, norm_zero] at hn
    linarith [hr_pos q.1]
  have he_ne (q : I × I) : (e (pts q) : ℂ) - g 0 ≠ 0 := by
    intro h0
    have heq : e (pts q) = e ⟨0, ball_subset_closedBall h0b⟩ := by
      ext; rw [he ⟨0, ball_subset_closedBall h0b⟩]; exact sub_eq_zero.mp h0
    exact hpts_ne0 q (congrArg Subtype.val (e.injective heq))
  let H₁ : C(I × I, Circle) :=
    { toFun := fun q ↦ ⟨((e (pts q) : ℂ) - g 0) / ‖(e (pts q) : ℂ) - g 0‖,
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr (he_ne q))])⟩
      continuous_toFun := by
        have hdiff_cont : Continuous (fun q : I × I ↦ (e (pts q) : ℂ) - g 0) :=
          (continuous_subtype_val.comp (e.continuous.comp hpts_cont)).sub continuous_const
        refine Continuous.subtype_mk
          (hdiff_cont.div (Complex.continuous_ofReal.comp hdiff_cont.norm) fun q ↦ ?_) _
        exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (he_ne q)) }
  let γ₀ : Path (H₁ (0, 0)) (H₁ (0, 0)) :=
    { toFun := fun t ↦ H₁ (0, t)
      continuous_toFun := H₁.continuous.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := by
        have h01 : pts (0, 1) = pts (0, 0) := by ext; simp [pts]
        ext
        change ((e (pts (0, 1)) : ℂ) - g 0) / ‖(e (pts (0, 1)) : ℂ) - g 0‖ =
          ((e (pts (0, 0)) : ℂ) - g 0) / ‖(e (pts (0, 0)) : ℂ) - g 0‖
        rw [h01] }
  let γ₁ : Path (H₁ (1, 0)) (H₁ (1, 0)) :=
    { toFun := fun t ↦ H₁ (1, t)
      continuous_toFun := H₁.continuous.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := by
        have h11 : pts (1, 1) = pts (1, 0) := by ext; simp [pts]
        ext
        change ((e (pts (1, 1)) : ℂ) - g 0) / ‖(e (pts (1, 1)) : ℂ) - g 0‖ =
          ((e (pts (1, 0)) : ℂ) - g 0) / ‖(e (pts (1, 0)) : ℂ) - g 0‖
        rw [h11] }
  have hdeg_hom : Circle.degree γ₀ = Circle.degree γ₁ := by
    refine Circle.degree_eq_of_homotopy γ₀ γ₁ H₁ (fun _ ↦ rfl) (fun _ ↦ rfl) fun s ↦ ?_
    have hs : pts (s, 0) = pts (s, 1) := by ext; simp [pts]
    ext
    change ((e (pts (s, 0)) : ℂ) - g 0) / ‖(e (pts (s, 0)) : ℂ) - g 0‖ =
      ((e (pts (s, 1)) : ℂ) - g 0) / ‖(e (pts (s, 1)) : ℂ) - g 0‖
    rw [hs]
  let c : Circle := ⟨deriv g 0 / ‖deriv g 0‖, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hd₀)])⟩
  let γrot : Path c c :=
    { toFun := fun t ↦ c * Circle.expLoop t
      continuous_toFun := continuous_const.mul Circle.expLoop.continuous
      source' := by simp
      target' := by simp }
  have hγrot_deg : Circle.degree γrot = 1 := by
    have hcongr := Circle.degree_congr γrot ((Path.refl c).mul Circle.expLoop) fun _ ↦ rfl
    rw [hcongr, Circle.degree_mul, Circle.degree_refl, Circle.degree_expLoop, zero_add]
  have hγ₀_deg : Circle.degree γ₀ = 1 := by
    let z : I → ℂ := fun t ↦ g ((r₀ : ℂ) * (Circle.expLoop t : ℂ)) - g 0
    let w : I → ℂ := fun t ↦ deriv g 0 * ((r₀ : ℂ) * (Circle.expLoop t : ℂ))
    have h_eq : Circle.degree γ₀ = Circle.degree γrot := by
      refine Circle.degree_eq_of_norm_sub_lt γ₀ γrot (z := z) (w := w) ?_ ?_ ?_
      · intro t
        have hr0_eq : r 0 = r₀ := by simp [r]
        have hpts0 : (pts (0, t) : ℂ) = (r₀ : ℂ) * (Circle.expLoop t : ℂ) := by
          simp [pts, hr0_eq]
        change ((e (pts (0, t)) : ℂ) - g 0) / ‖(e (pts (0, t)) : ℂ) - g 0‖ = _
        rw [he (pts (0, t)), hpts0]
      · intro t
        have hw_norm : ‖w t‖ = ‖deriv g 0‖ * r₀ := by
          dsimp [w]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le,
            Circle.norm_coe, mul_one]
        have hmul : (c : ℂ) * (Circle.expLoop t : ℂ) = w t / ‖w t‖ := by
          rw [hw_norm]
          change (deriv g 0 / (‖deriv g 0‖ : ℂ)) * (Circle.expLoop t : ℂ) =
            (deriv g 0 * ((r₀ : ℂ) * (Circle.expLoop t : ℂ))) / ((‖deriv g 0‖ * r₀ : ℝ) : ℂ)
          have hr0_ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
          push_cast; field_simp
        exact hmul
      · intro t
        let u : ℂ := (r₀ : ℂ) * (Circle.expLoop t : ℂ)
        have hu_norm : ‖u‖ = r₀ := by
          dsimp [u]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le, Circle.norm_coe,
            mul_one]
        have hu_dist : dist u 0 < δ := by
          rw [dist_zero_right, hu_norm]
          exact hr₀_lt_δ
        have hbound := hδ_bound hu_dist
        have hzw : z t - w t = g (0 + u) - g 0 - u • deriv g 0 := by
          simp [z, w, u, smul_eq_mul]; ring
        have hw_n : ‖w t‖ = ‖deriv g 0‖ * r₀ := by
          dsimp [w]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le,
            Circle.norm_coe, mul_one]
        rw [hzw, hw_n]
        calc ‖g (0 + u) - g 0 - u • deriv g 0‖ ≤ (‖deriv g 0‖ / 2) * ‖u‖ := hbound
          _ = (‖deriv g 0‖ / 2) * r₀ := by rw [hu_norm]
          _ < ‖deriv g 0‖ * r₀ := by nlinarith [norm_pos_iff.mpr hd₀]
    rw [h_eq, hγrot_deg]
  let loopG0 := dirCircleMap (frontierLoop b) (g 0) (frontierLoop_ne_of_mem hΩ hg0_mem b)
  have hγ₁_eq : Circle.degree γ₁ = loopG0.circleDegree := by
    have hpt1 (t : I) : γ₁ t = (Circle.expLoop.map loopG0.continuous) t := by
      ext
      have hr1 : r 1 = 1 := by simp [r]
      have hpts1 : (pts (1, t) : ℂ) = (Circle.expLoop t : ℂ) := by
        change (r 1 : ℂ) * (Circle.expLoop t : ℂ) = (Circle.expLoop t : ℂ)
        rw [hr1, Complex.ofReal_one, one_mul]
      have hb_eq : (b (Circle.expLoop t) : ℂ) = g (Circle.expLoop t : ℂ) :=
        coe_boundaryHomeomorphOfCaratheodory_apply hΩ hg_bij e he (Circle.expLoop t)
      change ((e (pts (1, t)) : ℂ) - g 0) / ‖(e (pts (1, t)) : ℂ) - g 0‖ =
        ((b (Circle.expLoop t) : ℂ) - g 0) / ‖(b (Circle.expLoop t) : ℂ) - g 0‖
      rw [he (pts (1, t)), hpts1, hb_eq]
    rw [Circle.degree_congr γ₁ (Circle.expLoop.map loopG0.continuous) hpt1,
      ContinuousMap.degree_map_eq_circleDegree_mul, Circle.degree_expLoop, mul_one]
  have hdeg_g0 : loopG0.circleDegree = 1 := by linarith [hdeg_hom, hγ₀_deg, hγ₁_eq]
  obtain ⟨z₀, hz₀_ball, hgz₀⟩ := hg_bij.surjOn hp
  let ctr : I → closedBall (0 : ℂ) 1 := fun s ↦
    ⟨(s : ℝ) • z₀, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg s.2.1]
      calc (s : ℝ) * ‖z₀‖ ≤ 1 * 1 :=
            mul_le_mul s.2.2 (mem_ball_zero_iff.mp hz₀_ball).le (norm_nonneg z₀) zero_le_one
        _ = 1 := one_mul 1⟩
  have hctr_cont : Continuous ctr :=
    Continuous.subtype_mk (continuous_subtype_val.smul continuous_const) _
  have hctr_mem (s : I) : (ctr s : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    change ‖(s : ℝ) • z₀‖ < 1
    rw [norm_smul, Real.norm_of_nonneg s.2.1]
    calc (s : ℝ) * ‖z₀‖ ≤ 1 * ‖z₀‖ := mul_le_mul_of_nonneg_right s.2.2 (norm_nonneg z₀)
      _ = ‖z₀‖ := one_mul _
      _ < 1 := mem_ball_zero_iff.mp hz₀_ball
  have hctr_ne (q : I × I) : (b (Circle.expLoop q.2) : ℂ) - (e (ctr q.1) : ℂ) ≠ 0 := by
    intro h0
    have he_mem : (e (ctr q.1) : ℂ) ∈ Ω := by
      rw [he (ctr q.1)]
      exact hg_bij.mapsTo (hctr_mem q.1)
    have hfr_mem : (e (ctr q.1) : ℂ) ∈ frontier Ω :=
      (sub_eq_zero.mp h0) ▸ (b (Circle.expLoop q.2)).2
    exact (hΩ.isOpen.frontier_eq ▸ hfr_mem).2 he_mem
  let H₂ : C(I × I, Circle) :=
    { toFun := fun q ↦ ⟨((b (Circle.expLoop q.2) : ℂ) - (e (ctr q.1) : ℂ)) /
          ‖(b (Circle.expLoop q.2) : ℂ) - (e (ctr q.1) : ℂ)‖,
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr (hctr_ne q))])⟩
      continuous_toFun := by
        have hdiff_cont : Continuous (fun q : I × I ↦
            (b (Circle.expLoop q.2) : ℂ) - (e (ctr q.1) : ℂ)) :=
          (continuous_subtype_val.comp (b.continuous.comp
            (Circle.expLoop.continuous.comp continuous_snd))).sub
            (continuous_subtype_val.comp (e.continuous.comp (hctr_cont.comp continuous_fst)))
        refine Continuous.subtype_mk
          (hdiff_cont.div (Complex.continuous_ofReal.comp hdiff_cont.norm) fun q ↦ ?_) _
        exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hctr_ne q)) }
  let δ₀ : Path (H₂ (0, 0)) (H₂ (0, 0)) :=
    { toFun := fun t ↦ H₂ (0, t)
      continuous_toFun := H₂.continuous.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := by
        have h01 : Circle.expLoop 1 = Circle.expLoop 0 := by simp
        ext
        change ((b (Circle.expLoop 1) : ℂ) - (e (ctr 0) : ℂ)) /
            ‖(b (Circle.expLoop 1) : ℂ) - (e (ctr 0) : ℂ)‖ =
          ((b (Circle.expLoop 0) : ℂ) - (e (ctr 0) : ℂ)) /
            ‖(b (Circle.expLoop 0) : ℂ) - (e (ctr 0) : ℂ)‖
        rw [h01] }
  let δ₁ : Path (H₂ (1, 0)) (H₂ (1, 0)) :=
    { toFun := fun t ↦ H₂ (1, t)
      continuous_toFun := H₂.continuous.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := by
        have h01 : Circle.expLoop 1 = Circle.expLoop 0 := by simp
        ext
        change ((b (Circle.expLoop 1) : ℂ) - (e (ctr 1) : ℂ)) /
            ‖(b (Circle.expLoop 1) : ℂ) - (e (ctr 1) : ℂ)‖ =
          ((b (Circle.expLoop 0) : ℂ) - (e (ctr 1) : ℂ)) /
            ‖(b (Circle.expLoop 0) : ℂ) - (e (ctr 1) : ℂ)‖
        rw [h01] }
  have hdeg_hom2 : Circle.degree δ₀ = Circle.degree δ₁ :=
    Circle.degree_eq_of_homotopy δ₀ δ₁ H₂ (fun _ ↦ rfl) (fun _ ↦ rfl) fun s ↦ by
      have h01 : Circle.expLoop 0 = Circle.expLoop 1 := by simp
      ext
      change ((b (Circle.expLoop 0) : ℂ) - (e (ctr s) : ℂ)) /
          ‖(b (Circle.expLoop 0) : ℂ) - (e (ctr s) : ℂ)‖ =
        ((b (Circle.expLoop 1) : ℂ) - (e (ctr s) : ℂ)) /
          ‖(b (Circle.expLoop 1) : ℂ) - (e (ctr s) : ℂ)‖
      rw [h01]
  have hδ₀_eq : Circle.degree δ₀ = loopG0.circleDegree := by
    have hpt (t : I) : δ₀ t = (Circle.expLoop.map loopG0.continuous) t := by
      ext
      have hct0 : (e (ctr 0) : ℂ) = g 0 := by rw [he]; simp [ctr]
      change ((b (Circle.expLoop t) : ℂ) - (e (ctr 0) : ℂ)) /
          ‖(b (Circle.expLoop t) : ℂ) - (e (ctr 0) : ℂ)‖ = _
      rw [hct0]; simp [loopG0]
    rw [Circle.degree_congr δ₀ (Circle.expLoop.map loopG0.continuous) hpt,
      ContinuousMap.degree_map_eq_circleDegree_mul, Circle.degree_expLoop, mul_one]
  let loopP := dirCircleMap (frontierLoop b) p (frontierLoop_ne_of_mem hΩ hp b)
  have hδ₁_eq : Circle.degree δ₁ = loopP.circleDegree := by
    have hpt (t : I) : δ₁ t = (Circle.expLoop.map loopP.continuous) t := by
      ext
      have hct1 : (e (ctr 1) : ℂ) = p := by rw [he]; simpa [ctr] using hgz₀
      change ((b (Circle.expLoop t) : ℂ) - (e (ctr 1) : ℂ)) /
          ‖(b (Circle.expLoop t) : ℂ) - (e (ctr 1) : ℂ)‖ = _
      rw [hct1]; simp [loopP]
    rw [Circle.degree_congr δ₁ (Circle.expLoop.map loopP.continuous) hpt,
      ContinuousMap.degree_map_eq_circleDegree_mul, Circle.degree_expLoop, mul_one]
  change loopP.circleDegree = 1
  linarith [hdeg_hom2, hδ₀_eq, hδ₁_eq, hdeg_g0]

/-- A continuous map `F : ℂ → ℂ` on `closure V` is an **orientation-preserving boundary
homeomorphism** from Jordan domain `V` to Jordan domain `W` if `F` restricts to a bijection
`frontier V → frontier W` and, under holomorphic Carathéodory boundary parametrizations of `V`
and `W`, the induced circle homeomorphism has orientation sign `+1`. -/
def IsOrientationPreservingOnBoundary (V W : Set ℂ) (F : ℂ → ℂ) : Prop :=
  IsJordanDomain V ∧ IsJordanDomain W ∧ ContinuousOn F (closure V) ∧
    BijOn F (frontier V) (frontier W) ∧
    ∀ (hV : IsJordanDomain V) (hW : IsJordanDomain W)
      (hFc : ContinuousOn F (closure V)) (hFbij : BijOn F (frontier V) (frontier W))
      (gV : ℂ → ℂ) (eV : closedBall (0 : ℂ) 1 ≃ₜ closure V),
      DifferentiableOn ℂ gV (ball 0 1) →
      ∀ (hgV_bij : BijOn gV (ball 0 1) V)
        (heV : ∀ z : closedBall (0 : ℂ) 1, (eV z : ℂ) = gV z)
        (gW : ℂ → ℂ) (eW : closedBall (0 : ℂ) 1 ≃ₜ closure W),
      DifferentiableOn ℂ gW (ball 0 1) →
      ∀ (hgW_bij : BijOn gW (ball 0 1) W)
        (heW : ∀ z : closedBall (0 : ℂ) 1, (eW z : ℂ) = gW z),
      Homeomorph.circleOrientationHom
        (((boundaryHomeomorphOfCaratheodory hV hgV_bij eV heV).trans
          (frontierHomeomorphOfBijOn hV hFc hFbij)).trans
          (boundaryHomeomorphOfCaratheodory hW hgW_bij eW heW).symm) = 1

/-- Domain Jordan property from `IsOrientationPreservingOnBoundary`. -/
theorem IsOrientationPreservingOnBoundary.isJordanDomain_left {V W : Set ℂ} {F : ℂ → ℂ}
    (h : IsOrientationPreservingOnBoundary V W F) : IsJordanDomain V := h.1

/-- Target Jordan property from `IsOrientationPreservingOnBoundary`. -/
theorem IsOrientationPreservingOnBoundary.isJordanDomain_right {V W : Set ℂ} {F : ℂ → ℂ}
    (h : IsOrientationPreservingOnBoundary V W F) : IsJordanDomain W := h.2.1

/-- Boundary continuity from `IsOrientationPreservingOnBoundary`. -/
theorem IsOrientationPreservingOnBoundary.continuousOn {V W : Set ℂ} {F : ℂ → ℂ}
    (h : IsOrientationPreservingOnBoundary V W F) : ContinuousOn F (closure V) := h.2.2.1

/-- Boundary bijection from `IsOrientationPreservingOnBoundary`. -/
theorem IsOrientationPreservingOnBoundary.bijOn_frontier {V W : Set ℂ} {F : ℂ → ℂ}
    (h : IsOrientationPreservingOnBoundary V W F) : BijOn F (frontier V) (frontier W) := h.2.2.2.1

/-- **Direction-degree characterization of boundary orientation preservation**: given a single
holomorphic Carathéodory parametrization `bV` of `frontier V` and a point `q ∈ W`, `F` is
orientation-preserving on the boundary if and only if the pushed-forward boundary direction loop
around `q` has degree `+1`. -/
theorem isOrientationPreservingOnBoundary_iff_dirLoop {V W : Set ℂ} {F : ℂ → ℂ}
    (hV : IsJordanDomain V) (hW : IsJordanDomain W)
    (hFc : ContinuousOn F (closure V)) (hFbij : BijOn F (frontier V) (frontier W))
    {gV : ℂ → ℂ} (eV : closedBall (0 : ℂ) 1 ≃ₜ closure V)
    (hgV_diff : DifferentiableOn ℂ gV (ball 0 1)) (hgV_bij : BijOn gV (ball 0 1) V)
    (heV : ∀ z : closedBall (0 : ℂ) 1, (eV z : ℂ) = gV z) {q : ℂ} (hq : q ∈ W) :
    IsOrientationPreservingOnBoundary V W F ↔
      (dirCircleMap
        (frontierLoop ((boundaryHomeomorphOfCaratheodory hV hgV_bij eV heV).trans
          (frontierHomeomorphOfBijOn hV hFc hFbij))) q
        (frontierLoop_ne_of_mem hW hq _)).circleDegree = 1 := by
  let bV := boundaryHomeomorphOfCaratheodory hV hgV_bij eV heV
  let bF := frontierHomeomorphOfBijOn hV hFc hFbij
  constructor
  · intro horient
    obtain ⟨gW, _, hgW_diff, hgW_bij, eW, heW⟩ :=
      exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier hW.isOpen hW.isConnected
        hW.isBounded hW.isJordanCurve_frontier
    let bW := boundaryHomeomorphOfCaratheodory hW hgW_bij eW heW
    let hσ : Circle ≃ₜ Circle := (bV.trans bF).trans bW.symm
    have hσ_deg : (hσ : C(Circle, Circle)).circleDegree = 1 := by
      have h1 := congrArg Units.val (horient.2.2.2.2 hV hW hFc hFbij gV eV hgV_diff hgV_bij heV
        gW eW hgW_diff hgW_bij heW)
      simpa [hσ, Homeomorph.val_circleOrientationHom] using h1
    have hloop :
        dirCircleMap (frontierLoop (bV.trans bF)) q (frontierLoop_ne_of_mem hW hq _) =
          (dirCircleMap (frontierLoop bW) q (frontierLoop_ne_of_mem hW hq bW)).comp
            (hσ : C(Circle, Circle)) := by
      ext u; simp [hσ]
    rw [hloop, ContinuousMap.circleDegree_comp,
      circleDegree_dirLoop_caratheodory_eq_one hW hgW_diff hgW_bij eW heW hq, hσ_deg, mul_one]
  · intro hdeg
    refine ⟨hV, hW, hFc, hFbij, fun hV' hW' hFc' hFbij' gV' eV' hgV'_diff hgV'_bij heV'
        gW' eW' hgW'_diff hgW'_bij heW' ↦ ?_⟩
    let bV' := boundaryHomeomorphOfCaratheodory hV' hgV'_bij eV' heV'
    let bW' := boundaryHomeomorphOfCaratheodory hW' hgW'_bij eW' heW'
    let bF' := frontierHomeomorphOfBijOn hV' hFc' hFbij'
    obtain ⟨p, hp⟩ := hV.isConnected.nonempty
    let τ : Circle ≃ₜ Circle := bV'.trans bV.symm
    have hτ_loop :
        dirCircleMap (frontierLoop bV') p (frontierLoop_ne_of_mem hV hp bV') =
          (dirCircleMap (frontierLoop bV) p (frontierLoop_ne_of_mem hV hp bV)).comp
            (τ : C(Circle, Circle)) := by
      ext u; simp [τ]
    have hτ_deg : (τ : C(Circle, Circle)).circleDegree = 1 := by
      have h1 := congrArg ContinuousMap.circleDegree hτ_loop
      rw [ContinuousMap.circleDegree_comp,
        circleDegree_dirLoop_caratheodory_eq_one hV hgV'_diff hgV'_bij eV' heV' hp,
        circleDegree_dirLoop_caratheodory_eq_one hV hgV_diff hgV_bij eV heV hp, one_mul] at h1
      exact h1.symm
    have hloop' :
        dirCircleMap (frontierLoop (bV'.trans bF')) q (frontierLoop_ne_of_mem hW hq _) =
          (dirCircleMap (frontierLoop (bV.trans bF)) q (frontierLoop_ne_of_mem hW hq _)).comp
            (τ : C(Circle, Circle)) := by
      ext u
      have hb : ((bV (τ u) : frontier V) : ℂ) = (bV' u : ℂ) := by
        have hbt : bV (τ u) = bV' u := bV.apply_symm_apply (bV' u)
        exact congrArg Subtype.val hbt
      simp [bF', bF, hb]
    have hdeg' :
        (dirCircleMap (frontierLoop (bV'.trans bF')) q
          (frontierLoop_ne_of_mem hW hq _)).circleDegree = 1 := by
      rw [hloop', ContinuousMap.circleDegree_comp, hdeg, hτ_deg, mul_one]
    let hσ' : Circle ≃ₜ Circle := (bV'.trans bF').trans bW'.symm
    have hloopW :
        dirCircleMap (frontierLoop (bV'.trans bF')) q (frontierLoop_ne_of_mem hW hq _) =
          (dirCircleMap (frontierLoop bW') q (frontierLoop_ne_of_mem hW hq bW')).comp
            (hσ' : C(Circle, Circle)) := by
      ext u; simp [hσ']
    have hσ'_deg : (hσ' : C(Circle, Circle)).circleDegree = 1 := by
      have h1 := congrArg ContinuousMap.circleDegree hloopW
      rw [ContinuousMap.circleDegree_comp,
        circleDegree_dirLoop_caratheodory_eq_one hW' hgW'_diff hgW'_bij eW' heW' hq,
        one_mul, hdeg'] at h1
      exact h1.symm
    exact Units.ext (by simpa [hσ', Homeomorph.val_circleOrientationHom] using hσ'_deg)

/-- **Degree criterion on an arbitrary boundary circle parametrization**: if `γV : Circle ≃ₜ
frontier V` is any boundary homeomorphism and the pushed-forward boundary loop around `q ∈ W` has
the same direction degree as `γV` around `p ∈ V`, then `F` is orientation-preserving on the
boundary. -/
theorem isOrientationPreservingOnBoundary_of_circleHomeomorph {V W : Set ℂ} {F : ℂ → ℂ}
    (hV : IsJordanDomain V) (hW : IsJordanDomain W)
    (hFc : ContinuousOn F (closure V)) (hFbij : BijOn F (frontier V) (frontier W))
    (γV : Circle ≃ₜ frontier V) {p q : ℂ} (hp : p ∈ V) (hq : q ∈ W)
    (hdeg : (dirCircleMap
        (frontierLoop (γV.trans (frontierHomeomorphOfBijOn hV hFc hFbij))) q
        (frontierLoop_ne_of_mem hW hq _)).circleDegree =
      (dirCircleMap (frontierLoop γV) p (frontierLoop_ne_of_mem hV hp γV)).circleDegree) :
    IsOrientationPreservingOnBoundary V W F := by
  obtain ⟨gV, _, hgV_diff, hgV_bij, eV, heV⟩ :=
    exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier hV.isOpen hV.isConnected
      hV.isBounded hV.isJordanCurve_frontier
  let bV := boundaryHomeomorphOfCaratheodory hV hgV_bij eV heV
  let bF := frontierHomeomorphOfBijOn hV hFc hFbij
  let τ : Circle ≃ₜ Circle := γV.trans bV.symm
  have hτ_ne0 : (τ : C(Circle, Circle)).circleDegree ≠ 0 := by
    rcases τ.circleDegree_eq_one_or_neg_one with h1 | h1 <;> simp [h1]
  have h1 :
      dirCircleMap (frontierLoop γV) p (frontierLoop_ne_of_mem hV hp γV) =
        (dirCircleMap (frontierLoop bV) p (frontierLoop_ne_of_mem hV hp bV)).comp
          (τ : C(Circle, Circle)) := by
    ext u; simp [τ]
  have h2 :
      dirCircleMap (frontierLoop (γV.trans bF)) q (frontierLoop_ne_of_mem hW hq _) =
        (dirCircleMap (frontierLoop (bV.trans bF)) q (frontierLoop_ne_of_mem hW hq _)).comp
          (τ : C(Circle, Circle)) := by
    ext u
    have hb : ((bV (τ u) : frontier V) : ℂ) = (γV u : ℂ) := by
      have hbt : bV (τ u) = γV u := bV.apply_symm_apply (γV u)
      exact congrArg Subtype.val hbt
    simp [bF, hb]
  have hdeg_bV :
      (dirCircleMap (frontierLoop (bV.trans bF)) q
        (frontierLoop_ne_of_mem hW hq _)).circleDegree = 1 := by
    have hL := congrArg ContinuousMap.circleDegree h1
    have hR := congrArg ContinuousMap.circleDegree h2
    rw [ContinuousMap.circleDegree_comp,
      circleDegree_dirLoop_caratheodory_eq_one hV hgV_diff hgV_bij eV heV hp, one_mul] at hL
    rw [ContinuousMap.circleDegree_comp] at hR
    have hmul :
        (dirCircleMap (frontierLoop (bV.trans bF)) q
          (frontierLoop_ne_of_mem hW hq _)).circleDegree * (τ : C(Circle, Circle)).circleDegree =
          1 * (τ : C(Circle, Circle)).circleDegree := by
      rw [← hR, hdeg, hL, one_mul]
    exact mul_right_cancel₀ hτ_ne0 hmul
  exact (isOrientationPreservingOnBoundary_iff_dirLoop hV hW hFc hFbij eV hgV_diff hgV_bij
    heV hq).mpr hdeg_bV

/-- The identity map on any Jordan domain is orientation-preserving on the boundary, showing
`IsOrientationPreservingOnBoundary` is non-vacuously inhabited. -/
theorem isOrientationPreservingOnBoundary_id {V : Set ℂ} (hV : IsJordanDomain V) :
    IsOrientationPreservingOnBoundary V V id := by
  obtain ⟨γ⟩ := isJordanCurve_iff.mp hV.isJordanCurve_frontier
  obtain ⟨p, hp⟩ := hV.isConnected.nonempty
  refine isOrientationPreservingOnBoundary_of_circleHomeomorph hV hV continuousOn_id
    (bijOn_id _) γ.symm hp hp ?_
  congr 1


end BoundaryOrientation

section Surjectivity

/-- **Interior of closure of a Jordan domain**: for any Jordan domain `Ω ⊆ ℂ`,
`interior (closure Ω) = Ω`. -/
theorem interior_closure_eq_of_isJordanDomain {Ω : Set ℂ} (hΩ : IsJordanDomain Ω) :
    interior (closure Ω) = Ω := by
  have hΩ_eq : Ω = filledHull (frontier Ω) \ frontier Ω :=
    hΩ.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded hΩ.isOpen hΩ.isBounded
  rw [hΩ_eq, hΩ.isJordanCurve_frontier.closure_filledHull_sdiff,
    hΩ.isJordanCurve_frontier.interior_filledHull]

/-- **Confinement to a convex target (first half of Lemma `onto`)**: if `V` is a bounded open
domain, `W` is bounded, open, and convex, `F` is harmonic on `V`, continuous on `closure V`, and
maps `frontier V` into `closure W`, then `F` maps `closure V` into `closure W`. -/
theorem mapsTo_closure_of_harmonicOnNhd_of_convex {V W : Set ℂ} {F : ℂ → ℂ}
    (hVo : IsOpen V) (hVb : Bornology.IsBounded V)
    (hWc : Convex ℝ W) (hWb : Bornology.IsBounded W)
    (hF : HarmonicOnNhd F V) (hFc : ContinuousOn F (closure V))
    (hfr : MapsTo F (frontier V) (closure W)) :
    MapsTo F (closure V) (closure W) := by
  intro z hz
  by_contra hzW
  have hclW_compact : IsCompact (closure W) := hWb.isCompact_closure
  have hclW_convex : Convex ℝ (closure W) := hWc.closure
  obtain ⟨L, u, hLW, hLz⟩ :=
    geometric_hahn_banach_closed_point hclW_convex hclW_compact.isClosed hzW
  have hLF : HarmonicOnNhd (L ∘ F) V := by
    have hLF_eq : L ∘ F = fun w ↦
        L 1 * (F w).re + L Complex.I * (F w).im := by
      ext w
      have hw : F w = (F w).re • (1 : ℂ) + (F w).im • Complex.I :=
        Complex.ext (by simp [Complex.real_smul]) (by simp [Complex.real_smul])
      conv_lhs => rw [Function.comp_apply, hw, map_add, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul]
      ring
    rw [hLF_eq]
    obtain ⟨hre, him⟩ := harmonicOnNhd_complex_iff.mp hF
    intro w hw
    exact ((hre w hw).const_smul (c := L 1)).add ((him w hw).const_smul (c := L Complex.I))
  have hle : L (F z) ≤ u := by
    have hsub := hLF.subharmonicOn
    refine hsub.le_of_le_frontier hVo hVb (L.continuous.comp_continuousOn hFc)
      (fun _ _ ↦ harmonicAt_const u) continuousOn_const (fun x hx ↦ ?_) z hz
    exact (hLW (F x) (hfr hx)).le
  linarith

/-- **Surjectivity onto a Jordan domain (second half of Lemma `onto`)**: if `V` and `W` are
Jordan domains, `F` is continuous on `closure V`, `F '' closure V ⊆ closure W`, and `F` restricts
to a bijection `frontier V → frontier W`, then `W ⊆ F '' V` (and in fact `F '' closure V =
closure W`). -/
theorem surj_of_continuousOn_of_mapsTo_closure_of_frontier_bijOn {V W : Set ℂ} {F : ℂ → ℂ}
    (hV : IsJordanDomain V) (hW : IsJordanDomain W)
    (hFc : ContinuousOn F (closure V))
    (hmap : MapsTo F (closure V) (closure W))
    (hFbij : BijOn F (frontier V) (frontier W)) :
    W ⊆ F '' V ∧ F '' closure V = closure W := by
  obtain ⟨g, hg_cont, _, hg_bij, eV, heV⟩ :=
    exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier hV.isOpen hV.isConnected
      hV.isBounded hV.isJordanCurve_frontier
  obtain ⟨eW, heW_sph, heW_ball, _⟩ := hW.isJordanCurve_frontier.exists_homeomorph_image_sphere
  have hW_eq : W = filledHull (frontier W) \ frontier W :=
    hW.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded hW.isOpen hW.isBounded
  have hW_img : W ⊆ F '' V := by
    intro w hwW
    by_contra hwF
    have hw_not_cl : w ∉ F '' closure V := by
      rintro ⟨z, hzcl, rfl⟩
      rcases (closure_eq_self_union_frontier V ▸ hzcl : z ∈ V ∪ frontier V) with hzV | hzfr
      · exact hwF ⟨z, hzV, rfl⟩
      · exact (hW.isOpen.frontier_eq ▸ hFbij.mapsTo hzfr).2 hwW
    let p₀ : ℂ := eW.symm w
    have hp₀ : ‖p₀‖ < 1 := by
      rw [← mem_ball_zero_iff]
      have hw_fh : w ∈ filledHull (frontier W) \ frontier W := hW_eq ▸ hwW
      rw [← heW_ball] at hw_fh
      obtain ⟨q, hq, hqw⟩ := hw_fh
      simpa [p₀, ← hqw] using hq
    have hne (z : closedBall (0 : ℂ) 1) : eW.symm (F (eV z)) - p₀ ≠ 0 := by
      intro h0
      have h1 : eW.symm (F (eV z)) = p₀ := sub_eq_zero.mp h0
      have h2 : F (eV z) = w := eW.symm.injective h1
      exact hw_not_cl ⟨(eV z : ℂ), (eV z).2, h2⟩
    let Φ : closedBall (0 : ℂ) 1 → Circle := fun z ↦
      ⟨(eW.symm (F (eV z)) - p₀) / ‖eW.symm (F (eV z)) - p₀‖,
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr (hne z))])⟩
    have hΦ_cont : Continuous Φ := by
      refine Continuous.subtype_mk (Continuous.div ?_ (Complex.continuous_ofReal.comp ?_) ?_) _
      · exact (eW.symm.continuous.comp ((hFc.comp_continuous (continuous_subtype_val.comp
          eV.continuous) fun z ↦ (eV z).2))).sub continuous_const
      · exact ((eW.symm.continuous.comp ((hFc.comp_continuous (continuous_subtype_val.comp
          eV.continuous) fun z ↦ (eV z).2))).sub continuous_const).norm
      · intro z
        exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne z))
    let rpt (s : I) (t : I) : closedBall (0 : ℂ) 1 :=
      ⟨(s : ℝ) • (Circle.expLoop t : ℂ), by
        rw [mem_closedBall_zero_iff, Complex.real_smul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg s.2.1, Circle.norm_coe, mul_one]
        exact s.2.2⟩
    have hrpt_cont : Continuous (fun p : I × I ↦ rpt p.1 p.2) :=
      Continuous.subtype_mk
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp (Circle.expLoop.continuous.comp continuous_snd))) _
    let H : C(I × I, Circle) := ⟨fun p ↦ Φ (rpt p.1 p.2), hΦ_cont.comp hrpt_cont⟩
    let γ₀ : Path (H (0, 0)) (H (0, 0)) := Path.refl (H (0, 0))
    let γ₁ : Path (H (1, 0)) (H (1, 0)) :=
      { toFun := fun t ↦ H (1, t)
        continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
        source' := rfl
        target' := by
          have h10 : rpt 1 0 = rpt 1 1 := by ext; simp [rpt]
          simp [H, h10] }
    have hdeg_eq : Circle.degree γ₀ = Circle.degree γ₁ := by
      refine Circle.degree_eq_of_homotopy γ₀ γ₁ H ?_ ?_ ?_
      · intro t
        have h0 : rpt 0 t = rpt 0 0 := by ext; simp [rpt]
        simp [γ₀, H, h0]
      · intro t; rfl
      · intro s
        have hs : rpt s 0 = rpt s 1 := by ext; simp [rpt]
        simp [H, hs]
    have hdeg0 : Circle.degree γ₀ = 0 := Circle.degree_refl _
    let bV := boundaryHomeomorphOfCaratheodory hV hg_bij eV heV
    let bF := frontierHomeomorphOfBijOn hV hFc hFbij
    let hW_sph : frontier W ≃ₜ Circle :=
      { toFun := fun y ↦ Circle.homeomorphSphere.symm ⟨eW.symm y, by
          have hy : (y : ℂ) ∈ eW '' sphere 0 1 := heW_sph.symm ▸ y.2
          obtain ⟨u, hu, hu_eq⟩ := hy
          simpa [← hu_eq] using hu⟩
        invFun := fun u ↦ ⟨eW (u : ℂ), by
          rw [← heW_sph]
          exact ⟨(u : ℂ), u.2, rfl⟩⟩
        left_inv := fun y ↦ by ext; simp
        right_inv := fun u ↦ by ext; simp
        continuous_toFun := by
          refine Circle.homeomorphSphere.symm.continuous.comp (Continuous.subtype_mk ?_ _)
          exact eW.symm.continuous.comp continuous_subtype_val
        continuous_invFun := by
          refine Continuous.subtype_mk (eW.continuous.comp continuous_subtype_val) _ }
    let h : Circle ≃ₜ Circle := (bV.trans bF).trans hW_sph
    let hCM : C(Circle, Circle) := ⟨h, h.continuous⟩
    have hdeg1 : Circle.degree γ₁ = hCM.circleDegree := by
      let γh := Circle.expLoop.map hCM.continuous
      have h_eq : Circle.degree γ₁ = Circle.degree γh := by
        refine Circle.degree_eq_of_norm_sub_lt γ₁ γh
          (z := fun t ↦ eW.symm (F (eV (rpt 1 t))) - p₀)
          (w := fun t ↦ (h (Circle.expLoop t) : ℂ)) ?_ ?_ ?_
        · intro t; rfl
        · intro t
          simp only [γh, Path.map_coe, Function.comp_apply, Circle.norm_coe, Complex.ofReal_one,
            div_one]
          rfl
        · intro t
          have hzt : eW.symm (F (eV (rpt 1 t))) = (h (Circle.expLoop t) : ℂ) := by
            have heVt : (eV (rpt 1 t) : ℂ) = (bV (Circle.expLoop t) : ℂ) := by
              rw [heV, coe_boundaryHomeomorphOfCaratheodory_apply]
              simp [rpt]
            have hFt : F (eV (rpt 1 t)) = (bF (bV (Circle.expLoop t)) : ℂ) := by
              rw [heVt]; rfl
            have hh : (h (Circle.expLoop t) : ℂ) =
                ((hW_sph (bF (bV (Circle.expLoop t))) : Circle) : ℂ) := rfl
            rw [hh, hFt]
            change eW.symm (bF (bV (Circle.expLoop t)) : ℂ) =
              ((Circle.homeomorphSphere.symm ⟨eW.symm (bF (bV (Circle.expLoop t)) : ℂ), _⟩ :
                Circle) : ℂ)
            rw [← Circle.coe_homeomorphSphere_apply, Circle.homeomorphSphere.apply_symm_apply]
          rw [hzt, sub_sub_cancel_left, norm_neg, Circle.norm_coe]
          exact hp₀
      rw [h_eq, ContinuousMap.degree_map_eq_circleDegree_mul, Circle.degree_expLoop, mul_one]
    rcases h.circleDegree_eq_one_or_neg_one with hd | hd <;> linarith [hdeg_eq, hdeg0, hdeg1]
  refine ⟨hW_img, Subset.antisymm hmap.image_subset ?_⟩
  have hcomp : IsCompact (F '' closure V) :=
    hV.isCompact_closure.image_of_continuousOn hFc
  exact closure_minimal (hW_img.trans (image_mono subset_closure)) hcomp.isClosed

/-- **Lemma (`onto`)**: in the setting of Theorem `\ref{harbi2}` (`V, W` bounded Jordan domains,
`W` convex, `F` harmonic on `V`, continuous on `closure V`, and a bijection on `frontier V →
frontier W`), `F` maps `V` onto `W` and `closure V` onto `closure W`. -/
theorem surjOn_of_harmonicOnNhd_of_convex {V W : Set ℂ} {F : ℂ → ℂ}
    (hV : IsJordanDomain V) (hW : IsJordanDomain W) (hWc : Convex ℝ W)
    (hF : HarmonicOnNhd F V) (hFc : ContinuousOn F (closure V))
    (hFbij : BijOn F (frontier V) (frontier W)) :
    MapsTo F (closure V) (closure W) ∧ W ⊆ F '' V ∧ F '' closure V = closure W := by
  have hmap : MapsTo F (closure V) (closure W) :=
    mapsTo_closure_of_harmonicOnNhd_of_convex hV.isOpen hV.isBounded hWc hW.isBounded
      hF hFc (hFbij.mapsTo.mono_right frontier_subset_closure)
  obtain ⟨hW_sub, hcl_eq⟩ :=
    surj_of_continuousOn_of_mapsTo_closure_of_frontier_bijOn hV hW hFc hmap hFbij
  exact ⟨hmap, hW_sub, hcl_eq⟩

end Surjectivity

section FiniteFibersAndCovering

/-- **Lemma (`finite`)**: if `F : ℂ → ℂ` is a local homeomorphism on a compact set `K`, then
every fiber `K ∩ F ⁻¹' {w}` is finite. -/
theorem finite_preimage_of_isLocalHomeomorphOn {K : Set ℂ} {F : ℂ → ℂ}
    (hK : IsCompact K) (hloc : IsLocalHomeomorphOn F K) (w : ℂ) :
    (K ∩ F ⁻¹' {w}).Finite := by
  refine IsCompact.finite ?_ ?_
  · have hclosed : IsClosed (K ∩ F ⁻¹' {w}) :=
      hloc.continuousOn.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
    exact hK.of_isClosed_subset hclosed inter_subset_left
  · rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro z hz
    obtain ⟨e, hze, rfl⟩ := hloc z hz.1
    refine ⟨e.source, e.open_source, ?_⟩
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    refine ⟨fun ⟨hye, hyK, hyw⟩ ↦ e.injOn hye hze (hyw.trans hz.2.symm), fun hy ↦ ?_⟩
    subst hy
    exact ⟨hze, hz⟩

private lemma isOpen_image_of_isLocalHomeomorphOn {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hloc : IsLocalHomeomorphOn F U) : IsOpen (F '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨e, hze, rfl⟩ := hloc z hz
  refine Filter.mem_of_superset ?_ (image_mono (inter_subset_right : e.source ∩ U ⊆ U))
  exact (e.isOpen_image_source_inter hU).mem_nhds ⟨z, ⟨hze, hz⟩, rfl⟩

private noncomputable def diskHomeomorphOfJordanDomain {Ω : Set ℂ} (hΩ : IsJordanDomain Ω) :
    ball (0 : ℂ) 1 ≃ₜ Ω := by
  let h := exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier hΩ.isOpen
    hΩ.isConnected hΩ.isBounded hΩ.isJordanCurve_frontier
  let g := h.choose
  have hspec := h.choose_spec
  let hg_bij : BijOn g (ball 0 1) Ω := hspec.2.2.1
  let e : closedBall (0 : ℂ) 1 ≃ₜ closure Ω := hspec.2.2.2.choose
  have he : ∀ z : closedBall (0 : ℂ) 1, (e z : ℂ) = g z := hspec.2.2.2.choose_spec
  have hinv_mem (w : Ω) : (e.symm ⟨(w : ℂ), subset_closure w.2⟩ : ℂ) ∈ ball (0 : ℂ) 1 := by
    have hcb : (e.symm ⟨(w : ℂ), subset_closure w.2⟩ : ℂ) ∈ closedBall (0 : ℂ) 1 :=
      (e.symm ⟨(w : ℂ), subset_closure w.2⟩).2
    refine mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp hcb) fun hnorm ↦ ?_)
    obtain ⟨u, hub, hgu⟩ := hg_bij.surjOn w.2
    have hwe : e ⟨u, ball_subset_closedBall hub⟩ =
        e (e.symm ⟨(w : ℂ), subset_closure w.2⟩) := by
      ext
      have hgw : (e (e.symm ⟨(w : ℂ), subset_closure w.2⟩) : ℂ) = w :=
        congrArg Subtype.val (e.apply_symm_apply ⟨(w : ℂ), subset_closure w.2⟩)
      rw [he, hgu, hgw]
    have heq : (⟨u, ball_subset_closedBall hub⟩ : closedBall (0 : ℂ) 1) =
        e.symm ⟨(w : ℂ), subset_closure w.2⟩ := e.injective hwe
    have hu_norm : ‖u‖ < 1 := mem_ball_zero_iff.mp hub
    have hval : u = (e.symm ⟨(w : ℂ), subset_closure w.2⟩ : ℂ) := congrArg Subtype.val heq
    linarith [hval ▸ hu_norm]
  exact
    { toFun := fun z ↦ ⟨g z, hg_bij.mapsTo z.2⟩
      invFun := fun w ↦ ⟨(e.symm ⟨(w : ℂ), subset_closure w.2⟩ : ℂ), hinv_mem w⟩
      left_inv := fun z ↦ by
        ext
        dsimp only
        have h1 : g z = (e ⟨z.1, ball_subset_closedBall z.2⟩ : ℂ) :=
          (he ⟨z.1, ball_subset_closedBall z.2⟩).symm
        have h2 : (⟨g z, subset_closure (hg_bij.mapsTo z.2)⟩ : closure Ω) =
            e ⟨z.1, ball_subset_closedBall z.2⟩ := Subtype.ext h1
        have h3 : e.symm (e ⟨z.1, ball_subset_closedBall z.2⟩) =
            ⟨z.1, ball_subset_closedBall z.2⟩ := e.left_inv ⟨z.1, ball_subset_closedBall z.2⟩
        rw [h2, h3]
      right_inv := fun w ↦ by
        ext
        dsimp only
        have hmem := hinv_mem w
        have h1 := he ⟨(e.symm ⟨(w : ℂ), subset_closure w.2⟩ : ℂ), ball_subset_closedBall hmem⟩
        have h2 : (⟨(e.symm ⟨(w : ℂ), subset_closure w.2⟩ : ℂ), ball_subset_closedBall hmem⟩ :
            closedBall (0 : ℂ) 1) = e.symm ⟨(w : ℂ), subset_closure w.2⟩ := by ext; rfl
        rw [← h1, h2]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨(w : ℂ), subset_closure w.2⟩)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have he_eq : (fun z : ball (0 : ℂ) 1 ↦ g z.1) =
            fun z ↦ (e ⟨z.1, ball_subset_closedBall z.2⟩ : ℂ) :=
          funext fun z ↦ (he ⟨z.1, ball_subset_closedBall z.2⟩).symm
        rw [he_eq]
        exact continuous_subtype_val.comp (e.continuous.comp
          (Continuous.subtype_mk continuous_subtype_val _))
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtype_val.comp (e.symm.continuous.comp
          (Continuous.subtype_mk continuous_subtype_val _)) }

/-- **Automatic confinement from local homeomorphism and boundary mapping**: if `V, W` are Jordan
domains, `F` is a local homeomorphism on `V`, continuous on `closure V`, and maps `frontier V`
into `frontier W`, then `F` maps `V` into `W` and `closure V` into `closure W`. -/
theorem mapsTo_closure_of_isLocalHomeomorphOn_of_frontier_mapsTo {V W : Set ℂ} {F : ℂ → ℂ}
    (hV : IsJordanDomain V) (hW : IsJordanDomain W)
    (hloc : IsLocalHomeomorphOn F V) (hFc : ContinuousOn F (closure V))
    (hfr : MapsTo F (frontier V) (frontier W)) :
    MapsTo F V W ∧ MapsTo F (closure V) (closure W) := by
  have hopen : IsOpen (F '' V) := isOpen_image_of_isLocalHomeomorphOn hV.isOpen hloc
  have hcomp : IsCompact (F '' closure V) := hV.isCompact_closure.image_of_continuousOn hFc
  have hbdd : Bornology.IsBounded (F '' V) :=
    hcomp.isBounded.subset (image_mono subset_closure)
  have hcl_sub : closure (F '' V) ⊆ F '' closure V :=
    closure_minimal (image_mono subset_closure) hcomp.isClosed
  have hfr_sub : frontier (F '' V) ⊆ frontier W := by
    intro y hy
    have hycl : y ∈ F '' closure V := hcl_sub hy.1
    obtain ⟨z, hzcl, rfl⟩ := hycl
    rcases (closure_eq_self_union_frontier V ▸ hzcl : z ∈ V ∪ frontier V) with hzV | hzfr
    · exfalso
      exact (hopen.frontier_eq ▸ hy).2 ⟨z, hzV, rfl⟩
    · exact hfr hzfr
  have hfh : F '' V ⊆ filledHull (frontier W) :=
    subset_filledHull_of_frontier_subset hbdd hfr_sub
  have hint : F '' V ⊆ W := by
    have hsub := interior_maximal hfh hopen
    rw [hW.isJordanCurve_frontier.interior_filledHull,
      ← hW.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded
        hW.isOpen hW.isBounded] at hsub
    exact hsub
  have hFV : MapsTo F V W := image_subset_iff.mp hint
  refine ⟨hFV, fun z hz ↦ ?_⟩
  rcases (closure_eq_self_union_frontier V ▸ hz : z ∈ V ∪ frontier V) with hzV | hzfr
  · exact subset_closure (hFV hzV)
  · exact frontier_subset_closure (hfr hzfr)

/-- **Covering property (repaired Lemma `l2`, structural core)**: if `V, W` are Jordan domains,
`F` is a local homeomorphism on `V`, continuous on `closure V`, and maps `frontier V` into
`frontier W`, then `F` maps `V` into `W` and restricts to a covering map `V → W`. -/
theorem isCoveringMap_of_isLocalHomeomorphOn_of_frontier_mapsTo {V W : Set ℂ} {F : ℂ → ℂ}
    (hV : IsJordanDomain V) (hW : IsJordanDomain W)
    (hloc : IsLocalHomeomorphOn F V) (hFc : ContinuousOn F (closure V))
    (hfr : MapsTo F (frontier V) (frontier W)) :
    ∃ hFV : MapsTo F V W, IsCoveringMap (fun z : V ↦ (⟨F z, hFV z.2⟩ : W)) := by
  have hFV : MapsTo F V W :=
    (mapsTo_closure_of_isLocalHomeomorphOn_of_frontier_mapsTo hV hW hloc hFc hfr).1
  refine ⟨hFV, ?_⟩
  let f : V → ℂ := fun z ↦ F z
  have hpre : f ⁻¹' W = univ := eq_univ_of_forall fun z ↦ hFV z.2
  have hloc_f : IsLocalHomeomorphOn f (f ⁻¹' W) := by
    rw [hpre, ← isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr <|
      hloc.comp hV.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
        fun z _ ↦ z.2
  have hK_f : ∀ K ⊆ W, IsCompact K → IsCompact (f ⁻¹' K) := by
    intro K hKW hK
    have hpre_eq : (Subtype.val : V → ℂ) '' (f ⁻¹' K) = closure V ∩ F ⁻¹' K := by
      ext x
      simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right,
        mem_inter_iff]
      constructor
      · rintro ⟨hxV, hxK⟩
        exact ⟨subset_closure hxV, hxK⟩
      · rintro ⟨hxcl, hxK⟩
        rcases (closure_eq_self_union_frontier V ▸ hxcl : x ∈ V ∪ frontier V) with hxV | hxfr
        · exact ⟨hxV, hxK⟩
        · exfalso
          exact (hW.isOpen.frontier_eq ▸ hfr hxfr).2 (hKW hxK)
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, hpre_eq]
    have hclosed : IsClosed (closure V ∩ F ⁻¹' K) :=
      hFc.preimage_isClosed_of_isClosed isClosed_closure hK.isClosed
    exact hV.isCompact_closure.of_isClosed_subset hclosed inter_subset_left
  have hcov : IsCoveringMapOn f W :=
    IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage hW.isOpen hloc_f hK_f
  let eV : V ≃ₜ f ⁻¹' W := (Homeomorph.Set.univ V).symm.trans (Homeomorph.setCongr hpre.symm)
  have hmap_eq : (fun z : V ↦ (⟨F z, hFV z.2⟩ : W)) = (W.restrictPreimage f) ∘ eV := by
    ext z; rfl
  rw [hmap_eq]
  exact hcov.isCoveringMap_restrictPreimage.comp_homeomorph eV

/-- **Repaired Lemma (`l2`)**: under the proper boundary-preserving hypothesis on Jordan domains
`V, W`, every fiber `V ∩ F ⁻¹' {w}` is finite and has constant cardinality across all `w ∈ W`. -/
theorem ncard_preimage_eq_const_of_isLocalHomeomorphOn {V W : Set ℂ} {F : ℂ → ℂ}
    (hV : IsJordanDomain V) (hW : IsJordanDomain W)
    (hloc : IsLocalHomeomorphOn F V) (hFc : ContinuousOn F (closure V))
    (hfr : MapsTo F (frontier V) (frontier W)) :
    ∀ w₁ ∈ W, ∀ w₂ ∈ W,
      (V ∩ F ⁻¹' {w₁}).Finite ∧ (V ∩ F ⁻¹' {w₁}).ncard = (V ∩ F ⁻¹' {w₂}).ncard := by
  obtain ⟨hFV, hcov⟩ :=
    isCoveringMap_of_isLocalHomeomorphOn_of_frontier_mapsTo hV hW hloc hFc hfr
  have : PreconnectedSpace W :=
    isPreconnected_iff_preconnectedSpace.mp hW.isConnected.isPreconnected
  let p : V → W := fun z ↦ ⟨F z, hFV z.2⟩
  have hfin (w : ℂ) (hw : w ∈ W) : (V ∩ F ⁻¹' {w}).Finite := by
    have hV_eq : V ∩ F ⁻¹' {w} = closure V ∩ F ⁻¹' {w} := by
      ext z
      refine ⟨fun ⟨hzV, hzw⟩ ↦ ⟨subset_closure hzV, hzw⟩, fun ⟨hzcl, hzw⟩ ↦ ?_⟩
      rcases (closure_eq_self_union_frontier V ▸ hzcl : z ∈ V ∪ frontier V) with hzV | hzfr
      · exact ⟨hzV, hzw⟩
      · exfalso
        have hmem : w ∈ frontier W := hzw ▸ hfr hzfr
        exact (hW.isOpen.frontier_eq ▸ hmem).2 hw
    refine IsCompact.finite ?_ ?_
    · rw [hV_eq]
      have hclosed : IsClosed (closure V ∩ F ⁻¹' {w}) :=
        hFc.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
      exact hV.isCompact_closure.of_isClosed_subset hclosed inter_subset_left
    · rw [isDiscrete_iff_forall_mem_exists_isOpen]
      intro z hz
      obtain ⟨e, hze, rfl⟩ := hloc z hz.1
      refine ⟨e.source, e.open_source, ?_⟩
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      refine ⟨fun ⟨hye, hyV, hyw⟩ ↦ e.injOn hye hze (hyw.trans hz.2.symm), fun hy ↦ ?_⟩
      subst hy
      exact ⟨hze, hz⟩
  intro w₁ hw₁ w₂ hw₂
  refine ⟨hfin w₁ hw₁, ?_⟩
  obtain ⟨ν⟩ := IsCoveringMap.nonempty_fiber_equiv hcov ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
  let φ₁ : ↑(V ∩ F ⁻¹' {w₁}) ≃ ↑(p ⁻¹' {⟨w₁, hw₁⟩}) :=
    { toFun := fun z ↦ ⟨⟨z.1, z.2.1⟩, Subtype.ext z.2.2⟩
      invFun := fun z ↦ ⟨z.1.1, z.1.2, congrArg Subtype.val z.2⟩
      left_inv := fun z ↦ Subtype.ext rfl
      right_inv := fun z ↦ Subtype.ext (Subtype.ext rfl) }
  let φ₂ : ↑(V ∩ F ⁻¹' {w₂}) ≃ ↑(p ⁻¹' {⟨w₂, hw₂⟩}) :=
    { toFun := fun z ↦ ⟨⟨z.1, z.2.1⟩, Subtype.ext z.2.2⟩
      invFun := fun z ↦ ⟨z.1.1, z.1.2, congrArg Subtype.val z.2⟩
      left_inv := fun z ↦ Subtype.ext rfl
      right_inv := fun z ↦ Subtype.ext (Subtype.ext rfl) }
  exact Set.ncard_congr' ((φ₁.trans ν).trans φ₂.symm)

/-- **Theorem (`thm1b`, general Jordan-domain form)**: if `V, W` are Jordan domains, `F` is a
local homeomorphism on `V`, continuous on `closure V`, and restricts to a bijection
`frontier V → frontier W`, then `F` is injective on `closure V` and bijective from `V` onto `W`. -/
theorem injOn_closure_of_isLocalHomeomorphOn_of_frontier_bijOn {V W : Set ℂ} {F : ℂ → ℂ}
    (hV : IsJordanDomain V) (hW : IsJordanDomain W)
    (hloc : IsLocalHomeomorphOn F V) (hFc : ContinuousOn F (closure V))
    (hFbij : BijOn F (frontier V) (frontier W)) :
    InjOn F (closure V) ∧ BijOn F V W := by
  obtain ⟨hFV, hcov⟩ :=
    isCoveringMap_of_isLocalHomeomorphOn_of_frontier_mapsTo hV hW hloc hFc hFbij.mapsTo
  let p : V → W := fun z ↦ ⟨F z, hFV z.2⟩
  have : Nonempty V := hV.isConnected.nonempty.coe_sort
  have : Nonempty W := hW.isConnected.nonempty.coe_sort
  have : PreconnectedSpace V :=
    isPreconnected_iff_preconnectedSpace.mp hV.isConnected.isPreconnected
  have : PreconnectedSpace W :=
    isPreconnected_iff_preconnectedSpace.mp hW.isConnected.isPreconnected
  have hp_surj : Function.Surjective p := IsCoveringMap.surjective hcov
  let hBallW : ball (0 : ℂ) 1 ≃ₜ W := diskHomeomorphOfJordanDomain hW
  let hBallWCM : C(ball (0 : ℂ) 1, W) := ⟨hBallW, hBallW.continuous⟩
  let hBallWInvCM : C(W, ball (0 : ℂ) 1) := ⟨hBallW.symm, hBallW.symm.continuous⟩
  obtain ⟨w₀_val, hw₀W⟩ := hW.isConnected.nonempty
  let w₀ : W := ⟨w₀_val, hw₀W⟩
  obtain ⟨v₀, hv₀⟩ := hp_surj w₀
  let x₀ : ball (0 : ℂ) 1 := hBallW.symm w₀
  have hv₀' : p v₀ = hBallWCM x₀ := by simp [hBallWCM, x₀, hv₀]
  obtain ⟨sLift, ⟨-, hs_eq⟩, -⟩ := IsCoveringMap.existsUnique_continuousMap_lifts_of_convex
    hcov (convex_ball (0 : ℂ) 1) hBallWCM x₀ v₀ hv₀'
  let s : C(W, V) := sLift.comp hBallWInvCM
  have hp_s : ∀ w : W, p (s w) = w := fun w ↦ by
    have h1 := congrFun hs_eq (hBallW.symm w)
    simpa [s, hBallWCM, hBallWInvCM] using h1
  have hs_range : Set.range s = univ := by
    have hrange_eq : Set.range s = {v : V | s (p v) = v} := by
      ext v
      refine ⟨?_, fun hv ↦ ⟨p v, hv⟩⟩
      rintro ⟨w, rfl⟩
      simp only [mem_ofPred_eq, hp_s w]
    have hclosed : IsClosed (Set.range s) := by
      rw [hrange_eq]
      exact isClosed_eq (s.continuous.comp (IsCoveringMap.continuous hcov)) continuous_id
    have hps_id : p ∘ s = id := funext hp_s
    have hopen : IsOpen (Set.range s) :=
      ((IsCoveringMap.isLocalHomeomorph hcov).isOpenEmbedding_of_comp
        (hps_id ▸ IsOpenEmbedding.id) s.continuous).isOpen_range
    exact (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left (Set.range_nonempty s).ne_empty
  have hp_bij : Function.Bijective p := by
    refine ⟨fun v₁ v₂ hv ↦ ?_, hp_surj⟩
    have h1 : s (p v₁) = v₁ := by
      obtain ⟨w₁, rfl⟩ := hs_range.symm ▸ mem_univ v₁
      rw [hp_s]
    have h2 : s (p v₂) = v₂ := by
      obtain ⟨w₂, rfl⟩ := hs_range.symm ▸ mem_univ v₂
      rw [hp_s]
    rw [← h1, ← h2, hv]
  have hFV_bij : BijOn F V W := by
    refine ⟨hFV, fun z₁ hz₁ z₂ hz₂ hFeq ↦ ?_, fun w hw ↦ ?_⟩
    · change (p ⟨z₁, hz₁⟩ : ℂ) = (p ⟨z₂, hz₂⟩ : ℂ) at hFeq
      exact congrArg Subtype.val (hp_bij.1 (Subtype.ext hFeq))
    · obtain ⟨v, hv⟩ := hp_bij.2 ⟨w, hw⟩
      exact ⟨v.1, v.2, congrArg Subtype.val hv⟩
  refine ⟨?_, hFV_bij⟩
  rw [closure_eq_self_union_frontier V]
  intro z₁ hz₁ z₂ hz₂ hFeq
  have hW_disj : W ∩ frontier W = ∅ := hW.isOpen.inter_frontier_eq
  rcases hz₁ with hz₁V | hz₁fr <;> rcases hz₂ with hz₂V | hz₂fr
  · exact hFV_bij.injOn hz₁V hz₂V hFeq
  · exfalso
    have hmem : F z₁ ∈ W ∩ frontier W := ⟨hFV hz₁V, hFeq ▸ hFbij.mapsTo hz₂fr⟩
    exact (Set.eq_empty_iff_forall_notMem.mp hW_disj) _ hmem
  · exfalso
    have hmem : F z₂ ∈ W ∩ frontier W := ⟨hFV hz₂V, hFeq.symm ▸ hFbij.mapsTo hz₁fr⟩
    exact (Set.eq_empty_iff_forall_notMem.mp hW_disj) _ hmem
  · exact hFbij.injOn hz₁fr hz₂fr hFeq

/-- **Theorem (`thm1b`)**: if `V, W` are Jordan domains, `F` is harmonic on `V`, continuous on
`closure V`, is an orientation-preserving boundary homeomorphism
(`IsOrientationPreservingOnBoundary V W F`), and `(fderiv ℝ F z).det ≠ 0` everywhere on `V`, then
`F` is injective on `closure V` and bijective from `V` onto `W`. -/
theorem injOn_closure_of_harmonicOnNhd_of_det_ne_zero {V W : Set ℂ} {F : ℂ → ℂ}
    (hV : IsJordanDomain V) (hW : IsJordanDomain W)
    (hF : HarmonicOnNhd F V) (hFc : ContinuousOn F (closure V))
    (horient : IsOrientationPreservingOnBoundary V W F)
    (hdet : ∀ z ∈ V, (fderiv ℝ F z).det ≠ 0) :
    InjOn F (closure V) ∧ BijOn F V W :=
  injOn_closure_of_isLocalHomeomorphOn_of_frontier_bijOn hV hW
    (isLocalHomeomorphOn_of_harmonicOnNhd_of_det_ne_zero hV.isOpen hF hdet)
    hFc horient.bijOn_frontier

end FiniteFibersAndCovering

end Papers.arxiv_2204_09769
