module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, Helge Glöckner, Jørgen
   Riseth, Alexander Schmeding, "Deep neural networks on diffeomorphism groups for optimal shape
   reparameterization", arXiv:2207.11141 (v2), https://arxiv.org/abs/2207.11141, DOI:
   https://doi.org/10.1007/s10543-023-00989-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.CompactSmoothMap.Diffeomorph
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Core Curve Reparametrization, Immersion, and Shape-Space Carriers

Core geometric carriers for parametric curves on `[0, 1]` built on the shared
`LocallyConvex.CompactSmoothMap` and `LocallyConvex.CompactSmoothDiffeomorph` libraries:

* `Papers.arxiv_2207_11141.CurveDiffPlus`: orientation-preserving smooth diffeomorphisms of
  `[0, 1]`, equipped with `Group` structure and canonical bridge to
  `LocallyConvex.CompactBoundaryFixingDiff (⊤ : ℕ∞) unitIntervalSet`.
* `Papers.arxiv_2207_11141.CurveImmersion`, `Papers.arxiv_2207_11141.CurveShapeSpace`:
  smooth immersions `[0, 1] → ℝ^d`, right reparametrization action, and orbit-quotient shape space.

## Main declarations

* `Papers.arxiv_2207_11141.unitIntervalSet`: the closed unit interval `[0, 1] ⊆ ℝ`.
* `Papers.arxiv_2207_11141.CurveDiffPlus`: orientation-preserving `C^∞` diffeomorphism group
  $\mathrm{Diff}^+([0, 1])$.
* `Papers.arxiv_2207_11141.CurveImmersion`: smooth curve immersion space
  $\mathrm{Imm}([0, 1], \mathbb{R}^d)$ with right reparametrization action `reparam`.
* `Papers.arxiv_2207_11141.curveShapeSetoid`, `Papers.arxiv_2207_11141.CurveShapeSpace`:
  orbit quotient $\mathcal{S} = \mathrm{Imm}([0, 1], \mathbb{R}^d) / \mathrm{Diff}^+([0, 1])$.

## Source correspondence

* `main.tex` (`arXiv:2207.11141v2`, Section 2.1, eqs. (2.1)–(2.2),
  lines 210–239).

## Formalization notes

None.
-/

public noncomputable section

open Filter Function LocallyConvex Real Set Topology
open scoped ContDiff

namespace Papers.arxiv_2207_11141

/-! ### 1. Unit Interval and 1D Orientation-Preserving Diffeomorphisms -/

/-- The closed unit interval `[0, 1]` as a subset of `ℝ`. -/
def unitIntervalSet : Set ℝ := Set.Icc (0 : ℝ) 1

theorem unitIntervalSet_def : unitIntervalSet = Set.Icc (0 : ℝ) 1 := by rfl

@[simp, grind =]
theorem mem_unitIntervalSet_iff {x : ℝ} : x ∈ unitIntervalSet ↔ 0 ≤ x ∧ x ≤ 1 := by rfl

/-- `0` belongs to `unitIntervalSet`. -/
theorem zero_mem_unitIntervalSet : (0 : ℝ) ∈ unitIntervalSet := ⟨le_rfl, zero_le_one⟩

/-- `1` belongs to `unitIntervalSet`. -/
theorem one_mem_unitIntervalSet : (1 : ℝ) ∈ unitIntervalSet := ⟨zero_le_one, le_rfl⟩

/-- `unitIntervalSet` is closed. -/
theorem isClosed_unitIntervalSet : IsClosed unitIntervalSet := isClosed_Icc

/-- `unitIntervalSet` is compact. -/
theorem isCompact_unitIntervalSet : IsCompact unitIntervalSet := isCompact_Icc

/-- `unitIntervalSet` is convex over `ℝ`. -/
theorem convex_unitIntervalSet : Convex ℝ unitIntervalSet := convex_Icc 0 1

/-- `unitIntervalSet` has unique derivatives everywhere. -/
theorem uniqueDiffOn_unitIntervalSet : UniqueDiffOn ℝ unitIntervalSet := uniqueDiffOn_Icc_zero_one

/-- The interior of `unitIntervalSet` is `(0, 1)`. -/
theorem interior_unitIntervalSet : interior unitIntervalSet = Ioo (0 : ℝ) 1 := interior_Icc

/-- The topological frontier of `unitIntervalSet` is `{0, 1}`. -/
theorem frontier_unitIntervalSet : frontier unitIntervalSet = {0, 1} :=
  frontier_Icc zero_le_one

/-- Orientation-preserving `C^∞` diffeomorphisms of `[0, 1]`, defined as smooth maps on `[0, 1]`
fixing `0` and `1` with strictly positive derivative everywhere on `[0, 1]`. -/
structure CurveDiffPlus extends CompactSmoothMap unitIntervalSet ℝ where
  /-- Left endpoint condition `φ(0) = 0`. -/
  map_zero : toCompactContDiffMap ⟨0, zero_mem_unitIntervalSet⟩ = 0
  /-- Right endpoint condition `φ(1) = 1`. -/
  map_one : toCompactContDiffMap ⟨1, one_mem_unitIntervalSet⟩ = 1
  /-- Strict positivity of the derivative everywhere on `[0, 1]`. -/
  deriv_pos : ∀ x ∈ unitIntervalSet,
    0 < derivWithin toCompactContDiffMap.extend unitIntervalSet x

namespace CurveDiffPlus

/-- `FunLike` coercion viewing `φ : CurveDiffPlus` as a function `unitIntervalSet → ℝ`. -/
instance instFunLike : FunLike CurveDiffPlus unitIntervalSet ℝ where
  coe φ := φ.toCompactContDiffMap
  coe_injective φ ψ h := by
    cases φ; cases ψ; simp only [mk.injEq]
    exact DFunLike.coe_injective h

@[ext]
theorem ext {φ ψ : CurveDiffPlus} (h : ∀ t : unitIntervalSet, φ t = ψ t) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp, grind =]
theorem coe_toCompactContDiffMap (φ : CurveDiffPlus) (t : unitIntervalSet) :
    φ.toCompactContDiffMap t = φ t := by rfl

/-- Canonical zero-extension of `φ : CurveDiffPlus` to `ℝ`. -/
def extend (φ : CurveDiffPlus) : ℝ → ℝ := φ.toCompactContDiffMap.extend

theorem extend_def (φ : CurveDiffPlus) : φ.extend = φ.toCompactContDiffMap.extend := by rfl

@[simp, grind =]
theorem extend_of_mem (φ : CurveDiffPlus) {x : ℝ} (hx : x ∈ unitIntervalSet) :
    φ.extend x = φ ⟨x, hx⟩ :=
  φ.toCompactContDiffMap.extend_apply_of_mem hx

theorem extend_coe (φ : CurveDiffPlus) (t : unitIntervalSet) : φ.extend t.1 = φ t :=
  φ.extend_of_mem t.2

/-- Smoothness (`C^∞`) of `φ.extend` on `[0, 1]`. -/
theorem contDiffOn_extend (φ : CurveDiffPlus) : ContDiffOn ℝ ∞ φ.extend unitIntervalSet :=
  φ.toCompactContDiffMap.contDiffOn_extend

/-- Derivative of `φ : CurveDiffPlus` at `t ∈ [0, 1]`. -/
def derivAt (φ : CurveDiffPlus) (t : unitIntervalSet) : ℝ :=
  derivWithin φ.extend unitIntervalSet t.1

theorem derivAt_def (φ : CurveDiffPlus) (t : unitIntervalSet) :
    φ.derivAt t = derivWithin φ.extend unitIntervalSet t.1 := by rfl

/-- Within-set differentiability of `φ.extend` at every point of `[0, 1]`. -/
theorem hasDerivWithinAt_extend (φ : CurveDiffPlus) {x : ℝ} (hx : x ∈ unitIntervalSet) :
    HasDerivWithinAt φ.extend (derivWithin φ.extend unitIntervalSet x) unitIntervalSet x :=
  (((contDiffOn_infty_iff_derivWithin uniqueDiffOn_unitIntervalSet).mp
    φ.contDiffOn_extend).1 x hx).hasDerivWithinAt

/-- Ambient differentiability of `φ.extend` on `(0, 1)`. -/
theorem hasDerivAt_extend_Ioo (φ : CurveDiffPlus) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt φ.extend (derivWithin φ.extend unitIntervalSet x) x :=
  (φ.hasDerivWithinAt_extend ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

@[simp, grind =]
theorem apply_zero (φ : CurveDiffPlus) : φ ⟨0, zero_mem_unitIntervalSet⟩ = 0 := φ.map_zero

@[simp, grind =]
theorem apply_one (φ : CurveDiffPlus) : φ ⟨1, one_mem_unitIntervalSet⟩ = 1 := φ.map_one

@[grind =]
theorem extend_zero (φ : CurveDiffPlus) : φ.extend 0 = 0 := by
  rw [φ.extend_of_mem zero_mem_unitIntervalSet, φ.apply_zero]

@[grind =]
theorem extend_one (φ : CurveDiffPlus) : φ.extend 1 = 1 := by
  rw [φ.extend_of_mem one_mem_unitIntervalSet, φ.apply_one]

/-- Strict positivity of `derivWithin φ.extend unitIntervalSet x` for `x ∈ unitIntervalSet`. -/
theorem extend_deriv_pos (φ : CurveDiffPlus) {x : ℝ} (hx : x ∈ unitIntervalSet) :
    0 < derivWithin φ.extend unitIntervalSet x :=
  φ.deriv_pos x hx

/-- Strict positivity of `φ.derivAt t` at every `t : unitIntervalSet`. -/
theorem derivAt_pos (φ : CurveDiffPlus) (t : unitIntervalSet) : 0 < φ.derivAt t :=
  φ.deriv_pos t.1 t.2

/-- Every orientation-preserving diffeomorphism of `[0, 1]` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_extend (φ : CurveDiffPlus) : StrictMonoOn φ.extend unitIntervalSet := by
  refine strictMonoOn_of_deriv_pos convex_unitIntervalSet φ.contDiffOn_extend.continuousOn
    fun x hx ↦ ?_
  rw [unitIntervalSet_def, interior_Icc] at hx
  rw [(φ.hasDerivAt_extend_Ioo hx).deriv]
  exact φ.deriv_pos x ⟨hx.1.le, hx.2.le⟩

/-- `φ.extend` maps `[0, 1]` into `[0, 1]`. -/
theorem mapsTo_extend (φ : CurveDiffPlus) : MapsTo φ.extend unitIntervalSet unitIntervalSet :=
  fun _ hx ↦ ⟨by simpa [φ.extend_zero] using
      φ.strictMonoOn_extend.monotoneOn zero_mem_unitIntervalSet hx hx.1,
    by simpa [φ.extend_one] using
      φ.strictMonoOn_extend.monotoneOn hx one_mem_unitIntervalSet hx.2⟩

/-- Every `φ : CurveDiffPlus` maps `unitIntervalSet` into `unitIntervalSet`. -/
theorem mapsTo (φ : CurveDiffPlus) (t : unitIntervalSet) : φ t ∈ unitIntervalSet := by
  simpa [φ.extend_coe t] using φ.mapsTo_extend t.2

/-- Self-map evaluation of `φ : CurveDiffPlus` on `unitIntervalSet`. -/
def eval (φ : CurveDiffPlus) (t : unitIntervalSet) : unitIntervalSet := ⟨φ t, φ.mapsTo t⟩

@[simp, grind =]
theorem coe_eval (φ : CurveDiffPlus) (t : unitIntervalSet) : (φ.eval t : ℝ) = φ t := by rfl

theorem eval_mk_eq_extend (φ : CurveDiffPlus) {x : ℝ} (hx : x ∈ unitIntervalSet) :
    (φ.eval ⟨x, hx⟩ : ℝ) = φ.extend x := by
  rw [coe_eval, φ.extend_of_mem hx]

private theorem image_extend (φ : CurveDiffPlus) :
    φ.extend '' unitIntervalSet = unitIntervalSet :=
  Subset.antisymm φ.mapsTo_extend.image_subset <| by
    have h : Icc (φ.extend 0) (φ.extend 1) ⊆ φ.extend '' Icc (0 : ℝ) 1 :=
      intermediate_value_Icc zero_le_one φ.contDiffOn_extend.continuousOn
    rwa [φ.extend_zero, φ.extend_one, ← unitIntervalSet_def] at h

/-- Every `φ : CurveDiffPlus` induces a bijection of `[0, 1]`. -/
theorem bijective_eval (φ : CurveDiffPlus) : Function.Bijective φ.eval := by
  refine ⟨fun t₁ t₂ h ↦ Subtype.ext ?_, fun y ↦ ?_⟩
  · apply φ.strictMonoOn_extend.injOn t₁.2 t₂.2
    rw [φ.extend_coe, φ.extend_coe]
    exact congrArg Subtype.val h
  · have hy : y.1 ∈ φ.extend '' unitIntervalSet := by rw [φ.image_extend]; exact y.2
    rcases hy with ⟨x, hx, hfx⟩
    exact ⟨⟨x, hx⟩, Subtype.ext (by simpa [eval, φ.extend_of_mem hx] using hfx)⟩

/-- Canonical homeomorphism of `[0, 1]` induced by `φ : CurveDiffPlus`. -/
def evalHomeomorph (φ : CurveDiffPlus) : unitIntervalSet ≃ₜ unitIntervalSet :=
  have : CompactSpace unitIntervalSet := isCompact_iff_compactSpace.mp isCompact_unitIntervalSet
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ.eval φ.bijective_eval) <|
    Continuous.subtype_mk
      ((φ.contDiffOn_extend.continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2).congr
        fun t ↦ φ.extend_coe t) _

@[simp, grind =]
theorem evalHomeomorph_apply (φ : CurveDiffPlus) (t : unitIntervalSet) :
    φ.evalHomeomorph t = φ.eval t := by rfl

private theorem fderivWithin_extend_isUnit (φ : CurveDiffPlus) {x : ℝ}
    (hx : x ∈ unitIntervalSet) : IsUnit (fderivWithin ℝ φ.extend unitIntervalSet x) := by
  set c : ℝ := derivWithin φ.extend unitIntervalSet x
  have hc : c ≠ 0 := (φ.deriv_pos x hx).ne'
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.equivOfInverse
    (c • ContinuousLinearMap.id ℝ ℝ) (c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (fun _ ↦ by simp [inv_mul_cancel_left₀ hc]) (fun _ ↦ by simp [mul_inv_cancel_left₀ hc])
  have hfd : fderivWithin ℝ φ.extend unitIntervalSet x = (e : ℝ →L[ℝ] ℝ) := by
    rw [(φ.hasDerivWithinAt_extend hx).hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_unitIntervalSet x hx)]
    ext; simp [e]; rfl
  rw [hfd]
  exact ⟨⟨(e : ℝ →L[ℝ] ℝ), (e.symm : ℝ →L[ℝ] ℝ), by ext; simp, by ext; simp⟩, rfl⟩

/-- Canonical `CompactSmoothDiffeomorph unitIntervalSet` associated with `φ : CurveDiffPlus`. -/
def toCompactSmoothDiffeomorph (φ : CurveDiffPlus) :
    CompactSmoothDiffeomorph unitIntervalSet :=
  CompactDiffeomorph.ofHomeomorphFDerivWithinIsUnit uniqueDiffOn_unitIntervalSet le_top
    φ.evalHomeomorph
    (φ.contDiffOn_extend.congr fun x hx ↦ by
      rw [Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩, φ.evalHomeomorph_apply, φ.coe_eval,
        φ.extend_of_mem hx])
    fun x hx ↦ by
      have hcongr : EqOn (Function.extend Subtype.val (fun t : unitIntervalSet ↦
          (φ.evalHomeomorph t : ℝ)) 0) φ.extend unitIntervalSet := fun z hz ↦ by
        rw [Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩, φ.evalHomeomorph_apply, φ.coe_eval,
          φ.extend_of_mem hz]
      rw [fderivWithin_congr hcongr (hcongr hx)]
      exact φ.fderivWithin_extend_isUnit hx

@[simp, grind =]
theorem toCompactSmoothDiffeomorph_apply (φ : CurveDiffPlus) (t : unitIntervalSet) :
    φ.toCompactSmoothDiffeomorph t = φ.eval t := by
  exact CompactDiffeomorph.ofHomeomorphFDerivWithinIsUnit_apply uniqueDiffOn_unitIntervalSet
    le_top φ.evalHomeomorph _ _ t

/-- Every `φ : CurveDiffPlus` fixes `frontier unitIntervalSet = {0, 1}` pointwise. -/
theorem toCompactSmoothDiffeomorph_mem_boundaryFixing (φ : CurveDiffPlus) :
    φ.toCompactSmoothDiffeomorph ∈
      CompactDiffeomorph.boundaryFixingSubgroup (⊤ : ℕ∞) unitIntervalSet := by
  rw [CompactDiffeomorph.mem_boundaryFixingSubgroup_iff]
  intro t ht
  rw [frontier_unitIntervalSet] at ht
  apply Subtype.ext
  rw [toCompactSmoothDiffeomorph_apply, coe_eval]
  rcases ht with ht0 | ht1
  · have ht_eq : t = ⟨0, zero_mem_unitIntervalSet⟩ := Subtype.ext ht0
    rw [ht_eq, φ.apply_zero]
  · have ht1' : t.1 = 1 := mem_singleton_iff.mp ht1
    have ht_eq : t = ⟨1, one_mem_unitIntervalSet⟩ := Subtype.ext ht1'
    rw [ht_eq, φ.apply_one]

/-- Identity orientation-preserving diffeomorphism of `[0, 1]`. -/
def one : CurveDiffPlus where
  toCompactContDiffMap := CompactContDiffMap.idMap (⊤ : ℕ∞) unitIntervalSet
  map_zero := rfl
  map_one := rfl
  deriv_pos x hx := by
    have hEq := CompactContDiffMap.extend_idMap_eqOn (⊤ : ℕ∞) unitIntervalSet
    rw [derivWithin_congr hEq (hEq hx), derivWithin_id x unitIntervalSet
      (uniqueDiffOn_unitIntervalSet x hx)]
    exact zero_lt_one

/-- Composition of orientation-preserving diffeomorphisms of `[0, 1]`. -/
def mul (φ ψ : CurveDiffPlus) : CurveDiffPlus where
  toCompactContDiffMap :=
    (φ.toCompactSmoothDiffeomorph * ψ.toCompactSmoothDiffeomorph).toCompactContDiffMap
  map_zero := by
    change ((φ.toCompactSmoothDiffeomorph (ψ.toCompactSmoothDiffeomorph
      ⟨0, zero_mem_unitIntervalSet⟩)) : ℝ) = 0
    rw [ψ.toCompactSmoothDiffeomorph_apply, φ.toCompactSmoothDiffeomorph_apply, coe_eval]
    rw [show ψ.eval ⟨0, zero_mem_unitIntervalSet⟩ = ⟨0, zero_mem_unitIntervalSet⟩ from
      Subtype.ext ψ.apply_zero, φ.apply_zero]
  map_one := by
    change ((φ.toCompactSmoothDiffeomorph (ψ.toCompactSmoothDiffeomorph
      ⟨1, one_mem_unitIntervalSet⟩)) : ℝ) = 1
    rw [ψ.toCompactSmoothDiffeomorph_apply, φ.toCompactSmoothDiffeomorph_apply, coe_eval]
    rw [show ψ.eval ⟨1, one_mem_unitIntervalSet⟩ = ⟨1, one_mem_unitIntervalSet⟩ from
      Subtype.ext ψ.apply_one, φ.apply_one]
  deriv_pos x hx := by
    have hEq : EqOn
        (φ.toCompactSmoothDiffeomorph * ψ.toCompactSmoothDiffeomorph).toCompactContDiffMap.extend
        (φ.extend ∘ ψ.extend) unitIntervalSet := fun z hz ↦ by
      rw [CompactContDiffMap.extend_apply_of_mem _ hz,
        CompactDiffeomorph.toCompactContDiffMap_apply, CompactDiffeomorph.mul_apply,
        ψ.toCompactSmoothDiffeomorph_apply, φ.toCompactSmoothDiffeomorph_apply, coe_eval,
        Function.comp_apply, ψ.extend_of_mem hz, ← φ.extend_coe (ψ.eval ⟨z, hz⟩)]
      rfl
    have hcomp := (φ.hasDerivWithinAt_extend (ψ.mapsTo_extend hx)).comp x
      (ψ.hasDerivWithinAt_extend hx) ψ.mapsTo_extend
    rw [(hcomp.congr hEq (hEq hx)).derivWithin (uniqueDiffOn_unitIntervalSet x hx)]
    exact mul_pos (φ.deriv_pos (ψ.extend x) (ψ.mapsTo_extend hx)) (ψ.deriv_pos x hx)

/-- Smooth inverse of an orientation-preserving diffeomorphism of `[0, 1]`. -/
def inv (φ : CurveDiffPlus) : CurveDiffPlus where
  toCompactContDiffMap := φ.toCompactSmoothDiffeomorph⁻¹.toCompactContDiffMap
  map_zero := by
    have h0 : (0 : ℝ) ∈ frontier unitIntervalSet := by
      rw [frontier_unitIntervalSet]; exact Or.inl rfl
    have hfix := (CompactDiffeomorph.boundaryFixingSubgroup (⊤ : ℕ∞) unitIntervalSet).inv_mem
      φ.toCompactSmoothDiffeomorph_mem_boundaryFixing ⟨0, zero_mem_unitIntervalSet⟩ h0
    exact congrArg Subtype.val hfix
  map_one := by
    have h1 : (1 : ℝ) ∈ frontier unitIntervalSet := by
      rw [frontier_unitIntervalSet]; exact Or.inr rfl
    have hfix := (CompactDiffeomorph.boundaryFixingSubgroup (⊤ : ℕ∞) unitIntervalSet).inv_mem
      φ.toCompactSmoothDiffeomorph_mem_boundaryFixing ⟨1, one_mem_unitIntervalSet⟩ h1
    exact congrArg Subtype.val hfix
  deriv_pos y hy := by
    let g := φ.toCompactSmoothDiffeomorph⁻¹.toCompactContDiffMap.extend
    have hg_cd : ContDiffOn ℝ ∞ g unitIntervalSet :=
      φ.toCompactSmoothDiffeomorph⁻¹.contDiffOn_extend_toFun
    have hg_maps : MapsTo g unitIntervalSet unitIntervalSet := fun z hz ↦ by
      dsimp only [g]
      rw [CompactContDiffMap.extend_apply_of_mem _ hz]
      exact (φ.toCompactSmoothDiffeomorph⁻¹ ⟨z, hz⟩).2
    have hEq : EqOn (φ.extend ∘ g) id unitIntervalSet := fun z hz ↦ by
      dsimp only [Function.comp_apply, id_eq, g]
      rw [CompactContDiffMap.extend_apply_of_mem _ hz]
      have h1 := φ.toCompactSmoothDiffeomorph.apply_symm_apply ⟨z, hz⟩
      rw [← CompactDiffeomorph.inv_apply, φ.toCompactSmoothDiffeomorph_apply] at h1
      simpa [φ.extend_coe] using congrArg Subtype.val h1
    have hcomp := (φ.hasDerivWithinAt_extend (hg_maps hy)).comp y
      (((contDiffOn_infty_iff_derivWithin uniqueDiffOn_unitIntervalSet).mp hg_cd).1 y
        hy).hasDerivWithinAt hg_maps
    have hid := (hasDerivWithinAt_id y unitIntervalSet).congr hEq (hEq hy)
    have hmul : derivWithin φ.extend unitIntervalSet (g y) *
        derivWithin g unitIntervalSet y = 1 := by
      rw [← hcomp.derivWithin (uniqueDiffOn_unitIntervalSet y hy),
        hid.derivWithin (uniqueDiffOn_unitIntervalSet y hy)]
    have hpos : 0 < derivWithin φ.extend unitIntervalSet (g y) := φ.deriv_pos (g y) (hg_maps hy)
    nlinarith

/-- Group structure on `CurveDiffPlus` under composition. -/
instance instGroup : Group CurveDiffPlus where
  one := one
  mul := mul
  inv := inv
  mul_assoc φ ψ χ := ext fun t ↦ by
    change ((φ.toCompactSmoothDiffeomorph * ψ.toCompactSmoothDiffeomorph *
      χ.toCompactSmoothDiffeomorph) t : ℝ) = _
    rw [mul_assoc]; rfl
  one_mul φ := ext fun t ↦ by
    change ((1 * φ.toCompactSmoothDiffeomorph) t : ℝ) = φ t
    simp
  mul_one φ := ext fun t ↦ by
    change ((φ.toCompactSmoothDiffeomorph * 1) t : ℝ) = φ t
    simp
  inv_mul_cancel φ := ext fun t ↦ by
    change ((φ.toCompactSmoothDiffeomorph⁻¹ * φ.toCompactSmoothDiffeomorph) t : ℝ) = t.1
    simp

@[simp, grind =]
theorem one_apply (t : unitIntervalSet) : (1 : CurveDiffPlus) t = t.1 := by rfl

@[simp, grind =]
theorem one_eval (t : unitIntervalSet) : (1 : CurveDiffPlus).eval t = t := by rfl

@[simp, grind =]
theorem mul_apply (φ ψ : CurveDiffPlus) (t : unitIntervalSet) :
    (φ * ψ) t = φ (ψ.eval t) := by
  change ((φ.toCompactSmoothDiffeomorph * ψ.toCompactSmoothDiffeomorph) t : ℝ) = φ (ψ.eval t)
  simp

@[simp, grind =]
theorem mul_eval (φ ψ : CurveDiffPlus) (t : unitIntervalSet) :
    (φ * ψ).eval t = φ.eval (ψ.eval t) := by
  ext; exact mul_apply φ ψ t

@[simp, grind =]
theorem inv_eval_eval (φ : CurveDiffPlus) (t : unitIntervalSet) :
    φ⁻¹.eval (φ.eval t) = t := by
  have h := congrArg (fun ψ : CurveDiffPlus ↦ ψ.eval t) (inv_mul_cancel φ)
  rwa [mul_eval, one_eval] at h

@[simp, grind =]
theorem eval_inv_eval (φ : CurveDiffPlus) (t : unitIntervalSet) :
    φ.eval (φ⁻¹.eval t) = t := by
  have h := congrArg (fun ψ : CurveDiffPlus ↦ ψ.eval t) (mul_inv_cancel φ)
  rwa [mul_eval, one_eval] at h

@[simp, grind =]
theorem toCompactSmoothDiffeomorph_one :
    (1 : CurveDiffPlus).toCompactSmoothDiffeomorph = 1 := by
  ext t
  change ((1 : CurveDiffPlus).eval t : ℝ) =
    ((1 : CompactSmoothDiffeomorph unitIntervalSet) t : ℝ)
  simp

@[simp, grind =]
theorem toCompactSmoothDiffeomorph_mul (φ ψ : CurveDiffPlus) :
    (φ * ψ).toCompactSmoothDiffeomorph =
      φ.toCompactSmoothDiffeomorph * ψ.toCompactSmoothDiffeomorph := by
  ext t; simp

end CurveDiffPlus

/-! ### 2. Curve Immersions, Right Reparametrization Action, and Curve Shape Space -/

/-- Pre-shape space of smooth immersions `[0, 1] → ℝ^d` with everywhere nonvanishing velocity. -/
structure CurveImmersion (d : ℕ) extends
    CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d)) where
  /-- Immersion condition `c'(t) ≠ 0` everywhere on `[0, 1]`. -/
  deriv_ne_zero : ∀ t ∈ unitIntervalSet,
    derivWithin toCompactContDiffMap.extend unitIntervalSet t ≠ 0

namespace CurveImmersion

variable {d : ℕ}

/-- `FunLike` coercion viewing `c : CurveImmersion d` as
`unitIntervalSet → EuclideanSpace ℝ (Fin d)`. -/
instance instFunLike : FunLike (CurveImmersion d) unitIntervalSet (EuclideanSpace ℝ (Fin d)) where
  coe c := c.toCompactContDiffMap
  coe_injective c₁ c₂ h := by
    cases c₁; cases c₂; simp only [mk.injEq]
    exact DFunLike.coe_injective h

@[ext]
theorem ext {c₁ c₂ : CurveImmersion d} (h : ∀ t : unitIntervalSet, c₁ t = c₂ t) : c₁ = c₂ :=
  DFunLike.ext c₁ c₂ h

@[simp, grind =]
theorem coe_toCompactContDiffMap (c : CurveImmersion d) (t : unitIntervalSet) :
    c.toCompactContDiffMap t = c t := by rfl

/-- Canonical zero-extension of `c : CurveImmersion d` to `ℝ`. -/
def extend (c : CurveImmersion d) : ℝ → EuclideanSpace ℝ (Fin d) :=
  c.toCompactContDiffMap.extend

theorem extend_def (c : CurveImmersion d) : c.extend = c.toCompactContDiffMap.extend := by rfl

@[simp, grind =]
theorem extend_of_mem (c : CurveImmersion d) {x : ℝ} (hx : x ∈ unitIntervalSet) :
    c.extend x = c ⟨x, hx⟩ :=
  c.toCompactContDiffMap.extend_apply_of_mem hx

theorem extend_coe (c : CurveImmersion d) (t : unitIntervalSet) : c.extend t.1 = c t :=
  c.extend_of_mem t.2

/-- Smoothness (`C^∞`) of `c.extend` on `[0, 1]`. -/
theorem contDiffOn_extend (c : CurveImmersion d) : ContDiffOn ℝ ∞ c.extend unitIntervalSet :=
  c.toCompactContDiffMap.contDiffOn_extend

/-- Velocity vector `c'(t)` at `t ∈ [0, 1]`. -/
def derivAt (c : CurveImmersion d) (t : unitIntervalSet) : EuclideanSpace ℝ (Fin d) :=
  derivWithin c.extend unitIntervalSet t.1

theorem derivAt_def (c : CurveImmersion d) (t : unitIntervalSet) :
    c.derivAt t = derivWithin c.extend unitIntervalSet t.1 := by rfl

/-- Within-set differentiability of `c.extend` at every `t ∈ [0, 1]`. -/
theorem hasDerivWithinAt_extend (c : CurveImmersion d) {t : ℝ} (ht : t ∈ unitIntervalSet) :
    HasDerivWithinAt c.extend (derivWithin c.extend unitIntervalSet t) unitIntervalSet t :=
  (((contDiffOn_infty_iff_derivWithin uniqueDiffOn_unitIntervalSet).mp
    c.contDiffOn_extend).1 t ht).hasDerivWithinAt

/-- Nonvanishing of `derivWithin c.extend unitIntervalSet t` for `t ∈ unitIntervalSet`. -/
theorem extend_deriv_ne_zero (c : CurveImmersion d) {t : ℝ} (ht : t ∈ unitIntervalSet) :
    derivWithin c.extend unitIntervalSet t ≠ 0 :=
  c.deriv_ne_zero t ht

/-- Nonvanishing velocity `c.derivAt t ≠ 0` at every `t : unitIntervalSet`. -/
theorem derivAt_ne_zero (c : CurveImmersion d) (t : unitIntervalSet) : c.derivAt t ≠ 0 :=
  c.deriv_ne_zero t.1 t.2

/-- Right reparametrization `(c, φ) ↦ c ∘ φ` of a smooth curve immersion by `φ : CurveDiffPlus`. -/
def reparam (c : CurveImmersion d) (φ : CurveDiffPlus) : CurveImmersion d where
  toCompactContDiffMap := CompactContDiffMap.ofContDiffOn (c.extend ∘ φ.extend)
    (c.contDiffOn_extend.comp φ.contDiffOn_extend φ.mapsTo_extend)
  deriv_ne_zero x hx := by
    have hEq := CompactContDiffMap.extend_ofContDiffOn_eqOn (m := ⊤) (Ω := unitIntervalSet)
      (c.extend ∘ φ.extend) (c.contDiffOn_extend.comp φ.contDiffOn_extend φ.mapsTo_extend)
    have hcomp := (c.hasDerivWithinAt_extend (φ.mapsTo_extend hx)).scomp x
      (φ.hasDerivWithinAt_extend hx) φ.mapsTo_extend
    rw [(hcomp.congr hEq (hEq hx)).derivWithin (uniqueDiffOn_unitIntervalSet x hx)]
    exact smul_ne_zero (φ.deriv_pos x hx).ne' (c.deriv_ne_zero (φ.extend x) (φ.mapsTo_extend hx))

@[simp, grind =]
theorem reparam_apply (c : CurveImmersion d) (φ : CurveDiffPlus) (t : unitIntervalSet) :
    c.reparam φ t = c (φ.eval t) := by
  change (c.reparam φ).toCompactContDiffMap t = c (φ.eval t)
  simp [reparam, Function.comp_apply, c.extend_of_mem (φ.mapsTo t), CurveDiffPlus.eval]

@[simp, grind =]
theorem reparam_one (c : CurveImmersion d) : c.reparam 1 = c := by
  ext t; simp

@[simp, grind =]
theorem reparam_mul (c : CurveImmersion d) (φ ψ : CurveDiffPlus) :
    c.reparam (φ * ψ) = (c.reparam φ).reparam ψ := by
  ext t; simp

/-- Chain rule for the velocity of a reparametrized curve immersion. -/
theorem derivAt_reparam (c : CurveImmersion d) (φ : CurveDiffPlus) (t : unitIntervalSet) :
    (c.reparam φ).derivAt t = φ.derivAt t • c.derivAt (φ.eval t) := by
  have hEq : EqOn (c.reparam φ).extend (c.extend ∘ φ.extend) unitIntervalSet := fun z hz ↦ by
    rw [(c.reparam φ).extend_of_mem hz, reparam_apply, Function.comp_apply, φ.extend_of_mem hz,
      ← c.extend_coe (φ.eval ⟨z, hz⟩)]
    rfl
  have hcomp := (c.hasDerivWithinAt_extend (φ.mapsTo_extend t.2)).scomp t.1
    (φ.hasDerivWithinAt_extend t.2) φ.mapsTo_extend
  have hderiv := (hcomp.congr hEq (hEq t.2)).derivWithin (uniqueDiffOn_unitIntervalSet t.1 t.2)
  rw [φ.extend_coe t] at hderiv
  exact hderiv

/-- Right group action of `CurveDiffPlus` on `CurveImmersion d` via `MulOpposite`. -/
instance instMulActionOp : MulAction CurveDiffPlusᵐᵒᵖ (CurveImmersion d) where
  smul φ c := c.reparam φ.unop
  one_smul c := c.reparam_one
  mul_smul φ ψ c := c.reparam_mul ψ.unop φ.unop

end CurveImmersion

/-- Orbit equivalence relation on `CurveImmersion d` under reparametrization by `CurveDiffPlus`. -/
@[expose] def curveShapeSetoid (d : ℕ) : Setoid (CurveImmersion d) where
  r c₁ c₂ := ∃ φ : CurveDiffPlus, c₁.reparam φ = c₂
  iseqv :=
    ⟨fun c ↦ ⟨1, c.reparam_one⟩,
     fun ⟨φ, h⟩ ↦ ⟨φ⁻¹, by rw [← h, ← CurveImmersion.reparam_mul, mul_inv_cancel,
       CurveImmersion.reparam_one]⟩,
     fun ⟨φ, h₁⟩ ⟨ψ, h₂⟩ ↦ ⟨φ * ψ, by rw [CurveImmersion.reparam_mul, h₁, h₂]⟩⟩

@[simp, grind =]
theorem curveShapeSetoid_r_iff {d : ℕ} {c₁ c₂ : CurveImmersion d} :
    (curveShapeSetoid d).r c₁ c₂ ↔ ∃ φ : CurveDiffPlus, c₁.reparam φ = c₂ := Iff.rfl

/-- Curve shape space `Imm([0, 1], ℝ^d) / Diff⁺([0, 1])` as the orbit quotient. -/
abbrev CurveShapeSpace (d : ℕ) : Type := Quotient (curveShapeSetoid d)

end Papers.arxiv_2207_11141
