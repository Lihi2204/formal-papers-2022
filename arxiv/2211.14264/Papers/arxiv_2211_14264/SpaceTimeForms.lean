module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José F. Cariñena, José Fernández-Núñez,
   "Some Applications of Affine in Velocities Lagrangians in Two-dimensional Systems",
   arXiv:2211.14264 (v1), https://arxiv.org/abs/2211.14264. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Coordinate Calculus, Differential Forms, and Vector Fields on $\mathbb{R} \times \mathbb{R}^2$

This module sets up the coordinate calculus, smooth basis 1-forms $dt, dx, dy$, volume 3-form
$\Omega = dt \wedge dx \wedge dy$, exterior derivative $df$, and smooth vector fields on open
subsets $U \subseteq \mathbb{R} \times \mathbb{R}^2$ used throughout the formalization of
Cariñena and Fernández-Núñez (`arXiv:2211.14264v1`).

## Main declarations

* `Papers.arxiv_2211_14264.SpaceTime2D`: the extended configuration space
  $\mathbb{R} \times \mathbb{R}^2$ with coordinates `(t, x, y)`.
* `Papers.arxiv_2211_14264.dtPartOn`, `dxPartOn`, `dyPartOn`: coordinate partial derivatives
  $\partial_t, \partial_x, \partial_y$ on an open $U \subseteq \mathbb{R} \times \mathbb{R}^2$.
* `Papers.arxiv_2211_14264.dtForm`, `dxForm`, `dyForm`, `volumeForm3D`: canonical basis
  1-forms $dt, dx, dy$ and standard volume 3-form $\Omega = dt \wedge dx \wedge dy$ on $U$.
* `Papers.arxiv_2211_14264.smulSmoothForm`, `dSmoothFn`: smooth scalar multiplication and
  exterior derivative $df$ of smooth functions on $U$.
* `Papers.arxiv_2211_14264.VectorField3D`: smooth time-dependent vector fields
  $V = V_t \partial_t + V_x \partial_x + V_y \partial_y$ on $U$.

## Source correspondence

* Coordinate conventions, differential forms, and vector fields on $\mathbb{R} \times \mathbb{R}^2$
  in `main.tex` (Sections 2–4).
-/

public section

noncomputable section

open Set Filter TopologicalSpace TauCeti
open scoped Manifold Topology ContDiff

namespace Papers.arxiv_2211_14264

/-- The extended configuration space $\mathbb{R} \times \mathbb{R}^2$ with coordinates
`(t, x, y)`. -/
abbrev SpaceTime2D : Type := ℝ × ℝ × ℝ

/-- Standard basis vector `e_t = (1, 0, 0)` in `SpaceTime2D`. -/
def eT : SpaceTime2D := (1, 0, 0)

/-- Standard basis vector `e_x = (0, 1, 0)` in `SpaceTime2D`. -/
def eX : SpaceTime2D := (0, 1, 0)

/-- Standard basis vector `e_y = (0, 0, 1)` in `SpaceTime2D`. -/
def eY : SpaceTime2D := (0, 0, 1)

lemma eT_eq : eT = (1, 0, 0) := by rw [eT]
lemma eX_eq : eX = (0, 1, 0) := by rw [eX]
lemma eY_eq : eY = (0, 0, 1) := by rw [eY]

/-- Time coordinate `t` on `SpaceTime2D`. -/
def tCoord (p : SpaceTime2D) : ℝ := p.1

/-- First spatial coordinate `x` on `SpaceTime2D`. -/
def xCoord (p : SpaceTime2D) : ℝ := p.2.1

/-- Second spatial coordinate `y` on `SpaceTime2D`. -/
def yCoord (p : SpaceTime2D) : ℝ := p.2.2

/-- Partial derivative $\partial_t f$ of a function on `SpaceTime2D`. -/
def dtPart (f : SpaceTime2D → ℝ) (p : SpaceTime2D) : ℝ := fderiv ℝ f p eT

/-- Partial derivative $\partial_x f$ of a function on `SpaceTime2D`. -/
def dxPart (f : SpaceTime2D → ℝ) (p : SpaceTime2D) : ℝ := fderiv ℝ f p eX

/-- Partial derivative $\partial_y f$ of a function on `SpaceTime2D`. -/
def dyPart (f : SpaceTime2D → ℝ) (p : SpaceTime2D) : ℝ := fderiv ℝ f p eY

@[simp] lemma dtPart_apply (f : SpaceTime2D → ℝ) (p : SpaceTime2D) :
    dtPart f p = fderiv ℝ f p eT := by rw [dtPart]
@[simp] lemma dxPart_apply (f : SpaceTime2D → ℝ) (p : SpaceTime2D) :
    dxPart f p = fderiv ℝ f p eX := by rw [dxPart]
@[simp] lemma dyPart_apply (f : SpaceTime2D → ℝ) (p : SpaceTime2D) :
    dyPart f p = fderiv ℝ f p eY := by rw [dyPart]

/-- Expand a vector `v : SpaceTime2D` in the coordinate basis `(eT, eX, eY)`. -/
lemma spaceTime2D_eq_sum_basis (v : SpaceTime2D) :
    v = v.1 • eT + v.2.1 • eX + v.2.2 • eY := by
  ext <;> simp [eT, eX, eY]

/-- Directional derivative of a function on `SpaceTime2D` in coordinates. -/
lemma fderiv_spaceTime2D_apply (f : SpaceTime2D → ℝ) (p v : SpaceTime2D) :
    fderiv ℝ f p v = v.1 * dtPart f p + v.2.1 * dxPart f p + v.2.2 * dyPart f p := by
  conv_lhs => rw [spaceTime2D_eq_sum_basis v]
  simp only [map_add, map_smul, smul_eq_mul, dtPart, dxPart, dyPart]

/-- Extend a function `g : U → ℝ` on an open subset `U : Opens SpaceTime2D` by zero outside `U`. -/
def extendByZeroFn {U : Opens SpaceTime2D} (g : U → ℝ) (p : SpaceTime2D) : ℝ := by
  classical
  exact if hp : p ∈ U then g ⟨p, hp⟩ else 0

@[simp]
lemma extendByZeroFn_of_mem {U : Opens SpaceTime2D} (g : U → ℝ) {p : SpaceTime2D} (hp : p ∈ U) :
    extendByZeroFn g p = g ⟨p, hp⟩ := by
  classical
  simp [extendByZeroFn, hp]

/-- Partial derivative $\partial_t g$ of a function `g : U → ℝ` on an open subset `U`. -/
def dtPartOn {U : Opens SpaceTime2D} (g : U → ℝ) (u : U) : ℝ :=
  dtPart (extendByZeroFn g) u.1

/-- Partial derivative $\partial_x g$ of a function `g : U → ℝ` on an open subset `U`. -/
def dxPartOn {U : Opens SpaceTime2D} (g : U → ℝ) (u : U) : ℝ :=
  dxPart (extendByZeroFn g) u.1

/-- Partial derivative $\partial_y g$ of a function `g : U → ℝ` on an open subset `U`. -/
def dyPartOn {U : Opens SpaceTime2D} (g : U → ℝ) (u : U) : ℝ :=
  dyPart (extendByZeroFn g) u.1

@[simp] lemma dtPartOn_apply {U : Opens SpaceTime2D} (g : U → ℝ) (u : U) :
    dtPartOn g u = fderiv ℝ (extendByZeroFn g) u.1 eT := by rw [dtPartOn, dtPart]
@[simp] lemma dxPartOn_apply {U : Opens SpaceTime2D} (g : U → ℝ) (u : U) :
    dxPartOn g u = fderiv ℝ (extendByZeroFn g) u.1 eX := by rw [dxPartOn, dxPart]
@[simp] lemma dyPartOn_apply {U : Opens SpaceTime2D} (g : U → ℝ) (u : U) :
    dyPartOn g u = fderiv ℝ (extendByZeroFn g) u.1 eY := by rw [dyPartOn, dyPart]

/-- Compute $\partial_t g(u)$ from a global function `G : SpaceTime2D → ℝ` agreeing with `g`
on `U` with Fréchet derivative `G'` at `u.1`. -/
lemma dtPartOn_eq_of_hasFDerivAt {U : Opens SpaceTime2D} {g : U → ℝ}
    {G : SpaceTime2D → ℝ} (hagree : ∀ (p : SpaceTime2D) (hp : p ∈ U), g ⟨p, hp⟩ = G p)
    {u : U} {G' : SpaceTime2D →L[ℝ] ℝ} (hG : HasFDerivAt G G' u.1) :
    dtPartOn g u = G' eT := by
  have heq : extendByZeroFn g =ᶠ[𝓝 u.1] G := by
    filter_upwards [U.isOpen.mem_nhds u.2] with p hp
    rw [extendByZeroFn_of_mem _ hp, hagree p hp]
  simp only [dtPartOn_apply, heq.fderiv_eq, hG.fderiv]

/-- Compute $\partial_x g(u)$ from a global function `G : SpaceTime2D → ℝ` agreeing with `g`
on `U` with Fréchet derivative `G'` at `u.1`. -/
lemma dxPartOn_eq_of_hasFDerivAt {U : Opens SpaceTime2D} {g : U → ℝ}
    {G : SpaceTime2D → ℝ} (hagree : ∀ (p : SpaceTime2D) (hp : p ∈ U), g ⟨p, hp⟩ = G p)
    {u : U} {G' : SpaceTime2D →L[ℝ] ℝ} (hG : HasFDerivAt G G' u.1) :
    dxPartOn g u = G' eX := by
  have heq : extendByZeroFn g =ᶠ[𝓝 u.1] G := by
    filter_upwards [U.isOpen.mem_nhds u.2] with p hp
    rw [extendByZeroFn_of_mem _ hp, hagree p hp]
  simp only [dxPartOn_apply, heq.fderiv_eq, hG.fderiv]

/-- Compute $\partial_y g(u)$ from a global function `G : SpaceTime2D → ℝ` agreeing with `g`
on `U` with Fréchet derivative `G'` at `u.1`. -/
lemma dyPartOn_eq_of_hasFDerivAt {U : Opens SpaceTime2D} {g : U → ℝ}
    {G : SpaceTime2D → ℝ} (hagree : ∀ (p : SpaceTime2D) (hp : p ∈ U), g ⟨p, hp⟩ = G p)
    {u : U} {G' : SpaceTime2D →L[ℝ] ℝ} (hG : HasFDerivAt G G' u.1) :
    dyPartOn g u = G' eY := by
  have heq : extendByZeroFn g =ᶠ[𝓝 u.1] G := by
    filter_upwards [U.isOpen.mem_nhds u.2] with p hp
    rw [extendByZeroFn_of_mem _ hp, hagree p hp]
  simp only [dyPartOn_apply, heq.fderiv_eq, hG.fderiv]

/-- Near `u.1`, `(chartAt SpaceTime2D u).symm p` maps back into `U` with value `p`. -/
lemma subtype_val_chartAt_symm_eventuallyEq {U : Opens SpaceTime2D} (u : U) :
    (fun p : SpaceTime2D ↦ ((chartAt SpaceTime2D u).symm p : SpaceTime2D)) =ᶠ[𝓝 u.1] id := by
  have h := U.chartAt_subtype_val_symm_eventuallyEq (H := SpaceTime2D) (x := u)
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_apply] at h
  exact h.symm

/-- On an open subset `U : Opens SpaceTime2D`, `writtenInExtChartAt` of a function `g : U → ℝ`
agrees near `u.1` with `extendByZeroFn g`. -/
lemma writtenInExtChartAt_opens_eventuallyEq {U : Opens SpaceTime2D} (g : U → ℝ) (u : U) :
    writtenInExtChartAt 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) u g =ᶠ[𝓝 u.1] extendByZeroFn g := by
  have hsub : ∀ᶠ p in 𝓝 u.1, ((chartAt SpaceTime2D u).symm p : SpaceTime2D) = p :=
    subtype_val_chartAt_symm_eventuallyEq u
  filter_upwards [U.isOpen.mem_nhds u.2, hsub] with p hp hsp
  have hidx : (chartAt SpaceTime2D u).symm p = ⟨p, hp⟩ := Subtype.ext hsp
  change g ((chartAt SpaceTime2D u).symm p) = extendByZeroFn g p
  rw [hidx, extendByZeroFn_of_mem _ hp]

/-- If `g : U → ℝ` is $C^n$ on the open submanifold `U`, its zero extension is $C^n$ near every
point of `U`. -/
lemma contDiffAt_extendByZeroFn {U : Opens SpaceTime2D} {g : U → ℝ} {n : WithTop ℕ∞}
    (hg : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) n g) (u : U) :
    ContDiffAt ℝ n (extendByZeroFn g) u.1 := by
  have h1 := hg u
  rw [contMDiffAt_iff] at h1
  have h2 := h1.2
  simp only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at h2
  have hpt : (extChartAt 𝓘(ℝ, SpaceTime2D) u) u = u.1 := rfl
  rw [hpt] at h2
  exact h2.congr_of_eventuallyEq (writtenInExtChartAt_opens_eventuallyEq g u).symm

/-- Directional derivative along a constant vector `v : SpaceTime2D` preserves smoothness on `U`. -/
lemma contMDiff_dirPartOn {U : Opens SpaceTime2D} {g : U → ℝ}
    (hg : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ g) (v : SpaceTime2D) :
    ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞
      (fun u : U ↦ fderiv ℝ (extendByZeroFn g) u.1 v) := by
  intro u
  have hd : ContDiffAt ℝ ∞ (fun p ↦ fderiv ℝ (extendByZeroFn g) p v) u.1 :=
    ((contDiffAt_extendByZeroFn hg u).fderiv_right (m := ∞)
      (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffAt_const
  exact hd.contMDiffAt.comp u (contMDiff_subtype_val (U := U) u)

/-- Smoothness of $\partial_t g$ for smooth `g : U → ℝ`. -/
lemma contMDiff_dtPartOn {U : Opens SpaceTime2D} {g : U → ℝ}
    (hg : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ g) :
    ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (dtPartOn g) :=
  contMDiff_dirPartOn hg eT

/-- Smoothness of $\partial_x g$ for smooth `g : U → ℝ`. -/
lemma contMDiff_dxPartOn {U : Opens SpaceTime2D} {g : U → ℝ}
    (hg : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ g) :
    ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (dxPartOn g) :=
  contMDiff_dirPartOn hg eX

/-- Smoothness of $\partial_y g$ for smooth `g : U → ℝ`. -/
lemma contMDiff_dyPartOn {U : Opens SpaceTime2D} {g : U → ℝ}
    (hg : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ g) :
    ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (dyPartOn g) :=
  contMDiff_dirPartOn hg eY

private lemma dirPartOn_comm {U : Opens SpaceTime2D} {g : U → ℝ}
    (hg : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) 2 g) (v w : SpaceTime2D) (u : U) :
    fderiv ℝ (extendByZeroFn (fun z : U ↦ fderiv ℝ (extendByZeroFn g) z.1 w)) u.1 v =
      fderiv ℝ (extendByZeroFn (fun z : U ↦ fderiv ℝ (extendByZeroFn g) z.1 v)) u.1 w := by
  have hg2 := contDiffAt_extendByZeroFn hg u
  have heq_w : extendByZeroFn (fun z : U ↦ fderiv ℝ (extendByZeroFn g) z.1 w) =ᶠ[𝓝 u.1]
      fun p ↦ fderiv ℝ (extendByZeroFn g) p w := by
    filter_upwards [U.isOpen.mem_nhds u.2] with p hp
    rw [extendByZeroFn_of_mem _ hp]
  have heq_v : extendByZeroFn (fun z : U ↦ fderiv ℝ (extendByZeroFn g) z.1 v) =ᶠ[𝓝 u.1]
      fun p ↦ fderiv ℝ (extendByZeroFn g) p v := by
    filter_upwards [U.isOpen.mem_nhds u.2] with p hp
    rw [extendByZeroFn_of_mem _ hp]
  have hle : (1 : WithTop ℕ∞) + 1 ≤ 2 := le_rfl
  have hd : DifferentiableAt ℝ (fderiv ℝ (extendByZeroFn g)) u.1 :=
    (hg2.fderiv_right (m := 1) hle).differentiableAt one_ne_zero
  have h1 : fderiv ℝ (fun p ↦ fderiv ℝ (extendByZeroFn g) p w) u.1 v =
      fderiv ℝ (fderiv ℝ (extendByZeroFn g)) u.1 v w := by
    have := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp u.1 hd.hasFDerivAt
    exact congrFun (congrArg DFunLike.coe this.fderiv) v
  have h2 : fderiv ℝ (fun p ↦ fderiv ℝ (extendByZeroFn g) p v) u.1 w =
      fderiv ℝ (fderiv ℝ (extendByZeroFn g)) u.1 w v := by
    have := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp u.1 hd.hasFDerivAt
    exact congrFun (congrArg DFunLike.coe this.fderiv) w
  rw [heq_w.fderiv_eq, heq_v.fderiv_eq, h1, h2]
  exact hg2.isSymmSndFDerivAt (by simp) v w

/-- Schwarz symmetry $\partial_t\partial_x g = \partial_x\partial_t g$ for $C^2$ functions
on `U`. -/
lemma dtPartOn_dxPartOn_comm {U : Opens SpaceTime2D} {g : U → ℝ}
    (hg : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) 2 g) (u : U) :
    dtPartOn (dxPartOn g) u = dxPartOn (dtPartOn g) u :=
  dirPartOn_comm hg eT eX u

/-- Schwarz symmetry $\partial_t\partial_y g = \partial_y\partial_t g$ for $C^2$ functions
on `U`. -/
lemma dtPartOn_dyPartOn_comm {U : Opens SpaceTime2D} {g : U → ℝ}
    (hg : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) 2 g) (u : U) :
    dtPartOn (dyPartOn g) u = dyPartOn (dtPartOn g) u :=
  dirPartOn_comm hg eT eY u

/-- Schwarz symmetry $\partial_x\partial_y g = \partial_y\partial_x g$ for $C^2$ functions
on `U`. -/
lemma dxPartOn_dyPartOn_comm {U : Opens SpaceTime2D} {g : U → ℝ}
    (hg : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) 2 g) (u : U) :
    dxPartOn (dyPartOn g) u = dyPartOn (dxPartOn g) u :=
  dirPartOn_comm hg eX eY u

/-! ### Coordinate Differential Forms on Open Subsets of `SpaceTime2D` -/

/-- Constant linear 1-form $dt$ on `SpaceTime2D`. -/
def dtCLM : SpaceTime2D [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ SpaceTime2D ℝ (0 : Fin 1)
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))

/-- Constant linear 1-form $dx$ on `SpaceTime2D`. -/
def dxCLM : SpaceTime2D [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ SpaceTime2D ℝ (0 : Fin 1)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- Constant linear 1-form $dy$ on `SpaceTime2D`. -/
def dyCLM : SpaceTime2D [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ SpaceTime2D ℝ (0 : Fin 1)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

@[simp]
lemma dtCLM_apply (v : Fin 1 → SpaceTime2D) : dtCLM v = (v 0).1 := by
  simp [dtCLM]

@[simp]
lemma dxCLM_apply (v : Fin 1 → SpaceTime2D) : dxCLM v = (v 0).2.1 := by
  simp [dxCLM]

@[simp]
lemma dyCLM_apply (v : Fin 1 → SpaceTime2D) : dyCLM v = (v 0).2.2 := by
  simp [dyCLM]

/-- Smooth coordinate 1-form $dt$ on an open subset `U : Opens SpaceTime2D`. -/
def dtForm (U : Opens SpaceTime2D) : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 1 :=
  SmoothForm.mpullback (Subtype.val : U → SpaceTime2D) contMDiff_subtype_val
    (SmoothForm.const dtCLM : SmoothForm 𝓘(ℝ, SpaceTime2D) SpaceTime2D ℝ 1)

/-- Smooth coordinate 1-form $dx$ on an open subset `U : Opens SpaceTime2D`. -/
def dxForm (U : Opens SpaceTime2D) : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 1 :=
  SmoothForm.mpullback (Subtype.val : U → SpaceTime2D) contMDiff_subtype_val
    (SmoothForm.const dxCLM : SmoothForm 𝓘(ℝ, SpaceTime2D) SpaceTime2D ℝ 1)

/-- Smooth coordinate 1-form $dy$ on an open subset `U : Opens SpaceTime2D`. -/
def dyForm (U : Opens SpaceTime2D) : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 1 :=
  SmoothForm.mpullback (Subtype.val : U → SpaceTime2D) contMDiff_subtype_val
    (SmoothForm.const dyCLM : SmoothForm 𝓘(ℝ, SpaceTime2D) SpaceTime2D ℝ 1)

@[simp]
lemma dtForm_apply (U : Opens SpaceTime2D) (u : U)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, SpaceTime2D) u) :
    (dtForm U).1 u v = (v 0).1 := by
  rw [dtForm, SmoothForm.mpullback_apply, SmoothForm.const_apply]
  simp only [TauCeti.Manifold.mfderiv_subtype_val, TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    NormedSpace.fromTangentSpace, ContinuousLinearEquiv.coe_coe, dtCLM_apply]
  rfl

@[simp]
lemma dxForm_apply (U : Opens SpaceTime2D) (u : U)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, SpaceTime2D) u) :
    (dxForm U).1 u v = (v 0).2.1 := by
  rw [dxForm, SmoothForm.mpullback_apply, SmoothForm.const_apply]
  simp only [TauCeti.Manifold.mfderiv_subtype_val, TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    NormedSpace.fromTangentSpace, ContinuousLinearEquiv.coe_coe, dxCLM_apply]
  rfl

@[simp]
lemma dyForm_apply (U : Opens SpaceTime2D) (u : U)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, SpaceTime2D) u) :
    (dyForm U).1 u v = (v 0).2.2 := by
  rw [dyForm, SmoothForm.mpullback_apply, SmoothForm.const_apply]
  simp only [TauCeti.Manifold.mfderiv_subtype_val, TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    NormedSpace.fromTangentSpace, ContinuousLinearEquiv.coe_coe, dyCLM_apply]
  rfl

/-- The standard volume 3-form $\Omega = dt \wedge dx \wedge dy$ on `U`. -/
def volumeForm3D (U : Opens SpaceTime2D) : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 3 :=
  SmoothForm.wedge (dtForm U) (SmoothForm.wedge (dxForm U) (dyForm U))

/-- Smooth scalar multiplication of a smooth `k`-form by a smooth function `f : U → ℝ`. -/
noncomputable def smulSmoothForm {U : Opens SpaceTime2D} {k : ℕ} (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f)
    (φ : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ k) : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ k :=
  ⟨fun u ↦ f u • φ.1 u, (φ.isSmoothForm.fun_smul hf).mem_smoothBundleForms⟩

@[simp]
lemma smulSmoothForm_apply {U : Opens SpaceTime2D} {k : ℕ} (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f)
    (φ : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ k) (u : U)
    (v : Fin k → TangentSpace 𝓘(ℝ, SpaceTime2D) u) :
    (smulSmoothForm f hf φ).1 u v = f u * φ.1 u v := by
  simp [smulSmoothForm]

/-- Smooth 1-form $df$ associated to a smooth function `f : U → ℝ`. -/
noncomputable def dSmoothFn {U : Opens SpaceTime2D} (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f) : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 1 :=
  ⟨mextDeriv (RoughForm.ofFunction 𝓘(ℝ, SpaceTime2D) f),
    mextDeriv_mem_smoothBundleForms (isSmoothForm_ofFunction_iff.mpr hf).mem_smoothBundleForms⟩

lemma dSmoothFn_apply {U : Opens SpaceTime2D} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f) (u : U)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, SpaceTime2D) u) :
    (dSmoothFn f hf).1 u v =
      (v 0).1 * dtPartOn f u + (v 0).2.1 * dxPartOn f u + (v 0).2.2 * dyPartOn f u := by
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  have h1 : (dSmoothFn f hf).1 u ![v 0] = mfderiv 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) f u (v 0) :=
    mextDeriv_ofFunction_apply f u (v 0)
  have h2 : mfderiv 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) f u (v 0) =
      fderiv ℝ (extendByZeroFn f) u.1 (v 0) := by
    have hd : MDifferentiableAt 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) f u :=
      (hf u).mdifferentiableAt (by simp)
    rw [hd.mfderiv]
    simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
    have hfd : fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) u f) u.1 =
        fderiv ℝ (extendByZeroFn f) u.1 :=
      (writtenInExtChartAt_opens_eventuallyEq f u).fderiv_eq
    change (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) u f) u.1) (v 0) =
      fderiv ℝ (extendByZeroFn f) u.1 (v 0)
    rw [hfd]
  rw [hv, h1, h2]
  exact fderiv_spaceTime2D_apply (extendByZeroFn f) u.1 (v 0)

/-- Evaluation of $\Omega = dt \wedge dx \wedge dy$ on three tangent vectors `(v₀, v₁, v₂)`. -/
lemma volumeForm3D_apply (U : Opens SpaceTime2D) (u : U)
    (v : Fin 3 → TangentSpace 𝓘(ℝ, SpaceTime2D) u) :
    (volumeForm3D U).1 u v =
      (v 0).1 * ((v 1).2.1 * (v 2).2.2 - (v 2).2.1 * (v 1).2.2) -
      (v 1).1 * ((v 0).2.1 * (v 2).2.2 - (v 2).2.1 * (v 0).2.2) +
      (v 2).1 * ((v 0).2.1 * (v 1).2.2 - (v 1).2.1 * (v 0).2.2) := by
  have h1 : (volumeForm3D U).1 u v =
      (RoughForm.wedge (dtForm U).1 (RoughForm.wedge (dxForm U).1 (dyForm U).1)) u v := by
    simp only [volumeForm3D, SmoothForm.coe_wedge]
  rw [h1, RoughForm.wedge_apply]
  have hperm : ∀ σ : Equiv.Perm (Fin 3),
      Equiv.Perm.sign σ •
        ((dtForm U).1 u (fun i ↦ v (σ (Fin.castAdd (1 + 1) i))) *
          (RoughForm.wedge (dxForm U).1 (dyForm U).1) u (fun j ↦ v (σ (Fin.natAdd 1 j)))) =
      Equiv.Perm.sign σ •
        ((v (σ 0)).1 * ((v (σ 1)).2.1 * (v (σ 2)).2.2 - (v (σ 2)).2.1 * (v (σ 1)).2.2)) := by
    intro σ
    congr 1
    have h2 : (RoughForm.wedge (dxForm U).1 (dyForm U).1) u
        (fun j : Fin 2 ↦ v (σ (Fin.natAdd 1 j))) =
        (RoughForm.wedge (dxForm U).1 (dyForm U).1) u ![v (σ 1), v (σ 2)] := by
      congr 1; ext j; fin_cases j <;> rfl
    have hcast : Fin.castAdd (1 + 1) (0 : Fin 1) = 0 := rfl
    rw [h2, RoughForm.wedge_apply_one_one, dtForm_apply, dxForm_apply, dxForm_apply,
      dyForm_apply, dyForm_apply, hcast]
    rfl
  rw [Finset.sum_congr rfl fun σ _ ↦ hperm σ]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
        Equiv.swap 0 1 * Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 0 1} := by decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have hs12_0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  have hs01_2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have hs02_1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  have hs120_0 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
  have hs120_1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2) 1 = 0 := by decide
  have hs120_2 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2) 2 = 1 := by decide
  have hs210_0 : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
  have hs210_1 : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) 1 = 2 := by decide
  have hs210_2 : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) 2 = 0 := by decide
  simp only [Units.smul_def, zsmul_eq_mul, Nat.factorial_succ, Nat.factorial_zero, Fin.isValue,
    hs12_0, hs01_2, hs02_1, hs120_0, hs120_1, hs120_2, hs210_0, hs210_1, hs210_2]
  norm_num
  ring

/-! ### Smooth Vector Fields on `U` -/

/-- A smooth vector field $V = V_t \partial_t + V_x \partial_x + V_y \partial_y$ on an open subset
`U : Opens SpaceTime2D`. -/
structure VectorField3D (U : Opens SpaceTime2D) where
  /-- Time component $V_t(t,x,y)$. -/
  vt : U → ℝ
  /-- First spatial component $V_x(t,x,y)$. -/
  vx : U → ℝ
  /-- Second spatial component $V_y(t,x,y)$. -/
  vy : U → ℝ
  /-- Smoothness of $V_t$. -/
  vt_smooth : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ vt
  /-- Smoothness of $V_x$. -/
  vx_smooth : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ vx
  /-- Smoothness of $V_y$. -/
  vy_smooth : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ vy

/-- Evaluate a `VectorField3D` as a tangent section `(u : U) → TangentSpace 𝓘(ℝ, SpaceTime2D) u`. -/
def VectorField3D.toSection {U : Opens SpaceTime2D} (V : VectorField3D U) (u : U) :
    TangentSpace 𝓘(ℝ, SpaceTime2D) u :=
  (V.vt u, V.vx u, V.vy u)

@[simp] lemma VectorField3D.toSection_apply {U : Opens SpaceTime2D} (V : VectorField3D U) (u : U) :
    (V.toSection u : SpaceTime2D) = (V.vt u, V.vx u, V.vy u) := by rw [VectorField3D.toSection]

/-- Smoothness of `V.toSection` as a section of the tangent bundle `TangentBundle`. -/
lemma VectorField3D.contMDiff_section_iff {U : Opens SpaceTime2D} (V : VectorField3D U) :
    ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, SpaceTime2D).tangent ∞
      (fun u ↦ (V.toSection u : TangentBundle 𝓘(ℝ, SpaceTime2D) U)) := by
  intro u
  rw [Bundle.contMDiffAt_section_iff]
  simp_rw [TangentBundle.trivializationAt_apply_tangentCoordChange]
  have hcomp : ContMDiffAt 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, SpaceTime2D) ∞ V.toSection u := by
    have h1 := ((ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)).contDiff.contMDiff.comp V.vt_smooth) u
    have h2 := (((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.inl ℝ ℝ ℝ)).contDiff.contMDiff.comp V.vx_smooth) u
    have h3 := (((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.inr ℝ ℝ ℝ)).contDiff.contMDiff.comp V.vy_smooth) u
    have hsum : (fun x : U ↦ ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ) (V.vt x) +
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) (ContinuousLinearMap.inl ℝ ℝ ℝ (V.vx x)) +
         ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) (ContinuousLinearMap.inr ℝ ℝ ℝ (V.vy x)))) =
        V.toSection := by
      funext x; ext <;> simp [VectorField3D.toSection]
    rw [← hsum]
    exact h1.add (h2.add h3)
  exact (TauCeti.Manifold.contMDiffAt_tangentCoordChange (mem_extChartAt_source u)).clm_apply hcomp

/-- Pointwise scalar multiplication of a smooth vector field by a smooth function `f : U → ℝ`. -/
def VectorField3D.smulFn {U : Opens SpaceTime2D} (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f) (V : VectorField3D U) : VectorField3D U where
  vt u := f u * V.vt u
  vx u := f u * V.vx u
  vy u := f u * V.vy u
  vt_smooth := hf.mul V.vt_smooth
  vx_smooth := hf.mul V.vx_smooth
  vy_smooth := hf.mul V.vy_smooth

@[simp] lemma VectorField3D.smulFn_vt {U : Opens SpaceTime2D} (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f) (V : VectorField3D U) (u : U) :
    (V.smulFn f hf).vt u = f u * V.vt u := by rw [VectorField3D.smulFn]

@[simp] lemma VectorField3D.smulFn_vx {U : Opens SpaceTime2D} (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f) (V : VectorField3D U) (u : U) :
    (V.smulFn f hf).vx u = f u * V.vx u := by rw [VectorField3D.smulFn]

@[simp] lemma VectorField3D.smulFn_vy {U : Opens SpaceTime2D} (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f) (V : VectorField3D U) (u : U) :
    (V.smulFn f hf).vy u = f u * V.vy u := by rw [VectorField3D.smulFn]

/-- Action $V(g) = V_t \partial_t g + V_x \partial_x g + V_y \partial_y g$ of a smooth vector
field `V` on a function `g : U → ℝ`. -/
def VectorField3D.applyFn {U : Opens SpaceTime2D} (V : VectorField3D U) (g : U → ℝ) (u : U) : ℝ :=
  V.vt u * dtPartOn g u + V.vx u * dxPartOn g u + V.vy u * dyPartOn g u

@[simp] lemma VectorField3D.applyFn_apply {U : Opens SpaceTime2D} (V : VectorField3D U) (g : U → ℝ)
    (u : U) :
    V.applyFn g u = V.vt u * dtPartOn g u + V.vx u * dxPartOn g u + V.vy u * dyPartOn g u := by
  rw [VectorField3D.applyFn]

/-- Coordinate formula for the interior product $i(V)\Omega$ where $\Omega = dt \wedge dx \wedge dy$
(Section 4.1, $\alpha_V = V_t\,dx\wedge dy + V_x\,dy\wedge dt + V_y\,dt\wedge dx$). -/
lemma interior_volumeForm3D_apply {U : Opens SpaceTime2D} (V : VectorField3D U) (u : U)
    (w : Fin 2 → TangentSpace 𝓘(ℝ, SpaceTime2D) u) :
    RoughForm.interior V.toSection (volumeForm3D U).1 u w =
      V.vt u * ((w 0).2.1 * (w 1).2.2 - (w 1).2.1 * (w 0).2.2) -
      (w 0).1 * (V.vx u * (w 1).2.2 - (w 1).2.1 * V.vy u) +
      (w 1).1 * (V.vx u * (w 0).2.2 - (w 0).2.1 * V.vy u) := by
  rw [RoughForm.interior_apply, volumeForm3D_apply]
  rfl

end Papers.arxiv_2211_14264
