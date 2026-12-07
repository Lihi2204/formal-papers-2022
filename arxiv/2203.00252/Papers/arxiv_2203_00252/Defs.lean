module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Jiang, Lieven Vandenberghe, "Bregman
   three-operator splitting methods", arXiv:2203.00252 (v4), https://arxiv.org/abs/2203.00252,
   DOI: https://doi.org/10.1007/s10957-022-02125-9. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.FenchelRockafellar
public import PaperLib.Optimization.FirstOrder.BregmanMirror.Legendre
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import PaperLib.Analysis.Variational.InfimalConvolution
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Problem Setup, Lagrangians, and Saddle-Point Duality (Sections 2.1–2.2)

Core definitions and duality theory for Xin Jiang and Lieven Vandenberghe,
*"Bregman three-operator splitting methods"* (`arXiv:2203.00252`):

* Effective domains `effDom` and extended smooth convex function `extDomFun`.
* Real and extended-real Lagrangians `lagrangian` and `erealLagrangian`.
* Primal–dual optimality conditions `(e-opt-cond)` via `IsOptimalPair`, saddle-point equivalence
  `(e-gap)` via `IsSaddlePoint`, minimax characterization `saddlePoint_minimax_eq`, and
  conjugate infimal convolution `(f + h)⋆ = f⋆ □ h⋆`.
-/

public section

noncomputable section

open Filter Set Topology
open TauCeti (fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0 infConv)
open scoped InnerProductSpace

namespace Papers.arxiv_2203_00252

section PrivateCalculus

private lemma convexOn_tangent_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {D : Set E} {h : E → ℝ} (hh : ConvexOn ℝ D h) {x y : E} (hx : x ∈ D)
    (hy : y ∈ D) (hd : DifferentiableAt ℝ h x) :
    h x + ⟪gradient h x, y - x⟫_ℝ ≤ h y := by
  let g : ℝ → ℝ := fun t ↦ h (x + t • (y - x))
  have hg : HasDerivAt g ⟪gradient h x, y - x⟫_ℝ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hf' : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • (y - x)) := by
      simpa using hd.hasFDerivAt
    have hcomp := hf'.comp_hasDerivAt 0 hline
    have hcomp' : HasDerivAt g (fderiv ℝ h x (y - x)) 0 := hcomp
    rwa [hd.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply] at hcomp'
  have hslope : ∀ t ∈ Ioo (0 : ℝ) 1, slope g 0 t ≤ h y - h x := fun t ht ↦ by
    have hmem := hh.2 hx hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [show (1 - t) • x + t • y = x + t • (y - x) by module] at hmem
    simp only [slope_def_field, g, sub_zero, zero_smul, add_zero]
    rw [div_le_iff₀ ht.1]
    simp only [smul_eq_mul] at hmem
    linarith
  have hlim : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 ⟪gradient h x, y - x⟫_ℝ) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hg.hasDerivWithinAt
  have hle : ⟪gradient h x, y - x⟫_ℝ ≤ h y - h x :=
    le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)
  linarith

end PrivateCalculus

section BasicDomains

/-- Effective domain `{x | φ x ≠ ⊤}` of an extended-real functional `φ`. -/
def effDom {X : Type*} (φ : X → EReal) : Set X := {x | φ x ≠ ⊤}

theorem effDom_def {X : Type*} (φ : X → EReal) : effDom φ = {x | φ x ≠ ⊤} := (rfl)

@[simp, grind =] theorem mem_effDom_iff {X : Type*} {φ : X → EReal} {x : X} :
    x ∈ effDom φ ↔ φ x ≠ ⊤ := (Iff.rfl)

/-- Extended-real extension of a smooth convex function `h : E → ℝ` with open convex domain `D`. -/
def extDomFun {E : Type*} (D : Set E) (h : E → ℝ) (x : E) : EReal := by
  classical exact if x ∈ D then (h x : EReal) else ⊤

theorem extDomFun_def {E : Type*} (D : Set E) (h : E → ℝ) (x : E) :
    extDomFun D h x = (by classical exact if x ∈ D then (h x : EReal) else ⊤) := (rfl)

@[simp, grind =] theorem extDomFun_of_mem {E : Type*} {D : Set E} {h : E → ℝ} {x : E}
    (hx : x ∈ D) : extDomFun D h x = (h x : EReal) := by
  classical simp [extDomFun, hx]

@[simp, grind =] theorem extDomFun_of_notMem {E : Type*} {D : Set E} {h : E → ℝ} {x : E}
    (hx : x ∉ D) : extDomFun D h x = ⊤ := by
  classical simp [extDomFun, hx]

@[simp] theorem extDomFun_ne_bot {E : Type*} (D : Set E) (h : E → ℝ) (x : E) :
    extDomFun D h x ≠ ⊥ := by
  by_cases hx : x ∈ D <;> simp [hx]

@[simp] theorem effDom_extDomFun {E : Type*} (D : Set E) (h : E → ℝ) :
    effDom (extDomFun D h) = D := by
  ext x; rw [mem_effDom_iff]; by_cases hx : x ∈ D <;> simp [hx]

end BasicDomains

section DualityDefs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The real Lagrangian `L(x, z) = (f x).toReal + h x + ⟪z, A x⟫_ℝ - (g⋆ z).toReal`
used on the primal–dual effective domain `x ∈ dom(f + h)` and `z ∈ dom g⋆`. -/
def lagrangian (f : E → EReal) (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (x : E) (z : F) : ℝ :=
  (f x).toReal + h x + ⟪z, A x⟫_ℝ - (fenchelConjugate (innerₗ F) g z).toReal

theorem lagrangian_def (f : E → EReal) (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F)
    (x : E) (z : F) :
    lagrangian f g h A x z =
      (f x).toReal + h x + ⟪z, A x⟫_ℝ - (fenchelConjugate (innerₗ F) g z).toReal := (rfl)

@[simp, grind =] theorem lagrangian_apply (f : E → EReal) (g : F → EReal) (h : E → ℝ)
    (A : E →L[ℝ] F) (x : E) (z : F) :
    lagrangian f g h A x z =
      (f x).toReal + h x + ⟪z, A x⟫_ℝ - (fenchelConjugate (innerₗ F) g z).toReal := (rfl)

/-- The extended-real Lagrangian following the paper's domain convention: `+∞` for
`x ∉ dom f ∩ D`, `-∞` for `x ∈ dom f ∩ D` and `z ∉ dom g⋆`, and `(lagrangian ... x z : EReal)`
otherwise. -/
def erealLagrangian (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F)
    (x : E) (z : F) : EReal := by
  classical
  exact if x ∈ effDom f ∩ D then
    (if z ∈ effDom (fenchelConjugate (innerₗ F) g) then (lagrangian f g h A x z : EReal) else ⊥)
  else ⊤

theorem erealLagrangian_def (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ)
    (A : E →L[ℝ] F) (x : E) (z : F) :
    erealLagrangian f g D h A x z = by
      classical
      exact if x ∈ effDom f ∩ D then
        (if z ∈ effDom (fenchelConjugate (innerₗ F) g) then
          (lagrangian f g h A x z : EReal) else ⊥)
      else ⊤ := (rfl)

@[simp, grind =] theorem erealLagrangian_of_notMem {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} {A : E →L[ℝ] F} {x : E} (hx : x ∉ effDom f ∩ D) (z : F) :
    erealLagrangian f g D h A x z = ⊤ := by
  classical simp [erealLagrangian, hx]

@[simp, grind =] theorem erealLagrangian_of_mem_notMem {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} {A : E →L[ℝ] F} {x : E} {z : F} (hx : x ∈ effDom f ∩ D)
    (hz : z ∉ effDom (fenchelConjugate (innerₗ F) g)) :
    erealLagrangian f g D h A x z = ⊥ := by
  classical simp [erealLagrangian, hx, hz]

@[simp, grind =] theorem erealLagrangian_of_mem_mem {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} {A : E →L[ℝ] F} {x : E} {z : F} (hx : x ∈ effDom f ∩ D)
    (hz : z ∈ effDom (fenchelConjugate (innerₗ F) g)) :
    erealLagrangian f g D h A x z = (lagrangian f g h A x z : EReal) := by
  classical simp [erealLagrangian, hx, hz]

/-- A pair `(x⋆, z⋆)` is a saddle point of `erealLagrangian` when `L(x⋆, z) ≤ L(x⋆, z⋆) ≤ L(x, z⋆)`
for all `x, z` and `x⋆ ∈ effDom f ∩ D`, `z⋆ ∈ effDom g⋆`. -/
def IsSaddlePoint (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F)
    (xStar : E) (zStar : F) : Prop :=
  xStar ∈ effDom f ∩ D ∧ zStar ∈ effDom (fenchelConjugate (innerₗ F) g) ∧
    (∀ z : F, erealLagrangian f g D h A xStar z ≤ erealLagrangian f g D h A xStar zStar) ∧
    (∀ x : E, erealLagrangian f g D h A xStar zStar ≤ erealLagrangian f g D h A x zStar)

theorem isSaddlePoint_def (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F)
    (xStar : E) (zStar : F) :
    IsSaddlePoint f g D h A xStar zStar ↔
      xStar ∈ effDom f ∩ D ∧ zStar ∈ effDom (fenchelConjugate (innerₗ F) g) ∧
        (∀ z : F, erealLagrangian f g D h A xStar z ≤ erealLagrangian f g D h A xStar zStar) ∧
        (∀ x : E, erealLagrangian f g D h A xStar zStar ≤ erealLagrangian f g D h A x zStar) :=
  (Iff.rfl)

@[simp, grind =] theorem isSaddlePoint_iff {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} {A : E →L[ℝ] F} {xStar : E} {zStar : F} :
    IsSaddlePoint f g D h A xStar zStar ↔
      xStar ∈ effDom f ∩ D ∧ zStar ∈ effDom (fenchelConjugate (innerₗ F) g) ∧
        (∀ z : F, erealLagrangian f g D h A xStar z ≤ erealLagrangian f g D h A xStar zStar) ∧
        (∀ x : E, erealLagrangian f g D h A xStar zStar ≤ erealLagrangian f g D h A x zStar) :=
  (Iff.rfl)

theorem lagrangian_convex_left {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ}
    (A : E →L[ℝ] F) (hf_bot : ∀ x, f x ≠ ⊥)
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hh_conv : ConvexOn ℝ D h) (z : F) :
    ConvexOn ℝ (effDom f ∩ D) (fun x ↦ lagrangian f g h A x z) := by
  have hdom_f : Convex ℝ (effDom f) := by
    have hcv := TauCeti.convex_setOf_ne_top hf_conv
    simpa [effDom_def] using hcv
  have hf_on : ConvexOn ℝ (effDom f) (fun x ↦ (f x).toReal) := by
    have hon := TauCeti.convexOn_toReal hf_conv hf_bot
    simpa [effDom_def] using hon
  refine ⟨hdom_f.inter hh_conv.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hf_on.2 hx.1 hy.1 ha hb hab
  have h2 := hh_conv.2 hx.2 hy.2 ha hb hab
  simp only [lagrangian_apply, smul_eq_mul, map_add, map_smul, inner_add_right,
    real_inner_smul_right] at h1 h2 ⊢
  linarith [show a * ⟪z, A x⟫_ℝ + b * ⟪z, A y⟫_ℝ -
      (a + b) * (fenchelConjugate (innerₗ F) g z).toReal =
      a * ⟪z, A x⟫_ℝ + b * ⟪z, A y⟫_ℝ - (fenchelConjugate (innerₗ F) g z).toReal by
    rw [hab, one_mul]]

theorem lagrangian_concave_right {f : E → EReal} {g : F → EReal} {h : E → ℝ}
    (A : E →L[ℝ] F) (hg_prop : ∃ y₀, g y₀ ≠ ⊤) (x : E) :
    ConcaveOn ℝ (effDom (fenchelConjugate (innerₗ F) g)) (fun z ↦ lagrangian f g h A x z) := by
  obtain ⟨y₀, hy₀⟩ := hg_prop
  have hgs_bot : ∀ z, fenchelConjugate (innerₗ F) g z ≠ ⊥ := fun z ↦
    TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀ z
  have hgs_conv : Convex ℝ {p : F × ℝ | fenchelConjugate (innerₗ F) g p.1 ≤ (p.2 : EReal)} :=
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ F) g
  have hgs_on : ConvexOn ℝ (effDom (fenchelConjugate (innerₗ F) g))
      (fun z ↦ (fenchelConjugate (innerₗ F) g z).toReal) := by
    have hon := TauCeti.convexOn_toReal hgs_conv hgs_bot
    simpa [effDom_def] using hon
  refine ⟨by simpa [effDom_def] using TauCeti.convex_setOf_ne_top hgs_conv,
    fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  have h1 := hgs_on.2 hz₁ hz₂ ha hb hab
  simp only [lagrangian_apply, smul_eq_mul, inner_add_left, real_inner_smul_left] at h1 ⊢
  linarith [show (a + b) * ((f x).toReal + h x) = (f x).toReal + h x by rw [hab, one_mul]]

/-- Saddle-point minimax equality `(e-gap)`: at any saddle point `(x⋆, z⋆)`,
`inf_x sup_z L(x,z) = sup_z L(x⋆,z) = L(x⋆,z⋆) = inf_x L(x,z⋆) = sup_z inf_x L(x,z)`. -/
theorem saddlePoint_minimax_eq {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ}
    {A : E →L[ℝ] F} {xStar : E} {zStar : F}
    (hsad : IsSaddlePoint f g D h A xStar zStar) :
    (⨅ x : E, ⨆ z : F, erealLagrangian f g D h A x z) =
        (⨆ z : F, erealLagrangian f g D h A xStar z) ∧
      (⨆ z : F, erealLagrangian f g D h A xStar z) = erealLagrangian f g D h A xStar zStar ∧
      erealLagrangian f g D h A xStar zStar = (⨅ x : E, erealLagrangian f g D h A x zStar) ∧
      (⨅ x : E, erealLagrangian f g D h A x zStar) =
        (⨆ z : F, ⨅ x : E, erealLagrangian f g D h A x z) := by
  have h1 : (⨆ z : F, erealLagrangian f g D h A xStar z) = erealLagrangian f g D h A xStar zStar :=
    le_antisymm (iSup_le hsad.2.2.1) (le_iSup _ zStar)
  have h2 : erealLagrangian f g D h A xStar zStar = (⨅ x : E, erealLagrangian f g D h A x zStar) :=
    le_antisymm (le_iInf hsad.2.2.2) (iInf_le _ xStar)
  have h0 : (⨅ x : E, ⨆ z : F, erealLagrangian f g D h A x z) =
      (⨆ z : F, erealLagrangian f g D h A xStar z) := by
    refine le_antisymm (iInf_le _ xStar) (le_iInf fun x ↦ ?_)
    calc ⨆ z : F, erealLagrangian f g D h A xStar z
        = erealLagrangian f g D h A xStar zStar := h1
      _ ≤ erealLagrangian f g D h A x zStar := hsad.2.2.2 x
      _ ≤ ⨆ z : F, erealLagrangian f g D h A x z := le_iSup _ zStar
  have h3 : (⨅ x : E, erealLagrangian f g D h A x zStar) =
      (⨆ z : F, ⨅ x : E, erealLagrangian f g D h A x z) := by
    refine le_antisymm (le_iSup (fun z ↦ ⨅ x : E, erealLagrangian f g D h A x z) zStar)
      (iSup_le fun z ↦ ?_)
    calc ⨅ x : E, erealLagrangian f g D h A x z
        ≤ erealLagrangian f g D h A xStar z := iInf_le _ xStar
      _ ≤ erealLagrangian f g D h A xStar zStar := hsad.2.2.1 z
      _ = ⨅ x : E, erealLagrangian f g D h A x zStar := h2
  exact ⟨h0, h1, h2, h3⟩

/-- The primal objective `f(x) + h(x) + g(A x)` in `(e-prob)` (with `h` extended by `+∞` off
`D`). -/
def primalObj (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F)
    (x : E) : EReal :=
  f x + extDomFun D h x + g (A x)

theorem primalObj_def (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ)
    (A : E →L[ℝ] F) :
    primalObj f g D h A = fun x ↦ f x + extDomFun D h x + g (A x) := (rfl)

@[simp, grind =] theorem primalObj_apply (f : E → EReal) (g : F → EReal) (D : Set E)
    (h : E → ℝ) (A : E →L[ℝ] F) (x : E) :
    primalObj f g D h A x = f x + extDomFun D h x + g (A x) := (rfl)

end DualityDefs

section DualitySetup

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The primal–dual optimality conditions `(e-opt-cond)`:
`-Aᵀ z - ∇h(x) ∈ ∂f(x)` and `A x ∈ ∂g⋆(z)` with `x ∈ D`. -/
def IsOptimalPair (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F)
    (x : E) (z : F) : Prop :=
  x ∈ D ∧
    -(ContinuousLinearMap.adjoint A z + gradient h x) ∈ subdifferential (innerₗ E) f x ∧
    A x ∈ subdifferential (innerₗ F) (fenchelConjugate (innerₗ F) g) z

theorem isOptimalPair_def (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F)
    (x : E) (z : F) :
    IsOptimalPair f g D h A x z ↔
      x ∈ D ∧
        -(ContinuousLinearMap.adjoint A z + gradient h x) ∈ subdifferential (innerₗ E) f x ∧
        A x ∈ subdifferential (innerₗ F) (fenchelConjugate (innerₗ F) g) z :=
  (Iff.rfl)

@[simp, grind =] theorem isOptimalPair_iff {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} {A : E →L[ℝ] F} {x : E} {z : F} :
    IsOptimalPair f g D h A x z ↔
      x ∈ D ∧
        -(ContinuousLinearMap.adjoint A z + gradient h x) ∈ subdifferential (innerₗ E) f x ∧
        A x ∈ subdifferential (innerₗ F) (fenchelConjugate (innerₗ F) g) z :=
  (Iff.rfl)

/-- Dual representation `(f + h)⋆ = f⋆ □ h⋆` under Rockafellar's interior qualification. -/
theorem fenchelConjugate_add_extDomFun_eq_infConv {f : E → EReal} {D : Set E} {h : E → ℝ}
    (hf : InGamma0 f) (hD_open : IsOpen D) (hh_conv : ConvexOn ℝ D h)
    (hh_diff : ∀ x ∈ D, DifferentiableAt ℝ h x) (hqual : (effDom f ∩ D).Nonempty) :
    fenchelConjugate (innerₗ E) (f + extDomFun D h) =
      infConv (fenchelConjugate (innerₗ E) f) (fenchelConjugate (innerₗ E) (extDomFun D h)) := by
  classical
  have hh_epi : Convex ℝ {q : E × ℝ | extDomFun D h q.1 ≤ (q.2 : EReal)} := by
    have heq : extDomFun D h = fun x ↦ if x ∈ D then (h x : EReal) else ⊤ := by
      ext x; by_cases hx : x ∈ D <;> simp [hx]
    rw [heq]
    exact TauCeti.convexOn_iff_convex_epigraph_ite.1 hh_conv
  obtain ⟨x₀, hx₀f, hx₀D⟩ := hqual
  have hh_cont : ContinuousOn h D := fun z hz ↦ (hh_diff z hz).continuousAt.continuousWithinAt
  have hM_loc : ∀ᶠ w in 𝓝 x₀, extDomFun D h w ≤ ((h x₀ + 1 : ℝ) : EReal) := by
    have hlt : ∀ᶠ w in 𝓝 x₀, h w < h x₀ + 1 :=
      (hh_cont.continuousAt (hD_open.mem_nhds hx₀D)).eventually (gt_mem_nhds (lt_add_one (h x₀)))
    filter_upwards [hD_open.mem_nhds hx₀D, hlt] with w hwD hw_lt
    rw [extDomFun_of_mem hwD, EReal.coe_le_coe_iff]
    exact hw_lt.le
  have hres := (TauCeti.fenchelConjugate_innerₗ_add_eq_infimalConv hf.convex_epigraph hh_epi
    hf.ne_bot (extDomFun_ne_bot D h) ⟨x₀, hx₀f, by simp [hx₀D], h x₀ + 1, hM_loc⟩).1
  rw [hres]
  ext y
  rw [TauCeti.infimalConv_apply, VariationalAnalysis.infConv_apply]

omit [CompleteSpace E] in
/-- Supremum of `erealLagrangian` over `z` equals the primal objective `f x + h x + g (A x)`. -/
theorem iSup_erealLagrangian_eq {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ}
    (hg : InGamma0 g) (A : E →L[ℝ] F) (hf_bot : ∀ x, f x ≠ ⊥) (x : E) :
    (⨆ z : F, erealLagrangian f g D h A x z) = f x + extDomFun D h x + g (A x) := by
  classical
  by_cases hx : x ∈ effDom f ∩ D
  · have hfx : f x ≠ ⊤ := hx.1
    have hxD : x ∈ D := hx.2
    have hfx_coe : ((f x).toReal : EReal) = f x := EReal.coe_toReal hfx (hf_bot x)
    have hbiconj : fenchelConjugate (innerₗ F) (fenchelConjugate (innerₗ F) g) (A x) = g (A x) :=
      congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
        hg.convex_epigraph hg.lowerSemicontinuous hg.ne_bot) (A x)
    have hgs_bot : ∀ z, fenchelConjugate (innerₗ F) g z ≠ ⊥ := fun z ↦
      let ⟨y₀, hy₀⟩ := hg.exists_ne_top; TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀ z
    have hsup : (⨆ z : F, erealLagrangian f g D h A x z) =
        ((f x).toReal + h x : ℝ) + fenchelConjugate (innerₗ F) (fenchelConjugate (innerₗ F) g)
          (A x) := by
      rw [TauCeti.fenchelConjugate_apply]
      have hconst_add : (((f x).toReal + h x : ℝ) : EReal) +
          ⨆ z : F, ((innerₗ F z (A x) : EReal) - fenchelConjugate (innerₗ F) g z) =
          ⨆ z : F, ((((f x).toReal + h x : ℝ) : EReal) +
            ((innerₗ F z (A x) : EReal) - fenchelConjugate (innerₗ F) g z)) := by
        have hsub := EReal.iSup_sub_coe
          (fun z : F ↦ (innerₗ F z (A x) : EReal) - fenchelConjugate (innerₗ F) g z)
          (-((f x).toReal + h x))
        have hneg : ∀ u : EReal, ∀ r : ℝ, u - ((-r : ℝ) : EReal) = u + (r : EReal) := by
          intro u r; rw [EReal.coe_neg, sub_eq_add_neg, neg_neg]
        simp only [hneg] at hsub
        rw [add_comm (((f x).toReal + h x : ℝ) : EReal), ← hsub]
        exact iSup_congr fun z ↦ add_comm _ _
      rw [hconst_add]
      refine iSup_congr fun z ↦ ?_
      by_cases hz : z ∈ effDom (fenchelConjugate (innerₗ F) g)
      · rw [erealLagrangian_of_mem_mem hx hz, lagrangian_apply]
        have hgz : ((fenchelConjugate (innerₗ F) g z).toReal : EReal) =
            fenchelConjugate (innerₗ F) g z := EReal.coe_toReal hz (hgs_bot z)
        rw [← hgz, EReal.toReal_coe, innerₗ_apply_apply]
        simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
        ring
      · have htop : fenchelConjugate (innerₗ F) g z = ⊤ := by simpa using hz
        rw [erealLagrangian_of_mem_notMem hx hz, htop]
        simp
    rw [hsup, hbiconj, EReal.coe_add, hfx_coe, extDomFun_of_mem hxD, add_assoc]
  · have htop : (⨆ z : F, erealLagrangian f g D h A x z) = ⊤ := by
      simp [erealLagrangian_of_notMem hx]
    rw [htop]
    simp only [mem_inter_iff, mem_effDom_iff, not_and] at hx
    by_cases hfx : f x = ⊤
    · rw [hfx, EReal.top_add_of_ne_bot (extDomFun_ne_bot D h x),
        EReal.top_add_of_ne_bot (hg.ne_bot (A x))]
    · have hxD : x ∉ D := hx hfx
      rw [extDomFun_of_notMem hxD, EReal.add_top_of_ne_bot (hf_bot x),
        EReal.top_add_of_ne_bot (hg.ne_bot (A x))]

/-- Infimum of `erealLagrangian` over `x` equals the dual objective `-(f + h)⋆(-Aᵀ z) - g⋆(z)`. -/
theorem iInf_erealLagrangian_eq {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_prop : ∃ y₀, g y₀ ≠ ⊤) (hdom : (effDom f ∩ D).Nonempty)
    (A : E →L[ℝ] F) (z : F) :
    (⨅ x : E, erealLagrangian f g D h A x z) =
      -fenchelConjugate (innerₗ E) (f + extDomFun D h) (-ContinuousLinearMap.adjoint A z) -
        fenchelConjugate (innerₗ F) g z := by
  classical
  obtain ⟨y₀, hy₀⟩ := hg_prop
  have hgs_bot : fenchelConjugate (innerₗ F) g z ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀ z
  obtain ⟨x₀, hx₀f, hx₀D⟩ := hdom
  have hfh_x₀ : (f + extDomFun D h) x₀ ≠ ⊤ := by
    rw [Pi.add_apply, extDomFun_of_mem hx₀D]
    exact EReal.add_ne_top hx₀f (EReal.coe_ne_top _)
  have hconj_bot :
      fenchelConjugate (innerₗ E) (f + extDomFun D h) (-ContinuousLinearMap.adjoint A z) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ E) hfh_x₀ (-ContinuousLinearMap.adjoint A z)
  have hneg_iSup : ∀ φ : E → EReal, -(⨆ x : E, φ x) = ⨅ x : E, -φ x := fun φ ↦
    le_antisymm (le_iInf fun x ↦ EReal.neg_le_neg_iff.2 (le_iSup φ x))
      (EReal.le_neg_of_le_neg (iSup_le fun x ↦ EReal.le_neg_of_le_neg (iInf_le (fun y ↦ -φ y) x)))
  by_cases hz : z ∈ effDom (fenchelConjugate (innerₗ F) g)
  · have hgz : ((fenchelConjugate (innerₗ F) g z).toReal : EReal) =
        fenchelConjugate (innerₗ F) g z := EReal.coe_toReal hz hgs_bot
    rw [TauCeti.fenchelConjugate_apply, hneg_iSup, ← hgz, sub_eq_add_neg, ← EReal.coe_neg]
    have hshift : (⨅ x : E, -((innerₗ E x (-ContinuousLinearMap.adjoint A z) : EReal) -
          (f + extDomFun D h) x)) +
          ((-(fenchelConjugate (innerₗ F) g z).toReal : ℝ) : EReal) =
        ⨅ x : E, (-((innerₗ E x (-ContinuousLinearMap.adjoint A z) : EReal) -
          (f + extDomFun D h) x) +
          ((-(fenchelConjugate (innerₗ F) g z).toReal : ℝ) : EReal)) := by
      simpa [sub_eq_add_neg] using
        (EReal.iInf_sub_coe (fun x ↦ -((innerₗ E x (-ContinuousLinearMap.adjoint A z) :
          EReal) - (f + extDomFun D h) x)) ((fenchelConjugate (innerₗ F) g z).toReal)).symm
    rw [hshift]
    refine iInf_congr fun x ↦ ?_
    by_cases hx : x ∈ effDom f ∩ D
    · rw [erealLagrangian_of_mem_mem hx hz, lagrangian_apply]
      have hfx : ((f x).toReal : EReal) = f x := EReal.coe_toReal hx.1 (hf_bot x)
      rw [Pi.add_apply, extDomFun_of_mem hx.2, ← hfx, EReal.toReal_coe, innerₗ_apply_apply,
        inner_neg_right, ContinuousLinearMap.adjoint_inner_right, real_inner_comm z (A x)]
      simp only [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      ring
    · rw [erealLagrangian_of_notMem hx]
      simp only [mem_inter_iff, mem_effDom_iff, not_and] at hx
      have htop : (f + extDomFun D h) x = ⊤ := by
        rw [Pi.add_apply]
        by_cases hfx : f x = ⊤
        · rw [hfx, EReal.top_add_of_ne_bot (extDomFun_ne_bot D h x)]
        · rw [extDomFun_of_notMem (hx hfx), EReal.add_top_of_ne_bot (hf_bot x)]
      rw [htop]
      simp
  · have hgz_top : fenchelConjugate (innerₗ F) g z = ⊤ := by simpa using hz
    have hinf_bot : (⨅ x : E, erealLagrangian f g D h A x z) = ⊥ :=
      le_antisymm ((iInf_le _ x₀).trans_eq (erealLagrangian_of_mem_notMem ⟨hx₀f, hx₀D⟩ hz)) bot_le
    rw [hinf_bot, hgz_top]
    cases hval : fenchelConjugate (innerₗ E) (f + extDomFun D h) (-ContinuousLinearMap.adjoint A z)
      with
    | bot => exact absurd hval hconj_bot
    | top => simp
    | coe r => simp

/-- **Saddle-point equivalence** (`e-opt-cond` ↔ `IsSaddlePoint`): for proper convex `f`, `g ∈ Γ₀`,
and `h` convex differentiable on an open convex set `D`, `(x⋆, z⋆)` solves the optimality conditions
iff it is a saddle point of the Lagrangian. -/
theorem isOptimalPair_iff_isSaddlePoint {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ}
    (hf_bot : ∀ x, f x ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_prop : ∃ y₀, g y₀ ≠ ⊤) (hD_open : IsOpen D) (hh_conv : ConvexOn ℝ D h)
    (hh_diff : ∀ x ∈ D, DifferentiableAt ℝ h x) (A : E →L[ℝ] F) (xStar : E) (zStar : F) :
    IsOptimalPair f g D h A xStar zStar ↔ IsSaddlePoint f g D h A xStar zStar := by
  obtain ⟨y₀, hy₀⟩ := hg_prop
  have hgs_bot : ∀ z, fenchelConjugate (innerₗ F) g z ≠ ⊥ := fun z ↦
    TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀ z
  constructor
  · rintro ⟨hxD, hsub_f, hsub_g⟩
    have hfx : f xStar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hsub_f
    have hgz : fenchelConjugate (innerₗ F) g zStar ≠ ⊤ :=
      TauCeti.ne_top_of_mem_subdifferential (innerₗ F) hsub_g
    refine ⟨⟨hfx, hxD⟩, hgz, fun z ↦ ?_, fun x ↦ ?_⟩
    · by_cases hz : z ∈ effDom (fenchelConjugate (innerₗ F) g)
      · rw [erealLagrangian_of_mem_mem ⟨hfx, hxD⟩ hz,
          erealLagrangian_of_mem_mem ⟨hfx, hxD⟩ hgz, EReal.coe_le_coe_iff,
          lagrangian_apply, lagrangian_apply]
        have hinc := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ F) hsub_g hz
        rw [innerₗ_apply_apply, inner_sub_left] at hinc
        linarith
      · rw [erealLagrangian_of_mem_notMem ⟨hfx, hxD⟩ hz]; exact bot_le
    · by_cases hx : x ∈ effDom f ∩ D
      · rw [erealLagrangian_of_mem_mem ⟨hfx, hxD⟩ hgz,
          erealLagrangian_of_mem_mem hx hgz, EReal.coe_le_coe_iff,
          lagrangian_apply, lagrangian_apply]
        have hsub_f_ineq :=
          TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hsub_f hx.1
        rw [innerₗ_apply_apply, inner_neg_right, inner_add_right,
          ContinuousLinearMap.adjoint_inner_right,
          real_inner_comm (gradient h xStar) (x - xStar)] at hsub_f_ineq
        have hh_tang := convexOn_tangent_le hh_conv hxD hx.2 (hh_diff xStar hxD)
        linarith [show ⟪zStar, A (x - xStar)⟫_ℝ = ⟪zStar, A x⟫_ℝ - ⟪zStar, A xStar⟫_ℝ by
            rw [map_sub, inner_sub_right],
          real_inner_comm zStar (A (x - xStar))]
      · rw [erealLagrangian_of_notMem hx]; exact le_top
  · rintro ⟨⟨hfx, hxD⟩, hgz, hmax_z, hmin_x⟩
    refine ⟨hxD, ?_, ?_⟩
    · refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E)
        hf_bot hfx).2 fun x hx_dom ↦ ?_
      rw [innerₗ_apply_apply, inner_neg_right, inner_add_right,
        ContinuousLinearMap.adjoint_inner_right,
        real_inner_comm (gradient h xStar) (x - xStar), real_inner_comm zStar (A (x - xStar))]
      have hf_on : ConvexOn ℝ (effDom f) (fun u ↦ (f u).toReal) := by
        have hon := TauCeti.convexOn_toReal hf_conv hf_bot
        simpa [effDom_def] using hon
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), xStar + t • (x - xStar) ∈ D := by
        have hcont : Continuous (fun t : ℝ ↦ xStar + t • (x - xStar)) := by fun_prop
        have ht0 : Tendsto (fun t : ℝ ↦ xStar + t • (x - xStar)) (𝓝 0) (𝓝 xStar) := by
          simpa using hcont.tendsto 0
        exact nhdsWithin_le_nhds (ht0 (hD_open.mem_nhds hxD))
      have hslope_le : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          slope (fun s : ℝ ↦ -h (xStar + s • (x - xStar))) 0 t ≤
            (f x).toReal - (f xStar).toReal + ⟪zStar, A (x - xStar)⟫_ℝ := by
        filter_upwards [hev, Ioo_mem_nhdsGT zero_lt_one] with t htD ht01
        have htf : xStar + t • (x - xStar) ∈ effDom f := by
          rw [show xStar + t • (x - xStar) = (1 - t) • xStar + t • x by module]
          exact (TauCeti.convex_setOf_ne_top hf_conv) hfx hx_dom (sub_nonneg.2 ht01.2.le)
            ht01.1.le (sub_add_cancel 1 t)
        have hL := hmin_x (xStar + t • (x - xStar))
        rw [erealLagrangian_of_mem_mem ⟨hfx, hxD⟩ hgz,
          erealLagrangian_of_mem_mem ⟨htf, htD⟩ hgz, EReal.coe_le_coe_iff,
          lagrangian_apply, lagrangian_apply] at hL
        have hf_t : (f (xStar + t • (x - xStar))).toReal ≤
            (1 - t) * (f xStar).toReal + t * (f x).toReal := by
          rw [show xStar + t • (x - xStar) = (1 - t) • xStar + t • x by module]
          simpa only [smul_eq_mul] using hf_on.2 hfx hx_dom (sub_nonneg.2 ht01.2.le)
            ht01.1.le (sub_add_cancel 1 t)
        have hA_t : ⟪zStar, A (xStar + t • (x - xStar))⟫_ℝ - ⟪zStar, A xStar⟫_ℝ =
            t * ⟪zStar, A (x - xStar)⟫_ℝ := by
          rw [map_add, map_smul, inner_add_right, real_inner_smul_right]; ring
        have hnum : -(h (xStar + t • (x - xStar)) - h xStar) ≤
            t * ((f x).toReal - (f xStar).toReal + ⟪zStar, A (x - xStar)⟫_ℝ) := by
          linarith
        simp only [slope_def_field, sub_zero, zero_smul, add_zero]
        rw [div_le_iff₀ ht01.1]
        linarith
      have hderiv : HasDerivAt (fun s : ℝ ↦ -h (xStar + s • (x - xStar)))
          (-⟪gradient h xStar, x - xStar⟫_ℝ) 0 := by
        have hline : HasDerivAt (fun s : ℝ ↦ xStar + s • (x - xStar)) (x - xStar) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - xStar)).const_add xStar
        have hh' : HasFDerivAt h (fderiv ℝ h xStar) (xStar + (0 : ℝ) • (x - xStar)) := by
          simpa using (hh_diff xStar hxD).hasFDerivAt
        have hcomp := (hh'.comp_hasDerivAt 0 hline).neg
        have hcomp' : HasDerivAt (fun s : ℝ ↦ -h (xStar + s • (x - xStar)))
            (-fderiv ℝ h xStar (x - xStar)) 0 := hcomp
        rwa [(hh_diff xStar hxD).hasGradientAt.hasFDerivAt.fderiv,
          InnerProductSpace.toDual_apply_apply] at hcomp'
      have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hderiv.hasDerivWithinAt
      have hfin := le_of_tendsto hlim hslope_le
      linarith
    · refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ F)
        hgs_bot hgz).2 fun z hz ↦ ?_
      have hL := hmax_z z
      rw [erealLagrangian_of_mem_mem ⟨hfx, hxD⟩ hz,
        erealLagrangian_of_mem_mem ⟨hfx, hxD⟩ hgz, EReal.coe_le_coe_iff,
        lagrangian_apply, lagrangian_apply] at hL
      rw [innerₗ_apply_apply, inner_sub_left]
      linarith

/-- The dual objective `-(f + h)⋆(-Aᵀ z) - g⋆(z)` in `(e-prob-dual)`. -/
def dualObj (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F)
    (z : F) : EReal :=
  -fenchelConjugate (innerₗ E) (f + extDomFun D h) (-ContinuousLinearMap.adjoint A z) -
    fenchelConjugate (innerₗ F) g z

theorem dualObj_def (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ)
    (A : E →L[ℝ] F) :
    dualObj f g D h A = fun z ↦
      -fenchelConjugate (innerₗ E) (f + extDomFun D h) (-ContinuousLinearMap.adjoint A z) -
        fenchelConjugate (innerₗ F) g z := (rfl)

@[simp, grind =] theorem dualObj_apply (f : E → EReal) (g : F → EReal) (D : Set E)
    (h : E → ℝ) (A : E →L[ℝ] F) (z : F) :
    dualObj f g D h A z =
      -fenchelConjugate (innerₗ E) (f + extDomFun D h) (-ContinuousLinearMap.adjoint A z) -
        fenchelConjugate (innerₗ F) g z := (rfl)

omit [CompleteSpace E] in
theorem primalObj_eq_iSup_erealLagrangian {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} (hg : InGamma0 g) (A : E →L[ℝ] F) (hf_bot : ∀ x, f x ≠ ⊥) (x : E) :
    primalObj f g D h A x = ⨆ z : F, erealLagrangian f g D h A x z := by
  rw [primalObj_apply, iSup_erealLagrangian_eq hg A hf_bot x]

theorem dualObj_eq_iInf_erealLagrangian {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} (hf_bot : ∀ x, f x ≠ ⊥) (hg_prop : ∃ y₀, g y₀ ≠ ⊤)
    (hdom : (effDom f ∩ D).Nonempty) (A : E →L[ℝ] F) (z : F) :
    dualObj f g D h A z = ⨅ x : E, erealLagrangian f g D h A x z := by
  rw [dualObj_apply, iInf_erealLagrangian_eq hf_bot hg_prop hdom A z]

/-- **Weak Fenchel duality** for `(e-prob)` and `(e-prob-dual)`: under the standing `≠ ⊥`
hypotheses, `dualObj f g D h A z ≤ primalObj f g D h A x` for all `x, z`. -/
theorem weak_duality_ereal {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ}
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥) (A : E →L[ℝ] F) (x : E) (z : F) :
    dualObj f g D h A z ≤ primalObj f g D h A x := by
  rw [dualObj_apply, primalObj_apply]
  have hfh_bot : ∀ u, (f + extDomFun D h) u ≠ ⊥ := fun u ↦
    EReal.add_ne_bot_iff.2 ⟨hf_bot u, extDomFun_ne_bot D h u⟩
  rcases eq_or_ne ((f + extDomFun D h) x) ⊤ with hfx | hfx
  · rw [Pi.add_apply] at hfx
    rw [hfx, EReal.top_add_of_ne_bot (hg_bot (A x))]
    exact le_top
  rcases eq_or_ne (g (A x)) ⊤ with hgAx | hgAx
  · rw [hgAx, EReal.add_top_of_ne_bot (by simpa [Pi.add_apply] using hfh_bot x)]
    exact le_top
  rcases eq_or_ne (fenchelConjugate (innerₗ E) (f + extDomFun D h)
      (-ContinuousLinearMap.adjoint A z)) ⊤ with hyf | hyf
  · rw [hyf, EReal.neg_top, sub_eq_add_neg, EReal.bot_add]
    exact bot_le
  rcases eq_or_ne (fenchelConjugate (innerₗ F) g z) ⊤ with hyg | hyg
  · rw [hyg, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
    exact bot_le
  have hadj : ∀ u v, innerₗ E u ((ContinuousLinearMap.adjoint A).toLinearMap v) =
      innerₗ F (A.toLinearMap u) v := fun u v ↦ by
    simp only [innerₗ_apply_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hw := TauCeti.weak_fenchel_duality_pointwise (innerₗ E) (innerₗ F) A.toLinearMap
    (ContinuousLinearMap.adjoint A).toLinearMap hadj hfh_bot hg_bot x
    (y := -z) (by simpa using hyf) (by simpa using hyg)
  simpa [Pi.add_apply] using hw

/-- Weak duality in infimum–supremum form: `⨆ z, dualObj ... z ≤ ⨅ x, primalObj ... x`. -/
theorem iSup_dualObj_le_iInf_primalObj {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥) (A : E →L[ℝ] F) :
    (⨆ z : F, dualObj f g D h A z) ≤ ⨅ x : E, primalObj f g D h A x :=
  iSup_le fun z ↦ le_iInf fun x ↦ weak_duality_ereal hf_bot hg_bot A x z

/-- **Strong Fenchel duality at a saddle point**: at any saddle point `(x⋆, z⋆)`, the primal
infimum, primal value, saddle value, dual value, and dual supremum all coincide. -/
theorem strong_duality_of_isSaddlePoint {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} (hf_bot : ∀ x, f x ≠ ⊥) (hg : InGamma0 g) {A : E →L[ℝ] F}
    {xStar : E} {zStar : F} (hsad : IsSaddlePoint f g D h A xStar zStar) :
    (⨅ x : E, primalObj f g D h A x) = primalObj f g D h A xStar ∧
      primalObj f g D h A xStar = erealLagrangian f g D h A xStar zStar ∧
      erealLagrangian f g D h A xStar zStar = dualObj f g D h A zStar ∧
      dualObj f g D h A zStar = ⨆ z : F, dualObj f g D h A z := by
  obtain ⟨h0, h1, h2, h3⟩ := saddlePoint_minimax_eq hsad
  have hp : ∀ x : E, (⨆ z : F, erealLagrangian f g D h A x z) = primalObj f g D h A x :=
    fun x ↦ (primalObj_eq_iSup_erealLagrangian hg A hf_bot x).symm
  have hd : ∀ z : F, (⨅ x : E, erealLagrangian f g D h A x z) = dualObj f g D h A z :=
    fun z ↦ (dualObj_eq_iInf_erealLagrangian hf_bot hg.exists_ne_top ⟨xStar, hsad.1⟩ A z).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [hp] using h0
  · simpa only [hp] using h1
  · simpa only [hd] using h2
  · simpa only [hd] using h3

/-- **Strong Fenchel duality at an optimal primal–dual pair**: at any solution `(x⋆, z⋆)` of
`(e-opt-cond)`, the primal infimum, primal value, saddle value, dual value, and dual supremum
all coincide. -/
theorem strong_duality_of_isOptimalPair {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} (hf_bot : ∀ x, f x ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg : InGamma0 g) (hD_open : IsOpen D) (hh_conv : ConvexOn ℝ D h)
    (hh_diff : ∀ x ∈ D, DifferentiableAt ℝ h x) {A : E →L[ℝ] F} {xStar : E} {zStar : F}
    (hopt : IsOptimalPair f g D h A xStar zStar) :
    (⨅ x : E, primalObj f g D h A x) = primalObj f g D h A xStar ∧
      primalObj f g D h A xStar = erealLagrangian f g D h A xStar zStar ∧
      erealLagrangian f g D h A xStar zStar = dualObj f g D h A zStar ∧
      dualObj f g D h A zStar = ⨆ z : F, dualObj f g D h A z :=
  strong_duality_of_isSaddlePoint hf_bot hg
    ((isOptimalPair_iff_isSaddlePoint hf_bot hf_conv hg.exists_ne_top hD_open hh_conv
      hh_diff A xStar zStar).1 hopt)

end DualitySetup

section SplittingBasic

variable {E F : Type*}

/-- Separable nonsmooth term `(x, y) ↦ f x + g y` on `WithLp 2 (E × F)`. -/
def splitFun (f : E → EReal) (g : F → EReal) (p : WithLp 2 (E × F)) : EReal :=
  f p.fst + g p.snd

theorem splitFun_def (f : E → EReal) (g : F → EReal) :
    splitFun f g = fun p : WithLp 2 (E × F) ↦ f p.fst + g p.snd := (rfl)

@[simp, grind =] theorem splitFun_apply (f : E → EReal) (g : F → EReal)
    (p : WithLp 2 (E × F)) :
    splitFun f g p = f p.fst + g p.snd := (rfl)

/-- Lifted smooth term `(x, y) ↦ h x` on `WithLp 2 (E × F)`. -/
def splitSmooth (h : E → ℝ) (p : WithLp 2 (E × F)) : ℝ := h p.fst

theorem splitSmooth_def (h : E → ℝ) :
    splitSmooth (F := F) h = fun p : WithLp 2 (E × F) ↦ h p.fst := (rfl)

@[simp, grind =] theorem splitSmooth_apply (h : E → ℝ) (p : WithLp 2 (E × F)) :
    splitSmooth h p = h p.fst := (rfl)

/-- Lifted smooth domain `{(x, y) : WithLp 2 (E × F) | x ∈ D}`. -/
def splitDom (D : Set E) : Set (WithLp 2 (E × F)) := {p | p.fst ∈ D}

theorem splitDom_def (D : Set E) :
    splitDom (F := F) D = {p : WithLp 2 (E × F) | p.fst ∈ D} := (rfl)

@[simp, grind =] theorem mem_splitDom_iff {D : Set E} {p : WithLp 2 (E × F)} :
    p ∈ splitDom D ↔ p.fst ∈ D := (Iff.rfl)

private lemma mem_effDom_splitFun_inter_iff {f : E → EReal} {g : F → EReal} {D : Set E}
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥) (p : WithLp 2 (E × F)) :
    p ∈ effDom (splitFun f g) ∩ splitDom D ↔
      (p.fst ∈ effDom f ∩ D) ∧ p.snd ∈ effDom g := by
  simp only [mem_inter_iff, mem_effDom_iff, splitFun_apply, mem_splitDom_iff]
  by_cases h1 : f p.fst = ⊤ <;> by_cases h2 : g p.snd = ⊤ <;> by_cases h3 : p.fst ∈ D <;>
    simp [h1, h2, h3, EReal.top_add_of_ne_bot, EReal.add_top_of_ne_bot, hf_bot p.fst,
      hg_bot p.snd, EReal.add_ne_top]

private lemma toReal_splitFun {f : E → EReal} {g : F → EReal}
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥) {p : WithLp 2 (E × F)}
    (h1 : p.fst ∈ effDom f) (h2 : p.snd ∈ effDom g) :
    (splitFun f g p).toReal = (f p.fst).toReal + (g p.snd).toReal := by
  conv_lhs =>
    rw [splitFun_apply, ← EReal.coe_toReal (mem_effDom_iff.1 h1) (hf_bot p.fst),
      ← EReal.coe_toReal (mem_effDom_iff.1 h2) (hg_bot p.snd), ← EReal.coe_add]
  rw [EReal.toReal_coe]

end SplittingBasic

section SplittingDefs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Splitting constraint operator `(x, y) ↦ A x - y` on `WithLp 2 (E × F)`. -/
def splitEqOp (A : E →L[ℝ] F) : WithLp 2 (E × F) →L[ℝ] F :=
  A.comp (WithLp.fstL 2 ℝ E F) - WithLp.sndL 2 ℝ E F

theorem splitEqOp_def (A : E →L[ℝ] F) :
    splitEqOp A = A.comp (WithLp.fstL 2 ℝ E F) - WithLp.sndL 2 ℝ E F := (rfl)

@[simp, grind =] theorem splitEqOp_apply (A : E →L[ℝ] F) (p : WithLp 2 (E × F)) :
    splitEqOp A p = A p.fst - p.snd := (rfl)

/-- Primal objective for the equality-constrained splitting reformulation
`minimize_{x,y} f x + g y + h x subject to A x = y` on `WithLp 2 (E × F)`. -/
def splitPrimalObj (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F)
    (p : WithLp 2 (E × F)) : EReal :=
  primalObj (splitFun f g) (VariationalAnalysis.charIndicator ({0} : Set F))
    (splitDom D) (splitSmooth h) (splitEqOp A) p

theorem splitPrimalObj_def (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ)
    (A : E →L[ℝ] F) :
    splitPrimalObj f g D h A =
      primalObj (splitFun f g) (VariationalAnalysis.charIndicator ({0} : Set F))
        (splitDom D) (splitSmooth h) (splitEqOp A) := (rfl)

@[simp, grind =] theorem splitPrimalObj_apply (f : E → EReal) (g : F → EReal) (D : Set E)
    (h : E → ℝ) (A : E →L[ℝ] F) (p : WithLp 2 (E × F)) :
    splitPrimalObj f g D h A p =
      f p.fst + g p.snd + extDomFun D h p.fst +
        VariationalAnalysis.charIndicator ({0} : Set F) (A p.fst - p.snd) := by
  rw [splitPrimalObj, primalObj_apply, splitFun_apply, splitEqOp_apply]
  by_cases hp : p.fst ∈ D
  · rw [extDomFun_of_mem (mem_splitDom_iff.2 hp), extDomFun_of_mem hp, splitSmooth_apply]
  · rw [extDomFun_of_notMem (by simpa [mem_splitDom_iff] using hp), extDomFun_of_notMem hp]

/-- Extended-real Lagrangian for the equality-constrained splitting reformulation. -/
def splitLagrangian (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F)
    (p : WithLp 2 (E × F)) (z : F) : EReal :=
  erealLagrangian (splitFun f g) (VariationalAnalysis.charIndicator ({0} : Set F))
    (splitDom D) (splitSmooth h) (splitEqOp A) p z

theorem splitLagrangian_def (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ)
    (A : E →L[ℝ] F) :
    splitLagrangian f g D h A =
      erealLagrangian (splitFun f g) (VariationalAnalysis.charIndicator ({0} : Set F))
        (splitDom D) (splitSmooth h) (splitEqOp A) := (rfl)

@[simp, grind =] theorem splitLagrangian_apply (f : E → EReal) (g : F → EReal) (D : Set E)
    (h : E → ℝ) (A : E →L[ℝ] F) (p : WithLp 2 (E × F)) (z : F) :
    splitLagrangian f g D h A p z =
      erealLagrangian (splitFun f g) (VariationalAnalysis.charIndicator ({0} : Set F))
        (splitDom D) (splitSmooth h) (splitEqOp A) p z := (rfl)

private lemma fenchelConjugate_charIndicator_zero (z : F) :
    fenchelConjugate (innerₗ F) (VariationalAnalysis.charIndicator ({0} : Set F)) z = 0 := by
  rw [VariationalAnalysis.fenchelConjugate_charIndicator]
  refine le_antisymm ((VariationalAnalysis.supportFun_le_iff (innerₗ F)).2 fun w hw ↦ by
    rw [mem_singleton_iff.1 hw, map_zero, LinearMap.zero_apply, EReal.coe_zero]) ?_
  simpa using VariationalAnalysis.le_supportFun (innerₗ F) (mem_singleton (0 : F)) z

theorem splitLagrangian_of_mem {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ}
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥) (A : E →L[ℝ] F)
    {p : WithLp 2 (E × F)} (h1 : p.fst ∈ effDom f ∩ D) (h2 : p.snd ∈ effDom g) (z : F) :
    splitLagrangian f g D h A p z =
      (((f p.fst).toReal + (g p.snd).toReal + h p.fst + ⟪z, A p.fst - p.snd⟫_ℝ : ℝ) : EReal) := by
  have hp : p ∈ effDom (splitFun f g) ∩ splitDom D :=
    (mem_effDom_splitFun_inter_iff hf_bot hg_bot p).2 ⟨h1, h2⟩
  have hz : z ∈ effDom (fenchelConjugate (innerₗ F)
      (VariationalAnalysis.charIndicator ({0} : Set F))) := by
    rw [mem_effDom_iff, fenchelConjugate_charIndicator_zero]; exact EReal.zero_ne_top
  rw [splitLagrangian_apply, erealLagrangian_of_mem_mem hp hz, lagrangian_apply,
    toReal_splitFun hf_bot hg_bot h1.1 h2, splitSmooth_apply, splitEqOp_apply,
    fenchelConjugate_charIndicator_zero, EReal.toReal_zero, sub_zero]

theorem splitLagrangian_of_notMem {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ}
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥) (A : E →L[ℝ] F)
    {p : WithLp 2 (E × F)} (hp : ¬(p.fst ∈ effDom f ∩ D ∧ p.snd ∈ effDom g)) (z : F) :
    splitLagrangian f g D h A p z = ⊤ := by
  rw [splitLagrangian_apply, erealLagrangian_of_notMem
    (mt (mem_effDom_splitFun_inter_iff hf_bot hg_bot p).1 hp)]

/-- Equivalence of primal infima between the original problem `(e-prob)` and its
equality-constrained splitting reformulation `minimize_{x,y} f x + g y + h x s.t. A x = y`. -/
theorem iInf_splitPrimalObj_eq {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (A : E →L[ℝ] F) :
    (⨅ p : WithLp 2 (E × F), splitPrimalObj f g D h A p) = ⨅ x : E, primalObj f g D h A x := by
  refine le_antisymm (le_iInf fun x ↦ ?_) (le_iInf fun p ↦ ?_)
  · refine (iInf_le (splitPrimalObj f g D h A) (WithLp.toLp 2 (x, A x))).trans_eq ?_
    rw [splitPrimalObj_apply, primalObj_apply, WithLp.toLp_fst, WithLp.toLp_snd, sub_self,
      VariationalAnalysis.charIndicator_of_mem (mem_singleton (0 : F)), add_zero, add_right_comm]
  · by_cases hp : p.snd = A p.fst
    · refine (iInf_le (primalObj f g D h A) p.fst).trans_eq ?_
      rw [splitPrimalObj_apply, primalObj_apply, hp, sub_self,
        VariationalAnalysis.charIndicator_of_mem (mem_singleton (0 : F)), add_zero,
        add_right_comm]
    · have hne0 : A p.fst - p.snd ∉ ({0} : Set F) := by
        rw [mem_singleton_iff, sub_eq_zero]
        exact Ne.symm hp
      have hbot : f p.fst + g p.snd + extDomFun D h p.fst ≠ ⊥ :=
        EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2 ⟨hf_bot p.fst, hg_bot p.snd⟩,
          extDomFun_ne_bot D h p.fst⟩
      rw [splitPrimalObj_apply, VariationalAnalysis.charIndicator_of_notMem hne0,
        EReal.add_top_of_ne_bot hbot]
      exact le_top

/-- Saddle-point predicate for the equality-constrained splitting reformulation. -/
def IsSplitSaddlePoint (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ)
    (A : E →L[ℝ] F) (p : WithLp 2 (E × F)) (z : F) : Prop :=
  IsSaddlePoint (splitFun f g) (VariationalAnalysis.charIndicator ({0} : Set F))
    (splitDom D) (splitSmooth h) (splitEqOp A) p z

theorem isSplitSaddlePoint_def (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ)
    (A : E →L[ℝ] F) (p : WithLp 2 (E × F)) (z : F) :
    IsSplitSaddlePoint f g D h A p z ↔
      IsSaddlePoint (splitFun f g) (VariationalAnalysis.charIndicator ({0} : Set F))
        (splitDom D) (splitSmooth h) (splitEqOp A) p z :=
  (Iff.rfl)

@[simp, grind =] theorem isSplitSaddlePoint_iff {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} {A : E →L[ℝ] F} {p : WithLp 2 (E × F)} {z : F} :
    IsSplitSaddlePoint f g D h A p z ↔
      IsSaddlePoint (splitFun f g) (VariationalAnalysis.charIndicator ({0} : Set F))
        (splitDom D) (splitSmooth h) (splitEqOp A) p z :=
  (Iff.rfl)

private lemma innerₗ_prod_apply (p q : WithLp 2 (E × F)) :
    innerₗ (WithLp 2 (E × F)) p q = ⟪p.fst, q.fst⟫_ℝ + ⟪p.snd, q.snd⟫_ℝ :=
  WithLp.prod_inner_apply p q

private lemma mem_subdifferential_splitFun_iff {f : E → EReal} {g : F → EReal}
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥) (x u : E) (y v : F) :
    WithLp.toLp 2 (u, v) ∈ subdifferential (innerₗ (WithLp 2 (E × F))) (splitFun f g)
        (WithLp.toLp 2 (x, y)) ↔
      u ∈ subdifferential (innerₗ E) f x ∧ v ∈ subdifferential (innerₗ F) g y := by
  rw [TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff,
    TauCeti.mem_subdifferential_iff, splitFun_apply, WithLp.toLp_fst, WithLp.toLp_snd]
  constructor
  · rintro ⟨_, htop, hineq⟩
    have hfx_top : f x ≠ ⊤ := fun ht ↦ htop (by rw [ht, EReal.top_add_of_ne_bot (hg_bot y)])
    have hgy_top : g y ≠ ⊤ := fun ht ↦ htop (by rw [ht, EReal.add_top_of_ne_bot (hf_bot x)])
    refine ⟨⟨hf_bot x, hfx_top, fun x' ↦ ?_⟩, ⟨hg_bot y, hgy_top, fun y' ↦ ?_⟩⟩
    · by_cases hx' : f x' = ⊤
      · rw [hx']; exact le_top
      · have h1 := hineq (WithLp.toLp 2 (x', y))
        simp only [splitFun_apply, innerₗ_prod_apply, WithLp.sub_fst, WithLp.sub_snd,
          WithLp.toLp_fst, WithLp.toLp_snd, sub_self, inner_zero_left, add_zero] at h1
        rw [innerₗ_apply_apply, ← EReal.coe_toReal hfx_top (hf_bot x),
          ← EReal.coe_toReal hx' (hf_bot x'), ← EReal.coe_add, EReal.coe_le_coe_iff]
        rw [← EReal.coe_toReal hfx_top (hf_bot x), ← EReal.coe_toReal hgy_top (hg_bot y),
          ← EReal.coe_toReal hx' (hf_bot x'), ← EReal.coe_add, ← EReal.coe_add,
          ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
        linarith
    · by_cases hy' : g y' = ⊤
      · rw [hy']; exact le_top
      · have h1 := hineq (WithLp.toLp 2 (x, y'))
        simp only [splitFun_apply, innerₗ_prod_apply, WithLp.sub_fst, WithLp.sub_snd,
          WithLp.toLp_fst, WithLp.toLp_snd, sub_self, inner_zero_left, zero_add] at h1
        rw [innerₗ_apply_apply, ← EReal.coe_toReal hgy_top (hg_bot y),
          ← EReal.coe_toReal hy' (hg_bot y'), ← EReal.coe_add, EReal.coe_le_coe_iff]
        rw [← EReal.coe_toReal hfx_top (hf_bot x), ← EReal.coe_toReal hgy_top (hg_bot y),
          ← EReal.coe_toReal hy' (hg_bot y'), ← EReal.coe_add, ← EReal.coe_add,
          ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
        linarith
  · rintro ⟨⟨_, hfx_top, hu⟩, ⟨_, hgy_top, hv⟩⟩
    refine ⟨EReal.add_ne_bot_iff.2 ⟨hf_bot x, hg_bot y⟩, EReal.add_ne_top hfx_top hgy_top,
      fun p ↦ ?_⟩
    have hux := hu p.fst
    have hvy := hv p.snd
    rw [innerₗ_apply_apply] at hux hvy
    rw [splitFun_apply, innerₗ_prod_apply, WithLp.sub_fst, WithLp.sub_snd,
      WithLp.toLp_fst, WithLp.toLp_snd, EReal.coe_add, add_add_add_comm]
    exact add_le_add hux hvy

end SplittingDefs

section SplittingTheorems

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] in
/-- **Saddle-point equivalence for the splitting reformulation**: `(WithLp.toLp 2 (x, A x), z)` is a
saddle point for the equality-constrained splitting problem iff `(x, z)` is a saddle point for
`(f, g, D, h, A)`. -/
theorem isSplitSaddlePoint_iff_isSaddlePoint {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} (hf_bot : ∀ u, f u ≠ ⊥) (hg : InGamma0 g) (A : E →L[ℝ] F)
    (x : E) (z : F) :
    IsSplitSaddlePoint f g D h A (WithLp.toLp 2 (x, A x)) z ↔
      IsSaddlePoint f g D h A x z := by
  have hg_bot := hg.ne_bot
  have hgs_bot : ∀ w, fenchelConjugate (innerₗ F) g w ≠ ⊥ := fun w ↦
    let ⟨y₀, hy₀⟩ := hg.exists_ne_top; TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀ w
  have hbiconj : fenchelConjugate (innerₗ F) (fenchelConjugate (innerₗ F) g) (A x) = g (A x) :=
    congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      hg.convex_epigraph hg.lowerSemicontinuous hg.ne_bot) (A x)
  have hz0 : z ∈ effDom (fenchelConjugate (innerₗ F)
      (VariationalAnalysis.charIndicator ({0} : Set F))) := by
    rw [mem_effDom_iff, fenchelConjugate_charIndicator_zero]; exact EReal.zero_ne_top
  let pStar : WithLp 2 (E × F) := WithLp.toLp 2 (x, A x)
  constructor
  · rintro ⟨hpStar, -, -, hmin_p⟩
    obtain ⟨hx, hAx⟩ := (mem_effDom_splitFun_inter_iff hf_bot hg_bot pStar).1 hpStar
    rw [WithLp.toLp_fst] at hx; rw [WithLp.toLp_snd] at hAx
    have hconj_le : fenchelConjugate (innerₗ F) g z ≤
        ((⟪z, A x⟫_ℝ - (g (A x)).toReal : ℝ) : EReal) := by
      refine TauCeti.fenchelConjugate_le (innerₗ F) fun y' ↦ ?_
      by_cases hy' : y' ∈ effDom g
      · have hL := hmin_p (WithLp.toLp 2 (x, y'))
        change splitLagrangian f g D h A pStar z ≤
          splitLagrangian f g D h A (WithLp.toLp 2 (x, y')) z at hL
        rw [splitLagrangian_of_mem hf_bot hg_bot A (by simpa [pStar] using hx)
            (by simpa [pStar] using hAx) z,
          splitLagrangian_of_mem hf_bot hg_bot A (by simpa using hx) (by simpa using hy') z,
          EReal.coe_le_coe_iff] at hL
        simp only [pStar, WithLp.toLp_fst, WithLp.toLp_snd, sub_self, inner_zero_right,
          inner_sub_right] at hL
        rw [innerₗ_apply_apply,
          ← EReal.coe_toReal (mem_effDom_iff.1 hy') (hg_bot y'), ← EReal.coe_sub,
          EReal.coe_le_coe_iff, real_inner_comm z y']
        linarith
      · have htop : g y' = ⊤ := by simpa using hy'
        rw [htop, EReal.sub_top]; exact bot_le
    have hz : z ∈ effDom (fenchelConjugate (innerₗ F) g) :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) hconj_le
    have hgz_eq : (fenchelConjugate (innerₗ F) g z).toReal = ⟪z, A x⟫_ℝ - (g (A x)).toReal := by
      have hge := TauCeti.sub_le_fenchelConjugate (innerₗ F) g (A x) z
      rw [innerₗ_apply_apply, ← EReal.coe_toReal (mem_effDom_iff.1 hAx) (hg_bot (A x)),
        ← EReal.coe_toReal (mem_effDom_iff.1 hz) (hgs_bot z), ← EReal.coe_sub,
        EReal.coe_le_coe_iff, real_inner_comm z (A x)] at hge
      rw [← EReal.coe_toReal (mem_effDom_iff.1 hz) (hgs_bot z), EReal.coe_le_coe_iff]
        at hconj_le
      linarith
    refine isSaddlePoint_iff.2 ⟨hx, hz, fun z' ↦ ?_, fun x' ↦ ?_⟩
    · by_cases hz' : z' ∈ effDom (fenchelConjugate (innerₗ F) g)
      · rw [erealLagrangian_of_mem_mem hx hz', erealLagrangian_of_mem_mem hx hz,
          EReal.coe_le_coe_iff, lagrangian_apply, lagrangian_apply]
        have hbi := TauCeti.sub_le_fenchelConjugate (innerₗ F)
          (fenchelConjugate (innerₗ F) g) z' (A x)
        rw [hbiconj, innerₗ_apply_apply,
          ← EReal.coe_toReal (mem_effDom_iff.1 hz') (hgs_bot z'),
          ← EReal.coe_toReal (mem_effDom_iff.1 hAx) (hg_bot (A x)),
          ← EReal.coe_sub, EReal.coe_le_coe_iff] at hbi
        linarith
      · rw [erealLagrangian_of_mem_notMem hx hz']; exact bot_le
    · by_cases hx' : x' ∈ effDom f ∩ D
      · rw [erealLagrangian_of_mem_mem hx hz, erealLagrangian_of_mem_mem hx' hz,
          EReal.coe_le_coe_iff, lagrangian_apply, lagrangian_apply]
        have hL := hmin_p (WithLp.toLp 2 (x', A x))
        change splitLagrangian f g D h A pStar z ≤
          splitLagrangian f g D h A (WithLp.toLp 2 (x', A x)) z at hL
        rw [splitLagrangian_of_mem hf_bot hg_bot A (by simpa [pStar] using hx)
            (by simpa [pStar] using hAx) z,
          splitLagrangian_of_mem hf_bot hg_bot A (by simpa using hx') (by simpa using hAx) z,
          EReal.coe_le_coe_iff] at hL
        simp only [pStar, WithLp.toLp_fst, WithLp.toLp_snd, sub_self, inner_zero_right,
          inner_sub_right] at hL
        linarith
      · rw [erealLagrangian_of_notMem hx']; exact le_top
  · intro hsad
    obtain ⟨hx, hz, hmax_z, hmin_x⟩ := isSaddlePoint_iff.1 hsad
    have hgAx_le : g (A x) ≤ ((⟪z, A x⟫_ℝ - (fenchelConjugate (innerₗ F) g z).toReal : ℝ) :
        EReal) := by
      rw [← hbiconj]
      refine TauCeti.fenchelConjugate_le (innerₗ F) fun z' ↦ ?_
      by_cases hz' : z' ∈ effDom (fenchelConjugate (innerₗ F) g)
      · have hL := hmax_z z'
        rw [erealLagrangian_of_mem_mem hx hz', erealLagrangian_of_mem_mem hx hz,
          EReal.coe_le_coe_iff, lagrangian_apply, lagrangian_apply] at hL
        rw [innerₗ_apply_apply,
          ← EReal.coe_toReal (mem_effDom_iff.1 hz') (hgs_bot z'), ← EReal.coe_sub,
          EReal.coe_le_coe_iff]
        linarith
      · have htop : fenchelConjugate (innerₗ F) g z' = ⊤ := by simpa using hz'
        rw [htop, EReal.sub_top]; exact bot_le
    have hAx : A x ∈ effDom g := ne_top_of_le_ne_top (EReal.coe_ne_top _) hgAx_le
    have hgz_eq : (fenchelConjugate (innerₗ F) g z).toReal = ⟪z, A x⟫_ℝ - (g (A x)).toReal := by
      have hge := TauCeti.sub_le_fenchelConjugate (innerₗ F) g (A x) z
      rw [innerₗ_apply_apply, ← EReal.coe_toReal (mem_effDom_iff.1 hAx) (hg_bot (A x)),
        ← EReal.coe_toReal (mem_effDom_iff.1 hz) (hgs_bot z), ← EReal.coe_sub,
        EReal.coe_le_coe_iff, real_inner_comm z (A x)] at hge
      rw [← EReal.coe_toReal (mem_effDom_iff.1 hAx) (hg_bot (A x)), EReal.coe_le_coe_iff]
        at hgAx_le
      linarith
    have hpStar : pStar ∈ effDom (splitFun f g) ∩ splitDom D :=
      (mem_effDom_splitFun_inter_iff hf_bot hg_bot pStar).2
        ⟨by simpa [pStar] using hx, by simpa [pStar] using hAx⟩
    refine isSaddlePoint_iff.2 ⟨hpStar, hz0, fun z' ↦ ?_, fun p' ↦ ?_⟩
    · change splitLagrangian f g D h A pStar z' ≤ splitLagrangian f g D h A pStar z
      rw [splitLagrangian_of_mem hf_bot hg_bot A (by simpa [pStar] using hx)
          (by simpa [pStar] using hAx) z',
        splitLagrangian_of_mem hf_bot hg_bot A (by simpa [pStar] using hx)
          (by simpa [pStar] using hAx) z]
      simp only [pStar, WithLp.toLp_fst, WithLp.toLp_snd, sub_self, inner_zero_right]
      exact le_rfl
    · change splitLagrangian f g D h A pStar z ≤ splitLagrangian f g D h A p' z
      by_cases hp' : p'.fst ∈ effDom f ∩ D ∧ p'.snd ∈ effDom g
      · rw [splitLagrangian_of_mem hf_bot hg_bot A (by simpa [pStar] using hx)
            (by simpa [pStar] using hAx) z,
          splitLagrangian_of_mem hf_bot hg_bot A hp'.1 hp'.2 z, EReal.coe_le_coe_iff]
        have hLx := hmin_x p'.fst
        rw [erealLagrangian_of_mem_mem hx hz, erealLagrangian_of_mem_mem hp'.1 hz,
          EReal.coe_le_coe_iff, lagrangian_apply, lagrangian_apply] at hLx
        have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ F) g p'.snd z
        rw [innerₗ_apply_apply,
          ← EReal.coe_toReal (mem_effDom_iff.1 hp'.2) (hg_bot p'.snd),
          ← EReal.coe_toReal (mem_effDom_iff.1 hz) (hgs_bot z),
          ← EReal.coe_sub, EReal.coe_le_coe_iff, real_inner_comm z p'.snd] at hfy
        simp only [pStar, WithLp.toLp_fst, WithLp.toLp_snd, sub_self, inner_zero_right,
          inner_sub_right]
        linarith
      · rw [splitLagrangian_of_notMem hf_bot hg_bot A hp' z]; exact le_top

private lemma adjoint_splitEqOp (A : E →L[ℝ] F) (z : F) :
    ContinuousLinearMap.adjoint (splitEqOp A) z =
      WithLp.toLp 2 (ContinuousLinearMap.adjoint A z, -z) := by
  refine ext_inner_right ℝ fun p ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, splitEqOp_apply]
  change ⟪z, A p.fst - p.snd⟫_ℝ = ⟪ContinuousLinearMap.adjoint A z, p.fst⟫_ℝ + ⟪-z, p.snd⟫_ℝ
  rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left A p.fst z, inner_neg_left,
    sub_eq_add_neg]

private lemma gradient_splitSmooth {D : Set E} {h : E → ℝ}
    (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u) {p : WithLp 2 (E × F)} (hp : p.fst ∈ D) :
    gradient (splitSmooth (F := F) h) p = WithLp.toLp 2 (gradient h p.fst, (0 : F)) := by
  have hd : DifferentiableAt ℝ h p.fst := hh_diff p.fst hp
  have hfderiv : HasFDerivAt h (innerSL ℝ (gradient h p.fst)) p.fst :=
    hd.hasGradientAt.hasFDerivAt
  have hcomp : HasFDerivAt (splitSmooth (F := F) h)
      ((innerSL ℝ (gradient h p.fst)).comp (WithLp.fstL 2 ℝ E F)) p :=
    hfderiv.comp p (WithLp.fstL 2 ℝ E F).hasFDerivAt
  have hdual : (innerSL ℝ (gradient h p.fst)).comp (WithLp.fstL 2 ℝ E F) =
      innerSL ℝ (WithLp.toLp 2 (gradient h p.fst, (0 : F))) := by
    ext v
    simp [WithLp.prod_inner_apply, WithLp.fstL_apply]
  rw [hdual] at hcomp
  exact (hasGradientAt_iff_hasFDerivAt.2 hcomp).gradient

/-- **Optimality-condition equivalence for the splitting reformulation**:
`(WithLp.toLp 2 (x, A x), z)` satisfies the primal–dual optimality conditions `(e-opt-cond)` for
the equality-constrained splitting problem iff `(x, z)` satisfies `(e-opt-cond)` for
`(f, g, D, h, A)`. -/
theorem isOptimalPair_splittingReformulation_iff {f : E → EReal} {g : F → EReal}
    {D : Set E} {h : E → ℝ} (hf_bot : ∀ u, f u ≠ ⊥) (hg : InGamma0 g)
    (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u) (A : E →L[ℝ] F) (x : E) (z : F) :
    IsOptimalPair (splitFun f g) (VariationalAnalysis.charIndicator ({0} : Set F))
        (splitDom D) (splitSmooth h) (splitEqOp A) (WithLp.toLp 2 (x, A x)) z ↔
      IsOptimalPair f g D h A x z := by
  rw [isOptimalPair_iff, isOptimalPair_iff, mem_splitDom_iff, WithLp.toLp_fst]
  refine and_congr_right fun hxD ↦ ?_
  have hxD' : (WithLp.toLp 2 (x, A x)).fst ∈ D := by simpa using hxD
  have hgrad : gradient (splitSmooth (F := F) h) (WithLp.toLp 2 (x, A x)) =
      WithLp.toLp 2 (gradient h x, (0 : F)) := by
    simpa only [WithLp.toLp_fst] using gradient_splitSmooth (F := F) hh_diff hxD'
  have hneg : -(ContinuousLinearMap.adjoint (splitEqOp A) z +
      gradient (splitSmooth (F := F) h) (WithLp.toLp 2 (x, A x))) =
      WithLp.toLp 2 (-(ContinuousLinearMap.adjoint A z + gradient h x), z) := by
    rw [adjoint_splitEqOp, hgrad]
    exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
  rw [hneg, mem_subdifferential_splitFun_iff hf_bot hg.ne_bot x _ (A x) z]
  have hzero_sub : splitEqOp A (WithLp.toLp 2 (x, A x)) ∈ subdifferential (innerₗ F)
      (fenchelConjugate (innerₗ F) (VariationalAnalysis.charIndicator ({0} : Set F))) z := by
    rw [TauCeti.mem_subdifferential_iff, fenchelConjugate_charIndicator_zero]
    refine ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun z' ↦ ?_⟩
    rw [fenchelConjugate_charIndicator_zero, splitEqOp_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    simp
  rw [hg.mem_subdifferential_fenchelConjugate_iff]
  exact ⟨fun ⟨⟨hf_sub, hg_sub⟩, _⟩ ↦ ⟨hf_sub, hg_sub⟩,
    fun ⟨hf_sub, hg_sub⟩ ↦ ⟨⟨hf_sub, hg_sub⟩, hzero_sub⟩⟩

end SplittingTheorems

end Papers.arxiv_2203_00252

end

end
