module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Animesh Biswas, Mikil Foss, Petronela Radu,
   "Nonlocal Mean Curvature with Integrable Kernel", arXiv:2212.01530,
   https://arxiv.org/abs/2212.01530. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.HypersurfaceRigidity.MovingPlaneGeometry
public import PaperLib.Geometry.HypersurfaceRigidity.NonlocalPerimeter
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2212_01530.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Domain Boundary Geometry and Tangential $C^1(\partial\Omega)$ Regularity

Defines bounded $C^1$ domains (`IsC1BoundedOpen`), their canonical outward unit normals
(`HasOutwardUnitNormal`, `outwardNormal`), tangential orthogonal projection (`projTan`),
uniform $C^1$-graph boundaries at radius `r` (`HasUniformC1GraphBoundary`), and tangential
$C^1(\partial\Omega)$ regularity and convergence (`IsC1OnFrontier`, `tangentialGradient`,
`TendstoC1OnFrontier`).

## Main declarations

- `IsC1BoundedOpen`, `IsC1HolderBoundedOpen.isC1BoundedOpen`
- `HasOutwardUnitNormal`, `HasOutwardUnitNormal.unique`, `outwardNormal`,
  `norm_outwardNormal`, `continuousOn_outwardNormal`, `outwardNormal_reflectHyperplane`
- `projTan`, `HasUniformC1GraphBoundary`, `HasUniformC1GraphBoundary.isC1BoundedOpen`,
  `hasUniformC1GraphBoundary_ball`
- `IsC1OnFrontier`, `tangentialGradient`, `TendstoC1OnFrontier`,
  `exists_frontier_curve_with_velocity`, `IsC1OnFrontier.eq_zero_of_const`

## Source correspondence

Formalizes the boundary regularity hypotheses ($C^1$, $C^{1,\beta}$, and the uniform $C^1$-graph
condition on $B_{r+\delta}(x)$ with $\|\nabla f^x\| \le M < 1$) and $C^1(\partial\Omega)$
tangential differentiability used throughout Sections 1–5 and the Appendix of `arXiv:2212.01530`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01530

open Filter HypersurfaceRigidity Metric Set
open scoped ContDiff Gradient Topology

/-! ### 1. Bounded $C^1$ open sets and canonical outward unit normals -/

section C1Domains

variable {n : ℕ}

/-- A nonempty bounded open set `Ω ⊆ ℝⁿ` has $C^1$ boundary if every boundary point admits a
local $C^1$ defining function `φ` negative inside `Ω`, zero on `frontier Ω`, with nonzero
gradient at the boundary point. -/
def IsC1BoundedOpen (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    ∀ x ∈ frontier Ω, ∃ U, IsOpen U ∧ x ∈ U ∧
      ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 1 φ U ∧ (∀ y ∈ U, y ∈ Ω ↔ φ y < 0) ∧
        (∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0) ∧ gradient φ x ≠ 0

theorem isC1BoundedOpen_def (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsC1BoundedOpen n Ω =
      (IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∀ x ∈ frontier Ω, ∃ U, IsOpen U ∧ x ∈ U ∧
          ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
            ContDiffOn ℝ 1 φ U ∧ (∀ y ∈ U, y ∈ Ω ↔ φ y < 0) ∧
            (∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0) ∧ gradient φ x ≠ 0) := by
  rw [IsC1BoundedOpen]

@[simp] theorem isC1BoundedOpen_iff (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsC1BoundedOpen n Ω ↔
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∀ x ∈ frontier Ω, ∃ U, IsOpen U ∧ x ∈ U ∧
          ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
            ContDiffOn ℝ 1 φ U ∧ (∀ y ∈ U, y ∈ Ω ↔ φ y < 0) ∧
            (∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0) ∧ gradient φ x ≠ 0 := Iff.rfl

/-- Every bounded $C^{1,\beta}$ open set is a bounded $C^1$ open set. -/
theorem IsC1HolderBoundedOpen.isC1BoundedOpen {γ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1HolderBoundedOpen n γ Ω) :
    IsC1BoundedOpen n Ω := by
  obtain ⟨hopen, hbdd, hne, hch⟩ := (isC1HolderBoundedOpen_iff n γ Ω).mp hΩ
  refine ⟨hopen, hbdd, hne, fun x hx ↦ ?_⟩
  obtain ⟨U, hU, hxU, φ, hφcd, hφlt, hφeq, hφne, _⟩ := hch x hx
  exact ⟨U, hU, hxU, φ, hφcd, hφlt, hφeq, hφne⟩

/-- `ν` is the outward unit normal to `Ω` at `x` if it is the normalized gradient of a local $C^1$
defining function for `Ω` near `x`. -/
def HasOutwardUnitNormal (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x ν : EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖ν‖ = 1 ∧ ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 1 φ U ∧ (∀ y ∈ U, y ∈ Ω ↔ φ y < 0) ∧
    (∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0) ∧ gradient φ x ≠ 0 ∧
    ν = ‖gradient φ x‖⁻¹ • gradient φ x

theorem hasOutwardUnitNormal_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x ν : EuclideanSpace ℝ (Fin n)) :
    HasOutwardUnitNormal Ω x ν =
      (‖ν‖ = 1 ∧ ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
        IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 1 φ U ∧ (∀ y ∈ U, y ∈ Ω ↔ φ y < 0) ∧
        (∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0) ∧ gradient φ x ≠ 0 ∧
        ν = ‖gradient φ x‖⁻¹ • gradient φ x) := by
  rw [HasOutwardUnitNormal]

private lemma inner_gradient_nonpos_of_mem_open {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {U₁ U₂ : Set (EuclideanSpace ℝ (Fin n))} {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hU₁ : IsOpen U₁) (hx₁ : x ∈ U₁) (hU₂ : IsOpen U₂)
    (hx₂ : x ∈ U₂) (hφ₁ : ContDiffOn ℝ 1 φ₁ U₁) (hφ₂ : ContDiffOn ℝ 1 φ₂ U₂)
    (hΩ₁ : ∀ y ∈ U₁, y ∈ Ω ↔ φ₁ y < 0) (hfr₁ : ∀ y ∈ U₁, y ∈ frontier Ω ↔ φ₁ y = 0)
    (hΩ₂ : ∀ y ∈ U₂, y ∈ Ω ↔ φ₂ y < 0) (hfr₂ : ∀ y ∈ U₂, y ∈ frontier Ω ↔ φ₂ y = 0)
    (hxfr : x ∈ frontier Ω) {v : EuclideanSpace ℝ (Fin n)} (hv : inner ℝ (gradient φ₁ x) v < 0) :
    inner ℝ (gradient φ₂ x) v ≤ 0 := by
  have hφ₁x : φ₁ x = 0 := (hfr₁ x hx₁).mp hxfr
  have hφ₂x : φ₂ x = 0 := (hfr₂ x hx₂).mp hxfr
  have hd₁ : HasDerivAt (fun t : ℝ ↦ φ₁ (x + t • v)) (inner ℝ (gradient φ₁ x) v) 0 := by
    have hf : HasFDerivAt φ₁ (InnerProductSpace.toDual ℝ _ (gradient φ₁ x)) (x + (0 : ℝ) • v) := by
      simp only [zero_smul, add_zero]
      exact hasGradientAt_iff_hasFDerivAt.mp
        ((hφ₁.differentiableOn one_ne_zero x hx₁).differentiableAt
          (hU₁.mem_nhds hx₁)).hasGradientAt
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hf.comp_hasDerivAt 0 hline
  have hd₂ : HasDerivAt (fun t : ℝ ↦ φ₂ (x + t • v)) (inner ℝ (gradient φ₂ x) v) 0 := by
    have hf : HasFDerivAt φ₂ (InnerProductSpace.toDual ℝ _ (gradient φ₂ x)) (x + (0 : ℝ) • v) := by
      simp only [zero_smul, add_zero]
      exact hasGradientAt_iff_hasFDerivAt.mp
        ((hφ₂.differentiableOn one_ne_zero x hx₂).differentiableAt
          (hU₂.mem_nhds hx₂)).hasGradientAt
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hf.comp_hasDerivAt 0 hline
  have hIoi_sub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun t ht ↦ ne_of_gt ht
  have hslope₁ : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ₁ (x + t • v) - φ₁ x)) (𝓝[>] 0)
      (𝓝 (inner ℝ (gradient φ₁ x) v)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hd₁).mono_left (nhdsWithin_mono 0 hIoi_sub)
    simpa [smul_eq_mul] using h
  have hslope₂ : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ₂ (x + t • v) - φ₂ x)) (𝓝[>] 0)
      (𝓝 (inner ℝ (gradient φ₂ x) v)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hd₂).mono_left (nhdsWithin_mono 0 hIoi_sub)
    simpa [smul_eq_mul] using h
  have hcont : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmemU : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • v ∈ U₁ ∩ U₂ := by
    have hmem0 : x + (0 : ℝ) • v ∈ U₁ ∩ U₂ := by simpa using And.intro hx₁ hx₂
    exact nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds ((hU₁.inter hU₂).mem_nhds hmem0))
  have hneg₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (φ₁ (x + t • v) - φ₁ x) < 0 :=
    hslope₁.eventually (gt_mem_nhds hv)
  have hnonpos₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (φ₂ (x + t • v) - φ₂ x) ≤ 0 := by
    filter_upwards [hmemU, hneg₁, self_mem_nhdsWithin] with t htU ht1 htpos
    have hφ₁lt : φ₁ (x + t • v) < 0 := by
      rw [hφ₁x, sub_zero] at ht1
      have hinv : 0 < t⁻¹ := inv_pos.mpr htpos
      nlinarith
    have hmemΩ : x + t • v ∈ Ω := (hΩ₁ _ htU.1).mpr hφ₁lt
    have hφ₂lt : φ₂ (x + t • v) < 0 := (hΩ₂ _ htU.2).mp hmemΩ
    rw [hφ₂x, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt htpos)) (le_of_lt hφ₂lt)
  exact le_of_tendsto hslope₂ hnonpos₂

/-- Uniqueness of the outward unit normal at any boundary point. -/
theorem HasOutwardUnitNormal.unique {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x ν₁ ν₂ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω)
    (h₁ : HasOutwardUnitNormal Ω x ν₁) (h₂ : HasOutwardUnitNormal Ω x ν₂) : ν₁ = ν₂ := by
  obtain ⟨_, U₁, φ₁, hU₁, hx₁, hφ₁, hΩ₁, hfr₁, hne₁, rfl⟩ := h₁
  obtain ⟨_, U₂, φ₂, hU₂, hx₂, hφ₂, hΩ₂, hfr₂, hne₂, rfl⟩ := h₂
  set g₁ := gradient φ₁ x
  set g₂ := gradient φ₂ x
  have himp : ∀ v, inner ℝ g₁ v ≤ 0 → inner ℝ g₂ v ≤ 0 := by
    intro v hv
    have hlim : Tendsto (fun k : ℕ ↦ inner ℝ g₂ (v - ((k + 1 : ℝ)⁻¹) • g₁)) atTop
        (𝓝 (inner ℝ g₂ v)) := by
      have hzero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hzero' : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
        simpa [one_div] using hzero
      have hv_lim : Tendsto (fun k : ℕ ↦ v - ((k + 1 : ℝ)⁻¹) • g₁) atTop (𝓝 v) := by
        simpa using tendsto_const_nhds.sub (hzero'.smul_const g₁)
      exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp hv_lim
    refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    refine inner_gradient_nonpos_of_mem_open hU₁ hx₁ hU₂ hx₂ hφ₁ hφ₂ hΩ₁ hfr₁ hΩ₂ hfr₂ hx ?_
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hpos : 0 < ((k + 1 : ℝ)⁻¹) * ‖g₁‖ ^ 2 := by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hg : 0 < ‖g₁‖ := norm_pos_iff.mpr hne₁
      positivity
    linarith
  set w := g₂ - (inner ℝ g₂ g₁ / ‖g₁‖ ^ 2) • g₁
  have hw_orth : inner ℝ g₁ w = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
    have hg1 : ‖g₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne₁)
    field_simp [hg1]
    ring
  have hw_le : inner ℝ g₂ w ≤ 0 := himp w hw_orth.le
  have hw_ge : inner ℝ g₂ (-w) ≤ 0 := himp (-w) (by rw [inner_neg_right, hw_orth, neg_zero])
  have hw_eq0 : inner ℝ g₂ w = 0 := by rw [inner_neg_right] at hw_ge; linarith
  have hw_norm0 : ‖w‖ ^ 2 = 0 := by
    have h1 : inner ℝ w w = inner ℝ g₂ w - (inner ℝ g₂ g₁ / ‖g₁‖ ^ 2) * inner ℝ g₁ w := by
      simp only [w, inner_sub_left, real_inner_smul_left]
    rw [← real_inner_self_eq_norm_sq, h1, hw_eq0, hw_orth, mul_zero, sub_zero]
  have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hw_norm0)
  have hg2_eq : g₂ = (inner ℝ g₂ g₁ / ‖g₁‖ ^ 2) • g₁ := sub_eq_zero.mp hw0
  have hc_nonneg : 0 ≤ inner ℝ g₂ g₁ / ‖g₁‖ ^ 2 := by
    have hneg : inner ℝ g₂ (-g₁) ≤ 0 := himp (-g₁) (by
      rw [inner_neg_right, real_inner_self_eq_norm_sq]; nlinarith [norm_nonneg g₁])
    rw [inner_neg_right] at hneg
    exact div_nonneg (by linarith) (sq_nonneg _)
  have hc_pos : 0 < inner ℝ g₂ g₁ / ‖g₁‖ ^ 2 := by
    refine lt_of_le_of_ne hc_nonneg (fun h0 ↦ hne₂ ?_)
    rw [hg2_eq, ← h0, zero_smul]
  rw [hg2_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, mul_inv, smul_smul,
    mul_comm _ ‖g₁‖⁻¹, mul_assoc, inv_mul_cancel₀ hc_pos.ne', mul_one]

/-- The canonical outward unit normal vector `outwardNormal Ω x` of a set `Ω ⊆ ℝⁿ` at `x`
(equals `0` when no local $C^1$ defining function exists at `x`). -/
def outwardNormal (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  by classical exact
    if h : ∃ ν, HasOutwardUnitNormal Ω x ν then h.choose else 0

/-- At every boundary point of a bounded $C^1$ open set, `outwardNormal Ω x` satisfies
`HasOutwardUnitNormal`. -/
theorem hasOutwardUnitNormal_outwardNormal {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    HasOutwardUnitNormal Ω x (outwardNormal Ω x) := by
  classical
  have hex : ∃ ν, HasOutwardUnitNormal Ω x ν := by
    obtain ⟨U, hU, hxU, φ, hφcd, hφlt, hφeq, hφne⟩ := hΩ.2.2.2 x hx
    refine ⟨‖gradient φ x‖⁻¹ • gradient φ x, ?_, U, φ, hU, hxU, hφcd, hφlt, hφeq, hφne, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hφne)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hφne)]
  simp only [outwardNormal, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- The outward unit normal at any boundary point of a bounded $C^1$ open set has unit norm. -/
theorem norm_outwardNormal {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1BoundedOpen n Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) : ‖outwardNormal Ω x‖ = 1 :=
  (hasOutwardUnitNormal_outwardNormal hΩ hx).1

/-- Any local $C^1$ defining function at `x ∈ frontier Ω` determines `outwardNormal Ω x`. -/
theorem outwardNormal_eq_of_defining_fn {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω)
    {U : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hφcd : ContDiffOn ℝ 1 φ U)
    (hφlt : ∀ y ∈ U, y ∈ Ω ↔ φ y < 0) (hφeq : ∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0)
    (hφne : gradient φ x ≠ 0) :
    outwardNormal Ω x = ‖gradient φ x‖⁻¹ • gradient φ x := by
  classical
  have hν : HasOutwardUnitNormal Ω x (‖gradient φ x‖⁻¹ • gradient φ x) := by
    refine ⟨?_, U, φ, hU, hxU, hφcd, hφlt, hφeq, hφne, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hφne)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hφne)]
  have hex : ∃ ν, HasOutwardUnitNormal Ω x ν := ⟨_, hν⟩
  have hspec : HasOutwardUnitNormal Ω x (outwardNormal Ω x) := by
    simp only [outwardNormal, hex, ↓reduceDIte]; exact hex.choose_spec
  exact hspec.unique hx hν

/-- The outward unit normal is continuous on `frontier Ω` for any bounded $C^1$ open set. -/
theorem continuousOn_outwardNormal {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) : ContinuousOn (outwardNormal Ω) (frontier Ω) := by
  intro x hx
  obtain ⟨U, hU, hxU, φ, hφcd, hφlt, hφeq, hφne⟩ := hΩ.2.2.2 x hx
  have hgrad_cont : ContinuousOn (gradient φ) U := by
    have hfd : ContinuousOn (fderiv ℝ φ) U := by
      have h1 := hφcd.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl
      refine h1.congr fun y hy ↦ (fderivWithin_of_isOpen hU hy).symm
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      hfd
  have hV_open : IsOpen (U ∩ {y | gradient φ y ≠ 0}) :=
    hgrad_cont.isOpen_inter_preimage hU isOpen_ne
  have hxV : x ∈ U ∩ {y | gradient φ y ≠ 0} := ⟨hxU, hφne⟩
  have hnorm_cont : ContinuousOn (fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y)
      (U ∩ {y | gradient φ y ≠ 0}) := by
    have hg : ContinuousOn (gradient φ) (U ∩ {y | gradient φ y ≠ 0}) :=
      hgrad_cont.mono inter_subset_left
    exact (hg.norm.inv₀ fun y hy ↦ norm_ne_zero_iff.mpr hy.2).smul hg
  have hcongr : EqOn (outwardNormal Ω) (fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y)
      (frontier Ω ∩ (U ∩ {y | gradient φ y ≠ 0})) := fun y ⟨hyfr, hyU, hyne⟩ ↦
    outwardNormal_eq_of_defining_fn hyfr hU hyU hφcd hφlt hφeq hyne
  exact ((hnorm_cont.mono inter_subset_right).congr hcongr x ⟨hx, hxV⟩).mono_left
    (nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr ⟨_, hV_open, hxV, fun _ ⟨hyV, hyfr⟩ ↦ ⟨hyfr, hyV⟩⟩))

private lemma gradient_comp_reflectHyperplane {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (l : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hU : IsOpen U) (hx₀U : x₀ ∈ U) (hφcd : ContDiffOn ℝ 1 φ U) :
    gradient (fun y ↦ φ (reflectHyperplane e l y)) (reflectHyperplane e l x₀) =
      reflectLinear e (gradient φ x₀) := by
  set R := reflectHyperplane e l
  have hinv : ∀ y, R (R y) = y := reflectHyperplane_involutive he l
  let Rlin := reflectLinearEquiv e he
  have hR_aff : R = fun y ↦ Rlin y + (2 * l) • e := by
    ext y
    simp only [R, Rlin, reflectLinearEquiv_apply, reflectHyperplane_def, reflectLinear_def,
      mul_sub, sub_smul]
    abel_nf
  have hfdR : HasFDerivAt R Rlin.toContinuousLinearMap (R x₀) := by
    rw [hR_aff]
    simpa using Rlin.toContinuousLinearMap.hasFDerivAt.add_const ((2 * l) • e)
  have hfdφ : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x₀)) (R (R x₀)) := by
    rw [hinv x₀]
    exact hasGradientAt_iff_hasFDerivAt.mp
      ((hφcd.differentiableOn one_ne_zero x₀ hx₀U).differentiableAt
        (hU.mem_nhds hx₀U)).hasGradientAt
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := hfdφ.comp (R x₀) hfdR
  have hclm : (InnerProductSpace.toDual ℝ _ (gradient φ x₀)).comp Rlin.toContinuousLinearMap =
      InnerProductSpace.toDual ℝ _ (reflectLinear e (gradient φ x₀)) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    have hadj : inner ℝ (Rlin (gradient φ x₀)) v = inner ℝ (gradient φ x₀) (Rlin v) := by
      have h := Rlin.inner_map_map (Rlin (gradient φ x₀)) v
      have h2 : Rlin (Rlin (gradient φ x₀)) = gradient φ x₀ := by
        simp [Rlin, reflectLinear_reflectLinear he]
      simpa [h2] using h.symm
    simpa [Rlin] using hadj.symm
  rwa [hclm] at hcomp

/-- Hyperplane reflection preserves `IsC1BoundedOpen`. -/
theorem isC1BoundedOpen_reflectHyperplane {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (l : ℝ) :
    IsC1BoundedOpen n (reflectHyperplane e l '' Ω) := by
  set R := reflectHyperplane e l
  let hEq := reflectHyperplaneIsometryEquiv e he l
  have hEq_fun : (hEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = R :=
    funext (reflectHyperplaneIsometryEquiv_apply he l)
  have hinv : ∀ y, R (R y) = y := reflectHyperplane_involutive he l
  have hfr : frontier (R '' Ω) = R '' frontier Ω := by
    have h := (hEq.toHomeomorph.image_frontier Ω).symm
    simpa [hEq_fun] using h
  have hbddR : Bornology.IsBounded (R '' Ω) := by
    have h := hEq.isometry.lipschitzWith.isBounded_image hΩ.2.1
    simpa [hEq_fun] using h
  refine ⟨isOpen_reflectHyperplane_image he l hΩ.1, hbddR, hΩ.2.2.1.image R, fun x hx ↦ ?_⟩
  rw [hfr] at hx
  rcases hx with ⟨x₀, hx₀, rfl⟩
  obtain ⟨U, hU, hx₀U, φ, hφcd, hφlt, hφeq, hφne⟩ := hΩ.2.2.2 x₀ hx₀
  let Rlin := reflectLinearEquiv e he
  have hR_aff : R = fun y ↦ Rlin y + (2 * l) • e := by
    ext y
    simp only [R, Rlin, reflectLinearEquiv_apply, reflectHyperplane_def, reflectLinear_def,
      mul_sub, sub_smul]
    abel_nf
  have hR_cd : ContDiff ℝ 1 R := by
    rw [hR_aff]; exact Rlin.toContinuousLinearEquiv.contDiff.add contDiff_const
  have hRinj : Function.Injective R := (reflectHyperplane_involutive he l).injective
  refine ⟨R '' U, isOpen_reflectHyperplane_image he l hU, ⟨x₀, hx₀U, rfl⟩,
    fun y ↦ φ (R y), ?_, ?_, ?_, ?_⟩
  · exact hφcd.comp hR_cd.contDiffOn (by rintro _ ⟨y, hy, rfl⟩; rwa [hinv y])
  · rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [hinv y]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ (hφlt y hy).mp (hRinj hzy ▸ hz),
      fun hlt ↦ ⟨y, (hφlt y hy).mpr hlt, rfl⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [hfr, hinv y]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ (hφeq y hy).mp (hRinj hzy ▸ hz),
      fun heq ↦ ⟨y, (hφeq y hy).mpr heq, rfl⟩⟩
  · rw [gradient_comp_reflectHyperplane he l hU hx₀U hφcd]
    intro h0
    apply hφne
    simpa [reflectLinear_reflectLinear he, reflectLinear_zero] using congrArg (reflectLinear e) h0

/-- The outward unit normal transforms covariantly under hyperplane reflection:
$\nu_{R(\Omega)}(R(x)) = R_0(\nu_\Omega(x))$. -/
theorem outwardNormal_reflectHyperplane {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (l : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    outwardNormal (reflectHyperplane e l '' Ω) (reflectHyperplane e l x) =
      reflectLinear e (outwardNormal Ω x) := by
  set R := reflectHyperplane e l
  let hEq := reflectHyperplaneIsometryEquiv e he l
  have hEq_fun : (hEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = R :=
    funext (reflectHyperplaneIsometryEquiv_apply he l)
  have hinv : ∀ y, R (R y) = y := reflectHyperplane_involutive he l
  have hRinj : Function.Injective R := (reflectHyperplane_involutive he l).injective
  have hfr : frontier (R '' Ω) = R '' frontier Ω := by
    have h := (hEq.toHomeomorph.image_frontier Ω).symm
    simpa [hEq_fun] using h
  obtain ⟨U, hU, hxU, φ, hφcd, hφlt, hφeq, hφne⟩ := hΩ.2.2.2 x hx
  let Rlin := reflectLinearEquiv e he
  have hR_aff : R = fun y ↦ Rlin y + (2 * l) • e := by
    ext y
    simp only [R, Rlin, reflectLinearEquiv_apply, reflectHyperplane_def, reflectLinear_def,
      mul_sub, sub_smul]
    abel_nf
  have hR_cd : ContDiff ℝ 1 R := by
    rw [hR_aff]; exact Rlin.toContinuousLinearEquiv.contDiff.add contDiff_const
  have hgrad : gradient (fun y ↦ φ (R y)) (R x) = reflectLinear e (gradient φ x) :=
    gradient_comp_reflectHyperplane he l hU hxU hφcd
  have hneR : gradient (fun y ↦ φ (R y)) (R x) ≠ 0 := by
    rw [hgrad]; intro h0; apply hφne
    simpa [reflectLinear_reflectLinear he, reflectLinear_zero] using congrArg (reflectLinear e) h0
  have hφR_cd : ContDiffOn ℝ 1 (fun y ↦ φ (R y)) (R '' U) :=
    hφcd.comp hR_cd.contDiffOn (by rintro _ ⟨y, hy, rfl⟩; rwa [hinv y])
  have hφR_lt : ∀ y ∈ R '' U, y ∈ R '' Ω ↔ (fun z ↦ φ (R z)) y < 0 := by
    rintro _ ⟨y, hy, rfl⟩
    change R y ∈ R '' Ω ↔ φ (R (R y)) < 0
    rw [hinv y]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ (hφlt y hy).mp (hRinj hzy ▸ hz),
      fun hlt ↦ ⟨y, (hφlt y hy).mpr hlt, rfl⟩⟩
  have hφR_eq : ∀ y ∈ R '' U, y ∈ frontier (R '' Ω) ↔ (fun z ↦ φ (R z)) y = 0 := by
    rintro _ ⟨y, hy, rfl⟩
    change R y ∈ frontier (R '' Ω) ↔ φ (R (R y)) = 0
    rw [hfr, hinv y]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ (hφeq y hy).mp (hRinj hzy ▸ hz),
      fun heq ↦ ⟨y, (hφeq y hy).mpr heq, rfl⟩⟩
  rw [outwardNormal_eq_of_defining_fn (hfr ▸ ⟨x, hx, rfl⟩)
    (isOpen_reflectHyperplane_image he l hU) ⟨x, hxU, rfl⟩ hφR_cd hφR_lt hφR_eq hneR,
    outwardNormal_eq_of_defining_fn hx hU hxU hφcd hφlt hφeq hφne,
    hgrad, norm_reflectLinear he, reflectLinear_smul]

end C1Domains

/-! ### 2. Tangential projection and uniform $C^1$-graph boundaries -/

section UniformC1Graph

variable {n : ℕ}

/-- Orthogonal projection of a displacement `w` onto the hyperplane orthogonal to a unit vector
`ν`. -/
def projTan (ν w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  w - (inner ℝ w ν) • ν

theorem projTan_def (ν w : EuclideanSpace ℝ (Fin n)) :
    projTan ν w = w - (inner ℝ w ν) • ν := by
  rw [projTan]

@[simp] theorem projTan_zero (ν : EuclideanSpace ℝ (Fin n)) : projTan ν 0 = 0 := by
  simp [projTan]

@[simp] theorem inner_projTan_self {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    (w : EuclideanSpace ℝ (Fin n)) : inner ℝ (projTan ν w) ν = 0 := by
  have hν2 : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  rw [projTan_def, inner_sub_left, real_inner_smul_left, hν2, mul_one, sub_self]

theorem norm_sq_eq_norm_projTan_sq_add {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    (w : EuclideanSpace ℝ (Fin n)) :
    ‖w‖ ^ 2 = ‖projTan ν w‖ ^ 2 + (inner ℝ w ν) ^ 2 := by
  have hdecomp : w = projTan ν w + (inner ℝ w ν) • ν := by simp [projTan]
  conv_lhs => rw [hdecomp]
  rw [norm_add_sq_real, real_inner_smul_right, inner_projTan_self hν, mul_zero,
    norm_smul, Real.norm_eq_abs, hν, mul_one, sq_abs]
  ring

theorem norm_projTan_le {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    (w : EuclideanSpace ℝ (Fin n)) : ‖projTan ν w‖ ≤ ‖w‖ := by
  nlinarith [norm_sq_eq_norm_projTan_sq_add hν w, sq_nonneg (inner ℝ w ν),
    norm_nonneg (projTan ν w), norm_nonneg w]

theorem projTan_eq_self_of_inner_zero {ν w : EuclideanSpace ℝ (Fin n)} (hw : inner ℝ w ν = 0) :
    projTan ν w = w := by
  simp [projTan, hw]

theorem projTan_projTan {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    (w : EuclideanSpace ℝ (Fin n)) : projTan ν (projTan ν w) = projTan ν w := by
  rw [projTan_def, inner_projTan_self hν, zero_smul, sub_zero]

/-- Uniform $C^1$-graph boundary condition at radius `r` (preceding Theorem `thm:c2beta_bdd_3`
and used in Lemmas `lem:C1differentiability`, `lem:C1differentiability_2`,
`lem:Figalli 2.1 with jump` and Theorems `thm:c2beta_bdd_3`, `thm:thm:c2beta_bdd_4`). -/
def HasUniformC1GraphBoundary (Ω : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    ∃ δ > 0, ∃ M : ℝ, 0 ≤ M ∧ M < 1 ∧
      ∀ x ∈ frontier Ω, ∃ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 ∧
        ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiffOn ℝ 1 f (Metric.ball 0 (r + δ)) ∧
          f 0 = 0 ∧ gradient f 0 = 0 ∧
          (∀ w, f (projTan ν w) = f w) ∧
          (∀ w ∈ Metric.ball 0 (r + δ), ‖gradient f w‖ ≤ M) ∧
          (∀ y ∈ Metric.ball x (r + δ), y ∈ Ω ↔ inner ℝ (y - x) ν < f (y - x)) ∧
          (∀ y ∈ Metric.ball x (r + δ), y ∈ frontier Ω ↔ inner ℝ (y - x) ν = f (y - x))

theorem hasUniformC1GraphBoundary_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    HasUniformC1GraphBoundary Ω r =
      (IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∃ δ > 0, ∃ M : ℝ, 0 ≤ M ∧ M < 1 ∧
          ∀ x ∈ frontier Ω, ∃ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 ∧
            ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
              ContDiffOn ℝ 1 f (Metric.ball 0 (r + δ)) ∧
              f 0 = 0 ∧ gradient f 0 = 0 ∧
              (∀ w, f (projTan ν w) = f w) ∧
              (∀ w ∈ Metric.ball 0 (r + δ), ‖gradient f w‖ ≤ M) ∧
              (∀ y ∈ Metric.ball x (r + δ), y ∈ Ω ↔ inner ℝ (y - x) ν < f (y - x)) ∧
              (∀ y ∈ Metric.ball x (r + δ), y ∈ frontier Ω ↔ inner ℝ (y - x) ν = f (y - x))) := by
  rw [HasUniformC1GraphBoundary]

/-- Every set satisfying `HasUniformC1GraphBoundary Ω r` (`r > 0`) is a bounded $C^1$ open set. -/
theorem HasUniformC1GraphBoundary.isC1BoundedOpen {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℝ} (hr : 0 < r) (hΩ : HasUniformC1GraphBoundary Ω r) : IsC1BoundedOpen n Ω := by
  obtain ⟨hopen, hbdd, hne, δ, hδ, M, _, _, hgraph⟩ := hΩ
  refine ⟨hopen, hbdd, hne, fun x hx ↦ ?_⟩
  obtain ⟨ν, hν, f, hfcd, _, hfgrad0, _, _, hlt, heq⟩ := hgraph x hx
  have hpos : 0 < r + δ := by linarith
  refine ⟨Metric.ball x (r + δ), Metric.isOpen_ball, Metric.mem_ball_self hpos,
    fun y ↦ inner ℝ (y - x) ν - f (y - x), ?_, ?_, ?_, ?_⟩
  · have hlin : ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ inner ℝ (y - x) ν)
        (Metric.ball x (r + δ)) :=
      ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const).contDiffOn
    have hcomp : ContDiffOn ℝ 1 (fun y ↦ f (y - x)) (Metric.ball x (r + δ)) :=
      hfcd.comp (contDiff_id.sub contDiff_const).contDiffOn fun y hy ↦ by
        simpa [Metric.mem_ball, dist_eq_norm] using hy
    exact hlin.sub hcomp
  · intro y hy; rw [sub_lt_zero]; exact hlt y hy
  · intro y hy; rw [sub_eq_zero]; exact heq y hy
  · have hfd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ inner ℝ (y - x) ν)
        (InnerProductSpace.toDual ℝ _ ν) x := by
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ innerSL ℝ ν (y - x))
          ((innerSL ℝ ν).comp (ContinuousLinearMap.id ℝ _)) x :=
        (innerSL ℝ ν).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
      have heq_f : (fun y : EuclideanSpace ℝ (Fin n) ↦ innerSL ℝ ν (y - x)) =
          fun y ↦ inner ℝ (y - x) ν := by
        ext y; simp [real_inner_comm]
      have heq_d : (innerSL ℝ ν).comp (ContinuousLinearMap.id ℝ _) =
          InnerProductSpace.toDual ℝ _ ν := by
        ext v; simp
      rwa [heq_f, heq_d] at h1
    have hfd2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ f (y - x))
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x := by
      have hf0 : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (x - x) := by
        rw [sub_self]
        have hg :=
          ((hfcd.differentiableOn one_ne_zero 0 (Metric.mem_ball_self hpos)).differentiableAt
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hpos))).hasGradientAt
        rw [hfgrad0, hasGradientAt_iff_hasFDerivAt, map_zero] at hg
        exact hg
      have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
        (hasFDerivAt_id x).sub_const x
      simpa only [Function.comp_def, ContinuousLinearMap.zero_comp] using
        hf0.comp (f := fun y ↦ y - x) x hsub
    have hgrad : gradient (fun y ↦ inner ℝ (y - x) ν - f (y - x)) x = ν := by
      apply HasGradientAt.gradient
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa only [sub_zero] using hfd1.fun_sub hfd2
    rw [hgrad]
    exact norm_ne_zero_iff.mp (by rw [hν]; exact one_ne_zero)

/-- Non-vacuity witness: any open Euclidean ball of radius `R ≥ 3 * r` (`r > 0`) satisfies
`HasUniformC1GraphBoundary (Metric.ball c R) r`. -/
theorem hasUniformC1GraphBoundary_ball (c : EuclideanSpace ℝ (Fin n)) {r R : ℝ}
    (hr : 0 < r) (hR : 3 * r ≤ R) :
    HasUniformC1GraphBoundary (Metric.ball c R) r := by
  have hRpos : 0 < R := by linarith
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, Metric.nonempty_ball.mpr hRpos,
    r / 2, by linarith, 3 / 4, by norm_num, by norm_num, fun x hx ↦ ?_⟩
  have hfr : frontier (Metric.ball c R) = Metric.sphere c R := frontier_ball c hRpos.ne'
  rw [hfr, Metric.mem_sphere, dist_eq_norm] at hx
  set ν := R⁻¹ • (x - c)
  have hν : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRpos), hx,
      inv_mul_cancel₀ hRpos.ne']
  set f : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun w ↦ Real.sqrt (R ^ 2 - ‖projTan ν w‖ ^ 2) - R
  have hpos_rad : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r + r / 2),
      0 < R ^ 2 - ‖projTan ν w‖ ^ 2 := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hle : ‖projTan ν w‖ ≤ ‖w‖ := norm_projTan_le hν w
    nlinarith [norm_nonneg (projTan ν w)]
  let Pclm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.id ℝ _ - (innerSL ℝ ν).smulRight ν
  have hP_eq : (Pclm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = projTan ν := by
    ext w
    simp [Pclm, projTan_def, real_inner_comm]
  have hproj_cd : ContDiff ℝ 1 (projTan ν) := by
    rw [← hP_eq]; exact Pclm.contDiff
  have hf_grad : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r + r / 2),
      HasGradientAt f (-(Real.sqrt (R ^ 2 - ‖projTan ν w‖ ^ 2))⁻¹ • projTan ν w) w := by
    intro w hw
    have hp := hpos_rad w hw
    have hPfd : HasFDerivAt (projTan ν) Pclm w := by
      rw [← hP_eq]; exact Pclm.hasFDerivAt
    have hnsq : HasFDerivAt (fun u ↦ ‖projTan ν u‖ ^ 2)
        ((2 : ℝ) • InnerProductSpace.toDual ℝ _ (projTan ν w)) w := by
      have h1 : HasFDerivAt (fun u ↦ ‖projTan ν u‖ ^ 2)
          (((2 : ℕ) • (innerSL ℝ (projTan ν w)).comp
            (ContinuousLinearMap.id ℝ _)).comp Pclm) w := by
        simpa only [Function.comp_def, id_eq] using
          ((hasFDerivAt_id (projTan ν w)).norm_sq).comp w hPfd
      have hclm : ((2 : ℕ) • (innerSL ℝ (projTan ν w)).comp (ContinuousLinearMap.id ℝ _)).comp
          Pclm = (2 : ℝ) • InnerProductSpace.toDual ℝ _ (projTan ν w) := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
          innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, nsmul_eq_mul,
          Nat.cast_ofNat]
        have hPv : Pclm v = projTan ν v := congrFun hP_eq v
        rw [hPv]
        simp only [projTan_def, inner_sub_left, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq, hν, one_pow]
        ring
      rwa [hclm] at h1
    have hsq : HasFDerivAt (fun u ↦ R ^ 2 - ‖projTan ν u‖ ^ 2)
        ((-2 : ℝ) • InnerProductSpace.toDual ℝ _ (projTan ν w)) w := by
      have h1 := (hasFDerivAt_const (R ^ 2) w).sub hnsq
      have hclm : (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) -
          (2 : ℝ) • InnerProductSpace.toDual ℝ _ (projTan ν w) =
          (-2 : ℝ) • InnerProductSpace.toDual ℝ _ (projTan ν w) := by
        ext v; simp
      rwa [hclm] at h1
    have hrt : HasFDerivAt (fun u ↦ Real.sqrt (R ^ 2 - ‖projTan ν u‖ ^ 2))
        ((1 / (2 * Real.sqrt (R ^ 2 - ‖projTan ν w‖ ^ 2))) •
          ((-2 : ℝ) • InnerProductSpace.toDual ℝ _ (projTan ν w))) w :=
      (Real.hasDerivAt_sqrt hp.ne').comp_hasFDerivAt w hsq
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsub := hrt.sub_const R
    have hclm :
        (1 / (2 * Real.sqrt (R ^ 2 - ‖projTan ν w‖ ^ 2))) •
          ((-2 : ℝ) • InnerProductSpace.toDual ℝ _ (projTan ν w)) =
        InnerProductSpace.toDual ℝ _
          (-(Real.sqrt (R ^ 2 - ‖projTan ν w‖ ^ 2))⁻¹ • projTan ν w) := by
      ext v
      have hsne : Real.sqrt (R ^ 2 - ‖projTan ν w‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
        real_inner_smul_left]
      field_simp [hsne]
    rwa [hclm] at hsub
  have hsq_decomp : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖y - c‖ ^ 2 = ‖projTan ν (y - x)‖ ^ 2 + (R + inner ℝ (y - x) ν) ^ 2 := fun y ↦ by
    have hxc : x - c = R • ν := by
      simp [ν, smul_smul, mul_inv_cancel₀ hRpos.ne']
    have hdecomp : y - c = projTan ν (y - x) + (R + inner ℝ (y - x) ν) • ν := by
      calc y - c = (y - x) + (x - c) := by abel
        _ = (projTan ν (y - x) + (inner ℝ (y - x) ν) • ν) + R • ν := by simp [projTan, hxc]
        _ = projTan ν (y - x) + (R + inner ℝ (y - x) ν) • ν := by module
    rw [hdecomp, norm_add_sq_real, real_inner_smul_right, inner_projTan_self hν, mul_zero,
      norm_smul, Real.norm_eq_abs, hν, mul_one, sq_abs]
    ring
  refine ⟨ν, hν, f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hinner : ContDiffOn ℝ 1 (fun w ↦ R ^ 2 - ‖projTan ν w‖ ^ 2)
        (Metric.ball 0 (r + r / 2)) :=
      (contDiff_const.sub (hproj_cd.norm_sq ℝ)).contDiffOn
    exact (ContDiffOn.sqrt hinner fun w hw ↦ (hpos_rad w hw).ne').sub contDiffOn_const
  · simp [f, Real.sqrt_sq hRpos.le]
  · have h0 := hf_grad 0 (Metric.mem_ball_self (by linarith))
    simpa [projTan_zero] using h0.gradient
  · intro w
    simp only [f, projTan_projTan hν]
  · intro w hw
    have hrad_w : 0 < R ^ 2 - ‖projTan ν w‖ ^ 2 := hpos_rad w hw
    rw [(hf_grad w hw).gradient, norm_smul, norm_neg, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hrad_w))]
    have hw_lt : ‖w‖ < r + r / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hpt : ‖projTan ν w‖ ≤ r + r / 2 := (norm_projTan_le hν w).trans hw_lt.le
    have hrt_lb : 2 * r ≤ Real.sqrt (R ^ 2 - ‖projTan ν w‖ ^ 2) := by
      have h4 : (2 * r) ^ 2 ≤ R ^ 2 - ‖projTan ν w‖ ^ 2 := by
        have h1 : ‖projTan ν w‖ ^ 2 ≤ (3 * r / 2) ^ 2 := by
          have h3 : r + r / 2 = 3 * r / 2 := by ring
          rw [← h3]; nlinarith [norm_nonneg (projTan ν w)]
        nlinarith
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * r)]
      exact Real.sqrt_le_sqrt h4
    have hrt_pos : 0 < Real.sqrt (R ^ 2 - ‖projTan ν w‖ ^ 2) := Real.sqrt_pos.mpr hrad_w
    rw [inv_mul_le_iff₀ hrt_pos]
    linarith
  · intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have hsq := hsq_decomp y
    have hRadd_pos : 0 < R + inner ℝ (y - x) ν := by
      have h1 : |inner ℝ (y - x) ν| ≤ ‖y - x‖ := by
        simpa [hν] using abs_real_inner_le_norm (y - x) ν
      linarith [neg_abs_le (inner ℝ (y - x) ν)]
    have hrad_y : 0 < R ^ 2 - ‖projTan ν (y - x)‖ ^ 2 :=
      hpos_rad (y - x) (by simpa [Metric.mem_ball, dist_zero_right] using hy)
    have hsq_rt : Real.sqrt (R ^ 2 - ‖projTan ν (y - x)‖ ^ 2) ^ 2 =
        R ^ 2 - ‖projTan ν (y - x)‖ ^ 2 := Real.sq_sqrt hrad_y.le
    simp only [f]
    constructor
    · intro hlt
      have h1 : (R + inner ℝ (y - x) ν) ^ 2 < Real.sqrt (R ^ 2 - ‖projTan ν (y - x)‖ ^ 2) ^ 2 := by
        nlinarith [norm_nonneg (y - c)]
      have h2 : R + inner ℝ (y - x) ν < Real.sqrt (R ^ 2 - ‖projTan ν (y - x)‖ ^ 2) := by
        nlinarith [Real.sqrt_nonneg (R ^ 2 - ‖projTan ν (y - x)‖ ^ 2)]
      linarith
    · intro hlt
      have h1 : R + inner ℝ (y - x) ν < Real.sqrt (R ^ 2 - ‖projTan ν (y - x)‖ ^ 2) := by linarith
      nlinarith [norm_nonneg (y - c)]
  · intro y hy
    rw [hfr, Metric.mem_sphere, dist_eq_norm]
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hsq := hsq_decomp y
    have hRadd_pos : 0 < R + inner ℝ (y - x) ν := by
      have h1 : |inner ℝ (y - x) ν| ≤ ‖y - x‖ := by
        simpa [hν] using abs_real_inner_le_norm (y - x) ν
      linarith [neg_abs_le (inner ℝ (y - x) ν)]
    have hrad_y : 0 < R ^ 2 - ‖projTan ν (y - x)‖ ^ 2 :=
      hpos_rad (y - x) (by simpa [Metric.mem_ball, dist_zero_right] using hy)
    have hsq_rt : Real.sqrt (R ^ 2 - ‖projTan ν (y - x)‖ ^ 2) ^ 2 =
        R ^ 2 - ‖projTan ν (y - x)‖ ^ 2 := Real.sq_sqrt hrad_y.le
    simp only [f]
    constructor
    · intro heq
      have h1 : (R + inner ℝ (y - x) ν) ^ 2 = Real.sqrt (R ^ 2 - ‖projTan ν (y - x)‖ ^ 2) ^ 2 := by
        nlinarith
      have h2 : R + inner ℝ (y - x) ν = Real.sqrt (R ^ 2 - ‖projTan ν (y - x)‖ ^ 2) := by
        nlinarith [Real.sqrt_nonneg (R ^ 2 - ‖projTan ν (y - x)‖ ^ 2)]
      linarith
    · intro heq
      have h1 : R + inner ℝ (y - x) ν = Real.sqrt (R ^ 2 - ‖projTan ν (y - x)‖ ^ 2) := by linarith
      nlinarith [norm_nonneg (y - c)]

end UniformC1Graph

/-! ### 3. Tangential $C^1(\partial\Omega)$ regularity and convergence -/

section FrontierC1

variable {n : ℕ}

/-- A function `u : ℝⁿ → ℝ` is $C^1$ on `frontier Ω` with tangential gradient field `g` if both
`u` and `g` are continuous on `frontier Ω`, `g x ⊥ outwardNormal Ω x` everywhere on `frontier Ω`,
and along every differentiable curve `γ` in `frontier Ω` we have
`(u ∘ γ)'(0) = inner ℝ (g (γ 0)) (γ'(0))`. -/
def IsC1OnFrontier (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn u (frontier Ω) ∧ ContinuousOn g (frontier Ω) ∧
    (∀ x ∈ frontier Ω, inner ℝ (g x) (outwardNormal Ω x) = 0) ∧
    ∀ (γ : ℝ → EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)),
      γ 0 ∈ frontier Ω → (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ frontier Ω) →
      HasDerivAt γ v 0 → HasDerivAt (u ∘ γ) (inner ℝ (g (γ 0)) v) 0

theorem isC1OnFrontier_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsC1OnFrontier Ω u g =
      (ContinuousOn u (frontier Ω) ∧ ContinuousOn g (frontier Ω) ∧
        (∀ x ∈ frontier Ω, inner ℝ (g x) (outwardNormal Ω x) = 0) ∧
        ∀ (γ : ℝ → EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)),
          γ 0 ∈ frontier Ω → (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ frontier Ω) →
          HasDerivAt γ v 0 → HasDerivAt (u ∘ γ) (inner ℝ (g (γ 0)) v) 0) := by
  rw [IsC1OnFrontier]

/-- The tangential gradient projection `x ↦ projTan (outwardNormal Ω x) (gradient u x)` along
`frontier Ω`. -/
def tangentialGradient (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  projTan (outwardNormal Ω x) (gradient u x)

theorem tangentialGradient_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tangentialGradient Ω u x = projTan (outwardNormal Ω x) (gradient u x) := by
  rw [tangentialGradient]

/-- Uniform $C^1(\partial\Omega)$ convergence of a family `u_ε` to `u` as `ε → 0⁺`. -/
def TendstoC1OnFrontier (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u_eps : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    IsC1OnFrontier Ω u g ∧
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiff ℝ 1 (u_eps ε)) ∧
    TendstoUniformlyOn u_eps u (𝓝[>] (0 : ℝ)) (frontier Ω) ∧
    TendstoUniformlyOn (fun ε ↦ tangentialGradient Ω (u_eps ε)) g (𝓝[>] (0 : ℝ)) (frontier Ω)

theorem tendstoC1OnFrontier_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u_eps : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    TendstoC1OnFrontier Ω u_eps u =
      (∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        IsC1OnFrontier Ω u g ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiff ℝ 1 (u_eps ε)) ∧
        TendstoUniformlyOn u_eps u (𝓝[>] (0 : ℝ)) (frontier Ω) ∧
        TendstoUniformlyOn (fun ε ↦ tangentialGradient Ω (u_eps ε)) g (𝓝[>] (0 : ℝ))
          (frontier Ω)) := by
  rw [TendstoC1OnFrontier]

/-- Existence of a differentiable curve inside `frontier Ω` through `x` with any prescribed
tangent velocity `v ⊥ outwardNormal Ω x`. -/
theorem exists_frontier_curve_with_velocity {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω)
    {v : EuclideanSpace ℝ (Fin n)} (hv : inner ℝ v (outwardNormal Ω x) = 0) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      γ 0 = x ∧ (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ frontier Ω) ∧ HasDerivAt γ v 0 := by
  classical
  obtain ⟨hνnorm, U, φ, hU, hxU, hφcd, _, hφeq, hφne, hνeq⟩ :=
    hasOutwardUnitNormal_outwardNormal hΩ hx
  set ν := outwardNormal Ω x
  set c := ‖gradient φ x‖
  have hc : 0 < c := norm_pos_iff.mpr hφne
  have hg_eq : gradient φ x = c • ν := by
    rw [hνeq, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  set G : ℝ × ℝ → ℝ := fun p ↦ φ (x + p.1 • v + p.2 • ν)
  have hG0 : G (0, 0) = 0 := by
    simp only [G, zero_smul, add_zero]; exact (hφeq x hxU).mp hx
  let Lclm : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ν
  have hL : HasFDerivAt (fun p : ℝ × ℝ ↦ x + p.1 • v + p.2 • ν) Lclm ((0 : ℝ), (0 : ℝ)) := by
    have haff : (fun p : ℝ × ℝ ↦ x + p.1 • v + p.2 • ν) = fun p ↦ Lclm p + x := by
      ext p; simp [Lclm]; abel
    rw [haff]
    exact Lclm.hasFDerivAt.add_const x
  have hφfd : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x))
      (x + (0 : ℝ) • v + (0 : ℝ) • ν) := by
    simp only [zero_smul, add_zero]
    exact hasGradientAt_iff_hasFDerivAt.mp
      ((hφcd.differentiableOn one_ne_zero x hxU).differentiableAt (hU.mem_nhds hxU)).hasGradientAt
  have hGfd : HasFDerivAt G (c • ContinuousLinearMap.snd ℝ ℝ ℝ) ((0 : ℝ), (0 : ℝ)) := by
    have hcomp := hφfd.comp ((0 : ℝ), (0 : ℝ)) hL
    have hclm : (InnerProductSpace.toDual ℝ _ (gradient φ x)).comp Lclm =
        c • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      have hv' : inner ℝ ν v = 0 := by rw [real_inner_comm]; exact hv
      apply ContinuousLinearMap.ext
      rintro ⟨t, s⟩
      simp only [ContinuousLinearMap.comp_apply, Lclm, add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_apply, InnerProductSpace.toDual_apply_apply,
        hg_eq, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hv', real_inner_self_eq_norm_sq, hνnorm, one_pow, smul_eq_mul]
      ring
    rwa [hclm] at hcomp
  have hG_err : ∀ ε > 0, ∃ δ > 0, ∀ t s : ℝ, |t| < δ → |s| < δ →
      x + t • v + s • ν ∈ U ∧ |G (t, s) - c * s| ≤ ε * max |t| |s| := by
    intro ε hε
    have hcontL : Continuous (fun p : ℝ × ℝ ↦ x + p.1 • v + p.2 • ν) :=
      (continuous_const.add (continuous_fst.smul continuous_const)).add
        (continuous_snd.smul continuous_const)
    have hnhdsU : (fun p : ℝ × ℝ ↦ x + p.1 • v + p.2 • ν) ⁻¹' U ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
      hcontL.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hxU)
    have hlittle := hGfd.isLittleO.bound hε
    have hboth : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)),
        x + p.1 • v + p.2 • ν ∈ U ∧ ‖G p - G (0, 0) - c * p.2‖ ≤ ε * ‖p - (0, 0)‖ := by
      filter_upwards [hnhdsU, hlittle] with p hpU hpo
      refine ⟨hpU, ?_⟩
      simpa [smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul] using hpo
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hboth
    refine ⟨δ, hδ, fun t s ht hs ↦ ?_⟩
    have hp : dist (t, s) ((0 : ℝ), (0 : ℝ)) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact max_lt ht hs
    obtain ⟨hmem, hle⟩ := hball hp
    refine ⟨hmem, ?_⟩
    rw [hG0, sub_zero, Real.norm_eq_abs] at hle
    have hnormp : ‖((t, s) : ℝ × ℝ) - (0, 0)‖ = max |t| |s| := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    rwa [hnormp] at hle
  obtain ⟨δ₀, hδ₀, hball₀⟩ := hG_err (c / 4) (by linarith)
  have hroot : ∀ t : ℝ, |t| < δ₀ → ∃ s : ℝ, |s| ≤ |t| ∧ x + t • v + s • ν ∈ U ∧ G (t, s) = 0 := by
    intro t ht
    by_cases ht0 : t = 0
    · refine ⟨0, by simp [ht0], ?_, by rw [ht0]; exact hG0⟩
      simpa [ht0] using hxU
    · have htpos : 0 < |t| := abs_pos.mpr ht0
      have hpos_val : 0 < G (t, |t|) := by
        obtain ⟨_, hle⟩ := hball₀ t |t| ht (by simpa [abs_abs] using ht)
        have hmax : max |t| |(|t|)| = |t| := by simp [abs_abs]
        rw [hmax] at hle
        nlinarith [neg_abs_le (G (t, |t|) - c * |t|)]
      have hneg_val : G (t, -|t|) < 0 := by
        obtain ⟨_, hle⟩ := hball₀ t (-|t|) ht (by simpa [abs_neg, abs_abs] using ht)
        have hmax : max |t| |(-|t|)| = |t| := by simp [abs_neg, abs_abs]
        rw [hmax] at hle
        nlinarith [le_abs_self (G (t, -|t|) - c * (-|t|))]
      have hcont_s : ContinuousOn (fun s : ℝ ↦ G (t, s)) (Set.Icc (-|t|) |t|) := by
        refine hφcd.continuousOn.comp ?_ ?_
        · exact (continuous_const.add (continuous_id.smul continuous_const) :
            Continuous fun s : ℝ ↦ (x + t • v) + s • ν).continuousOn
        · intro s hs
          have habs : |s| < δ₀ := lt_of_le_of_lt (abs_le.mpr hs) ht
          exact (hball₀ t s ht habs).1
      have h0mem : (0 : ℝ) ∈ Set.Icc (G (t, -|t|)) (G (t, |t|)) := ⟨hneg_val.le, hpos_val.le⟩
      obtain ⟨s, hsIcc, hs0⟩ := intermediate_value_Icc (by linarith : -|t| ≤ |t|) hcont_s h0mem
      have habs_le : |s| ≤ |t| := abs_le.mpr hsIcc
      exact ⟨s, habs_le, (hball₀ t s ht (lt_of_le_of_lt habs_le ht)).1, hs0⟩
  let sfun : ℝ → ℝ := fun t ↦ if h : |t| < δ₀ then (hroot t h).choose else 0
  have hs0 : sfun 0 = 0 := by
    have h0 : |(0 : ℝ)| < δ₀ := by simpa using hδ₀
    have hspec := (hroot 0 h0).choose_spec
    simp only [sfun, h0, ↓reduceDIte]
    have : |(hroot 0 h0).choose| ≤ 0 := by simpa using hspec.1
    exact abs_nonpos_iff.mp this
  have hs_deriv : HasDerivAt sfun 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro η hη
    set ε := min (c / 2) (c * η / (2 * (1 + η)))
    have hε : 0 < ε := lt_min (by linarith) (by positivity)
    obtain ⟨δ, hδ, hball⟩ := hG_err ε hε
    have hδ' : 0 < min δ₀ δ := lt_min hδ₀ hδ
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ'] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have ht0 : |t| < δ₀ := lt_of_lt_of_le ht (min_le_left _ _)
    have ht1 : |t| < δ := lt_of_lt_of_le ht (min_le_right _ _)
    have hspec := (hroot t ht0).choose_spec
    have hs_eq : sfun t = (hroot t ht0).choose := by simp only [sfun, ht0, ↓reduceDIte]
    have hs_le : |sfun t| ≤ |t| := hs_eq ▸ hspec.1
    have hG_zero : G (t, sfun t) = 0 := hs_eq ▸ hspec.2.2
    obtain ⟨_, hle⟩ := hball t (sfun t) ht1 (lt_of_le_of_lt hs_le ht1)
    rw [hG_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hc, max_eq_left hs_le] at hle
    have hε_le : ε ≤ c * η / (2 * (1 + η)) := min_le_right _ _
    have hratio : ε ≤ c * η := by
      have h1 : c * η / (2 * (1 + η)) ≤ c * η := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_pos hc hη]
      exact hε_le.trans h1
    simp only [hs0, zero_add, sub_zero, smul_zero, Real.norm_eq_abs]
    have : c * |sfun t| ≤ c * (η * |t|) := by
      calc c * |sfun t| ≤ ε * |t| := hle
        _ ≤ (c * η) * |t| := by gcongr
        _ = c * (η * |t|) := by ring
    exact le_of_mul_le_mul_left this hc
  refine ⟨fun t ↦ x + t • v + sfun t • ν, ?_, ?_, ?_⟩
  · simp [hs0]
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₀] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have hspec := (hroot t ht).choose_spec
    have hs_eq : sfun t = (hroot t ht).choose := by simp only [sfun, ht, ↓reduceDIte]
    rw [hs_eq]
    exact (hφeq _ hspec.2.1).mpr hspec.2.2
  · have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h2 : HasDerivAt (fun t : ℝ ↦ sfun t • ν) 0 0 := by
      simpa using hs_deriv.smul_const ν
    simpa [add_zero] using h1.fun_add h2

/-- If `u` is constant on `frontier Ω` and `IsC1OnFrontier Ω u g`, then `g` vanishes at every
boundary point of a bounded $C^1$ open set. -/
theorem IsC1OnFrontier.eq_zero_of_const {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : IsC1OnFrontier Ω u g) {c : ℝ} (hconst : ∀ x ∈ frontier Ω, u x = c)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) : g x = 0 := by
  have horth : inner ℝ (g x) (outwardNormal Ω x) = 0 := hu.2.2.1 x hx
  obtain ⟨γ, hγ0, hγfr, hγd⟩ := exists_frontier_curve_with_velocity hΩ hx horth
  have hd_g : HasDerivAt (u ∘ γ) (inner ℝ (g (γ 0)) (g x)) 0 :=
    hu.2.2.2 γ (g x) (hγ0 ▸ hx) hγfr hγd
  have hev : (u ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ c := by
    filter_upwards [hγfr] with t ht
    exact hconst (γ t) ht
  have hd_0 : HasDerivAt (u ∘ γ) 0 0 := (hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq hev
  have hinner0 : inner ℝ (g x) (g x) = 0 := by
    rw [hγ0] at hd_g
    exact hd_g.unique hd_0
  exact inner_self_eq_zero.mp hinner0

/-- Tangent directional derivative of `u` vanishes along any vector when `u` is constant on
`frontier Ω`. -/
theorem IsC1OnFrontier.inner_eq_zero_of_const {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : IsC1OnFrontier Ω u g) {c : ℝ} (hconst : ∀ x ∈ frontier Ω, u x = c)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) (e : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (g x) e = 0 := by
  rw [hu.eq_zero_of_const hΩ hconst hx, inner_zero_left]

end FrontierC1

end Papers.arxiv_2212_01530
