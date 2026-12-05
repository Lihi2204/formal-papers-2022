module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Wilkening, Xinyu Zhao, "Spatially
   quasi-periodic bifurcations from periodic traveling water waves and a method for detecting
   bifurcations using signed singular values", arXiv:2208.05954 (v2),
   https://arxiv.org/abs/2208.05954v2, DOI: https://doi.org/10.1016/j.jcp.2023.111954. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2208_05954.VariationalDerivatives

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Conformal-to-Graph Transformation and Physical-Space Curvature

This module formalizes the conformal-mapping to physical-graph transformation from Section 4 of
Wilkening and Zhao (`arXiv:2208.05954v2`, `bifurcation.tex` lines 3097–3180, equations
`eq:td:eta:phys`, `eq:eta:phys:from:eta`, `eq:mcA:def`, and the physical-space curvature formula),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2208_05954.conformalMapTorus`: the conformal torus coordinate map
  `α ↦ α + (ξ(α), k ξ(α))` with `ξ = H[η]`.
* `Papers.arxiv_2208_05954.existsUnique_graphShift`, `graphShift`, `graphShift_spec`,
  `graphShift_unique`, `graphShift_conformalMapTorus`: existence, uniqueness, and characterization
  of the implicit graph shift `𝒜(x)` solving `𝒜(x) + ξ(x + k⃗ 𝒜(x)) = 0` when
  `∂_α ξ > -1`.
* `Papers.arxiv_2208_05954.graphInverseTorus`, `conformalMapTorus_graphInverseTorus`,
  `graphInverseTorus_conformalMapTorus`: the inverse torus map `x ↦ x + k⃗ 𝒜(x)`.
* `Papers.arxiv_2208_05954.etaPhys`, `etaPhys1D`, `hasDerivAt_reconstructXi`,
  `reconstructXi_strictMono`, `reconstructXi_bijective`, `etaPhys1D_reconstructXi`: physical
  wave profile `η^phys` and its 1D graph identity `η̃^phys(x̃(α)) = η̃(α)`.
* `Papers.arxiv_2208_05954.kappaPhys`, `kappaPhys1D`, `kappaPhys1D_reconstructXi`,
  `hasDerivAt_etaPhys1D`, `hasDerivAt_deriv_etaPhys1D`, `kappaPhys1D_eq_graph_curvature`:
  physical-space curvature `κ^phys` and the graph curvature identity
  `κ̃(x) = (η̃^phys)''(x) / (1 + ((η̃^phys)'(x))²)^{3/2}`.
* `Papers.arxiv_2208_05954.graphFormulation_nonvacuity_witness`: explicit intended-domain
  non-vacuity witness at `k = 1 / √2` and `η = sampleWaveProfile (1 / 4)`.

## Source correspondence

* `bifurcation.tex` lines 3097–3133, `eq:td:eta:phys`, `eq:eta:phys:from:eta`, `eq:mcA:def`:
  `conformalMapTorus`, `existsUnique_graphShift`, `graphShift`, `graphInverseTorus`,
  `etaPhys`, `etaPhys1D`, `reconstructXi_bijective`, `etaPhys1D_reconstructXi`.
* `bifurcation.tex` lines 3169–3177: `kappaPhys`, `kappaPhys1D`, `kappaPhys1D_reconstructXi`,
  `hasDerivAt_etaPhys1D`, `hasDerivAt_deriv_etaPhys1D`, `kappaPhys1D_eq_graph_curvature`.

## Formalization Notes

None.
-/

public section

open Filter
open scoped Real Topology

namespace Papers.arxiv_2208_05954

/-- Positivity of the period `2 * π` for `Circle2Pi`. -/
local instance instFactPosTwoPiGraph : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private noncomputable def vecK (k a : ℝ) : Torus2 :=
  ((a : Circle2Pi), ((k * a : ℝ) : Circle2Pi))

private lemma vecK_add (k a b : ℝ) : vecK k (a + b) = vecK k a + vecK k b := by
  ext
  · simp [vecK]
  · simp [vecK, mul_add]

private lemma vecK_zero (k : ℝ) : vecK k 0 = 0 := by
  ext <;> simp [vecK]

private lemma continuous_vecK (k : ℝ) : Continuous (vecK k) :=
  (QuotientAddGroup.continuous_mk).prodMk
    ((QuotientAddGroup.continuous_mk).comp (continuous_const.mul continuous_id))

private lemma hasDerivAt_torusShiftLine {f : Torus2 → ℝ} (hf : IsSmoothTorus2 f)
    (k : ℝ) (x : Torus2) (a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (x + vecK k t)) (dirDeriv k f (x + vecK k a)) a := by
  obtain ⟨x₁, hx₁⟩ := QuotientAddGroup.mk_surjective x.1
  obtain ⟨x₂, hx₂⟩ := QuotientAddGroup.mk_surjective x.2
  have hx : x = ((x₁ : Circle2Pi), (x₂ : Circle2Pi)) := Prod.ext hx₁.symm hx₂.symm
  rw [hx]
  have hpt : ∀ t : ℝ, ((x₁ : Circle2Pi), (x₂ : Circle2Pi)) + vecK k t =
      (((x₁ + t : ℝ) : Circle2Pi), ((x₂ + k * t : ℝ) : Circle2Pi)) := by
    intro t
    ext <;> simp [vecK]
  have hfun : (fun t : ℝ ↦ f (((x₁ : Circle2Pi), (x₂ : Circle2Pi)) + vecK k t)) =
      fun t : ℝ ↦ torusLift f (x₁ + t, x₂ + k * t) := by
    ext t
    rw [hpt t, torusLift_apply]
  rw [hfun, hpt a]
  have hdiff : DifferentiableAt ℝ (torusLift f) (x₁ + a, x₂ + k * a) :=
    hf.contDiff.differentiable (by simp) _
  rw [dirDeriv_apply, partialAlpha1_coe f _ _ hdiff, partialAlpha2_coe f _ _ hdiff]
  have hlin : fderiv ℝ (torusLift f) (x₁ + a, x₂ + k * a) (1, 0) +
      k • fderiv ℝ (torusLift f) (x₁ + a, x₂ + k * a) (0, 1) =
      fderiv ℝ (torusLift f) (x₁ + a, x₂ + k * a) (1, k) := by
    rw [← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [hlin]
  have h1 : HasDerivAt (fun t : ℝ ↦ x₁ + t) 1 a := (hasDerivAt_id a).const_add x₁
  have h2 : HasDerivAt (fun t : ℝ ↦ x₂ + k * t) k a :=
    (((hasDerivAt_id a).const_mul k).const_add x₂).congr_deriv (mul_one k)
  exact hdiff.hasFDerivAt.comp_hasDerivAt a (h1.prodMk h2)

/-! ### Section 1: Conformal Torus Map and Implicit Graph Shift -/

/-- Conformal torus coordinate map `α ↦ α + (H[η](α), k H[η](α))`. -/
noncomputable def conformalMapTorus (k : ℝ) (η : Torus2 → ℝ) (α : Torus2) : Torus2 :=
  α + (((hilbertTransform k η α : ℝ) : Circle2Pi),
    ((k * hilbertTransform k η α : ℝ) : Circle2Pi))

theorem conformalMapTorus_def (k : ℝ) (η : Torus2 → ℝ) :
    conformalMapTorus k η = fun α : Torus2 ↦
      α + (((hilbertTransform k η α : ℝ) : Circle2Pi),
        ((k * hilbertTransform k η α : ℝ) : Circle2Pi)) := by
  rfl

@[simp]
theorem conformalMapTorus_apply (k : ℝ) (η : Torus2 → ℝ) (α : Torus2) :
    conformalMapTorus k η α =
      α + (((hilbertTransform k η α : ℝ) : Circle2Pi),
        ((k * hilbertTransform k η α : ℝ) : Circle2Pi)) := by
  rfl

/-- Existence and uniqueness of the implicit graph shift `𝒜(x)` solving
`a + ξ(x + (a, k a)) = 0` when `∂_α ξ > -1` everywhere on `Torus2`. -/
theorem existsUnique_graphShift {k : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (hgraph : ∀ x : Torus2, -1 < dirDeriv k (hilbertTransform k η) x) (x : Torus2) :
    ∃! a : ℝ, a + hilbertTransform k η (x + ((a : Circle2Pi), ((k * a : ℝ) : Circle2Pi))) = 0 := by
  have hξ : IsSmoothTorus2 (hilbertTransform k η) := hη.hilbertTransform k
  let F : ℝ → ℝ := fun a ↦ a + hilbertTransform k η (x + vecK k a)
  have hF_deriv : ∀ a : ℝ, HasDerivAt F (1 + dirDeriv k (hilbertTransform k η) (x + vecK k a)) a :=
    fun a ↦ (hasDerivAt_id a).add (hasDerivAt_torusShiftLine hξ k x a)
  have hF_mono : StrictMono F := by
    refine strictMono_of_deriv_pos fun a ↦ ?_
    rw [(hF_deriv a).deriv]
    linarith [hgraph (x + vecK k a)]
  have hF_cont : Continuous F :=
    continuous_id.add (hξ.continuous.comp (continuous_const.add (continuous_vecK k)))
  obtain ⟨y_max, _, hy_max⟩ :=
    isCompact_univ.exists_isMaxOn ⟨(0 : Torus2), Set.mem_univ _⟩ hξ.continuous.continuousOn
  obtain ⟨y_min, _, hy_min⟩ :=
    isCompact_univ.exists_isMinOn ⟨(0 : Torus2), Set.mem_univ _⟩ hξ.continuous.continuousOn
  let M : ℝ := max |hilbertTransform k η y_max| |hilbertTransform k η y_min|
  have hM_bound : ∀ y : Torus2, |hilbertTransform k η y| ≤ M := by
    intro y
    have hle : hilbertTransform k η y ≤ hilbertTransform k η y_max := hy_max (Set.mem_univ y)
    have hge : hilbertTransform k η y_min ≤ hilbertTransform k η y := hy_min (Set.mem_univ y)
    rw [abs_le]
    constructor
    · have h1 : -|hilbertTransform k η y_min| ≤ hilbertTransform k η y_min := neg_abs_le _
      have h2 : |hilbertTransform k η y_min| ≤ M := le_max_right _ _
      linarith
    · have h1 : hilbertTransform k η y_max ≤ |hilbertTransform k η y_max| := le_abs_self _
      have h2 : |hilbertTransform k η y_max| ≤ M := le_max_left _ _
      linarith
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have ha₀_le : -M - 1 ≤ M + 1 := by linarith
  have hFa₀ : F (-M - 1) ≤ 0 := by
    have hb := (abs_le.1 (hM_bound (x + vecK k (-M - 1)))).2
    dsimp [F]
    linarith
  have hFa₁ : 0 ≤ F (M + 1) := by
    have hb := (abs_le.1 (hM_bound (x + vecK k (M + 1)))).1
    dsimp [F]
    linarith
  obtain ⟨a, _, ha⟩ :=
    intermediate_value_Icc ha₀_le hF_cont.continuousOn ⟨hFa₀, hFa₁⟩
  change a + hilbertTransform k η (x + ((a : Circle2Pi), ((k * a : ℝ) : Circle2Pi))) = 0 at ha
  refine ⟨a, ha, fun b hb ↦ hF_mono.injective ?_⟩
  exact hb.trans ha.symm

/-- Implicit graph shift `𝒜(x)` solving `𝒜(x) + H[η](x + k⃗ 𝒜(x)) = 0`. -/
noncomputable def graphShift (k : ℝ) (η : Torus2 → ℝ) (x : Torus2) : ℝ :=
  @dite _
    (∃ a : ℝ, a + hilbertTransform k η (x + ((a : Circle2Pi), ((k * a : ℝ) : Circle2Pi))) = 0)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose h)
    (fun _ ↦ 0)

theorem graphShift_def (k : ℝ) (η : Torus2 → ℝ) (x : Torus2) :
    graphShift k η x =
      @dite _
        (∃ a : ℝ,
          a + hilbertTransform k η (x + ((a : Circle2Pi), ((k * a : ℝ) : Circle2Pi))) = 0)
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose h)
        (fun _ ↦ 0) := by
  rfl

theorem graphShift_spec {k : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (hgraph : ∀ y : Torus2, -1 < dirDeriv k (hilbertTransform k η) y) (x : Torus2) :
    graphShift k η x +
      hilbertTransform k η
        (x + ((graphShift k η x : Circle2Pi), ((k * graphShift k η x : ℝ) : Circle2Pi))) = 0 := by
  have hex : ∃ a : ℝ,
      a + hilbertTransform k η (x + ((a : Circle2Pi), ((k * a : ℝ) : Circle2Pi))) = 0 :=
    (existsUnique_graphShift hη hgraph x).exists
  rw [graphShift_def]
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

theorem graphShift_unique {k : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (hgraph : ∀ y : Torus2, -1 < dirDeriv k (hilbertTransform k η) y) {x : Torus2} {a : ℝ}
    (ha : a + hilbertTransform k η (x + ((a : Circle2Pi), ((k * a : ℝ) : Circle2Pi))) = 0) :
    a = graphShift k η x :=
  (existsUnique_graphShift hη hgraph x).unique ha (graphShift_spec hη hgraph x)

theorem graphShift_conformalMapTorus {k : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (hgraph : ∀ y : Torus2, -1 < dirDeriv k (hilbertTransform k η) y) (α : Torus2) :
    graphShift k η (conformalMapTorus k η α) = -hilbertTransform k η α := by
  symm
  refine graphShift_unique hη hgraph ?_
  have hpt : conformalMapTorus k η α +
      (((-hilbertTransform k η α : ℝ) : Circle2Pi),
        ((k * (-hilbertTransform k η α) : ℝ) : Circle2Pi)) = α := by
    rw [conformalMapTorus_apply]
    change (α + vecK k (hilbertTransform k η α)) + vecK k (-hilbertTransform k η α) = α
    rw [add_assoc, ← vecK_add, add_neg_cancel, vecK_zero, add_zero]
  rw [hpt, neg_add_cancel]

/-! ### Section 2: Inverse Torus Map and Physical-Space Profile -/

/-- Inverse torus map `Ψ(x) = x + (𝒜(x), k 𝒜(x))` mapping physical torus coordinates back to
conformal coordinates. -/
noncomputable def graphInverseTorus (k : ℝ) (η : Torus2 → ℝ) (x : Torus2) : Torus2 :=
  x + (((graphShift k η x : ℝ) : Circle2Pi), ((k * graphShift k η x : ℝ) : Circle2Pi))

theorem graphInverseTorus_def (k : ℝ) (η : Torus2 → ℝ) :
    graphInverseTorus k η = fun x : Torus2 ↦
      x + (((graphShift k η x : ℝ) : Circle2Pi), ((k * graphShift k η x : ℝ) : Circle2Pi)) := by
  rfl

theorem graphInverseTorus_apply (k : ℝ) (η : Torus2 → ℝ) (x : Torus2) :
    graphInverseTorus k η x =
      x + (((graphShift k η x : ℝ) : Circle2Pi), ((k * graphShift k η x : ℝ) : Circle2Pi)) := by
  rfl

theorem conformalMapTorus_graphInverseTorus {k : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (hgraph : ∀ y : Torus2, -1 < dirDeriv k (hilbertTransform k η) y) (x : Torus2) :
    conformalMapTorus k η (graphInverseTorus k η x) = x := by
  have hspec := graphShift_spec hη hgraph x
  change graphShift k η x + hilbertTransform k η (x + vecK k (graphShift k η x)) = 0 at hspec
  rw [conformalMapTorus_apply, graphInverseTorus_apply]
  change (x + vecK k (graphShift k η x)) +
      vecK k (hilbertTransform k η (x + vecK k (graphShift k η x))) = x
  rw [add_assoc, ← vecK_add, hspec, vecK_zero, add_zero]

theorem graphInverseTorus_conformalMapTorus {k : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (hgraph : ∀ y : Torus2, -1 < dirDeriv k (hilbertTransform k η) y) (α : Torus2) :
    graphInverseTorus k η (conformalMapTorus k η α) = α := by
  rw [graphInverseTorus_apply, graphShift_conformalMapTorus hη hgraph α, conformalMapTorus_apply]
  change (α + vecK k (hilbertTransform k η α)) + vecK k (-hilbertTransform k η α) = α
  rw [add_assoc, ← vecK_add, add_neg_cancel, vecK_zero, add_zero]

/-- Physical-space wave profile `η^phys(x) = η(x + k⃗ 𝒜(x))`. -/
noncomputable def etaPhys (k : ℝ) (η : Torus2 → ℝ) (x : Torus2) : ℝ :=
  η (graphInverseTorus k η x)

theorem etaPhys_def (k : ℝ) (η : Torus2 → ℝ) :
    etaPhys k η = fun x : Torus2 ↦ η (graphInverseTorus k η x) := by
  rfl

theorem etaPhys_apply (k : ℝ) (η : Torus2 → ℝ) (x : Torus2) :
    etaPhys k η x = η (graphInverseTorus k η x) := by
  rfl

/-- Extracted 1D physical-space wave profile `η̃^phys(x) = η^phys(x, k x)`. -/
noncomputable def etaPhys1D (k : ℝ) (η : Torus2 → ℝ) (x : ℝ) : ℝ :=
  extract1D k (etaPhys k η) x

theorem etaPhys1D_def (k : ℝ) (η : Torus2 → ℝ) :
    etaPhys1D k η = fun x : ℝ ↦ extract1D k (etaPhys k η) x := by
  rfl

theorem etaPhys1D_apply (k : ℝ) (η : Torus2 → ℝ) (x : ℝ) :
    etaPhys1D k η x = extract1D k (etaPhys k η) x := by
  rfl

theorem hasDerivAt_reconstructXi {k : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η) (α : ℝ) :
    HasDerivAt (reconstructXi k (hilbertTransform k η))
      (1 + dirDeriv k (hilbertTransform k η) ((α : Circle2Pi), ((k * α : ℝ) : Circle2Pi))) α := by
  have hξ : IsSmoothTorus2 (hilbertTransform k η) := hη.hilbertTransform k
  have hdiff : DifferentiableAt ℝ (torusLift (hilbertTransform k η)) (α, k * α) :=
    hξ.contDiff.differentiable (by simp) (α, k * α)
  have h1 := hasDerivAt_extract1D k (hilbertTransform k η) α hdiff
  rw [← dirDeriv_apply] at h1
  have hre : reconstructXi k (hilbertTransform k η) =
      fun t : ℝ ↦ t + extract1D k (hilbertTransform k η) t :=
    reconstructXi_def k (hilbertTransform k η)
  rw [hre]
  exact (hasDerivAt_id α).add h1

theorem reconstructXi_strictMono {k : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (hgraph : ∀ x : Torus2, -1 < dirDeriv k (hilbertTransform k η) x) :
    StrictMono (reconstructXi k (hilbertTransform k η)) := by
  refine strictMono_of_deriv_pos fun α ↦ ?_
  rw [(hasDerivAt_reconstructXi hη α).deriv]
  linarith [hgraph ((α : Circle2Pi), ((k * α : ℝ) : Circle2Pi))]

private lemma conformalMapTorus_vecK (k : ℝ) (η : Torus2 → ℝ) (α : ℝ) :
    conformalMapTorus k η (vecK k α) =
      vecK k (reconstructXi k (hilbertTransform k η) α) := by
  rw [conformalMapTorus_apply]
  change vecK k α + vecK k (hilbertTransform k η (vecK k α)) =
    vecK k (reconstructXi k (hilbertTransform k η) α)
  rw [← vecK_add, reconstructXi_apply, extract1D_apply]
  rfl

private noncomputable def reconstructXiInv (k : ℝ) (η : Torus2 → ℝ) (x : ℝ) : ℝ :=
  x + graphShift k η (vecK k x)

private lemma reconstructXi_reconstructXiInv {k : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (hgraph : ∀ y : Torus2, -1 < dirDeriv k (hilbertTransform k η) y) (x : ℝ) :
    reconstructXi k (hilbertTransform k η) (reconstructXiInv k η x) = x := by
  have hspec := graphShift_spec hη hgraph (vecK k x)
  change graphShift k η (vecK k x) +
      hilbertTransform k η (vecK k x + vecK k (graphShift k η (vecK k x))) = 0 at hspec
  rw [← vecK_add, add_comm x (graphShift k η (vecK k x))] at hspec
  have hrec : reconstructXi k (hilbertTransform k η) (reconstructXiInv k η x) =
      (x + graphShift k η (vecK k x)) +
        hilbertTransform k η (vecK k (graphShift k η (vecK k x) + x)) := by
    rw [reconstructXi_apply, extract1D_apply, reconstructXiInv,
      add_comm x (graphShift k η (vecK k x))]
    rfl
  rw [hrec]
  linarith

private lemma reconstructXiInv_reconstructXi {k : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (hgraph : ∀ y : Torus2, -1 < dirDeriv k (hilbertTransform k η) y) (α : ℝ) :
    reconstructXiInv k η (reconstructXi k (hilbertTransform k η) α) = α :=
  (reconstructXi_strictMono hη hgraph).injective
    (reconstructXi_reconstructXiInv hη hgraph (reconstructXi k (hilbertTransform k η) α))

theorem reconstructXi_bijective {k : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (hgraph : ∀ x : Torus2, -1 < dirDeriv k (hilbertTransform k η) x) :
    Function.Bijective (reconstructXi k (hilbertTransform k η)) :=
  ⟨(reconstructXi_strictMono hη hgraph).injective,
    fun x ↦ ⟨reconstructXiInv k η x, reconstructXi_reconstructXiInv hη hgraph x⟩⟩

theorem etaPhys1D_reconstructXi {k : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (hgraph : ∀ x : Torus2, -1 < dirDeriv k (hilbertTransform k η) x) (α : ℝ) :
    etaPhys1D k η (reconstructXi k (hilbertTransform k η) α) = extract1D k η α := by
  rw [etaPhys1D_apply, extract1D_apply, etaPhys_apply]
  change η (graphInverseTorus k η (vecK k (reconstructXi k (hilbertTransform k η) α))) =
    extract1D k η α
  rw [← conformalMapTorus_vecK, graphInverseTorus_conformalMapTorus hη hgraph,
    extract1D_apply, vecK]

/-! ### Section 3: Physical-Space Curvature Formula -/

/-- Physical-space curvature `κ^phys(x) = κ(x + k⃗ 𝒜(x))`. -/
noncomputable def kappaPhys (k : ℝ) (η : Torus2 → ℝ) (x : Torus2) : ℝ :=
  surfaceCurvature k η (graphInverseTorus k η x)

theorem kappaPhys_def (k : ℝ) (η : Torus2 → ℝ) :
    kappaPhys k η = fun x : Torus2 ↦ surfaceCurvature k η (graphInverseTorus k η x) := by
  rfl

theorem kappaPhys_apply (k : ℝ) (η : Torus2 → ℝ) (x : Torus2) :
    kappaPhys k η x = surfaceCurvature k η (graphInverseTorus k η x) := by
  rfl

/-- Extracted 1D physical-space curvature `κ̃(x) = κ^phys(x, k x)`. -/
noncomputable def kappaPhys1D (k : ℝ) (η : Torus2 → ℝ) (x : ℝ) : ℝ :=
  extract1D k (kappaPhys k η) x

theorem kappaPhys1D_def (k : ℝ) (η : Torus2 → ℝ) :
    kappaPhys1D k η = fun x : ℝ ↦ extract1D k (kappaPhys k η) x := by
  rfl

theorem kappaPhys1D_apply (k : ℝ) (η : Torus2 → ℝ) (x : ℝ) :
    kappaPhys1D k η x = extract1D k (kappaPhys k η) x := by
  rfl

theorem kappaPhys1D_reconstructXi {k : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (hgraph : ∀ x : Torus2, -1 < dirDeriv k (hilbertTransform k η) x) (α : ℝ) :
    kappaPhys1D k η (reconstructXi k (hilbertTransform k η) α) =
      extract1D k (surfaceCurvature k η) α := by
  rw [kappaPhys1D_apply, extract1D_apply, kappaPhys_apply]
  change surfaceCurvature k η
      (graphInverseTorus k η (vecK k (reconstructXi k (hilbertTransform k η) α))) =
    extract1D k (surfaceCurvature k η) α
  rw [← conformalMapTorus_vecK, graphInverseTorus_conformalMapTorus hη hgraph,
    extract1D_apply, vecK]

private lemma continuousAt_reconstructXiInv {k : ℝ} {η : Torus2 → ℝ}
    (hη : IsSmoothTorus2 η)
    (hgraph : ∀ x : Torus2, -1 < dirDeriv k (hilbertTransform k η) x) (y : ℝ) :
    ContinuousAt (reconstructXiInv k η) y := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let φ := reconstructXi k (hilbertTransform k η)
  let α := reconstructXiInv k η y
  have hmono : StrictMono φ := reconstructXi_strictMono hη hgraph
  have hφα : φ α = y := reconstructXi_reconstructXiInv hη hgraph y
  have hlo : φ (α - ε) < y := hφα ▸ hmono (by linarith)
  have hhi : y < φ (α + ε) := hφα ▸ hmono (by linarith)
  refine ⟨min (y - φ (α - ε)) (φ (α + ε) - y), lt_min (by linarith) (by linarith), ?_⟩
  intro y' hy'
  rw [Real.dist_eq, abs_lt] at hy' ⊢
  have h1 : φ (α - ε) < φ (reconstructXiInv k η y') := by
    rw [show φ (reconstructXiInv k η y') = y' from reconstructXi_reconstructXiInv hη hgraph y']
    linarith [min_le_left (y - φ (α - ε)) (φ (α + ε) - y)]
  have h2 : φ (reconstructXiInv k η y') < φ (α + ε) := by
    rw [show φ (reconstructXiInv k η y') = y' from reconstructXi_reconstructXiInv hη hgraph y']
    linarith [min_le_right (y - φ (α - ε)) (φ (α + ε) - y)]
  have hlo' : α - ε < reconstructXiInv k η y' := hmono.lt_iff_lt.mp h1
  have hhi' : reconstructXiInv k η y' < α + ε := hmono.lt_iff_lt.mp h2
  constructor <;> linarith

private lemma hasDerivAt_reconstructXiInv {k : ℝ} {η : Torus2 → ℝ}
    (hη : IsSmoothTorus2 η)
    (hgraph : ∀ x : Torus2, -1 < dirDeriv k (hilbertTransform k η) x) (α : ℝ) :
    HasDerivAt (reconstructXiInv k η)
      (deriv (reconstructXi k (hilbertTransform k η)) α)⁻¹
      (reconstructXi k (hilbertTransform k η) α) := by
  have hψ_at : reconstructXiInv k η (reconstructXi k (hilbertTransform k η) α) = α :=
    reconstructXiInv_reconstructXi hη hgraph α
  have hderiv := hasDerivAt_reconstructXi (k := k) hη α
  have hderiv' : HasDerivAt (reconstructXi k (hilbertTransform k η))
      (deriv (reconstructXi k (hilbertTransform k η)) α)
      (reconstructXiInv k η (reconstructXi k (hilbertTransform k η) α)) := by
    rw [hψ_at]
    exact hderiv.differentiableAt.hasDerivAt
  have hne : deriv (reconstructXi k (hilbertTransform k η)) α ≠ 0 := by
    rw [hderiv.deriv]
    linarith [hgraph ((α : Circle2Pi), ((k * α : ℝ) : Circle2Pi))]
  have hinv : ∀ᶠ y in 𝓝 (reconstructXi k (hilbertTransform k η) α),
      reconstructXi k (hilbertTransform k η) (reconstructXiInv k η y) = y :=
    Eventually.of_forall (reconstructXi_reconstructXiInv hη hgraph)
  exact HasDerivAt.of_local_left_inverse
    (continuousAt_reconstructXiInv hη hgraph _) hderiv' hne hinv

private lemma etaPhys1D_eq_comp_inv {k : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (hgraph : ∀ x : Torus2, -1 < dirDeriv k (hilbertTransform k η) x) (y : ℝ) :
    etaPhys1D k η y = extract1D k η (reconstructXiInv k η y) := by
  have hy : reconstructXi k (hilbertTransform k η) (reconstructXiInv k η y) = y :=
    reconstructXi_reconstructXiInv hη hgraph y
  conv_lhs => rw [← hy]
  exact etaPhys1D_reconstructXi hη hgraph (reconstructXiInv k η y)

theorem hasDerivAt_etaPhys1D {k : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (hgraph : ∀ x : Torus2, -1 < dirDeriv k (hilbertTransform k η) x) (α : ℝ) :
    HasDerivAt (etaPhys1D k η)
      (deriv (extract1D k η) α / deriv (reconstructXi k (hilbertTransform k η)) α)
      (reconstructXi k (hilbertTransform k η) α) := by
  have hψ_at : reconstructXiInv k η (reconstructXi k (hilbertTransform k η) α) = α :=
    reconstructXiInv_reconstructXi hη hgraph α
  have hη_diff : DifferentiableAt ℝ (torusLift η) (α, k * α) :=
    hη.contDiff.differentiable (by simp) (α, k * α)
  have hη_deriv : HasDerivAt (extract1D k η) (deriv (extract1D k η) α)
      (reconstructXiInv k η (reconstructXi k (hilbertTransform k η) α)) := by
    rw [hψ_at]
    exact (hasDerivAt_extract1D k η α hη_diff).differentiableAt.hasDerivAt
  have hcomp := hη_deriv.comp (reconstructXi k (hilbertTransform k η) α)
    (hasDerivAt_reconstructXiInv hη hgraph α)
  have heq : etaPhys1D k η = (extract1D k η) ∘ (reconstructXiInv k η) :=
    funext (etaPhys1D_eq_comp_inv hη hgraph)
  rw [heq, div_eq_mul_inv]
  exact hcomp

private lemma hasDerivAt_deriv_extract1D {k : ℝ} {f : Torus2 → ℝ} (hf : IsSmoothTorus2 f)
    (α : ℝ) :
    HasDerivAt (deriv (extract1D k f)) (deriv (deriv (extract1D k f)) α) α := by
  have hfun : deriv (extract1D k f) = extract1D k (dirDeriv k f) := by
    ext t
    exact (extract1D_dirDeriv_eq_deriv k f t (hf.contDiff.differentiable (by simp) (t, k * t))).symm
  have hdf : IsSmoothTorus2 (dirDeriv k f) := hf.dirDeriv k
  have hdiff : DifferentiableAt ℝ (torusLift (dirDeriv k f)) (α, k * α) :=
    hdf.contDiff.differentiable (by simp) (α, k * α)
  have hd := hasDerivAt_extract1D k (dirDeriv k f) α hdiff
  rw [← hfun] at hd
  exact hd.differentiableAt.hasDerivAt

private lemma hasDerivAt_deriv_reconstructXi {k : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (α : ℝ) :
    HasDerivAt (deriv (reconstructXi k (hilbertTransform k η)))
      (deriv (deriv (reconstructXi k (hilbertTransform k η))) α) α := by
  have hξ : IsSmoothTorus2 (hilbertTransform k η) := hη.hilbertTransform k
  have hfun : deriv (reconstructXi k (hilbertTransform k η)) =
      fun t : ℝ ↦ 1 + extract1D k (dirDeriv k (hilbertTransform k η)) t := by
    ext t
    rw [extract1D_apply]
    exact (hasDerivAt_reconstructXi (k := k) hη t).deriv
  have hdξ : IsSmoothTorus2 (dirDeriv k (hilbertTransform k η)) := hξ.dirDeriv k
  have hdiff : DifferentiableAt ℝ (torusLift (dirDeriv k (hilbertTransform k η))) (α, k * α) :=
    hdξ.contDiff.differentiable (by simp) (α, k * α)
  have hd := (hasDerivAt_extract1D k (dirDeriv k (hilbertTransform k η)) α hdiff).const_add 1
  rw [← hfun] at hd
  exact hd.differentiableAt.hasDerivAt

theorem hasDerivAt_deriv_etaPhys1D {k : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (hgraph : ∀ x : Torus2, -1 < dirDeriv k (hilbertTransform k η) x) (α : ℝ) :
    HasDerivAt (deriv (etaPhys1D k η))
      ((deriv (reconstructXi k (hilbertTransform k η)) α *
          deriv (deriv (extract1D k η)) α -
        deriv (extract1D k η) α *
          deriv (deriv (reconstructXi k (hilbertTransform k η))) α) /
        (deriv (reconstructXi k (hilbertTransform k η)) α) ^ 3)
      (reconstructXi k (hilbertTransform k η) α) := by
  let ξ := hilbertTransform k η
  let ψ := reconstructXiInv k η
  have hψ_at : ψ (reconstructXi k ξ α) = α := reconstructXiInv_reconstructXi hη hgraph α
  have hψ_deriv := hasDerivAt_reconstructXiInv hη hgraph α
  have hnum0 := hasDerivAt_deriv_extract1D hη (k := k) α
  rw [← hψ_at] at hnum0
  have hnum := hnum0.comp (reconstructXi k ξ α) hψ_deriv
  have hden0 := hasDerivAt_deriv_reconstructXi hη (k := k) α
  rw [← hψ_at] at hden0
  have hden := hden0.comp (reconstructXi k ξ α) hψ_deriv
  have hre_deriv := hasDerivAt_reconstructXi (k := k) hη α
  have hpos : 0 < deriv (reconstructXi k ξ) α := by
    rw [hre_deriv.deriv]
    linarith [hgraph ((α : Circle2Pi), ((k * α : ℝ) : Circle2Pi))]
  have hne : deriv (reconstructXi k ξ) (ψ (reconstructXi k ξ α)) ≠ 0 := by
    rw [hψ_at]
    exact hpos.ne'
  have hdiv := hnum.div hden hne
  have heq : deriv (etaPhys1D k η) =
      fun y : ℝ ↦ deriv (extract1D k η) (ψ y) / deriv (reconstructXi k ξ) (ψ y) := by
    ext y
    have hy : reconstructXi k ξ (ψ y) = y := reconstructXi_reconstructXiInv hη hgraph y
    have h1 := (hasDerivAt_etaPhys1D hη hgraph (ψ y)).deriv
    rw [hy] at h1
    exact h1
  change HasDerivAt
    (fun y ↦ deriv (extract1D k η) (ψ y) / deriv (reconstructXi k ξ) (ψ y)) _ _ at hdiv
  rw [← heq] at hdiv
  refine hdiv.congr_deriv ?_
  simp only [Function.comp_apply, hψ_at]
  have hne' : deriv (reconstructXi k ξ) α ≠ 0 := hpos.ne'
  field_simp [hne']

theorem kappaPhys1D_eq_graph_curvature {k : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (hgraph : ∀ x : Torus2, -1 < dirDeriv k (hilbertTransform k η) x) (x : ℝ) :
    kappaPhys1D k η x =
      deriv (deriv (etaPhys1D k η)) x /
        (1 + (deriv (etaPhys1D k η) x) ^ 2) ^ ((3 : ℝ) / 2) := by
  obtain ⟨α, rfl⟩ := (reconstructXi_bijective hη hgraph).surjective x
  have hξ : IsSmoothTorus2 (hilbertTransform k η) := hη.hilbertTransform k
  have hη_diff : DifferentiableAt ℝ (torusLift η) (α, k * α) :=
    hη.contDiff.differentiable (by simp) (α, k * α)
  have hdη : IsSmoothTorus2 (dirDeriv k η) := hη.dirDeriv k
  have hdη_diff : DifferentiableAt ℝ (torusLift (dirDeriv k η)) (α, k * α) :=
    hdη.contDiff.differentiable (by simp) (α, k * α)
  have hdξ : IsSmoothTorus2 (dirDeriv k (hilbertTransform k η)) := hξ.dirDeriv k
  have hdξ_diff : DifferentiableAt ℝ (torusLift (dirDeriv k (hilbertTransform k η))) (α, k * α) :=
    hdξ.contDiff.differentiable (by simp) (α, k * α)
  have hA_eq : 1 + dirDeriv k (hilbertTransform k η) ((α : Circle2Pi), ((k * α : ℝ) : Circle2Pi)) =
      deriv (reconstructXi k (hilbertTransform k η)) α :=
    (hasDerivAt_reconstructXi hη α).deriv.symm
  have hB_eq : dirDeriv k η ((α : Circle2Pi), ((k * α : ℝ) : Circle2Pi)) =
      deriv (extract1D k η) α := by
    rw [← extract1D_apply k (dirDeriv k η) α]
    exact extract1D_dirDeriv_eq_deriv k η α hη_diff
  have hB'_eq : dirDeriv k (dirDeriv k η) ((α : Circle2Pi), ((k * α : ℝ) : Circle2Pi)) =
      deriv (deriv (extract1D k η)) α := by
    have hfun : deriv (extract1D k η) = extract1D k (dirDeriv k η) := by
      ext t
      exact (extract1D_dirDeriv_eq_deriv k η t
        (hη.contDiff.differentiable (by simp) (t, k * t))).symm
    rw [hfun, ← extract1D_apply k (dirDeriv k (dirDeriv k η)) α]
    exact extract1D_dirDeriv_eq_deriv k (dirDeriv k η) α hdη_diff
  have hA'_eq : dirDeriv k (dirDeriv k (hilbertTransform k η))
        ((α : Circle2Pi), ((k * α : ℝ) : Circle2Pi)) =
      deriv (deriv (reconstructXi k (hilbertTransform k η))) α := by
    have hfun : deriv (reconstructXi k (hilbertTransform k η)) =
        fun t : ℝ ↦ 1 + extract1D k (dirDeriv k (hilbertTransform k η)) t := by
      ext t
      rw [extract1D_apply]
      exact (hasDerivAt_reconstructXi (k := k) hη t).deriv
    rw [hfun]
    have hd := (hasDerivAt_extract1D k (dirDeriv k (hilbertTransform k η)) α hdξ_diff).const_add 1
    rw [← dirDeriv_apply] at hd
    exact hd.deriv.symm
  have hA_pos : 0 < deriv (reconstructXi k (hilbertTransform k η)) α := by
    rw [← hA_eq]
    linarith [hgraph ((α : Circle2Pi), ((k * α : ℝ) : Circle2Pi))]
  have h1_deriv : deriv (etaPhys1D k η) (reconstructXi k (hilbertTransform k η) α) =
      deriv (extract1D k η) α / deriv (reconstructXi k (hilbertTransform k η)) α :=
    (hasDerivAt_etaPhys1D hη hgraph α).deriv
  have h2_deriv : deriv (deriv (etaPhys1D k η)) (reconstructXi k (hilbertTransform k η) α) =
      (deriv (reconstructXi k (hilbertTransform k η)) α * deriv (deriv (extract1D k η)) α -
        deriv (extract1D k η) α * deriv (deriv (reconstructXi k (hilbertTransform k η))) α) /
        (deriv (reconstructXi k (hilbertTransform k η)) α) ^ 3 :=
    (hasDerivAt_deriv_etaPhys1D hη hgraph α).deriv
  rw [kappaPhys1D_reconstructXi hη hgraph α, extract1D_apply, surfaceCurvature_def,
    surfaceArclengthSq_def, hA_eq, hB_eq, hB'_eq, hA'_eq, h1_deriv, h2_deriv]
  set A := deriv (reconstructXi k (hilbertTransform k η)) α
  set B := deriv (extract1D k η) α
  set A' := deriv (deriv (reconstructXi k (hilbertTransform k η))) α
  set B' := deriv (deriv (extract1D k η)) α
  have hA_pos' : 0 < A := hA_pos
  have hJ_pos : 0 < A ^ 2 + B ^ 2 := by positivity
  have hA2_pos : 0 < A ^ 2 := by positivity
  have hdiv_sq : 1 + (B / A) ^ 2 = (A ^ 2 + B ^ 2) / A ^ 2 := by
    field_simp [hA_pos'.ne']
  rw [hdiv_sq, Real.div_rpow hJ_pos.le hA2_pos.le]
  have hrpow3 : (A ^ 2) ^ ((3 : ℝ) / 2) = A ^ 3 := by
    rw [← Real.rpow_natCast A 2, ← Real.rpow_mul hA_pos'.le]
    norm_num
  rw [hrpow3]
  have hJ_rpow_ne : (A ^ 2 + B ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hJ_pos _).ne'
  have hA3_ne : A ^ 3 ≠ 0 := pow_ne_zero 3 hA_pos'.ne'
  field_simp [hJ_rpow_ne, hA3_ne]

/-! ### Section 4: Intended-Domain Non-Vacuity Witness -/

private lemma dirDeriv_hilbertTransform_sampleWaveProfile (k a α₁ α₂ : ℝ) :
    dirDeriv k (hilbertTransform k (sampleWaveProfile a)) ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) =
      a * Real.cos α₁ := by
  have hξ_coe : ∀ u v : ℝ,
      hilbertTransform k (sampleWaveProfile a) ((u : Circle2Pi), (v : Circle2Pi)) =
        a * Real.sin u := by
    intro u v
    rw [hilbertTransform_sampleWaveProfile, fourier_coe_apply]
    push_cast
    have hpi : (2 * (π : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hexp : 2 * (π : ℂ) * Complex.I * (1 : ℂ) * u / (2 * π) = u * Complex.I := by
      field_simp
    rw [hexp, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  rw [dirDeriv_apply, partialAlpha1_def, partialAlpha2_def, smul_eq_mul]
  have h1 : (fun t : ℝ ↦ hilbertTransform k (sampleWaveProfile a)
      ((α₁ : Circle2Pi) + (t : Circle2Pi), (α₂ : Circle2Pi))) =
      fun t : ℝ ↦ a * Real.sin (α₁ + t) := by
    ext t
    rw [← AddCircle.coe_add, hξ_coe]
  have h2 : (fun t : ℝ ↦ hilbertTransform k (sampleWaveProfile a)
      ((α₁ : Circle2Pi), (α₂ : Circle2Pi) + (t : Circle2Pi))) =
      fun _ : ℝ ↦ a * Real.sin α₁ := by
    ext t
    rw [← AddCircle.coe_add, hξ_coe]
  rw [h1, h2, deriv_const, mul_zero, add_zero]
  have hd0 : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id 0
  have hd1 : HasDerivAt (fun t : ℝ ↦ a * Real.sin (α₁ + t)) (a * Real.cos α₁) 0 := by
    convert (hd0.const_add α₁).sin.const_mul a using 1
    simp only [add_zero, mul_one]
  exact hd1.deriv

/-- Intended-domain non-vacuity witness for the graph transformation at the irrational wavenumber
ratio `k = 1 / √2` and smooth wave profile `η = sampleWaveProfile (1 / 4)`. -/
theorem graphFormulation_nonvacuity_witness :
    let k : ℝ := 1 / Real.sqrt 2
    let η : Torus2 → ℝ := sampleWaveProfile (1 / 4)
    Irrational k ∧ 0 < k ∧ IsSmoothTorus2 η ∧ η ≠ 0 ∧
      (∀ x : Torus2, -1 < dirDeriv k (hilbertTransform k η) x) ∧
      (∀ x : Torus2, surfaceArclengthSq k η x ≠ 0) := by
  intro k η
  have hk_irr : Irrational k := by
    rw [show k = (Real.sqrt 2)⁻¹ by simp [k]]
    exact irrational_sqrt_two.inv
  have hk_pos : 0 < k := by positivity
  have hη_smooth : IsSmoothTorus2 η := sampleWaveProfile_smooth (1 / 4)
  have hη_ne : η ≠ 0 := sampleWaveProfile_ne_zero (by norm_num)
  have hgraph : ∀ x : Torus2, -1 < dirDeriv k (hilbertTransform k η) x := by
    intro x
    rcases x with ⟨x₁, x₂⟩
    obtain ⟨α₁, rfl⟩ := QuotientAddGroup.mk_surjective x₁
    obtain ⟨α₂, rfl⟩ := QuotientAddGroup.mk_surjective x₂
    rw [dirDeriv_hilbertTransform_sampleWaveProfile]
    have hcos : -1 ≤ Real.cos α₁ := Real.neg_one_le_cos α₁
    linarith
  have hJ : ∀ x : Torus2, surfaceArclengthSq k η x ≠ 0 :=
    fun x ↦ (surfaceArclengthSq_sampleWaveProfile_pos k (by norm_num) (by norm_num) x).ne'
  exact ⟨hk_irr, hk_pos, hη_smooth, hη_ne, hgraph, hJ⟩

end Papers.arxiv_2208_05954
