module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sundar Ganesh, Fabio Nobile,
   "Gradient-based optimisation of the conditional-value-at-risk using the multi-level Monte
   Carlo method", arXiv:2210.03485, https://arxiv.org/abs/2210.03485, DOI:
   https://doi.org/10.1016/j.jcp.2023.112523. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetTrace
public import Papers.arxiv_2210_03485.ProblemFormulation
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Pollutant Transport Geometry, Mixed-BC PDE, and Random Velocity Laws (`arXiv:2210.03485`)

Formalizes the unit-square geometry, Dirichlet/Neumann boundary partition, polyhedral facet
correspondence, divergence-free random velocity field and uniform laws, five-Gaussian source and
nine-well controlled Gaussian sink, multilevel mesh hierarchy, classical and Sobolev $H^1$ weak
advection-diffusion PDE formulations with mixed homogeneous Dirichlet-Neumann boundary conditions,
classical-to-weak equivalence, and affine PDE superposition from Section 5.2
(`sections/numerical_results.tex`, lines 173–271, 289, and
Table 1) of Sundar Ganesh and Fabio Nobile (`arXiv:2210.03485v4`, *J. Comput. Phys.* 495,
112523, 2023).

## Main declarations

* **Domain & polyhedral correspondence**: `pollutantDomain`, `pollutantUnitSquare`,
  `pollutantBoundary`, `pollutantDirichletBoundary`, `pollutantNeumannBoundary`,
  `pollutantOpens`, `coe_pollutantOpens`, `pollutantDirichletFacet`,
  `disjoint_pollutantDirichlet_neumann`, `pollutantDirichlet_union_neumann`,
  `volume_pollutantDomain`.
* **Velocity, uniform laws & parameter checks**: `pollutantVelocity`, `pollutantVelocityFDeriv`,
  `hasFDerivAt_pollutantVelocity`, `div_pollutantVelocity_eq_zero`, `pollutantParamLawA`,
  `pollutantParamLawBLiteral`, `pollutantParamLawB`, `pollutantParamProductLaw`,
  `not_isProbabilityMeasure_pollutantParamLawBLiteral`, `integral_pollutantParamLawA`,
  `integral_pollutantParamLawB`, `not_mean_conditions_fig5`.
* **Source, sink & mesh scaling**: `pollutantSource`, `pollutantSource_pos`,
  `continuous_pollutantSource`, `pollutantSinkCenter`, `pollutantSink`, `pollutantSink_add`,
  `pollutantSink_smul`, `hasFDerivAt_pollutantSink_z`, `pollutantMeshSize`,
  `not_pollutantMeshSize_eq_inv_sqrt_pow`.
* **Mixed-BC advection-diffusion PDE & superposition**: `pollutantPrincipalCoeff`,
  `IsPollutantClassicalSol`, `IsPollutantWeakSol`, `isPollutantClassicalSol_to_weak`,
  `isPollutantWeakSol_superposition`, `isPollutantClassicalSol_superposition`.

## Source correspondence & formalization notes

* `sections/numerical_results.tex`: domain $D = (0, 1)^2$ and
  $\partial D = \Gamma_d \cup \Gamma_n$ (lines 176–186); PDE and mixed BCs (lines 179–187);
  velocity (line 190) and random parameters (line 194); source (line 197) and
  `\label{tab:source_params}`; sink (line 203); mesh scaling (line 232); Figure 5 mean conditions
  (lines 270, 289).
* Line 194 prints $b \sim \mathcal{U}[3.95, 3.05]$ with inverted endpoints; lines 270 and 289 state
  mean values $a(\omega) = 4, b(\omega) = 5$ outside $[4.95, 5.05] \times [3.05, 3.95]$; line 232
  states $32 \cdot 2^{l/2}$ elements/side yields $h_l = h_0 2^{-l}$. Compiling disproofs and
  repaired uniform laws are proved in Sections 2 and 3.
-/

public section
noncomputable section

namespace Papers.arxiv_2210_03485

open Bornology Filter InnerProductSpace MeasureTheory Module ProbabilityTheory Set TauCeti
  TopologicalSpace Topology
open scoped ENNReal Gradient InnerProductSpace Laplacian RealInnerProductSpace

/-! ### 1. Unit-square domain, boundary partition, and polyhedral facet identification -/

section DomainGeometry
local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-- Open unit-square domain `D = (0, 1) × (0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def pollutantDomain : Set Euc(2) := {x | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1}
lemma pollutantDomain_def :
    pollutantDomain = {x : Euc(2) | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1} := by rfl
@[simp, grind =] lemma mem_pollutantDomain {x : Euc(2)} :
    x ∈ pollutantDomain ↔ x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1 := by rfl

/-- Closed unit square `[0, 1] × [0, 1]` in `EuclideanSpace ℝ (Fin 2)`. -/
def pollutantUnitSquare : Set Euc(2) := {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1}
lemma pollutantUnitSquare_def :
    pollutantUnitSquare = {x : Euc(2) | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1} := by rfl
@[simp, grind =] lemma mem_pollutantUnitSquare {x : Euc(2)} :
    x ∈ pollutantUnitSquare ↔ x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1 := by rfl

/-- Topological boundary `∂D = [0, 1]² \ (0, 1)²` of `pollutantDomain`. -/
def pollutantBoundary : Set Euc(2) := pollutantUnitSquare \ pollutantDomain
lemma pollutantBoundary_def : pollutantBoundary = pollutantUnitSquare \ pollutantDomain := by rfl
@[simp, grind =] lemma mem_pollutantBoundary {x : Euc(2)} :
    x ∈ pollutantBoundary ↔ x ∈ pollutantUnitSquare ∧ x ∉ pollutantDomain := by rfl

/-- Homogeneous Dirichlet inflow boundary `Γ_d = {0} × (0, 1)`. -/
def pollutantDirichletBoundary : Set Euc(2) := {x | x 0 = 0 ∧ x 1 ∈ Set.Ioo 0 1}
lemma pollutantDirichletBoundary_def :
    pollutantDirichletBoundary = {x : Euc(2) | x 0 = 0 ∧ x 1 ∈ Set.Ioo 0 1} := by rfl
@[simp, grind =] lemma mem_pollutantDirichletBoundary {x : Euc(2)} :
    x ∈ pollutantDirichletBoundary ↔ x 0 = 0 ∧ x 1 ∈ Set.Ioo 0 1 := by rfl

/-- Homogeneous Neumann boundary `Γ_n = ∂D \ Γ_d`. -/
def pollutantNeumannBoundary : Set Euc(2) := pollutantBoundary \ pollutantDirichletBoundary
lemma pollutantNeumannBoundary_def :
    pollutantNeumannBoundary = pollutantBoundary \ pollutantDirichletBoundary := by rfl
@[simp, grind =] lemma mem_pollutantNeumannBoundary {x : Euc(2)} :
    x ∈ pollutantNeumannBoundary ↔ x ∈ pollutantBoundary ∧ x ∉ pollutantDirichletBoundary := by rfl

private lemma pollutantDirichlet_subset_boundary :
    pollutantDirichletBoundary ⊆ pollutantBoundary := fun x hx ↦ by
  rw [mem_pollutantDirichletBoundary] at hx
  rw [mem_pollutantBoundary, mem_pollutantUnitSquare, mem_pollutantDomain]
  exact ⟨⟨by simp [hx.1], ⟨hx.2.1.le, hx.2.2.le⟩⟩, fun hd ↦ by linarith [hx.1, hd.1.1]⟩

/-- Disjointness of the Dirichlet and Neumann boundary segments `Γ_d` and `Γ_n`. -/
theorem disjoint_pollutantDirichlet_neumann :
    Disjoint pollutantDirichletBoundary pollutantNeumannBoundary := by
  rw [pollutantNeumannBoundary_def]; exact Set.disjoint_sdiff_right

/-- Partition identity `Γ_d ∪ Γ_n = ∂D`. -/
theorem pollutantDirichlet_union_neumann :
    pollutantDirichletBoundary ∪ pollutantNeumannBoundary = pollutantBoundary := by
  rw [pollutantNeumannBoundary_def]; exact Set.union_sdiff_cancel pollutantDirichlet_subset_boundary

/-- The two-dimensional Lebesgue measure of `pollutantDomain` equals `1`. -/
theorem volume_pollutantDomain : volume pollutantDomain = 1 := by
  have heq : pollutantDomain = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
      (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [mem_pollutantDomain, Fin.forall_fin_two]
  rw [heq, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet), Real.volume_pi_Ioo]
  simp

/-- Canonical polyhedral `Opens (EuclideanSpace ℝ (Fin 2))` presentation of `(0, 1)²` from
`TauCeti.openPolyhedronOpens`. -/
abbrev pollutantOpens : Opens Euc(2) :=
  openPolyhedronOpens (unitCubeNormal 2) (unitCubeThreshold 2)

/-- Coercion of `pollutantOpens` to `Set (EuclideanSpace ℝ (Fin 2))` equals `pollutantDomain`. -/
theorem coe_pollutantOpens : (pollutantOpens : Set Euc(2)) = pollutantDomain := by
  ext x
  rw [coe_openPolyhedronOpens, openPolyhedron_unitCube, mem_ofPred_eq, Fin.forall_fin_two,
    mem_pollutantDomain]
  rfl

/-- Boundedness and nonemptiness of the unit-cube open polyhedron `(0, 1)²`. -/
theorem nonempty_and_isBounded_pollutantDomain :
    (openPolyhedron (unitCubeNormal 2) (unitCubeThreshold 2)).Nonempty ∧
      IsBounded (openPolyhedron (unitCubeNormal 2) (unitCubeThreshold 2)) :=
  nonempty_and_isBounded_openPolyhedron_unitCube 2

/-- Compactness of `closure pollutantDomain` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_closure_pollutantDomain : IsCompact (closure pollutantDomain) := by
  have hbdd : IsBounded pollutantDomain := by
    simpa only [← coe_pollutantOpens, coe_openPolyhedronOpens] using
      nonempty_and_isBounded_pollutantDomain.2
  exact hbdd.isCompact_closure

/-- Polyhedral facet index `Sum.inr 0` corresponding to the closed inflow boundary
`{0} × [0, 1]`. -/
def pollutantDirichletFacetIdx : Fin 2 ⊕ Fin 2 := Sum.inr 0
lemma pollutantDirichletFacetIdx_def :
    pollutantDirichletFacetIdx = (Sum.inr 0 : Fin 2 ⊕ Fin 2) := by rfl

/-- Closed Dirichlet inflow facet `polyhedronFacet (unitCubeNormal 2) (unitCubeThreshold 2) (inr 0)`
equal to `{0} × [0, 1]`. -/
def pollutantDirichletFacet : Set Euc(2) :=
  polyhedronFacet (unitCubeNormal 2) (unitCubeThreshold 2) pollutantDirichletFacetIdx
lemma pollutantDirichletFacet_def : pollutantDirichletFacet =
    polyhedronFacet (unitCubeNormal 2) (unitCubeThreshold 2) pollutantDirichletFacetIdx := by rfl

private lemma unitCubeNormal_inr (k : Fin 2) :
    unitCubeNormal 2 (Sum.inr k) = -EuclideanSpace.single k 1 := rfl

private lemma unitCubeThreshold_inr (k : Fin 2) :
    unitCubeThreshold 2 (Sum.inr k) = 0 := rfl

/-- Pointwise characterization `x ∈ pollutantDirichletFacet ↔ x 0 = 0 ∧ x 1 ∈ [0, 1]`. -/
@[simp, grind =] theorem mem_pollutantDirichletFacet {x : Euc(2)} :
    x ∈ pollutantDirichletFacet ↔ x 0 = 0 ∧ x 1 ∈ Set.Icc 0 1 := by
  rw [pollutantDirichletFacet_def, pollutantDirichletFacetIdx_def,
    polyhedronFacet_eq_closedPolyhedron_inter nonempty_and_isBounded_pollutantDomain.1,
    Set.mem_inter_iff, closedPolyhedron_unitCube, mem_ofPred_eq, Fin.forall_fin_two,
    mem_polyhedronHyperplane_iff, unitCubeNormal_inr, unitCubeThreshold_inr]
  simp only [inner_neg_right, EuclideanSpace.inner_single_right, one_mul, neg_eq_zero, Set.mem_Icc]
  refine ⟨fun ⟨⟨_, h1⟩, h0⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨⟨?_, h1⟩, h0⟩⟩
  rw [h0]; exact ⟨le_rfl, zero_le_one⟩

/-- The Dirichlet boundary `Γ_d = {0} × (0, 1)` sits inside `pollutantDirichletFacet` and differs
from it only at the two corners `(0, 0)` and `(0, 1)`. -/
theorem pollutantDirichletBoundary_subset_facet :
    pollutantDirichletBoundary ⊆ pollutantDirichletFacet := fun _ hx ↦
  mem_pollutantDirichletFacet.mpr ⟨hx.1, hx.2.1.le, hx.2.2.le⟩

/-- The corner difference `pollutantDirichletFacet \ pollutantDirichletBoundary` is finite, hence
has `1`-dimensional Euclidean Hausdorff measure zero. -/
theorem hausdorff_pollutantDirichletFacet_diff_boundary :
    (μHE[1] : Measure Euc(2)) (pollutantDirichletFacet \ pollutantDirichletBoundary) = 0 := by
  let c0 : Euc(2) := WithLp.toLp 2 ![0, 0]
  let c1 : Euc(2) := WithLp.toLp 2 ![0, 1]
  have hsub : pollutantDirichletFacet \ pollutantDirichletBoundary ⊆ ({c0, c1} : Set Euc(2)) := by
    intro x ⟨hf, hb⟩
    rw [mem_pollutantDirichletFacet] at hf
    rw [mem_pollutantDirichletBoundary] at hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have hnot : ¬ (0 < x 1 ∧ x 1 < 1) := fun hlt ↦ hb ⟨hf.1, hlt⟩
    rcases eq_or_lt_of_le hf.2.1 with h10 | h10
    · left; ext i; fin_cases i
      · simpa [c0] using hf.1
      · simpa [c0] using h10.symm
    · right
      have h11 : x 1 = 1 := le_antisymm hf.2.2 (not_lt.mp fun hlt ↦ hnot ⟨h10, hlt⟩)
      ext i; fin_cases i
      · simpa [c1] using hf.1
      · simpa [c1] using h11
  have hnull : (μHE[1] : Measure Euc(2)) ({c0, c1} : Set Euc(2)) = 0 := by
    have hs : ∀ p : Euc(2), (μHE[1] : Measure Euc(2)) {p} = 0 := fun p ↦ by
      rw [Measure.euclideanHausdorffMeasure_eq_zero_iff]
      rcases Measure.hausdorffMeasure_zero_or_top (by norm_num : (0 : ℝ) < (1 : ℕ))
          ({p} : Set Euc(2)) with h0 | htop
      · simpa using h0
      · exfalso
        have hlt : μH[0] ({p} : Set Euc(2)) < ⊤ := by
          rw [Measure.hausdorffMeasure_zero_singleton]; exact ENNReal.one_lt_top
        exact hlt.ne htop
    rw [Set.insert_eq]
    exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans_eq (by rw [hs c0, hs c1, add_zero]))
  exact measure_mono_null hsub hnull

/-- The closed Dirichlet facet `{0} × [0, 1]` and open Dirichlet segment `{0} × (0, 1)` coincide
`μHE[1]`-almost everywhere. -/
theorem pollutantDirichletFacet_ae_eq_boundary :
    (pollutantDirichletFacet : Set Euc(2)) =ᵐ[(μHE[1] : Measure Euc(2))]
      pollutantDirichletBoundary := by
  refine ae_iff.mpr ?_
  have heq : {x : Euc(2) | ¬ (x ∈ pollutantDirichletFacet ↔ x ∈ pollutantDirichletBoundary)} =
      pollutantDirichletFacet \ pollutantDirichletBoundary := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    exact ⟨fun h ↦ by
        by_cases hf : x ∈ pollutantDirichletFacet
        · exact ⟨hf, fun hb ↦ h ⟨fun _ ↦ hb, fun _ ↦ hf⟩⟩
        · exact False.elim (h ⟨fun h0 ↦ absurd h0 hf,
            fun h0 ↦ absurd (pollutantDirichletBoundary_subset_facet h0) hf⟩),
      fun ⟨hf, hb⟩ hiff ↦ hb (hiff.mp hf)⟩
  rw [heq]
  exact hausdorff_pollutantDirichletFacet_diff_boundary

/-- The boundary `frontier pollutantDomain` equals `pollutantBoundary`. -/
theorem frontier_pollutantDomain_eq : frontier pollutantDomain = pollutantBoundary := by
  have heq : pollutantDomain = openPolyhedron (unitCubeNormal 2) (unitCubeThreshold 2) := by
    rw [← coe_openPolyhedronOpens, coe_pollutantOpens]
  rw [heq, (isOpen_openPolyhedron _ _).frontier_eq,
    closure_openPolyhedron_eq_closedPolyhedron nonempty_and_isBounded_pollutantDomain.1,
    closedPolyhedron_unitCube, ← heq, pollutantBoundary_def]
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq, Fin.forall_fin_two, Set.mem_Icc,
    mem_pollutantUnitSquare, mem_pollutantDomain, Set.mem_Ioo]

/-- Every open facet `openPolyhedronFacet ... i` for `i ≠ pollutantDirichletFacetIdx` lies
strictly inside `pollutantNeumannBoundary`. -/
theorem openPolyhedronFacet_ne_dirichlet_subset_neumann {i : Fin 2 ⊕ Fin 2}
    (hi : i ≠ pollutantDirichletFacetIdx) :
    openPolyhedronFacet (unitCubeNormal 2) (unitCubeThreshold 2) i ⊆ pollutantNeumannBoundary := by
  intro x hx
  have hfr : x ∈ frontier pollutantDomain := by
    rw [← coe_pollutantOpens, coe_openPolyhedronOpens]; exact hx.1
  rw [frontier_pollutantDomain_eq] at hfr
  refine ⟨hfr, fun hxd ↦ ?_⟩
  have hstrict := hx.2.2 pollutantDirichletFacetIdx hi.symm
  rw [pollutantDirichletFacetIdx_def, unitCubeNormal_inr, unitCubeThreshold_inr] at hstrict
  simp only [inner_neg_right, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
    star_trivial, neg_lt_zero] at hstrict
  linarith [hxd.1]

end DomainGeometry

/-! ### 2. Divergence-free velocity field, random uniform laws, and Section 5.2 parameter checks -/

section VelocityField

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-- Affine advection velocity field `V(x) = (b - a x_1, a x_2)` on `EuclideanSpace ℝ (Fin 2)`. -/
def pollutantVelocity (a b : ℝ) (x : Euc(2)) : Euc(2) := WithLp.toLp 2 ![b - a * x 0, a * x 1]
lemma pollutantVelocity_def (a b : ℝ) (x : Euc(2)) :
    pollutantVelocity a b x = WithLp.toLp 2 ![b - a * x 0, a * x 1] := by rfl
@[simp, grind =] lemma pollutantVelocity_apply_zero (a b : ℝ) (x : Euc(2)) :
    pollutantVelocity a b x 0 = b - a * x 0 := by rfl
@[simp, grind =] lemma pollutantVelocity_apply_one (a b : ℝ) (x : Euc(2)) :
    pollutantVelocity a b x 1 = a * x 1 := by rfl

/-- Constant spatial Jacobian operator `(δx_1, δx_2) ↦ (-a δx_1, a δx_2)` of `pollutantVelocity`. -/
def pollutantVelocityFDeriv (a : ℝ) : Euc(2) →L[ℝ] Euc(2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦
      match i with
      | 0 => (-a) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
      | 1 => a • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)
lemma pollutantVelocityFDeriv_def (a : ℝ) :
    pollutantVelocityFDeriv a = ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        match i with
        | 0 => (-a) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
        | 1 => a • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) := by rfl
@[simp, grind =] lemma pollutantVelocityFDeriv_apply_zero (a : ℝ) (δx : Euc(2)) :
    pollutantVelocityFDeriv a δx 0 = -a * δx 0 := by simp [pollutantVelocityFDeriv]
@[simp, grind =] lemma pollutantVelocityFDeriv_apply_one (a : ℝ) (δx : Euc(2)) :
    pollutantVelocityFDeriv a δx 1 = a * δx 1 := by simp [pollutantVelocityFDeriv]

/-- Continuity of `pollutantVelocity a b` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_pollutantVelocity (a b : ℝ) : Continuous (pollutantVelocity a b) := by
  rw [show pollutantVelocity a b = (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
      (fun x : Euc(2) ↦ ![b - a * x 0, a * x 1]) from funext fun _ ↦ rfl]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  rw [continuous_pi_iff]; intro i; fin_cases i <;> fun_prop

/-- Exact Fréchet derivative of `pollutantVelocity a b` at every `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_pollutantVelocity (a b : ℝ) (x : Euc(2)) :
    HasFDerivAt (pollutantVelocity a b) (pollutantVelocityFDeriv a) x := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := x)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := x)
  have hc0 : HasFDerivAt (fun y : Euc(2) ↦ b - a * y 0)
      ((-a) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) x := by
    simpa [sub_eq_add_neg, neg_mul] using (hp0.const_mul (-a)).const_add b
  have hpi : HasFDerivAt (fun y : Euc(2) ↦ ![b - a * y 0, a * y 1])
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        match i with
        | 0 => (-a) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
        | 1 => a • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact hc0; exact hp1.const_mul a]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi

/-- Exact divergence-freeness `∂_{x_1} V_1 + ∂_{x_2} V_2 = 0` and trace-zero spatial Jacobian of
`pollutantVelocity a b` for all `a, b : ℝ` and `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem div_pollutantVelocity_eq_zero (a b : ℝ) (x : Euc(2)) :
    deriv (fun s ↦ pollutantVelocity a b (WithLp.toLp 2 ![s, x 1]) 0) (x 0) +
        deriv (fun s ↦ pollutantVelocity a b (WithLp.toLp 2 ![x 0, s]) 1) (x 1) = 0 ∧
      (LinearMap.trace ℝ Euc(2)) (fderiv ℝ (pollutantVelocity a b) x).toLinearMap = 0 := by
  have hd0 : HasDerivAt (fun s : ℝ ↦ b - a * s) (-a) (x 0) := by
    simpa [sub_eq_add_neg, neg_mul] using ((hasDerivAt_id (x 0)).const_mul (-a)).const_add b
  have hd1 : HasDerivAt (fun s : ℝ ↦ a * s) a (x 1) := by
    simpa using (hasDerivAt_id (x 1)).const_mul a
  refine ⟨?_, ?_⟩
  · simp only [pollutantVelocity_apply_zero, pollutantVelocity_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hd0.deriv, hd1.deriv]; ring
  · rw [(hasFDerivAt_pollutantVelocity a b x).fderiv]
    let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [LinearMap.trace_eq_matrix_trace ℝ b2 (pollutantVelocityFDeriv a).toLinearMap,
      Matrix.trace_fin_two]
    simp [b2, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr]

/-- Uniform probability law for the random velocity coefficient `a ~ U[4.95, 5.05]`
(`sections/numerical_results.tex`, line 194). -/
def pollutantParamLawA : Measure ℝ := TauCeti.Probability.uniformMeasure 4.95 5.05
lemma pollutantParamLawA_def :
    pollutantParamLawA = TauCeti.Probability.uniformMeasure 4.95 5.05 := by rfl

/-- Literal uniform measure `uniformMeasure 3.95 3.05` printed in line 194 (`b ~ U[3.95, 3.05]`),
which degenerates to the zero measure due to inverted endpoints. -/
def pollutantParamLawBLiteral : Measure ℝ := TauCeti.Probability.uniformMeasure 3.95 3.05
lemma pollutantParamLawBLiteral_def :
    pollutantParamLawBLiteral = TauCeti.Probability.uniformMeasure 3.95 3.05 := by rfl

/-- Repaired uniform probability law for the random velocity coefficient `b ~ U[3.05, 3.95]` with
properly ordered interval endpoints. -/
def pollutantParamLawB : Measure ℝ := TauCeti.Probability.uniformMeasure 3.05 3.95
lemma pollutantParamLawB_def :
    pollutantParamLawB = TauCeti.Probability.uniformMeasure 3.05 3.95 := by rfl

/-- Product probability law `(a, b) ~ U[4.95, 5.05] × U[3.05, 3.95]` feeding
`pollutantVelocity p.1 p.2`. -/
def pollutantParamProductLaw : Measure (ℝ × ℝ) := pollutantParamLawA.prod pollutantParamLawB
lemma pollutantParamProductLaw_def :
    pollutantParamProductLaw = pollutantParamLawA.prod pollutantParamLawB := by rfl

/-- `pollutantParamLawA` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_pollutantParamLawA : IsProbabilityMeasure pollutantParamLawA :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)

/-- `pollutantParamLawB` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_pollutantParamLawB : IsProbabilityMeasure pollutantParamLawB :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)

/-- `pollutantParamProductLaw` is a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_pollutantParamProductLaw :
    IsProbabilityMeasure pollutantParamProductLaw := by
  have := isProbabilityMeasure_pollutantParamLawA
  have := isProbabilityMeasure_pollutantParamLawB
  rw [pollutantParamProductLaw_def]
  infer_instance

/-- Disproof of the literal Section 5.2 line 194 interval `b ~ U[3.95, 3.05]`: the inverted
interval has empty support, making `pollutantParamLawBLiteral` the zero measure rather than a
probability measure. -/
theorem not_isProbabilityMeasure_pollutantParamLawBLiteral :
    pollutantParamLawBLiteral = 0 ∧ ¬ IsProbabilityMeasure pollutantParamLawBLiteral := by
  have hzero : pollutantParamLawBLiteral = 0 :=
    TauCeti.Probability.uniformMeasure_eq_zero_of_le (by norm_num)
  refine ⟨hzero, fun hp ↦ ?_⟩
  have h1 : pollutantParamLawBLiteral Set.univ = 1 := hp.measure_univ
  rw [hzero] at h1
  exact zero_ne_one h1

/-- Expected value `E[a] = 5` and support `[4.95, 5.05]` of `pollutantParamLawA`. -/
theorem integral_pollutantParamLawA :
    ∫ a, a ∂pollutantParamLawA = 5 ∧ ∀ᵐ a ∂pollutantParamLawA, a ∈ Set.Ioc 4.95 5.05 := by
  refine ⟨?_, TauCeti.Probability.ae_mem_Ioc_uniformMeasure⟩
  rw [pollutantParamLawA_def, TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]
  norm_num

/-- Expected value `E[b] = 3.5` and support `[3.05, 3.95]` of `pollutantParamLawB`. -/
theorem integral_pollutantParamLawB :
    ∫ b, b ∂pollutantParamLawB = 3.5 ∧ ∀ᵐ b ∂pollutantParamLawB, b ∈ Set.Ioc 3.05 3.95 := by
  refine ⟨?_, TauCeti.Probability.ae_mem_Ioc_uniformMeasure⟩
  rw [pollutantParamLawB_def, TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]
  norm_num

/-- Disproof of the Figure 5 mean-parameter claim (`sections/numerical_results.tex`, lines 270 and
289: `"mean conditions a(ω) = 4 and b(ω) = 5"`): under `a ~ U[4.95, 5.05]` and `b ~ U[3.05, 3.95]`,
the true means are `E[a] = 5 ≠ 4` and `E[b] = 3.5 ≠ 5`, and moreover `4 ∉ (4.95, 5.05]` and
`5 ∉ (3.05, 3.95]`. -/
theorem not_mean_conditions_fig5 :
    ∫ a, a ∂pollutantParamLawA ≠ 4 ∧ ∫ b, b ∂pollutantParamLawB ≠ 5 ∧
      (4 : ℝ) ∉ Set.Ioc (4.95 : ℝ) 5.05 ∧ (5 : ℝ) ∉ Set.Ioc (3.05 : ℝ) 3.95 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integral_pollutantParamLawA.1]; norm_num
  · rw [integral_pollutantParamLawB.1]; norm_num
  · simp; norm_num
  · simp; norm_num

end VelocityField

/-! ### 3. Five-Gaussian source, nine-well controlled Gaussian sink, and mesh-scaling check -/

section SourceAndSink

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-- Centers `μ_i ∈ ℝ²` (`i : Fin 5`) of the five Gaussian pollutant sources. -/
def pollutantSourceMean : Fin 5 → Euc(2)
  | 0 => WithLp.toLp 2 ![0.55205319, 0.65571641]
  | 1 => WithLp.toLp 2 ![0.49379544, 0.10950509]
  | 2 => WithLp.toLp 2 ![0.13032797, 0.57569277]
  | 3 => WithLp.toLp 2 ![0.33868732, 0.37971428]
  | 4 => WithLp.toLp 2 ![0.27670822, 0.15833522]
lemma pollutantSourceMean_def :
    pollutantSourceMean 0 = WithLp.toLp 2 ![0.55205319, 0.65571641] ∧
      pollutantSourceMean 1 = WithLp.toLp 2 ![0.49379544, 0.10950509] ∧
      pollutantSourceMean 2 = WithLp.toLp 2 ![0.13032797, 0.57569277] ∧
      pollutantSourceMean 3 = WithLp.toLp 2 ![0.33868732, 0.37971428] ∧
      pollutantSourceMean 4 = WithLp.toLp 2 ![0.27670822, 0.15833522] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Width parameters `σ_i` (`i : Fin 5`) of the five Gaussian pollutant sources. -/
def pollutantSourceSigma : Fin 5 → ℝ
  | 0 => 0.0229487 | 1 => 0.0205321 | 2 => 0.0196891 | 3 => 0.0212297 | 4 => 0.0227373
lemma pollutantSourceSigma_def :
    pollutantSourceSigma 0 = 0.0229487 ∧ pollutantSourceSigma 1 = 0.0205321 ∧
      pollutantSourceSigma 2 = 0.0196891 ∧ pollutantSourceSigma 3 = 0.0212297 ∧
      pollutantSourceSigma 4 = 0.0227373 := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Amplitudes `s_i` (`i : Fin 5`) of the five Gaussian pollutant sources. -/
def pollutantSourceStrength : Fin 5 → ℝ
  | 0 => 2.3220339 | 1 => 1.7931427 | 2 => 2.3522452 | 3 => 2.2850373 | 4 => 2.3194400
lemma pollutantSourceStrength_def :
    pollutantSourceStrength 0 = 2.3220339 ∧ pollutantSourceStrength 1 = 1.7931427 ∧
      pollutantSourceStrength 2 = 2.3522452 ∧ pollutantSourceStrength 3 = 2.2850373 ∧
      pollutantSourceStrength 4 = 2.3194400 := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma pollutantSourceStrength_pos (i : Fin 5) : 0 < pollutantSourceStrength i := by
  fin_cases i <;> norm_num [pollutantSourceStrength]

/-- Five-Gaussian pollutant source field
`f(x) = ∑ i : Fin 5, s_i * exp(-‖x - μ_i‖² / (2 * σ_i²))`. -/
def pollutantSource (x : Euc(2)) : ℝ :=
  ∑ i : Fin 5, pollutantSourceStrength i *
    Real.exp (-‖x - pollutantSourceMean i‖ ^ 2 / (2 * (pollutantSourceSigma i) ^ 2))
lemma pollutantSource_def : pollutantSource = fun x : Euc(2) ↦
    ∑ i : Fin 5, pollutantSourceStrength i *
      Real.exp (-‖x - pollutantSourceMean i‖ ^ 2 / (2 * (pollutantSourceSigma i) ^ 2)) := by rfl
@[simp, grind =] lemma pollutantSource_apply (x : Euc(2)) : pollutantSource x =
    ∑ i : Fin 5, pollutantSourceStrength i *
      Real.exp (-‖x - pollutantSourceMean i‖ ^ 2 / (2 * (pollutantSourceSigma i) ^ 2)) := by rfl

/-- Strict positivity of `pollutantSource` everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem pollutantSource_pos (x : Euc(2)) : 0 < pollutantSource x := by
  rw [pollutantSource_apply]
  exact Finset.sum_pos (fun i _ ↦ mul_pos (pollutantSourceStrength_pos i) (Real.exp_pos _))
    Finset.univ_nonempty

/-- Global continuity of `pollutantSource` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_pollutantSource : Continuous pollutantSource := by
  rw [pollutantSource_def]; fun_prop

/-- Nine interior sink-well centers `p_k = (0.25 * (k / 3 + 1), 0.25 * (k % 3 + 1))`. -/
def pollutantSinkCenter (k : Fin 9) : Euc(2) :=
  WithLp.toLp 2 ![0.25 * ((k.val / 3 + 1 : ℕ) : ℝ), 0.25 * ((k.val % 3 + 1 : ℕ) : ℝ)]
lemma pollutantSinkCenter_def (k : Fin 9) : pollutantSinkCenter k =
    WithLp.toLp 2 ![0.25 * ((k.val / 3 + 1 : ℕ) : ℝ), 0.25 * ((k.val % 3 + 1 : ℕ) : ℝ)] := by rfl
@[simp, grind =] lemma pollutantSinkCenter_apply_zero (k : Fin 9) :
    pollutantSinkCenter k 0 = 0.25 * ((k.val / 3 + 1 : ℕ) : ℝ) := by rfl
@[simp, grind =] lemma pollutantSinkCenter_apply_one (k : Fin 9) :
    pollutantSinkCenter k 1 = 0.25 * ((k.val % 3 + 1 : ℕ) : ℝ) := by rfl

/-- Every sink well center `pollutantSinkCenter k` lies strictly inside `pollutantDomain`. -/
theorem pollutantSinkCenter_mem_domain (k : Fin 9) : pollutantSinkCenter k ∈ pollutantDomain := by
  fin_cases k <;> simp [mem_pollutantDomain] <;> norm_num

/-- Gaussian sink width parameter `σ = 0.05`. -/
def pollutantSinkSigma : ℝ := 0.05
lemma pollutantSinkSigma_def : pollutantSinkSigma = 0.05 := by rfl

/-- Unit-amplitude Gaussian sink basis profile `exp(-‖x - p_k‖² / (2 * σ²))` at well `k : Fin 9`. -/
def pollutantSinkBasis (k : Fin 9) (x : Euc(2)) : ℝ :=
  Real.exp (-‖x - pollutantSinkCenter k‖ ^ 2 / (2 * pollutantSinkSigma ^ 2))
lemma pollutantSinkBasis_def (k : Fin 9) : pollutantSinkBasis k = fun x : Euc(2) ↦
    Real.exp (-‖x - pollutantSinkCenter k‖ ^ 2 / (2 * pollutantSinkSigma ^ 2)) := by rfl
@[simp, grind =] lemma pollutantSinkBasis_apply (k : Fin 9) (x : Euc(2)) :
    pollutantSinkBasis k x =
      Real.exp (-‖x - pollutantSinkCenter k‖ ^ 2 / (2 * pollutantSinkSigma ^ 2)) := by rfl

/-- Global continuity of `pollutantSinkBasis k` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_pollutantSinkBasis (k : Fin 9) : Continuous (pollutantSinkBasis k) := by
  rw [pollutantSinkBasis_def]; fun_prop

/-- Controlled 9-well sink field `B(x, z) = ∑ k : Fin 9, z_k * pollutantSinkBasis k x`. -/
def pollutantSink (x : Euc(2)) (z : Euc(9)) : ℝ := ∑ k : Fin 9, z k * pollutantSinkBasis k x
lemma pollutantSink_def (x : Euc(2)) :
    pollutantSink x = fun z : Euc(9) ↦ ∑ k : Fin 9, z k * pollutantSinkBasis k x := by rfl
@[simp, grind =] lemma pollutantSink_apply (x : Euc(2)) (z : Euc(9)) :
    pollutantSink x z = ∑ k : Fin 9, z k * pollutantSinkBasis k x := by rfl

/-- Spatial continuity of `x ↦ pollutantSink x z` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_pollutantSink_x (z : Euc(9)) : Continuous (fun x : Euc(2) ↦ pollutantSink x z) :=
  continuous_finsetSum Finset.univ fun k _ ↦
    continuous_const.mul (continuous_pollutantSinkBasis k)

/-- Additivity of `pollutantSink x` in the control vector `z`. -/
theorem pollutantSink_add (x : Euc(2)) (z₁ z₂ : Euc(9)) :
    pollutantSink x (z₁ + z₂) = pollutantSink x z₁ + pollutantSink x z₂ := by
  simp only [pollutantSink_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `pollutantSink x` in the control vector `z`. -/
theorem pollutantSink_smul (x : Euc(2)) (c : ℝ) (z : Euc(9)) :
    pollutantSink x (c • z) = c * pollutantSink x z := by
  simp only [pollutantSink_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Exact Fréchet derivative of `z ↦ pollutantSink x z` as the Riesz inner product with the 9-well
Gaussian basis vector `k ↦ pollutantSinkBasis k x`. -/
theorem hasFDerivAt_pollutantSink_z (x : Euc(2)) (z : Euc(9)) :
    HasFDerivAt (pollutantSink x)
      (innerSL ℝ (WithLp.toLp 2 fun k : Fin 9 ↦ pollutantSinkBasis k x)) z := by
  have heq : pollutantSink x =
      ⇑(innerSL ℝ (WithLp.toLp 2 fun k : Fin 9 ↦ pollutantSinkBasis k x)) := by
    ext z'; simp [pollutantSink_apply, PiLp.inner_apply]
  rw [heq]; exact (innerSL ℝ (WithLp.toLp 2 fun k : Fin 9 ↦ pollutantSinkBasis k x)).hasFDerivAt

/-- Multilevel finite-element mesh size `h_l = h_0 * 2^{-l}` at level `l : ℕ`. -/
def pollutantMeshSize (h0 : ℝ) (l : ℕ) : ℝ := h0 * (2 : ℝ) ^ (-(l : ℤ))
lemma pollutantMeshSize_def (h0 : ℝ) (l : ℕ) :
    pollutantMeshSize h0 l = h0 * (2 : ℝ) ^ (-(l : ℤ)) := by rfl

/-- Base-level mesh size `h_0` at `l = 0`. -/
@[simp, grind =] theorem pollutantMeshSize_zero (h0 : ℝ) : pollutantMeshSize h0 0 = h0 := by
  simp [pollutantMeshSize]

/-- Halving recursion `h_{l+1} = h_l / 2` across consecutive mesh levels. -/
@[simp, grind =] theorem pollutantMeshSize_succ (h0 : ℝ) (l : ℕ) :
    pollutantMeshSize h0 (l + 1) = pollutantMeshSize h0 l / 2 := by
  simp only [pollutantMeshSize, Nat.cast_add, Nat.cast_one, neg_add_rev]
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]; ring

/-- Disproof of the Section 5.2 line 232 scaling remark: `32 * 2^{l/2}` elements per side yields
mesh size `(32 * 2^{l/2})⁻¹`, which disagrees with
`pollutantMeshSize (1 / 32) l = (1 / 32) * 2^{-l}` for every `l ≥ 1` (`1 / 128 ≠ 1 / 64` at
`l = 2`). -/
theorem not_pollutantMeshSize_eq_inv_sqrt_pow {l : ℕ} (hl : 1 ≤ l) :
    pollutantMeshSize (1 / 32 : ℝ) l ≠ ((32 : ℝ) * (2 : ℝ) ^ ((l : ℝ) / 2))⁻¹ := by
  intro heq
  rw [pollutantMeshSize_def, ← Real.rpow_intCast (2 : ℝ) (-(l : ℤ))] at heq
  push_cast at heq
  have hpow : (2 : ℝ) ^ (-(l : ℝ)) = ((2 : ℝ) ^ ((l : ℝ) / 2))⁻¹ := by
    have hmul : (1 / 32 : ℝ) * (2 : ℝ) ^ (-(l : ℝ)) =
        (1 / 32 : ℝ) * ((2 : ℝ) ^ ((l : ℝ) / 2))⁻¹ := by
      simpa only [mul_inv, one_div] using heq
    exact mul_left_cancel₀ (by norm_num) hmul
  rw [← Real.rpow_neg zero_le_two] at hpow
  have hinj : (-(l : ℝ)) = -((l : ℝ) / 2) :=
    (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp hpow
  have hl0 : (l : ℝ) = 0 := by linarith
  exact (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hl)) hl0

end SourceAndSink

/-! ### 4. Classical and weak Sobolev PDEs with mixed Dirichlet–Neumann boundary conditions -/

section AdvectionDiffusionPDE

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-- Isotropic diffusion tensor `A(x) = ε • I` for the steady advection-diffusion operator
`-∇ · (ε ∇u) + V · ∇u`. -/
def pollutantPrincipalCoeff (ε : ℝ) : Euc(2) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)
lemma pollutantPrincipalCoeff_def (ε : ℝ) :
    pollutantPrincipalCoeff ε = fun _ : Euc(2) ↦ ε • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Essential boundedness of the energy integrand for `pollutantPrincipalCoeff ε`,
`pollutantVelocity a b`, and zero mass coefficient on `pollutantOpens`. -/
theorem memLp_energyIntegrand_pollutant (ε a b : ℝ) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (pollutantPrincipalCoeff ε x)
      (pollutantVelocity a b x) ((0 : Euc(2) → ℝ) x)) ⊤ (volume.restrict pollutantOpens) :=
  TauCeti.PDE.memLp_energyIntegrand_of_continuousOn
    (by rw [coe_pollutantOpens]; exact isCompact_closure_pollutantDomain)
    continuous_const.continuousOn (continuous_pollutantVelocity a b).continuousOn
    continuous_const.continuousOn

/-- Classical `C²` solution predicate for `-ε Δu + V(x, a, b) · ∇u = rhs` on `pollutantDomain`
with homogeneous Dirichlet condition `u = 0` on `Γ_d = {0} × (0, 1)` (and by continuity on
`pollutantDirichletFacet`) and homogeneous Neumann condition `ε ∂_n u = 0` on the remaining three
facets `Γ_n` (`i ≠ pollutantDirichletFacetIdx`). -/
def IsPollutantClassicalSol (ε a b : ℝ) (rhs u : Euc(2) → ℝ) : Prop :=
  0 < ε ∧ ContDiff ℝ 2 u ∧
    (∀ x ∈ pollutantDomain, -ε * Δ u x + ⟪pollutantVelocity a b x, ∇ u x⟫_ℝ = rhs x) ∧
    (∀ x ∈ pollutantDirichletFacet, u x = 0) ∧
    (∀ i : Fin 2 ⊕ Fin 2, i ≠ pollutantDirichletFacetIdx →
      ∀ x ∈ polyhedronFacet (unitCubeNormal 2) (unitCubeThreshold 2) i,
        ε * ⟪∇ u x, unitCubeNormal 2 i⟫_ℝ = 0)

lemma isPollutantClassicalSol_def (ε a b : ℝ) (rhs u : Euc(2) → ℝ) :
    IsPollutantClassicalSol ε a b rhs u = (0 < ε ∧ ContDiff ℝ 2 u ∧
      (∀ x ∈ pollutantDomain, -ε * Δ u x + ⟪pollutantVelocity a b x, ∇ u x⟫_ℝ = rhs x) ∧
      (∀ x ∈ pollutantDirichletFacet, u x = 0) ∧
      (∀ i : Fin 2 ⊕ Fin 2, i ≠ pollutantDirichletFacetIdx →
        ∀ x ∈ polyhedronFacet (unitCubeNormal 2) (unitCubeThreshold 2) i,
          ε * ⟪∇ u x, unitCubeNormal 2 i⟫_ℝ = 0)) := by rfl

theorem IsPollutantClassicalSol.pos {ε a b : ℝ} {rhs u : Euc(2) → ℝ}
    (h : IsPollutantClassicalSol ε a b rhs u) : 0 < ε := h.1

theorem IsPollutantClassicalSol.contDiff {ε a b : ℝ} {rhs u : Euc(2) → ℝ}
    (h : IsPollutantClassicalSol ε a b rhs u) : ContDiff ℝ 2 u := h.2.1

/-- Canonical Sobolev `W^{1,2}` representative of a globally `C²` (hence `C¹`) function on
`pollutantOpens`. -/
def pollutantW1pOfContDiff {u : Euc(2) → ℝ} (hu : ContDiff ℝ 2 u) : W1p volume pollutantOpens 2 :=
  (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact isOpen_univ
    (hu.of_le (by norm_num)).contDiffOn
    isCompact_closure_pollutantDomain
    (by rw [coe_pollutantOpens]; exact subset_closure) (Set.subset_univ _)).choose

/-- A.e. bulk value agreement of `pollutantW1pOfContDiff hu` with `u`. -/
theorem pollutantW1pOfContDiff_value_ae {u : Euc(2) → ℝ} (hu : ContDiff ℝ 2 u) :
    W1p.value (pollutantW1pOfContDiff hu) =ᵐ[volume.restrict pollutantOpens] u :=
  (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact isOpen_univ
    (hu.of_le (by norm_num)).contDiffOn
    isCompact_closure_pollutantDomain
    (by rw [coe_pollutantOpens]; exact subset_closure) (Set.subset_univ _)).choose_spec.1

/-- A.e. weak-gradient agreement of `pollutantW1pOfContDiff hu` with `∇ u`. -/
theorem pollutantW1pOfContDiff_gradient_ae {u : Euc(2) → ℝ} (hu : ContDiff ℝ 2 u) :
    W1p.gradient (pollutantW1pOfContDiff hu) =ᵐ[volume.restrict pollutantOpens] ∇ u :=
  (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact isOpen_univ
    (hu.of_le (by norm_num)).contDiffOn
    isCompact_closure_pollutantDomain
    (by rw [coe_pollutantOpens]; exact subset_closure) (Set.subset_univ _)).choose_spec.2

/-- Dirichlet facet trace operator `T_{Γ_d} : H¹(D) →L[ℝ] L²(Γ_d, μHE[1])` for `pollutantOpens`. -/
def pollutantDirichletTrace : W1p volume pollutantOpens 2 →L[ℝ]
    Lp ℝ 2 ((μHE[finrank ℝ Euc(2) - 1] : Measure Euc(2)).restrict pollutantDirichletFacet) :=
  W1p.polyhedronFacetTrace ENNReal.ofNat_ne_top nonempty_and_isBounded_pollutantDomain.2
    pollutantDirichletFacetIdx

/-- Vanishing of the Dirichlet facet trace on `pollutantDirichletFacet` agrees with a.e. vanishing
on the open Dirichlet segment `pollutantDirichletBoundary`. -/
theorem pollutantDirichletTrace_eq_zero_iff_boundary (u : W1p volume pollutantOpens 2) :
    pollutantDirichletTrace u = 0 ↔
      pollutantDirichletTrace u =ᵐ[(μHE[1] : Measure Euc(2)).restrict pollutantDirichletBoundary]
        0 := by
  have hdim : finrank ℝ Euc(2) - 1 = 1 := by simp
  have hset : (μHE[finrank ℝ Euc(2) - 1] : Measure Euc(2)).restrict pollutantDirichletFacet =
      (μHE[1] : Measure Euc(2)).restrict pollutantDirichletBoundary := by
    rw [hdim]
    exact Measure.restrict_congr_set pollutantDirichletFacet_ae_eq_boundary
  have hae : ae ((μHE[finrank ℝ Euc(2) - 1] : Measure Euc(2)).restrict pollutantDirichletFacet) =
      ae ((μHE[1] : Measure Euc(2)).restrict pollutantDirichletBoundary) :=
    congrArg ae hset
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact ⟨fun h ↦ by simpa only [EventuallyEq, hae] using h,
    fun h ↦ by simpa only [EventuallyEq, ← hae] using h⟩

/-- Weak Sobolev `H¹(D)` mixed Dirichlet–Neumann formulation for
`-∇ · (ε ∇u) + V(x, a, b) · ∇u = rhs` with `T_{Γ_d} u = 0` and natural homogeneous Neumann
condition on `Γ_n`: for every test function `v ∈ H¹(D)` satisfying `T_{Γ_d} v = 0`,
`energyFormH1 (fun _ ↦ ε • I) (pollutantVelocity a b) 0 u v = ∫ rhs * v`. -/
def IsPollutantWeakSol (ε a b : ℝ) (rhs : Euc(2) → ℝ) (u : W1p volume pollutantOpens 2) : Prop :=
  0 < ε ∧ pollutantDirichletTrace u = 0 ∧
    ∀ v : W1p volume pollutantOpens 2, pollutantDirichletTrace v = 0 →
      TauCeti.PDE.energyFormH1 (pollutantPrincipalCoeff ε) (pollutantVelocity a b) 0 u v =
        ∫ x in pollutantDomain, rhs x * W1p.value v x

lemma isPollutantWeakSol_def (ε a b : ℝ) (rhs : Euc(2) → ℝ) (u : W1p volume pollutantOpens 2) :
    IsPollutantWeakSol ε a b rhs u = (0 < ε ∧ pollutantDirichletTrace u = 0 ∧
      ∀ v : W1p volume pollutantOpens 2, pollutantDirichletTrace v = 0 →
        TauCeti.PDE.energyFormH1 (pollutantPrincipalCoeff ε) (pollutantVelocity a b) 0 u v =
          ∫ x in pollutantDomain, rhs x * W1p.value v x) := by rfl

/-- Evaluation of `energyFormH1 (pollutantPrincipalCoeff ε) (pollutantVelocity a b) 0 u v` as
the bulk integral of `ε ⟪∇u, ∇v⟫ + ⟪V, ∇u⟫ v` over `pollutantDomain`. -/
theorem energyFormH1_pollutant_eq (ε a b : ℝ) (u v : W1p volume pollutantOpens 2) :
    TauCeti.PDE.energyFormH1 (pollutantPrincipalCoeff ε) (pollutantVelocity a b) 0 u v =
      ∫ x in pollutantDomain,
        (ε * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
          ⟪pollutantVelocity a b x, W1p.gradient u x⟫_ℝ * W1p.value v x) := by
  have hmeas : MeasurableSet pollutantDomain := by
    have : pollutantDomain = (pollutantOpens : Set Euc(2)) := coe_pollutantOpens.symm
    rw [this]; exact pollutantOpens.isOpen.measurableSet
  rw [TauCeti.PDE.energyFormH1_def]
  simp only [coe_pollutantOpens]
  refine setIntegral_congr_ae hmeas ?_
  filter_upwards with x _
  simp only [TauCeti.PDE.energyIntegrand_apply, pollutantPrincipalCoeff_def,
    TauCeti.PDE.matrixBilinearForm_smul_one_apply, TauCeti.PDE.driftForm_apply,
    TauCeti.PDE.massForm_apply, Pi.zero_apply, zero_mul, add_zero, TauCeti.PDE.jetField_apply]
  have hdot : W1p.gradient v x ⬝ᵥ W1p.gradient u x = ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [hdot]

private lemma integrable_pollutantDomain_prod {g : Euc(2) → ℝ} (hg : Continuous g)
    (v : W1p volume pollutantOpens 2) :
    Integrable (fun x ↦ g x * W1p.value v x) (volume.restrict pollutantDomain) := by
  have hfin : IsFiniteMeasure (volume.restrict pollutantDomain) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_pollutantDomain]; exact ENNReal.one_lt_top⟩
  have hfin' : IsFiniteMeasure (volume.restrict (pollutantOpens : Set Euc(2))) := by
    simpa only [coe_pollutantOpens] using hfin
  obtain ⟨M, hM⟩ := isCompact_closure_pollutantDomain.exists_bound_of_continuousOn hg.continuousOn
  have hlv : Integrable (W1p.value v) (volume.restrict pollutantDomain) := by
    have hlv0 : Integrable (W1p.value v) (volume.restrict (pollutantOpens : Set Euc(2))) :=
      (Lp.memLp (W1p.value v)).integrable one_le_two
    simpa only [coe_pollutantOpens] using hlv0
  refine Integrable.bdd_mul (c := M) hlv hg.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem
    (by rw [← coe_pollutantOpens]; exact pollutantOpens.isOpen.measurableSet)] with x hx
  exact hM x (subset_closure hx)

/-- **Classical-to-weak implication**: any classical `C²` solution `u` satisfying
`IsPollutantClassicalSol ε a b rhs u` represents via `pollutantW1pOfContDiff hsol.contDiff` a
Sobolev weak solution `IsPollutantWeakSol ε a b rhs` against all test functions `v ∈ H¹(D)` with
vanishing Dirichlet facet trace. -/
theorem isPollutantClassicalSol_to_weak {ε a b : ℝ} {rhs u : Euc(2) → ℝ}
    (hsol : IsPollutantClassicalSol ε a b rhs u) :
    IsPollutantWeakSol ε a b rhs (pollutantW1pOfContDiff hsol.contDiff) := by
  rcases hsol with ⟨hε, hu, hpde, hdir, hneu⟩
  let uw := pollutantW1pOfContDiff hu
  have hval_ae : W1p.value uw =ᵐ[volume.restrict pollutantOpens] u :=
    pollutantW1pOfContDiff_value_ae hu
  have hgrad_ae : W1p.gradient uw =ᵐ[volume.restrict pollutantOpens] ∇ u :=
    pollutantW1pOfContDiff_gradient_ae hu
  have hdir_trace : pollutantDirichletTrace uw = 0 := by
    rw [pollutantDirichletTrace, Lp.eq_zero_iff_ae_eq_zero]
    have htr := W1p.polyhedronFacetTrace_ae_eq_of_continuousOn
      (p := 2) ENNReal.ofNat_ne_top nonempty_and_isBounded_pollutantDomain.2
      pollutantDirichletFacetIdx hu.continuous.continuousOn
      (by simpa only [coe_openPolyhedronOpens, ← coe_pollutantOpens] using hval_ae)
    filter_upwards [htr, ae_restrict_mem
      (measurableSet_polyhedronFacet (unitCubeNormal 2) (unitCubeThreshold 2)
        pollutantDirichletFacetIdx)] with x htx hxmem
    exact htx.trans (hdir x hxmem)
  refine ⟨hε, hdir_trace, fun v hv ↦ ?_⟩
  let e := stdOrthonormalBasis ℝ Euc(2)
  have hgrad_c1 : ContDiff ℝ 1 (∇ u) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ by
      have h0 := TauCeti.contDiffAt_iteratedGradientChain (x := x) (m := 1) (j := 0)
        hu.contDiffAt (by norm_num)
      rwa [TauCeti.iteratedGradientChain_zero] at h0
  have hibp : ∀ m : Fin (finrank ℝ Euc(2)),
      ∫ x in openPolyhedron (unitCubeNormal 2) (unitCubeThreshold 2),
          (fderiv ℝ (fun y ↦ ⟪∇ u y, e m⟫_ℝ) x (e m) * W1p.value v x +
            ⟪∇ u x, e m⟫_ℝ * ⟪e m, W1p.gradient v x⟫_ℝ) =
        ∑ i : Fin 2 ⊕ Fin 2, ⟪e m, unitCubeNormal 2 i⟫_ℝ *
          ∫ x in polyhedronFacet (unitCubeNormal 2) (unitCubeThreshold 2) i,
            ⟪∇ u x, e m⟫_ℝ *
              W1p.polyhedronFacetTrace ENNReal.ofNat_ne_top
                nonempty_and_isBounded_pollutantDomain.2 i v x ∂μHE[finrank ℝ Euc(2) - 1] := by
    intro m
    have hχ : ContDiff ℝ 1 (fun y ↦ ⟪∇ u y, e m⟫_ℝ) :=
      ContDiff.inner ℝ hgrad_c1 (contDiff_const (c := e m))
    exact W1p.setIntegral_openPolyhedron_fderiv_mul_value_add_mul_inner_gradient
      ENNReal.ofNat_ne_top (norm_unitCubeNormal 2) (pairwise_ne_unitCubeNormal 2)
      nonempty_and_isBounded_pollutantDomain.2 v hχ (e m)
  have hderiv_em : ∀ (x : Euc(2)) (m : Fin (finrank ℝ Euc(2))),
      fderiv ℝ (fun y ↦ ⟪∇ u y, e m⟫_ℝ) x (e m) = ⟪fderiv ℝ (∇ u) x (e m), e m⟫_ℝ := fun x m ↦ by
    have heq_fn : (fun y ↦ ⟪∇ u y, e m⟫_ℝ) = fun y ↦ innerSL ℝ (e m) (∇ u y) :=
      funext fun y ↦ real_inner_comm _ _
    have h1 : HasFDerivAt (fun y ↦ ⟪∇ u y, e m⟫_ℝ)
        ((innerSL ℝ (e m)).comp (fderiv ℝ (∇ u) x)) x := by
      rw [heq_fn]
      exact (innerSL ℝ (e m)).hasFDerivAt.comp x (hgrad_c1.differentiable one_ne_zero x).hasFDerivAt
    rw [h1.fderiv]; simp [real_inner_comm]
  have hpt_bulk : ∀ x,
      (∑ m : Fin (finrank ℝ Euc(2)), (fderiv ℝ (fun y ↦ ⟪∇ u y, e m⟫_ℝ) x (e m) * W1p.value v x +
        ⟪∇ u x, e m⟫_ℝ * ⟪e m, W1p.gradient v x⟫_ℝ)) =
        Δ u x * W1p.value v x + ⟪∇ u x, W1p.gradient v x⟫_ℝ := fun x ↦ by
    have hΔ : Δ u x = ∑ m : Fin (finrank ℝ Euc(2)), ⟪fderiv ℝ (∇ u) x (e m), e m⟫_ℝ := by
      have heq := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
        (stdOrthonormalBasis ℝ Euc(2))
        ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
      rw [heq]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hdf : ∀ y, fderiv ℝ u y (e m) = ⟪∇ u y, e m⟫_ℝ := fun y ↦ by rw [inner_gradient_left]
      have hdf_eq : (fun y ↦ fderiv ℝ u y (e m)) = fun y ↦ ⟪∇ u y, e m⟫_ℝ := funext hdf
      rw [hdf_eq, hderiv_em x m]
    have hsum_inner : ∑ m : Fin (finrank ℝ Euc(2)), ⟪∇ u x, e m⟫_ℝ * ⟪e m, W1p.gradient v x⟫_ℝ =
        ⟪∇ u x, W1p.gradient v x⟫_ℝ :=
      (stdOrthonormalBasis ℝ Euc(2)).sum_inner_mul_inner (∇ u x) (W1p.gradient v x)
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, hderiv_em x, ← hΔ, hsum_inner]
  have hint_bulk_m : ∀ m : Fin (finrank ℝ Euc(2)), Integrable
      (fun x ↦ fderiv ℝ (fun y ↦ ⟪∇ u y, e m⟫_ℝ) x (e m) * W1p.value v x +
        ⟪∇ u x, e m⟫_ℝ * ⟪e m, W1p.gradient v x⟫_ℝ)
      (volume.restrict (openPolyhedron (unitCubeNormal 2) (unitCubeThreshold 2))) := by
    intro m
    have hdom : openPolyhedron (unitCubeNormal 2) (unitCubeThreshold 2) = pollutantDomain := by
      rw [← coe_openPolyhedronOpens, coe_pollutantOpens]
    rw [hdom]
    have hf_cont : Continuous (fun x ↦ fderiv ℝ (fun y ↦ ⟪∇ u y, e m⟫_ℝ) x (e m)) :=
      (((ContDiff.inner ℝ hgrad_c1 (contDiff_const (c := e m))).continuous_fderiv
        one_ne_zero).clm_apply continuous_const)
    have hf_int := integrable_pollutantDomain_prod hf_cont v
    have hK := isCompact_closure_pollutantDomain
    have hfin : IsFiniteMeasure (volume.restrict pollutantDomain) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_pollutantDomain]; exact ENNReal.one_lt_top⟩
    have hg_cont : Continuous (fun x ↦ ⟪∇ u x, e m⟫_ℝ) :=
      hgrad_c1.continuous.inner continuous_const
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg_cont.continuousOn
    have hmem_g : MemLp (W1p.gradient v) 2 (volume.restrict pollutantDomain) := by
      simpa only [coe_pollutantOpens] using Lp.memLp (W1p.gradient v)
    have hlg : Integrable (fun x ↦ ⟪e m, W1p.gradient v x⟫_ℝ) (volume.restrict pollutantDomain) :=
      (hmem_g.const_inner (e m)).integrable one_le_two
    have hge_int : Integrable (fun x ↦ ⟪∇ u x, e m⟫_ℝ * ⟪e m, W1p.gradient v x⟫_ℝ)
        (volume.restrict pollutantDomain) := by
      refine Integrable.bdd_mul (c := M) hlg hg_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem
        (by rw [← coe_pollutantOpens]; exact pollutantOpens.isOpen.measurableSet)] with x hx
      exact hM x (subset_closure hx)
    exact hf_int.add hge_int
  have hsum_ibp :
      ∫ x in openPolyhedron (unitCubeNormal 2) (unitCubeThreshold 2),
          (Δ u x * W1p.value v x + ⟪∇ u x, W1p.gradient v x⟫_ℝ) =
        ∑ i : Fin 2 ⊕ Fin 2, ∑ m : Fin (finrank ℝ Euc(2)), ⟪e m, unitCubeNormal 2 i⟫_ℝ *
          ∫ x in polyhedronFacet (unitCubeNormal 2) (unitCubeThreshold 2) i,
            ⟪∇ u x, e m⟫_ℝ *
              W1p.polyhedronFacetTrace ENNReal.ofNat_ne_top
                nonempty_and_isBounded_pollutantDomain.2 i v x ∂μHE[finrank ℝ Euc(2) - 1] := by
    simp_rw [← hpt_bulk]
    rw [integral_finsetSum Finset.univ fun m _ ↦ hint_bulk_m m]
    simp_rw [hibp]
    exact Finset.sum_comm
  have hbdry_zero : ∀ i : Fin 2 ⊕ Fin 2,
      ∑ m : Fin (finrank ℝ Euc(2)), ⟪e m, unitCubeNormal 2 i⟫_ℝ *
        ∫ x in polyhedronFacet (unitCubeNormal 2) (unitCubeThreshold 2) i,
          ⟪∇ u x, e m⟫_ℝ *
            W1p.polyhedronFacetTrace ENNReal.ofNat_ne_top
              nonempty_and_isBounded_pollutantDomain.2 i v x ∂μHE[finrank ℝ Euc(2) - 1] = 0 := by
    intro i
    by_cases hi : i = pollutantDirichletFacetIdx
    · subst hi
      have htr0 : W1p.polyhedronFacetTrace ENNReal.ofNat_ne_top
          nonempty_and_isBounded_pollutantDomain.2 pollutantDirichletFacetIdx v = 0 := hv
      have htr_ae := Lp.eq_zero_iff_ae_eq_zero.mp htr0
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hi0 : ∫ x in polyhedronFacet (unitCubeNormal 2) (unitCubeThreshold 2)
            pollutantDirichletFacetIdx,
          ⟪∇ u x, e m⟫_ℝ *
            W1p.polyhedronFacetTrace ENNReal.ofNat_ne_top
              nonempty_and_isBounded_pollutantDomain.2 pollutantDirichletFacetIdx v x
            ∂μHE[finrank ℝ Euc(2) - 1] = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [htr_ae] with x hx
        rw [hx, Pi.zero_apply, mul_zero]
      rw [hi0, mul_zero]
    · have hνu0 : ∀ x ∈ polyhedronFacet (unitCubeNormal 2) (unitCubeThreshold 2) i,
          ⟪∇ u x, unitCubeNormal 2 i⟫_ℝ = 0 := fun x hx ↦
        (mul_eq_zero.mp (hneu i hi x hx)).resolve_left hε.ne'
      have hint_m : ∀ m : Fin (finrank ℝ Euc(2)), Integrable
          (fun x ↦ ⟪∇ u x, e m⟫_ℝ *
            W1p.polyhedronFacetTrace ENNReal.ofNat_ne_top
              nonempty_and_isBounded_pollutantDomain.2 i v x)
          ((μHE[finrank ℝ Euc(2) - 1] : Measure Euc(2)).restrict
            (polyhedronFacet (unitCubeNormal 2) (unitCubeThreshold 2) i)) := by
        intro m
        have hfin_i : IsFiniteMeasure
            ((μHE[finrank ℝ Euc(2) - 1] : Measure Euc(2)).restrict
              (polyhedronFacet (unitCubeNormal 2) (unitCubeThreshold 2) i)) :=
          ⟨by rw [Measure.restrict_apply_univ]
              exact euclideanHausdorffMeasure_polyhedronFacet_lt_top
                (norm_unitCubeNormal 2) (unitCubeThreshold 2)
                nonempty_and_isBounded_pollutantDomain.2 i⟩
        obtain ⟨M, hM⟩ := isCompact_closure_pollutantDomain.exists_bound_of_continuousOn
          (hgrad_c1.continuous.inner continuous_const :
            Continuous fun x ↦ ⟪∇ u x, e m⟫_ℝ).continuousOn
        have hlt := (Lp.memLp (W1p.polyhedronFacetTrace ENNReal.ofNat_ne_top
          nonempty_and_isBounded_pollutantDomain.2 i v)).integrable one_le_two
        refine Integrable.bdd_mul (c := M) hlt
          (hgrad_c1.continuous.inner continuous_const).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem (measurableSet_polyhedronFacet _ _ i)] with x hx
        rw [show (closure pollutantDomain : Set Euc(2)) =
            closure (openPolyhedron (unitCubeNormal 2) (unitCubeThreshold 2)) from by
          rw [← coe_openPolyhedronOpens, coe_pollutantOpens]] at hM
        exact hM x (frontier_subset_closure hx.1)
      have hpull : ∀ m : Fin (finrank ℝ Euc(2)), ⟪e m, unitCubeNormal 2 i⟫_ℝ *
          ∫ x in polyhedronFacet (unitCubeNormal 2) (unitCubeThreshold 2) i,
            ⟪∇ u x, e m⟫_ℝ * W1p.polyhedronFacetTrace ENNReal.ofNat_ne_top
              nonempty_and_isBounded_pollutantDomain.2 i v x ∂μHE[finrank ℝ Euc(2) - 1] =
          ∫ x in polyhedronFacet (unitCubeNormal 2) (unitCubeThreshold 2) i,
            ⟪e m, unitCubeNormal 2 i⟫_ℝ * (⟪∇ u x, e m⟫_ℝ *
              W1p.polyhedronFacetTrace ENNReal.ofNat_ne_top
                nonempty_and_isBounded_pollutantDomain.2 i v x) ∂μHE[finrank ℝ Euc(2) - 1] :=
        fun m ↦ (integral_const_mul _ _).symm
      simp_rw [hpull]
      rw [← integral_finsetSum Finset.univ fun m _ ↦ (hint_m m).const_mul _]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_polyhedronFacet _ _ i)] with x hx
      let tr := W1p.polyhedronFacetTrace ENNReal.ofNat_ne_top
        nonempty_and_isBounded_pollutantDomain.2 i v x
      have hsum_pt : (∑ m : Fin (finrank ℝ Euc(2)), ⟪e m, unitCubeNormal 2 i⟫_ℝ *
          (⟪∇ u x, e m⟫_ℝ * tr)) =
          ⟪∇ u x, unitCubeNormal 2 i⟫_ℝ * tr := by
        have heq : (∑ m : Fin (finrank ℝ Euc(2)), ⟪e m, unitCubeNormal 2 i⟫_ℝ * ⟪∇ u x, e m⟫_ℝ) =
            ⟪∇ u x, unitCubeNormal 2 i⟫_ℝ := by
          simp_rw [mul_comm ⟪e _, unitCubeNormal 2 i⟫_ℝ ⟪∇ u x, e _⟫_ℝ]
          exact (stdOrthonormalBasis ℝ Euc(2)).sum_inner_mul_inner (∇ u x) (unitCubeNormal 2 i)
        calc ∑ m : Fin (finrank ℝ Euc(2)), ⟪e m, unitCubeNormal 2 i⟫_ℝ * (⟪∇ u x, e m⟫_ℝ * tr)
            = (∑ m : Fin (finrank ℝ Euc(2)),
                ⟪e m, unitCubeNormal 2 i⟫_ℝ * ⟪∇ u x, e m⟫_ℝ) * tr := by
              simp_rw [← mul_assoc]; rw [← Finset.sum_mul]
          _ = ⟪∇ u x, unitCubeNormal 2 i⟫_ℝ * tr := by rw [heq]
      change ∑ m : Fin (finrank ℝ Euc(2)), ⟪e m, unitCubeNormal 2 i⟫_ℝ *
          (⟪∇ u x, e m⟫_ℝ * tr) = 0
      rw [hsum_pt, hνu0 x hx, zero_mul]
  have hgreen :
      ∫ x in pollutantDomain, (Δ u x * W1p.value v x + ⟪∇ u x, W1p.gradient v x⟫_ℝ) = 0 := by
    rw [show pollutantDomain = openPolyhedron (unitCubeNormal 2) (unitCubeThreshold 2) from by
      rw [← coe_openPolyhedronOpens, coe_pollutantOpens], hsum_ibp]
    exact Finset.sum_eq_zero fun i _ ↦ hbdry_zero i
  have hgreen_eps : ∫ x in pollutantDomain,
      (ε * ⟪∇ u x, W1p.gradient v x⟫_ℝ + ε * Δ u x * W1p.value v x) = 0 := by
    have hlin : (fun x ↦ ε * ⟪∇ u x, W1p.gradient v x⟫_ℝ + ε * Δ u x * W1p.value v x) =
        fun x ↦ ε * (Δ u x * W1p.value v x + ⟪∇ u x, W1p.gradient v x⟫_ℝ) :=
      funext fun x ↦ by ring
    rw [hlin, integral_const_mul, hgreen, mul_zero]
  have hint_eps : Integrable (fun x ↦ ε * ⟪∇ u x, W1p.gradient v x⟫_ℝ + ε * Δ u x * W1p.value v x)
      (volume.restrict pollutantDomain) := by
    have hfin : IsFiniteMeasure (volume.restrict pollutantDomain) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_pollutantDomain]; exact ENNReal.one_lt_top⟩
    have hK := isCompact_closure_pollutantDomain
    have hΔ_cont : Continuous (Δ u) := hu.continuous_laplacian
    obtain ⟨Mg, hMg⟩ := hK.exists_bound_of_continuousOn hgrad_c1.continuous.continuousOn
    have hgv : Integrable (fun x ↦ ⟪∇ u x, W1p.gradient v x⟫_ℝ)
        (volume.restrict pollutantDomain) := by
      have hm_g : MemLp (W1p.gradient v) 2 (volume.restrict pollutantDomain) := by
        simpa only [coe_pollutantOpens] using Lp.memLp (W1p.gradient v)
      have hm_u : MemLp (∇ u) 2 (volume.restrict pollutantDomain) :=
        MemLp.of_bound hgrad_c1.continuous.aestronglyMeasurable Mg
          (ae_restrict_of_forall_mem
            (by rw [← coe_pollutantOpens]; exact pollutantOpens.isOpen.measurableSet)
            fun x hx ↦ hMg x (subset_closure hx))
      have hint_sq : Integrable (fun x ↦ ‖∇ u x‖ ^ 2 + ‖W1p.gradient v x‖ ^ 2)
          (volume.restrict pollutantDomain) :=
        hm_u.norm.integrable_sq.add hm_g.norm.integrable_sq
      refine hint_sq.mono'
        (hgrad_c1.continuous.aestronglyMeasurable.inner hm_g.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (by
        nlinarith [sq_nonneg (‖∇ u x‖ - ‖W1p.gradient v x‖)])
    have hΔv := (integrable_pollutantDomain_prod hΔ_cont v).const_mul ε
    simpa only [Pi.add_def, mul_assoc] using (hgv.const_mul ε).add hΔv
  have hint_pde : Integrable
      (fun x ↦ (-ε * Δ u x + ⟪pollutantVelocity a b x, ∇ u x⟫_ℝ) * W1p.value v x)
      (volume.restrict pollutantDomain) :=
    integrable_pollutantDomain_prod (continuous_const.mul hu.continuous_laplacian |>.add
      ((continuous_pollutantVelocity a b).inner hgrad_c1.continuous)) v
  have heq_bulk :
      TauCeti.PDE.energyFormH1 (pollutantPrincipalCoeff ε) (pollutantVelocity a b) 0 uw v =
      ∫ x in pollutantDomain,
        (ε * ⟪∇ u x, W1p.gradient v x⟫_ℝ + ⟪pollutantVelocity a b x, ∇ u x⟫_ℝ * W1p.value v x) := by
    rw [energyFormH1_pollutant_eq]
    refine integral_congr_ae ?_
    have hgrad_dom : W1p.gradient uw =ᵐ[volume.restrict pollutantDomain] ∇ u := by
      simpa only [coe_pollutantOpens] using hgrad_ae
    filter_upwards [hgrad_dom] with x hx
    rw [hx]
  have hint_lhs : Integrable
      (fun x ↦ ε * ⟪∇ u x, W1p.gradient v x⟫_ℝ +
        ⟪pollutantVelocity a b x, ∇ u x⟫_ℝ * W1p.value v x)
      (volume.restrict pollutantDomain) := by
    have h1 := hint_pde.add hint_eps
    have heq_fun : (fun x ↦ (-ε * Δ u x + ⟪pollutantVelocity a b x, ∇ u x⟫_ℝ) * W1p.value v x +
        (ε * ⟪∇ u x, W1p.gradient v x⟫_ℝ + ε * Δ u x * W1p.value v x)) =
        (fun x ↦ ε * ⟪∇ u x, W1p.gradient v x⟫_ℝ +
          ⟪pollutantVelocity a b x, ∇ u x⟫_ℝ * W1p.value v x) := funext fun x ↦ by ring
    rwa [← heq_fun]
  rw [heq_bulk, ← sub_zero (∫ x in pollutantDomain, _), ← hgreen_eps,
    ← integral_sub hint_lhs hint_eps]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem
    (by rw [← coe_pollutantOpens]; exact pollutantOpens.isOpen.measurableSet)] with x hx
  have h1 := hpde x hx
  calc ε * ⟪∇ u x, W1p.gradient v x⟫_ℝ + ⟪pollutantVelocity a b x, ∇ u x⟫_ℝ * W1p.value v x -
        (ε * ⟪∇ u x, W1p.gradient v x⟫_ℝ + ε * Δ u x * W1p.value v x)
      = (-ε * Δ u x + ⟪pollutantVelocity a b x, ∇ u x⟫_ℝ) * W1p.value v x := by ring
    _ = rhs x * W1p.value v x := by rw [h1]

/-- **Affine PDE superposition in Sobolev weak form**: if `u0` solves `-∇ · (ε ∇u0) + V · ∇u0 = f`
and each `ψ k` solves `-∇ · (ε ∇ψ_k) + V · ∇ψ_k = B_k` with homogeneous Dirichlet–Neumann boundary
conditions on `pollutantOpens`, then `u0 - ∑ k : Fin 9, z k • ψ k` solves the controlled PDE with
forcing `fun x ↦ pollutantSource x - pollutantSink x z`. -/
theorem isPollutantWeakSol_superposition {ε a b : ℝ}
    {u0 : W1p volume pollutantOpens 2} {ψ : Fin 9 → W1p volume pollutantOpens 2}
    (hu0 : IsPollutantWeakSol ε a b pollutantSource u0)
    (hψ : ∀ k : Fin 9, IsPollutantWeakSol ε a b (pollutantSinkBasis k) (ψ k)) (z : Euc(9)) :
    IsPollutantWeakSol ε a b (fun x ↦ pollutantSource x - pollutantSink x z)
      (u0 - ∑ k : Fin 9, z k • ψ k) := by
  have hcoeff := memLp_energyIntegrand_pollutant ε a b
  have hdir_sum : pollutantDirichletTrace (u0 - ∑ k : Fin 9, z k • ψ k) = 0 := by
    rw [map_sub, map_sum, hu0.2.1, Finset.sum_eq_zero fun k _ ↦ by
      rw [map_smul, (hψ k).2.1, smul_zero], sub_zero]
  refine ⟨hu0.1, hdir_sum, fun v hv ↦ ?_⟩
  have hform_sum : ∀ s : Finset (Fin 9),
      TauCeti.PDE.energyFormH1 (pollutantPrincipalCoeff ε) (pollutantVelocity a b) 0
          (∑ k ∈ s, z k • ψ k) v =
        ∑ k ∈ s, z k * TauCeti.PDE.energyFormH1 (pollutantPrincipalCoeff ε)
          (pollutantVelocity a b) 0 (ψ k) v := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simp [TauCeti.PDE.energyFormH1_zero_left]
    | insert k s hks ih =>
      rw [Finset.sum_insert hks, TauCeti.PDE.energyFormH1_add_left hcoeff,
        TauCeti.PDE.energyFormH1_smul_left, ih, Finset.sum_insert hks]
  rw [TauCeti.PDE.energyFormH1_sub_left hcoeff, hu0.2.2 v hv, hform_sum]
  simp_rw [fun k ↦ (hψ k).2.2 v hv]
  have hint_src := integrable_pollutantDomain_prod continuous_pollutantSource v
  have hint_sink := fun k ↦ integrable_pollutantDomain_prod (continuous_pollutantSinkBasis k) v
  have hsum_int :
      ∑ k : Fin 9, z k * ∫ x in pollutantDomain, pollutantSinkBasis k x * W1p.value v x =
        ∫ x in pollutantDomain, pollutantSink x z * W1p.value v x := by
    simp_rw [← integral_const_mul,
      ← integral_finsetSum Finset.univ fun k _ ↦ (hint_sink k).const_mul (z k)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [pollutantSink_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_int, ← integral_sub hint_src
    (integrable_pollutantDomain_prod (continuous_pollutantSink_x z) v)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)

/-- **Affine PDE superposition in classical `C²` form**: if `u0` solves with source `f` and each
`ψ k` solves with basis sink `B_k` with homogeneous mixed Dirichlet–Neumann BCs, then
`fun x ↦ u0 x - ∑ k, z k * ψ k x` solves with forcing `f(x) - B(x, z)`. -/
theorem isPollutantClassicalSol_superposition {ε a b : ℝ} {u0 : Euc(2) → ℝ}
    {ψ : Fin 9 → Euc(2) → ℝ} (hu0 : IsPollutantClassicalSol ε a b pollutantSource u0)
    (hψ : ∀ k : Fin 9, IsPollutantClassicalSol ε a b (pollutantSinkBasis k) (ψ k)) (z : Euc(9)) :
    IsPollutantClassicalSol ε a b (fun x ↦ pollutantSource x - pollutantSink x z)
      (fun x ↦ u0 x - ∑ k : Fin 9, z k * ψ k x) := by
  let u_sum : Euc(2) → ℝ := fun x ↦ ∑ k : Fin 9, z k * ψ k x
  let u_tot : Euc(2) → ℝ := fun x ↦ u0 x - u_sum x
  have hcont_sum : ContDiff ℝ 2 u_sum :=
    ContDiff.sum fun k _ ↦ (contDiff_const).mul (hψ k).2.1
  have hcont_tot : ContDiff ℝ 2 u_tot := hu0.2.1.sub hcont_sum
  have hd_u0 : ∀ x, DifferentiableAt ℝ u0 x := fun x ↦
    hu0.2.1.differentiable (by norm_num) x
  have hd_ψ : ∀ k x, DifferentiableAt ℝ (ψ k) x := fun k x ↦
    (hψ k).2.1.differentiable (by norm_num) x
  have hd_sum : ∀ x, DifferentiableAt ℝ u_sum x := fun x ↦
    DifferentiableAt.fun_sum fun k _ ↦ (hd_ψ k x).const_mul (z k)
  have hgrad_sum : ∀ x, ∇ u_sum x = ∑ k : Fin 9, z k • ∇ (ψ k) x := fun x ↦ by
    have hg : HasGradientAt (fun y ↦ ∑ k : Fin 9, z k * ψ k y)
        (∑ k : Fin 9, z k • ∇ (ψ k) x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hf := HasFDerivAt.fun_sum fun (k : Fin 9) (_ : k ∈ Finset.univ) ↦
        (hasGradientAt_iff_hasFDerivAt.mp ((hd_ψ k x).hasGradientAt)).const_mul (z k)
      convert hf using 1
      ext y; simp
    exact hg.gradient
  have hgrad_tot : ∀ x, ∇ u_tot x = ∇ u0 x - ∑ k : Fin 9, z k • ∇ (ψ k) x := fun x ↦ by
    have hg : HasGradientAt (fun y ↦ u0 y - u_sum y) (∇ u0 x - ∇ u_sum x) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_sub]
      exact (hasGradientAt_iff_hasFDerivAt.mp (hd_u0 x).hasGradientAt).sub
        (hasGradientAt_iff_hasFDerivAt.mp (hd_sum x).hasGradientAt)
    rw [hg.gradient, hgrad_sum x]
  have hΔ_sum : ∀ x, Δ u_sum x = ∑ k : Fin 9, z k * Δ (ψ k) x := fun x ↦ by
    have hd_all : ∀ s : Finset (Fin 9),
        Δ (fun y ↦ ∑ k ∈ s, z k * ψ k y) x = ∑ k ∈ s, z k * Δ (ψ k) x := by
      intro s; classical
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        change Δ (fun _ : Euc(2) ↦ (0 : ℝ)) x = 0
        simp
      | insert k s hks ih =>
        simp_rw [Finset.sum_insert hks]
        have hf1 : ContDiffAt ℝ 2 (fun y ↦ z k * ψ k y) x :=
          (contDiff_const.mul (hψ k).2.1).contDiffAt
        have hf2 : ContDiffAt ℝ 2 (fun y ↦ ∑ j ∈ s, z j * ψ j y) x :=
          (ContDiff.sum fun j _ ↦ contDiff_const.mul (hψ j).2.1).contDiffAt
        have heq_add : (fun y ↦ z k * ψ k y + ∑ j ∈ s, z j * ψ j y) =
            (fun y ↦ z k * ψ k y) + (fun y ↦ ∑ j ∈ s, z j * ψ j y) := rfl
        rw [heq_add, ContDiffAt.laplacian_add hf1 hf2, ih,
          show (fun y ↦ z k * ψ k y) = z k • ψ k from rfl,
          InnerProductSpace.laplacian_smul (z k) (hψ k).2.1.contDiffAt, smul_eq_mul]
    exact hd_all Finset.univ
  have hΔ_tot : ∀ x, Δ u_tot x = Δ u0 x - ∑ k : Fin 9, z k * Δ (ψ k) x := fun x ↦ by
    have hsub := ContDiffAt.laplacian_sub (hu0.2.1.contDiffAt (x := x))
      (hcont_sum.contDiffAt (x := x))
    change Δ (u0 - u_sum) x = _
    rw [hsub, hΔ_sum x]
  refine ⟨hu0.1, hcont_tot, fun x hx ↦ ?_, fun x hx ↦ ?_, fun i hi x hx ↦ ?_⟩
  · have hp0 := hu0.2.2.1 x hx
    have hpk := fun k ↦ (hψ k).2.2.1 x hx
    change -ε * Δ u_tot x + ⟪pollutantVelocity a b x, ∇ u_tot x⟫_ℝ = _
    rw [hΔ_tot x, hgrad_tot x, inner_sub_right, inner_sum]
    simp_rw [real_inner_smul_right, pollutantSink_apply]
    have hsum_k : ∑ k : Fin 9, z k * (-ε * Δ (ψ k) x + ⟪pollutantVelocity a b x, ∇ (ψ k) x⟫_ℝ) =
        ∑ k : Fin 9, z k * pollutantSinkBasis k x :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hpk k]
    have hsum_eq :
        ∑ k : Fin 9, z k * (-ε * Δ (ψ k) x + ⟪pollutantVelocity a b x, ∇ (ψ k) x⟫_ℝ) =
          -ε * ∑ k : Fin 9, z k * Δ (ψ k) x +
            ∑ k : Fin 9, z k * ⟪pollutantVelocity a b x, ∇ (ψ k) x⟫_ℝ := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_eq] at hsum_k
    linarith
  · have hd0 := hu0.2.2.2.1 x hx
    have hdk := fun k ↦ (hψ k).2.2.2.1 x hx
    simp only [hd0, hdk, mul_zero, Finset.sum_const_zero, sub_zero]
  · have hn0 := hu0.2.2.2.2 i hi x hx
    have hnk := fun k ↦ (hψ k).2.2.2.2 i hi x hx
    change ε * ⟪∇ u_tot x, unitCubeNormal 2 i⟫_ℝ = 0
    rw [hgrad_tot x, inner_sub_left, sum_inner]
    simp_rw [real_inner_smul_left, mul_sub, Finset.mul_sum]
    have hsum0 : ∑ k : Fin 9, ε * (z k * ⟪∇ (ψ k) x, unitCubeNormal 2 i⟫_ℝ) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [show ε * (z k * ⟪∇ (ψ k) x, unitCubeNormal 2 i⟫_ℝ) =
          z k * (ε * ⟪∇ (ψ k) x, unitCubeNormal 2 i⟫_ℝ) by ring, hnk k, mul_zero]
    rw [hn0, hsum0, sub_zero]

end AdvectionDiffusionPDE

end Papers.arxiv_2210_03485

end
