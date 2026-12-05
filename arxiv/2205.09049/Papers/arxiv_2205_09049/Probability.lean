module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Cantarella, Tetsuo Deguchi, Clayton
   Shonkwiler, Erica Uehara, "Random graph embeddings with general edge potentials",
   arXiv:2205.09049 (v1), https://arxiv.org/abs/2205.09049. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09049.InnerProducts
public import PaperLib.MeasureTheory.Constructions.TjurEquivalence
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Function.Coarea.Linear
import TauCeti.Probability.Density

/-!
# Admissible Edge-Displacement Measures, Graph Compatibility, and Tjur Conditioning

Formalizes Section 3 (from `\label{def:admissible everything}` through
`\label{lem:decompositions push forward}`) of Cantarella, Deguchi, Shonkwiler, and Uehara,
*Random graph embeddings with general edge potentials* (`arXiv:2205.09049v1`), on canonical Borel,
Hausdorff, and Tjur-disintegration carriers under standard Lean axioms:

- **Admissible edge-displacement measures** `IsAdmissibleMeasure`: finite `O(d)`-invariant Borel
  measures on `ED E d` with `0 < μ Set.univ` and finite first moment `∫ ‖W‖ dμ < ∞` (automatically
  Radon, i.e., `μ.Regular` and `μ.InnerRegularCompactLTTop` on finite-dimensional `ED E d`).
- **Graph compatibility and Tjur conditional distributions**: pushforward `idMeasure G d μ` onto
  `ID G d`, `IsGraphCompatible G d μ` (explicitly recording Tjur's local full-support ball
  `Metric.ball (0 : ID G d) r ⊆ (idMeasure G d μ).support` for uniqueness and Tjur's equivalence
  theorem), extracted conditional distributions `condDist G d μ W` and `condDistZero G d μ`, fiber
  concentration, support containment, and Tjur decomposition `isTjurDecomposition_condDist`.
- **Disintegration with continuous rapidly-decaying density**: fiber Hausdorff density
  `fiberHausdorffDensity G d p W` and `disintegration_with_density` proving admissibility,
  compatibility, continuity/positivity of `fiberHausdorffDensity` on `U`, Lebesgue density of
  `idMeasure G d μ` on `U`, and the explicit Hausdorff-restricted Tjur conditional distributions.
- **Pushforward and `O(d)`-equivariance**: `tjurDecomposition_map` and
  `disintegration_orthInvariant` establishing `O(d)`-invariance of `idMeasure G d μ` and
  `condDistZero G d μ`, as well as `(condDist G d μ W).map (orthAct E Q) = condDist G d μ ...`.

## Main declarations

- `Papers.arxiv_2205_09049.IsAdmissibleMeasure`,
  `Papers.arxiv_2205_09049.isRegular_of_isAdmissibleMeasure`
- `Papers.arxiv_2205_09049.idMeasure`,
  `Papers.arxiv_2205_09049.isFiniteMeasure_idMeasure`,
  `Papers.arxiv_2205_09049.IsGraphCompatible`,
  `Papers.arxiv_2205_09049.condDist`,
  `Papers.arxiv_2205_09049.condDistZero`,
  `Papers.arxiv_2205_09049.isTjurCondProb_condDist`,
  `Papers.arxiv_2205_09049.condDist_eq_of_isTjurCondProb`,
  `Papers.arxiv_2205_09049.isProbabilityMeasure_condDist`,
  `Papers.arxiv_2205_09049.condDist_compl_fiber_eq_zero`,
  `Papers.arxiv_2205_09049.condDistZero_compl_range_bdyStar_eq_zero`,
  `Papers.arxiv_2205_09049.isTjurDecomposition_condDist`,
  `Papers.arxiv_2205_09049.condDist_compl_support_eq_zero`
- `Papers.arxiv_2205_09049.fiberHausdorffDensity`,
  `Papers.arxiv_2205_09049.disintegration_with_density`
- `Papers.arxiv_2205_09049.tjurDecomposition_map`,
  `Papers.arxiv_2205_09049.disintegration_orthInvariant`

## Source correspondence

Source file: `general-potentials.tex` (`arXiv:2205.09049v1`)

- `\label{def:admissible everything}`: `IsAdmissibleMeasure`, `isAdmissibleMeasure_def`,
  `isAdmissibleMeasure_iff`, `isRegular_of_isAdmissibleMeasure`.
- `\label{def:G-compatible}`: `idMeasure`, `idMeasure_def`, `isFiniteMeasure_idMeasure`,
  `IsGraphCompatible`, `isGraphCompatible_def`, `isGraphCompatible_iff`, `condDist`,
  `condDistZero`, `condDistZero_def`, `isTjurCondProb_condDist`, `condDist_eq_of_isTjurCondProb`,
  `isProbabilityMeasure_condDist`, `condDist_compl_fiber_eq_zero`,
  `condDistZero_compl_range_bdyStar_eq_zero`, `isTjurDecomposition_condDist`,
  `condDist_compl_support_eq_zero`.
- `\label{prop:disintegration with density}`: `fiberHausdorffDensity`,
  `fiberHausdorffDensity_def`, `disintegration_with_density`.
- `\label{lem:decompositions push forward}`: `tjurDecomposition_map`.
- `\label{prop:disintegration}`: `disintegration_orthInvariant`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_09049

open Filter Function Matrix InnerProductSpace MeasureTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal RealInnerProductSpace Topology

/-! ### Admissible Edge-Displacement Measures -/

section AdmissibleMeasures

/-- An edge-displacement Borel measure `μ` on `ED E d` is **admissible** if it is a finite
`O(d)`-invariant measure with positive total mass `0 < μ Set.univ` and finite first moment
`Integrable (fun W ↦ ‖W‖) μ`. On the finite-dimensional Euclidean space `ED E d`, every finite
Borel measure is automatically a Radon measure (`μ.Regular` and `μ.InnerRegularCompactLTTop`). -/
def IsAdmissibleMeasure (E : Type*) [Fintype E] [DecidableEq E] (d : ℕ)
    (μ : Measure (ED E d)) : Prop :=
  IsFiniteMeasure μ ∧ 0 < μ Set.univ ∧ Integrable (fun W : ED E d ↦ ‖W‖) μ ∧
    IsOrthInvariantED E d μ

/-- Definitional expansion of `IsAdmissibleMeasure`. -/
theorem isAdmissibleMeasure_def (E : Type*) [Fintype E] [DecidableEq E] (d : ℕ)
    (μ : Measure (ED E d)) :
    IsAdmissibleMeasure E d μ =
      (IsFiniteMeasure μ ∧ 0 < μ Set.univ ∧ Integrable (fun W : ED E d ↦ ‖W‖) μ ∧
        IsOrthInvariantED E d μ) := by rfl

@[simp]
theorem isAdmissibleMeasure_iff {E : Type*} [Fintype E] [DecidableEq E] {d : ℕ}
    {μ : Measure (ED E d)} :
    IsAdmissibleMeasure E d μ ↔
      IsFiniteMeasure μ ∧ 0 < μ Set.univ ∧ Integrable (fun W : ED E d ↦ ‖W‖) μ ∧
        IsOrthInvariantED E d μ := Iff.rfl

/-- An admissible measure is a finite measure. -/
theorem IsAdmissibleMeasure.isFiniteMeasure {E : Type*} [Fintype E] [DecidableEq E] {d : ℕ}
    {μ : Measure (ED E d)} (h : IsAdmissibleMeasure E d μ) : IsFiniteMeasure μ := h.1

/-- An admissible measure has positive total mass. -/
theorem IsAdmissibleMeasure.measure_univ_pos {E : Type*} [Fintype E] [DecidableEq E] {d : ℕ}
    {μ : Measure (ED E d)} (h : IsAdmissibleMeasure E d μ) : 0 < μ Set.univ := h.2.1

/-- An admissible measure has finite first moment `Integrable (fun W ↦ ‖W‖) μ`. -/
theorem IsAdmissibleMeasure.integrable_norm {E : Type*} [Fintype E] [DecidableEq E] {d : ℕ}
    {μ : Measure (ED E d)} (h : IsAdmissibleMeasure E d μ) :
    Integrable (fun W : ED E d ↦ ‖W‖) μ := h.2.2.1

/-- An admissible measure is `O(d)`-invariant. -/
theorem IsAdmissibleMeasure.isOrthInvariantED {E : Type*} [Fintype E] [DecidableEq E] {d : ℕ}
    {μ : Measure (ED E d)} (h : IsAdmissibleMeasure E d μ) :
    IsOrthInvariantED E d μ := h.2.2.2

/-- Every admissible measure on `ED E d` is a finite Radon measure (`μ.Regular` and
`μ.InnerRegularCompactLTTop`). -/
theorem isRegular_of_isAdmissibleMeasure {E : Type*} [Fintype E] [DecidableEq E] {d : ℕ}
    {μ : Measure (ED E d)} (h : IsAdmissibleMeasure E d μ) :
    μ.Regular ∧ μ.InnerRegularCompactLTTop := by
  have : IsFiniteMeasure μ := h.isFiniteMeasure
  exact ⟨inferInstance, inferInstance⟩

/-- An admissible measure on `ED E d` is regular (`Measure.Regular`). -/
theorem IsAdmissibleMeasure.regular {E : Type*} [Fintype E] [DecidableEq E] {d : ℕ}
    {μ : Measure (ED E d)} (h : IsAdmissibleMeasure E d μ) : μ.Regular :=
  (isRegular_of_isAdmissibleMeasure h).1

/-- An admissible measure on `ED E d` is inner regular for compact sets on finite-measure sets. -/
theorem IsAdmissibleMeasure.innerRegularCompactLTTop {E : Type*} [Fintype E] [DecidableEq E]
    {d : ℕ} {μ : Measure (ED E d)} (h : IsAdmissibleMeasure E d μ) :
    μ.InnerRegularCompactLTTop :=
  (isRegular_of_isAdmissibleMeasure h).2

end AdmissibleMeasures

/-! ### Graph Compatibility and Tjur Conditional Distributions -/

section CompatibilityAndCondDist

/-- Pushforward measure `μ_{\mathrm{ID}} := (\mathrm{proj}_{\mathrm{ID}})_\sharp μ` on
`ID G d`. -/
noncomputable def idMeasure {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (μ : Measure (ED E d)) : Measure (ID G d) :=
  μ.map (projIDSub G d)

/-- Definitional expansion of `idMeasure`. -/
theorem idMeasure_def {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (μ : Measure (ED E d)) :
    idMeasure G d μ = μ.map (projIDSub G d) := by rfl

/-- When `μ` is finite, its pushforward `idMeasure G d μ` on `ID G d` is finite. -/
theorem isFiniteMeasure_idMeasure {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) {μ : Measure (ED E d)} [IsFiniteMeasure μ] :
    IsFiniteMeasure (idMeasure G d μ) := by
  rw [idMeasure_def]
  exact Measure.isFiniteMeasure_map μ (projIDSub G d)

/-- An edge-displacement measure `μ` is **compatible with `G`** if `μ` is admissible and there
exists an open ball `Metric.ball (0 : ID G d) r` (`0 < r`) contained in `(idMeasure G d μ).support`
on which Tjur conditional probabilities of `μ` given `projIDSub G d W' = W` exist for every
`W ∈ Metric.ball (0 : ID G d) r`. Requiring `Metric.ball (0 : ID G d) r ⊆ (idMeasure G d μ).support`
explicitly captures Tjur's standing full-support assumption needed for uniqueness and Tjur's
equivalence theorem. -/
def IsGraphCompatible {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (μ : Measure (ED E d)) : Prop :=
  IsAdmissibleMeasure E d μ ∧
    ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : ID G d) r ⊆ (idMeasure G d μ).support ∧
      ∀ W ∈ Metric.ball (0 : ID G d) r,
        ∃ μW : Measure (ED E d), IsTjurCondProb μ (projIDSub G d) W μW

/-- Definitional expansion of `IsGraphCompatible`. -/
theorem isGraphCompatible_def {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (μ : Measure (ED E d)) :
    IsGraphCompatible G d μ =
      (IsAdmissibleMeasure E d μ ∧
        ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : ID G d) r ⊆ (idMeasure G d μ).support ∧
          ∀ W ∈ Metric.ball (0 : ID G d) r,
            ∃ μW : Measure (ED E d), IsTjurCondProb μ (projIDSub G d) W μW) := by rfl

@[simp]
theorem isGraphCompatible_iff {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} {d : ℕ} {μ : Measure (ED E d)} :
    IsGraphCompatible G d μ ↔
      IsAdmissibleMeasure E d μ ∧
        ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : ID G d) r ⊆ (idMeasure G d μ).support ∧
          ∀ W ∈ Metric.ball (0 : ID G d) r,
            ∃ μW : Measure (ED E d), IsTjurCondProb μ (projIDSub G d) W μW := Iff.rfl

/-- Any graph-compatible measure is admissible. -/
theorem IsGraphCompatible.isAdmissibleMeasure {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} {d : ℕ} {μ : Measure (ED E d)}
    (h : IsGraphCompatible G d μ) : IsAdmissibleMeasure E d μ := h.1

/-- Canonical Tjur conditional probability `μ_{\mathbf{G}}^W` of `μ` given `projIDSub G d Z = W`,
chosen when a Tjur conditional probability exists and defaulted to `0` otherwise. -/
noncomputable def condDist {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (μ : Measure (ED E d)) (W : ID G d) :
    Measure (ED E d) := by
  classical
  exact if h : ∃ μW : Measure (ED E d), IsTjurCondProb μ (projIDSub G d) W μW then h.choose else 0

/-- Distinguished Tjur conditional distribution `μ_{\mathbf{G}} := μ_{\mathbf{G}}^0` supported
on `LinearMap.range (bdyStar G d)`. -/
noncomputable def condDistZero {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (μ : Measure (ED E d)) : Measure (ED E d) :=
  condDist G d μ 0

/-- Definitional expansion of `condDistZero`. -/
theorem condDistZero_def {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (μ : Measure (ED E d)) :
    condDistZero G d μ = condDist G d μ 0 := by rfl

/-- When a Tjur conditional probability at `W` exists, `condDist G d μ W` satisfies
`IsTjurCondProb μ (projIDSub G d) W`. -/
theorem isTjurCondProb_condDist {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} {d : ℕ} {μ : Measure (ED E d)} {W : ID G d}
    (h : ∃ μW : Measure (ED E d), IsTjurCondProb μ (projIDSub G d) W μW) :
    IsTjurCondProb μ (projIDSub G d) W (condDist G d μ W) := by
  classical
  have heq : condDist G d μ W = h.choose := by
    dsimp only [condDist]
    split_ifs
    rfl
  rw [heq]
  exact h.choose_spec

/-- At any support point `W ∈ (idMeasure G d μ).support`, `condDist G d μ W` equals any Tjur
conditional probability `μW` at `W`. -/
theorem condDist_eq_of_isTjurCondProb {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} {d : ℕ} {μ : Measure (ED E d)} {W : ID G d}
    {μW : Measure (ED E d)} (hW : W ∈ (idMeasure G d μ).support)
    (h : IsTjurCondProb μ (projIDSub G d) W μW) :
    condDist G d μ W = μW :=
  (isTjurCondProb_condDist ⟨μW, h⟩).unique h hW

/-- When a Tjur conditional probability at `W` exists, `condDist G d μ W` is a probability
measure. -/
theorem isProbabilityMeasure_condDist {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} {d : ℕ} {μ : Measure (ED E d)} {W : ID G d}
    (h : ∃ μW : Measure (ED E d), IsTjurCondProb μ (projIDSub G d) W μW) :
    IsProbabilityMeasure (condDist G d μ W) :=
  (isTjurCondProb_condDist h).isProbabilityMeasure

/-- At any support point `W ∈ (idMeasure G d μ).support`, `condDist G d μ W` assigns measure zero
to the complement of the fiber `projIDSub G d ⁻¹' {W}`. -/
theorem condDist_compl_fiber_eq_zero {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} {d : ℕ} {μ : Measure (ED E d)} {W : ID G d}
    (hW : W ∈ (idMeasure G d μ).support)
    (h : ∃ μW : Measure (ED E d), IsTjurCondProb μ (projIDSub G d) W μW) :
    condDist G d μ W (projIDSub G d ⁻¹' {W})ᶜ = 0 :=
  (isTjurCondProb_condDist h).measure_compl_fiber_eq_zero (projIDSub G d).continuous hW

/-- The zero fiber `projIDSub G d ⁻¹' {(0 : ID G d)}` equals `LinearMap.range (bdyStar G d)`. -/
theorem preimage_projIDSub_singleton_zero {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    projIDSub G d ⁻¹' {(0 : ID G d)} = (LinearMap.range (bdyStar G d) : Set (ED E d)) := by
  ext Z
  simp only [mem_preimage, mem_singleton_iff, SetLike.mem_coe, projIDSub_def,
    Submodule.orthogonalProjectionOnto_eq_zero_iff, orthogonal_ID]

/-- At `0 ∈ (idMeasure G d μ).support`, `condDistZero G d μ` is concentrated on
`LinearMap.range (bdyStar G d)`. -/
theorem condDistZero_compl_range_bdyStar_eq_zero {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} {d : ℕ} {μ : Measure (ED E d)}
    (h0 : (0 : ID G d) ∈ (idMeasure G d μ).support)
    (h : ∃ μ0 : Measure (ED E d), IsTjurCondProb μ (projIDSub G d) 0 μ0) :
    condDistZero G d μ (LinearMap.range (bdyStar G d) : Set (ED E d))ᶜ = 0 := by
  rw [condDistZero_def, ← preimage_projIDSub_singleton_zero]
  exact condDist_compl_fiber_eq_zero h0 h

/-- By Tjur's Equivalence Theorem, `condDist G d μ` forms a Tjur measure decomposition of `μ`
along `projIDSub G d` over any open subset `U ⊆ (idMeasure G d μ).support` on which Tjur
conditional probabilities exist. -/
theorem isTjurDecomposition_condDist {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} {d : ℕ} {μ : Measure (ED E d)} [IsFiniteMeasure μ]
    {U : Set (ID G d)} (hU : IsOpen U) (hsupp : U ⊆ (idMeasure G d μ).support)
    (hcond : ∀ W ∈ U, ∃ μW : Measure (ED E d), IsTjurCondProb μ (projIDSub G d) W μW) :
    IsTjurDecomposition μ (projIDSub G d) U (condDist G d μ) (idMeasure G d μ) :=
  isTjurDecomposition_of_forall_isTjurCondProb (projIDSub G d).continuous hU hsupp
    fun W hW ↦ isTjurCondProb_condDist (hcond W hW)

private lemma exists_cc_zero_one_between_compact_open {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {K O : Set X} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ f : C_c(X, ℝ), (∀ x : X, 0 ≤ f x) ∧ (∀ x ∈ K, f x = 1) ∧ tsupport f ⊆ O := by
  obtain ⟨L, hL_comp, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨g, hg0, hg1, hg_mem⟩ := exists_continuous_zero_one_of_isCompact'
    hK isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKL)
  have hsupp : tsupport g ⊆ L := by
    refine closure_minimal (fun x hx ↦ ?_) hL_comp.isClosed
    by_contra hxL
    exact hx (hg0 fun hint ↦ hxL (interior_subset hint))
  exact ⟨⟨g, HasCompactSupport.of_support_subset_isCompact hL_comp
      ((subset_tsupport g).trans hsupp)⟩,
    fun x ↦ (hg_mem x).1, fun x hx ↦ hg1 hx, hsupp.trans hLO⟩

/-- For any support point `W ∈ (idMeasure G d μ).support` where a Tjur conditional probability
exists, `condDist G d μ W` assigns zero measure to every open `μ`-null set `O ⊆ ED E d`. -/
theorem condDist_eq_zero_of_isOpen_of_measure_eq_zero {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} {d : ℕ} {μ : Measure (ED E d)} {W : ID G d}
    (hW : W ∈ (idMeasure G d μ).support)
    (hex : ∃ μW : Measure (ED E d), IsTjurCondProb μ (projIDSub G d) W μW)
    {O : Set (ED E d)} (hO : IsOpen O) (hμO : μ O = 0) :
    condDist G d μ W O = 0 := by
  have hcond := isTjurCondProb_condDist hex
  have : IsProbabilityMeasure (condDist G d μ W) := hcond.isProbabilityMeasure
  rw [hO.measure_eq_iSup_isCompact (condDist G d μ W), ENNReal.iSup_eq_zero]
  intro K
  rw [ENNReal.iSup_eq_zero]
  intro hKO
  rw [ENNReal.iSup_eq_zero]
  intro hK_comp
  obtain ⟨f, hf_nonneg, hf_one, hf_supp⟩ :=
    exists_cc_zero_one_between_compact_open hK_comp hO hKO
  have hae_zero : f =ᵐ[μ] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hμO
    exact hf_supp (subset_tsupport f (Function.mem_support.mpr hx))
  have hint_zero : ∫ Z, f Z ∂condDist G d μ W = 0 := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [Real.dist_eq, sub_zero]
    obtain ⟨V, hV_open, hWV, hV⟩ := hcond.exists_isOpen_abs_sub_lt f hε
    have hV_pos : 0 < (idMeasure G d μ) V :=
      (Measure.mem_support_iff_forall W).mp hW V (hV_open.mem_nhds hWV)
    have hpre_zero : ∫ Z in projIDSub G d ⁻¹' V, f Z ∂μ = 0 :=
      integral_eq_zero_of_ae (ae_restrict_of_ae hae_zero)
    have hb := hV V hV_open.measurableSet Subset.rfl hV_pos
    rw [hpre_zero, mul_zero, sub_zero] at hb
    exact hb.le
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hind_le : ∀ Z : ED E d, K.indicator (1 : ED E d → ℝ) Z ≤ f Z := fun Z ↦ by
    by_cases hZ : Z ∈ K
    · simp [hZ, hf_one Z hZ]
    · simp [hZ, hf_nonneg Z]
  have hreal_le : (condDist G d μ W).real K ≤ ∫ Z, f Z ∂condDist G d μ W := by
    calc (condDist G d μ W).real K
      _ = ∫ Z, K.indicator (1 : ED E d → ℝ) Z ∂condDist G d μ W := by
          rw [integral_indicator hK_meas]; simp
      _ ≤ ∫ Z, f Z ∂condDist G d μ W :=
          integral_mono ((integrableOn_const).integrable_indicator hK_meas)
            (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) hind_le
  rw [hint_zero] at hreal_le
  exact (measureReal_eq_zero_iff (h := measure_ne_top _ K)).mp
    (le_antisymm hreal_le measureReal_nonneg)

/-- At any support point `W ∈ (idMeasure G d μ).support` where a Tjur conditional probability
exists, `condDist G d μ W` assigns measure zero to `(μ.support)ᶜ` (so its support is contained in
`μ.support`). -/
theorem condDist_compl_support_eq_zero {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} {d : ℕ} {μ : Measure (ED E d)} {W : ID G d}
    (hW : W ∈ (idMeasure G d μ).support)
    (hex : ∃ μW : Measure (ED E d), IsTjurCondProb μ (projIDSub G d) W μW) :
    condDist G d μ W (μ.support)ᶜ = 0 :=
  condDist_eq_zero_of_isOpen_of_measure_eq_zero hW hex Measure.isClosed_support.isOpen_compl
    Measure.measure_compl_support

end CompatibilityAndCondDist

/-! ### Disintegration with Continuous Rapidly-Decaying Density -/

section DisintegrationWithDensity

/-- Fiber Hausdorff integral density
`m_W = \int_{\mathrm{proj}_{\mathrm{ID}}^{-1}(W)} p(Z)\, \mathcal{H}^{d(|V|-1)}(dZ)`
for a density `p : ED E d → ℝ` along `projIDSub G d`. -/
noncomputable def fiberHausdorffDensity {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (p : ED E d → ℝ) (W : ID G d) : ℝ :=
  ∫ Z in projIDSub G d ⁻¹' {W}, p Z ∂μHE[d * (Fintype.card V - 1)]

/-- Definitional expansion of `fiberHausdorffDensity`. -/
theorem fiberHausdorffDensity_def {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (p : ED E d → ℝ) (W : ID G d) :
    fiberHausdorffDensity G d p W =
      ∫ Z in projIDSub G d ⁻¹' {W}, p Z ∂μHE[d * (Fintype.card V - 1)] := by rfl

@[simp]
private lemma projIDSub_coe {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (W : ID G d) :
    projIDSub G d (W : ED E d) = W := by
  rw [projIDSub_def]
  exact (ID G d).orthogonalProjectionOnto_mem_subspace_eq_self W

private lemma ker_projIDSub_eq_range_bdyStar {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    LinearMap.ker (projIDSub G d).toLinearMap = LinearMap.range (bdyStar G d) := by
  rw [projIDSub_toLinearMap_eq]
  ext Z
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    Submodule.orthogonalProjectionOnto_eq_zero_iff, orthogonal_ID]

private lemma finrank_ker_projIDSub {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ) :
    Module.finrank ℝ (LinearMap.ker (projIDSub G d).toLinearMap) = d * (Fintype.card V - 1) := by
  rw [ker_projIDSub_eq_range_bdyStar, finrank_range_bdyStar hconn d]

private lemma finrank_ed_sub_id {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ) :
    Module.finrank ℝ (ED E d) - Module.finrank ℝ (ID G d) = d * (Fintype.card V - 1) := by
  have hsum := (ID G d).finrank_add_finrank_orthogonal
  rw [orthogonal_ID, finrank_range_bdyStar hconn d] at hsum
  omega

private lemma restrict_hausdorff_preimage_projIDSub_eq_map {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ) (W : ID G d) :
    μHE[d * (Fintype.card V - 1)].restrict (projIDSub G d ⁻¹' {W}) =
      (volume : Measure (LinearMap.ker (projIDSub G d).toLinearMap)).map
        (fun a ↦ (W : ED E d) + a.1) := by
  let K := LinearMap.ker (projIDSub G d).toLinearMap
  let φ : K → ED E d := fun a ↦ (W : ED E d) + a.1
  have hφ : Isometry φ := (isometry_add_left (W : ED E d)).comp isometry_subtype_coe
  have hrange : Set.range φ = projIDSub G d ⁻¹' {W} := by
    ext Z
    simp only [Set.mem_range, mem_preimage, mem_singleton_iff, φ]
    constructor
    · rintro ⟨a, rfl⟩
      have ha : projIDSub G d a.1 = 0 := a.2
      rw [map_add, projIDSub_coe, ha, add_zero]
    · intro hZ
      have ha : Z - (W : ED E d) ∈ K := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hZ, projIDSub_coe, sub_self]
      exact ⟨⟨Z - (W : ED E d), ha⟩, add_sub_cancel (W : ED E d) Z⟩
  rw [← finrank_ker_projIDSub hconn d, ← hrange, ← hφ.map_euclideanHausdorffMeasure,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume]

private lemma integral_fiber_eq_ker {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ)
    {g : ED E d → ℝ} (hg : Continuous g) (W : ID G d) :
    ∫ Z in projIDSub G d ⁻¹' {W}, g Z ∂μHE[d * (Fintype.card V - 1)] =
      ∫ a : LinearMap.ker (projIDSub G d).toLinearMap, g ((W : ED E d) + a.1) ∂volume := by
  rw [restrict_hausdorff_preimage_projIDSub_eq_map hconn d W]
  exact integral_map (continuous_const.add continuous_subtype_val).aemeasurable
    hg.aestronglyMeasurable

private lemma integrable_jap_pow {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] :
    let m : ℕ := Module.finrank ℝ F + 1
    Integrable (fun x : F ↦ ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((2 * m : ℕ) : ℝ) / 2)) volume := by
  intro m
  refine integrable_rpow_neg_one_add_norm_sq (E := F) (μ := volume) ?_
  norm_cast
  omega

private lemma rpow_neg_two_mul_le_jap {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    (x ^ (2 * m))⁻¹ ≤ 2 ^ (m : ℝ) * ((1 : ℝ) + x ^ 2) ^ (-((2 * m : ℕ) : ℝ) / 2) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  have hexp : -((2 * m : ℕ) : ℝ) / 2 = -(m : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast]
  have hle : 1 + x ^ 2 ≤ 2 * x ^ 2 := by linarith
  have hpow : (1 + x ^ 2) ^ m ≤ (2 * x ^ 2) ^ m := pow_le_pow_left₀ (by positivity) hle m
  have hinv : ((2 * x ^ 2) ^ m)⁻¹ ≤ ((1 + x ^ 2) ^ m)⁻¹ := inv_anti₀ (by positivity) hpow
  rw [mul_pow, ← pow_mul, mul_inv] at hinv
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  calc (x ^ (2 * m))⁻¹
    _ = 2 ^ m * ((2 : ℝ) ^ m)⁻¹ * (x ^ (m * 2))⁻¹ := by rw [mul_comm m 2]; field_simp [h2pos.ne']
    _ = 2 ^ m * (((2 : ℝ) ^ m)⁻¹ * (x ^ (2 * m))⁻¹) := by rw [mul_comm m 2]; ring
    _ ≤ 2 ^ m * ((1 + x ^ 2) ^ m)⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 2 ^ m * ((1 + x ^ 2) ^ m)⁻¹ := rfl

private lemma one_le_const_mul_jap {F : Type*} [NormedAddCommGroup F] {R₀ : ℝ} (_hR₀ : 0 ≤ R₀)
    (m : ℕ) {x : F} (hx : ‖x‖ ≤ R₀) :
    1 ≤ (1 + R₀ ^ 2) ^ m * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((2 * m : ℕ) : ℝ) / 2) := by
  have hexp : -((2 * m : ℕ) : ℝ) / 2 = -(m : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hsq : 1 + ‖x‖ ^ 2 ≤ 1 + R₀ ^ 2 := by
    have : ‖x‖ ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    linarith
  have hpow : (1 + ‖x‖ ^ 2) ^ m ≤ (1 + R₀ ^ 2) ^ m := pow_le_pow_left₀ (by positivity) hsq m
  calc (1 : ℝ) = (1 + ‖x‖ ^ 2) ^ m * ((1 + ‖x‖ ^ 2) ^ m)⁻¹ := by
        field_simp [(pow_pos (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2) m).ne']
    _ ≤ (1 + R₀ ^ 2) ^ m * ((1 + ‖x‖ ^ 2) ^ m)⁻¹ :=
        mul_le_mul_of_nonneg_right hpow (by positivity)

private lemma exists_bound_mul_jap_ed {E : Type*} [Fintype E] {d : ℕ}
    {p : ED E d → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ Z, 0 ≤ p Z)
    (hp_decay : ∀ n : ℤ,
      Asymptotics.IsLittleO (Filter.comap norm Filter.atTop) p (fun Z ↦ ‖Z‖ ^ n)) :
    let m : ℕ := Module.finrank ℝ (ED E d) + 1
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ED E d,
      (1 + ‖Z‖) * p Z ≤ C * ((1 : ℝ) + ‖Z‖ ^ 2) ^ (-((2 * m : ℕ) : ℝ) / 2) := by
  intro m
  let n : ℤ := -(2 * (m : ℤ) + 1)
  have hlim := (hp_decay n).bound zero_lt_one
  rw [Filter.eventually_comap, Filter.eventually_atTop] at hlim
  obtain ⟨R, hR⟩ := hlim
  let R₀ : ℝ := max R 1
  have hR₀_ge1 : 1 ≤ R₀ := le_max_right R 1
  have hR₀_nonneg : 0 ≤ R₀ := zero_le_one.trans hR₀_ge1
  have hcomp : IsCompact (Metric.closedBall (0 : ED E d) R₀) := isCompact_closedBall 0 R₀
  have hne : (Metric.closedBall (0 : ED E d) R₀).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR₀_nonneg⟩
  have hcont_g : Continuous (fun Z : ED E d ↦ (1 + ‖Z‖) * p Z) :=
    (continuous_const.add continuous_norm).mul hp_cont
  obtain ⟨Zmax, -, hZmax⟩ := hcomp.exists_isMaxOn hne hcont_g.continuousOn
  let M₀ : ℝ := max ((1 + ‖Zmax‖) * p Zmax) 0
  let C : ℝ := max (M₀ * (1 + R₀ ^ 2) ^ m) (2 * 2 ^ (m : ℝ))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun Z ↦ ?_⟩
  by_cases hZ : R₀ ≤ ‖Z‖
  · have hZ1 : 1 ≤ ‖Z‖ := hR₀_ge1.trans hZ
    have hZ_pos : 0 < ‖Z‖ := lt_of_lt_of_le zero_lt_one hZ1
    have hpZ := hR ‖Z‖ (le_max_left R 1 |>.trans hZ) Z rfl
    rw [one_mul, Real.norm_of_nonneg (hp_nonneg Z),
      Real.norm_of_nonneg (zpow_nonneg (norm_nonneg Z) n)] at hpZ
    have hmul : (1 + ‖Z‖) * p Z ≤ 2 * (‖Z‖ ^ (2 * m))⁻¹ := by
      have h1Z : 1 + ‖Z‖ ≤ 2 * ‖Z‖ := by linarith
      have hpow_eq : (2 * ‖Z‖) * ‖Z‖ ^ n = 2 * (‖Z‖ ^ (2 * m))⁻¹ := by
        have hn : n = -((2 * m : ℕ) : ℤ) + (-1 : ℤ) := by dsimp [n]; omega
        rw [hn, zpow_add₀ hZ_pos.ne', _root_.zpow_neg_one, _root_.zpow_neg, zpow_natCast]
        field_simp [hZ_pos.ne']
      calc (1 + ‖Z‖) * p Z
        _ ≤ (2 * ‖Z‖) * ‖Z‖ ^ n := mul_le_mul h1Z hpZ (hp_nonneg Z) (by positivity)
        _ = 2 * (‖Z‖ ^ (2 * m))⁻¹ := hpow_eq
    have hjap := rpow_neg_two_mul_le_jap hZ1 m
    calc (1 + ‖Z‖) * p Z
      _ ≤ 2 * (2 ^ (m : ℝ) * ((1 : ℝ) + ‖Z‖ ^ 2) ^ (-((2 * m : ℕ) : ℝ) / 2)) :=
          hmul.trans (mul_le_mul_of_nonneg_left hjap zero_le_two)
      _ = (2 * 2 ^ (m : ℝ)) * ((1 : ℝ) + ‖Z‖ ^ 2) ^ (-((2 * m : ℕ) : ℝ) / 2) := by ring
      _ ≤ C * ((1 : ℝ) + ‖Z‖ ^ 2) ^ (-((2 * m : ℕ) : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hZle : ‖Z‖ ≤ R₀ := le_of_not_ge hZ
    have hZball : Z ∈ Metric.closedBall (0 : ED E d) R₀ := by simpa using hZle
    have hleM₀ : (1 + ‖Z‖) * p Z ≤ M₀ := (hZmax hZball).trans (le_max_left _ _)
    have hjap := one_le_const_mul_jap hR₀_nonneg m hZle
    have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
    calc (1 + ‖Z‖) * p Z
      _ ≤ M₀ := hleM₀
      _ = M₀ * 1 := (mul_one M₀).symm
      _ ≤ M₀ * ((1 + R₀ ^ 2) ^ m * ((1 : ℝ) + ‖Z‖ ^ 2) ^ (-((2 * m : ℕ) : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hjap hM₀_nn
      _ = (M₀ * (1 + R₀ ^ 2) ^ m) * ((1 : ℝ) + ‖Z‖ ^ 2) ^ (-((2 * m : ℕ) : ℝ) / 2) := by ring
      _ ≤ C * ((1 : ℝ) + ‖Z‖ ^ 2) ^ (-((2 * m : ℕ) : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

private lemma exists_uniform_bound_mul_jap_ker {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) {p : ED E d → ℝ}
    (hp_cont : Continuous p) (hp_nonneg : ∀ Z, 0 ≤ p Z)
    (hp_decay : ∀ n : ℤ,
      Asymptotics.IsLittleO (Filter.comap norm Filter.atTop) p (fun Z ↦ ‖Z‖ ^ n))
    (W₀ : ID G d) :
    let K := LinearMap.ker (projIDSub G d).toLinearMap
    let m : ℕ := Module.finrank ℝ K + 1
    ∃ C : ℝ, 0 < C ∧ ∀ W ∈ Metric.ball W₀ 1, ∀ a : K,
      p ((W : ED E d) + a.1) ≤ C * ((1 : ℝ) + ‖a‖ ^ 2) ^ (-((2 * m : ℕ) : ℝ) / 2) := by
  intro K m
  let n : ℤ := -(2 * (m : ℤ))
  have hlim := (hp_decay n).bound zero_lt_one
  rw [Filter.eventually_comap, Filter.eventually_atTop] at hlim
  obtain ⟨R, hR⟩ := hlim
  let R₀ : ℝ := max R 1
  have hR₀_ge1 : 1 ≤ R₀ := le_max_right R 1
  have hR₀_nonneg : 0 ≤ R₀ := zero_le_one.trans hR₀_ge1
  let B := ‖W₀‖ + 1 + R₀
  have hB_nonneg : 0 ≤ B := by positivity
  have hcomp : IsCompact (Metric.closedBall (0 : ED E d) B) := isCompact_closedBall 0 B
  have hne : (Metric.closedBall (0 : ED E d) B).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hB_nonneg⟩
  obtain ⟨Zmax, -, hZmax⟩ := hcomp.exists_isMaxOn hne hp_cont.continuousOn
  let M₀ : ℝ := max (p Zmax) 0
  let C : ℝ := max (M₀ * (1 + R₀ ^ 2) ^ m) (2 ^ (m : ℝ))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun W hW a ↦ ?_⟩
  by_cases ha : R₀ ≤ ‖a‖
  · have ha1 : 1 ≤ ‖a‖ := hR₀_ge1.trans ha
    have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le zero_lt_one ha1
    have horth : ⟪(W : ED E d), a.1⟫_ℝ = 0 := by
      have ha_orth : a.1 ∈ (ID G d)ᗮ := by
        rw [orthogonal_ID, ← ker_projIDSub_eq_range_bdyStar G d]
        exact a.2
      exact ha_orth (W : ED E d) W.2
    have hnorm_sq : ‖(W : ED E d) + a.1‖ ^ 2 = ‖(W : ED E d)‖ ^ 2 + ‖a.1‖ ^ 2 := by
      rw [sq, sq, sq]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    have ha_le : ‖a‖ ≤ ‖(W : ED E d) + a.1‖ := by
      have hsq : ‖a‖ ^ 2 ≤ ‖(W : ED E d) + a.1‖ ^ 2 := by
        rw [hnorm_sq]
        exact le_add_of_nonneg_left (sq_nonneg _)
      nlinarith [norm_nonneg a, norm_nonneg ((W : ED E d) + a.1)]
    have hpZ := hR ‖(W : ED E d) + a.1‖ (le_max_left R 1 |>.trans (ha.trans ha_le)) _ rfl
    rw [one_mul, Real.norm_of_nonneg (hp_nonneg _),
      Real.norm_of_nonneg (zpow_nonneg (norm_nonneg _) n)] at hpZ
    have hpow_le : ‖(W : ED E d) + a.1‖ ^ n ≤ (‖a‖ ^ (2 * m))⁻¹ := by
      rw [show n = -((2 * m : ℕ) : ℤ) from by dsimp [n],
        _root_.zpow_neg, zpow_natCast]
      exact inv_anti₀ (pow_pos ha_pos _) (pow_le_pow_left₀ ha_pos.le ha_le (2 * m))
    calc p ((W : ED E d) + a.1)
      _ ≤ (‖a‖ ^ (2 * m))⁻¹ := hpZ.trans hpow_le
      _ ≤ 2 ^ (m : ℝ) * ((1 : ℝ) + ‖a‖ ^ 2) ^ (-((2 * m : ℕ) : ℝ) / 2) :=
          rpow_neg_two_mul_le_jap ha1 m
      _ ≤ C * ((1 : ℝ) + ‖a‖ ^ 2) ^ (-((2 * m : ℕ) : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hale : ‖a‖ ≤ R₀ := le_of_not_ge ha
    have hW_bound : ‖W‖ ≤ ‖W₀‖ + 1 := by
      have hdist : ‖W - W₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hW
      calc ‖W‖ = ‖(W - W₀) + W₀‖ := by abel_nf
        _ ≤ ‖W - W₀‖ + ‖W₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖W₀‖ := by linarith
        _ = ‖W₀‖ + 1 := by ring
    have hZball : (W : ED E d) + a.1 ∈ Metric.closedBall (0 : ED E d) B := by
      simp only [Metric.mem_closedBall, dist_zero_right]
      calc ‖(W : ED E d) + a.1‖ ≤ ‖(W : ED E d)‖ + ‖a.1‖ := norm_add_le _ _
        _ = ‖W‖ + ‖a‖ := by simp
        _ ≤ (‖W₀‖ + 1) + R₀ := add_le_add hW_bound hale
    have hleM₀ : p ((W : ED E d) + a.1) ≤ M₀ := (hZmax hZball).trans (le_max_left _ _)
    have hjap := one_le_const_mul_jap hR₀_nonneg m hale
    have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
    calc p ((W : ED E d) + a.1)
      _ ≤ M₀ := hleM₀
      _ = M₀ * 1 := (mul_one M₀).symm
      _ ≤ M₀ * ((1 + R₀ ^ 2) ^ m * ((1 : ℝ) + ‖a‖ ^ 2) ^ (-((2 * m : ℕ) : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hjap hM₀_nn
      _ = (M₀ * (1 + R₀ ^ 2) ^ m) * ((1 : ℝ) + ‖a‖ ^ 2) ^ (-((2 * m : ℕ) : ℝ) / 2) := by ring
      _ ≤ C * ((1 : ℝ) + ‖a‖ ^ 2) ^ (-((2 * m : ℕ) : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

private lemma integrable_ker_shift_of_isLittleO {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) {p : ED E d → ℝ}
    (hp_cont : Continuous p) (hp_nonneg : ∀ Z, 0 ≤ p Z)
    (hp_decay : ∀ n : ℤ,
      Asymptotics.IsLittleO (Filter.comap norm Filter.atTop) p (fun Z ↦ ‖Z‖ ^ n))
    (W : ID G d) :
    Integrable (fun a : LinearMap.ker (projIDSub G d).toLinearMap ↦ p ((W : ED E d) + a.1))
      volume := by
  let K := LinearMap.ker (projIDSub G d).toLinearMap
  obtain ⟨C, -, hC⟩ := exists_uniform_bound_mul_jap_ker G d hp_cont hp_nonneg hp_decay W
  refine (integrable_jap_pow (F := K).const_mul C).mono' ?_ (Filter.Eventually.of_forall fun a ↦ ?_)
  · exact (hp_cont.comp (continuous_const.add continuous_subtype_val)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (hp_nonneg _)]
    exact hC W (Metric.mem_ball_self zero_lt_one) a

private lemma continuous_fiber_mul_p {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ)
    {p : ED E d → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ Z, 0 ≤ p Z)
    (hp_decay : ∀ n : ℤ,
      Asymptotics.IsLittleO (Filter.comap norm Filter.atTop) p (fun Z ↦ ‖Z‖ ^ n))
    (f : C_c(ED E d, ℝ)) :
    Continuous (fun W : ID G d ↦
      ∫ Z in projIDSub G d ⁻¹' {W}, f Z * p Z ∂μHE[d * (Fintype.card V - 1)]) := by
  have hfg_cont : Continuous (fun Z : ED E d ↦ f Z * p Z) := (map_continuous f).mul hp_cont
  have hfib_eq :
      (fun W : ID G d ↦
        ∫ Z in projIDSub G d ⁻¹' {W}, f Z * p Z ∂μHE[d * (Fintype.card V - 1)]) =
      fun W : ID G d ↦
        ∫ a : LinearMap.ker (projIDSub G d).toLinearMap,
          (fun Z ↦ f Z * p Z) ((W : ED E d) + a.1) ∂volume :=
    funext fun W ↦ integral_fiber_eq_ker hconn d hfg_cont W
  rw [hfib_eq, continuous_iff_continuousAt]
  intro W₀
  let K := LinearMap.ker (projIDSub G d).toLinearMap
  obtain ⟨C, _, hC⟩ := exists_uniform_bound_mul_jap_ker G d hp_cont hp_nonneg hp_decay W₀
  let m : ℕ := Module.finrank ℝ K + 1
  let bound : K → ℝ := fun a ↦
    ‖f.toBoundedContinuousFunction‖ * (C * ((1 : ℝ) + ‖a‖ ^ 2) ^ (-((2 * m : ℕ) : ℝ) / 2))
  refine continuousAt_of_dominated (bound := bound) ?_ ?_
    ((integrable_jap_pow.const_mul C).const_mul ‖f.toBoundedContinuousFunction‖) ?_
  · exact Filter.Eventually.of_forall fun W ↦
      (hfg_cont.comp (continuous_const.add continuous_subtype_val)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds W₀ zero_lt_one] with W hW
    refine Filter.Eventually.of_forall fun a ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nonneg _)]
    exact mul_le_mul (f.toBoundedContinuousFunction.norm_coe_le_norm _) (hC W hW a)
      (hp_nonneg _) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun a ↦
      (hfg_cont.comp (continuous_subtype_val.add continuous_const)).continuousAt

private lemma continuous_fiberHausdorffDensity {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ)
    {p : ED E d → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ Z, 0 ≤ p Z)
    (hp_decay : ∀ n : ℤ,
      Asymptotics.IsLittleO (Filter.comap norm Filter.atTop) p (fun Z ↦ ‖Z‖ ^ n)) :
    Continuous (fiberHausdorffDensity G d p) := by
  have hfib_eq : fiberHausdorffDensity G d p =
      fun W : ID G d ↦
        ∫ a : LinearMap.ker (projIDSub G d).toLinearMap, p ((W : ED E d) + a.1) ∂volume :=
    funext fun W ↦ by
      rw [fiberHausdorffDensity_def, integral_fiber_eq_ker hconn d hp_cont W]
  rw [hfib_eq, continuous_iff_continuousAt]
  intro W₀
  let K := LinearMap.ker (projIDSub G d).toLinearMap
  obtain ⟨C, -, hC⟩ := exists_uniform_bound_mul_jap_ker G d hp_cont hp_nonneg hp_decay W₀
  let m : ℕ := Module.finrank ℝ K + 1
  let bound : K → ℝ := fun a ↦ C * ((1 : ℝ) + ‖a‖ ^ 2) ^ (-((2 * m : ℕ) : ℝ) / 2)
  refine continuousAt_of_dominated (bound := bound) ?_ ?_ (integrable_jap_pow.const_mul C) ?_
  · exact Filter.Eventually.of_forall fun W ↦
      (hp_cont.comp (continuous_const.add continuous_subtype_val)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds W₀ zero_lt_one] with W hW
    refine Filter.Eventually.of_forall fun a ↦ ?_
    rw [Real.norm_of_nonneg (hp_nonneg _)]
    exact hC W hW a
  · exact Filter.Eventually.of_forall fun a ↦
      (hp_cont.comp (continuous_subtype_val.add continuous_const)).continuousAt

private lemma fiberHausdorffDensity_pos_of_mem {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) {d : ℕ}
    {p : ED E d → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ Z, 0 ≤ p Z)
    (hp_decay : ∀ n : ℤ,
      Asymptotics.IsLittleO (Filter.comap norm Filter.atTop) p (fun Z ↦ ‖Z‖ ^ n))
    {U' : Set (ED E d)} {U : Set (ID G d)}
    (himg : projIDSub G d '' U' = U) (hp_pos : ∀ Z ∈ U', 0 < p Z)
    {W : ID G d} (hW : W ∈ U) :
    0 < fiberHausdorffDensity G d p W := by
  rw [fiberHausdorffDensity_def, integral_fiber_eq_ker hconn d hp_cont]
  rw [← himg] at hW
  obtain ⟨Z₀, hZ₀U', hZ₀W⟩ := hW
  let K := LinearMap.ker (projIDSub G d).toLinearMap
  have ha₀_mem : Z₀ - (W : ED E d) ∈ K := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hZ₀W, projIDSub_coe, sub_self]
  let a₀ : K := ⟨Z₀ - (W : ED E d), ha₀_mem⟩
  have hZa₀ : (W : ED E d) + a₀.1 = Z₀ := by simp [a₀]
  let q : K → ℝ := fun a ↦ p ((W : ED E d) + a.1)
  have hq_cont : Continuous q := hp_cont.comp (continuous_const.add continuous_subtype_val)
  have hq_pos : 0 < q a₀ := by simpa [q, hZa₀] using hp_pos Z₀ hZ₀U'
  have hq_int : Integrable q volume :=
    integrable_ker_shift_of_isLittleO G d hp_cont hp_nonneg hp_decay W
  have hnhds : {a : K | q a₀ / 2 < q a} ∈ 𝓝 a₀ :=
    hq_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hq_pos))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hball_pos : 0 < (volume : Measure K).real (Metric.ball a₀ δ) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume a₀ hδ).ne' measure_ball_lt_top.ne
  have hlower : (q a₀ / 2) * (volume : Measure K).real (Metric.ball a₀ δ) ≤
      ∫ a in Metric.ball a₀ δ, q a ∂volume := by
    rw [← mul_comm ((volume : Measure K).real (Metric.ball a₀ δ)), ← smul_eq_mul,
      ← setIntegral_const]
    exact setIntegral_mono_on integrableOn_const hq_int.integrableOn measurableSet_ball
      fun a ha ↦ (hball ha).le
  have hmono : ∫ a in Metric.ball a₀ δ, q a ∂volume ≤ ∫ a : K, q a ∂volume :=
    setIntegral_le_integral hq_int (Filter.Eventually.of_forall fun a ↦ hp_nonneg _)
  exact (mul_pos (half_pos hq_pos) hball_pos).trans_le (hlower.trans hmono)

private lemma idMeasure_eq_withDensity_fiberHausdorffDensity {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) {d : ℕ}
    {p : ED E d → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ Z, 0 ≤ p Z)
    (hp_decay : ∀ n : ℤ,
      Asymptotics.IsLittleO (Filter.comap norm Filter.atTop) p (fun Z ↦ ‖Z‖ ^ n))
    {μ : Measure (ED E d)} (hμ : μ = volume.withDensity (fun Z ↦ ENNReal.ofReal (p Z))) :
    idMeasure G d μ =
      volume.withDensity fun W ↦ ENNReal.ofReal (fiberHausdorffDensity G d p W) := by
  ext B hB
  rw [idMeasure_def, Measure.map_apply (projIDSub G d).continuous.measurable hB, hμ,
    withDensity_apply _ (hB.preimage (projIDSub G d).continuous.measurable),
    withDensity_apply _ hB, ← lintegral_indicator hB]
  let g : ED E d → ℝ≥0∞ :=
    (projIDSub G d ⁻¹' B).indicator fun Z ↦ ENNReal.ofReal (p Z)
  have hg_meas : AEMeasurable g volume :=
    ((hp_cont.measurable.ennreal_ofReal).indicator
      (hB.preimage (projIDSub G d).continuous.measurable)).aemeasurable
  have hslice := Submodule.lintegral_setLIntegral_preimage_orthogonalProjectionOnto
    (ID G d) hg_meas
  rw [← lintegral_indicator (hB.preimage (projIDSub G d).continuous.measurable), ← hslice]
  congr 1
  ext W
  have hpre : (ID G d).orthogonalProjectionOnto ⁻¹' {W} = projIDSub G d ⁻¹' {W} := by
    rw [projIDSub_def]
  rw [finrank_ed_sub_id hconn d, hpre]
  by_cases hW : W ∈ B
  · rw [indicator_of_mem hW]
    have hcongr : ∫⁻ Z in projIDSub G d ⁻¹' {W}, g Z ∂μHE[d * (Fintype.card V - 1)] =
        ∫⁻ Z in projIDSub G d ⁻¹' {W}, ENNReal.ofReal (p Z) ∂μHE[d * (Fintype.card V - 1)] := by
      refine setLIntegral_congr_fun
        ((measurableSet_singleton W).preimage (projIDSub G d).continuous.measurable)
        fun Z hZW ↦ ?_
      have hZW_eq : projIDSub G d Z = W := hZW
      have hZW' : projIDSub G d Z ∈ B := hZW_eq.symm ▸ hW
      simp [g, hZW']
    rw [hcongr, restrict_hausdorff_preimage_projIDSub_eq_map hconn d W,
      lintegral_map (f := fun Z ↦ ENNReal.ofReal (p Z))
        (g := fun a : LinearMap.ker (projIDSub G d).toLinearMap ↦ (W : ED E d) + a.1)
        (hp_cont.measurable.ennreal_ofReal)
        (continuous_const.add continuous_subtype_val :
          Continuous fun a : LinearMap.ker (projIDSub G d).toLinearMap ↦
            (W : ED E d) + a.1).measurable]
    have h_int := integrable_ker_shift_of_isLittleO G d hp_cont hp_nonneg hp_decay W
    rw [← ofReal_integral_eq_lintegral_ofReal h_int
        (Filter.Eventually.of_forall fun _ ↦ hp_nonneg _),
      fiberHausdorffDensity_def, integral_fiber_eq_ker hconn d hp_cont]
  · rw [indicator_of_notMem hW]
    have hcongr : ∫⁻ Z in projIDSub G d ⁻¹' {W}, g Z ∂μHE[d * (Fintype.card V - 1)] =
        ∫⁻ _ in projIDSub G d ⁻¹' {W}, (0 : ℝ≥0∞) ∂μHE[d * (Fintype.card V - 1)] := by
      refine setLIntegral_congr_fun
        ((measurableSet_singleton W).preimage (projIDSub G d).continuous.measurable)
        fun Z hZW ↦ ?_
      have hZW_eq : projIDSub G d Z = W := hZW
      have hZW' : projIDSub G d Z ∉ B := hZW_eq.symm ▸ hW
      simp [g, hZW']
    rw [hcongr]
    simp

private lemma isProbabilityMeasure_fiberDensity {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) {d : ℕ}
    {p : ED E d → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ Z, 0 ≤ p Z)
    (hp_decay : ∀ n : ℤ,
      Asymptotics.IsLittleO (Filter.comap norm Filter.atTop) p (fun Z ↦ ‖Z‖ ^ n))
    {W : ID G d} (hmW_pos : 0 < fiberHausdorffDensity G d p W) :
    IsProbabilityMeasure
      ((μHE[d * (Fintype.card V - 1)].restrict (projIDSub G d ⁻¹' {W})).withDensity
        (fun Z ↦ ENNReal.ofReal ((fiberHausdorffDensity G d p W)⁻¹ * p Z))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    restrict_hausdorff_preimage_projIDSub_eq_map hconn d W,
    lintegral_map (f := fun Z ↦ ENNReal.ofReal ((fiberHausdorffDensity G d p W)⁻¹ * p Z))
      (g := fun a : LinearMap.ker (projIDSub G d).toLinearMap ↦ (W : ED E d) + a.1)
      ((continuous_const.mul hp_cont).measurable.ennreal_ofReal)
      (continuous_const.add continuous_subtype_val :
        Continuous fun a : LinearMap.ker (projIDSub G d).toLinearMap ↦
          (W : ED E d) + a.1).measurable]
  have hker_int := integrable_ker_shift_of_isLittleO G d hp_cont hp_nonneg hp_decay W
  have hnn : ∀ a : LinearMap.ker (projIDSub G d).toLinearMap,
      0 ≤ (fiberHausdorffDensity G d p W)⁻¹ * p ((W : ED E d) + a.1) := fun _ ↦
    mul_nonneg (inv_nonneg.mpr hmW_pos.le) (hp_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal (hker_int.const_mul _)
    (Filter.Eventually.of_forall hnn), integral_const_mul,
    ← integral_fiber_eq_ker hconn d hp_cont, ← fiberHausdorffDensity_def,
    inv_mul_cancel₀ hmW_pos.ne', ENNReal.ofReal_one]

/-- Disintegration of an `O(d)`-invariant edge-displacement measure with continuous,
rapidly-decaying Lebesgue density. Under the
hypotheses that `G` is connected, `p` is continuous, nonnegative, strictly positive on an open
set `U'` with `projIDSub G d '' U' = U` and `0 ∈ U`, and `p(Z) = o(‖Z‖^n)` for every `n : ℤ`:
- `μ` is admissible and `G`-compatible;
- `fiberHausdorffDensity G d p` is continuous and strictly positive on `U`;
- `idMeasure G d μ` has Lebesgue density `fiberHausdorffDensity G d p` on `U`; and
- for every `W ∈ U`, the conditional distribution `condDist G d μ W` is the Hausdorff-restricted
  density measure `(fiberHausdorffDensity G d p W)⁻¹ * p(Z)` on `projIDSub G d ⁻¹' {W}`. -/
theorem disintegration_with_density {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) {d : ℕ}
    {p : ED E d → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ Z, 0 ≤ p Z)
    {μ : Measure (ED E d)} (hμ : μ = volume.withDensity (fun Z ↦ ENNReal.ofReal (p Z)))
    (horth : IsOrthInvariantED E d μ)
    {U' : Set (ED E d)} (hU'_open : IsOpen U')
    {U : Set (ID G d)} (hU_open : IsOpen U)
    (himg : projIDSub G d '' U' = U) (h0 : (0 : ID G d) ∈ U)
    (hp_pos : ∀ Z ∈ U', 0 < p Z)
    (hp_decay : ∀ n : ℤ,
      Asymptotics.IsLittleO (Filter.comap norm Filter.atTop) p (fun Z ↦ ‖Z‖ ^ n)) :
    IsAdmissibleMeasure E d μ ∧
      IsGraphCompatible G d μ ∧
      (ContinuousOn (fiberHausdorffDensity G d p) U ∧
        ∀ W ∈ U, 0 < fiberHausdorffDensity G d p W) ∧
      (idMeasure G d μ).restrict U =
        (volume.withDensity fun W ↦ ENNReal.ofReal (fiberHausdorffDensity G d p W)).restrict U ∧
      ∀ W ∈ U,
        IsTjurCondProb μ (projIDSub G d) W
          ((μHE[d * (Fintype.card V - 1)].restrict (projIDSub G d ⁻¹' {W})).withDensity
            (fun Z ↦ ENNReal.ofReal ((fiberHausdorffDensity G d p W)⁻¹ * p Z))) ∧
        condDist G d μ W =
          (μHE[d * (Fintype.card V - 1)].restrict (projIDSub G d ⁻¹' {W})).withDensity
            (fun Z ↦ ENNReal.ofReal ((fiberHausdorffDensity G d p W)⁻¹ * p Z)) ∧
        ∀ f : C_c(ED E d, ℝ),
          ∫ Z, f Z ∂condDist G d μ W =
            (fiberHausdorffDensity G d p W)⁻¹ *
              ∫ Z in projIDSub G d ⁻¹' {W}, f Z * p Z ∂μHE[d * (Fintype.card V - 1)] := by
  obtain ⟨C_ed, _, hC_ed⟩ := exists_bound_mul_jap_ed hp_cont hp_nonneg hp_decay
  have hp_int_ed : Integrable p volume := by
    refine (integrable_jap_pow (F := ED E d).const_mul C_ed).mono'
      hp_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun Z ↦ ?_)
    rw [Real.norm_of_nonneg (hp_nonneg Z)]
    calc p Z = 1 * p Z := (one_mul _).symm
      _ ≤ (1 + ‖Z‖) * p Z := mul_le_mul_of_nonneg_right (by linarith [norm_nonneg Z]) (hp_nonneg Z)
      _ ≤ _ := hC_ed Z
  have hnorm_p_int_ed : Integrable (fun Z : ED E d ↦ p Z • ‖Z‖) volume := by
    refine (integrable_jap_pow (F := ED E d).const_mul C_ed).mono'
      (hp_cont.smul continuous_norm).aestronglyMeasurable (Filter.Eventually.of_forall fun Z ↦ ?_)
    rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (hp_nonneg Z) (norm_nonneg Z))]
    calc p Z * ‖Z‖ = ‖Z‖ * p Z := mul_comm _ _
      _ ≤ (1 + ‖Z‖) * p Z := mul_le_mul_of_nonneg_right (by linarith) (hp_nonneg Z)
      _ ≤ _ := hC_ed Z
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp_int_ed (Filter.Eventually.of_forall hp_nonneg)]
    exact ENNReal.ofReal_lt_top
  have hμ_pos : 0 < μ Set.univ := by
    have h0' : (0 : ID G d) ∈ projIDSub G d '' U' := himg.symm ▸ h0
    obtain ⟨Z₀, hZ₀, -⟩ := h0'
    have hpZ₀ : 0 < p Z₀ := hp_pos Z₀ hZ₀
    have hV_open : IsOpen (U' ∩ {Z : ED E d | p Z₀ / 2 < p Z}) :=
      hU'_open.inter (isOpen_lt continuous_const hp_cont)
    have hvol_pos : 0 < volume (U' ∩ {Z : ED E d | p Z₀ / 2 < p Z}) :=
      hV_open.measure_pos volume ⟨Z₀, hZ₀, half_lt_self hpZ₀⟩
    have hle : ENNReal.ofReal (p Z₀ / 2) * volume (U' ∩ {Z : ED E d | p Z₀ / 2 < p Z}) ≤
        μ Set.univ := by
      rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      calc ENNReal.ofReal (p Z₀ / 2) * volume (U' ∩ {Z : ED E d | p Z₀ / 2 < p Z})
        _ = ∫⁻ _ in U' ∩ {Z : ED E d | p Z₀ / 2 < p Z}, ENNReal.ofReal (p Z₀ / 2) ∂volume := by
            simp
        _ ≤ ∫⁻ Z in U' ∩ {Z : ED E d | p Z₀ / 2 < p Z}, ENNReal.ofReal (p Z) ∂volume :=
            setLIntegral_mono_ae hp_cont.measurable.ennreal_ofReal.aemeasurable
              (Filter.Eventually.of_forall fun Z hZ ↦ ENNReal.ofReal_le_ofReal hZ.2.le)
        _ ≤ ∫⁻ Z, ENNReal.ofReal (p Z) ∂volume := setLIntegral_le_lintegral _ _
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hpZ₀)).ne' hvol_pos.ne')
      hle
  have hμ_moment : Integrable (fun W : ED E d ↦ ‖W‖) μ := by
    rw [hμ, TauCeti.Probability.integrable_withDensity_ofReal_iff hp_cont.aemeasurable
      (Filter.Eventually.of_forall hp_nonneg)]
    exact hnorm_p_int_ed
  have hadm : IsAdmissibleMeasure E d μ := ⟨hμ_fin, hμ_pos, hμ_moment, horth⟩
  have hm_cont : Continuous (fiberHausdorffDensity G d p) :=
    continuous_fiberHausdorffDensity hconn d hp_cont hp_nonneg hp_decay
  have hm_pos : ∀ W ∈ U, 0 < fiberHausdorffDensity G d p W := fun W hW ↦
    fiberHausdorffDensity_pos_of_mem hconn hp_cont hp_nonneg hp_decay himg hp_pos hW
  have hid_eq : idMeasure G d μ =
      volume.withDensity fun W ↦ ENNReal.ofReal (fiberHausdorffDensity G d p W) :=
    idMeasure_eq_withDensity_fiberHausdorffDensity hconn hp_cont hp_nonneg hp_decay hμ
  have hsupp_U : U ⊆ (idMeasure G d μ).support := by
    intro W hW
    rw [Measure.mem_support_iff_forall]
    intro V hV_nhds
    obtain ⟨V₀, hV₀V, hV₀_open, hWV₀⟩ := mem_nhds_iff.mp hV_nhds
    have hVU_open : IsOpen (V₀ ∩ U) := hV₀_open.inter hU_open
    have hmW_pos : 0 < fiberHausdorffDensity G d p W := hm_pos W hW
    have hV₁_open : IsOpen ((V₀ ∩ U) ∩ {W' : ID G d | fiberHausdorffDensity G d p W / 2 <
        fiberHausdorffDensity G d p W'}) :=
      hVU_open.inter (isOpen_lt continuous_const hm_cont)
    have hvol_pos : 0 < volume ((V₀ ∩ U) ∩ {W' : ID G d | fiberHausdorffDensity G d p W / 2 <
        fiberHausdorffDensity G d p W'}) :=
      hV₁_open.measure_pos volume ⟨W, ⟨hWV₀, hW⟩, half_lt_self hmW_pos⟩
    have hlt : 0 < (idMeasure G d μ) ((V₀ ∩ U) ∩ {W' : ID G d | fiberHausdorffDensity G d p W / 2 <
        fiberHausdorffDensity G d p W'}) := by
      rw [hid_eq, withDensity_apply _ hV₁_open.measurableSet]
      have hlower : ENNReal.ofReal (fiberHausdorffDensity G d p W / 2) *
          volume ((V₀ ∩ U) ∩ {W' : ID G d | fiberHausdorffDensity G d p W / 2 <
            fiberHausdorffDensity G d p W'}) ≤
          ∫⁻ W' in (V₀ ∩ U) ∩ {W' : ID G d | fiberHausdorffDensity G d p W / 2 <
            fiberHausdorffDensity G d p W'},
            ENNReal.ofReal (fiberHausdorffDensity G d p W') ∂volume := by
        rw [← setLIntegral_const]
        exact setLIntegral_mono_ae hm_cont.measurable.ennreal_ofReal.aemeasurable
          (Filter.Eventually.of_forall fun W' hW' ↦ ENNReal.ofReal_le_ofReal hW'.2.le)
      exact lt_of_lt_of_le (ENNReal.mul_pos
        (ENNReal.ofReal_pos.mpr (half_pos hmW_pos)).ne' hvol_pos.ne') hlower
    exact lt_of_lt_of_le hlt (measure_mono (inter_subset_left.trans (inter_subset_left.trans hV₀V)))
  let fam : ID G d → Measure (ED E d) := fun W ↦
    (μHE[d * (Fintype.card V - 1)].restrict (projIDSub G d ⁻¹' {W})).withDensity
      (fun Z ↦ ENNReal.ofReal ((fiberHausdorffDensity G d p W)⁻¹ * p Z))
  have hfam_prob : ∀ W ∈ U, IsProbabilityMeasure (fam W) := fun W hW ↦
    isProbabilityMeasure_fiberDensity hconn hp_cont hp_nonneg hp_decay (hm_pos W hW)
  have hfam_int : ∀ W : ID G d, ∀ f : C_c(ED E d, ℝ),
      Integrable (fun Z ↦ f Z * p Z)
        (μHE[d * (Fintype.card V - 1)].restrict (projIDSub G d ⁻¹' {W})) := fun W f ↦ by
    rw [restrict_hausdorff_preimage_projIDSub_eq_map hconn d W, integrable_map_measure]
    · have hker_int := integrable_ker_shift_of_isLittleO G d hp_cont hp_nonneg hp_decay W
      refine (hker_int.const_mul ‖f.toBoundedContinuousFunction‖).mono'
        (((map_continuous f).mul hp_cont).comp
          (continuous_const.add continuous_subtype_val)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun a ↦ ?_)
      rw [Function.comp_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nonneg _)]
      exact mul_le_mul_of_nonneg_right (f.toBoundedContinuousFunction.norm_coe_le_norm _)
        (hp_nonneg _)
    · exact ((map_continuous f).mul hp_cont).aestronglyMeasurable
    · exact (continuous_const.add continuous_subtype_val).aemeasurable
  have hfam_integral_eq : ∀ W ∈ U, ∀ f : C_c(ED E d, ℝ),
      ∫ Z, f Z ∂fam W =
        (fiberHausdorffDensity G d p W)⁻¹ *
          ∫ Z in projIDSub G d ⁻¹' {W}, f Z * p Z ∂μHE[d * (Fintype.card V - 1)] := fun W hW f ↦ by
    have hmW_nn : 0 ≤ (fiberHausdorffDensity G d p W)⁻¹ := inv_nonneg.mpr (hm_pos W hW).le
    rw [TauCeti.Probability.integral_withDensity_ofReal
      (ρ := fun Z ↦ (fiberHausdorffDensity G d p W)⁻¹ * p Z)
      (continuous_const.mul hp_cont).aemeasurable
      (Filter.Eventually.of_forall fun Z ↦ mul_nonneg hmW_nn (hp_nonneg Z))]
    have hmul : (fun Z ↦ ((fiberHausdorffDensity G d p W)⁻¹ * p Z) • f Z) =
        (fun Z ↦ (fiberHausdorffDensity G d p W)⁻¹ * (f Z * p Z)) := by
      ext Z; rw [smul_eq_mul]; ring
    rw [hmul, integral_const_mul]
  have hfam_cont : ∀ f : C_c(ED E d, ℝ), ContinuousOn (fun W ↦ ∫ Z, f Z ∂fam W) U := fun f ↦
    ((hm_cont.continuousOn.inv₀ fun W hW ↦ (hm_pos W hW).ne').mul
      (continuous_fiber_mul_p hconn d hp_cont hp_nonneg hp_decay f).continuousOn).congr
      fun W hW ↦ hfam_integral_eq W hW f
  have hid_fin : IsFiniteMeasure (idMeasure G d μ) := isFiniteMeasure_idMeasure G d
  have hfam_int_Y : ∀ f : C_c(ED E d, ℝ),
      IntegrableOn (fun W ↦ ∫ Z, f Z ∂fam W) U (idMeasure G d μ) := fun f ↦ by
    refine ⟨(hfam_cont f).aestronglyMeasurable hU_open.measurableSet, ?_⟩
    refine HasFiniteIntegral.of_bounded (C := ‖f.toBoundedContinuousFunction‖)
      ((ae_restrict_mem hU_open.measurableSet).mono fun W hW ↦ ?_)
    have : IsProbabilityMeasure (fam W) := hfam_prob W hW
    exact (norm_integral_le_integral_norm _).trans <|
      (integral_mono
        ((map_continuous f).integrable_of_hasCompactSupport f.hasCompactSupport).norm
        (integrable_const ‖f.toBoundedContinuousFunction‖)
        fun Z ↦ f.toBoundedContinuousFunction.norm_coe_le_norm Z).trans_eq (by simp)
  have hdecomp : IsTjurDecomposition μ (projIDSub G d) U fam (idMeasure G d μ) := by
    rw [isTjurDecomposition_iff]
    refine ⟨hfam_prob, hfam_cont, fun W _ ↦ ?_, fun f ↦ ?_⟩
    · rw [withDensity_apply _
        (isClosed_singleton.preimage (projIDSub G d).continuous).isOpen_compl.measurableSet]
      have hnull : (μHE[d * (Fintype.card V - 1)].restrict (projIDSub G d ⁻¹' {W}))
          (projIDSub G d ⁻¹' {W})ᶜ = 0 := by
        rw [Measure.restrict_apply
            (isClosed_singleton.preimage (projIDSub G d).continuous).isOpen_compl.measurableSet,
          compl_inter_self, measure_empty]
      rw [Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure]
    · have h_nonneg_case : ∀ g : C_c(ED E d, ℝ), (∀ Z, 0 ≤ g Z) →
          ∫ Z in projIDSub G d ⁻¹' U, g Z ∂μ =
            ∫ W in U, (∫ Z, g Z ∂fam W) ∂(idMeasure G d μ) := fun g hg0 ↦ by
        have hg_int_X : IntegrableOn g (projIDSub G d ⁻¹' U) μ :=
          ((map_continuous g).integrable_of_hasCompactSupport g.hasCompactSupport).integrableOn
        have hfam_nonneg : ∀ W ∈ U, 0 ≤ ∫ Z, g Z ∂fam W := fun W _ ↦ integral_nonneg hg0
        have hlhs_nn : 0 ≤ ∫ Z in projIDSub G d ⁻¹' U, g Z ∂μ :=
          setIntegral_nonneg (hU_open.measurableSet.preimage (projIDSub G d).continuous.measurable)
            fun Z _ ↦ hg0 Z
        have hrhs_nn : 0 ≤ ∫ W in U, (∫ Z, g Z ∂fam W) ∂(idMeasure G d μ) :=
          setIntegral_nonneg hU_open.measurableSet hfam_nonneg
        rw [← ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn,
          ofReal_integral_eq_lintegral_ofReal hg_int_X (Filter.Eventually.of_forall hg0),
          ofReal_integral_eq_lintegral_ofReal (hfam_int_Y g)
            ((ae_restrict_mem hU_open.measurableSet).mono hfam_nonneg)]
        have hlhs_eq : ∫⁻ Z in projIDSub G d ⁻¹' U, ENNReal.ofReal (g Z) ∂μ =
            ∫⁻ W in U, ∫⁻ Z in projIDSub G d ⁻¹' {W},
              ENNReal.ofReal (p Z * g Z) ∂μHE[d * (Fintype.card V - 1)] ∂volume := by
          rw [hμ, setLIntegral_withDensity_eq_setLIntegral_mul _
            hp_cont.measurable.ennreal_ofReal (map_continuous g).measurable.ennreal_ofReal
            (hU_open.measurableSet.preimage (projIDSub G d).continuous.measurable),
            ← lintegral_indicator
              (hU_open.measurableSet.preimage (projIDSub G d).continuous.measurable)]
          let k : ED E d → ℝ≥0∞ :=
            (projIDSub G d ⁻¹' U).indicator (fun Z ↦ ENNReal.ofReal (p Z) * ENNReal.ofReal (g Z))
          have hk_meas : AEMeasurable k volume :=
            (((hp_cont.measurable.ennreal_ofReal).mul
              (map_continuous g).measurable.ennreal_ofReal).indicator
                (hU_open.measurableSet.preimage (projIDSub G d).continuous.measurable)).aemeasurable
          have hslice := Submodule.lintegral_setLIntegral_preimage_orthogonalProjectionOnto
            (ID G d) hk_meas
          change (∫⁻ Z, k Z ∂volume) = _
          rw [← hslice, ← lintegral_indicator hU_open.measurableSet]
          congr 1
          ext W
          have hpre : (ID G d).orthogonalProjectionOnto ⁻¹' {W} = projIDSub G d ⁻¹' {W} := by
            rw [projIDSub_def]
          rw [finrank_ed_sub_id hconn d, hpre]
          by_cases hW : W ∈ U
          · rw [indicator_of_mem hW]
            refine setLIntegral_congr_fun
              ((measurableSet_singleton W).preimage (projIDSub G d).continuous.measurable)
              fun Z hZW ↦ ?_
            have hZW_eq : projIDSub G d Z = W := hZW
            have hZU : projIDSub G d Z ∈ U := hZW_eq.symm ▸ hW
            simp [k, hZU, ENNReal.ofReal_mul (hp_nonneg Z)]
          · rw [indicator_of_notMem hW]
            have h0_eq : ∫⁻ Z in projIDSub G d ⁻¹' {W}, k Z ∂μHE[d * (Fintype.card V - 1)] =
                ∫⁻ _ in projIDSub G d ⁻¹' {W}, (0 : ℝ≥0∞) ∂μHE[d * (Fintype.card V - 1)] := by
              refine setLIntegral_congr_fun
                ((measurableSet_singleton W).preimage (projIDSub G d).continuous.measurable)
                fun Z hZW ↦ ?_
              have hZW_eq : projIDSub G d Z = W := hZW
              have hZU : projIDSub G d Z ∉ U := hZW_eq.symm ▸ hW
              simp [k, hZU]
            rw [h0_eq]; simp
        have hrhs_eq : ∫⁻ W in U, ENNReal.ofReal (∫ Z, g Z ∂fam W) ∂(idMeasure G d μ) =
            ∫⁻ W in U, ∫⁻ Z in projIDSub G d ⁻¹' {W},
              ENNReal.ofReal (p Z * g Z) ∂μHE[d * (Fintype.card V - 1)] ∂volume := by
          rw [hid_eq, restrict_withDensity hU_open.measurableSet,
            lintegral_withDensity_eq_lintegral_mul₀
              hm_cont.measurable.ennreal_ofReal.aemeasurable
              (((hfam_cont g).aestronglyMeasurable
                hU_open.measurableSet).aemeasurable.ennreal_ofReal)]
          refine setLIntegral_congr_fun hU_open.measurableSet fun W hW ↦ ?_
          dsimp only [Pi.mul_apply]
          rw [← ENNReal.ofReal_mul (hm_pos W hW).le, hfam_integral_eq W hW g,
            ← mul_assoc, mul_inv_cancel₀ (hm_pos W hW).ne', one_mul]
          have hint_fiber : Integrable (fun Z ↦ p Z * g Z)
              (μHE[d * (Fintype.card V - 1)].restrict (projIDSub G d ⁻¹' {W})) := by
            simpa only [mul_comm] using hfam_int W g
          have hcomm_int : ∫ Z in projIDSub G d ⁻¹' {W}, g Z * p Z ∂μHE[d * (Fintype.card V - 1)] =
              ∫ Z in projIDSub G d ⁻¹' {W}, p Z * g Z ∂μHE[d * (Fintype.card V - 1)] := by
            refine setIntegral_congr_fun
              ((measurableSet_singleton W).preimage (projIDSub G d).continuous.measurable)
              fun Z _ ↦ mul_comm _ _
          rw [hcomm_int, ofReal_integral_eq_lintegral_ofReal hint_fiber
            (Filter.Eventually.of_forall fun Z ↦ mul_nonneg (hp_nonneg Z) (hg0 Z))]
        exact hlhs_eq.trans hrhs_eq.symm
      let fPos : C_c(ED E d, ℝ) :=
        ⟨⟨fun Z ↦ max (f Z) 0, (map_continuous f).max continuous_const⟩,
          f.hasCompactSupport.mono fun Z hZ ↦ by
            rw [Function.mem_support] at hZ ⊢
            intro hfZ
            simp [hfZ] at hZ⟩
      let fNeg : C_c(ED E d, ℝ) :=
        ⟨⟨fun Z ↦ max (-f Z) 0, (map_continuous f).neg.max continuous_const⟩,
          f.hasCompactSupport.mono fun Z hZ ↦ by
            rw [Function.mem_support] at hZ ⊢
            intro hfZ
            simp [hfZ] at hZ⟩
      have hf_decomp : ∀ Z : ED E d, f Z = fPos Z - fNeg Z := fun Z ↦ by
        change f Z = max (f Z) 0 - max (-f Z) 0
        rcases le_total 0 (f Z) with h0Z | h0Z
        · rw [max_eq_left h0Z, max_eq_right (neg_nonpos.mpr h0Z), sub_zero]
        · rw [max_eq_right h0Z, max_eq_left (neg_nonneg.mpr h0Z), zero_sub, neg_neg]
      have hpos_X : IntegrableOn fPos (projIDSub G d ⁻¹' U) μ :=
        ((map_continuous fPos).integrable_of_hasCompactSupport fPos.hasCompactSupport).integrableOn
      have hneg_X : IntegrableOn fNeg (projIDSub G d ⁻¹' U) μ :=
        ((map_continuous fNeg).integrable_of_hasCompactSupport fNeg.hasCompactSupport).integrableOn
      have hlhs_sub : ∫ Z in projIDSub G d ⁻¹' U, f Z ∂μ =
          ∫ Z in projIDSub G d ⁻¹' U, fPos Z ∂μ - ∫ Z in projIDSub G d ⁻¹' U, fNeg Z ∂μ := by
        calc ∫ Z in projIDSub G d ⁻¹' U, f Z ∂μ
          _ = ∫ Z in projIDSub G d ⁻¹' U, (fPos Z - fNeg Z) ∂μ :=
              setIntegral_congr_fun
                (hU_open.measurableSet.preimage (projIDSub G d).continuous.measurable)
                fun Z _ ↦ hf_decomp Z
          _ = ∫ Z in projIDSub G d ⁻¹' U, fPos Z ∂μ - ∫ Z in projIDSub G d ⁻¹' U, fNeg Z ∂μ :=
              integral_sub hpos_X hneg_X
      have hrhs_sub : ∫ W in U, (∫ Z, f Z ∂fam W) ∂(idMeasure G d μ) =
          ∫ W in U, (∫ Z, fPos Z ∂fam W) ∂(idMeasure G d μ) -
            ∫ W in U, (∫ Z, fNeg Z ∂fam W) ∂(idMeasure G d μ) := by
        have hfib_sub : ∀ W ∈ U,
            ∫ Z, f Z ∂fam W = ∫ Z, fPos Z ∂fam W - ∫ Z, fNeg Z ∂fam W := fun W hW ↦ by
          have : IsProbabilityMeasure (fam W) := hfam_prob W hW
          calc ∫ Z, f Z ∂fam W
            _ = ∫ Z, (fPos Z - fNeg Z) ∂fam W :=
                integral_congr_ae (Filter.Eventually.of_forall hf_decomp)
            _ = ∫ Z, fPos Z ∂fam W - ∫ Z, fNeg Z ∂fam W :=
                integral_sub
                  ((map_continuous fPos).integrable_of_hasCompactSupport fPos.hasCompactSupport)
                  ((map_continuous fNeg).integrable_of_hasCompactSupport fNeg.hasCompactSupport)
        rw [setIntegral_congr_fun hU_open.measurableSet hfib_sub,
          integral_sub (hfam_int_Y fPos) (hfam_int_Y fNeg)]
      rw [hlhs_sub, hrhs_sub, h_nonneg_case fPos fun Z ↦ le_max_right _ _,
        h_nonneg_case fNeg fun Z ↦ le_max_right _ _]
  have hcond_U : ∀ W ∈ U, IsTjurCondProb μ (projIDSub G d) W (fam W) :=
    fun W hW ↦ hdecomp.isTjurCondProb (projIDSub G d).continuous hU_open hW
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU_open 0 h0
  have hcompat : IsGraphCompatible G d μ :=
    ⟨hadm, r, hr_pos, hr_ball.trans hsupp_U, fun W hW ↦ ⟨fam W, hcond_U W (hr_ball hW)⟩⟩
  refine ⟨hadm, hcompat, ⟨hm_cont.continuousOn, hm_pos⟩, congrArg (·.restrict U) hid_eq,
    fun W hW ↦ ⟨hcond_U W hW, condDist_eq_of_isTjurCondProb (hsupp_U hW) (hcond_U W hW),
      fun f ↦ ?_⟩⟩
  rw [condDist_eq_of_isTjurCondProb (hsupp_U hW) (hcond_U W hW)]
  exact hfam_integral_eq W hW f

end DisintegrationWithDensity

/-! ### Pushforward and `O(d)`-Equivariance of Tjur Decompositions -/

section EquivarianceAndPushforward

/-- Functorial pushforward of Tjur decompositions along continuous factorizations `s ∘ g = t`. -/
theorem tjurDecomposition_map {X Z Y : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]
    {t : X → Y} {g : X → Z} (hg : Continuous g) {s : Z → Y} (hs : Continuous s)
    (hcomp : s ∘ g = t) {U : Set Y} (hU : IsOpen U) {fam : Y → Measure X}
    (h : IsTjurDecomposition μ t U fam ν) :
    IsTjurDecomposition (μ.map g) s U (fun y ↦ (fam y).map g) ν :=
  (hcomp ▸ h).map_of_continuous hg hs hU

/-- Pushforward `idMeasure G d μ` is `O(d)`-invariant under `orthActID G d Q` whenever `μ` is
`O(d)`-invariant on `ED E d`. -/
theorem idMeasure_map_orthActID {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) {μ : Measure (ED E d)}
    (horth : IsOrthInvariantED E d μ) (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    (idMeasure G d μ).map (orthActID G d Q) = idMeasure G d μ := by
  have hcomm : (orthActID G d Q : ID G d → ID G d) ∘ projIDSub G d =
      projIDSub G d ∘ orthAct E Q :=
    funext (orthActID_projIDSub G d Q)
  rw [idMeasure_def, Measure.map_map (orthActID G d Q).continuous.measurable
      (projIDSub G d).continuous.measurable,
    hcomm, ← Measure.map_map (projIDSub G d).continuous.measurable
      (orthAct E Q).continuous.measurable,
    isOrthInvariantED_iff.mp horth Q]

private lemma orthActID_inv_apply {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (Q : Matrix.orthogonalGroup (Fin d) ℝ) (W : ID G d) :
    orthActID G d Q⁻¹ (orthActID G d Q W) = W := by
  ext1
  rw [coe_orthActID_apply, coe_orthActID_apply, ← orthAct_symm,
    LinearIsometryEquiv.symm_apply_apply]

private lemma orthActID_apply_inv {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (Q : Matrix.orthogonalGroup (Fin d) ℝ) (W : ID G d) :
    orthActID G d Q (orthActID G d Q⁻¹ W) = W := by
  ext1
  rw [coe_orthActID_apply, coe_orthActID_apply, ← orthAct_symm,
    LinearIsometryEquiv.apply_symm_apply]

/-- Explicit-radius equivariance and fiber concentration:
given an admissible measure `μ` and an open ball `Metric.ball (0 : ID G d) r` inside
`(idMeasure G d μ).support` on which Tjur conditional probabilities exist, `condDist G d μ W` is
concentrated on `projIDSub G d ⁻¹' {W}`, `condDistZero G d μ` is concentrated on
`LinearMap.range (bdyStar G d)`, and for all `Q ∈ O(d)`, `idMeasure G d μ` is invariant under
`orthActID G d Q`, `(condDist G d μ W).map (orthAct E Q) = condDist G d μ (orthActID G d Q W)`
for all `W ∈ Metric.ball (0 : ID G d) r`, and `condDistZero G d μ` is `O(d)`-invariant. -/
theorem disintegration_orthInvariant_of_ball {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} {d : ℕ} {μ : Measure (ED E d)}
    (hadm : IsAdmissibleMeasure E d μ) {r : ℝ} (hr : 0 < r)
    (hsupp : Metric.ball (0 : ID G d) r ⊆ (idMeasure G d μ).support)
    (hcond : ∀ W ∈ Metric.ball (0 : ID G d) r,
      ∃ μW : Measure (ED E d), IsTjurCondProb μ (projIDSub G d) W μW) :
    (∀ W ∈ Metric.ball (0 : ID G d) r,
      condDist G d μ W (projIDSub G d ⁻¹' {W})ᶜ = 0) ∧
      condDistZero G d μ (LinearMap.range (bdyStar G d) : Set (ED E d))ᶜ = 0 ∧
      (∀ Q : Matrix.orthogonalGroup (Fin d) ℝ,
        (idMeasure G d μ).map (orthActID G d Q) = idMeasure G d μ ∧
          ∀ W ∈ Metric.ball (0 : ID G d) r,
            (condDist G d μ W).map (orthAct E Q) = condDist G d μ (orthActID G d Q W)) ∧
      IsOrthInvariantED E d (condDistZero G d μ) := by
  have : IsFiniteMeasure μ := hadm.isFiniteMeasure
  have hid_fin : IsFiniteMeasure (idMeasure G d μ) := isFiniteMeasure_idMeasure G d
  let U : Set (ID G d) := Metric.ball (0 : ID G d) r
  have hU_open : IsOpen U := Metric.isOpen_ball
  have h0U : (0 : ID G d) ∈ U := Metric.mem_ball_self hr
  have hU_orth : ∀ Q : Matrix.orthogonalGroup (Fin d) ℝ, ∀ W, W ∈ U ↔ orthActID G d Q W ∈ U := by
    intro Q W
    simp [U, Metric.mem_ball, dist_zero_right]
  have hdecomp : IsTjurDecomposition μ (projIDSub G d) U (condDist G d μ) (idMeasure G d μ) :=
    isTjurDecomposition_condDist hU_open hsupp hcond
  have hpush_id : ∀ Q : Matrix.orthogonalGroup (Fin d) ℝ,
      (idMeasure G d μ).map (orthActID G d Q) = idMeasure G d μ :=
    fun Q ↦ idMeasure_map_orthActID G d hadm.isOrthInvariantED Q
  have heq_on : ∀ Q : Matrix.orthogonalGroup (Fin d) ℝ,
      ∀ W ∈ U, (condDist G d μ W).map (orthAct E Q) = condDist G d μ (orthActID G d Q W) := by
    intro Q
    let tQ : ED E d → ID G d := (orthActID G d Q⁻¹) ∘ projIDSub G d
    have htQ_cont : Continuous tQ :=
      (orthActID G d Q⁻¹).continuous.comp (projIDSub G d).continuous
    have htQ_comp : tQ ∘ orthAct E Q = projIDSub G d := by
      ext Z
      simp only [Function.comp_apply, tQ, ← orthActID_projIDSub G d Q Z, orthActID_inv_apply]
    have hmap_tQ : μ.map tQ = idMeasure G d μ := by
      dsimp only [tQ]
      rw [← Measure.map_map (orthActID G d Q⁻¹).continuous.measurable
          (projIDSub G d).continuous.measurable, ← idMeasure_def]
      exact hpush_id Q⁻¹
    have hdecomp_push : IsTjurDecomposition μ tQ U
        (fun W ↦ (condDist G d μ W).map (orthAct E Q)) (μ.map tQ) := by
      have h1 := tjurDecomposition_map (orthAct E Q).continuous htQ_cont htQ_comp hU_open hdecomp
      rwa [isOrthInvariantED_iff.mp hadm.isOrthInvariantED Q, ← hmap_tQ] at h1
    have hdecomp_shift : IsTjurDecomposition μ tQ U
        (fun W ↦ condDist G d μ (orthActID G d Q W)) (μ.map tQ) := by
      rw [isTjurDecomposition_iff]
      refine ⟨fun W hW ↦ hdecomp.isProbabilityMeasure ((hU_orth Q W).mp hW),
        fun f ↦ (hdecomp.continuousOn_integral f).comp (orthActID G d Q).continuous.continuousOn
          fun W hW ↦ (hU_orth Q W).mp hW,
        fun W hW ↦ ?_, fun f ↦ ?_⟩
      · have hfib : tQ ⁻¹' {W} = projIDSub G d ⁻¹' {orthActID G d Q W} := by
          ext Z
          simp only [mem_preimage, mem_singleton_iff, Function.comp_apply, tQ]
          constructor
          · intro hZ
            have := congrArg (orthActID G d Q) hZ
            simpa [orthActID_apply_inv] using this
          · intro hZ
            rw [hZ, orthActID_inv_apply]
        rw [hfib]
        exact hdecomp.measure_compl_fiber_eq_zero ((hU_orth Q W).mp hW)
      · have hpreU : tQ ⁻¹' U = projIDSub G d ⁻¹' U := by
          ext Z
          simp only [mem_preimage, Function.comp_apply, tQ, ← hU_orth Q⁻¹]
        have hpreU_Q : (orthActID G d Q) ⁻¹' U = U := by
          ext W
          simp only [mem_preimage, ← hU_orth Q]
        rw [hpreU, hdecomp.setIntegral_preimage_open_eq f, hmap_tQ]
        let F : ID G d → ℝ := fun W ↦ ∫ Z, f Z ∂condDist G d μ W
        have hrestrict : (idMeasure G d μ).restrict U =
            ((idMeasure G d μ).restrict U).map (orthActID G d Q) := by
          conv_lhs => rw [← hpush_id Q]
          rw [Measure.restrict_map (orthActID G d Q).continuous.measurable hU_open.measurableSet,
            hpreU_Q]
        have hF_meas : AEStronglyMeasurable F
            (((idMeasure G d μ).restrict U).map (orthActID G d Q)) := by
          rw [← hrestrict]
          exact (hdecomp.continuousOn_integral f).aestronglyMeasurable hU_open.measurableSet
        conv_lhs => rw [hrestrict]
        exact integral_map (orthActID G d Q).continuous.aemeasurable hF_meas
    exact hdecomp_push.eqOn_of_subset_support htQ_cont hU_open (hmap_tQ ▸ hsupp) hdecomp_shift
  refine ⟨fun W hW ↦ condDist_compl_fiber_eq_zero (hsupp hW) (hcond W hW),
    condDistZero_compl_range_bdyStar_eq_zero (hsupp h0U) (hcond 0 h0U),
    fun Q ↦ ⟨hpush_id Q, heq_on Q⟩, isOrthInvariantED_iff.mpr fun Q ↦ ?_⟩
  simpa [condDistZero_def] using heq_on Q 0 h0U

/-- Fiber concentration and `O(d)`-equivariance of Tjur conditional distributions for any
graph-compatible measure `μ`. -/
theorem disintegration_orthInvariant {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} {d : ℕ} {μ : Measure (ED E d)}
    (hcompat : IsGraphCompatible G d μ) :
    condDistZero G d μ (LinearMap.range (bdyStar G d) : Set (ED E d))ᶜ = 0 ∧
      IsOrthInvariantED E d (condDistZero G d μ) ∧
      (∀ Q : Matrix.orthogonalGroup (Fin d) ℝ,
        (idMeasure G d μ).map (orthActID G d Q) = idMeasure G d μ) ∧
      ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : ID G d) r ⊆ (idMeasure G d μ).support ∧
        ∀ W ∈ Metric.ball (0 : ID G d) r,
          condDist G d μ W (projIDSub G d ⁻¹' {W})ᶜ = 0 ∧
          ∀ Q : Matrix.orthogonalGroup (Fin d) ℝ,
            (condDist G d μ W).map (orthAct E Q) = condDist G d μ (orthActID G d Q W) := by
  obtain ⟨hadm, r, hr, hsupp, hcond⟩ := hcompat
  obtain ⟨hfib, hzero, hQ, horth_zero⟩ :=
    disintegration_orthInvariant_of_ball hadm hr hsupp hcond
  exact ⟨hzero, horth_zero, fun Q ↦ (hQ Q).1,
    r, hr, hsupp, fun W hW ↦ ⟨hfib W hW, fun Q ↦ (hQ Q).2 W hW⟩⟩

end EquivarianceAndPushforward

end Papers.arxiv_2205_09049
