module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Monetary Utility Functions
   on $C_b(X)$ Spaces", arXiv:2209.08137, https://arxiv.org/abs/2209.08137. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Metrizable.Urysohn

import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Topology.MetricSpace.Polish.GDelta

/-!
# Topological Preliminaries and Infimal Convolution Approximation

This module formalizes the topological properties of compactifications of Polish spaces and the
Lipschitz infimal convolution approximation of bounded continuous functions from Freddy Delbaen's
*Monetary Utility Functions on $C_b(X)$ Spaces* (`arXiv:2209.08137`).

## Main declarations

- `Papers.arxiv_2209_08137.hilbertCubeEmbed`: topological embedding of a Polish space `X` into the
  Hilbert cube `ℕ → Set.Icc (0 : ℝ) 1` constructed via Urysohn functions on a countable basis.
- `Papers.arxiv_2209_08137.PolishCompactification` and
  `Papers.arxiv_2209_08137.polishCompactEmbed`: compact metrizable Polish compactification of `X`
  obtained as the closure of the Hilbert cube image, with dense embedding.
- `Papers.arxiv_2209_08137.stoneCechExtendBcf`: continuous extension of a bounded continuous
  real-valued function `f : X →ᵇ ℝ` to `C(StoneCech X, ℝ)`.
- `Papers.arxiv_2209_08137.stoneCechToCompactification`,
  `Papers.arxiv_2209_08137.image_stoneCechToCompactification_compl_range`, and
  `Papers.arxiv_2209_08137.exists_compact_isGδ_union_compl_stoneCechUnit`: the canonical
  surjection `βX → K` mapping `βX \ X` onto `K \ X`, representing `βX \ X` as a countable union
  of compact `Gδ` subsets.
- `Papers.arxiv_2209_08137.exists_peak_function_compactification` and
  `Papers.arxiv_2209_08137.exists_peak_function_stoneCech`: peak functions `φₙ ∈ C_b(X)` in
  `[0, 1]` whose Stone-Čech extensions attain `1` precisely on the compact `Gδ` pieces `Mₙ` of
  `βX \ X`.
- `Papers.arxiv_2209_08137.exists_monotone_and_antitone_continuous_tendsto`: monotone upward and
  antitone downward sequences in `C(K, ℝ)` converging pointwise on `X` to any `f ∈ C_b(X)`.

## Source correspondence

- Section 2, paragraph 1 (`main.tex` line 219): `hilbertCubeEmbed`, `PolishCompactification`,
  `polishCompactEmbed`, `isDenseEmbedding_polishCompactEmbed`, `stoneCechExtendBcf`.
- Section 2, Proposition 2 (`main.tex` lines 220–224): `stoneCechToCompactification`,
  `surjective_stoneCechToCompactification`, `image_stoneCechToCompactification_compl_range`,
  `exists_compact_isGδ_union_compl_polishCompactEmbed`,
  `exists_compact_isGδ_union_compl_stoneCechUnit`.
- Section 2, Corollary 1 (`main.tex` lines 225–227): `exists_peak_function_compactification`,
  `exists_peak_function_stoneCech`.
- Section 4, Lemma 2 (`main.tex` lines 268–280):
  `exists_monotone_and_antitone_continuous_tendsto`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped BoundedContinuousFunction NNReal

namespace Papers.arxiv_2209_08137

section HilbertCube

/-- Chosen countable topological basis for a Polish space `X`. -/
private noncomputable def polishBasis (X : Type*) [TopologicalSpace X] [PolishSpace X] :
    Set (Set X) :=
  Classical.choose (TopologicalSpace.exists_countable_basis X)

private theorem polishBasis_countable (X : Type*) [TopologicalSpace X] [PolishSpace X] :
    (polishBasis X).Countable :=
  (Classical.choose_spec (TopologicalSpace.exists_countable_basis X)).1

private theorem polishBasis_isBasis (X : Type*) [TopologicalSpace X] [PolishSpace X] :
    TopologicalSpace.IsTopologicalBasis (polishBasis X) :=
  (Classical.choose_spec (TopologicalSpace.exists_countable_basis X)).2.2

/-- Countable set of nested pairs `(U, V)` of basic open sets with `closure U ⊆ V`. -/
private def basisPairSet (X : Type*) [TopologicalSpace X] [PolishSpace X] :
    Set (Set X × Set X) :=
  { UV ∈ polishBasis X ×ˢ polishBasis X | closure UV.1 ⊆ UV.2 }

private noncomputable def basisPairEncode (X : Type*) [TopologicalSpace X] [PolishSpace X] :
    basisPairSet X ↪ ℕ :=
  @Encodable.encode' (basisPairSet X)
    (((polishBasis_countable X).prod (polishBasis_countable X)).mono (sep_subset _ _)).toEncodable

private theorem exists_urysohn_pair {X : Type*} [TopologicalSpace X] [PolishSpace X]
    (UV : basisPairSet X) :
    ∃ f : C(X, ℝ), EqOn f 0 UV.1.1 ∧ EqOn f 1 UV.1.2ᶜ ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
  have hdisj : Disjoint (closure UV.1.1) UV.1.2ᶜ :=
    disjoint_compl_right.mono_right (compl_subset_compl.2 UV.2.2)
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    ((polishBasis_isBasis X).isOpen UV.2.1.2).isClosed_compl hdisj
  exact ⟨f, fun x hx ↦ hf0 (subset_closure hx), hf1, hf01⟩

private noncomputable def basisPairUrysohn {X : Type*} [TopologicalSpace X] [PolishSpace X]
    (UV : basisPairSet X) : C(X, ℝ) :=
  Classical.choose (exists_urysohn_pair UV)

private theorem basisPairUrysohn_spec {X : Type*} [TopologicalSpace X] [PolishSpace X]
    (UV : basisPairSet X) :
    EqOn (basisPairUrysohn UV) 0 UV.1.1 ∧ EqOn (basisPairUrysohn UV) 1 UV.1.2ᶜ ∧
      ∀ x, basisPairUrysohn UV x ∈ Icc (0 : ℝ) 1 :=
  Classical.choose_spec (exists_urysohn_pair UV)

/-- Topological embedding of a Polish space `X` into the Hilbert cube `ℕ → Set.Icc (0 : ℝ) 1`,
constructed from Urysohn functions separating nested pairs in a countable topological basis. -/
noncomputable def hilbertCubeEmbed {X : Type*} [TopologicalSpace X] [PolishSpace X]
    (x : X) (n : ℕ) : Set.Icc (0 : ℝ) 1 :=
  @dite _ (∃ UV : basisPairSet X, basisPairEncode X UV = n) (Classical.propDecidable _)
    (fun h ↦ ⟨basisPairUrysohn (Classical.choose h) x,
      (basisPairUrysohn_spec (Classical.choose h)).2.2 x⟩)
    (fun _ ↦ ⟨0, left_mem_Icc.2 zero_le_one⟩)

/-- The Hilbert cube map `hilbertCubeEmbed` is a topological embedding of `X` into
`ℕ → Set.Icc (0 : ℝ) 1`. -/
theorem isEmbedding_hilbertCubeEmbed {X : Type*} [TopologicalSpace X] [PolishSpace X] :
    Topology.IsEmbedding (hilbertCubeEmbed (X := X)) := by
  have hcont : Continuous (hilbertCubeEmbed (X := X)) := by
    refine continuous_pi fun n ↦ ?_
    dsimp only [hilbertCubeEmbed]
    split_ifs with h
    · exact (basisPairUrysohn (Classical.choose h)).continuous.subtype_mk _
    · exact continuous_const
  have hind : Topology.IsInducing (hilbertCubeEmbed (X := X)) := by
    refine isInducing_iff_nhds.2 fun x ↦ le_antisymm (hcont.tendsto x).le_comap ?_
    refine ((nhds_basis_opens (hilbertCubeEmbed x)).comap _).le_basis_iff
      (polishBasis_isBasis X).nhds_hasBasis |>.2 ?_
    rintro V ⟨hVB, hxV⟩
    obtain ⟨U, hUB, hxU, hUV⟩ :=
      (polishBasis_isBasis X).exists_closure_subset ((polishBasis_isBasis X).mem_nhds hVB hxV)
    let UV : basisPairSet X := ⟨(U, V), ⟨hUB, hVB⟩, hUV⟩
    let n : ℕ := basisPairEncode X UV
    have hcoord : ∀ y : X, (hilbertCubeEmbed y n : ℝ) = basisPairUrysohn UV y := by
      intro y
      dsimp only [hilbertCubeEmbed]
      split_ifs with hexn
      · have huniq : Classical.choose hexn = UV :=
          (basisPairEncode X).injective (Classical.choose_spec hexn)
        exact congrArg (fun UV' ↦ basisPairUrysohn UV' y) huniq
      · exact False.elim (hexn ⟨UV, rfl⟩)
    let W : Set (ℕ → Set.Icc (0 : ℝ) 1) := { w | (w n : ℝ) < 1 }
    have hWo : IsOpen W :=
      isOpen_lt (continuous_subtype_val.comp (continuous_apply n)) continuous_const
    have hxW : hilbertCubeEmbed x ∈ W := by
      change (hilbertCubeEmbed x n : ℝ) < 1
      rw [hcoord x, (basisPairUrysohn_spec UV).1 hxU]
      norm_num
    refine ⟨W, ⟨hxW, hWo⟩, fun y hyW ↦ ?_⟩
    by_contra hyV
    have hy1 : (hilbertCubeEmbed y n : ℝ) = 1 := by
      rw [hcoord y]
      exact (basisPairUrysohn_spec UV).2.1 hyV
    have hyLt : (hilbertCubeEmbed y n : ℝ) < 1 := hyW
    linarith
  exact hind.isEmbedding

/-- Compact metrizable compactification of a Polish space `X`, realized as the closure of the
Hilbert cube embedding `hilbertCubeEmbed` inside `ℕ → Set.Icc (0 : ℝ) 1`. -/
@[expose] def PolishCompactification (X : Type*) [TopologicalSpace X] [PolishSpace X] : Type _ :=
  closure (Set.range (hilbertCubeEmbed (X := X)))

section CompactificationInstances

variable {X : Type*} [TopologicalSpace X] [PolishSpace X]

instance : TopologicalSpace (PolishCompactification X) :=
  inferInstanceAs (TopologicalSpace (closure (Set.range (hilbertCubeEmbed (X := X)))))

instance : CompactSpace (PolishCompactification X) :=
  isCompact_iff_compactSpace.1 isClosed_closure.isCompact

instance : T2Space (PolishCompactification X) :=
  inferInstanceAs (T2Space (closure (Set.range (hilbertCubeEmbed (X := X)))))

instance : TopologicalSpace.MetrizableSpace (PolishCompactification X) := by
  have : T3Space (PolishCompactification X) :=
    inferInstanceAs (T3Space (closure (Set.range (hilbertCubeEmbed (X := X)))))
  have : SecondCountableTopology (PolishCompactification X) :=
    inferInstanceAs (SecondCountableTopology (closure (Set.range (hilbertCubeEmbed (X := X)))))
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable (PolishCompactification X)

instance : PolishSpace (PolishCompactification X) := by
  let := TopologicalSpace.metrizableSpaceMetric (PolishCompactification X)
  have : CompleteSpace (PolishCompactification X) :=
    completeSpace_iff_isComplete_univ.2 isCompact_univ.isComplete
  have : SecondCountableTopology (PolishCompactification X) :=
    inferInstanceAs (SecondCountableTopology (closure (Set.range (hilbertCubeEmbed (X := X)))))
  infer_instance

end CompactificationInstances

/-- Canonical embedding of a Polish space `X` into its metrizable compactification
`PolishCompactification X`. -/
noncomputable def polishCompactEmbed {X : Type*} [TopologicalSpace X] [PolishSpace X]
    (x : X) : PolishCompactification X :=
  ⟨hilbertCubeEmbed x, subset_closure (Set.mem_range_self x)⟩

/-- `polishCompactEmbed` is a dense topological embedding of `X` into
`PolishCompactification X`. -/
theorem isDenseEmbedding_polishCompactEmbed {X : Type*} [TopologicalSpace X] [PolishSpace X] :
    IsDenseEmbedding (polishCompactEmbed (X := X)) := by
  have hind : Topology.IsInducing (polishCompactEmbed (X := X)) :=
    Topology.IsInducing.subtypeVal.of_comp_iff.1 isEmbedding_hilbertCubeEmbed.isInducing
  refine { hind.isEmbedding with dense := dense_iff_closure_eq.2 ?_ }
  refine Set.ext fun w ↦ ⟨fun _ ↦ trivial, fun _ ↦ mem_closure_iff_nhds.2 fun U hU ↦ ?_⟩
  let w' : closure (Set.range (hilbertCubeEmbed (X := X))) := w
  let U' : Set (closure (Set.range (hilbertCubeEmbed (X := X)))) := U
  have hU' : U' ∈ nhds w' := hU
  rw [← Subtype.eta w' w'.2, nhds_subtype_eq_comap, Filter.mem_comap] at hU'
  obtain ⟨V, hV, hVsub⟩ := hU'
  obtain ⟨_, hwV, x, rfl⟩ := mem_closure_iff_nhds.1 w'.2 V hV
  exact ⟨polishCompactEmbed x, ⟨hVsub hwV, Set.mem_range_self x⟩⟩

/-- Continuous extension of a bounded continuous real-valued function `f : X →ᵇ ℝ` to a continuous
function on the Stone-Čech compactification `StoneCech X`. -/
noncomputable def stoneCechExtendBcf {X : Type*} [TopologicalSpace X] (f : X →ᵇ ℝ) :
    C(StoneCech X, ℝ) :=
  let g : X → Set.Icc (-‖f‖) ‖f‖ := fun x ↦ ⟨f x, f.neg_norm_le_apply x, f.apply_le_norm x⟩
  have hg : Continuous g := f.continuous.subtype_mk _
  ⟨fun y ↦ Subtype.val (stoneCechExtend hg y),
    continuous_subtype_val.comp (continuous_stoneCechExtend hg)⟩

/-- `stoneCechExtendBcf f` agrees with `f` along `stoneCechUnit`. -/
@[simp]
theorem stoneCechExtendBcf_stoneCechUnit {X : Type*} [TopologicalSpace X] (f : X →ᵇ ℝ) (x : X) :
    stoneCechExtendBcf f (stoneCechUnit x) = f x := by
  dsimp only [stoneCechExtendBcf, ContinuousMap.coe_mk]
  rw [stoneCechExtend_stoneCechUnit]

end HilbertCube

section Proposition2

variable {X : Type*} [TopologicalSpace X] [PolishSpace X]

/-- Continuous extension `βX → PolishCompactification X` of `polishCompactEmbed` via the
universal property of the Stone-Čech compactification. -/
noncomputable def stoneCechToCompactification :
    StoneCech X → PolishCompactification X :=
  stoneCechExtend (isDenseEmbedding_polishCompactEmbed (X := X)).continuous

/-- The canonical map `stoneCechToCompactification : StoneCech X → PolishCompactification X` is
continuous. -/
theorem continuous_stoneCechToCompactification :
    Continuous (stoneCechToCompactification (X := X)) :=
  continuous_stoneCechExtend (isDenseEmbedding_polishCompactEmbed (X := X)).continuous

/-- `stoneCechToCompactification` agrees with `polishCompactEmbed` on `stoneCechUnit`. -/
@[simp]
theorem stoneCechToCompactification_stoneCechUnit (x : X) :
    stoneCechToCompactification (stoneCechUnit x) = polishCompactEmbed x :=
  stoneCechExtend_stoneCechUnit (isDenseEmbedding_polishCompactEmbed (X := X)).continuous x

/-- The canonical map `stoneCechToCompactification : StoneCech X → PolishCompactification X` is
surjective. -/
theorem surjective_stoneCechToCompactification :
    Function.Surjective (stoneCechToCompactification (X := X)) := by
  rw [← Set.range_eq_univ]
  have hcl : IsClosed (Set.range (stoneCechToCompactification (X := X))) :=
    (isCompact_range continuous_stoneCechToCompactification).isClosed
  have hsub : Set.range (polishCompactEmbed (X := X)) ⊆
      Set.range (stoneCechToCompactification (X := X)) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨stoneCechUnit x, stoneCechToCompactification_stoneCechUnit x⟩
  exact Set.eq_univ_of_univ_subset
    ((isDenseEmbedding_polishCompactEmbed (X := X)).dense.closure_eq ▸
      (IsClosed.closure_subset_iff hcl).2 hsub)

/-- `stoneCechToCompactification` maps the Stone-Čech remainder `(Set.range stoneCechUnit)ᶜ` onto
the compactification remainder `(Set.range polishCompactEmbed)ᶜ`. -/
theorem image_stoneCechToCompactification_compl_range :
    stoneCechToCompactification '' (Set.range (stoneCechUnit : X → StoneCech X))ᶜ =
      (Set.range (polishCompactEmbed (X := X)))ᶜ := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩ ⟨x, hx⟩
    have hne : y ≠ stoneCechUnit x := fun h ↦ hy ⟨x, h.symm⟩
    obtain ⟨U, V, hUo, hVo, hyU, hxV, hdisj⟩ := t2_separation hne
    let q := stoneCechToCompactification (X := X)
    have hVx : (stoneCechUnit : X → StoneCech X) ⁻¹' V ∈ nhds x :=
      continuous_stoneCechUnit.continuousAt (hVo.mem_nhds hxV)
    rw [isInducing_iff_nhds.1 isDenseEmbedding_polishCompactEmbed.isEmbedding.isInducing,
      Filter.mem_comap] at hVx
    obtain ⟨W, hW_nhds, hW_sub⟩ := hVx
    have hqW : q ⁻¹' W ∈ nhds y := by
      refine continuous_stoneCechToCompactification.continuousAt ?_
      rw [← hx]
      exact hW_nhds
    have hy_cl : y ∈ closure (Set.range (stoneCechUnit : X → StoneCech X)) :=
      denseRange_stoneCechUnit y
    rcases mem_closure_iff_nhds.1 hy_cl (U ∩ q ⁻¹' W) (inter_mem (hUo.mem_nhds hyU) hqW) with
      ⟨w, ⟨hwU, hwW⟩, z, hz⟩
    rw [← hz] at hwU hwW
    have hzW : polishCompactEmbed z ∈ W := by
      simpa [q, stoneCechToCompactification_stoneCechUnit] using hwW
    exact Set.disjoint_left.1 hdisj hwU (hW_sub hzW)
  · intro k hk
    obtain ⟨y, rfl⟩ := surjective_stoneCechToCompactification k
    refine ⟨y, fun hy ↦ hk ?_, rfl⟩
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, (stoneCechToCompactification_stoneCechUnit x).symm⟩

/-- The complement of `Set.range polishCompactEmbed` in `PolishCompactification X` is a countable
union of compact `Gδ` subsets. -/
theorem exists_compact_isGδ_union_compl_polishCompactEmbed :
    ∃ L : ℕ → Set (PolishCompactification X),
      (Set.range (polishCompactEmbed (X := X)))ᶜ = ⋃ n, L n ∧
        ∀ n, IsCompact (L n) ∧ IsGδ (L n) := by
  let e : X ≃ₜ Set.range (polishCompactEmbed (X := X)) :=
    { toEquiv := Equiv.ofInjective _ isDenseEmbedding_polishCompactEmbed.injective
      continuous_toFun := isDenseEmbedding_polishCompactEmbed.continuous.subtype_mk _
      continuous_invFun :=
        isDenseEmbedding_polishCompactEmbed.isEmbedding.isInducing.continuous_iff.2 (by
          change Continuous ((polishCompactEmbed (X := X)) ∘
            (Equiv.ofInjective _ isDenseEmbedding_polishCompactEmbed.injective).symm)
          have hcomp : (polishCompactEmbed (X := X)) ∘
              (Equiv.ofInjective _ isDenseEmbedding_polishCompactEmbed.injective).symm =
              Subtype.val := by
            ext ⟨_, x, rfl⟩
            simp
          rw [hcomp]
          exact continuous_subtype_val) }
  have hpol : PolishSpace (Set.range (polishCompactEmbed (X := X))) :=
    e.symm.isClosedEmbedding.polishSpace
  have hgdelta : IsGδ (Set.range (polishCompactEmbed (X := X))) :=
    TauCeti.isGδ_iff_polishSpace.2 hpol
  obtain ⟨U, hUo, hUeq⟩ := hgdelta.eq_iInter_nat
  refine ⟨fun n ↦ (U n)ᶜ, ?_, fun n ↦ ?_⟩
  · rw [hUeq, Set.compl_iInter]
  · have hcl : IsClosed (U n)ᶜ := (hUo n).isClosed_compl
    exact ⟨hcl.isCompact, hcl.isGδ⟩

/-- The Stone-Čech remainder `(Set.range (stoneCechUnit : X → StoneCech X))ᶜ` is a countable union
of compact `Gδ` subsets of `StoneCech X`. -/
theorem exists_compact_isGδ_union_compl_stoneCechUnit :
    ∃ M : ℕ → Set (StoneCech X),
      (Set.range (stoneCechUnit : X → StoneCech X))ᶜ = ⋃ n, M n ∧
        ∀ n, IsCompact (M n) ∧ IsGδ (M n) := by
  obtain ⟨L, hL_union, hL⟩ := exists_compact_isGδ_union_compl_polishCompactEmbed (X := X)
  let q := stoneCechToCompactification (X := X)
  refine ⟨fun n ↦ q ⁻¹' L n, ?_, fun n ↦ ?_⟩
  · have hpre : q ⁻¹' (Set.range (polishCompactEmbed (X := X)))ᶜ =
        (Set.range (stoneCechUnit : X → StoneCech X))ᶜ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_compl_iff, not_iff_not]
      refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · by_contra hnot
        have hmem : q y ∈ (Set.range (polishCompactEmbed (X := X)))ᶜ := by
          rw [← image_stoneCechToCompactification_compl_range]
          exact ⟨y, hnot, rfl⟩
        exact hmem hy
      · rw [← hx]
        exact ⟨x, (stoneCechToCompactification_stoneCechUnit x).symm⟩
    rw [← hpre, hL_union, Set.preimage_iUnion]
  · have hcl : IsClosed (q ⁻¹' L n) :=
      (hL n).1.isClosed.preimage continuous_stoneCechToCompactification
    exact ⟨hcl.isCompact, (hL n).2.preimage continuous_stoneCechToCompactification⟩

end Proposition2

section Corollary1

/-- Every closed subset `F` of a metric space `K` is the peak set `{k | ψ k = 1}` of a continuous
function `ψ : C(K, ℝ)` taking values in `[0, 1]`. -/
theorem exists_peak_function_compactification {K : Type*} [MetricSpace K]
    {F : Set K} (hF : IsClosed F) :
    ∃ ψ : C(K, ℝ), (∀ k, 0 ≤ ψ k ∧ ψ k ≤ 1) ∧ F = {k | ψ k = 1} := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · refine ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
    ext k
    simp
  · let ψ : C(K, ℝ) :=
      ⟨fun k ↦ max (1 - Metric.infDist k F) 0,
        (continuous_const.sub (Metric.continuous_infDist_pt F)).max continuous_const⟩
    refine ⟨ψ, fun k ↦ ⟨le_max_right _ _, max_le (sub_le_self 1 Metric.infDist_nonneg) zero_le_one⟩,
      ?_⟩
    ext k
    simp only [Set.mem_ofPred_eq, ContinuousMap.coe_mk, ψ]
    rw [hF.mem_iff_infDist_zero hFne]
    constructor
    · intro hk
      simp [hk]
    · intro hk
      rcases max_cases (1 - Metric.infDist k F) 0 with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · linarith
      · linarith

/-- For a Polish space `X`, there exist a sequence `M : ℕ → Set (StoneCech X)` of compact `Gδ`
Borel subsets covering `(Set.range stoneCechUnit)ᶜ` and bounded continuous functions
`φ : ℕ → (X →ᵇ ℝ)` whose Stone-Čech extensions `stoneCechExtendBcf (φ n)` take values in
`[0, 1]`, attain `1` precisely on `M n`, and satisfy `φ n x < 1` for all `x : X`. -/
theorem exists_peak_function_stoneCech {X : Type*} [TopologicalSpace X] [PolishSpace X] :
    ∃ (M : ℕ → Set (StoneCech X)) (φ : ℕ → (X →ᵇ ℝ)),
      (Set.range (stoneCechUnit : X → StoneCech X))ᶜ = ⋃ n, M n ∧
        (∀ n, IsCompact (M n) ∧ IsGδ (M n)) ∧
        (∀ n, @MeasurableSet _ (borel (StoneCech X)) (M n)) ∧
        (∀ n y, 0 ≤ stoneCechExtendBcf (φ n) y ∧ stoneCechExtendBcf (φ n) y ≤ 1) ∧
        (∀ n, M n = {y | stoneCechExtendBcf (φ n) y = 1}) ∧
        (∀ n x, φ n x < 1) := by
  classical
  let := TopologicalSpace.metrizableSpaceMetric (PolishCompactification X)
  obtain ⟨L, hL_union, hL⟩ := exists_compact_isGδ_union_compl_polishCompactEmbed (X := X)
  have hexψ : ∀ n, ∃ ψ : C(PolishCompactification X, ℝ),
      (∀ k, 0 ≤ ψ k ∧ ψ k ≤ 1) ∧ L n = {k | ψ k = 1} :=
    fun n ↦ exists_peak_function_compactification (hL n).1.isClosed
  let ψ : ℕ → C(PolishCompactification X, ℝ) := fun n ↦ Classical.choose (hexψ n)
  have hψ01 : ∀ n k, 0 ≤ ψ n k ∧ ψ n k ≤ 1 := fun n ↦ (Classical.choose_spec (hexψ n)).1
  have hψL : ∀ n, L n = {k | ψ n k = 1} := fun n ↦ (Classical.choose_spec (hexψ n)).2
  let q := stoneCechToCompactification (X := X)
  let M : ℕ → Set (StoneCech X) := fun n ↦ q ⁻¹' L n
  let φ : ℕ → (X →ᵇ ℝ) := fun n ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ ψ n (polishCompactEmbed x))
      ((ψ n).continuous.comp isDenseEmbedding_polishCompactEmbed.continuous)
      1
      (fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(hψ01 n (polishCompactEmbed x)).1],
          (hψ01 n (polishCompactEmbed x)).2⟩)
  have hext : ∀ n y, stoneCechExtendBcf (φ n) y = ψ n (q y) := by
    intro n y
    have hhom := stoneCech_hom_ext
      (stoneCechExtendBcf (φ n)).continuous
      ((ψ n).continuous.comp continuous_stoneCechToCompactification)
      (by
        ext x
        dsimp only [Function.comp_apply]
        rw [stoneCechExtendBcf_stoneCechUnit, stoneCechToCompactification_stoneCechUnit]
        rfl)
    exact congrFun hhom y
  have hUnion : (Set.range (stoneCechUnit : X → StoneCech X))ᶜ = ⋃ n, M n := by
    have hpre : q ⁻¹' (Set.range (polishCompactEmbed (X := X)))ᶜ =
        (Set.range (stoneCechUnit : X → StoneCech X))ᶜ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_compl_iff, not_iff_not]
      refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · by_contra hnot
        have hmem : q y ∈ (Set.range (polishCompactEmbed (X := X)))ᶜ := by
          rw [← image_stoneCechToCompactification_compl_range]
          exact ⟨y, hnot, rfl⟩
        exact hmem hy
      · rw [← hx]
        exact ⟨x, (stoneCechToCompactification_stoneCechUnit x).symm⟩
    rw [← hpre, hL_union, Set.preimage_iUnion]
  have hMclosed : ∀ n, IsClosed (M n) :=
    fun n ↦ (hL n).1.isClosed.preimage continuous_stoneCechToCompactification
  refine ⟨M, φ, hUnion,
    fun n ↦ ⟨(hMclosed n).isCompact, (hL n).2.preimage continuous_stoneCechToCompactification⟩,
    fun n ↦ (@MeasurableSpace.measurableSet_generateFrom _ _ (M n)ᶜ
      (hMclosed n).isOpen_compl).of_compl,
    fun n y ↦ ?_, fun n ↦ ?_, fun n x ↦ ?_⟩
  · rw [hext]
    exact hψ01 n (q y)
  · ext y
    simp only [M, Set.mem_preimage, Set.mem_ofPred_eq, hext, hψL n]
  · have hnotM : stoneCechUnit x ∉ M n := by
      intro hmem
      have hmemU : stoneCechUnit x ∈ ⋃ m, M m := Set.mem_iUnion.2 ⟨n, hmem⟩
      rw [← hUnion] at hmemU
      exact hmemU ⟨x, rfl⟩
    have hne1 : ψ n (polishCompactEmbed x) ≠ 1 := by
      intro heq
      apply hnotM
      simp only [M, Set.mem_preimage, hψL n, Set.mem_ofPred_eq]
      change ψ n (stoneCechToCompactification (stoneCechUnit x)) = 1
      rw [stoneCechToCompactification_stoneCechUnit]
      exact heq
    exact lt_of_le_of_ne (hψ01 n (polishCompactEmbed x)).2 hne1

end Corollary1

section Lemma2

/-- Infimal convolution `k ↦ inf { f y + n * dist k (ι y) | y : X }` used to construct Lipschitz
approximants in `C(K, ℝ)` from below. -/
private noncomputable def infConv {X K : Type*} [TopologicalSpace X] [MetricSpace K]
    (ι : X → K) (f : X →ᵇ ℝ) (n : ℕ) (k : K) : ℝ :=
  sInf (Set.range fun y : X ↦ f y + (n : ℝ) * dist k (ι y))

private theorem infConv_bddBelow {X K : Type*} [TopologicalSpace X] [MetricSpace K]
    (ι : X → K) (f : X →ᵇ ℝ) (n : ℕ) (k : K) :
    BddBelow (Set.range fun y : X ↦ f y + (n : ℝ) * dist k (ι y)) := by
  refine ⟨-‖f‖, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h1 : -‖f‖ ≤ f y := f.neg_norm_le_apply y
  have h2 : 0 ≤ (n : ℝ) * dist k (ι y) := mul_nonneg (Nat.cast_nonneg n) dist_nonneg
  linarith

private theorem infConv_le_apply {X K : Type*} [TopologicalSpace X] [MetricSpace K]
    (ι : X → K) (f : X →ᵇ ℝ) (n : ℕ) (x : X) :
    infConv ι f n (ι x) ≤ f x := by
  have hle : infConv ι f n (ι x) ≤ f x + (n : ℝ) * dist (ι x) (ι x) :=
    csInf_le (infConv_bddBelow ι f n (ι x)) ⟨x, rfl⟩
  rw [dist_self, mul_zero, add_zero] at hle
  exact hle

private theorem continuous_infConv {X K : Type*} [TopologicalSpace X] [MetricSpace K]
    [Nonempty X] (ι : X → K) (f : X →ᵇ ℝ) (n : ℕ) :
    Continuous (infConv ι f n) := by
  have hstep : ∀ k₁ k₂ : K, infConv ι f n k₁ ≤ infConv ι f n k₂ + (n : ℝ) * dist k₁ k₂ := by
    intro k₁ k₂
    have hle : infConv ι f n k₁ - (n : ℝ) * dist k₁ k₂ ≤ infConv ι f n k₂ := by
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨y, rfl⟩
      have h1 : infConv ι f n k₁ ≤ f y + (n : ℝ) * dist k₁ (ι y) :=
        csInf_le (infConv_bddBelow ι f n k₁) ⟨y, rfl⟩
      have htri : (n : ℝ) * dist k₁ (ι y) ≤ (n : ℝ) * (dist k₁ k₂ + dist k₂ (ι y)) :=
        mul_le_mul_of_nonneg_left (dist_triangle k₁ k₂ (ι y)) (Nat.cast_nonneg n)
      linarith
    linarith
  have hlip : LipschitzWith (n : ℝ≥0) (infConv ι f n) :=
    LipschitzWith.of_dist_le_mul fun k₁ k₂ ↦ by
      rw [Real.dist_eq, abs_le]
      refine ⟨?_, ?_⟩
      · have := hstep k₂ k₁
        rw [dist_comm] at this
        simp only [NNReal.coe_natCast]
        linarith
      · have := hstep k₁ k₂
        simp only [NNReal.coe_natCast]
        linarith
  exact hlip.continuous

private theorem monotone_infConv {X K : Type*} [TopologicalSpace X] [MetricSpace K]
    [Nonempty X] (ι : X → K) (f : X →ᵇ ℝ) :
    Monotone (infConv ι f) := by
  intro m n hmn k
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  have h1 : infConv ι f m k ≤ f y + (m : ℝ) * dist k (ι y) :=
    csInf_le (infConv_bddBelow ι f m k) ⟨y, rfl⟩
  have h2 : (m : ℝ) * dist k (ι y) ≤ (n : ℝ) * dist k (ι y) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hmn) dist_nonneg
  linarith

private theorem tendsto_infConv {X K : Type*} [TopologicalSpace X] [MetricSpace K]
    [Nonempty X] {ι : X → K} (hι : Topology.IsInducing ι) (f : X →ᵇ ℝ) (x : X) :
    Filter.Tendsto (fun n ↦ infConv ι f n (ι x)) Filter.atTop (nhds (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont : ContinuousAt f x := f.continuous.continuousAt
  have hnhds : {y : X | f x - ε / 2 ≤ f y} ∈ nhds x := by
    have hlt : f x - ε / 2 < f x := by linarith
    exact hcont.preimage_mem_nhds (Ici_mem_nhds hlt)
  rw [isInducing_iff_nhds.1 hι, Filter.mem_comap] at hnhds
  obtain ⟨T, hT, hTsub⟩ := hnhds
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hT
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * ‖f‖) / δ)
  let N : ℕ := max 1 N₀
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) :=
    Nat.one_le_cast.2 (le_trans (le_max_left 1 N₀) hn)
  have hN₀n : (2 * ‖f‖) / δ < (n : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.2 (le_trans (le_max_right 1 N₀) hn))
  have h2norm : 2 * ‖f‖ ≤ (n : ℝ) * δ := (div_lt_iff₀ hδ).1 hN₀n |>.le
  have hlower : f x - ε / 2 ≤ infConv ι f n (ι x) := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    dsimp only
    rcases lt_or_ge (dist (ι x) (ι y)) δ with hlt | hge
    · have hyT : ι y ∈ T := hball (Metric.mem_ball.2 (by rwa [dist_comm]))
      have hyU : y ∈ {z : X | f x - ε / 2 ≤ f z} := hTsub hyT
      change f x - ε / 2 ≤ f y at hyU
      have hnonneg : 0 ≤ (n : ℝ) * dist (ι x) (ι y) := by positivity
      linarith
    · have hmul : (n : ℝ) * δ ≤ (n : ℝ) * dist (ι x) (ι y) :=
        mul_le_mul_of_nonneg_left hge (by linarith)
      have hf_low : -‖f‖ ≤ f y := f.neg_norm_le_apply y
      have hf_high : f x ≤ ‖f‖ := f.apply_le_norm x
      linarith
  have hupper : infConv ι f n (ι x) ≤ f x := infConv_le_apply ι f n x
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  linarith

/-- Every bounded continuous function `f : X →ᵇ ℝ` on a topological space `X` induced by a map
`ι : X → K` into a metric space `K` can be approximated pointwise on `X` simultaneously from below
by a monotone sequence `g : ℕ → C(K, ℝ)` and from above by an antitone sequence `h : ℕ → C(K, ℝ)`.
-/
theorem exists_monotone_and_antitone_continuous_tendsto
    {X K : Type*} [TopologicalSpace X] [MetricSpace K]
    {ι : X → K} (hι : Topology.IsInducing ι) (f : X →ᵇ ℝ) :
    ∃ (g h : ℕ → C(K, ℝ)),
      Monotone g ∧ (∀ n x, g n (ι x) ≤ f x) ∧
        (∀ x, Filter.Tendsto (fun n ↦ g n (ι x)) Filter.atTop (nhds (f x))) ∧
      Antitone h ∧ (∀ n x, f x ≤ h n (ι x)) ∧
        (∀ x, Filter.Tendsto (fun n ↦ h n (ι x)) Filter.atTop (nhds (f x))) := by
  rcases isEmpty_or_nonempty X with hemp | hne
  · exact ⟨0, 0, monotone_const, fun _ x ↦ IsEmpty.elim hemp x, fun x ↦ IsEmpty.elim hemp x,
      antitone_const, fun _ x ↦ IsEmpty.elim hemp x, fun x ↦ IsEmpty.elim hemp x⟩
  · let g : ℕ → C(K, ℝ) := fun n ↦ ⟨infConv ι f n, continuous_infConv ι f n⟩
    let g' : ℕ → C(K, ℝ) := fun n ↦ ⟨infConv ι (-f) n, continuous_infConv ι (-f) n⟩
    let h : ℕ → C(K, ℝ) := fun n ↦ -g' n
    refine ⟨g, h,
      fun m n hmn k ↦ monotone_infConv ι f hmn k,
      fun n x ↦ infConv_le_apply ι f n x,
      fun x ↦ tendsto_infConv hι f x,
      fun m n hmn k ↦ neg_le_neg (monotone_infConv ι (-f) hmn k),
      fun n x ↦ ?_,
      fun x ↦ ?_⟩
    · have hle : infConv ι (-f) n (ι x) ≤ (-f) x := infConv_le_apply ι (-f) n x
      change f x ≤ -infConv ι (-f) n (ι x)
      rw [neg_apply] at hle
      linarith
    · have ht := (tendsto_infConv hι (-f) x).neg
      simp only [neg_apply, neg_neg] at ht
      exact ht

end Lemma2

end Papers.arxiv_2209_08137
