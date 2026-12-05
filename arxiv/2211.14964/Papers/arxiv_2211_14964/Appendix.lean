module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriaan de Clercq, "The Daniell Integral:
   Integration without measure", arXiv:2211.14964v1, https://arxiv.org/abs/2211.14964. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.ChoksiContent
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.MeasureTheory.Measure.AddContent
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2211_14964.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.UniformSpace.Dini

/-!
# Appendix: Rings of Sets, Pre-Measures, Carathéodory Extension, Regularity, and Dini's Theorem

This module formalizes Section 7 (Appendix) of Adriaan de Clercq, *The Daniell Integral:
Integration without measure* (`arXiv:2211.14964v1`), under standard Lean axioms: rings and
`σ`-rings (`inter_eq_sdiff_sdiff_mem`, `isSetRing_iff_empty_union_sdiff`,
`isSigmaRing_iff_isSetRing_and_iUnion`), `σ`-algebras (`IsSigmaAlgebra`), pre-measures
(`IsPreMeasure`, `IsSigmaFinitePreMeasure`), complete measures
(`measure_isComplete_iff_subset_null`), Borel generation (`borel_real_eq_generateFrom_Ioo`),
Carathéodory extension and uniqueness (`exists_caratheodory_extension`,
`caratheodory_extension_unique`, `lebesgue_completion_isComplete`,
`borel_subset_lebesgue_measurable`), `G_δ`/`F_σ` sets (`IsFσ`, `isFσ_def`, `isFσ_iff_compl_isGδ`),
five-way Lebesgue regularity (`lebesgue_regularity_tfae`, `lebesgue_regularity_real_tfae`),
minimality of the Lebesgue completion (`lebesgue_completion_minimal`), Dini's theorem
(`dini_theorem`), and disjoint finite-measure indicator representations (`ringSimpleSpan`,
`exists_disjoint_rep_of_mem_ringSimpleSpan`, `ringSimpleIntegral`).

## Main declarations

* `Papers.arxiv_2211_14964.IsPreMeasure`, `Papers.arxiv_2211_14964.IsSigmaFinitePreMeasure`,
  `Papers.arxiv_2211_14964.caratheodoryExtension`
* `Papers.arxiv_2211_14964.IsFσ`, `Papers.arxiv_2211_14964.lebesgue_regularity_tfae`,
  `Papers.arxiv_2211_14964.lebesgue_completion_minimal`
* `Papers.arxiv_2211_14964.dini_theorem`, `Papers.arxiv_2211_14964.ringSimpleSpan`,
  `Papers.arxiv_2211_14964.exists_disjoint_rep_of_mem_ringSimpleSpan`,
  `Papers.arxiv_2211_14964.ringSimpleIntegral`

## Source correspondence

* `Amalgamation.tex` (`arXiv:2211.14964v1`, lines 3626–3812):
  `\label{def:sigma_ring}`, `\label{def:pre_measure}`, `\label{def:sigma_alg}`,
  `\label{def:complete_measure}`, `\label{def:sigma_gen}`, `\label{thm:regularity}`,
  `\label{thm:appendix_completion}`, `\label{thm:dini}`, `\label{lemma:disjoint_indicator}`.
-/

public section
noncomputable section

namespace Papers.arxiv_2211_14964

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

/-! ### Rings, `σ`-rings, `σ`-algebras, and pre-measures -/

section RingsAndPreMeasures
variable {X : Type*} {R A : Set (Set X)} {μ : Set X → ENNReal}

/-- Set-theoretic intersection identity `E ∩ F = E \ (E \ F)`. -/
theorem inter_eq_sdiff_sdiff (E F : Set X) : E ∩ F = E \ (E \ F) :=
  (Set.sdiff_sdiff_right_self E F).symm

/-- Closure of a set ring under intersection via `E ∩ F = E \ (E \ F)`. -/
theorem inter_eq_sdiff_sdiff_mem (hR : IsSetRing R) {E F : Set X} (hE : E ∈ R) (hF : F ∈ R) :
    E ∩ F = E \ (E \ F) ∧ E ∩ F ∈ R :=
  ⟨(Set.sdiff_sdiff_right_self E F).symm, hR.inter_mem hE hF⟩

/-- Equivalence between `MeasureTheory.IsSetRing` and `∅ ∈ R` with closure under `∪` and `\`. -/
theorem isSetRing_iff_empty_union_sdiff :
    IsSetRing R ↔ ∅ ∈ R ∧ (∀ E ∈ R, ∀ F ∈ R, E ∪ F ∈ R) ∧ (∀ E ∈ R, ∀ F ∈ R, E \ F ∈ R) :=
  ⟨fun hR ↦ ⟨hR.empty_mem, fun _ hE _ hF ↦ hR.union_mem hE hF,
      fun _ hE _ hF ↦ hR.sdiff_mem hE hF⟩,
    fun ⟨h0, hu, hd⟩ ↦ ⟨h0, fun _ _ hE hF ↦ hu _ hE _ hF, fun _ _ hE hF ↦ hd _ hE _ hF⟩⟩

/-- A nonempty family closed under binary unions and set differences is a set ring. -/
theorem isSetRing_iff_of_nonempty (hne : R.Nonempty) :
    IsSetRing R ↔ (∀ E ∈ R, ∀ F ∈ R, E ∪ F ∈ R) ∧ (∀ E ∈ R, ∀ F ∈ R, E \ F ∈ R) := by
  rw [isSetRing_iff_empty_union_sdiff]; obtain ⟨E, hE⟩ := hne
  exact ⟨fun h ↦ h.2, fun ⟨hu, hd⟩ ↦ ⟨by simpa using hd E hE E hE, hu, hd⟩⟩

/-- Equivalence between `MeasureTheory.IsSigmaRing` and a set ring closed under countable unions. -/
theorem isSigmaRing_iff_isSetRing_and_iUnion :
    IsSigmaRing R ↔ IsSetRing R ∧ ∀ E : ℕ → Set X, (∀ n, E n ∈ R) → (⋃ n, E n) ∈ R :=
  ⟨fun hR ↦ ⟨hR.isSetRing, fun _ hE ↦ hR.iUnion_mem hE⟩,
    fun ⟨hR, hiU⟩ ↦ ⟨hR.empty_mem, fun _ hE _ hF ↦ hR.sdiff_mem hE hF, hiU⟩⟩

/-- A class `A` of subsets of `X` is a `σ`-algebra if it contains `X` and is closed under relative
complements `X \ E` and countable unions. -/
def IsSigmaAlgebra (A : Set (Set X)) : Prop :=
  univ ∈ A ∧ (∀ E ∈ A, univ \ E ∈ A) ∧ ∀ f : ℕ → Set X, (∀ n, f n ∈ A) → (⋃ n, f n) ∈ A
theorem isSigmaAlgebra_def (A : Set (Set X)) :
    IsSigmaAlgebra A = (univ ∈ A ∧ (∀ E ∈ A, univ \ E ∈ A) ∧
      ∀ f : ℕ → Set X, (∀ n, f n ∈ A) → (⋃ n, f n) ∈ A) := by rfl
@[simp, grind =] theorem isSigmaAlgebra_iff :
    IsSigmaAlgebra A ↔ univ ∈ A ∧ (∀ E ∈ A, univ \ E ∈ A) ∧
      ∀ f : ℕ → Set X, (∀ n, f n ∈ A) → (⋃ n, f n) ∈ A := by rfl

theorem IsSigmaAlgebra.compl_mem (hA : IsSigmaAlgebra A) {E : Set X} (hE : E ∈ A) : Eᶜ ∈ A := by
  simpa [Set.compl_eq_univ_sdiff] using hA.2.1 E hE
theorem IsSigmaAlgebra.empty_mem (hA : IsSigmaAlgebra A) : ∅ ∈ A := by
  simpa using hA.compl_mem hA.1
theorem IsSigmaAlgebra.isSigmaRing (hA : IsSigmaAlgebra A) : IsSigmaRing A := by
  refine ⟨hA.empty_mem, fun E hE F hF ↦ ?_, fun f hf ↦ hA.2.2 f hf⟩
  have h1 : Eᶜ ∪ F ∈ A := by
    rw [show Eᶜ ∪ F = ⋃ n : ℕ, if n = 0 then Eᶜ else F by
      ext x; simp only [mem_union, mem_iUnion]
      exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨0, by simpa using hx⟩) (fun hx ↦ ⟨1, by simpa using hx⟩),
        fun ⟨n, hn⟩ ↦ by split_ifs at hn <;> [exact Or.inl hn; exact Or.inr hn]⟩]
    exact hA.2.2 _ fun n ↦ by split_ifs; exacts [hA.compl_mem hE, hF]
  have h2 := hA.compl_mem h1; rwa [compl_union, compl_compl, ← sdiff_eq] at h2
theorem IsSigmaAlgebra.isSetAlgebra (hA : IsSigmaAlgebra A) : IsSetAlgebra A :=
  ⟨hA.empty_mem, fun _ hE ↦ hA.compl_mem hE, fun _ _ hE hF ↦ hA.isSigmaRing.union_mem hE hF⟩

/-- Canonical `MeasurableSpace X` associated to an `IsSigmaAlgebra`. -/
@[instance_reducible] def IsSigmaAlgebra.toMeasurableSpace (hA : IsSigmaAlgebra A) :
    MeasurableSpace X := ⟨(· ∈ A), hA.empty_mem, fun _ hE ↦ hA.compl_mem hE, fun _ hf ↦ hA.2.2 _ hf⟩
@[simp] theorem IsSigmaAlgebra.measurableSet_toMeasurableSpace_iff (hA : IsSigmaAlgebra A)
    {E : Set X} : MeasurableSet[hA.toMeasurableSpace] E ↔ E ∈ A := by rfl
theorem isSigmaAlgebra_measurableSet (m : MeasurableSpace X) :
    IsSigmaAlgebra {E : Set X | MeasurableSet[m] E} :=
  ⟨@MeasurableSet.univ X m, fun _ hE ↦ (@MeasurableSet.univ X m).diff hE,
    fun _ hf ↦ @MeasurableSet.iUnion X ℕ m _ _ hf⟩

/-- A *pre-measure* on `R` is an `ℝ≥0∞`-valued set function with `μ ∅ = 0` that is countably
additive on pairwise disjoint sequences in `R` whose union lies in `R`. -/
def IsPreMeasure (R : Set (Set X)) (μ : Set X → ENNReal) : Prop :=
  μ ∅ = 0 ∧ ∀ E : ℕ → Set X, (∀ n, E n ∈ R) → Pairwise (Disjoint on E) → (⋃ n, E n) ∈ R →
    μ (⋃ n, E n) = ∑' n, μ (E n)
theorem isPreMeasure_def (R : Set (Set X)) (μ : Set X → ENNReal) :
    IsPreMeasure R μ = (μ ∅ = 0 ∧ ∀ E : ℕ → Set X, (∀ n, E n ∈ R) → Pairwise (Disjoint on E) →
      (⋃ n, E n) ∈ R → μ (⋃ n, E n) = ∑' n, μ (E n)) := by rfl
@[simp, grind =] theorem isPreMeasure_iff :
    IsPreMeasure R μ ↔ μ ∅ = 0 ∧ ∀ E : ℕ → Set X, (∀ n, E n ∈ R) → Pairwise (Disjoint on E) →
      (⋃ n, E n) ∈ R → μ (⋃ n, E n) = ∑' n, μ (E n) := by rfl
theorem IsPreMeasure.empty (hμ : IsPreMeasure R μ) : μ ∅ = 0 := hμ.1
theorem IsPreMeasure.iUnion (hμ : IsPreMeasure R μ) {E : ℕ → Set X} (hE : ∀ n, E n ∈ R)
    (hd : Pairwise (Disjoint on E)) (hU : (⋃ n, E n) ∈ R) :
    μ (⋃ n, E n) = ∑' n, μ (E n) := hμ.2 E hE hd hU

/-- Finite additivity of a pre-measure on disjoint sets in a ring `R`. -/
theorem IsPreMeasure.union (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    {E F : Set X} (hE : E ∈ R) (hF : F ∈ R) (hd : Disjoint E F) : μ (E ∪ F) = μ E + μ F := by
  let seq : ℕ → Set X | 0 => E | 1 => F | _ + 2 => ∅
  have hseqR : ∀ n, seq n ∈ R := by rintro (_ | _ | n) <;> simp [seq, hE, hF, hR.empty_mem]
  have hseqD : Pairwise (Disjoint on seq) := fun i j hij ↦ by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
      simp [Function.onFun, seq, hd, hd.symm] at hij ⊢
  have hseqU : (⋃ n, seq n) = E ∪ F := by
    ext x; simp only [mem_iUnion, mem_union]
    exact ⟨fun ⟨n, hn⟩ ↦ by rcases n with _ | _ | n <;> simp [seq] at hn <;> tauto,
      fun h ↦ h.elim (⟨0, ·⟩) (⟨1, ·⟩)⟩
  rw [← hseqU, hμ.iUnion hseqR hseqD (hseqU ▸ hR.union_mem hE hF),
    tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · simp [seq]
  · rintro (_ | _ | n) hn <;> simp [seq, hμ.empty] at hn ⊢

/-- Conversion of a pre-measure on a set ring `R` to an `AddContent ENNReal R`. -/
def IsPreMeasure.toAddContent (hR : IsSetRing R) (hμ : IsPreMeasure R μ) : AddContent ENNReal R :=
  hR.addContent_of_union μ hμ.empty fun hs ht hd ↦ hμ.union hR hs ht hd
theorem IsPreMeasure.toAddContent_def (hR : IsSetRing R) (hμ : IsPreMeasure R μ) :
    hμ.toAddContent hR =
      hR.addContent_of_union μ hμ.empty (fun hs ht hd ↦ hμ.union hR hs ht hd) := by rfl
@[simp, grind =] theorem IsPreMeasure.toAddContent_apply (hR : IsSetRing R)
    (hμ : IsPreMeasure R μ) (E : Set X) : hμ.toAddContent hR E = μ E := by rfl

/-- Every pre-measure on a set ring `R` is `σ`-subadditive as an `AddContent`. -/
theorem IsPreMeasure.isSigmaSubadditive (hR : IsSetRing R) (hμ : IsPreMeasure R μ) :
    (hμ.toAddContent hR).IsSigmaSubadditive :=
  isSigmaSubadditive_of_addContent_iUnion_eq_tsum hR fun _ hE hU hd ↦ hμ.iUnion hE hd hU
theorem IsPreMeasure.mono (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    {E F : Set X} (hE : E ∈ R) (hF : F ∈ R) (hEF : E ⊆ F) : μ E ≤ μ F :=
  addContent_mono (m := hμ.toAddContent hR) hR.isSetSemiring hE hF hEF
theorem IsPreMeasure.biUnion {ι : Type*} (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    {E : ι → Set X} {S : Finset ι} (hE : ∀ i ∈ S, E i ∈ R)
    (hd : (S : Set ι).PairwiseDisjoint E) : μ (⋃ i ∈ S, E i) = ∑ i ∈ S, μ (E i) :=
  addContent_biUnion_eq (m := hμ.toAddContent hR) hR hE hd
theorem IsPreMeasure.union_le (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    {E F : Set X} (hE : E ∈ R) (hF : F ∈ R) : μ (E ∪ F) ≤ μ E + μ F :=
  addContent_union_le (m := hμ.toAddContent hR) hR hE hF
theorem IsPreMeasure.biUnion_le {ι : Type*} (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    {E : ι → Set X} {S : Finset ι} (hE : ∀ i ∈ S, E i ∈ R) :
    μ (⋃ i ∈ S, E i) ≤ ∑ i ∈ S, μ (E i) :=
  addContent_biUnion_le (m := hμ.toAddContent hR) hR hE
theorem IsPreMeasure.iUnion_le (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    {E : ℕ → Set X} (hE : ∀ n, E n ∈ R) (hU : (⋃ n, E n) ∈ R) : μ (⋃ n, E n) ≤ ∑' n, μ (E n) :=
  hμ.isSigmaSubadditive hR hE hU

/-- Every `Measure X` is a pre-measure on the `σ`-algebra of measurable sets. -/
theorem measure_isPreMeasure [MeasurableSpace X] (ν : Measure X) :
    IsPreMeasure {E : Set X | MeasurableSet E} ν :=
  ⟨measure_empty, fun _ hE hd _ ↦ measure_iUnion hd hE⟩

/-- A pre-measure `μ` on `R` is `σ`-finite if `X` is a countable union of sets in `R` of finite
pre-measure. -/
def IsSigmaFinitePreMeasure (R : Set (Set X)) (μ : Set X → ENNReal) : Prop :=
  ∃ E : ℕ → Set X, (∀ n, E n ∈ R) ∧ (⋃ n, E n) = univ ∧ ∀ n, μ (E n) < ⊤
theorem isSigmaFinitePreMeasure_def (R : Set (Set X)) (μ : Set X → ENNReal) :
    IsSigmaFinitePreMeasure R μ =
      (∃ E : ℕ → Set X, (∀ n, E n ∈ R) ∧ (⋃ n, E n) = univ ∧ ∀ n, μ (E n) < ⊤) := by rfl
@[simp, grind =] theorem isSigmaFinitePreMeasure_iff :
    IsSigmaFinitePreMeasure R μ ↔
      ∃ E : ℕ → Set X, (∀ n, E n ∈ R) ∧ (⋃ n, E n) = univ ∧ ∀ n, μ (E n) < ⊤ := by rfl
theorem isSigmaFinitePreMeasure_of_univ_lt_top (hX : univ ∈ R) (hfin : μ univ < ⊤) :
    IsSigmaFinitePreMeasure R μ := ⟨fun _ ↦ univ, fun _ ↦ hX, iUnion_const _, fun _ ↦ hfin⟩

/-- Equivalence between `Measure.IsComplete` and measurability of subsets of measurable null sets.
-/
theorem measure_isComplete_iff_subset_null [MeasurableSpace X] (ν : Measure X) :
    ν.IsComplete ↔ ∀ E, MeasurableSet E → ν E = 0 → ∀ F ⊆ E, MeasurableSet F := by
  rw [Measure.isComplete_iff]
  exact ⟨fun h E _ hE0 F hFE ↦ h F (nonpos_iff_eq_zero.mp ((measure_mono hFE).trans_eq hE0)),
    fun h F hF0 ↦ h (toMeasurable ν F) (measurableSet_toMeasurable ν F)
      (by rw [measure_toMeasurable, hF0]) F (subset_toMeasurable ν F)⟩

/-- Minimality characterization of `MeasurableSpace.generateFrom C`. -/
theorem generateFrom_minimal_iff (C : Set (Set X)) (m : MeasurableSpace X) :
    MeasurableSpace.generateFrom C ≤ m ↔ ∀ E ∈ C, MeasurableSet[m] E :=
  ⟨fun h E hE ↦ h E (MeasurableSpace.measurableSet_generateFrom hE),
    fun h ↦ MeasurableSpace.generateFrom_le h⟩

/-! ### Carathéodory extension theorem and Lebesgue completion -/

/-- The Carathéodory extension of a pre-measure `μ` on a ring `R` to `generateFrom R`. -/
def caratheodoryExtension (hR : IsSetRing R) (hμ : IsPreMeasure R μ) :
    @Measure X (MeasurableSpace.generateFrom R) :=
  AddContent.measure (mα := MeasurableSpace.generateFrom R)
    (hμ.toAddContent hR) hR.isSetSemiring le_rfl (hμ.isSigmaSubadditive hR)
theorem caratheodoryExtension_def (hR : IsSetRing R) (hμ : IsPreMeasure R μ) :
    caratheodoryExtension hR hμ = AddContent.measure (mα := MeasurableSpace.generateFrom R)
      (hμ.toAddContent hR) hR.isSetSemiring le_rfl (hμ.isSigmaSubadditive hR) := by rfl
@[simp] theorem caratheodoryExtension_apply_of_mem (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    {E : Set X} (hE : E ∈ R) : caratheodoryExtension hR hμ E = μ E :=
  AddContent.measure_eq (mα := MeasurableSpace.generateFrom R)
    (hμ.toAddContent hR) hR.isSetSemiring rfl (hμ.isSigmaSubadditive hR) hE

/-- Carathéodory's extension theorem: every pre-measure `μ` on a set ring `R` extends to a
measure on `MeasurableSpace.generateFrom R`. -/
theorem exists_caratheodory_extension (hR : IsSetRing R) (hμ : IsPreMeasure R μ) :
    ∃ μ' : @Measure X (MeasurableSpace.generateFrom R), ∀ E ∈ R, μ' E = μ E :=
  ⟨caratheodoryExtension hR hμ, fun _ hE ↦ caratheodoryExtension_apply_of_mem hR hμ hE⟩

/-- Uniqueness in Carathéodory's extension theorem under `σ`-finiteness. -/
theorem caratheodory_extension_unique (hR : IsSetRing R) (hσ : IsSigmaFinitePreMeasure R μ)
    (μ₁ μ₂ : @Measure X (MeasurableSpace.generateFrom R))
    (hμ₁ : ∀ E ∈ R, μ₁ E = μ E) (hμ₂ : ∀ E ∈ R, μ₂ E = μ E) : μ₁ = μ₂ := by
  obtain ⟨E, hER, hEuniv, hEfin⟩ := hσ
  exact @Measure.ext_of_generateFrom_of_iUnion X (MeasurableSpace.generateFrom R)
    μ₁ μ₂ R E rfl hR.isSetSemiring.isPiSystem hEuniv hER
    (fun n ↦ by rw [hμ₁ (E n) (hER n)]; exact (hEfin n).ne) (fun s hs ↦ by rw [hμ₁ s hs, hμ₂ s hs])

/-- Combined existence and uniqueness of the Carathéodory extension for `σ`-finite pre-measures. -/
theorem existsUnique_caratheodory_extension (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    (hσ : IsSigmaFinitePreMeasure R μ) :
    ∃! μ' : @Measure X (MeasurableSpace.generateFrom R), ∀ E ∈ R, μ' E = μ E :=
  ⟨caratheodoryExtension hR hμ, fun _ hE ↦ caratheodoryExtension_apply_of_mem hR hμ hE,
    fun μ' hμ' ↦ caratheodory_extension_unique hR hσ μ' (caratheodoryExtension hR hμ) hμ'
      fun _ hE ↦ caratheodoryExtension_apply_of_mem hR hμ hE⟩
end RingsAndPreMeasures

/-- The Borel `σ`-algebra on `ℝ` is generated by all finite open intervals `(a, b)`. -/
theorem borel_real_eq_generateFrom_Ioo :
    borel ℝ = MeasurableSpace.generateFrom {J : Set ℝ | ∃ a b : ℝ, a < b ∧ J = Ioo a b} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ ⟨_, _, _, h⟩ ↦
    h ▸ isOpen_Ioo.measurableSet)
  rw [Real.borel_eq_generateFrom_Ioo_rat]
  refine MeasurableSpace.generateFrom_mono fun J hJ ↦ ?_
  simp only [mem_iUnion, mem_singleton_iff] at hJ
  obtain ⟨q, r, hqr, rfl⟩ := hJ; exact ⟨q, r, Rat.cast_lt.mpr hqr, rfl⟩

/-- Completeness of Lebesgue measure on the Lebesgue `σ`-algebra `NullMeasurableSpace ℝ volume`. -/
theorem lebesgue_completion_isComplete : (volume : Measure ℝ).completion.IsComplete := inferInstance
/-- Every Borel subset of `ℝ` belongs to the Lebesgue `σ`-algebra (`NullMeasurableSet`). -/
theorem borel_subset_lebesgue_measurable {E : Set ℝ} (hE : MeasurableSet[borel ℝ] E) :
    NullMeasurableSet E (volume : Measure ℝ) := MeasurableSet.nullMeasurableSet hE

/-! ### `G_δ` and `F_σ` sets, Lebesgue regularity, and minimality of the completion -/

/-- An `F_σ` set in a topological space is a countable union of closed sets. -/
def IsFσ {X : Type*} [TopologicalSpace X] (F : Set X) : Prop :=
  ∃ C : ℕ → Set X, (∀ n, IsClosed (C n)) ∧ F = ⋃ n, C n
theorem isFσ_def {X : Type*} [TopologicalSpace X] (F : Set X) :
    IsFσ F = (∃ C : ℕ → Set X, (∀ n, IsClosed (C n)) ∧ F = ⋃ n, C n) := by rfl
@[simp, grind =] theorem isFσ_iff {X : Type*} [TopologicalSpace X] {F : Set X} :
    IsFσ F ↔ ∃ C : ℕ → Set X, (∀ n, IsClosed (C n)) ∧ F = ⋃ n, C n := by rfl
theorem IsClosed.isFσ {X : Type*} [TopologicalSpace X] {F : Set X} (hF : IsClosed F) :
    IsFσ F := ⟨fun _ ↦ F, fun _ ↦ hF, (iUnion_const F).symm⟩
theorem isFσ_iff_compl_isGδ {X : Type*} [TopologicalSpace X] {F : Set X} :
    IsFσ F ↔ IsGδ Fᶜ := by
  rw [isFσ_iff, isGδ_iff_eq_iInter_nat]
  exact ⟨fun ⟨C, hC, hF⟩ ↦ ⟨fun n ↦ (C n)ᶜ, fun n ↦ (hC n).isOpen_compl,
      by rw [hF, compl_iUnion]⟩,
    fun ⟨U, hU, hcompl⟩ ↦ ⟨fun n ↦ (U n)ᶜ, fun n ↦ (hU n).isClosed_compl,
      by rw [← compl_compl F, hcompl, compl_iInter]⟩⟩
theorem IsFσ.measurableSet {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {F : Set X} (hF : IsFσ F) : MeasurableSet F := by
  obtain ⟨C, hC, rfl⟩ := hF; exact MeasurableSet.iUnion fun n ↦ (hC n).measurableSet

private theorem exists_open_superset_volume_sdiff_le {E : Set ℝ}
    (hE : NullMeasurableSet E volume) {ε : ENNReal} (hε : 0 < ε) :
    ∃ O : Set ℝ, IsOpen O ∧ E ⊆ O ∧ volume (O \ E) ≤ ε := by
  rcases eq_or_ne ε ⊤ with rfl | _
  · exact ⟨univ, isOpen_univ, subset_univ E, le_top⟩
  let B : ℕ → Set ℝ := fun n ↦ Metric.ball 0 (n + 1 : ℝ)
  let δ : ℕ → ENNReal := fun n ↦ (ε / 2) * (2⁻¹ : ENNReal) ^ n
  have hδ_ne : ∀ n, δ n ≠ 0 := fun n ↦ mul_ne_zero
    (ENNReal.div_ne_zero.mpr ⟨hε.ne', ENNReal.ofNat_ne_top⟩)
    (pow_ne_zero n (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
  have hEn_fin : ∀ n, volume (E ∩ B n) ≠ ⊤ := fun n ↦ by
    refine ((measure_mono inter_subset_right).trans_lt ?_).ne
    rw [Real.volume_ball]; exact ENNReal.ofReal_lt_top
  have hEn_null : ∀ n, NullMeasurableSet (E ∩ B n) volume :=
    fun n ↦ hE.inter Metric.isOpen_ball.measurableSet.nullMeasurableSet
  choose O hsub hopen hvol using fun n ↦
    let ⟨U, hsub, hopen, hlt⟩ := (E ∩ B n).exists_isOpen_lt_add (hEn_fin n) (hδ_ne n)
    (⟨U, hsub, hopen, (measure_sdiff_lt_of_lt_add (hEn_null n) hsub (hEn_fin n) hlt).le⟩ :
      ∃ U : Set ℝ, E ∩ B n ⊆ U ∧ IsOpen U ∧ volume (U \ (E ∩ B n)) ≤ δ n)
  refine ⟨⋃ n, O n, isOpen_iUnion hopen, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.mpr ⟨n, hsub n ⟨hx, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩⟩
  · have hsdiff : (⋃ n, O n) \ E ⊆ ⋃ n, (O n \ (E ∩ B n)) := fun x ⟨hxO, hxE⟩ ↦
      let ⟨n, hxn⟩ := mem_iUnion.mp hxO; mem_iUnion.mpr ⟨n, hxn, fun h ↦ hxE h.1⟩
    calc volume ((⋃ n, O n) \ E)
        ≤ ∑' n, volume (O n \ (E ∩ B n)) := (measure_mono hsdiff).trans (measure_iUnion_le _)
      _ ≤ ∑' n, δ n := tsum_le_tsum hvol
      _ = (ε / 2) * 2 := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
      _ = ε := ENNReal.div_mul_cancel (by norm_num) ENNReal.ofNat_ne_top

private theorem exists_isGδ_of_forall_open_sdiff_le {E : Set ℝ}
    (h : ∀ ε : ENNReal, 0 < ε → ∃ O : Set ℝ, IsOpen O ∧ E ⊆ O ∧ volume (O \ E) ≤ ε) :
    ∃ G : Set ℝ, IsGδ G ∧ E ⊆ G ∧ volume (G \ E) = 0 := by
  choose O hO hEO hvol using fun n : ℕ ↦ h _ (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (n + 1)))
  refine ⟨⋂ n, O n, IsGδ.iInter_of_isOpen hO, subset_iInter hEO, nonpos_iff_eq_zero.mp ?_⟩
  exact ge_of_tendsto (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
    (Filter.Eventually.of_forall fun n ↦
      (measure_mono (sdiff_le_sdiff_right (iInter_subset O n))).trans (hvol n))

private theorem exists_isGδ_superset_null_and_borel {N E G : Set ℝ}
    (hEG : E ⊆ G) (hN : volume N = 0) (hmGE : volume (G \ E) = 0) (hG : IsGδ G) :
    (∃ D : Set ℝ, MeasurableSet[borel ℝ] D ∧ N ⊆ D ∧ volume D = 0) ∧
      MeasurableSet[borel ℝ] G ∧ volume G = volume E := by
  obtain ⟨D, hD, hND, hDN⟩ := exists_isGδ_of_forall_open_sdiff_le
    fun _ hε ↦ exists_open_superset_volume_sdiff_le (.of_null hN) hε
  refine ⟨⟨D, hD.measurableSet, hND, nonpos_iff_eq_zero.mp ?_⟩, hG.measurableSet, ?_⟩
  · rw [← Set.union_sdiff_cancel hND]
    exact (measure_union_le N (D \ N)).trans_eq (by simp [hN, hDN])
  · rw [← Set.union_sdiff_cancel hEG, measure_union₀ (.of_null hmGE)
      disjoint_sdiff_self_right.aedisjoint, hmGE, add_zero]

private theorem forall_ennreal_pos_iff_forall_real_pos {P : ENNReal → Prop} (htop : P ⊤) :
    (∀ ε : ENNReal, 0 < ε → P ε) ↔ ∀ ε : ℝ, 0 < ε → P (ENNReal.ofReal ε) := by
  refine ⟨fun h ε hε ↦ h _ (ENNReal.ofReal_pos.mpr hε), fun h ε hε ↦ ?_⟩
  rcases eq_or_ne ε ⊤ with rfl | hne; · exact htop
  simpa [ENNReal.ofReal_toReal hne] using h ε.toReal (ENNReal.toReal_pos hε.ne' hne)

/-- `G_δ` superset characterization of Lebesgue measurable sets. -/
theorem nullMeasurableSet_volume_iff_exists_isGδ_sdiff_null (E : Set ℝ) :
    NullMeasurableSet E volume ↔ ∃ G : Set ℝ, IsGδ G ∧ E ⊆ G ∧ volume (G \ E) = 0 := by
  refine ⟨fun hE ↦ exists_isGδ_of_forall_open_sdiff_le
      fun _ hε ↦ exists_open_superset_volume_sdiff_le hE hε, fun ⟨G, hG, hEG, hGE0⟩ ↦ ?_⟩
  rw [show E = G \ (G \ E) by rw [Set.sdiff_sdiff_right_self, inter_eq_right.mpr hEG]]
  exact hG.measurableSet.nullMeasurableSet.diff (.of_null hGE0)

/-- Outer regularity characterization of Lebesgue measurable sets via open supersets. -/
theorem nullMeasurableSet_volume_iff_forall_open_sdiff_le (E : Set ℝ) :
    NullMeasurableSet E volume ↔
      ∀ ε : ENNReal, 0 < ε → ∃ O : Set ℝ, IsOpen O ∧ E ⊆ O ∧ volume (O \ E) ≤ ε :=
  ⟨fun hE _ hε ↦ exists_open_superset_volume_sdiff_le hE hε, fun h ↦
    (nullMeasurableSet_volume_iff_exists_isGδ_sdiff_null E).mpr
      (exists_isGδ_of_forall_open_sdiff_le h)⟩

/-- Real-`ε` outer regularity characterization of Lebesgue measurable sets. -/
theorem nullMeasurableSet_volume_iff_forall_real_open_sdiff_le (E : Set ℝ) :
    NullMeasurableSet E volume ↔
      ∀ ε : ℝ, 0 < ε → ∃ O : Set ℝ, IsOpen O ∧ E ⊆ O ∧ volume (O \ E) ≤ ENNReal.ofReal ε :=
  (nullMeasurableSet_volume_iff_forall_open_sdiff_le E).trans
    (forall_ennreal_pos_iff_forall_real_pos ⟨univ, isOpen_univ, subset_univ E, le_top⟩)

/-- Inner regularity characterization of Lebesgue measurable sets via closed subsets. -/
theorem nullMeasurableSet_volume_iff_forall_closed_sdiff_le (E : Set ℝ) :
    NullMeasurableSet E volume ↔
      ∀ ε : ENNReal, 0 < ε → ∃ F : Set ℝ, IsClosed F ∧ F ⊆ E ∧ volume (E \ F) ≤ ε := by
  rw [← NullMeasurableSet.compl_iff, nullMeasurableSet_volume_iff_forall_open_sdiff_le]
  exact ⟨fun h ε hε ↦ let ⟨O, hO, hEcO, hv⟩ := h ε hε
      ⟨Oᶜ, hO.isClosed_compl, compl_subset_comm.mp hEcO,
        by rwa [show E \ Oᶜ = O \ Eᶜ by ext x; simp [and_comm]]⟩,
    fun h ε hε ↦ let ⟨F, hF, hFE, hv⟩ := h ε hε
      ⟨Fᶜ, hF.isOpen_compl, compl_subset_compl.mpr hFE,
        by rwa [show Fᶜ \ Eᶜ = E \ F by ext x; simp [and_comm]]⟩⟩

/-- Real-`ε` inner regularity characterization of Lebesgue measurable sets. -/
theorem nullMeasurableSet_volume_iff_forall_real_closed_sdiff_le (E : Set ℝ) :
    NullMeasurableSet E volume ↔
      ∀ ε : ℝ, 0 < ε → ∃ F : Set ℝ, IsClosed F ∧ F ⊆ E ∧ volume (E \ F) ≤ ENNReal.ofReal ε :=
  (nullMeasurableSet_volume_iff_forall_closed_sdiff_le E).trans
    (forall_ennreal_pos_iff_forall_real_pos ⟨∅, isClosed_empty, empty_subset E, le_top⟩)

/-- `F_σ` subset characterization of Lebesgue measurable sets. -/
theorem nullMeasurableSet_volume_iff_exists_isFσ_sdiff_null (E : Set ℝ) :
    NullMeasurableSet E volume ↔ ∃ F : Set ℝ, IsFσ F ∧ F ⊆ E ∧ volume (E \ F) = 0 := by
  rw [← NullMeasurableSet.compl_iff, nullMeasurableSet_volume_iff_exists_isGδ_sdiff_null]
  refine ⟨fun ⟨G, hG, hEcG, h0⟩ ↦ ⟨Gᶜ, isFσ_iff_compl_isGδ.mpr (by simpa using hG),
      compl_subset_comm.mp hEcG, by rwa [show E \ Gᶜ = G \ Eᶜ by ext x; simp [and_comm]]⟩,
    fun ⟨F, hF, hFE, h0⟩ ↦ ⟨Fᶜ, isFσ_iff_compl_isGδ.mp hF, compl_subset_compl.mpr hFE,
      by rwa [show Fᶜ \ Eᶜ = E \ F by ext x; simp [and_comm]]⟩⟩

/-- Five-way regularity equivalence for Lebesgue measurable sets on `ℝ` (`ε : ENNReal`). -/
theorem lebesgue_regularity_tfae (E : Set ℝ) :
    [NullMeasurableSet E volume,
      ∀ ε : ENNReal, 0 < ε → ∃ O : Set ℝ, IsOpen O ∧ E ⊆ O ∧ volume (O \ E) ≤ ε,
      ∃ G : Set ℝ, IsGδ G ∧ E ⊆ G ∧ volume (G \ E) = 0,
      ∀ ε : ENNReal, 0 < ε → ∃ F : Set ℝ, IsClosed F ∧ F ⊆ E ∧ volume (E \ F) ≤ ε,
      ∃ F : Set ℝ, IsFσ F ∧ F ⊆ E ∧ volume (E \ F) = 0].TFAE := by
  tfae_have 1 ↔ 2 := nullMeasurableSet_volume_iff_forall_open_sdiff_le E
  tfae_have 1 ↔ 3 := nullMeasurableSet_volume_iff_exists_isGδ_sdiff_null E
  tfae_have 1 ↔ 4 := nullMeasurableSet_volume_iff_forall_closed_sdiff_le E
  tfae_have 1 ↔ 5 := nullMeasurableSet_volume_iff_exists_isFσ_sdiff_null E
  tfae_finish

/-- Five-way regularity equivalence for Lebesgue measurable sets on `ℝ` (`ε : ℝ`). -/
theorem lebesgue_regularity_real_tfae (E : Set ℝ) :
    [NullMeasurableSet E volume,
      ∀ ε : ℝ, 0 < ε → ∃ O : Set ℝ, IsOpen O ∧ E ⊆ O ∧ volume (O \ E) ≤ ENNReal.ofReal ε,
      ∃ G : Set ℝ, IsGδ G ∧ E ⊆ G ∧ volume (G \ E) = 0,
      ∀ ε : ℝ, 0 < ε → ∃ F : Set ℝ, IsClosed F ∧ F ⊆ E ∧ volume (E \ F) ≤ ENNReal.ofReal ε,
      ∃ F : Set ℝ, IsFσ F ∧ F ⊆ E ∧ volume (E \ F) = 0].TFAE := by
  tfae_have 1 ↔ 2 := nullMeasurableSet_volume_iff_forall_real_open_sdiff_le E
  tfae_have 1 ↔ 3 := nullMeasurableSet_volume_iff_exists_isGδ_sdiff_null E
  tfae_have 1 ↔ 4 := nullMeasurableSet_volume_iff_forall_real_closed_sdiff_le E
  tfae_have 1 ↔ 5 := nullMeasurableSet_volume_iff_exists_isFσ_sdiff_null E
  tfae_finish

/-- Minimality of the Lebesgue completion: if `mA` is a `σ`-algebra on `ℝ` containing `borel ℝ`
and `μ` is a complete measure on `mA` agreeing with Lebesgue measure on `borel ℝ`, then every
Lebesgue measurable set `E` belongs to `mA` and satisfies `μ E = volume E`. -/
theorem lebesgue_completion_minimal (mA : MeasurableSpace ℝ) (hborel : borel ℝ ≤ mA)
    (μ : @Measure ℝ mA) (hcomp : @Measure.IsComplete ℝ mA μ)
    (hμ_borel : ∀ B : Set ℝ, MeasurableSet[borel ℝ] B → μ B = volume B) {E : Set ℝ}
    (hE : @NullMeasurableSet ℝ Real.measurableSpace E volume) :
    MeasurableSet[mA] E ∧ μ E = volume E := by
  obtain ⟨G, hG, hEG, hmGE⟩ := (nullMeasurableSet_volume_iff_exists_isGδ_sdiff_null E).mp hE
  obtain ⟨⟨D, hD_borel, hGED, hmD⟩, hG_borel, hmG⟩ :=
    exists_isGδ_superset_null_and_borel hEG hmGE hmGE hG
  have hμD : μ D = 0 := (hμ_borel D hD_borel).trans hmD
  have hGE_mA : MeasurableSet[mA] (G \ E) :=
    (@measure_isComplete_iff_subset_null ℝ mA μ).mp hcomp D (hborel D hD_borel) hμD (G \ E) hGED
  have hμGE : μ (G \ E) = 0 := nonpos_iff_eq_zero.mp ((measure_mono hGED).trans_eq hμD)
  have hE_eq : E = G \ (G \ E) := by rw [Set.sdiff_sdiff_right_self, inter_eq_right.mpr hEG]
  refine ⟨hE_eq ▸ @MeasurableSet.diff ℝ mA G (G \ E) (hborel G hG_borel) hGE_mA, ?_⟩
  have hμG : μ G = μ E := by
    rw [← Set.union_sdiff_cancel hEG, measure_union disjoint_sdiff_self_right hGE_mA, hμGE,
      add_zero]
  exact hμG.symm.trans ((hμ_borel G hG_borel).trans hmG)

/-! ### Dini's theorem -/

/-- Dini's theorem for monotone increasing sequences on compact spaces. -/
theorem dini_tendstoUniformly_of_monotone {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : ℕ → X → ℝ} {g : X → ℝ} (hf_cont : ∀ n, Continuous (f n)) (hf_mono : Monotone f)
    (hg_cont : Continuous g) (hpt : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    TendstoUniformly f g atTop :=
  hf_mono.tendstoUniformly_of_forall_tendsto hf_cont hg_cont hpt

/-- Dini's theorem for antitone decreasing sequences on compact spaces. -/
theorem dini_tendstoUniformly_of_antitone {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : ℕ → X → ℝ} {g : X → ℝ} (hf_cont : ∀ n, Continuous (f n)) (hf_anti : Antitone f)
    (hg_cont : Continuous g) (hpt : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    TendstoUniformly f g atTop :=
  hf_anti.tendstoUniformly_of_forall_tendsto hf_cont hg_cont hpt

/-- Dini's theorem: a monotone sequence of continuous real-valued functions on a compact space
converging pointwise to a continuous limit converges uniformly. -/
theorem dini_theorem {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : ℕ → X → ℝ} {g : X → ℝ} (hf_cont : ∀ n, Continuous (f n))
    (hf_mono : Monotone f ∨ Antitone f) (hg_cont : Continuous g)
    (hpt : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) : TendstoUniformly f g atTop :=
  hf_mono.elim (dini_tendstoUniformly_of_monotone hf_cont · hg_cont hpt)
    (dini_tendstoUniformly_of_antitone hf_cont · hg_cont hpt)

/-! ### Disjoint indicator decomposition and linear integral on `ringSimpleSpan` -/

section SimpleFunctions
variable {X : Type*} {R : Set (Set X)} {μ : Set X → ENNReal}

/-- The real vector subspace `T = span { χ_E | E ∈ R ∧ μ E < ⊤ }` of `X → ℝ` generated by
indicators of sets in `R` of finite pre-measure. -/
def ringSimpleSpan (R : Set (Set X)) (μ : Set X → ENNReal) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ {f | ∃ E ∈ R, μ E < ⊤ ∧ f = E.indicator 1}
theorem ringSimpleSpan_def (R : Set (Set X)) (μ : Set X → ENNReal) :
    ringSimpleSpan R μ = Submodule.span ℝ {f | ∃ E ∈ R, μ E < ⊤ ∧ f = E.indicator 1} := by rfl

/-- The extended-real embedding `realToERealFn '' T` of `ringSimpleSpan R μ` into `X → EReal`. -/
def ringSimpleERealSet (R : Set (Set X)) (μ : Set X → ENNReal) : Set (X → EReal) :=
  realToERealFn '' (ringSimpleSpan R μ : Set (X → ℝ))
theorem ringSimpleERealSet_def (R : Set (Set X)) (μ : Set X → ENNReal) :
    ringSimpleERealSet R μ = realToERealFn '' (ringSimpleSpan R μ : Set (X → ℝ)) := by rfl
@[simp, grind =] theorem mem_ringSimpleERealSet_iff {g : X → EReal} :
    g ∈ ringSimpleERealSet R μ ↔ ∃ f ∈ ringSimpleSpan R μ, realToERealFn f = g := by rfl

theorem indicator_mem_ringSimpleSpan {E : Set X} (hE : E ∈ R) (hfin : μ E < ⊤) :
    E.indicator (1 : X → ℝ) ∈ ringSimpleSpan R μ := Submodule.subset_span ⟨E, hE, hfin, rfl⟩
theorem smul_indicator_mem_ringSimpleSpan (c : ℝ) {E : Set X} (hE : E ∈ R) (hfin : μ E < ⊤) :
    c • E.indicator (1 : X → ℝ) ∈ ringSimpleSpan R μ :=
  (ringSimpleSpan R μ).smul_mem c (indicator_mem_ringSimpleSpan hE hfin)
theorem sum_smul_indicator_mem_ringSimpleSpan {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (E : ι → Set X) (hE : ∀ i ∈ s, E i ∈ R ∧ μ (E i) < ⊤) :
    (∑ i ∈ s, c i • (E i).indicator (1 : X → ℝ)) ∈ ringSimpleSpan R μ :=
  (ringSimpleSpan R μ).sum_mem fun i hi ↦
    smul_indicator_mem_ringSimpleSpan (c i) (hE i hi).1 (hE i hi).2

/-- Induction principle for `ringSimpleSpan R μ`. -/
theorem ringSimpleSpan_induction (motive : (X → ℝ) → Prop) {f : X → ℝ}
    (hf : f ∈ ringSimpleSpan R μ) (h_ind : ∀ E ∈ R, μ E < ⊤ → motive (E.indicator 1))
    (h_zero : motive 0)
    (h_add : ∀ g₁ g₂, g₁ ∈ ringSimpleSpan R μ → g₂ ∈ ringSimpleSpan R μ →
      motive g₁ → motive g₂ → motive (g₁ + g₂))
    (h_smul : ∀ (a : ℝ) g, g ∈ ringSimpleSpan R μ → motive g → motive (a • g)) : motive f :=
  Submodule.span_induction (s := {g : X → ℝ | ∃ E ∈ R, μ E < ⊤ ∧ g = E.indicator 1})
    (p := fun g _ ↦ motive g) (fun _ ⟨E, hER, hfin, hEq⟩ ↦ hEq ▸ h_ind E hER hfin)
    h_zero h_add h_smul hf

private theorem add_indicator_disjoint_rep (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    {l : ℕ} {b : ℕ → ℝ} {B : ℕ → Set X} (hB_disj : Pairwise (Disjoint on B))
    (hB_mem : ∀ k, B k ∈ R ∧ μ (B k) < ⊤) (c : ℝ) {S : Set X} (hS : S ∈ R) (hSfin : μ S < ⊤) :
    ∃ (l' : ℕ) (b' : ℕ → ℝ) (B' : ℕ → Set X),
      Pairwise (Disjoint on B') ∧ (∀ k, B' k ∈ R ∧ μ (B' k) < ⊤) ∧
      ((∑ k ∈ Finset.range l, b k • (B k).indicator (1 : X → ℝ)) +
          c • S.indicator (1 : X → ℝ) =
        ∑ k ∈ Finset.range l', b' k • (B' k).indicator (1 : X → ℝ)) ∧
      (∑ k ∈ Finset.range l', b' k * (μ (B' k)).toReal) =
        (∑ k ∈ Finset.range l, b k * (μ (B k)).toReal) + c * (μ S).toReal := by
  let U : Set X := ⋃ k ∈ Finset.range l, B k
  have hUR : U ∈ R := hR.biUnion_mem (Finset.range l) fun k _ ↦ (hB_mem k).1
  let B' : ℕ → Set X := fun i ↦
    if i < l then B i \ S else if i < 2 * l then B (i - l) ∩ S else if i = 2 * l then S \ U else ∅
  let b' : ℕ → ℝ := fun i ↦
    if i < l then b i else if i < 2 * l then b (i - l) + c else if i = 2 * l then c else 0
  have hB'_disj : Pairwise (Disjoint on B') := by
    intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj; dsimp [B'] at hxi hxj
    split_ifs at hxi with hi1 hi2 hi3 <;> split_ifs at hxj with hj1 hj2 hj3
    all_goals try first
      | exact hxi | exact hxj | exact hxi.2 hxj.2 | exact hxj.2 hxi.2
      | exact hxi.2 hxj.1 | exact hxj.2 hxi.1 | omega
    · exact hij (by_contra fun hne ↦ Set.disjoint_left.mp (hB_disj hne) hxi.1 hxj.1)
    · exact Set.disjoint_left.mp (hB_disj (by omega)) hxi.1 hxj.1
    · exact hxj.2 (mem_biUnion (Finset.mem_range.mpr (by omega)) hxi.1)
    · exact hxi.2 (mem_biUnion (Finset.mem_range.mpr (by omega)) hxj.1)
  have hB'_mem : ∀ k, B' k ∈ R ∧ μ (B' k) < ⊤ := fun i ↦ by
    dsimp [B']; split_ifs with hi1 hi2 hi3
    · exact ⟨hR.sdiff_mem (hB_mem i).1 hS,
        (hμ.mono hR (hR.sdiff_mem (hB_mem i).1 hS) (hB_mem i).1 sdiff_subset).trans_lt (hB_mem i).2⟩
    · have hm := hR.inter_mem (hB_mem (i - l)).1 hS
      exact ⟨hm, (hμ.mono hR hm (hB_mem (i - l)).1 inter_subset_left).trans_lt (hB_mem (i - l)).2⟩
    · exact ⟨hR.sdiff_mem hS hUR,
        (hμ.mono hR (hR.sdiff_mem hS hUR) hS sdiff_subset).trans_lt hSfin⟩
    · exact ⟨hR.empty_mem, by simp [hμ.empty]⟩
  refine ⟨2 * l + 1, b', B', hB'_disj, hB'_mem, ?_, ?_⟩
  · ext x; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have evalB' (j : ℕ) (hj : j < 2 * l + 1) (hxj : x ∈ B' j) :
        (∑ i ∈ Finset.range (2 * l + 1), b' i * (B' i).indicator (1 : X → ℝ) x) = b' j := by
      rw [Finset.sum_eq_single j (fun i _ hi ↦ by
        simp [indicator_of_notMem (fun hxi ↦ Set.disjoint_left.mp (hB'_disj hi) hxi hxj)])
        (fun h ↦ absurd (Finset.mem_range.mpr hj) h)]; simp [hxj]
    by_cases hxU : x ∈ U
    · obtain ⟨k₀, hk₀, hxk₀⟩ := Set.mem_iUnion₂.mp hxU
      have hk₀l : k₀ < l := Finset.mem_range.mp hk₀
      rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by
        simp [indicator_of_notMem (fun hxk ↦ Set.disjoint_left.mp (hB_disj hk) hxk hxk₀)])
        (fun h ↦ absurd hk₀ h)]
      by_cases hxS : x ∈ S
      · have h1 : ¬ l + k₀ < l := by omega
        have h2 : l + k₀ < 2 * l := by omega
        rw [evalB' (l + k₀) (by omega) (by simp [B', h1, h2, hxk₀, hxS])]
        simp [b', h1, h2, hxk₀, hxS]
      · rw [evalB' k₀ (by omega) (by simp [B', hk₀l, hxk₀, hxS])]; simp [b', hk₀l, hxk₀, hxS]
    · rw [Finset.sum_eq_zero fun k hk ↦ by
        simp [indicator_of_notMem (fun hxk ↦ hxU (mem_biUnion hk hxk))]]
      by_cases hxS : x ∈ S
      · have h1 : ¬ 2 * l < l := by omega
        rw [evalB' (2 * l) (by omega) (by simp [B', h1, hxS, hxU])]; simp [b', h1, hxS]
      · rw [Finset.sum_eq_zero fun i _ ↦ ?_]; · simp [hxS]
        have hnot : x ∉ B' i := by
          dsimp [B']; split_ifs with h1 h2 h3
          · exact fun h ↦ hxU (mem_biUnion (Finset.mem_range.mpr h1) h.1)
          · exact fun h ↦ hxS h.2
          · exact fun h ↦ hxS h.1
          · exact id
        simp [indicator_of_notMem hnot]
  · have hμ_Bk : ∀ k, (μ (B k)).toReal = (μ (B k \ S)).toReal + (μ (B k ∩ S)).toReal := by
      intro k
      have hBk_eq : B k = (B k \ S) ∪ (B k ∩ S) := (Set.sdiff_union_inter (B k) S).symm
      have hμ_eq : μ (B k) = μ (B k \ S) + μ (B k ∩ S) := by
        conv_lhs => rw [hBk_eq]
        exact hμ.union hR (hR.sdiff_mem (hB_mem k).1 hS) (hR.inter_mem (hB_mem k).1 hS)
          Set.disjoint_sdiff_inter
      have hfin1 : μ (B k \ S) ≠ ⊤ :=
        ((hμ.mono hR (hR.sdiff_mem (hB_mem k).1 hS) (hB_mem k).1 sdiff_subset).trans_lt
          (hB_mem k).2).ne
      have hfin2 : μ (B k ∩ S) ≠ ⊤ :=
        ((hμ.mono hR (hR.inter_mem (hB_mem k).1 hS) (hB_mem k).1 inter_subset_left).trans_lt
          (hB_mem k).2).ne
      rw [hμ_eq, ENNReal.toReal_add hfin1 hfin2]
    let V : Set X := ⋃ k ∈ Finset.range l, B k ∩ S
    have hVR : V ∈ R :=
      hR.biUnion_mem (Finset.range l) fun k _ ↦ hR.inter_mem (hB_mem k).1 hS
    have hS_eq : S = (S \ U) ∪ V := by
      ext x; simp only [U, V, mem_union, Set.mem_sdiff, mem_iUnion, exists_prop, mem_inter_iff]
      constructor
      · intro hxS
        by_cases hxU : ∃ k ∈ Finset.range l, x ∈ B k
        · obtain ⟨k, hk, hxk⟩ := hxU; exact Or.inr ⟨k, hk, hxk, hxS⟩
        · exact Or.inl ⟨hxS, hxU⟩
      · rintro (⟨hxS, _⟩ | ⟨_, _, _, hxS⟩) <;> exact hxS
    have hdisj_SV : Disjoint (S \ U) V := Set.disjoint_left.mpr fun x h1 h2 ↦ by
      obtain ⟨k, hk, hxk, _⟩ := mem_iUnion₂.mp h2
      exact h1.2 (mem_biUnion hk hxk)
    have hμ_V : μ V = ∑ k ∈ Finset.range l, μ (B k ∩ S) :=
      hμ.biUnion hR (fun k _ ↦ hR.inter_mem (hB_mem k).1 hS) fun i _ j _ hij ↦
        Set.disjoint_left.mpr fun x h1 h2 ↦ Set.disjoint_left.mp (hB_disj hij) h1.1 h2.1
    have hfin_SU : μ (S \ U) ≠ ⊤ :=
      ((hμ.mono hR (hR.sdiff_mem hS hUR) hS sdiff_subset).trans_lt hSfin).ne
    have hfin_BS : ∀ k ∈ Finset.range l, μ (B k ∩ S) ≠ ⊤ := fun k _ ↦
      ((hμ.mono hR (hR.inter_mem (hB_mem k).1 hS) hS inter_subset_right).trans_lt hSfin).ne
    have hfin_V : μ V ≠ ⊤ := by
      rw [hμ_V]; exact (ENNReal.sum_lt_top.mpr fun k hk ↦ (hfin_BS k hk).lt_top).ne
    have hμ_S : (μ S).toReal = (μ (S \ U)).toReal + ∑ k ∈ Finset.range l, (μ (B k ∩ S)).toReal := by
      have hS_add : μ S = μ (S \ U) + μ V := by
        conv_lhs => rw [hS_eq]
        exact hμ.union hR (hR.sdiff_mem hS hUR) hVR hdisj_SV
      rw [hS_add, ENNReal.toReal_add hfin_SU hfin_V, hμ_V, ENNReal.toReal_sum hfin_BS]
    have hlast : b' (2 * l) * (μ (B' (2 * l))).toReal = c * (μ (S \ U)).toReal := by
      have h1 : ¬ 2 * l < l := by omega
      simp [b', B', h1]
    have hfirst : (∑ i ∈ Finset.range l, b' i * (μ (B' i)).toReal) =
        ∑ i ∈ Finset.range l, b i * (μ (B i \ S)).toReal :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hil : i < l := Finset.mem_range.mp hi
        simp [b', B', hil]
    have hmid : (∑ i ∈ Finset.range l, b' (l + i) * (μ (B' (l + i))).toReal) =
        ∑ i ∈ Finset.range l, (b i + c) * (μ (B i ∩ S)).toReal :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hil : i < l := Finset.mem_range.mp hi
        have h1 : ¬ l + i < l := by omega
        have h2 : l + i < 2 * l := by omega
        simp [b', B', h1, h2]
    rw [Finset.sum_range_succ, two_mul, Finset.sum_range_add, hfirst, hmid, ← two_mul, hlast]
    have hsplit1 : (∑ i ∈ Finset.range l, (b i + c) * (μ (B i ∩ S)).toReal) =
        (∑ i ∈ Finset.range l, b i * (μ (B i ∩ S)).toReal) +
          ∑ i ∈ Finset.range l, c * (μ (B i ∩ S)).toReal := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    have hsplit2 : (∑ k ∈ Finset.range l, b k * (μ (B k)).toReal) =
        (∑ k ∈ Finset.range l, b k * (μ (B k \ S)).toReal) +
          ∑ k ∈ Finset.range l, b k * (μ (B k ∩ S)).toReal := by
      simp_rw [hμ_Bk, mul_add, Finset.sum_add_distrib]
    rw [hsplit1, hsplit2, hμ_S, mul_add, Finset.mul_sum]
    ring

/-- Every function `f ∈ ringSimpleSpan R μ` admits a representation
`f = ∑ k ∈ Finset.range l, b k • (B k).indicator 1` over pairwise disjoint sets `B k ∈ R` of
finite pre-measure `μ (B k) < ⊤`. -/
theorem exists_disjoint_rep_of_mem_ringSimpleSpan (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    {f : X → ℝ} (hf : f ∈ ringSimpleSpan R μ) :
    ∃ (l : ℕ) (b : ℕ → ℝ) (B : ℕ → Set X), Pairwise (Disjoint on B) ∧
      (∀ k, B k ∈ R ∧ μ (B k) < ⊤) ∧ f = ∑ k ∈ Finset.range l, b k • (B k).indicator (1 : X → ℝ) :=
  ringSimpleSpan_induction (fun g ↦ ∃ (l : ℕ) (b : ℕ → ℝ) (B : ℕ → Set X),
      Pairwise (Disjoint on B) ∧ (∀ k, B k ∈ R ∧ μ (B k) < ⊤) ∧
      g = ∑ k ∈ Finset.range l, b k • (B k).indicator (1 : X → ℝ)) hf
    (fun _ hER hEfin ↦ by
      obtain ⟨l, b, B, hd, hm, heq, _⟩ := add_indicator_disjoint_rep hR hμ (l := 0)
        (b := fun _ ↦ 0) (B := fun _ ↦ ∅) (fun _ _ _ ↦ disjoint_empty _)
        (fun _ ↦ ⟨hR.empty_mem, by simp [hμ.empty]⟩) 1 hER hEfin
      exact ⟨l, b, B, hd, hm, by simpa using heq⟩)
    ⟨0, fun _ ↦ 0, fun _ ↦ ∅, fun _ _ _ ↦ disjoint_empty _,
      fun _ ↦ ⟨hR.empty_mem, by simp [hμ.empty]⟩, by simp⟩
    (fun g₁ _ _ _ h₁ ⟨l₂, b₂, B₂, _, hB₂_mem, hEq⟩ ↦ by
      rw [hEq]
      have hstep : ∀ m : ℕ, ∃ (l : ℕ) (b : ℕ → ℝ) (B : ℕ → Set X),
          Pairwise (Disjoint on B) ∧ (∀ k, B k ∈ R ∧ μ (B k) < ⊤) ∧
          g₁ + ∑ k ∈ Finset.range m, b₂ k • (B₂ k).indicator (1 : X → ℝ) =
            ∑ k ∈ Finset.range l, b k • (B k).indicator (1 : X → ℝ) := fun m ↦ by
        induction m with
        | zero => simpa using h₁
        | succ n ih =>
          obtain ⟨l, b, B, hd, hm, heq⟩ := ih
          rw [Finset.sum_range_succ, ← add_assoc, heq]
          obtain ⟨l', b', B', hd', hm', heq', _⟩ :=
            add_indicator_disjoint_rep hR hμ hd hm (b₂ n) (hB₂_mem n).1 (hB₂_mem n).2
          exact ⟨l', b', B', hd', hm', heq'⟩
      exact hstep l₂)
    (fun a _ _ ⟨l, b, B, hd, hm, hEq⟩ ↦ ⟨l, fun k ↦ a * b k, B, hd, hm, by
      rw [hEq, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul]⟩)

/-- Closure of `ringSimpleSpan R μ` under pointwise absolute value `|f|`. -/
theorem abs_mem_ringSimpleSpan (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    {f : X → ℝ} (hf : f ∈ ringSimpleSpan R μ) : |f| ∈ ringSimpleSpan R μ := by
  obtain ⟨l, b, B, hB_disj, hB_mem, rfl⟩ := exists_disjoint_rep_of_mem_ringSimpleSpan hR hμ hf
  rw [show |∑ k ∈ Finset.range l, b k • (B k).indicator (1 : X → ℝ)| =
      ∑ k ∈ Finset.range l, |b k| • (B k).indicator (1 : X → ℝ) by
    ext x; simp only [Pi.abs_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hx : ∃ k ∈ Finset.range l, x ∈ B k
    · obtain ⟨k₀, hk₀, hxk₀⟩ := hx
      have evalB (c : ℕ → ℝ) :
          (∑ k ∈ Finset.range l, c k * (B k).indicator (1 : X → ℝ) x) = c k₀ := by
        rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by
          simp [indicator_of_notMem (fun hxk ↦ Set.disjoint_left.mp (hB_disj hk) hxk hxk₀)])
          (fun h ↦ absurd hk₀ h)]; simp [hxk₀]
      rw [evalB b, evalB fun k ↦ |b k|]
    · push Not at hx
      rw [Finset.sum_eq_zero fun k hk ↦ by simp [indicator_of_notMem (hx k hk)],
        Finset.sum_eq_zero fun k hk ↦ by simp [indicator_of_notMem (hx k hk)], abs_zero]]
  exact sum_smul_indicator_mem_ringSimpleSpan (Finset.range l) (fun k ↦ |b k|) B fun k _ ↦ hB_mem k

/-- Closure of `ringSimpleSpan R μ` under pointwise supremum `⊔`. -/
theorem sup_mem_ringSimpleSpan (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    {f g : X → ℝ} (hf : f ∈ ringSimpleSpan R μ) (hg : g ∈ ringSimpleSpan R μ) :
    f ⊔ g ∈ ringSimpleSpan R μ := by
  rw [show f ⊔ g = (2⁻¹ : ℝ) • ((f + g) + |f - g|) by
    ext x; simp only [Pi.sup_apply, Pi.smul_apply, Pi.add_apply, Pi.abs_apply, Pi.sub_apply,
      smul_eq_mul]
    rcases le_total (f x) (g x) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring]
  exact (ringSimpleSpan R μ).smul_mem 2⁻¹ ((ringSimpleSpan R μ).add_mem
    ((ringSimpleSpan R μ).add_mem hf hg)
    (abs_mem_ringSimpleSpan hR hμ ((ringSimpleSpan R μ).sub_mem hf hg)))

/-- Closure of `ringSimpleSpan R μ` under pointwise infimum `⊓`. -/
theorem inf_mem_ringSimpleSpan (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    {f g : X → ℝ} (hf : f ∈ ringSimpleSpan R μ) (hg : g ∈ ringSimpleSpan R μ) :
    f ⊓ g ∈ ringSimpleSpan R μ := by
  simpa [neg_sup] using (ringSimpleSpan R μ).neg_mem (sup_mem_ringSimpleSpan hR hμ
    ((ringSimpleSpan R μ).neg_mem hf) ((ringSimpleSpan R μ).neg_mem hg))

/-- For any set ring `R` and pre-measure `μ`, `ringSimpleERealSet R μ` is an extended vector
lattice in `X → EReal`. -/
theorem isExtendedVectorLattice_ringSimpleERealSet (hR : IsSetRing R) (hμ : IsPreMeasure R μ) :
    IsExtendedVectorLattice (ringSimpleERealSet R μ) :=
  isExtendedVectorLattice_image_realToERealFn (ringSimpleSpan R μ).zero_mem
    (fun _ _ ↦ (ringSimpleSpan R μ).add_mem) (fun c _ ↦ (ringSimpleSpan R μ).smul_mem c)
    (fun _ _ ↦ sup_mem_ringSimpleSpan hR hμ) (fun _ _ ↦ inf_mem_ringSimpleSpan hR hμ)

private theorem disjoint_sum_eval {l : ℕ} {b : ℕ → ℝ} {B : ℕ → Set X}
    (hB : Pairwise (Disjoint on B)) {k₀ : ℕ} (hk₀ : k₀ < l) {x : X} (hx : x ∈ B k₀) :
    (∑ k ∈ Finset.range l, b k • (B k).indicator (1 : X → ℝ)) x = b k₀ := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k₀
    (fun k _ hk ↦ by simp [indicator_of_notMem (fun hxk ↦ Set.disjoint_left.mp (hB hk) hxk hx)])
    (fun h ↦ absurd (Finset.mem_range.mpr hk₀) h)]
  simp [hx]

private theorem disjoint_sum_eval_zero {l : ℕ} {b : ℕ → ℝ} {B : ℕ → Set X}
    {x : X} (hx : ∀ k < l, x ∉ B k) :
    (∑ k ∈ Finset.range l, b k • (B k).indicator (1 : X → ℝ)) x = 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_eq_zero fun k hk ↦ by
    simp [indicator_of_notMem (hx k (Finset.mem_range.mp hk))]

private theorem sum_disjoint_rep_eq_inter (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    {l₁ l₂ : ℕ} {a b : ℕ → ℝ} {A B : ℕ → Set X}
    (hA_disj : Pairwise (Disjoint on A)) (hA_mem : ∀ k, A k ∈ R ∧ μ (A k) < ⊤)
    (hB_disj : Pairwise (Disjoint on B)) (hB_mem : ∀ j, B j ∈ R ∧ μ (B j) < ⊤)
    (heq : (∑ k ∈ Finset.range l₁, a k • (A k).indicator (1 : X → ℝ)) =
      ∑ j ∈ Finset.range l₂, b j • (B j).indicator (1 : X → ℝ)) :
    (∑ k ∈ Finset.range l₁, a k * (μ (A k)).toReal) =
      ∑ k ∈ Finset.range l₁, ∑ j ∈ Finset.range l₂, a k * (μ (A k ∩ B j)).toReal := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkl : k < l₁ := Finset.mem_range.mp hk
  let U : Set X := ⋃ j ∈ Finset.range l₂, B j
  have hUR : U ∈ R := hR.biUnion_mem (Finset.range l₂) fun j _ ↦ (hB_mem j).1
  let V : Set X := ⋃ j ∈ Finset.range l₂, A k ∩ B j
  have hVR : V ∈ R :=
    hR.biUnion_mem (Finset.range l₂) fun j _ ↦ hR.inter_mem (hA_mem k).1 (hB_mem j).1
  have hAk_eq : A k = (A k \ U) ∪ V := by
    ext x; simp only [U, V, mem_union, Set.mem_sdiff, mem_iUnion, exists_prop, mem_inter_iff]
    constructor
    · intro hxk
      by_cases hxU : ∃ j ∈ Finset.range l₂, x ∈ B j
      · obtain ⟨j, hj, hxj⟩ := hxU; exact Or.inr ⟨j, hj, hxk, hxj⟩
      · exact Or.inl ⟨hxk, hxU⟩
    · rintro (⟨hxk, _⟩ | ⟨_, _, hxk, _⟩) <;> exact hxk
  have hdisj_UV : Disjoint (A k \ U) V := Set.disjoint_left.mpr fun x h1 h2 ↦ by
    obtain ⟨j, hj, _, hxj⟩ := mem_iUnion₂.mp h2
    exact h1.2 (mem_biUnion hj hxj)
  have hμ_Ak : μ (A k) = μ (A k \ U) + μ V := by
    conv_lhs => rw [hAk_eq]
    exact hμ.union hR (hR.sdiff_mem (hA_mem k).1 hUR) hVR hdisj_UV
  have hμ_V : μ V = ∑ j ∈ Finset.range l₂, μ (A k ∩ B j) :=
    hμ.biUnion hR (fun j _ ↦ hR.inter_mem (hA_mem k).1 (hB_mem j).1) fun i _ j _ hij ↦
      Set.disjoint_left.mpr fun x h1 h2 ↦ Set.disjoint_left.mp (hB_disj hij) h1.2 h2.2
  have hfin_diff : μ (A k \ U) ≠ ⊤ :=
    ((hμ.mono hR (hR.sdiff_mem (hA_mem k).1 hUR) (hA_mem k).1 sdiff_subset).trans_lt
      (hA_mem k).2).ne
  have hfin_inter : ∀ j ∈ Finset.range l₂, μ (A k ∩ B j) ≠ ⊤ := fun j _ ↦
    ((hμ.mono hR (hR.inter_mem (hA_mem k).1 (hB_mem j).1) (hA_mem k).1
      inter_subset_left).trans_lt (hA_mem k).2).ne
  have hfin_V : μ V ≠ ⊤ := by
    rw [hμ_V]; exact (ENNReal.sum_lt_top.mpr fun j hj ↦ (hfin_inter j hj).lt_top).ne
  have htoReal_Ak : (μ (A k)).toReal =
      (μ (A k \ U)).toReal + ∑ j ∈ Finset.range l₂, (μ (A k ∩ B j)).toReal := by
    rw [hμ_Ak, ENNReal.toReal_add hfin_diff hfin_V, hμ_V, ENNReal.toReal_sum hfin_inter]
  have hdiff_zero : a k * (μ (A k \ U)).toReal = 0 := by
    by_cases hne : (A k \ U).Nonempty
    · obtain ⟨x, hxk, hxU⟩ := hne
      have hLHS : (∑ i ∈ Finset.range l₁, a i • (A i).indicator (1 : X → ℝ)) x = a k :=
        disjoint_sum_eval hA_disj hkl hxk
      have hRHS : (∑ j ∈ Finset.range l₂, b j • (B j).indicator (1 : X → ℝ)) x = 0 :=
        disjoint_sum_eval_zero fun j hj hxj ↦ hxU (mem_biUnion (Finset.mem_range.mpr hj) hxj)
      have ha0 : a k = 0 := by rw [← hLHS, heq, hRHS]
      simp [ha0]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, hμ.empty, ENNReal.toReal_zero, mul_zero]
  rw [htoReal_Ak, mul_add, hdiff_zero, zero_add, Finset.mul_sum]

private theorem sum_disjoint_rep_eq_of_eq (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    {l₁ l₂ : ℕ} {a b : ℕ → ℝ} {A B : ℕ → Set X}
    (hA_disj : Pairwise (Disjoint on A)) (hA_mem : ∀ k, A k ∈ R ∧ μ (A k) < ⊤)
    (hB_disj : Pairwise (Disjoint on B)) (hB_mem : ∀ j, B j ∈ R ∧ μ (B j) < ⊤)
    (heq : (∑ k ∈ Finset.range l₁, a k • (A k).indicator (1 : X → ℝ)) =
      ∑ j ∈ Finset.range l₂, b j • (B j).indicator (1 : X → ℝ)) :
    (∑ k ∈ Finset.range l₁, a k * (μ (A k)).toReal) =
      ∑ j ∈ Finset.range l₂, b j * (μ (B j)).toReal := by
  rw [sum_disjoint_rep_eq_inter hR hμ hA_disj hA_mem hB_disj hB_mem heq,
    sum_disjoint_rep_eq_inter hR hμ hB_disj hB_mem hA_disj hA_mem heq.symm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Set.inter_comm (B j) (A k)]
  by_cases hne : (A k ∩ B j).Nonempty
  · obtain ⟨x, hxk, hxj⟩ := hne
    have hLHS := disjoint_sum_eval (b := a) hA_disj (Finset.mem_range.mp hk) hxk
    have hRHS := disjoint_sum_eval (b := b) hB_disj (Finset.mem_range.mp hj) hxj
    have hab : a k = b j := by rw [← hLHS, heq, hRHS]
    rw [hab]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, hμ.empty, ENNReal.toReal_zero, mul_zero, mul_zero]

private def ringSimpleIntegralFun (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    (f : ringSimpleSpan R μ) : ℝ :=
  let rep := exists_disjoint_rep_of_mem_ringSimpleSpan hR hμ f.2
  ∑ k ∈ Finset.range rep.choose,
    rep.choose_spec.choose k * (μ (rep.choose_spec.choose_spec.choose k)).toReal

private theorem ringSimpleIntegralFun_eq_of_disjoint_rep (hR : IsSetRing R)
    (hμ : IsPreMeasure R μ) {f : ringSimpleSpan R μ} {l : ℕ} {b : ℕ → ℝ} {B : ℕ → Set X}
    (hB_disj : Pairwise (Disjoint on B)) (hB_mem : ∀ k, B k ∈ R ∧ μ (B k) < ⊤)
    (hf_rep : (f : X → ℝ) = ∑ k ∈ Finset.range l, b k • (B k).indicator (1 : X → ℝ)) :
    ringSimpleIntegralFun hR hμ f = ∑ k ∈ Finset.range l, b k * (μ (B k)).toReal := by
  dsimp only [ringSimpleIntegralFun]
  generalize_proofs rep
  obtain ⟨hrep_disj, hrep_mem, hrep_eq⟩ := rep.choose_spec.choose_spec.choose_spec
  exact sum_disjoint_rep_eq_of_eq hR hμ hrep_disj hrep_mem hB_disj hB_mem
    (hrep_eq.symm.trans hf_rep)

private theorem ringSimpleIntegralFun_add_smul_indicator (hR : IsSetRing R)
    (hμ : IsPreMeasure R μ) (f : ringSimpleSpan R μ) (c : ℝ) {S : Set X} (hS : S ∈ R)
    (hSfin : μ S < ⊤) :
    ringSimpleIntegralFun hR hμ
        (f + ⟨c • S.indicator 1, smul_indicator_mem_ringSimpleSpan c hS hSfin⟩) =
      ringSimpleIntegralFun hR hμ f + c * (μ S).toReal := by
  obtain ⟨l, b, B, hB_disj, hB_mem, hf_rep⟩ :=
    exists_disjoint_rep_of_mem_ringSimpleSpan hR hμ f.2
  obtain ⟨l', b', B', hB'_disj, hB'_mem, hsum_eq, hint_eq⟩ :=
    add_indicator_disjoint_rep hR hμ hB_disj hB_mem c hS hSfin
  have hrep_add : ((f + ⟨c • S.indicator 1,
        smul_indicator_mem_ringSimpleSpan c hS hSfin⟩ : ringSimpleSpan R μ) : X → ℝ) =
      ∑ k ∈ Finset.range l', b' k • (B' k).indicator (1 : X → ℝ) := by
    change (f : X → ℝ) + c • S.indicator (1 : X → ℝ) = _
    rw [hf_rep, hsum_eq]
  rw [ringSimpleIntegralFun_eq_of_disjoint_rep hR hμ hB'_disj hB'_mem hrep_add, hint_eq,
    ringSimpleIntegralFun_eq_of_disjoint_rep hR hμ hB_disj hB_mem hf_rep]

private theorem ringSimpleIntegralFun_add (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    (f g : ringSimpleSpan R μ) :
    ringSimpleIntegralFun hR hμ (f + g) =
      ringSimpleIntegralFun hR hμ f + ringSimpleIntegralFun hR hμ g := by
  obtain ⟨l, b, B, hB_disj, hB_mem, hg_rep⟩ :=
    exists_disjoint_rep_of_mem_ringSimpleSpan hR hμ g.2
  have hstep : ∀ m : ℕ, ringSimpleIntegralFun hR hμ
      (f + ⟨∑ k ∈ Finset.range m, b k • (B k).indicator 1,
        sum_smul_indicator_mem_ringSimpleSpan (Finset.range m) b B fun k _ ↦ hB_mem k⟩) =
      ringSimpleIntegralFun hR hμ f + ∑ k ∈ Finset.range m, b k * (μ (B k)).toReal := by
    intro m; induction m with
    | zero =>
      rw [show (⟨∑ k ∈ Finset.range 0, b k • (B k).indicator (1 : X → ℝ),
            sum_smul_indicator_mem_ringSimpleSpan (Finset.range 0) b B fun k _ ↦ hB_mem k⟩ :
          ringSimpleSpan R μ) = 0 from Subtype.ext (by simp), add_zero]
      simp
    | succ m ih =>
      have hm_mem : (∑ k ∈ Finset.range m, b k • (B k).indicator (1 : X → ℝ)) ∈
          ringSimpleSpan R μ :=
        sum_smul_indicator_mem_ringSimpleSpan (Finset.range m) b B fun k _ ↦ hB_mem k
      have hm1_mem : (∑ k ∈ Finset.range (m + 1), b k • (B k).indicator (1 : X → ℝ)) ∈
          ringSimpleSpan R μ :=
        sum_smul_indicator_mem_ringSimpleSpan (Finset.range (m + 1)) b B fun k _ ↦ hB_mem k
      have hsplit : f + ⟨∑ k ∈ Finset.range (m + 1), b k • (B k).indicator 1, hm1_mem⟩ =
          (f + ⟨∑ k ∈ Finset.range m, b k • (B k).indicator 1, hm_mem⟩) +
            ⟨b m • (B m).indicator 1,
              smul_indicator_mem_ringSimpleSpan (b m) (hB_mem m).1 (hB_mem m).2⟩ := by
        apply Subtype.ext; ext x
        change (f : X → ℝ) x + (∑ k ∈ Finset.range (m + 1), b k • (B k).indicator (1 : X → ℝ)) x =
          ((f : X → ℝ) x + (∑ k ∈ Finset.range m, b k • (B k).indicator (1 : X → ℝ)) x) +
            (b m • (B m).indicator (1 : X → ℝ)) x
        rw [Finset.sum_range_succ, Pi.add_apply, add_assoc]
      rw [hsplit, ringSimpleIntegralFun_add_smul_indicator hR hμ _ (b m) (hB_mem m).1 (hB_mem m).2,
        ih, Finset.sum_range_succ, add_assoc]
  have hsub : g = ⟨∑ k ∈ Finset.range l, b k • (B k).indicator 1,
      sum_smul_indicator_mem_ringSimpleSpan (Finset.range l) b B fun k _ ↦ hB_mem k⟩ :=
    Subtype.ext hg_rep
  conv_lhs => rw [hsub]
  rw [hstep l, ← ringSimpleIntegralFun_eq_of_disjoint_rep hR hμ hB_disj hB_mem hg_rep]

private theorem ringSimpleIntegralFun_smul (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    (c : ℝ) (f : ringSimpleSpan R μ) :
    ringSimpleIntegralFun hR hμ (c • f) = c * ringSimpleIntegralFun hR hμ f := by
  obtain ⟨l, b, B, hB_disj, hB_mem, hf_rep⟩ :=
    exists_disjoint_rep_of_mem_ringSimpleSpan hR hμ f.2
  have hcf_rep : ((c • f : ringSimpleSpan R μ) : X → ℝ) =
      ∑ k ∈ Finset.range l, (c * b k) • (B k).indicator (1 : X → ℝ) := by
    change c • (f : X → ℝ) = _
    rw [hf_rep, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
  rw [ringSimpleIntegralFun_eq_of_disjoint_rep hR hμ hB_disj hB_mem hcf_rep,
    ringSimpleIntegralFun_eq_of_disjoint_rep hR hμ hB_disj hB_mem hf_rep, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The canonical linear functional `I : ringSimpleSpan R μ →ₗ[ℝ] ℝ` sending `χ_E` to `(μ E).toReal`
and `∑ c_i χ_{E_i}` to `∑ c_i (μ E_i).toReal`, constructed elementarily from disjoint finite-measure
indicator representations. -/
def ringSimpleIntegral (hR : IsSetRing R) (hμ : IsPreMeasure R μ) :
    ringSimpleSpan R μ →ₗ[ℝ] ℝ where
  toFun := ringSimpleIntegralFun hR hμ
  map_add' := ringSimpleIntegralFun_add hR hμ
  map_smul' c f := by simpa [RingHom.id_apply] using ringSimpleIntegralFun_smul hR hμ c f

@[simp] theorem ringSimpleIntegral_indicator (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    {E : Set X} (hE : E ∈ R) (hfin : μ E < ⊤) :
    ringSimpleIntegral hR hμ ⟨E.indicator 1, indicator_mem_ringSimpleSpan hE hfin⟩ =
      (μ E).toReal := by
  change ringSimpleIntegralFun hR hμ ⟨E.indicator 1, indicator_mem_ringSimpleSpan hE hfin⟩ =
    (μ E).toReal
  let B : ℕ → Set X := fun k ↦ if k = 0 then E else ∅
  have hB_disj : Pairwise (Disjoint on B) := fun i j hij ↦ by
    rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
    · exact absurd rfl hij
    · simp [Function.onFun, B, hj]
    · simp [Function.onFun, B, hi]
    · simp [Function.onFun, B, hi]
  have hB_mem : ∀ k, B k ∈ R ∧ μ (B k) < ⊤ := fun k ↦ by
    by_cases hk : k = 0
    · simp [B, hk, hE, hfin]
    · simp [B, hk, hR.empty_mem, hμ.empty]
  have hrep : (E.indicator (1 : X → ℝ)) =
      ∑ k ∈ Finset.range 1, (fun _ ↦ (1 : ℝ)) k • (B k).indicator (1 : X → ℝ) := by
    simp [B]
  rw [ringSimpleIntegralFun_eq_of_disjoint_rep hR hμ hB_disj hB_mem hrep]
  simp [B]

theorem ringSimpleIntegral_smul_indicator (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    (c : ℝ) {E : Set X} (hE : E ∈ R) (hfin : μ E < ⊤) :
    ringSimpleIntegral hR hμ ⟨c • E.indicator 1, smul_indicator_mem_ringSimpleSpan c hE hfin⟩ =
      c * (μ E).toReal := by
  have hsub : (⟨c • E.indicator 1, smul_indicator_mem_ringSimpleSpan c hE hfin⟩ :
      ringSimpleSpan R μ) = c • ⟨E.indicator 1, indicator_mem_ringSimpleSpan hE hfin⟩ := rfl
  rw [hsub, LinearMap.map_smul, smul_eq_mul, ringSimpleIntegral_indicator hR hμ hE hfin]

/-- Evaluation of `ringSimpleIntegral` on any finite linear combination of indicators in `R` with
finite pre-measure (whether or not the sets are disjoint). -/
theorem ringSimpleIntegral_sum_indicator {ι : Type*} (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    (s : Finset ι) (c : ι → ℝ) (E : ι → Set X) (hE : ∀ i ∈ s, E i ∈ R ∧ μ (E i) < ⊤) :
    ringSimpleIntegral hR hμ
        ⟨∑ i ∈ s, c i • (E i).indicator 1, sum_smul_indicator_mem_ringSimpleSpan s c E hE⟩ =
      ∑ i ∈ s, c i * (μ (E i)).toReal := by
  have hsub : (⟨∑ i ∈ s, c i • (E i).indicator 1,
        sum_smul_indicator_mem_ringSimpleSpan s c E hE⟩ : ringSimpleSpan R μ) =
      ∑ i ∈ s.attach, c i.1 • ⟨(E i.1).indicator 1,
        indicator_mem_ringSimpleSpan (hE i.1 i.2).1 (hE i.1 i.2).2⟩ := by
    apply Subtype.ext; ext x; simpa [Finset.sum_apply, smul_eq_mul] using
      (Finset.sum_attach s fun i ↦ c i * (E i).indicator (1 : X → ℝ) x).symm
  rw [hsub, map_sum, Finset.sum_congr rfl fun i _ ↦ by
    rw [LinearMap.map_smul, smul_eq_mul,
      ringSimpleIntegral_indicator hR hμ (hE i.1 i.2).1 (hE i.1 i.2).2]]
  exact Finset.sum_attach s fun i ↦ c i * (μ (E i)).toReal

/-- Nonnegativity of `ringSimpleIntegral` on pointwise nonnegative functions. -/
theorem ringSimpleIntegral_nonneg (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    {f : ringSimpleSpan R μ} (hf : 0 ≤ (f : X → ℝ)) : 0 ≤ ringSimpleIntegral hR hμ f := by
  change 0 ≤ ringSimpleIntegralFun hR hμ f
  obtain ⟨l, b, B, hB_disj, hB_mem, hf_rep⟩ :=
    exists_disjoint_rep_of_mem_ringSimpleSpan hR hμ f.2
  rw [ringSimpleIntegralFun_eq_of_disjoint_rep hR hμ hB_disj hB_mem hf_rep]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  by_cases hne : (B k).Nonempty
  · obtain ⟨x, hxk⟩ := hne
    have hbk : 0 ≤ b k := by
      have hval : (f : X → ℝ) x = b k := by
        rw [hf_rep]; exact disjoint_sum_eval hB_disj (Finset.mem_range.mp hk) hxk
      exact hval ▸ hf x
    exact mul_nonneg hbk ENNReal.toReal_nonneg
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, hμ.empty, ENNReal.toReal_zero, mul_zero]

/-- Monotonicity of `ringSimpleIntegral` with respect to pointwise order. -/
theorem ringSimpleIntegral_mono (hR : IsSetRing R) (hμ : IsPreMeasure R μ)
    {f g : ringSimpleSpan R μ} (hfg : (f : X → ℝ) ≤ g) :
    ringSimpleIntegral hR hμ f ≤ ringSimpleIntegral hR hμ g := by
  linarith [map_sub (ringSimpleIntegral hR hμ) g f,
    ringSimpleIntegral_nonneg hR hμ (f := g - f) fun x ↦ sub_nonneg.mpr (hfg x)]

end SimpleFunctions
end Papers.arxiv_2211_14964
