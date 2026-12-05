module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Flint, Nick Golding, Peter Vesk, Yan
   Wang, Aihua Xia, "The saturated pairwise interaction Gibbs point process as a joint species
   distribution model", arXiv:2205.03967 (v1), https://arxiv.org/abs/2205.03967, DOI:
   https://doi.org/10.1111/rssc.12596. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2205_03967.ConditionalFactorization
public import Papers.arxiv_2205_03967.PointProcessMeasures

/-!
# Species Coordinate Splits and Conditional Factor Measurability (`arXiv:2205.03967v1`, Supp. §2)

Formalizes the measure-preserving single-species and two-species coordinate decompositions on
`Fin p → PointConfig (Plane × ℝ)`, finite-configuration set reconstructions (`speciesFinset`,
`otherFinset`, `restFinset`), almost-sure finiteness/positivity transport under `refOtherMeasure`,
and joint measurability of the Papangelou conditional intensity and two-species conditional log
weights supporting Propositions 1 and 2 of `supplementary_material.tex` §2.

## Main declarations

- `Papers.«arxiv-2205.03967».otherConfigs`, `joinConfigs`, `splitSpeciesEquiv`,
  `refOtherMeasure`, `measurePreserving_splitSpeciesEquiv`, `speciesFinset`, `otherFinset`,
  `jointFinset_joinConfigs`, `jointFinset_eq_union_otherFinset`: single-species coordinate split.
- `Papers.«arxiv-2205.03967».restConfigs`, `joinTwoConfigs`, `splitTwoSpeciesEquiv`,
  `refRestMeasure`, `measurePreserving_splitTwoSpeciesEquiv`, `restFinset`,
  `jointFinset_joinTwoConfigs`, `jointFinset_eq_union_twoSpecies`: two-species coordinate split.
- `Papers.«arxiv-2205.03967».ae_posMark_poissonConfigMeasure`,
  `ae_finite_otherConfigs_refOtherMeasure`, `ae_posMark_otherFinset_refOtherMeasure`:
  almost-sure finiteness and mark positivity on coordinate slices.
- `Papers.«arxiv-2205.03967».measurable_papangelou_otherFinset_unmarked`,
  `measurable_papangelou_otherFinset_marked`, `measurable_condWeightRest_unmarked`,
  `measurable_condWeightRest_marked`, `measurable_condWeightBranch_left_unmarked`,
  `measurable_condWeightBranch_right_unmarked`, `measurable_condWeightBranch_left_marked`,
  `measurable_condWeightBranch_right_marked`: joint measurability of the conditional factors.

## Source correspondence

- `supplementary_material.tex`:
  - §2 (lines 94–195): coordinate conditioning on $\xi_{-i_0}$ and $\xi_{-\{i_0, i_1\}}$.

-/

public section

namespace Papers.arxiv_2205_03967

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-! ### Single-species coordinate split -/

/-- Projection of a multi-species configuration `ω : Fin p → PointConfig (Plane × ℝ)` onto all
species other than `i₀`. -/
def otherConfigs {p : ℕ} (i₀ : Fin p) (ω : Fin p → PointConfig (Plane × ℝ)) :
    {j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ) :=
  fun j ↦ ω j.1

theorem measurable_otherConfigs {p : ℕ} (i₀ : Fin p) :
    Measurable (otherConfigs i₀) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1

/-- Inverse of `ω ↦ (otherConfigs i₀ ω, ω i₀)`: reassemble species `i₀` and all other species. -/
def joinConfigs {p : ℕ} (i₀ : Fin p)
    (ωm : {j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ))
    (ω₀ : PointConfig (Plane × ℝ)) : Fin p → PointConfig (Plane × ℝ) :=
  fun j ↦ if h : j = i₀ then ω₀ else ωm ⟨j, h⟩

theorem measurable_joinConfigs {p : ℕ} (i₀ : Fin p) :
    Measurable fun q : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) ×
        PointConfig (Plane × ℝ) ↦ joinConfigs i₀ q.1 q.2 := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  dsimp only [joinConfigs]
  split_ifs
  · exact measurable_snd
  · exact (measurable_pi_apply _).comp measurable_fst

/-- Measurable equivalence splitting species `i₀` from `otherConfigs i₀`. -/
def splitSpeciesEquiv {p : ℕ} (i₀ : Fin p) :
    (Fin p → PointConfig (Plane × ℝ)) ≃ᵐ
      ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) × PointConfig (Plane × ℝ) where
  toFun ω := (otherConfigs i₀ ω, ω i₀)
  invFun q := joinConfigs i₀ q.1 q.2
  left_inv ω := funext fun j ↦ by
    dsimp only [joinConfigs, otherConfigs]
    split_ifs with h
    · exact congrArg ω h.symm
    · rfl
  right_inv q := Prod.ext
    (funext fun j ↦ by
      dsimp only [otherConfigs, joinConfigs]
      rw [dite_eq_right_of_eq_false (eq_false j.2)])
    (by
      dsimp only [joinConfigs]
      rw [dite_eq_left_of_eq_true (eq_true rfl)])
  measurable_toFun := (measurable_otherConfigs i₀).prodMk (measurable_pi_apply i₀)
  measurable_invFun := measurable_joinConfigs i₀

/-- Product unit-rate Poisson reference measure over species `{j : Fin p // j ≠ i₀}`. -/
noncomputable def refOtherMeasure {p : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, SigmaFinite (Λ i)] (i₀ : Fin p) :
    Measure ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) :=
  Measure.pi fun j ↦ poissonConfigMeasure 1 (Λ j.1)

instance instIsProbabilityMeasureRefOtherMeasure {p : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, SigmaFinite (Λ i)] (i₀ : Fin p) :
    IsProbabilityMeasure (refOtherMeasure Λ i₀) := by
  unfold refOtherMeasure
  infer_instance

theorem splitSpeciesEquiv_apply {p : ℕ} (i₀ : Fin p) (ω : Fin p → PointConfig (Plane × ℝ)) :
    splitSpeciesEquiv i₀ ω = (otherConfigs i₀ ω, ω i₀) := by rfl

theorem splitSpeciesEquiv_symm_apply {p : ℕ} (i₀ : Fin p)
    (q : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) × PointConfig (Plane × ℝ)) :
    (splitSpeciesEquiv i₀).symm q = joinConfigs i₀ q.1 q.2 := by rfl

theorem measurePreserving_splitSpeciesEquiv {p : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, SigmaFinite (Λ i)] (i₀ : Fin p) :
    MeasurePreserving (splitSpeciesEquiv i₀) (refMeasure Λ)
      ((refOtherMeasure Λ i₀).prod (poissonConfigMeasure 1 (Λ i₀))) := by
  classical
  refine MeasurePreserving.symm (splitSpeciesEquiv i₀).symm ?_
  refine ⟨(splitSpeciesEquiv i₀).symm.measurable, ?_⟩
  symm
  rw [refMeasure_def]
  refine Measure.pi_eq fun s _ ↦ ?_
  have hpre : (splitSpeciesEquiv i₀).symm ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun j : {j : Fin p // j ≠ i₀} ↦ s j.1) ×ˢ s i₀ := by
    ext ⟨ωm, ω₀⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      splitSpeciesEquiv_symm_apply]
    constructor
    · intro h
      refine ⟨fun j ↦ ?_, ?_⟩
      · have hj := h j.1
        dsimp only [joinConfigs] at hj
        rwa [dite_eq_right_of_eq_false (eq_false j.2)] at hj
      · have hi := h i₀
        dsimp only [joinConfigs] at hi
        rwa [dite_eq_left_of_eq_true (eq_true rfl)] at hi
    · rintro ⟨hωm, hω₀⟩ j
      dsimp only [joinConfigs]
      split_ifs with h
      · exact h ▸ hω₀
      · exact hωm ⟨j, h⟩
  rw [(splitSpeciesEquiv i₀).symm.map_apply, hpre, Measure.prod_prod, refOtherMeasure,
    Measure.pi_pi]
  have hprod : (∏ j : {j : Fin p // j ≠ i₀}, poissonConfigMeasure 1 (Λ j.1) (s j.1)) =
      ∏ j ∈ Finset.univ.erase i₀, poissonConfigMeasure 1 (Λ j) (s j) :=
    (Finset.prod_subtype (Finset.univ.erase i₀) (fun j ↦ by simp)
      (fun j ↦ poissonConfigMeasure 1 (Λ j) (s j))).symm
  calc (∏ j : {j : Fin p // j ≠ i₀}, poissonConfigMeasure 1 (Λ j.1) (s j.1)) *
        poissonConfigMeasure 1 (Λ i₀) (s i₀)
      = (∏ j ∈ Finset.univ.erase i₀, poissonConfigMeasure 1 (Λ j) (s j)) *
          poissonConfigMeasure 1 (Λ i₀) (s i₀) := by rw [hprod]
    _ = ∏ j : Fin p, poissonConfigMeasure 1 (Λ j) (s j) := by
        rw [mul_comm, Finset.mul_prod_erase Finset.univ
          (fun j ↦ poissonConfigMeasure 1 (Λ j) (s j)) (mem_univ i₀)]

/-- Finite configuration of individuals of a single species `j` decoded from
`PointConfig (Plane × ℝ)`. -/
noncomputable def speciesFinset {p : ℕ} (j : Fin p) (ωj : PointConfig (Plane × ℝ)) :
    Finset (Individual p) :=
  (configFinset ωj).image (fun x ↦ (x.1, j, x.2))

theorem speciesFinset_def {p : ℕ} (j : Fin p) (ωj : PointConfig (Plane × ℝ)) :
    speciesFinset j ωj = (configFinset ωj).image (fun x ↦ (x.1, j, x.2)) := by rfl

theorem mem_speciesFinset {p : ℕ} {j : Fin p} {ωj : PointConfig (Plane × ℝ)}
    {z : Individual p} :
    z ∈ speciesFinset j ωj → indSpecies z = j := by
  classical
  intro hz
  rw [speciesFinset, mem_image] at hz
  rcases hz with ⟨⟨x, m⟩, _, rfl⟩
  exact indSpecies_mk x j m

/-- Finite configuration of individuals outside species `i₀` decoded from `otherConfigs i₀ ω`. -/
noncomputable def otherFinset {p : ℕ} (i₀ : Fin p)
    (ωm : {j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) : Finset (Individual p) :=
  by
    classical
    exact Finset.univ.biUnion fun j ↦ (configFinset (ωm j)).image (fun x ↦ (x.1, j.1, x.2))

theorem mem_otherFinset {p : ℕ} {i₀ : Fin p}
    {ωm : {j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)} {z : Individual p} :
    z ∈ otherFinset i₀ ωm → indSpecies z ≠ i₀ := by
  classical
  intro hz
  rw [otherFinset, mem_biUnion] at hz
  rcases hz with ⟨j, _, hz⟩
  rw [mem_image] at hz
  rcases hz with ⟨⟨x, m⟩, _, rfl⟩
  rw [indSpecies_mk]
  exact j.2

theorem jointFinset_joinConfigs {p : ℕ} (i₀ : Fin p)
    (ωm : {j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ))
    (ω₀ : PointConfig (Plane × ℝ)) :
    jointFinset (joinConfigs i₀ ωm ω₀) = speciesFinset i₀ ω₀ ∪ otherFinset i₀ ωm := by
  classical
  ext z
  rw [mem_jointFinset_iff, mem_union, speciesFinset, otherFinset, mem_image, mem_biUnion]
  constructor
  · intro hz
    by_cases hsp : z.2.1 = i₀
    · left
      refine ⟨(z.1, z.2.2), ?_, ?_⟩
      · simpa [joinConfigs, hsp] using hz
      · cases z with | mk x p => cases p with | mk j m => dsimp at hsp; subst hsp; rfl
    · right
      refine ⟨⟨z.2.1, hsp⟩, mem_univ _, mem_image.mpr ⟨(z.1, z.2.2), ?_, ?_⟩⟩
      · simpa [joinConfigs, hsp] using hz
      · rfl
  · rintro (⟨⟨x, m⟩, hx, rfl⟩ | ⟨j, _, hj⟩)
    · simpa [joinConfigs] using hx
    · rw [mem_image] at hj
      rcases hj with ⟨⟨x, m⟩, hx, rfl⟩
      simpa [joinConfigs, dite_eq_right_of_eq_false (eq_false j.2)] using hx

theorem jointFinset_eq_union_otherFinset {p : ℕ} (i₀ : Fin p)
    (ω : Fin p → PointConfig (Plane × ℝ)) :
    jointFinset ω = speciesFinset i₀ (ω i₀) ∪ otherFinset i₀ (otherConfigs i₀ ω) := by
  have heq : joinConfigs i₀ (otherConfigs i₀ ω) (ω i₀) = ω :=
    (splitSpeciesEquiv i₀).left_inv ω
  conv_lhs => rw [← heq, jointFinset_joinConfigs]

/-! ### Two-species coordinate split -/

/-- Projection of `ω : Fin p → PointConfig (Plane × ℝ)` onto species outside `{i₀, i₁}`. -/
def restConfigs {p : ℕ} (i₀ i₁ : Fin p) (ω : Fin p → PointConfig (Plane × ℝ)) :
    {j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ) :=
  fun j ↦ ω j.1

theorem measurable_restConfigs {p : ℕ} (i₀ i₁ : Fin p) :
    Measurable (restConfigs i₀ i₁) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1

/-- Inverse of `ω ↦ (restConfigs i₀ i₁ ω, ω i₀, ω i₁)`. -/
def joinTwoConfigs {p : ℕ} (i₀ i₁ : Fin p)
    (ω_rest : {j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ))
    (ω₀ ω₁ : PointConfig (Plane × ℝ)) : Fin p → PointConfig (Plane × ℝ) :=
  fun j ↦ if h0 : j = i₀ then ω₀ else if h1 : j = i₁ then ω₁ else ω_rest ⟨j, h0, h1⟩

theorem measurable_joinTwoConfigs {p : ℕ} (i₀ i₁ : Fin p) :
    Measurable fun q : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) ×
        PointConfig (Plane × ℝ) × PointConfig (Plane × ℝ) ↦
      joinTwoConfigs i₀ i₁ q.1 q.2.1 q.2.2 := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  dsimp only [joinTwoConfigs]
  split_ifs
  · exact measurable_fst.comp measurable_snd
  · exact measurable_snd.comp measurable_snd
  · exact (measurable_pi_apply _).comp measurable_fst

/-- Measurable equivalence splitting `(i₀, i₁)` from `restConfigs i₀ i₁` for `i₀ ≠ i₁`. -/
def splitTwoSpeciesEquiv {p : ℕ} {i₀ i₁ : Fin p} (hi : i₀ ≠ i₁) :
    (Fin p → PointConfig (Plane × ℝ)) ≃ᵐ
      ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) ×
        PointConfig (Plane × ℝ) × PointConfig (Plane × ℝ) where
  toFun ω := (restConfigs i₀ i₁ ω, ω i₀, ω i₁)
  invFun q := joinTwoConfigs i₀ i₁ q.1 q.2.1 q.2.2
  left_inv ω := funext fun j ↦ by
    dsimp only [joinTwoConfigs, restConfigs]
    split_ifs with h0 h1
    · exact congrArg ω h0.symm
    · exact congrArg ω h1.symm
    · rfl
  right_inv q := Prod.ext
    (funext fun j ↦ by
      dsimp only [restConfigs, joinTwoConfigs]
      rw [dite_eq_right_of_eq_false (eq_false j.2.1),
        dite_eq_right_of_eq_false (eq_false j.2.2)])
    (Prod.ext
      (by
        dsimp only [joinTwoConfigs]
        rw [dite_eq_left_of_eq_true (eq_true rfl)])
      (by
        dsimp only [joinTwoConfigs]
        rw [dite_eq_right_of_eq_false (eq_false hi.symm),
          dite_eq_left_of_eq_true (eq_true rfl)]))
  measurable_toFun :=
    (measurable_restConfigs i₀ i₁).prodMk
      ((measurable_pi_apply i₀).prodMk (measurable_pi_apply i₁))
  measurable_invFun := measurable_joinTwoConfigs i₀ i₁

/-- Product unit-rate Poisson reference measure over species `{j : Fin p // j ≠ i₀ ∧ j ≠ i₁}`. -/
noncomputable def refRestMeasure {p : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, SigmaFinite (Λ i)] (i₀ i₁ : Fin p) :
    Measure ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) :=
  Measure.pi fun j ↦ poissonConfigMeasure 1 (Λ j.1)

instance instIsProbabilityMeasureRefRestMeasure {p : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, SigmaFinite (Λ i)] (i₀ i₁ : Fin p) :
    IsProbabilityMeasure (refRestMeasure Λ i₀ i₁) := by
  unfold refRestMeasure
  infer_instance

theorem splitTwoSpeciesEquiv_apply {p : ℕ} {i₀ i₁ : Fin p} (hi : i₀ ≠ i₁)
    (ω : Fin p → PointConfig (Plane × ℝ)) :
    splitTwoSpeciesEquiv hi ω = (restConfigs i₀ i₁ ω, ω i₀, ω i₁) := by rfl

theorem splitTwoSpeciesEquiv_symm_apply {p : ℕ} {i₀ i₁ : Fin p} (hi : i₀ ≠ i₁)
    (q : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) ×
      PointConfig (Plane × ℝ) × PointConfig (Plane × ℝ)) :
    (splitTwoSpeciesEquiv hi).symm q = joinTwoConfigs i₀ i₁ q.1 q.2.1 q.2.2 := by rfl

theorem measurePreserving_splitTwoSpeciesEquiv {p : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, SigmaFinite (Λ i)] {i₀ i₁ : Fin p} (hi : i₀ ≠ i₁) :
    MeasurePreserving (splitTwoSpeciesEquiv hi) (refMeasure Λ)
      ((refRestMeasure Λ i₀ i₁).prod
        ((poissonConfigMeasure 1 (Λ i₀)).prod (poissonConfigMeasure 1 (Λ i₁)))) := by
  classical
  refine MeasurePreserving.symm (splitTwoSpeciesEquiv hi).symm ?_
  refine ⟨(splitTwoSpeciesEquiv hi).symm.measurable, ?_⟩
  symm
  rw [refMeasure_def]
  refine Measure.pi_eq fun s _ ↦ ?_
  have hpre : (splitTwoSpeciesEquiv hi).symm ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun j : {j : Fin p // j ≠ i₀ ∧ j ≠ i₁} ↦ s j.1) ×ˢ (s i₀ ×ˢ s i₁) := by
    ext ⟨ω_rest, ω₀, ω₁⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      splitTwoSpeciesEquiv_symm_apply hi]
    constructor
    · intro h
      refine ⟨fun j ↦ ?_, ?_, ?_⟩
      · have hj := h j.1
        dsimp only [joinTwoConfigs] at hj
        rwa [dite_eq_right_of_eq_false (eq_false j.2.1),
          dite_eq_right_of_eq_false (eq_false j.2.2)] at hj
      · have h0 := h i₀
        dsimp only [joinTwoConfigs] at h0
        rwa [dite_eq_left_of_eq_true (eq_true rfl)] at h0
      · have h1 := h i₁
        dsimp only [joinTwoConfigs] at h1
        rwa [dite_eq_right_of_eq_false (eq_false hi.symm),
          dite_eq_left_of_eq_true (eq_true rfl)] at h1
    · rintro ⟨hωr, hω₀, hω₁⟩ j
      dsimp only [joinTwoConfigs]
      split_ifs with h0 h1
      · exact h0 ▸ hω₀
      · exact h1 ▸ hω₁
      · exact hωr ⟨j, h0, h1⟩
  rw [(splitTwoSpeciesEquiv hi).symm.map_apply, hpre, Measure.prod_prod, Measure.prod_prod,
    refRestMeasure, Measure.pi_pi]
  let S : Finset (Fin p) := (Finset.univ.erase i₀).erase i₁
  have hsub : ∀ j : Fin p, j ∈ S ↔ j ≠ i₀ ∧ j ≠ i₁ := fun j ↦ by
    simp only [S, mem_erase, mem_univ, and_true]
    exact and_comm
  have hprod :
      (∏ j : {j : Fin p // j ≠ i₀ ∧ j ≠ i₁}, poissonConfigMeasure 1 (Λ j.1) (s j.1)) =
        ∏ j ∈ S, poissonConfigMeasure 1 (Λ j) (s j) :=
    (Finset.prod_subtype S hsub (fun j ↦ poissonConfigMeasure 1 (Λ j) (s j))).symm
  have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ := mem_erase.mpr ⟨hi.symm, mem_univ _⟩
  calc (∏ j : {j : Fin p // j ≠ i₀ ∧ j ≠ i₁}, poissonConfigMeasure 1 (Λ j.1) (s j.1)) *
        (poissonConfigMeasure 1 (Λ i₀) (s i₀) * poissonConfigMeasure 1 (Λ i₁) (s i₁))
      = ((∏ j ∈ S, poissonConfigMeasure 1 (Λ j) (s j)) *
          poissonConfigMeasure 1 (Λ i₁) (s i₁)) *
          poissonConfigMeasure 1 (Λ i₀) (s i₀) := by rw [hprod]; ring
    _ = (∏ j ∈ Finset.univ.erase i₀, poissonConfigMeasure 1 (Λ j) (s j)) *
          poissonConfigMeasure 1 (Λ i₀) (s i₀) := by
        dsimp only [S]
        rw [mul_comm (∏ j ∈ (Finset.univ.erase i₀).erase i₁, _),
          Finset.mul_prod_erase (Finset.univ.erase i₀)
            (fun j ↦ poissonConfigMeasure 1 (Λ j) (s j)) hi₁_mem]
    _ = ∏ j : Fin p, poissonConfigMeasure 1 (Λ j) (s j) := by
        rw [mul_comm, Finset.mul_prod_erase Finset.univ
          (fun j ↦ poissonConfigMeasure 1 (Λ j) (s j)) (mem_univ i₀)]

/-- Finite configuration of individuals outside `{i₀, i₁}` decoded from `restConfigs i₀ i₁ ω`. -/
noncomputable def restFinset {p : ℕ} (i₀ i₁ : Fin p)
    (ω_rest : {j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) :
    Finset (Individual p) :=
  by
    classical
    exact Finset.univ.biUnion fun j ↦ (configFinset (ω_rest j)).image (fun x ↦ (x.1, j.1, x.2))

theorem mem_restFinset {p : ℕ} {i₀ i₁ : Fin p}
    {ω_rest : {j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)} {z : Individual p} :
    z ∈ restFinset i₀ i₁ ω_rest → indSpecies z ≠ i₀ ∧ indSpecies z ≠ i₁ := by
  classical
  intro hz
  rw [restFinset, mem_biUnion] at hz
  rcases hz with ⟨j, _, hz⟩
  rw [mem_image] at hz
  rcases hz with ⟨⟨x, m⟩, _, rfl⟩
  rw [indSpecies_mk]
  exact j.2

theorem jointFinset_joinTwoConfigs {p : ℕ} {i₀ i₁ : Fin p} (hi : i₀ ≠ i₁)
    (ω_rest : {j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ))
    (ω₀ ω₁ : PointConfig (Plane × ℝ)) :
    jointFinset (joinTwoConfigs i₀ i₁ ω_rest ω₀ ω₁) =
      speciesFinset i₀ ω₀ ∪ speciesFinset i₁ ω₁ ∪ restFinset i₀ i₁ ω_rest := by
  classical
  ext z
  rw [mem_jointFinset_iff, mem_union, mem_union, speciesFinset, speciesFinset, restFinset,
    mem_image, mem_image, mem_biUnion]
  have hj1 : joinTwoConfigs i₀ i₁ ω_rest ω₀ ω₁ i₁ = ω₁ := by
    dsimp only [joinTwoConfigs]
    rw [dite_eq_right_of_eq_false (eq_false hi.symm), dite_eq_left_of_eq_true (eq_true rfl)]
  constructor
  · intro hz
    by_cases h0 : z.2.1 = i₀
    · left; left
      refine ⟨(z.1, z.2.2), ?_, ?_⟩
      · simpa [joinTwoConfigs, h0] using hz
      · cases z with | mk x q => cases q with | mk j m => dsimp at h0; subst h0; rfl
    · by_cases h1 : z.2.1 = i₁
      · left; right
        refine ⟨(z.1, z.2.2), ?_, ?_⟩
        · simpa [h1, hj1] using hz
        · cases z with | mk x q => cases q with | mk j m => dsimp at h1; subst h1; rfl
      · right
        refine ⟨⟨z.2.1, h0, h1⟩, mem_univ _, mem_image.mpr ⟨(z.1, z.2.2), ?_, rfl⟩⟩
        simpa [joinTwoConfigs, h0, h1] using hz
  · rintro ((⟨⟨x, m⟩, hx, rfl⟩ | ⟨⟨x, m⟩, hx, rfl⟩) | ⟨j, _, hj⟩)
    · simpa [joinTwoConfigs] using hx
    · simpa [hj1] using hx
    · rw [mem_image] at hj
      rcases hj with ⟨⟨x, m⟩, hx, rfl⟩
      simpa [joinTwoConfigs, dite_eq_right_of_eq_false (eq_false j.2.1),
        dite_eq_right_of_eq_false (eq_false j.2.2)] using hx

theorem jointFinset_eq_union_twoSpecies {p : ℕ} {i₀ i₁ : Fin p} (hi : i₀ ≠ i₁)
    (ω : Fin p → PointConfig (Plane × ℝ)) :
    jointFinset ω =
      speciesFinset i₀ (ω i₀) ∪ speciesFinset i₁ (ω i₁) ∪
        restFinset i₀ i₁ (restConfigs i₀ i₁ ω) := by
  have heq : joinTwoConfigs i₀ i₁ (restConfigs i₀ i₁ ω) (ω i₀) (ω i₁) = ω :=
    (splitTwoSpeciesEquiv hi).left_inv ω
  conv_lhs => rw [← heq, jointFinset_joinTwoConfigs hi]

/-! ### Almost-sure finiteness and mark positivity on coordinate slices -/

theorem ae_posMark_poissonConfigMeasure {Λ₀ : Measure (Plane × ℝ)} [IsFiniteMeasure Λ₀]
    [NullSingletonClass Λ₀] (hΛ : ∀ᵐ x ∂Λ₀, 0 < x.2) :
    ∀ᵐ ω ∂(poissonConfigMeasure 1 Λ₀), ∀ x ∈ ω.pts, 0 < x.2 := by
  let B : Set (Plane × ℝ) := {x | ¬ (0 < x.2)}
  have hBm : MeasurableSet B := by
    rw [show B = {x : Plane × ℝ | x.2 ≤ 0} by ext x; simp [B]]
    exact measurableSet_le measurable_snd measurable_const
  have hB0 : Λ₀ B = 0 := ae_iff.mp hΛ
  have hvoid : poissonConfigMeasure 1 Λ₀ {ω : PointConfig (Plane × ℝ) | ω.pts ∩ B = ∅} = 1 := by
    rw [poissonConfigMeasure_inter_eq_empty 1 Λ₀ hBm, hB0, mul_zero, ENNReal.expNeg_zero,
      ENNReal.coe_one]
  have hm_empty : MeasurableSet {ω : PointConfig (Plane × ℝ) | ω.pts ∩ B = ∅} :=
    measurableSet_pts_inter_eq_empty hBm
  have hae : ∀ᵐ ω ∂(poissonConfigMeasure 1 Λ₀), ω.pts ∩ B = ∅ := by
    rw [ae_iff, show {a : PointConfig (Plane × ℝ) | ¬ a.pts ∩ B = ∅} =
      {ω : PointConfig (Plane × ℝ) | ω.pts ∩ B = ∅}ᶜ from rfl,
      prob_compl_eq_zero_iff hm_empty]
    exact hvoid
  filter_upwards [hae] with ω hω x hx
  by_contra hnot
  exact Set.eq_empty_iff_forall_notMem.mp hω x ⟨hx, hnot⟩

theorem ae_finite_otherConfigs_refOtherMeasure {p : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, IsFiniteMeasure (Λ i)] (i₀ : Fin p) :
    ∀ᵐ ωm ∂(refOtherMeasure Λ i₀), ∀ j : {j : Fin p // j ≠ i₀}, (ωm j).pts.Finite := by
  rw [refOtherMeasure, ae_all_iff]
  intro j
  exact (measurePreserving_eval (fun k : {j : Fin p // j ≠ i₀} ↦
    poissonConfigMeasure 1 (Λ k.1)) j).quasiMeasurePreserving.ae
    (ae_finite_pts_poissonConfigMeasure (Λ j.1))

theorem ae_posMark_otherFinset_refOtherMeasure {p : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, IsFiniteMeasure (Λ i)] [∀ i, NullSingletonClass (Λ i)]
    (hΛ : ∀ i, ∀ᵐ x ∂(Λ i), 0 < x.2) (i₀ : Fin p) :
    ∀ᵐ ωm ∂(refOtherMeasure Λ i₀), ∀ w ∈ otherFinset i₀ ωm, 0 < indMark w := by
  classical
  have hae : ∀ᵐ ωm ∂(refOtherMeasure Λ i₀),
      ∀ j : {j : Fin p // j ≠ i₀}, ∀ x ∈ (ωm j).pts, 0 < x.2 := by
    rw [refOtherMeasure, ae_all_iff]
    intro j
    exact (measurePreserving_eval (fun k : {j : Fin p // j ≠ i₀} ↦
      poissonConfigMeasure 1 (Λ k.1)) j).quasiMeasurePreserving.ae
      (ae_posMark_poissonConfigMeasure (hΛ j.1))
  filter_upwards [ae_finite_otherConfigs_refOtherMeasure Λ i₀, hae] with ωm hfin hpos w hw
  rw [otherFinset, mem_biUnion] at hw
  rcases hw with ⟨j, _, hj⟩
  rw [mem_image] at hj
  rcases hj with ⟨⟨x, m⟩, hx, rfl⟩
  rw [configFinset_of_finite (hfin j), (hfin j).mem_toFinset] at hx
  rw [indMark_mk]
  exact hpos j (x, m) hx

/-! ### Joint measurability of conditional intensity and conditional weights -/

private theorem measurable_pointConfig_singleton {S : Type*} [Bornology S] [MeasurableSpace S] :
    Measurable (PointConfig.singleton : S → PointConfig S) := by
  classical
  rw [measurable_pointConfig_iff]
  intro Λ _ hΛm
  have heq : (fun x : S ↦ ((PointConfig.singleton x).pts ∩ Λ).ncard) =
      Λ.indicator (fun _ ↦ 1) := by
    ext x
    rw [PointConfig.pts_singleton, Set.indicator_apply]
    by_cases hx : x ∈ Λ <;> simp [hx]
  rw [heq]
  exact measurable_const.indicator hΛm

theorem configFinset_singleton {S : Type*} [Bornology S] (x : S) :
    configFinset (PointConfig.singleton x) = {x} := by
  classical
  have hfin : (PointConfig.singleton x).pts.Finite := by
    rw [PointConfig.pts_singleton]; exact Set.finite_singleton x
  rw [configFinset_of_finite hfin]
  ext y
  simp [PointConfig.pts_singleton]

theorem speciesFinset_empty {p : ℕ} (j : Fin p) :
    speciesFinset j (PointConfig.empty : PointConfig (Plane × ℝ)) = ∅ := by
  classical
  have hfin : (PointConfig.empty : PointConfig (Plane × ℝ)).pts.Finite := by
    rw [PointConfig.pts_empty]; exact Set.finite_empty
  have h0 : configFinset (PointConfig.empty : PointConfig (Plane × ℝ)) = ∅ := by
    rw [configFinset_of_finite hfin]
    ext y; simp [PointConfig.pts_empty]
  simp [speciesFinset, h0]

theorem measurable_papangelou_otherFinset_unmarked {p K : ℕ} (β₀ : Fin p → ℝ)
    {X : Fin K → Plane → ℝ} (hX : ∀ k, Measurable (X k)) (β : Fin p → Fin K → ℝ)
    {φ ψ : Fin p → Fin p → ℝ → ℝ} (hφ : ∀ i j, Measurable (φ i j))
    (hψ : ∀ i j, Measurable (ψ i j)) (N : ℕ∞) (α γ : Fin p → Fin p → ℝ)
    {C : ℝ} (_hC : C ≠ 0) (i₀ : Fin p) :
    Measurable fun q : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) × (Plane × ℝ) ↦
      papangelouIntensity β₀ X β (unmarkedU φ N) (unmarkedV ψ N) α γ C
        (q.2.1, i₀, q.2.2) (otherFinset i₀ q.1) := by
  classical
  have hm_den := measurable_jointModelDensity_unmarked β₀ hX β hφ hψ N α γ C
  have hm_num : Measurable fun q : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) ×
      (Plane × ℝ) ↦
      modelDensity β₀ X β (unmarkedU φ N) (unmarkedV ψ N) α γ C
        (insert (q.2.1, i₀, q.2.2) (otherFinset i₀ q.1)) := by
    have heq : (fun q : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) × (Plane × ℝ) ↦
        insert (q.2.1, i₀, q.2.2) (otherFinset i₀ q.1)) =
        fun q ↦ jointFinset (joinConfigs i₀ q.1 (PointConfig.singleton q.2)) := by
      ext1 q
      rw [jointFinset_joinConfigs, speciesFinset, configFinset_singleton, image_singleton,
        insert_eq, union_comm]
    simp_rw [congrFun heq]
    exact hm_den.comp ((measurable_joinConfigs i₀).comp
      (measurable_fst.prodMk (measurable_pointConfig_singleton.comp measurable_snd)))
  have hm_base : Measurable fun q : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) ×
      (Plane × ℝ) ↦
      modelDensity β₀ X β (unmarkedU φ N) (unmarkedV ψ N) α γ C (otherFinset i₀ q.1) := by
    have heq : (fun q : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) × (Plane × ℝ) ↦
        otherFinset i₀ q.1) =
        fun q ↦ jointFinset (joinConfigs i₀ q.1 PointConfig.empty) := by
      ext1 q
      rw [jointFinset_joinConfigs, speciesFinset_empty, empty_union]
    simp_rw [congrFun heq]
    exact hm_den.comp ((measurable_joinConfigs i₀).comp
      (measurable_fst.prodMk measurable_const))
  have hdiv : Measurable fun q : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) ×
      (Plane × ℝ) ↦
      modelDensity β₀ X β (unmarkedU φ N) (unmarkedV ψ N) α γ C
        (insert (q.2.1, i₀, q.2.2) (otherFinset i₀ q.1)) /
      modelDensity β₀ X β (unmarkedU φ N) (unmarkedV ψ N) α γ C (otherFinset i₀ q.1) :=
    hm_num.div hm_base
  simpa only [papangelouIntensity_def] using hdiv

theorem measurable_papangelou_otherFinset_marked {p K : ℕ} (β₀ : Fin p → ℝ)
    {X : Fin K → Plane → ℝ} (hX : ∀ k, Measurable (X k)) (β : Fin p → Fin K → ℝ)
    {φ ψ : Fin p → Fin p → ℝ → ℝ} (hφ : ∀ i j, Measurable (φ i j))
    (hψ : ∀ i j, Measurable (ψ i j)) (N : ℕ∞) (α γ : Fin p → Fin p → ℝ)
    {C : ℝ} (_hC : C ≠ 0) (i₀ : Fin p) :
    Measurable fun q : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) × (Plane × ℝ) ↦
      papangelouIntensity β₀ X β (markedU φ N) (markedV ψ N) α γ C
        (q.2.1, i₀, q.2.2) (otherFinset i₀ q.1) := by
  classical
  have hm_den := measurable_jointModelDensity_marked β₀ hX β hφ hψ N α γ C
  have hm_num : Measurable fun q : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) ×
      (Plane × ℝ) ↦
      modelDensity β₀ X β (markedU φ N) (markedV ψ N) α γ C
        (insert (q.2.1, i₀, q.2.2) (otherFinset i₀ q.1)) := by
    have heq : (fun q : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) × (Plane × ℝ) ↦
        insert (q.2.1, i₀, q.2.2) (otherFinset i₀ q.1)) =
        fun q ↦ jointFinset (joinConfigs i₀ q.1 (PointConfig.singleton q.2)) := by
      ext1 q
      rw [jointFinset_joinConfigs, speciesFinset, configFinset_singleton, image_singleton,
        insert_eq, union_comm]
    simp_rw [congrFun heq]
    exact hm_den.comp ((measurable_joinConfigs i₀).comp
      (measurable_fst.prodMk (measurable_pointConfig_singleton.comp measurable_snd)))
  have hm_base : Measurable fun q : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) ×
      (Plane × ℝ) ↦
      modelDensity β₀ X β (markedU φ N) (markedV ψ N) α γ C (otherFinset i₀ q.1) := by
    have heq : (fun q : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) × (Plane × ℝ) ↦
        otherFinset i₀ q.1) =
        fun q ↦ jointFinset (joinConfigs i₀ q.1 PointConfig.empty) := by
      ext1 q
      rw [jointFinset_joinConfigs, speciesFinset_empty, empty_union]
    simp_rw [congrFun heq]
    exact hm_den.comp ((measurable_joinConfigs i₀).comp
      (measurable_fst.prodMk measurable_const))
  have hdiv : Measurable fun q : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) ×
      (Plane × ℝ) ↦
      modelDensity β₀ X β (markedU φ N) (markedV ψ N) α γ C
        (insert (q.2.1, i₀, q.2.2) (otherFinset i₀ q.1)) /
      modelDensity β₀ X β (markedU φ N) (markedV ψ N) α γ C (otherFinset i₀ q.1) :=
    hm_num.div hm_base
  simpa only [papangelouIntensity_def] using hdiv

private theorem condWeightBranch_empty_eq_zero {p K : ℕ} (β₀ : Fin p → ℝ)
    (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    {u v : Fin p → Individual p → Finset (Individual p) → ℝ}
    (hu0 : ∀ j z, u j z ∅ = 0) (hv0 : ∀ j z, v j z ∅ = 0)
    (α γ : Fin p → Fin p → ℝ) (j : Fin p) (ω_rest : Finset (Individual p)) :
    condWeightBranch β₀ X β u v α γ j ∅ ω_rest = 0 := by
  classical
  rw [condWeightBranch_def]
  simp [hu0, hv0]

private theorem measurable_condWeightRest_of {p K : ℕ} (β₀ : Fin p → ℝ)
    (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    {u v : Fin p → Individual p → Finset (Individual p) → ℝ}
    (hu0 : ∀ j z, u j z ∅ = 0) (hv0 : ∀ j z, v j z ∅ = 0)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {i₀ i₁ : Fin p} (hi : i₀ ≠ i₁) (hα₀₁ : α i₀ i₁ = 0) (hγ₀₁ : γ i₀ i₁ = 0)
    (hm : Measurable fun ω : Fin p → PointConfig (Plane × ℝ) ↦
      modelDensity β₀ X β u v α γ 1 (jointFinset ω)) :
    Measurable fun ω_rest : {j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ) ↦
      condWeightRest β₀ X β u v α γ i₀ i₁ (restFinset i₀ i₁ ω_rest) := by
  have heq : (fun ω_rest : {j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ) ↦
      condWeightRest β₀ X β u v α γ i₀ i₁ (restFinset i₀ i₁ ω_rest)) =
      fun ω_rest ↦ Real.log (modelDensity β₀ X β u v α γ 1
        (jointFinset (joinTwoConfigs i₀ i₁ ω_rest PointConfig.empty PointConfig.empty))) := by
    ext1 ω_rest
    rw [modelDensity_def, one_mul, Real.log_exp, jointFinset_joinTwoConfigs hi,
      speciesFinset_empty, speciesFinset_empty,
      modelLogWeight_conditional_twoSpecies_add_eq β₀ X β u v hα hγ hi hα₀₁ hγ₀₁
        (fun _ h ↦ False.elim (notMem_empty _ h)) (fun _ h ↦ False.elim (notMem_empty _ h))
        (fun _ hz ↦ mem_restFinset hz),
      condWeightBranch_empty_eq_zero _ _ _ hu0 hv0,
      condWeightBranch_empty_eq_zero _ _ _ hu0 hv0, add_zero, add_zero]
  rw [heq]
  exact Real.measurable_log.comp (hm.comp ((measurable_joinTwoConfigs i₀ i₁).comp
    (measurable_id.prodMk (measurable_const.prodMk measurable_const))))

theorem measurable_condWeightRest_unmarked {p K : ℕ} (β₀ : Fin p → ℝ) {X : Fin K → Plane → ℝ}
    (hX : ∀ k, Measurable (X k)) (β : Fin p → Fin K → ℝ) {φ ψ : Fin p → Fin p → ℝ → ℝ}
    (hφ : ∀ i j, Measurable (φ i j)) (hψ : ∀ i j, Measurable (ψ i j)) (N : ℕ∞)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {i₀ i₁ : Fin p} (hi : i₀ ≠ i₁) (hα₀₁ : α i₀ i₁ = 0) (hγ₀₁ : γ i₀ i₁ = 0) :
    Measurable fun ω_rest : {j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ) ↦
      condWeightRest β₀ X β (unmarkedU φ N) (unmarkedV ψ N) α γ i₀ i₁
        (restFinset i₀ i₁ ω_rest) :=
  measurable_condWeightRest_of β₀ X β (unmarkedU_empty φ N) (unmarkedV_empty ψ N)
    hα hγ hi hα₀₁ hγ₀₁ (measurable_jointModelDensity_unmarked β₀ hX β hφ hψ N α γ 1)

theorem measurable_condWeightRest_marked {p K : ℕ} (β₀ : Fin p → ℝ) {X : Fin K → Plane → ℝ}
    (hX : ∀ k, Measurable (X k)) (β : Fin p → Fin K → ℝ) {φ ψ : Fin p → Fin p → ℝ → ℝ}
    (hφ : ∀ i j, Measurable (φ i j)) (hψ : ∀ i j, Measurable (ψ i j)) (N : ℕ∞)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {i₀ i₁ : Fin p} (hi : i₀ ≠ i₁) (hα₀₁ : α i₀ i₁ = 0) (hγ₀₁ : γ i₀ i₁ = 0) :
    Measurable fun ω_rest : {j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ) ↦
      condWeightRest β₀ X β (markedU φ N) (markedV ψ N) α γ i₀ i₁
        (restFinset i₀ i₁ ω_rest) :=
  measurable_condWeightRest_of β₀ X β (markedU_empty φ N) (markedV_empty ψ N)
    hα hγ hi hα₀₁ hγ₀₁ (measurable_jointModelDensity_marked β₀ hX β hφ hψ N α γ 1)

private theorem measurable_condWeightBranch_of {p K : ℕ} (β₀ : Fin p → ℝ)
    (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    {u v : Fin p → Individual p → Finset (Individual p) → ℝ}
    (hu0 : ∀ j z, u j z ∅ = 0) (hv0 : ∀ j z, v j z ∅ = 0)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {i₀ i₁ : Fin p} (hi : i₀ ≠ i₁) (hα₀₁ : α i₀ i₁ = 0) (hγ₀₁ : γ i₀ i₁ = 0)
    (hm : Measurable fun ω : Fin p → PointConfig (Plane × ℝ) ↦
      modelDensity β₀ X β u v α γ 1 (jointFinset ω)) :
    Measurable (fun q : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) ×
        PointConfig (Plane × ℝ) ↦
      condWeightBranch β₀ X β u v α γ i₀ (speciesFinset i₀ q.2) (restFinset i₀ i₁ q.1)) ∧
    Measurable (fun q : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) ×
        PointConfig (Plane × ℝ) ↦
      condWeightBranch β₀ X β u v α γ i₁ (speciesFinset i₁ q.2) (restFinset i₀ i₁ q.1)) := by
  have hm_rest := measurable_condWeightRest_of β₀ X β hu0 hv0 hα hγ hi hα₀₁ hγ₀₁ hm
  refine ⟨?_, ?_⟩
  · have heq :
        (fun q : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) ×
            PointConfig (Plane × ℝ) ↦
          condWeightBranch β₀ X β u v α γ i₀ (speciesFinset i₀ q.2) (restFinset i₀ i₁ q.1)) =
        fun q ↦ Real.log (modelDensity β₀ X β u v α γ 1
          (jointFinset (joinTwoConfigs i₀ i₁ q.1 q.2 PointConfig.empty))) -
          condWeightRest β₀ X β u v α γ i₀ i₁ (restFinset i₀ i₁ q.1) := by
      ext1 q
      rw [modelDensity_def, one_mul, Real.log_exp, jointFinset_joinTwoConfigs hi,
        speciesFinset_empty,
        modelLogWeight_conditional_twoSpecies_add_eq β₀ X β u v hα hγ hi hα₀₁ hγ₀₁
          (fun _ hz ↦ mem_speciesFinset hz) (fun _ h ↦ False.elim (notMem_empty _ h))
          (fun _ hz ↦ mem_restFinset hz),
        condWeightBranch_empty_eq_zero _ _ _ hu0 hv0, add_zero]
      ring
    rw [heq]
    exact (Real.measurable_log.comp (hm.comp ((measurable_joinTwoConfigs i₀ i₁).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))))).sub
      (hm_rest.comp measurable_fst)
  · have heq :
        (fun q : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) ×
            PointConfig (Plane × ℝ) ↦
          condWeightBranch β₀ X β u v α γ i₁ (speciesFinset i₁ q.2) (restFinset i₀ i₁ q.1)) =
        fun q ↦ Real.log (modelDensity β₀ X β u v α γ 1
          (jointFinset (joinTwoConfigs i₀ i₁ q.1 PointConfig.empty q.2))) -
          condWeightRest β₀ X β u v α γ i₀ i₁ (restFinset i₀ i₁ q.1) := by
      ext1 q
      rw [modelDensity_def, one_mul, Real.log_exp, jointFinset_joinTwoConfigs hi,
        speciesFinset_empty,
        modelLogWeight_conditional_twoSpecies_add_eq β₀ X β u v hα hγ hi hα₀₁ hγ₀₁
          (fun _ h ↦ False.elim (notMem_empty _ h)) (fun _ hz ↦ mem_speciesFinset hz)
          (fun _ hz ↦ mem_restFinset hz),
        condWeightBranch_empty_eq_zero _ _ _ hu0 hv0, add_zero]
      ring
    rw [heq]
    exact (Real.measurable_log.comp (hm.comp ((measurable_joinTwoConfigs i₀ i₁).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))))).sub
      (hm_rest.comp measurable_fst)

theorem measurable_condWeightBranch_left_unmarked {p K : ℕ} (β₀ : Fin p → ℝ)
    {X : Fin K → Plane → ℝ} (hX : ∀ k, Measurable (X k)) (β : Fin p → Fin K → ℝ)
    {φ ψ : Fin p → Fin p → ℝ → ℝ} (hφ : ∀ i j, Measurable (φ i j))
    (hψ : ∀ i j, Measurable (ψ i j)) (N : ℕ∞) {α γ : Fin p → Fin p → ℝ}
    (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ) {i₀ i₁ : Fin p} (hi : i₀ ≠ i₁)
    (hα₀₁ : α i₀ i₁ = 0) (hγ₀₁ : γ i₀ i₁ = 0) :
    Measurable fun q : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) ×
        PointConfig (Plane × ℝ) ↦
      condWeightBranch β₀ X β (unmarkedU φ N) (unmarkedV ψ N) α γ i₀
        (speciesFinset i₀ q.2) (restFinset i₀ i₁ q.1) :=
  (measurable_condWeightBranch_of β₀ X β (unmarkedU_empty φ N) (unmarkedV_empty ψ N)
    hα hγ hi hα₀₁ hγ₀₁ (measurable_jointModelDensity_unmarked β₀ hX β hφ hψ N α γ 1)).1

theorem measurable_condWeightBranch_right_unmarked {p K : ℕ} (β₀ : Fin p → ℝ)
    {X : Fin K → Plane → ℝ} (hX : ∀ k, Measurable (X k)) (β : Fin p → Fin K → ℝ)
    {φ ψ : Fin p → Fin p → ℝ → ℝ} (hφ : ∀ i j, Measurable (φ i j))
    (hψ : ∀ i j, Measurable (ψ i j)) (N : ℕ∞) {α γ : Fin p → Fin p → ℝ}
    (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ) {i₀ i₁ : Fin p} (hi : i₀ ≠ i₁)
    (hα₀₁ : α i₀ i₁ = 0) (hγ₀₁ : γ i₀ i₁ = 0) :
    Measurable fun q : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) ×
        PointConfig (Plane × ℝ) ↦
      condWeightBranch β₀ X β (unmarkedU φ N) (unmarkedV ψ N) α γ i₁
        (speciesFinset i₁ q.2) (restFinset i₀ i₁ q.1) :=
  (measurable_condWeightBranch_of β₀ X β (unmarkedU_empty φ N) (unmarkedV_empty ψ N)
    hα hγ hi hα₀₁ hγ₀₁ (measurable_jointModelDensity_unmarked β₀ hX β hφ hψ N α γ 1)).2

theorem measurable_condWeightBranch_left_marked {p K : ℕ} (β₀ : Fin p → ℝ)
    {X : Fin K → Plane → ℝ} (hX : ∀ k, Measurable (X k)) (β : Fin p → Fin K → ℝ)
    {φ ψ : Fin p → Fin p → ℝ → ℝ} (hφ : ∀ i j, Measurable (φ i j))
    (hψ : ∀ i j, Measurable (ψ i j)) (N : ℕ∞) {α γ : Fin p → Fin p → ℝ}
    (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ) {i₀ i₁ : Fin p} (hi : i₀ ≠ i₁)
    (hα₀₁ : α i₀ i₁ = 0) (hγ₀₁ : γ i₀ i₁ = 0) :
    Measurable fun q : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) ×
        PointConfig (Plane × ℝ) ↦
      condWeightBranch β₀ X β (markedU φ N) (markedV ψ N) α γ i₀
        (speciesFinset i₀ q.2) (restFinset i₀ i₁ q.1) :=
  (measurable_condWeightBranch_of β₀ X β (markedU_empty φ N) (markedV_empty ψ N)
    hα hγ hi hα₀₁ hγ₀₁ (measurable_jointModelDensity_marked β₀ hX β hφ hψ N α γ 1)).1

theorem measurable_condWeightBranch_right_marked {p K : ℕ} (β₀ : Fin p → ℝ)
    {X : Fin K → Plane → ℝ} (hX : ∀ k, Measurable (X k)) (β : Fin p → Fin K → ℝ)
    {φ ψ : Fin p → Fin p → ℝ → ℝ} (hφ : ∀ i j, Measurable (φ i j))
    (hψ : ∀ i j, Measurable (ψ i j)) (N : ℕ∞) {α γ : Fin p → Fin p → ℝ}
    (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ) {i₀ i₁ : Fin p} (hi : i₀ ≠ i₁)
    (hα₀₁ : α i₀ i₁ = 0) (hγ₀₁ : γ i₀ i₁ = 0) :
    Measurable fun q : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) ×
        PointConfig (Plane × ℝ) ↦
      condWeightBranch β₀ X β (markedU φ N) (markedV ψ N) α γ i₁
        (speciesFinset i₁ q.2) (restFinset i₀ i₁ q.1) :=
  (measurable_condWeightBranch_of β₀ X β (markedU_empty φ N) (markedV_empty ψ N)
    hα hγ hi hα₀₁ hγ₀₁ (measurable_jointModelDensity_marked β₀ hX β hφ hψ N α γ 1)).2

end Papers.arxiv_2205_03967
