module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Rey, "Greedy approximation
   algorithms for sparse collections", arXiv:2202.10267, https://arxiv.org/abs/2202.10267, DOI:
   https://doi.org/10.5565/publmat6812411. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.LorentzSpace
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Core Definitions for Sparse Collections and Carleson Constants

This module formalizes the foundational objects from Guillermo Rey,
*Greedy approximation algorithms for sparse collections* (`arXiv:2202.10267`):
the shadow `shadow` and height function `height` of a collection of measurable sets
(allowing repeated elements via an arbitrary index type `ι`), the average height `avgHeight`,
the Carleson constant `carlesonConst` / `carlesonConstFinset`, the fractional `η`-sparseness
predicate `IsSparse` / `IsSparseFinset` and sparse constant `sparseConst` / `sparseConstFinset`,
the collection maximal operator `collectionMaximal` / `collectionMaximalFinset` with its
restricted weak-type condition `HasMaximalRWT` / `HasMaximalRWTFinset` and optimal constant
`maximalRWTConst` / `maximalRWTConstFinset`, and the weak-`L¹` height ratio `weakL1HeightRatio`
expressed via `MeasureTheory.eLorentzNorm`.

## Main declarations

* `Papers.arxiv_2202_10267.shadow`, `Papers.arxiv_2202_10267.height`.
* `Papers.arxiv_2202_10267.avgHeight`, `Papers.arxiv_2202_10267.carlesonConst`,
  `Papers.arxiv_2202_10267.carlesonConstFinset`.
* `Papers.arxiv_2202_10267.IsSparse`, `Papers.arxiv_2202_10267.IsSparseFinset`,
  `Papers.arxiv_2202_10267.sparseConst`, `Papers.arxiv_2202_10267.sparseConstFinset`.
* `Papers.arxiv_2202_10267.collectionMaximal`,
  `Papers.arxiv_2202_10267.collectionMaximalFinset`,
  `Papers.arxiv_2202_10267.HasMaximalRWT`, `Papers.arxiv_2202_10267.HasMaximalRWTFinset`,
  `Papers.arxiv_2202_10267.maximalRWTConst`,
  `Papers.arxiv_2202_10267.maximalRWTConstFinset`.
* `Papers.arxiv_2202_10267.weakL1HeightRatio`.

## Source correspondence

Corresponds to `snippet.tex` (`arXiv:2202.10267`):

* Section 1, Eq. `\eqref{def:car}`:
  `shadow`, `carlesonConst`, `carlesonConstFinset`.
* Definition  (`\eqref{def:sparse:1}`, `\eqref{def:sparse:2}`):
  `IsSparse`, `IsSparseFinset`, `sparseConst`, `sparseConstFinset`, and the elementary bound
  `carlesonConst_le_inv_of_isSparse`.
* Eq. `\eqref{rwt}` and Section 3:
  `collectionMaximal`, `collectionMaximalFinset`, `HasMaximalRWT`, `HasMaximalRWTFinset`,
  `maximalRWTConst`, `maximalRWTConstFinset`.
* Section 2, height and average height:
  `height`, `avgHeight`.
* Eq. `\eqref{maximal:selection_lemma:wt}`, `\eqref{maximal:easy}`, `\eqref{maximal:gf}`:
  `weakL1HeightRatio`, `weakL1HeightRatio_le_avgHeight`.

## Formalization Notes

None for these definitions (the paper's convention `0 / 0 = 0` matches `ℝ≥0∞` division).
-/

public noncomputable section

namespace Papers.arxiv_2202_10267

open Filter MeasureTheory Set
open scoped ENNReal

section ShadowAndHeight

variable {α ι : Type*}

/-- The shadow `sh(ℱ) = ⋃ i ∈ F, R i` of a subcollection `F` of indexed sets `R : ι → Set α`. -/
def shadow (R : ι → Set α) (F : Set ι) : Set α :=
  ⋃ i ∈ F, R i

theorem shadow_def (R : ι → Set α) (F : Set ι) : shadow R F = ⋃ i ∈ F, R i := by rfl

@[simp, grind =]
theorem mem_shadow {R : ι → Set α} {F : Set ι} {x : α} :
    x ∈ shadow R F ↔ ∃ i ∈ F, x ∈ R i := by
  simp [shadow]

@[simp]
theorem shadow_empty (R : ι → Set α) : shadow R ∅ = ∅ := by
  simp [shadow]

@[simp]
theorem shadow_singleton (R : ι → Set α) (i : ι) : shadow R {i} = R i := by
  simp [shadow]

theorem shadow_mono {R : ι → Set α} {F₁ F₂ : Set ι} (h : F₁ ⊆ F₂) :
    shadow R F₁ ⊆ shadow R F₂ :=
  Set.biUnion_subset_biUnion_left h

theorem subset_shadow {R : ι → Set α} {F : Set ι} {i : ι} (hi : i ∈ F) :
    R i ⊆ shadow R F :=
  Set.subset_biUnion_of_mem hi

theorem shadow_union (R : ι → Set α) (F₁ F₂ : Set ι) :
    shadow R (F₁ ∪ F₂) = shadow R F₁ ∪ shadow R F₂ := by
  ext x
  simp only [mem_shadow, mem_union]
  exact ⟨fun ⟨i, hi, hx⟩ ↦ hi.elim (fun h ↦ Or.inl ⟨i, h, hx⟩) (fun h ↦ Or.inr ⟨i, h, hx⟩),
    fun h ↦ h.elim (fun ⟨i, hi, hx⟩ ↦ ⟨i, Or.inl hi, hx⟩) (fun ⟨i, hi, hx⟩ ↦ ⟨i, Or.inr hi, hx⟩)⟩

theorem measurableSet_shadow [MeasurableSpace α] {R : ι → Set α} {F : Set ι}
    (hF : F.Countable) (hR : ∀ i ∈ F, MeasurableSet (R i)) :
    MeasurableSet (shadow R F) :=
  MeasurableSet.biUnion hF hR

theorem measurableSet_shadow_finset [MeasurableSpace α] {R : ι → Set α} (F : Finset ι)
    (hR : ∀ i ∈ F, MeasurableSet (R i)) :
    MeasurableSet (shadow R (F : Set ι)) :=
  measurableSet_shadow F.countable_toSet hR

theorem measure_shadow_le_sum [MeasurableSpace α] (μ : Measure α) {R : ι → Set α}
    (F : Finset ι) :
    μ (shadow R (F : Set ι)) ≤ ∑ i ∈ F, μ (R i) := by
  simpa [shadow] using measure_biUnion_finset_le F R

theorem measure_shadow_lt_top [MeasurableSpace α] {μ : Measure α} {R : ι → Set α}
    {F : Finset ι} (hfin : ∀ i ∈ F, μ (R i) ≠ ⊤) :
    μ (shadow R (F : Set ι)) < ⊤ :=
  (measure_shadow_le_sum μ F).trans_lt (ENNReal.sum_lt_top.2 fun i hi ↦ (hfin i hi).lt_top)

/-- The height function `h_ℱ(x) = ∑ i ∈ F, 1_{R i}(x)` of a finite subcollection `F`. -/
def height (R : ι → Set α) (F : Finset ι) (x : α) : ℝ≥0∞ :=
  ∑ i ∈ F, (R i).indicator (1 : α → ℝ≥0∞) x

theorem height_def (R : ι → Set α) (F : Finset ι) :
    height R F = fun x ↦ ∑ i ∈ F, (R i).indicator (1 : α → ℝ≥0∞) x := by rfl

@[simp, grind =]
theorem height_apply (R : ι → Set α) (F : Finset ι) (x : α) :
    height R F x = ∑ i ∈ F, (R i).indicator (1 : α → ℝ≥0∞) x := by rfl

@[simp]
theorem height_empty_fun (R : ι → Set α) : height R ∅ = 0 := by
  ext x; simp [height]

theorem height_empty (R : ι → Set α) (x : α) : height R ∅ x = 0 := by
  simp [height]

theorem height_mono {R : ι → Set α} {F₁ F₂ : Finset ι} (h : F₁ ⊆ F₂) (x : α) :
    height R F₁ x ≤ height R F₂ x :=
  Finset.sum_le_sum_of_subset h

theorem height_insert [DecidableEq ι] (R : ι → Set α) {F : Finset ι} {i : ι} (hi : i ∉ F)
    (x : α) :
    height R (insert i F) x = (R i).indicator (1 : α → ℝ≥0∞) x + height R F x := by
  simp [height, Finset.sum_insert hi]

theorem height_eq_card_filter (R : ι → Set α) (F : Finset ι) (x : α)
    [DecidablePred fun i ↦ x ∈ R i] :
    height R F x = ((F.filter fun i ↦ x ∈ R i).card : ℝ≥0∞) := by
  have h1 : ∀ i, (R i).indicator (1 : α → ℝ≥0∞) x = if x ∈ R i then (1 : ℝ≥0∞) else 0 :=
    fun i ↦ by by_cases hx : x ∈ R i <;> simp [hx]
  simp only [height, h1, Finset.sum_boole]

theorem height_le_card (R : ι → Set α) (F : Finset ι) (x : α) :
    height R F x ≤ (F.card : ℝ≥0∞) := by
  classical
  rw [height_eq_card_filter]
  exact Nat.cast_le.2 (Finset.card_filter_le F _)

theorem height_ne_top (R : ι → Set α) (F : Finset ι) (x : α) : height R F x ≠ ⊤ :=
  (lt_of_le_of_lt (height_le_card R F x) (ENNReal.natCast_lt_top F.card)).ne

theorem one_le_height_iff {R : ι → Set α} {F : Finset ι} {x : α} :
    1 ≤ height R F x ↔ x ∈ shadow R (F : Set ι) := by
  classical
  rw [height_eq_card_filter, Nat.one_le_cast, Nat.succ_le_iff, Finset.card_pos, Finset.Nonempty]
  simp [mem_shadow]

theorem height_pos_iff {R : ι → Set α} {F : Finset ι} {x : α} :
    0 < height R F x ↔ x ∈ shadow R (F : Set ι) := by
  classical
  rw [height_eq_card_filter, Nat.cast_pos, Finset.card_pos, Finset.Nonempty]
  simp [mem_shadow]

theorem height_eq_zero_iff {R : ι → Set α} {F : Finset ι} {x : α} :
    height R F x = 0 ↔ x ∉ shadow R (F : Set ι) := by
  rw [← not_iff_not, not_not, ← ne_eq, ← pos_iff_ne_zero, height_pos_iff]

theorem height_of_notMem {R : ι → Set α} {F : Finset ι} {x : α}
    (hx : x ∉ shadow R (F : Set ι)) :
    height R F x = 0 :=
  height_eq_zero_iff.2 hx

theorem measurable_height [MeasurableSpace α] {R : ι → Set α} {F : Finset ι}
    (hR : ∀ i ∈ F, MeasurableSet (R i)) :
    Measurable (height R F) := by
  unfold height
  exact Finset.measurable_sum F fun i hi ↦ measurable_const.indicator (hR i hi)

theorem lintegral_height [MeasurableSpace α] (μ : Measure α) {R : ι → Set α} {F : Finset ι}
    (hR : ∀ i ∈ F, MeasurableSet (R i)) :
    ∫⁻ x, height R F x ∂μ = ∑ i ∈ F, μ (R i) := by
  classical
  have hsum : ∫⁻ x, ∑ i ∈ F, (R i).indicator (1 : α → ℝ≥0∞) x ∂μ =
      ∑ i ∈ F, ∫⁻ x, (R i).indicator (1 : α → ℝ≥0∞) x ∂μ := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha_meas : Measurable ((R a).indicator (1 : α → ℝ≥0∞)) :=
        measurable_const.indicator (hR a (Finset.mem_insert_self a s))
      exact (lintegral_add_left ha_meas
          (fun x ↦ ∑ i ∈ s, (R i).indicator (1 : α → ℝ≥0∞) x)).trans
        (congrArg _ (ih fun b hb ↦ hR b (Finset.mem_insert_of_mem hb)))
  simp_rw [height, hsum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [lintegral_indicator (hR i hi)]
  simp

end ShadowAndHeight

section CarlesonConstant

variable {α ι : Type*} [MeasurableSpace α]

/-- The average height `Λ_μ(ℱ) = (∑ i ∈ F, μ (R i)) / μ (sh(ℱ))` of a finite subcollection
`F` (taking `0 / 0 = 0` in `ℝ≥0∞`). -/
def avgHeight (μ : Measure α) (R : ι → Set α) (F : Finset ι) : ℝ≥0∞ :=
  (∑ i ∈ F, μ (R i)) / μ (shadow R (F : Set ι))

theorem avgHeight_def (μ : Measure α) (R : ι → Set α) (F : Finset ι) :
    avgHeight μ R F = (∑ i ∈ F, μ (R i)) / μ (shadow R (F : Set ι)) := by rfl

@[simp]
theorem avgHeight_empty (μ : Measure α) (R : ι → Set α) : avgHeight μ R ∅ = 0 := by
  simp [avgHeight]

theorem avgHeight_mul_measure_shadow {μ : Measure α} {R : ι → Set α} {F : Finset ι}
    (hfin : ∀ i ∈ F, μ (R i) ≠ ⊤) :
    avgHeight μ R F * μ (shadow R (F : Set ι)) = ∑ i ∈ F, μ (R i) := by
  by_cases h0 : μ (shadow R (F : Set ι)) = 0
  · have hsum : ∑ i ∈ F, μ (R i) = 0 := Finset.sum_eq_zero fun i hi ↦
      le_antisymm ((measure_mono (subset_shadow hi)).trans h0.le) zero_le
    simp [avgHeight, h0, hsum]
  · exact ENNReal.div_mul_cancel h0 (measure_shadow_lt_top hfin).ne

theorem avgHeight_le_card {μ : Measure α} {R : ι → Set α} {F : Finset ι} :
    avgHeight μ R F ≤ (F.card : ℝ≥0∞) := by
  by_cases h0 : μ (shadow R (F : Set ι)) = 0
  · have hsum : ∑ i ∈ F, μ (R i) = 0 := Finset.sum_eq_zero fun i hi ↦
      le_antisymm ((measure_mono (subset_shadow hi)).trans h0.le) zero_le
    simp [avgHeight, h0, hsum]
  · by_cases htop : μ (shadow R (F : Set ι)) = ⊤
    · simp [avgHeight, htop]
    · rw [avgHeight, ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl htop)]
      calc ∑ i ∈ F, μ (R i) ≤ ∑ _i ∈ F, μ (shadow R (F : Set ι)) :=
            Finset.sum_le_sum fun i hi ↦ measure_mono (subset_shadow hi)
        _ = (F.card : ℝ≥0∞) * μ (shadow R (F : Set ι)) := by
            rw [Finset.sum_const, nsmul_eq_mul]

theorem avgHeight_ne_top (μ : Measure α) (R : ι → Set α) (F : Finset ι) :
    avgHeight μ R F ≠ ⊤ :=
  (lt_of_le_of_lt avgHeight_le_card (ENNReal.natCast_lt_top F.card)).ne

theorem one_le_avgHeight_of_pos {μ : Measure α} {R : ι → Set α} {F : Finset ι}
    (hpos : ∃ i ∈ F, 0 < μ (R i)) (hfin : ∀ i ∈ F, μ (R i) ≠ ⊤) :
    1 ≤ avgHeight μ R F := by
  obtain ⟨i, hi, hμi⟩ := hpos
  have hsh_pos : 0 < μ (shadow R (F : Set ι)) :=
    lt_of_lt_of_le hμi (measure_mono (subset_shadow hi))
  have hsh_top : μ (shadow R (F : Set ι)) ≠ ⊤ := (measure_shadow_lt_top hfin).ne
  rw [avgHeight, ENNReal.le_div_iff_mul_le (Or.inl hsh_pos.ne') (Or.inl hsh_top), one_mul]
  exact measure_shadow_le_sum μ F

/-- The Carleson constant `‖ℰ‖_{Carleson(μ)} = sup_{ℱ ⊆ ℰ} Λ_μ(ℱ)` of an indexed collection
`R : ι → Set α`. -/
def carlesonConst (μ : Measure α) (R : ι → Set α) : ℝ≥0∞ :=
  ⨆ F : Finset ι, avgHeight μ R F

theorem carlesonConst_def (μ : Measure α) (R : ι → Set α) :
    carlesonConst μ R = ⨆ F : Finset ι, avgHeight μ R F := by rfl

/-- The Carleson constant of a finite subcollection `s : Finset ι`. -/
def carlesonConstFinset (μ : Measure α) (R : ι → Set α) (s : Finset ι) : ℝ≥0∞ :=
  ⨆ F ∈ s.powerset, avgHeight μ R F

theorem carlesonConstFinset_def (μ : Measure α) (R : ι → Set α) (s : Finset ι) :
    carlesonConstFinset μ R s = ⨆ F ∈ s.powerset, avgHeight μ R F := by rfl

theorem avgHeight_le_carlesonConst (μ : Measure α) (R : ι → Set α) (F : Finset ι) :
    avgHeight μ R F ≤ carlesonConst μ R :=
  le_iSup (avgHeight μ R) F

theorem avgHeight_le_carlesonConstFinset {μ : Measure α} {R : ι → Set α} {s F : Finset ι}
    (hFs : F ⊆ s) :
    avgHeight μ R F ≤ carlesonConstFinset μ R s :=
  le_biSup (avgHeight μ R) (Finset.mem_powerset.2 hFs)

theorem carlesonConstFinset_mono {μ : Measure α} {R : ι → Set α} {s₁ s₂ : Finset ι}
    (h : s₁ ⊆ s₂) :
    carlesonConstFinset μ R s₁ ≤ carlesonConstFinset μ R s₂ :=
  iSup₂_le fun _ hF ↦ avgHeight_le_carlesonConstFinset ((Finset.mem_powerset.1 hF).trans h)

theorem carlesonConstFinset_univ [Fintype ι] (μ : Measure α) (R : ι → Set α) :
    carlesonConstFinset μ R Finset.univ = carlesonConst μ R := by
  refine le_antisymm ?_ ?_
  · exact iSup₂_le fun F _ ↦ avgHeight_le_carlesonConst μ R F
  · exact iSup_le fun F ↦ avgHeight_le_carlesonConstFinset (Finset.subset_univ F)

theorem carlesonConstFinset_le_carlesonConst (μ : Measure α) (R : ι → Set α) (s : Finset ι) :
    carlesonConstFinset μ R s ≤ carlesonConst μ R :=
  iSup₂_le fun F _ ↦ avgHeight_le_carlesonConst μ R F

theorem carlesonConstFinset_le_card (μ : Measure α) (R : ι → Set α) (s : Finset ι) :
    carlesonConstFinset μ R s ≤ (s.card : ℝ≥0∞) :=
  iSup₂_le fun _ hF ↦ avgHeight_le_card.trans (Nat.cast_le.2 (Finset.card_le_card
    (Finset.mem_powerset.1 hF)))

theorem carlesonConstFinset_ne_top (μ : Measure α) (R : ι → Set α) (s : Finset ι) :
    carlesonConstFinset μ R s ≠ ⊤ :=
  (lt_of_le_of_lt (carlesonConstFinset_le_card μ R s) (ENNReal.natCast_lt_top s.card)).ne

theorem one_le_carlesonConstFinset {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (hpos : ∃ i ∈ s, 0 < μ (R i)) (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤) :
    1 ≤ carlesonConstFinset μ R s :=
  (one_le_avgHeight_of_pos hpos hfin).trans (avgHeight_le_carlesonConstFinset Subset.rfl)

theorem sum_measure_le_carlesonConst_mul {μ : Measure α} {R : ι → Set α} (F : Finset ι)
    (hfin : ∀ i ∈ F, μ (R i) ≠ ⊤) :
    ∑ i ∈ F, μ (R i) ≤ carlesonConst μ R * μ (shadow R (F : Set ι)) := by
  calc ∑ i ∈ F, μ (R i)
      = avgHeight μ R F * μ (shadow R (F : Set ι)) := (avgHeight_mul_measure_shadow hfin).symm
    _ ≤ carlesonConst μ R * μ (shadow R (F : Set ι)) := by
        gcongr; exact avgHeight_le_carlesonConst μ R F

theorem sum_measure_le_carlesonConstFinset_mul {μ : Measure α} {R : ι → Set α}
    {s F : Finset ι} (hFs : F ⊆ s) (hfin : ∀ i ∈ F, μ (R i) ≠ ⊤) :
    ∑ i ∈ F, μ (R i) ≤ carlesonConstFinset μ R s * μ (shadow R (F : Set ι)) := by
  calc ∑ i ∈ F, μ (R i)
      = avgHeight μ R F * μ (shadow R (F : Set ι)) := (avgHeight_mul_measure_shadow hfin).symm
    _ ≤ carlesonConstFinset μ R s * μ (shadow R (F : Set ι)) := by
        gcongr; exact avgHeight_le_carlesonConstFinset hFs

theorem carlesonConst_le_iff {μ : Measure α} {R : ι → Set α} (hfin : ∀ i, μ (R i) ≠ ⊤)
    {C : ℝ≥0∞} :
    carlesonConst μ R ≤ C ↔ ∀ F : Finset ι, ∑ i ∈ F, μ (R i) ≤ C * μ (shadow R (F : Set ι)) := by
  constructor
  · intro hC F
    calc ∑ i ∈ F, μ (R i)
        ≤ carlesonConst μ R * μ (shadow R (F : Set ι)) :=
          sum_measure_le_carlesonConst_mul F fun i _ ↦ hfin i
      _ ≤ C * μ (shadow R (F : Set ι)) := by gcongr
  · intro hF
    refine iSup_le fun F ↦ ?_
    by_cases h0 : μ (shadow R (F : Set ι)) = 0
    · have hsum : ∑ i ∈ F, μ (R i) = 0 := Finset.sum_eq_zero fun i hi ↦
        le_antisymm ((measure_mono (subset_shadow hi)).trans h0.le) zero_le
      simp [avgHeight, h0, hsum]
    · have htop : μ (shadow R (F : Set ι)) ≠ ⊤ := (measure_shadow_lt_top fun i _ ↦ hfin i).ne
      rw [avgHeight, ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl htop)]
      exact hF F

theorem carlesonConstFinset_le_iff {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤) {C : ℝ≥0∞} :
    carlesonConstFinset μ R s ≤ C ↔
      ∀ F ⊆ s, ∑ i ∈ F, μ (R i) ≤ C * μ (shadow R (F : Set ι)) := by
  constructor
  · intro hC F hFs
    calc ∑ i ∈ F, μ (R i)
        ≤ carlesonConstFinset μ R s * μ (shadow R (F : Set ι)) :=
          sum_measure_le_carlesonConstFinset_mul hFs fun i hi ↦ hfin i (hFs hi)
      _ ≤ C * μ (shadow R (F : Set ι)) := by gcongr
  · intro hF
    refine iSup₂_le fun F hFs ↦ ?_
    rw [Finset.mem_powerset] at hFs
    by_cases h0 : μ (shadow R (F : Set ι)) = 0
    · have hsum : ∑ i ∈ F, μ (R i) = 0 := Finset.sum_eq_zero fun i hi ↦
        le_antisymm ((measure_mono (subset_shadow hi)).trans h0.le) zero_le
      simp [avgHeight, h0, hsum]
    · have htop : μ (shadow R (F : Set ι)) ≠ ⊤ :=
        (measure_shadow_lt_top fun i hi ↦ hfin i (hFs hi)).ne
      rw [avgHeight, ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl htop)]
      exact hF F hFs

theorem carlesonConst_eq_sInf {μ : Measure α} {R : ι → Set α} (hfin : ∀ i, μ (R i) ≠ ⊤) :
    carlesonConst μ R =
      sInf {C : ℝ≥0∞ | ∀ F : Finset ι, ∑ i ∈ F, μ (R i) ≤ C * μ (shadow R (F : Set ι))} :=
  le_antisymm
    (le_sInf fun _ hC ↦ (carlesonConst_le_iff hfin).2 hC)
    (sInf_le fun F ↦ sum_measure_le_carlesonConst_mul F fun i _ ↦ hfin i)

theorem carlesonConstFinset_eq_sInf {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤) :
    carlesonConstFinset μ R s =
      sInf {C : ℝ≥0∞ | ∀ F ⊆ s, ∑ i ∈ F, μ (R i) ≤ C * μ (shadow R (F : Set ι))} :=
  le_antisymm
    (le_sInf fun _ hC ↦ (carlesonConstFinset_le_iff hfin).2 hC)
    (sInf_le fun _ hFs ↦ sum_measure_le_carlesonConstFinset_mul hFs fun i hi ↦ hfin i (hFs hi))

end CarlesonConstant

section SparseDefinition

variable {α ι : Type*} [MeasurableSpace α]

/-- A collection `R : ι → Set α` is `η`-sparse with respect to `μ` if there exist measurable
functions `φ i : α → ℝ≥0∞` such that `η * μ (R i) ≤ ∫⁻ x in R i, φ i x ∂μ` for all `i`
and `∑' i, φ i x ≤ 1` for all `x`. -/
def IsSparse (μ : Measure α) (R : ι → Set α) (η : ℝ≥0∞) : Prop :=
  ∃ φ : ι → α → ℝ≥0∞,
    (∀ i, Measurable (φ i)) ∧
    (∀ i, η * μ (R i) ≤ ∫⁻ x in R i, φ i x ∂μ) ∧
    (∀ x, ∑' i, φ i x ≤ 1)

/-- Finite-subcollection `η`-sparseness on `s : Finset ι`. -/
def IsSparseFinset (μ : Measure α) (R : ι → Set α) (s : Finset ι) (η : ℝ≥0∞) : Prop :=
  ∃ φ : ι → α → ℝ≥0∞,
    (∀ i ∈ s, Measurable (φ i)) ∧
    (∀ i ∈ s, η * μ (R i) ≤ ∫⁻ x in R i, φ i x ∂μ) ∧
    (∀ x, ∑ i ∈ s, φ i x ≤ 1)

theorem isSparse_iff (μ : Measure α) (R : ι → Set α) (η : ℝ≥0∞) :
    IsSparse μ R η ↔
      ∃ φ : ι → α → ℝ≥0∞,
        (∀ i, Measurable (φ i)) ∧
        (∀ i, η * μ (R i) ≤ ∫⁻ x in R i, φ i x ∂μ) ∧
        (∀ x, ∑' i, φ i x ≤ 1) := Iff.rfl

theorem isSparseFinset_iff (μ : Measure α) (R : ι → Set α) (s : Finset ι) (η : ℝ≥0∞) :
    IsSparseFinset μ R s η ↔
      ∃ φ : ι → α → ℝ≥0∞,
        (∀ i ∈ s, Measurable (φ i)) ∧
        (∀ i ∈ s, η * μ (R i) ≤ ∫⁻ x in R i, φ i x ∂μ) ∧
        (∀ x, ∑ i ∈ s, φ i x ≤ 1) := Iff.rfl

theorem isSparseFinset_univ_iff [Fintype ι] (μ : Measure α) (R : ι → Set α) (η : ℝ≥0∞) :
    IsSparseFinset μ R Finset.univ η ↔ IsSparse μ R η := by
  simp only [IsSparseFinset, IsSparse, Finset.mem_univ, forall_const, tsum_fintype]

theorem isSparseFinset_iff_subtype (μ : Measure α) (R : ι → Set α) (s : Finset ι) (η : ℝ≥0∞) :
    IsSparseFinset μ R s η ↔ IsSparse μ (fun i : s ↦ R i.1) η := by
  classical
  constructor
  · rintro ⟨φ, hmeas, hint, hsum⟩
    refine ⟨fun i ↦ φ i.1, fun i ↦ hmeas i.1 i.2, fun i ↦ hint i.1 i.2, fun x ↦ ?_⟩
    rw [tsum_fintype, Finset.sum_coe_sort s (fun i ↦ φ i x)]
    exact hsum x
  · rintro ⟨φ, hmeas, hint, hsum⟩
    refine ⟨fun i ↦ if hi : i ∈ s then φ ⟨i, hi⟩ else 0, ?_, ?_, ?_⟩
    · intro i hi; simp [hi, hmeas ⟨i, hi⟩]
    · intro i hi; simpa [hi] using hint ⟨i, hi⟩
    · intro x
      have h1 : (∑ i ∈ s, (if hi : i ∈ s then φ ⟨i, hi⟩ else 0) x) =
          ∑ i : s, φ i x := by
        calc (∑ i ∈ s, (if hi : i ∈ s then φ ⟨i, hi⟩ else 0) x)
            = ∑ i ∈ s, if hi : i ∈ s then φ ⟨i, hi⟩ x else 0 :=
              Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ s <;> simp [hi]
          _ = ∑ i ∈ s.attach, if hi : i.1 ∈ s then φ ⟨i.1, hi⟩ x else 0 :=
              (Finset.sum_attach s fun i ↦ if hi : i ∈ s then φ ⟨i, hi⟩ x else 0).symm
          _ = ∑ i ∈ s.attach, φ i x :=
              Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
          _ = ∑ i : s, φ i x := by rw [← Finset.univ_eq_attach]
      calc (∑ i ∈ s, (if hi : i ∈ s then φ ⟨i, hi⟩ else 0) x)
          = ∑ i : s, φ i x := h1
        _ = ∑' i : s, φ i x := (tsum_fintype _).symm
        _ ≤ 1 := hsum x

theorem IsSparse.mono {μ : Measure α} {R : ι → Set α} {η₁ η₂ : ℝ≥0∞}
    (h : IsSparse μ R η₂) (hle : η₁ ≤ η₂) : IsSparse μ R η₁ := by
  rcases h with ⟨φ, hmeas, hint, hsum⟩
  exact ⟨φ, hmeas, fun i ↦ (mul_le_mul_left hle _).trans (hint i), hsum⟩

theorem IsSparseFinset.mono {μ : Measure α} {R : ι → Set α} {s : Finset ι} {η₁ η₂ : ℝ≥0∞}
    (h : IsSparseFinset μ R s η₂) (hle : η₁ ≤ η₂) : IsSparseFinset μ R s η₁ := by
  rcases h with ⟨φ, hmeas, hint, hsum⟩
  exact ⟨φ, hmeas, fun i hi ↦ (mul_le_mul_left hle _).trans (hint i hi), hsum⟩

theorem isSparse_of_pairwiseDisjoint {μ : Measure α} {R : ι → Set α}
    (hR : ∀ i, MeasurableSet (R i)) (hdisj : Pairwise fun i j ↦ Disjoint (R i) (R j)) :
    IsSparse μ R 1 := by
  refine ⟨fun i ↦ (R i).indicator 1, fun i ↦ measurable_const.indicator (hR i),
    fun i ↦ by rw [one_mul, lintegral_indicator (hR i)]; simp, fun x ↦ ?_⟩
  by_cases hx : ∃ i, x ∈ R i
  · obtain ⟨i₀, hi₀⟩ := hx
    rw [tsum_eq_single i₀]
    · simp [indicator_of_mem hi₀]
    · intro j hj
      have hdis : Disjoint (R j) (R i₀) := hdisj hj
      exact indicator_of_notMem (Set.disjoint_right.1 hdis hi₀) _
  · push Not at hx
    simp [indicator_of_notMem (hx _)]

/-- The sparse constant `‖ℰ‖_{Sparse(μ)} = sup {η ≥ 0 : ℰ is η-sparse}`. -/
def sparseConst (μ : Measure α) (R : ι → Set α) : ℝ≥0∞ :=
  sSup {η : ℝ≥0∞ | IsSparse μ R η}

theorem sparseConst_def (μ : Measure α) (R : ι → Set α) :
    sparseConst μ R = sSup {η : ℝ≥0∞ | IsSparse μ R η} := by rfl

/-- The sparse constant on a finite subcollection `s : Finset ι`. -/
def sparseConstFinset (μ : Measure α) (R : ι → Set α) (s : Finset ι) : ℝ≥0∞ :=
  sSup {η : ℝ≥0∞ | IsSparseFinset μ R s η}

theorem sparseConstFinset_def (μ : Measure α) (R : ι → Set α) (s : Finset ι) :
    sparseConstFinset μ R s = sSup {η : ℝ≥0∞ | IsSparseFinset μ R s η} := by rfl

theorem IsSparse.le_sparseConst {μ : Measure α} {R : ι → Set α} {η : ℝ≥0∞}
    (h : IsSparse μ R η) : η ≤ sparseConst μ R :=
  le_sSup h

theorem IsSparseFinset.le_sparseConstFinset {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    {η : ℝ≥0∞} (h : IsSparseFinset μ R s η) : η ≤ sparseConstFinset μ R s :=
  le_sSup h

private lemma lintegral_finset_sum_le_measure_shadow {μ : Measure α} {R : ι → Set α}
    (hR : ∀ i, MeasurableSet (R i)) {F : Finset ι} {φ : ι → α → ℝ≥0∞}
    (hmeas : ∀ i ∈ F, Measurable (φ i)) (hsum : ∀ x, ∑ i ∈ F, φ i x ≤ 1) :
    ∑ i ∈ F, ∫⁻ x in R i, φ i x ∂μ ≤ μ (shadow R (F : Set ι)) := by
  classical
  have hterm : ∀ i ∈ F, ∫⁻ x in R i, φ i x ∂μ =
      ∫⁻ x in shadow R (F : Set ι), (R i).indicator (φ i) x ∂μ := by
    intro i hi
    rw [setLIntegral_indicator (hR i), Set.inter_eq_left.2 (subset_shadow hi)]
  rw [Finset.sum_congr rfl hterm]
  have hind : ∀ (ν : Measure α) (G : Finset ι), (∀ i ∈ G, Measurable (φ i)) →
      ∫⁻ x, ∑ i ∈ G, (R i).indicator (φ i) x ∂ν =
        ∑ i ∈ G, ∫⁻ x, (R i).indicator (φ i) x ∂ν := by
    intro ν G hGm
    induction G using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha_meas : Measurable ((R a).indicator (φ a)) :=
        (hGm a (Finset.mem_insert_self a t)).indicator (hR a)
      exact (lintegral_add_left ha_meas (fun x ↦ ∑ i ∈ t, (R i).indicator (φ i) x)).trans
        (congrArg _ (ih (fun b hb ↦ hGm b (Finset.mem_insert_of_mem hb))))
  rw [← hind (μ.restrict (shadow R (F : Set ι))) F hmeas]
  calc ∫⁻ x in shadow R (F : Set ι), ∑ i ∈ F, (R i).indicator (φ i) x ∂μ
      ≤ ∫⁻ _x in shadow R (F : Set ι), 1 ∂μ := by
        refine setLIntegral_mono' (measurableSet_shadow_finset F fun j _ ↦ hR j) fun x _ ↦ ?_
        calc ∑ i ∈ F, (R i).indicator (φ i) x ≤ ∑ i ∈ F, φ i x := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              by_cases hxi : x ∈ R i <;> simp [hxi]
          _ ≤ 1 := hsum x
    _ = μ (shadow R (F : Set ι)) := by simp

theorem carlesonConst_le_inv_of_isSparse {μ : Measure α} {R : ι → Set α}
    (hR : ∀ i, MeasurableSet (R i)) (hfin : ∀ i, μ (R i) ≠ ⊤)
    {η : ℝ≥0∞} (hη0 : η ≠ 0) (hηtop : η ≠ ⊤) (hsp : IsSparse μ R η) :
    carlesonConst μ R ≤ η⁻¹ := by
  rcases hsp with ⟨φ, hmeas, hint, hsum⟩
  rw [carlesonConst_le_iff hfin]
  intro F
  have h1 : η * ∑ i ∈ F, μ (R i) ≤ μ (shadow R (F : Set ι)) := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ F, η * μ (R i) ≤ ∑ i ∈ F, ∫⁻ x in R i, φ i x ∂μ :=
          Finset.sum_le_sum fun i _ ↦ hint i
      _ ≤ μ (shadow R (F : Set ι)) :=
          lintegral_finset_sum_le_measure_shadow hR (fun i _ ↦ hmeas i) fun x ↦
            (CompleteLattice.summable.sum_le_tsum F fun _ _ ↦ zero_le).trans (hsum x)
  rw [mul_comm η⁻¹, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hη0) (Or.inl hηtop),
    mul_comm]
  exact h1

theorem carlesonConstFinset_le_inv_of_isSparseFinset {μ : Measure α} {R : ι → Set α}
    {s : Finset ι} (hR : ∀ i ∈ s, MeasurableSet (R i)) (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤)
    {η : ℝ≥0∞} (hη0 : η ≠ 0) (hηtop : η ≠ ⊤) (hsp : IsSparseFinset μ R s η) :
    carlesonConstFinset μ R s ≤ η⁻¹ := by
  rw [isSparseFinset_iff_subtype] at hsp
  have hsub := carlesonConst_le_inv_of_isSparse (fun i : s ↦ hR i.1 i.2)
    (fun i : s ↦ hfin i.1 i.2) hη0 hηtop hsp
  refine le_trans ?_ hsub
  rw [carlesonConstFinset_le_iff hfin]
  intro F hFs
  let f : F → s := fun x ↦ ⟨x.1, hFs x.2⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    apply Subtype.ext
    simpa [f] using congrArg Subtype.val hab
  let F' : Finset s := F.attach.map ⟨f, hf_inj⟩
  have hmem : ∀ j : s, j ∈ F' ↔ j.1 ∈ F := fun j ↦ by
    simp only [F', Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, true_and,
      Subtype.exists]
    exact ⟨fun ⟨a, ha, hEq⟩ ↦ hEq ▸ ha, fun hj ↦ ⟨j.1, hj, Subtype.ext rfl⟩⟩
  have hsh : shadow R (F : Set ι) = shadow (fun i : s ↦ R i.1) (F' : Set s) := by
    ext x
    simp only [mem_shadow, Finset.mem_coe, hmem]
    exact ⟨fun ⟨i, hi, hx⟩ ↦ ⟨⟨i, hFs hi⟩, hi, hx⟩, fun ⟨j, hj, hx⟩ ↦ ⟨j.1, hj, hx⟩⟩
  have hsum : ∑ i ∈ F, μ (R i) = ∑ i ∈ F', μ (R i.1) := by
    rw [Finset.sum_map]
    simp [f, Finset.sum_attach F fun i ↦ μ (R i)]
  rw [hsh, hsum]
  exact sum_measure_le_carlesonConst_mul F' fun i _ ↦ hfin i.1 i.2

end SparseDefinition

section MaximalOperator

variable {α ι : Type*} [MeasurableSpace α]

/-- The collection maximal operator `ℳ_ℰ^μ f(x) = sup_i 1_{R i}(x) * (∫_{R i} f dμ) / μ(R i)`.
Matches the paper's `0 / 0 = 0` convention via `ℝ≥0∞` division. -/
def collectionMaximal (μ : Measure α) (R : ι → Set α) (f : α → ℝ≥0∞) (x : α) : ℝ≥0∞ :=
  ⨆ i : ι, (R i).indicator 1 x * ((∫⁻ y in R i, f y ∂μ) / μ (R i))

/-- Finite-subcollection maximal operator `ℳ_{s}^μ f`. -/
def collectionMaximalFinset (μ : Measure α) (R : ι → Set α) (s : Finset ι)
    (f : α → ℝ≥0∞) (x : α) : ℝ≥0∞ :=
  ⨆ i ∈ s, (R i).indicator 1 x * ((∫⁻ y in R i, f y ∂μ) / μ (R i))

theorem collectionMaximal_def (μ : Measure α) (R : ι → Set α) (f : α → ℝ≥0∞) :
    collectionMaximal μ R f =
      fun x ↦ ⨆ i : ι, (R i).indicator 1 x * ((∫⁻ y in R i, f y ∂μ) / μ (R i)) := by rfl

@[simp, grind =]
theorem collectionMaximal_apply (μ : Measure α) (R : ι → Set α) (f : α → ℝ≥0∞) (x : α) :
    collectionMaximal μ R f x =
      ⨆ i : ι, (R i).indicator 1 x * ((∫⁻ y in R i, f y ∂μ) / μ (R i)) := by rfl

theorem collectionMaximalFinset_def (μ : Measure α) (R : ι → Set α) (s : Finset ι)
    (f : α → ℝ≥0∞) :
    collectionMaximalFinset μ R s f =
      fun x ↦ ⨆ i ∈ s, (R i).indicator 1 x * ((∫⁻ y in R i, f y ∂μ) / μ (R i)) := by rfl

@[simp, grind =]
theorem collectionMaximalFinset_apply (μ : Measure α) (R : ι → Set α) (s : Finset ι)
    (f : α → ℝ≥0∞) (x : α) :
    collectionMaximalFinset μ R s f x =
      ⨆ i ∈ s, (R i).indicator 1 x * ((∫⁻ y in R i, f y ∂μ) / μ (R i)) := by rfl

theorem collectionMaximalFinset_mono {μ : Measure α} {R : ι → Set α} {s₁ s₂ : Finset ι}
    (h : s₁ ⊆ s₂) (f : α → ℝ≥0∞) (x : α) :
    collectionMaximalFinset μ R s₁ f x ≤ collectionMaximalFinset μ R s₂ f x :=
  iSup₂_le fun _ hi ↦ le_biSup (fun j ↦ (R j).indicator 1 x * ((∫⁻ y in R j, f y ∂μ) / μ (R j)))
    (h hi)

theorem collectionMaximalFinset_le_collectionMaximal (μ : Measure α) (R : ι → Set α)
    (s : Finset ι) (f : α → ℝ≥0∞) (x : α) :
    collectionMaximalFinset μ R s f x ≤ collectionMaximal μ R f x :=
  iSup₂_le fun i _ ↦ le_iSup (fun j ↦ (R j).indicator 1 x * ((∫⁻ y in R j, f y ∂μ) / μ (R j))) i

theorem div_le_collectionMaximalFinset {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    {i : ι} (hi : i ∈ s) (f : α → ℝ≥0∞) {x : α} (hx : x ∈ R i) :
    (∫⁻ y in R i, f y ∂μ) / μ (R i) ≤ collectionMaximalFinset μ R s f x := by
  calc (∫⁻ y in R i, f y ∂μ) / μ (R i)
      = (R i).indicator 1 x * ((∫⁻ y in R i, f y ∂μ) / μ (R i)) := by
        simp [indicator_of_mem hx]
    _ ≤ collectionMaximalFinset μ R s f x :=
        le_biSup (fun j ↦ (R j).indicator 1 x * ((∫⁻ y in R j, f y ∂μ) / μ (R j))) hi

theorem div_le_collectionMaximal {μ : Measure α} {R : ι → Set α} (i : ι)
    (f : α → ℝ≥0∞) {x : α} (hx : x ∈ R i) :
    (∫⁻ y in R i, f y ∂μ) / μ (R i) ≤ collectionMaximal μ R f x := by
  calc (∫⁻ y in R i, f y ∂μ) / μ (R i)
      = (R i).indicator 1 x * ((∫⁻ y in R i, f y ∂μ) / μ (R i)) := by
        simp [indicator_of_mem hx]
    _ ≤ collectionMaximal μ R f x :=
        le_iSup (fun j ↦ (R j).indicator 1 x * ((∫⁻ y in R j, f y ∂μ) / μ (R j))) i

/-- The restricted weak-type condition (Eq. `(1.3)`):
`μ {x | η < ℳ_ℰ^μ(1_E)(x)} ≤ M * μ E` for every measurable set `E`. -/
def HasMaximalRWT (μ : Measure α) (R : ι → Set α) (η M : ℝ≥0∞) : Prop :=
  ∀ E : Set α, MeasurableSet E →
    μ {x | η < collectionMaximal μ R (E.indicator 1) x} ≤ M * μ E

/-- Finite-subcollection restricted weak-type condition. -/
def HasMaximalRWTFinset (μ : Measure α) (R : ι → Set α) (s : Finset ι) (η M : ℝ≥0∞) : Prop :=
  ∀ E : Set α, MeasurableSet E →
    μ {x | η < collectionMaximalFinset μ R s (E.indicator 1) x} ≤ M * μ E

theorem hasMaximalRWT_iff (μ : Measure α) (R : ι → Set α) (η M : ℝ≥0∞) :
    HasMaximalRWT μ R η M ↔
      ∀ E : Set α, MeasurableSet E →
        μ {x | η < collectionMaximal μ R (E.indicator 1) x} ≤ M * μ E := Iff.rfl

theorem hasMaximalRWTFinset_iff (μ : Measure α) (R : ι → Set α) (s : Finset ι) (η M : ℝ≥0∞) :
    HasMaximalRWTFinset μ R s η M ↔
      ∀ E : Set α, MeasurableSet E →
        μ {x | η < collectionMaximalFinset μ R s (E.indicator 1) x} ≤ M * μ E := Iff.rfl

theorem HasMaximalRWT.hasMaximalRWTFinset {μ : Measure α} {R : ι → Set α} {η M : ℝ≥0∞}
    (h : HasMaximalRWT μ R η M) (s : Finset ι) :
    HasMaximalRWTFinset μ R s η M := fun E hE ↦
  (measure_mono fun _ hx ↦ lt_of_lt_of_le hx
    (collectionMaximalFinset_le_collectionMaximal μ R s _ _)).trans (h E hE)

theorem HasMaximalRWTFinset.mono_subset {μ : Measure α} {R : ι → Set α} {s₁ s₂ : Finset ι}
    {η M : ℝ≥0∞} (h : HasMaximalRWTFinset μ R s₂ η M) (hs : s₁ ⊆ s₂) :
    HasMaximalRWTFinset μ R s₁ η M := fun E hE ↦
  (measure_mono fun _ hx ↦ lt_of_lt_of_le hx
    (collectionMaximalFinset_mono hs _ _)).trans (h E hE)

/-- Best constant `M_η(ℰ)` in the restricted weak-type condition `(1.3)`. -/
def maximalRWTConst (μ : Measure α) (R : ι → Set α) (η : ℝ≥0∞) : ℝ≥0∞ :=
  sInf {M : ℝ≥0∞ | HasMaximalRWT μ R η M}

/-- Best constant `M_η(s)` on a finite subcollection `s : Finset ι`. -/
def maximalRWTConstFinset (μ : Measure α) (R : ι → Set α) (s : Finset ι) (η : ℝ≥0∞) : ℝ≥0∞ :=
  sInf {M : ℝ≥0∞ | HasMaximalRWTFinset μ R s η M}

theorem maximalRWTConst_le {μ : Measure α} {R : ι → Set α} {η M : ℝ≥0∞}
    (h : HasMaximalRWT μ R η M) :
    maximalRWTConst μ R η ≤ M :=
  sInf_le h

theorem maximalRWTConstFinset_le {μ : Measure α} {R : ι → Set α} {s : Finset ι} {η M : ℝ≥0∞}
    (h : HasMaximalRWTFinset μ R s η M) :
    maximalRWTConstFinset μ R s η ≤ M :=
  sInf_le h

theorem maximalRWTConstFinset_mono {μ : Measure α} {R : ι → Set α} {s₁ s₂ : Finset ι}
    (hs : s₁ ⊆ s₂) (η : ℝ≥0∞) :
    maximalRWTConstFinset μ R s₁ η ≤ maximalRWTConstFinset μ R s₂ η :=
  le_sInf fun _ hM ↦ maximalRWTConstFinset_le (hM.mono_subset hs)

theorem maximalRWTConstFinset_le_maximalRWTConst (μ : Measure α) (R : ι → Set α)
    (s : Finset ι) (η : ℝ≥0∞) :
    maximalRWTConstFinset μ R s η ≤ maximalRWTConst μ R η :=
  le_sInf fun _ hM ↦ maximalRWTConstFinset_le (hM.hasMaximalRWTFinset s)

theorem one_le_maximalRWTConstFinset {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    {η : ℝ≥0∞} (hη1 : η < 1) (hR : ∀ i ∈ s, MeasurableSet (R i))
    (hpos : ∃ i ∈ s, 0 < μ (R i) ∧ μ (R i) ≠ ⊤) :
    1 ≤ maximalRWTConstFinset μ R s η := by
  obtain ⟨i, hi, hμpos, hμtop⟩ := hpos
  refine le_sInf fun M hM ↦ ?_
  have hsub : R i ⊆ {x | η < collectionMaximalFinset μ R s ((R i).indicator 1) x} := by
    intro x hx
    refine lt_of_lt_of_le hη1 ?_
    calc (1 : ℝ≥0∞) = (∫⁻ _y in R i, 1 ∂μ) / μ (R i) := by
            rw [setLIntegral_one, ENNReal.div_self hμpos.ne' hμtop]
      _ = (∫⁻ y in R i, (R i).indicator 1 y ∂μ) / μ (R i) := by
            congr 1; exact (setLIntegral_congr_fun (hR i hi) fun y hy ↦ by simp [hy]).symm
      _ ≤ collectionMaximalFinset μ R s ((R i).indicator 1) x :=
            div_le_collectionMaximalFinset hi _ hx
  have hle : μ (R i) ≤ M * μ (R i) := (measure_mono hsub).trans (hM (R i) (hR i hi))
  by_contra! hlt
  have hstrict : M * μ (R i) < 1 * μ (R i) :=
    ENNReal.mul_lt_mul_left hμpos.ne' hμtop hlt
  rw [one_mul] at hstrict
  exact hstrict.not_ge hle

theorem hasMaximalRWTFinset_maximalRWTConstFinset {μ : Measure α} {R : ι → Set α}
    {s : Finset ι} {η : ℝ≥0∞} (hη1 : η < 1) (hR : ∀ i ∈ s, MeasurableSet (R i))
    (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤) (hM : maximalRWTConstFinset μ R s η ≠ ⊤) :
    HasMaximalRWTFinset μ R s η (maximalRWTConstFinset μ R s η) := by
  by_cases hzero : ∀ i ∈ s, μ (R i) = 0
  · intro E _
    have hcm : ∀ x, collectionMaximalFinset μ R s (E.indicator 1) x = 0 := fun x ↦ by
      refine le_antisymm (iSup₂_le fun i hi ↦ ?_) zero_le
      have hInt : ∫⁻ y in R i, E.indicator 1 y ∂μ = 0 := by
        rw [Measure.restrict_eq_zero.2 (hzero i hi), lintegral_zero_measure]
      simp [hzero i hi, hInt]
    have hset : {x | η < collectionMaximalFinset μ R s (E.indicator 1) x} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, hcm x, not_lt_zero]
    rw [hset, measure_empty]
    exact zero_le
  · push Not at hzero
    obtain ⟨i₀, hi₀, hμ0⟩ := hzero
    have h1 : 1 ≤ maximalRWTConstFinset μ R s η :=
      one_le_maximalRWTConstFinset hη1 hR ⟨i₀, hi₀, pos_iff_ne_zero.2 hμ0, hfin i₀ hi₀⟩
    intro E hE
    by_cases hEtop : μ E = ⊤
    · rw [hEtop, ENNReal.mul_top (pos_of_gt (lt_of_lt_of_le zero_lt_one h1)).ne']
      exact le_top
    · by_cases hE0 : μ E = 0
      · have hexists : ∃ M ≠ ⊤, HasMaximalRWTFinset μ R s η M := by
          by_contra! hnone
          have heq : {M : ℝ≥0∞ | HasMaximalRWTFinset μ R s η M} = {⊤} := by
            ext M; simp only [mem_ofPred_eq, mem_singleton_iff]
            constructor
            · intro h; by_contra hnt; exact hnone M hnt h
            · rintro rfl E' hE'; by_cases hE'0 : μ E' = 0
              · have hzeroE : ∫⁻ y, E'.indicator 1 y ∂μ = 0 := by
                  rw [lintegral_indicator hE']; simp [hE'0]
                have hm0 : ∀ i, ∫⁻ y in R i, E'.indicator 1 y ∂μ = 0 := fun i ↦
                  le_antisymm ((setLIntegral_le_lintegral _ _).trans hzeroE.le) zero_le
                have hcm0 : ∀ x, collectionMaximalFinset μ R s (E'.indicator 1) x = 0 :=
                  fun x ↦ le_antisymm (iSup₂_le fun i _ ↦ by simp [hm0 i]) zero_le
                have hset : {x | η < collectionMaximalFinset μ R s (E'.indicator 1) x} = ∅ := by
                  ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, hcm0 x, not_lt_zero]
                rw [hset, measure_empty]
                exact zero_le
              · rw [ENNReal.top_mul hE'0]; exact le_top
          rw [maximalRWTConstFinset, heq, sInf_singleton] at hM
          exact hM rfl
        obtain ⟨M, _, hHM⟩ := hexists
        have h0' := hHM E hE
        rw [hE0, mul_zero] at h0'
        exact h0'.trans (by simp [hE0])
      · rw [← ENNReal.div_le_iff_le_mul (Or.inl hE0) (Or.inl hEtop)]
        refine le_sInf fun M hHM ↦ ?_
        rw [ENNReal.div_le_iff_le_mul (Or.inl hE0) (Or.inl hEtop)]
        exact hHM E hE

end MaximalOperator

section WeakL1Height

variable {α ι : Type*} [MeasurableSpace α]

/-- The weak-`L¹` normalized height ratio `‖h_ℱ‖_{L^{1,∞}(μ)} / μ(sh(ℱ))` of a finite
subcollection `F`, expressed using `MeasureTheory.eLorentzNorm`. -/
def weakL1HeightRatio (μ : Measure α) (R : ι → Set α) (F : Finset ι) : ℝ≥0∞ :=
  eLorentzNorm (height R F) 1 ∞ μ / μ (shadow R (F : Set ι))

theorem weakL1HeightRatio_def (μ : Measure α) (R : ι → Set α) (F : Finset ι) :
    weakL1HeightRatio μ R F = eLorentzNorm (height R F) 1 ∞ μ / μ (shadow R (F : Set ι)) := by
  rfl

@[simp]
theorem weakL1HeightRatio_empty (μ : Measure α) (R : ι → Set α) :
    weakL1HeightRatio μ R ∅ = 0 := by
  simp [weakL1HeightRatio]

theorem eLorentzNorm_height_one_top (μ : Measure α) (R : ι → Set α) (F : Finset ι) :
    eLorentzNorm (height R F) 1 ∞ μ =
      ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t * μ {x | ENNReal.ofReal t < height R F x} := by
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt (height R F) one_ne_zero ENNReal.one_ne_top μ]
  simp

theorem eLorentzNorm_height_one_top_le_lintegral (μ : Measure α) {R : ι → Set α}
    {F : Finset ι} (hR : ∀ i ∈ F, MeasurableSet (R i)) :
    eLorentzNorm (height R F) 1 ∞ μ ≤ ∑ i ∈ F, μ (R i) := by
  rw [eLorentzNorm_height_one_top, ← lintegral_height μ hR]
  refine iSup₂_le fun t _ ↦ ?_
  calc ENNReal.ofReal t * μ {x | ENNReal.ofReal t < height R F x}
      ≤ ENNReal.ofReal t * μ {x | ENNReal.ofReal t ≤ height R F x} :=
        mul_le_mul_right (measure_mono fun _ hx ↦ by
          rw [mem_ofPred_eq] at hx ⊢; exact le_of_lt hx) _
    _ ≤ ∫⁻ x, height R F x ∂μ :=
        mul_meas_ge_le_lintegral₀ (measurable_height hR).aemeasurable _

theorem weakL1HeightRatio_le_avgHeight (μ : Measure α) {R : ι → Set α} {F : Finset ι}
    (hR : ∀ i ∈ F, MeasurableSet (R i)) :
    weakL1HeightRatio μ R F ≤ avgHeight μ R F :=
  ENNReal.div_le_div_right (eLorentzNorm_height_one_top_le_lintegral μ hR) _

theorem weakL1HeightRatio_ne_top (μ : Measure α) {R : ι → Set α} {F : Finset ι}
    (hR : ∀ i ∈ F, MeasurableSet (R i)) :
    weakL1HeightRatio μ R F ≠ ⊤ :=
  (lt_of_le_of_lt (weakL1HeightRatio_le_avgHeight μ hR)
    (lt_top_iff_ne_top.2 (avgHeight_ne_top μ R F))).ne

theorem measure_lt_height_le_weakL1HeightRatio_mul {μ : Measure α} {R : ι → Set α}
    {F : Finset ι} (hR : ∀ i ∈ F, MeasurableSet (R i)) (hfin : ∀ i ∈ F, μ (R i) ≠ ⊤)
    {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal lam * μ {x | ENNReal.ofReal lam < height R F x} ≤
      weakL1HeightRatio μ R F * μ (shadow R (F : Set ι)) := by
  have hle : ENNReal.ofReal lam * μ {x | ENNReal.ofReal lam < height R F x} ≤
      eLorentzNorm (height R F) 1 ∞ μ := by
    rw [eLorentzNorm_height_one_top]
    exact le_biSup (fun t ↦ ENNReal.ofReal t * μ {x | ENNReal.ofReal t < height R F x}) hlam
  refine hle.trans ?_
  by_cases h0 : μ (shadow R (F : Set ι)) = 0
  · have hsum : ∑ i ∈ F, μ (R i) = 0 := Finset.sum_eq_zero fun i hi ↦
      le_antisymm ((measure_mono (subset_shadow hi)).trans h0.le) zero_le
    have hnorm0 : eLorentzNorm (height R F) 1 ∞ μ = 0 :=
      le_antisymm ((eLorentzNorm_height_one_top_le_lintegral μ hR).trans hsum.le) zero_le
    simp [hnorm0]
  · rw [weakL1HeightRatio, ENNReal.div_mul_cancel h0 (measure_shadow_lt_top hfin).ne]

theorem one_le_weakL1HeightRatio {μ : Measure α} {R : ι → Set α} {F : Finset ι}
    (hpos : ∃ i ∈ F, 0 < μ (R i)) (hfin : ∀ i ∈ F, μ (R i) ≠ ⊤) :
    1 ≤ weakL1HeightRatio μ R F := by
  obtain ⟨i, hi, hμi⟩ := hpos
  have hsh_pos : 0 < μ (shadow R (F : Set ι)) :=
    lt_of_lt_of_le hμi (measure_mono (subset_shadow hi))
  have hsh_top : μ (shadow R (F : Set ι)) ≠ ⊤ := (measure_shadow_lt_top hfin).ne
  rw [weakL1HeightRatio, ENNReal.le_div_iff_mul_le (Or.inl hsh_pos.ne') (Or.inl hsh_top),
    one_mul]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set S := μ (shadow R (F : Set ι))
  set δ : ℝ := min (1 / 2) ((ε : ℝ) / (2 * S.toReal))
  have hS_pos : 0 < S.toReal := ENNReal.toReal_pos hsh_pos.ne' hsh_top
  have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.2 hε
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε_pos (by positivity))
  have hδ_lt : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set t : ℝ := 1 - δ
  have ht0 : 0 < t := by linarith
  have ht1 : ENNReal.ofReal t < 1 := ENNReal.ofReal_lt_one.2 (by linarith)
  have hsub : shadow R (F : Set ι) ⊆ {x | ENNReal.ofReal t < height R F x} :=
    fun _ hx ↦ lt_of_lt_of_le ht1 (one_le_height_iff.2 hx)
  have hterm : ENNReal.ofReal t * S ≤ eLorentzNorm (height R F) 1 ∞ μ := by
    rw [eLorentzNorm_height_one_top]
    exact (mul_le_mul_right (measure_mono hsub) _).trans
      (le_biSup (fun s ↦ ENNReal.ofReal s * μ {x | ENNReal.ofReal s < height R F x}) ht0)
  have hδ_mul : ENNReal.ofReal δ * S ≤ ε := by
    have h1 : δ * S.toReal ≤ (ε : ℝ) := calc
      δ * S.toReal ≤ ((ε : ℝ) / (2 * S.toReal)) * S.toReal :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hS_pos.le
      _ = (ε : ℝ) / 2 := by field_simp
      _ ≤ (ε : ℝ) := by linarith
    calc ENNReal.ofReal δ * S
        = ENNReal.ofReal δ * ENNReal.ofReal S.toReal := by rw [ENNReal.ofReal_toReal hsh_top]
      _ = ENNReal.ofReal (δ * S.toReal) := (ENNReal.ofReal_mul hδ_pos.le).symm
      _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal h1
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  calc S = 1 * S := (one_mul S).symm
    _ = (ENNReal.ofReal t + ENNReal.ofReal δ) * S := by
        rw [← ENNReal.ofReal_add ht0.le hδ_pos.le, show t + δ = 1 by ring, ENNReal.ofReal_one]
    _ = ENNReal.ofReal t * S + ENNReal.ofReal δ * S := add_mul _ _ _
    _ ≤ eLorentzNorm (height R F) 1 ∞ μ + ε := add_le_add hterm hδ_mul

end WeakL1Height

section ExtraAPI

variable {α ι : Type*} [MeasurableSpace α]

theorem carlesonConstFinset_eq_zero_of_forall_zero {μ : Measure α} {R : ι → Set α}
    {s : Finset ι} (hz : ∀ i ∈ s, μ (R i) = 0) :
    carlesonConstFinset μ R s = 0 := by
  refine le_antisymm (iSup₂_le fun F hFs ↦ ?_) zero_le
  rw [Finset.mem_powerset] at hFs
  have hsum : ∑ i ∈ F, μ (R i) = 0 := Finset.sum_eq_zero fun i hi ↦ hz i (hFs hi)
  simp [avgHeight, hsum]

theorem avgHeight_singleton_of_pos {μ : Measure α} {R : ι → Set α} {i : ι}
    (hpos : 0 < μ (R i)) (hfin : μ (R i) ≠ ⊤) :
    avgHeight μ R {i} = 1 := by
  simp [avgHeight, ENNReal.div_self hpos.ne' hfin]

theorem isSparse_zero (μ : Measure α) (R : ι → Set α) : IsSparse μ R 0 :=
  ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const, fun _ ↦ by simp, fun _ ↦ by simp⟩

theorem isSparseFinset_zero (μ : Measure α) (R : ι → Set α) (s : Finset ι) :
    IsSparseFinset μ R s 0 :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ measurable_const, fun _ _ ↦ by simp, fun _ ↦ by simp⟩

theorem isSparse_of_exists_disjoint {μ : Measure α} {R : ι → Set α} {η : ℝ≥0∞}
    (E : ι → Set α) (hE_meas : ∀ i, MeasurableSet (E i)) (hE_sub : ∀ i, E i ⊆ R i)
    (hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j)) (hE_lb : ∀ i, η * μ (R i) ≤ μ (E i)) :
    IsSparse μ R η := by
  refine ⟨fun i ↦ (E i).indicator 1, fun i ↦ measurable_const.indicator (hE_meas i),
    fun i ↦ ?_, fun x ↦ ?_⟩
  · calc η * μ (R i) ≤ μ (E i) := hE_lb i
      _ = ∫⁻ x in E i, (1 : ℝ≥0∞) ∂μ := by simp
      _ = ∫⁻ x in E i ∩ R i, (1 : ℝ≥0∞) ∂μ := by rw [Set.inter_eq_left.2 (hE_sub i)]
      _ = ∫⁻ x in R i, (E i).indicator 1 x ∂μ := (setLIntegral_indicator (hE_meas i) 1).symm
  · by_cases hx : ∃ i, x ∈ E i
    · obtain ⟨i₀, hi₀⟩ := hx
      rw [tsum_eq_single i₀]
      · simp [indicator_of_mem hi₀]
      · intro j hj
        exact indicator_of_notMem (Set.disjoint_right.1 (hE_disj hj) hi₀) _
    · push Not at hx
      simp [indicator_of_notMem (hx _)]

theorem isSparseFinset_of_exists_disjoint {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    {η : ℝ≥0∞} (E : ι → Set α) (hE_meas : ∀ i ∈ s, MeasurableSet (E i))
    (hE_sub : ∀ i ∈ s, E i ⊆ R i) (hE_disj : (s : Set ι).PairwiseDisjoint E)
    (hE_lb : ∀ i ∈ s, η * μ (R i) ≤ μ (E i)) :
    IsSparseFinset μ R s η := by
  rw [isSparseFinset_iff_subtype]
  refine isSparse_of_exists_disjoint (fun i : s ↦ E i.1) (fun i ↦ hE_meas i.1 i.2)
    (fun i ↦ hE_sub i.1 i.2) ?_ (fun i ↦ hE_lb i.1 i.2)
  intro a b hab
  exact hE_disj a.2 b.2 (fun h ↦ hab (Subtype.ext h))

theorem HasMaximalRWT.mono {μ : Measure α} {R : ι → Set α} {η M₁ M₂ : ℝ≥0∞}
    (h : HasMaximalRWT μ R η M₁) (hM : M₁ ≤ M₂) : HasMaximalRWT μ R η M₂ :=
  fun E hE ↦ (h E hE).trans (mul_le_mul_left hM _)

theorem HasMaximalRWTFinset.mono {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    {η M₁ M₂ : ℝ≥0∞} (h : HasMaximalRWTFinset μ R s η M₁) (hM : M₁ ≤ M₂) :
    HasMaximalRWTFinset μ R s η M₂ :=
  fun E hE ↦ (h E hE).trans (mul_le_mul_left hM _)

theorem tsum_measure_le_carlesonConst_mul {μ : Measure α} {R : ι → Set α}
    (hfin : ∀ i, μ (R i) ≠ ⊤) (F : Set ι) :
    ∑' i : F, μ (R i.1) ≤ carlesonConst μ R * μ (shadow R F) := by
  classical
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun K ↦ ?_
  let K' : Finset ι := K.image Subtype.val
  have hsum : ∑ i ∈ K, μ (R i.1) = ∑ j ∈ K', μ (R j) := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact Subtype.ext hab
  have hsh : shadow R (K' : Set ι) ⊆ shadow R F := by
    intro x hx
    rw [mem_shadow] at hx ⊢
    rcases hx with ⟨j, hj, hxj⟩
    rw [Finset.mem_coe, Finset.mem_image] at hj
    rcases hj with ⟨a, _, rfl⟩
    exact ⟨a.1, a.2, hxj⟩
  calc ∑ i ∈ K, μ (R i.1)
      = ∑ j ∈ K', μ (R j) := hsum
    _ ≤ carlesonConst μ R * μ (shadow R (K' : Set ι)) :=
        sum_measure_le_carlesonConst_mul K' fun i _ ↦ hfin i
    _ ≤ carlesonConst μ R * μ (shadow R F) := mul_le_mul_right (measure_mono hsh) _

end ExtraAPI

end Papers.arxiv_2202_10267
