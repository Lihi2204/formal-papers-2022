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

public import Papers.arxiv_2202_10267.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# General Greedy Approximation Algorithm for Sparse Collections

This module formalizes Section 2 of Guillermo Rey,
*Greedy approximation algorithms for sparse collections* (`arXiv:2202.10267`),
constructing the general greedy selection algorithm (`approxCarlesonOrder`, `approxCarlesonConst`,
`approxCarlesonFun`) and proving that it approximates the finite Carleson constant
`carlesonConstFinset` up to the logarithmic factor `O(log (e + A))`.

## Main declarations

* `Papers.arxiv_2202_10267.generalSelectionFn`,
  `Papers.arxiv_2202_10267.general_selection_lemma`: single-step selection function `g_R` and
  selection lemma.
* `Papers.arxiv_2202_10267.approxCarlesonOrder`, `Papers.arxiv_2202_10267.approxCarlesonTail`,
  `Papers.arxiv_2202_10267.approxCarlesonLocalConst`,
  `Papers.arxiv_2202_10267.approxCarlesonConst`,
  `Papers.arxiv_2202_10267.approxCarlesonFun`: outputs of `ApproximateCarleson`.
* `Papers.arxiv_2202_10267.general_correctness_upper`,
  `Papers.arxiv_2202_10267.general_correctness`: logarithmic approximation theorem
  `A ≤ ‖ℰ‖_{Carleson(μ)} ≤ 4 A log(e + A)`.

## Source correspondence

Corresponds to `snippet.tex` (`arXiv:2202.10267`), Section 2:

* Lemma 2.1 (`snippet.tex:345-357`): `generalSelectionFn`, `general_selection_lemma`.
* Algorithm 1 (`ApproximateCarleson`, `snippet.tex:390-412`): `approxCarlesonOrder`,
  `approxCarlesonTail`, `approxCarlesonLocalConst`, `approxCarlesonConst`, `approxCarlesonFun`.
* Theorem 2.2 (`snippet.tex:421-427`): `general_correctness_upper`, `general_correctness`.

## Formalization Notes

* The paper's `0 / 0 = 0` convention (`snippet.tex:348`) matches `ℝ≥0∞` division, and the strict
  inequality in the proof of Lemma 2.1 only requires the weak Markov lower bound
  `μ(G) ≥ (1 / 2) μ(sh(ℰ))` since the sum over the nonempty collection is strictly bounded by
  `(2 Λ)⁻¹ ∑ μ(R)`.
* In `general_correctness` (Theorem 2.2), the non-degeneracy guard `hpos : ∃ i ∈ s, 0 < μ (R i)`
  is required for the lower bound `A ≤ carlesonConstFinset μ R s` because Algorithm 1 initializes
  `A = 1` (`snippet.tex:394`), whereas `carlesonConstFinset μ R s = 0` when `s = ∅` or every set
  has measure zero; `general_correctness_upper` holds unconditionally without `hpos`.
-/

public noncomputable section

namespace Papers.arxiv_2202_10267

open Filter MeasureTheory Set
open scoped ENNReal

section SelectionLemma

variable {α ι : Type*} [MeasurableSpace α]

/-- The selection function `g_R(x) = (1_{R i}(x) / h_s(x)) * 1_{h_s ≤ 2 Λ_μ(s)}(x)` at one step
of the general algorithm (using `ℝ≥0∞` division where `0 / 0 = 0`). -/
def generalSelectionFn (μ : Measure α) (R : ι → Set α) (s : Finset ι) (i : ι) (x : α) : ℝ≥0∞ :=
  (R i).indicator (1 : α → ℝ≥0∞) x / height R s x *
    ({y | height R s y ≤ 2 * avgHeight μ R s}).indicator (1 : α → ℝ≥0∞) x

theorem generalSelectionFn_def (μ : Measure α) (R : ι → Set α) (s : Finset ι) (i : ι) :
    generalSelectionFn μ R s i = fun x ↦
      (R i).indicator (1 : α → ℝ≥0∞) x / height R s x *
        ({y | height R s y ≤ 2 * avgHeight μ R s}).indicator (1 : α → ℝ≥0∞) x := by rfl

@[simp, grind =]
theorem generalSelectionFn_apply (μ : Measure α) (R : ι → Set α) (s : Finset ι) (i : ι)
    (x : α) :
    generalSelectionFn μ R s i x =
      (R i).indicator (1 : α → ℝ≥0∞) x / height R s x *
        ({y | height R s y ≤ 2 * avgHeight μ R s}).indicator (1 : α → ℝ≥0∞) x := by rfl

theorem measurable_generalSelectionFn (μ : Measure α) {R : ι → Set α} {s : Finset ι}
    (hR : ∀ j ∈ s, MeasurableSet (R j)) {i : ι} (hi : MeasurableSet (R i)) :
    Measurable (generalSelectionFn μ R s i) := by
  rw [generalSelectionFn_def]
  exact ((measurable_const.indicator hi).div (measurable_height hR)).mul
    (measurable_const.indicator (measurableSet_le (measurable_height hR) measurable_const))

theorem generalSelectionFn_eq_zero_of_notMem (μ : Measure α) (R : ι → Set α) (s : Finset ι)
    {i : ι} {x : α} (hx : x ∉ R i) :
    generalSelectionFn μ R s i x = 0 := by
  simp [indicator_of_notMem hx]

theorem generalSelectionFn_le_inv_height (μ : Measure α) (R : ι → Set α) (s : Finset ι)
    (i : ι) (x : α) :
    generalSelectionFn μ R s i x ≤ (height R s x)⁻¹ := by
  rw [generalSelectionFn_apply]
  have hi1 : (R i).indicator (1 : α → ℝ≥0∞) x ≤ 1 := by by_cases hx : x ∈ R i <;> simp [hx]
  have h1 : (R i).indicator (1 : α → ℝ≥0∞) x / height R s x ≤ (height R s x)⁻¹ := by
    rw [div_eq_mul_inv]; simpa only [one_mul] using mul_le_mul_left hi1 (height R s x)⁻¹
  have h2 : ({y | height R s y ≤ 2 * avgHeight μ R s}).indicator (1 : α → ℝ≥0∞) x ≤ 1 := by
    by_cases hle : height R s x ≤ 2 * avgHeight μ R s
    · rw [indicator_of_mem hle]; rfl
    · rw [indicator_of_notMem hle]; simp
  simpa only [mul_one] using mul_le_mul' h1 h2

private lemma mem_of_generalSelectionFn_ne_zero {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    {i : ι} {x : α} (hx : generalSelectionFn μ R s i x ≠ 0) :
    x ∈ R i ∧ height R s x ≤ 2 * avgHeight μ R s := by
  rw [generalSelectionFn_apply] at hx
  refine ⟨by_contra fun hnot ↦ hx (by simp [indicator_of_notMem hnot]), by_contra fun hnot ↦ ?_⟩
  have hnot' : x ∉ {y | height R s y ≤ 2 * avgHeight μ R s} := hnot
  rw [indicator_of_notMem hnot', mul_zero] at hx; exact hx rfl

private lemma sum_generalSelectionFn (μ : Measure α) (R : ι → Set α) (s : Finset ι) (x : α) :
    ∑ i ∈ s, generalSelectionFn μ R s i x =
      {y ∈ shadow R (s : Set ι) | height R s y ≤ 2 * avgHeight μ R s}.indicator
        (1 : α → ℝ≥0∞) x := by
  by_cases hx_sh : x ∈ shadow R (s : Set ι)
  · by_cases hle : height R s x ≤ 2 * avgHeight μ R s
    · have hxG : x ∈ {y ∈ shadow R (s : Set ι) | height R s y ≤ 2 * avgHeight μ R s} :=
        ⟨hx_sh, hle⟩
      have hind1 : ({y | height R s y ≤ 2 * avgHeight μ R s}).indicator (1 : α → ℝ≥0∞) x = 1 :=
        indicator_of_mem hle _
      rw [indicator_of_mem hxG]
      simp_rw [generalSelectionFn_apply, hind1, mul_one, div_eq_mul_inv, ← Finset.sum_mul,
        ← height_apply, ← div_eq_mul_inv]
      exact ENNReal.div_self
        (lt_of_lt_of_le zero_lt_one (one_le_height_iff.2 hx_sh)).ne' (height_ne_top R s x)
    · have hxG : x ∉ {y ∈ shadow R (s : Set ι) | height R s y ≤ 2 * avgHeight μ R s} :=
        fun h ↦ hle h.2
      have hle' : x ∉ {y | height R s y ≤ 2 * avgHeight μ R s} := hle
      rw [indicator_of_notMem hxG]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [generalSelectionFn_apply, indicator_of_notMem hle', mul_zero]
  · have hxG : x ∉ {y ∈ shadow R (s : Set ι) | height R s y ≤ 2 * avgHeight μ R s} :=
      fun h ↦ hx_sh h.1
    rw [indicator_of_notMem hxG]
    exact Finset.sum_eq_zero fun i hi ↦
      generalSelectionFn_eq_zero_of_notMem μ R s fun hxi ↦ hx_sh (subset_shadow hi hxi)

private lemma lintegral_generalSelectionFn (μ : Measure α) {R : ι → Set α} {s : Finset ι}
    {i : ι} (hi : MeasurableSet (R i)) :
    ∫⁻ x, generalSelectionFn μ R s i x ∂μ = ∫⁻ x in R i, generalSelectionFn μ R s i x ∂μ := by
  have hind : (R i).indicator (generalSelectionFn μ R s i) = generalSelectionFn μ R s i := by
    ext x; by_cases hx : x ∈ R i
    · simp [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, generalSelectionFn_eq_zero_of_notMem μ R s hx]
  rw [← lintegral_indicator hi, hind]

private lemma lintegral_finset_sum_ennreal (μ : Measure α) (s : Finset ι)
    {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (lintegral_add_left (hf a (Finset.mem_insert_self a t))
        fun x ↦ ∑ i ∈ t, f i x).trans
      (congrArg _ (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)))

private lemma sum_lt_sum_of_nonempty_ennreal {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ≥0∞} (hfg : ∀ i ∈ s, f i < g i) :
    ∑ i ∈ s, f i < ∑ i ∈ s, g i := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hfg a (Finset.mem_singleton_self a)
  | cons a t _ _ ih =>
    simp only [Finset.sum_cons]
    exact ENNReal.add_lt_add (hfg a (Finset.mem_cons_self a t))
      (ih fun b hb ↦ hfg b (Finset.mem_cons_of_mem hb))

/-- Lemma 2.1 (`snippet.tex:345-357`): for any nonempty finite collection of measurable sets
of finite measure, some `i ∈ s` captures at least `(2 Λ_μ(s))⁻¹ μ(R i)` of mass from `g_R`. -/
theorem general_selection_lemma {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (hs : s.Nonempty) (hR : ∀ i ∈ s, MeasurableSet (R i)) (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤) :
    ∃ i ∈ s, (2 * avgHeight μ R s)⁻¹ * μ (R i) ≤
      ∫⁻ x in R i, generalSelectionFn μ R s i x ∂μ := by
  by_cases hsh0 : μ (shadow R (s : Set ι)) = 0
  · obtain ⟨i, hi⟩ := hs
    have hμi : μ (R i) = 0 := le_antisymm ((measure_mono (subset_shadow hi)).trans hsh0.le) zero_le
    exact ⟨i, hi, by simp [hμi]⟩
  · have hpos : ∃ i ∈ s, 0 < μ (R i) := by
      by_contra! hzero
      exact hsh0 (le_antisymm ((measure_shadow_le_sum μ s).trans
        (Finset.sum_eq_zero fun i hi ↦ le_antisymm (hzero i hi) zero_le).le) zero_le)
    set Λ : ℝ≥0∞ := avgHeight μ R s
    have hΛ0 : Λ ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_avgHeight_of_pos hpos hfin)).ne'
    have hΛtop : Λ ≠ ⊤ := avgHeight_ne_top μ R s
    have hsh_top : μ (shadow R (s : Set ι)) ≠ ⊤ := (measure_shadow_lt_top hfin).ne
    let G : Set α := {x ∈ shadow R (s : Set ι) | height R s x ≤ 2 * Λ}
    let B : Set α := {x ∈ shadow R (s : Set ι) | 2 * Λ < height R s x}
    have hG_meas : MeasurableSet G := (measurableSet_shadow_finset s hR).inter
      (measurableSet_le (measurable_height hR) measurable_const)
    have hB_meas : MeasurableSet B := (measurableSet_shadow_finset s hR).inter
      (measurableSet_lt measurable_const (measurable_height hR))
    have hμ_sh : μ (shadow R (s : Set ι)) = μ G + μ B := by
      have hsh_eq : shadow R (s : Set ι) = G ∪ B := by
        ext x; simp only [G, B, mem_union, mem_sep_iff]
        exact ⟨fun hx ↦ (le_or_gt (height R s x) (2 * Λ)).elim (fun h ↦ Or.inl ⟨hx, h⟩)
          (fun h ↦ Or.inr ⟨hx, h⟩), fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1)⟩
      have hGB_disj : Disjoint G B := Set.disjoint_left.2 fun _ hG hB ↦ not_le_of_gt hB.2 hG.2
      rw [hsh_eq, measure_union hGB_disj hB_meas]
    have hB_le : μ B ≤ 2⁻¹ * μ (shadow R (s : Set ι)) := by
      have hmarkov : 2 * Λ * μ B ≤ Λ * μ (shadow R (s : Set ι)) := calc
        2 * Λ * μ B ≤ 2 * Λ * μ {x | 2 * Λ ≤ height R s x} := mul_le_mul_right
          (measure_mono fun _ hx ↦ by simp only [B, mem_sep_iff] at hx; exact le_of_lt hx.2) _
        _ ≤ ∫⁻ x, height R s x ∂μ := mul_meas_ge_le_lintegral₀ (measurable_height hR).aemeasurable _
        _ = Λ * μ (shadow R (s : Set ι)) := by
          rw [lintegral_height μ hR, avgHeight_mul_measure_shadow hfin]
      rw [mul_comm (2⁻¹ : ℝ≥0∞), ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
        (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top), mul_comm,
        ← ENNReal.mul_le_mul_iff_right hΛ0 hΛtop]
      calc Λ * (2 * μ B) = 2 * Λ * μ B := by ring
        _ ≤ Λ * μ (shadow R (s : Set ι)) := hmarkov
    have hB_top : μ B ≠ ⊤ := (lt_of_le_of_lt (measure_mono fun _ h ↦ by
      simp only [B, mem_sep_iff] at h; exact h.1) hsh_top.lt_top).ne
    have hG_ge : 2⁻¹ * μ (shadow R (s : Set ι)) ≤ μ G := by
      rw [← ENNReal.add_le_add_iff_right hB_top, ← hμ_sh]
      calc 2⁻¹ * μ (shadow R (s : Set ι)) + μ B
          ≤ 2⁻¹ * μ (shadow R (s : Set ι)) + 2⁻¹ * μ (shadow R (s : Set ι)) :=
            add_le_add le_rfl hB_le
        _ = μ (shadow R (s : Set ι)) := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    by_contra! hfail
    have hμG_lt : μ G < 2⁻¹ * μ (shadow R (s : Set ι)) := calc
      μ G = ∫⁻ x, G.indicator (1 : α → ℝ≥0∞) x ∂μ := by rw [lintegral_indicator hG_meas]; simp
      _ = ∫⁻ x, ∑ i ∈ s, generalSelectionFn μ R s i x ∂μ :=
          lintegral_congr fun x ↦ (sum_generalSelectionFn μ R s x).symm
      _ = ∑ i ∈ s, ∫⁻ x, generalSelectionFn μ R s i x ∂μ :=
          lintegral_finset_sum_ennreal μ s fun i hi ↦ measurable_generalSelectionFn μ hR (hR i hi)
      _ = ∑ i ∈ s, ∫⁻ x in R i, generalSelectionFn μ R s i x ∂μ :=
          Finset.sum_congr rfl fun i hi ↦ lintegral_generalSelectionFn μ (hR i hi)
      _ < ∑ i ∈ s, (2 * Λ)⁻¹ * μ (R i) := sum_lt_sum_of_nonempty_ennreal hs hfail
      _ = (2 * Λ)⁻¹ * (Λ * μ (shadow R (s : Set ι))) := by
          rw [← Finset.mul_sum, avgHeight_mul_measure_shadow hfin]
      _ = 2⁻¹ * μ (shadow R (s : Set ι)) := by
          rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
            ← mul_assoc Λ⁻¹ Λ, ENNReal.inv_mul_cancel hΛ0 hΛtop, one_mul, mul_comm 2⁻¹]
    exact not_lt_of_ge hG_ge hμG_lt

end SelectionLemma

section Algorithm

variable {α ι : Type*} [MeasurableSpace α]

private noncomputable def approxStep {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (hs : s.Nonempty) (hR : ∀ j ∈ s, MeasurableSet (R j)) (hfin : ∀ j ∈ s, μ (R j) ≠ ⊤) : ι :=
  (general_selection_lemma hs hR hfin).choose

private lemma approxStep_mem {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (hs : s.Nonempty) (hR : ∀ j ∈ s, MeasurableSet (R j)) (hfin : ∀ j ∈ s, μ (R j) ≠ ⊤) :
    approxStep hs hR hfin ∈ s :=
  (general_selection_lemma hs hR hfin).choose_spec.1

private lemma approxStep_spec {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (hs : s.Nonempty) (hR : ∀ j ∈ s, MeasurableSet (R j)) (hfin : ∀ j ∈ s, μ (R j) ≠ ⊤) :
    (2 * avgHeight μ R s)⁻¹ * μ (R (approxStep hs hR hfin)) ≤
      ∫⁻ x in R (approxStep hs hR hfin),
        generalSelectionFn μ R s (approxStep hs hR hfin) x ∂μ :=
  (general_selection_lemma hs hR hfin).choose_spec.2

/-- The removal order produced by `ApproximateCarleson` (Algorithm 1, `snippet.tex:390-412`) on a
finite collection `s : Finset ι`. Returns `[]` if any validity condition fails. -/
def approxCarlesonOrder (μ : Measure α) (R : ι → Set α) (s : Finset ι) : List ι :=
  let _ : DecidableEq ι := Classical.decEq ι
  let _ := Classical.propDecidable
  if h : s.Nonempty ∧ (∀ j ∈ s, MeasurableSet (R j)) ∧ (∀ j ∈ s, μ (R j) ≠ ⊤) then
    let i := approxStep h.1 h.2.1 h.2.2
    i :: approxCarlesonOrder μ R (s.erase i)
  else
    []
termination_by s.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (approxStep_mem h.1 h.2.1 h.2.2)

private lemma approxCarlesonOrder_of_valid {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (hs : s.Nonempty) (hR : ∀ j ∈ s, MeasurableSet (R j)) (hfin : ∀ j ∈ s, μ (R j) ≠ ⊤) :
    approxCarlesonOrder μ R s =
      approxStep hs hR hfin ::
        approxCarlesonOrder μ R
          (@Finset.erase _ (Classical.decEq ι) s (approxStep hs hR hfin)) := by
  rw [approxCarlesonOrder]
  split_ifs with h
  · rfl
  · exact absurd ⟨hs, hR, hfin⟩ h

private lemma approxCarlesonOrder_of_not_valid {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (h : ¬ (s.Nonempty ∧ (∀ j ∈ s, MeasurableSet (R j)) ∧ (∀ j ∈ s, μ (R j) ≠ ⊤))) :
    approxCarlesonOrder μ R s = [] := by
  rw [approxCarlesonOrder]; split_ifs; rfl

@[simp]
theorem approxCarlesonOrder_empty (μ : Measure α) (R : ι → Set α) :
    approxCarlesonOrder μ R ∅ = [] :=
  approxCarlesonOrder_of_not_valid (fun h ↦ Finset.not_nonempty_empty h.1)

private lemma approxCarlesonOrder_mem_imp {μ : Measure α} {R : ι → Set α} :
    ∀ s : Finset ι, ∀ {i : ι}, i ∈ approxCarlesonOrder μ R s → i ∈ s := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro i hi
    by_cases h : s.Nonempty ∧ (∀ j ∈ s, MeasurableSet (R j)) ∧ (∀ j ∈ s, μ (R j) ≠ ⊤)
    · rw [approxCarlesonOrder_of_valid h.1 h.2.1 h.2.2, List.mem_cons] at hi
      rcases hi with rfl | hi'
      · exact approxStep_mem h.1 h.2.1 h.2.2
      · let _ : DecidableEq ι := Classical.decEq ι
        exact Finset.erase_subset _ _
          (ih _ (Finset.erase_ssubset (approxStep_mem h.1 h.2.1 h.2.2)) hi')
    · rw [approxCarlesonOrder_of_not_valid h] at hi; simp at hi

theorem approxCarlesonOrder_nodup (μ : Measure α) (R : ι → Set α) (s : Finset ι) :
    (approxCarlesonOrder μ R s).Nodup := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases h : s.Nonempty ∧ (∀ j ∈ s, MeasurableSet (R j)) ∧ (∀ j ∈ s, μ (R j) ≠ ⊤)
    · rw [approxCarlesonOrder_of_valid h.1 h.2.1 h.2.2, List.nodup_cons]
      let _ : DecidableEq ι := Classical.decEq ι
      refine ⟨fun hmem ↦ (Finset.notMem_erase _ _) (approxCarlesonOrder_mem_imp _ hmem),
        ih _ (Finset.erase_ssubset (approxStep_mem h.1 h.2.1 h.2.2))⟩
    · rw [approxCarlesonOrder_of_not_valid h]; exact List.nodup_nil

theorem mem_approxCarlesonOrder_iff {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (hR : ∀ j ∈ s, MeasurableSet (R j)) (hfin : ∀ j ∈ s, μ (R j) ≠ ⊤) {i : ι} :
    i ∈ approxCarlesonOrder μ R s ↔ i ∈ s := by
  refine ⟨fun hi ↦ approxCarlesonOrder_mem_imp s hi, ?_⟩
  revert hR hfin i
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hRs hfins i hi
    have hs : s.Nonempty := ⟨i, hi⟩
    rw [approxCarlesonOrder_of_valid hs hRs hfins, List.mem_cons]
    by_cases heq : i = approxStep hs hRs hfins
    · exact Or.inl heq
    · let _ : DecidableEq ι := Classical.decEq ι
      exact Or.inr (ih _ (Finset.erase_ssubset (approxStep_mem hs hRs hfins))
        (fun j hj ↦ hRs j (Finset.erase_subset _ _ hj))
        (fun j hj ↦ hfins j (Finset.erase_subset _ _ hj)) (Finset.mem_erase.2 ⟨heq, hi⟩))

theorem approxCarlesonOrder_length {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (hR : ∀ j ∈ s, MeasurableSet (R j)) (hfin : ∀ j ∈ s, μ (R j) ≠ ⊤) :
    (approxCarlesonOrder μ R s).length = s.card := by
  classical
  have hfinset : (approxCarlesonOrder μ R s).toFinset = s := by
    ext i; rw [List.mem_toFinset, mem_approxCarlesonOrder_iff hR hfin]
  calc (approxCarlesonOrder μ R s).length
      = (approxCarlesonOrder μ R s).toFinset.card :=
        (List.toFinset_card_of_nodup (approxCarlesonOrder_nodup μ R s)).symm
    _ = s.card := by rw [hfinset]

private def listSuffixFrom [DecidableEq ι] (l : List ι) (i : ι) : List ι :=
  match l with
  | [] => []
  | a :: t => if a = i then a :: t else listSuffixFrom t i

private lemma mem_listSuffixFrom_imp [DecidableEq ι] {l : List ι} {i j : ι}
    (hj : j ∈ listSuffixFrom l i) : j ∈ l := by
  induction l with
  | nil => simp [listSuffixFrom] at hj
  | cons a t ih =>
    dsimp [listSuffixFrom] at hj
    split_ifs at hj
    · exact hj
    · exact List.mem_cons_of_mem a (ih hj)

private lemma self_mem_listSuffixFrom [DecidableEq ι] {l : List ι} {i : ι} (hi : i ∈ l) :
    i ∈ listSuffixFrom l i := by
  induction l with
  | nil => simp at hi
  | cons a t ih =>
    dsimp [listSuffixFrom]; split_ifs with heq
    · simp [heq]
    · exact ih ((List.mem_cons.1 hi).resolve_left (Ne.symm heq))

/-- The remaining subcollection `ℰ_{⪰ i}` at the moment `i` is removed by `ApproximateCarleson`. -/
def approxCarlesonTail (μ : Measure α) (R : ι → Set α) (s : Finset ι) (i : ι) : Finset ι :=
  let _ : DecidableEq ι := Classical.decEq ι
  (listSuffixFrom (approxCarlesonOrder μ R s) i).toFinset

theorem approxCarlesonTail_subset (μ : Measure α) (R : ι → Set α) (s : Finset ι) (i : ι) :
    approxCarlesonTail μ R s i ⊆ s := by
  intro j hj
  let _ : DecidableEq ι := Classical.decEq ι
  rw [approxCarlesonTail, List.mem_toFinset] at hj
  exact approxCarlesonOrder_mem_imp s (mem_listSuffixFrom_imp hj)

theorem mem_approxCarlesonTail_self {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (hR : ∀ j ∈ s, MeasurableSet (R j)) (hfin : ∀ j ∈ s, μ (R j) ≠ ⊤) {i : ι} (hi : i ∈ s) :
    i ∈ approxCarlesonTail μ R s i := by
  let _ : DecidableEq ι := Classical.decEq ι
  rw [approxCarlesonTail, List.mem_toFinset]
  exact self_mem_listSuffixFrom ((mem_approxCarlesonOrder_iff hR hfin).2 hi)

private lemma approxCarlesonTail_head {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (hs : s.Nonempty) (hR : ∀ j ∈ s, MeasurableSet (R j)) (hfin : ∀ j ∈ s, μ (R j) ≠ ⊤) :
    approxCarlesonTail μ R s (approxStep hs hR hfin) = s := by
  classical
  ext j
  let _ : DecidableEq ι := Classical.decEq ι
  rw [approxCarlesonTail, List.mem_toFinset, approxCarlesonOrder_of_valid hs hR hfin]
  dsimp [listSuffixFrom]
  split_ifs with heq
  · rw [← approxCarlesonOrder_of_valid hs hR hfin]; exact mem_approxCarlesonOrder_iff hR hfin
  · exact absurd rfl heq

private lemma approxCarlesonTail_of_ne {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (hs : s.Nonempty) (hR : ∀ j ∈ s, MeasurableSet (R j)) (hfin : ∀ j ∈ s, μ (R j) ≠ ⊤)
    {i : ι} (hne : i ≠ approxStep hs hR hfin) :
    approxCarlesonTail μ R s i =
      approxCarlesonTail μ R
        (@Finset.erase _ (Classical.decEq ι) s (approxStep hs hR hfin)) i := by
  classical
  ext j
  let _ : DecidableEq ι := Classical.decEq ι
  simp only [approxCarlesonTail, List.mem_toFinset]
  rw [approxCarlesonOrder_of_valid hs hR hfin]
  dsimp [listSuffixFrom]
  split_ifs with heq
  · exact absurd heq.symm hne
  · rfl

/-- The local average height `Λ_{R_i} = Λ_μ(ℰ_{⪰ i})` recorded when removing `i`. -/
def approxCarlesonLocalConst (μ : Measure α) (R : ι → Set α) (s : Finset ι) (i : ι) : ℝ≥0∞ :=
  avgHeight μ R (approxCarlesonTail μ R s i)

theorem approxCarlesonLocalConst_def (μ : Measure α) (R : ι → Set α) (s : Finset ι) (i : ι) :
    approxCarlesonLocalConst μ R s i = avgHeight μ R (approxCarlesonTail μ R s i) := by rfl

private noncomputable def maxAvgHeightTails (μ : Measure α) (R : ι → Set α) : List ι → ℝ≥0∞
  | [] => 1
  | a :: t =>
    let _ : DecidableEq ι := Classical.decEq ι
    max (avgHeight μ R (a :: t).toFinset) (maxAvgHeightTails μ R t)

/-- The constant `A` returned by `ApproximateCarleson` (Algorithm 1, `snippet.tex:390-412`). -/
def approxCarlesonConst (μ : Measure α) (R : ι → Set α) (s : Finset ι) : ℝ≥0∞ :=
  maxAvgHeightTails μ R (approxCarlesonOrder μ R s)

theorem approxCarlesonConst_empty (μ : Measure α) (R : ι → Set α) :
    approxCarlesonConst μ R ∅ = 1 := by
  simp [approxCarlesonConst, approxCarlesonOrder_empty, maxAvgHeightTails]

private lemma one_le_maxAvgHeightTails (μ : Measure α) (R : ι → Set α) (l : List ι) :
    1 ≤ maxAvgHeightTails μ R l := by
  induction l with | nil => simp [maxAvgHeightTails] | cons _ _ ih => exact le_max_of_le_right ih

theorem one_le_approxCarlesonConst (μ : Measure α) (R : ι → Set α) (s : Finset ι) :
    1 ≤ approxCarlesonConst μ R s :=
  one_le_maxAvgHeightTails μ R (approxCarlesonOrder μ R s)

private lemma maxAvgHeightTails_ne_top (μ : Measure α) (R : ι → Set α) (l : List ι) :
    maxAvgHeightTails μ R l ≠ ⊤ := by
  induction l with
  | nil => simp [maxAvgHeightTails]
  | cons _ _ ih => exact max_ne_top (avgHeight_ne_top μ R _) ih

theorem approxCarlesonConst_ne_top (μ : Measure α) (R : ι → Set α) (s : Finset ι) :
    approxCarlesonConst μ R s ≠ ⊤ :=
  maxAvgHeightTails_ne_top μ R (approxCarlesonOrder μ R s)

private lemma avgHeight_listSuffixFrom_le_maxAvgHeightTails [DecidableEq ι]
    (μ : Measure α) (R : ι → Set α) (l : List ι) (i : ι) :
    avgHeight μ R (listSuffixFrom l i).toFinset ≤ maxAvgHeightTails μ R l := by
  induction l with
  | nil => simp [listSuffixFrom, maxAvgHeightTails]
  | cons a t ih =>
    dsimp [listSuffixFrom, maxAvgHeightTails]
    split_ifs
    · have hfin : @List.toFinset _ ‹DecidableEq ι› (a :: t) =
          @List.toFinset _ (Classical.decEq ι) (a :: t) := by ext x; simp
      rw [hfin]; exact le_max_left _ _
    · exact ih.trans (le_max_right _ _)

theorem approxCarlesonLocalConst_le_approxCarlesonConst (μ : Measure α) (R : ι → Set α)
    (s : Finset ι) (i : ι) :
    approxCarlesonLocalConst μ R s i ≤ approxCarlesonConst μ R s := by
  let _ : DecidableEq ι := Classical.decEq ι
  exact avgHeight_listSuffixFrom_le_maxAvgHeightTails μ R (approxCarlesonOrder μ R s) i

/-- The selection function `f_{R_i} = g_{R_i}` assigned to `i` by `ApproximateCarleson`. -/
def approxCarlesonFun (μ : Measure α) (R : ι → Set α) (s : Finset ι) (i : ι) (x : α) : ℝ≥0∞ :=
  generalSelectionFn μ R (approxCarlesonTail μ R s i) i x

theorem approxCarlesonFun_def (μ : Measure α) (R : ι → Set α) (s : Finset ι) (i : ι) :
    approxCarlesonFun μ R s i =
      fun x ↦ generalSelectionFn μ R (approxCarlesonTail μ R s i) i x := by rfl

@[simp, grind =]
theorem approxCarlesonFun_apply (μ : Measure α) (R : ι → Set α) (s : Finset ι) (i : ι)
    (x : α) :
    approxCarlesonFun μ R s i x =
      generalSelectionFn μ R (approxCarlesonTail μ R s i) i x := by rfl

private lemma approxCarlesonConst_ge_erase {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (hs : s.Nonempty) (hR : ∀ j ∈ s, MeasurableSet (R j)) (hfin : ∀ j ∈ s, μ (R j) ≠ ⊤) :
    approxCarlesonConst μ R (@Finset.erase _ (Classical.decEq ι) s (approxStep hs hR hfin)) ≤
      approxCarlesonConst μ R s := by
  conv_rhs => rw [approxCarlesonConst, approxCarlesonOrder_of_valid hs hR hfin]
  exact le_max_right _ _

theorem approxCarlesonFun_integral_ge {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (hR : ∀ j ∈ s, MeasurableSet (R j)) (hfin : ∀ j ∈ s, μ (R j) ≠ ⊤) {i : ι} (hi : i ∈ s) :
    (2 * approxCarlesonConst μ R s)⁻¹ * μ (R i) ≤
      ∫⁻ x in R i, approxCarlesonFun μ R s i x ∂μ := by
  revert hR hfin hi
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hRs hfins hi
    have hs : s.Nonempty := ⟨i, hi⟩
    by_cases heq : i = approxStep hs hRs hfins
    · subst heq
      have hloc : avgHeight μ R s ≤ approxCarlesonConst μ R s := by
        calc avgHeight μ R s
            = approxCarlesonLocalConst μ R s (approxStep hs hRs hfins) := by
              rw [approxCarlesonLocalConst_def, approxCarlesonTail_head hs hRs hfins]
          _ ≤ approxCarlesonConst μ R s :=
              approxCarlesonLocalConst_le_approxCarlesonConst μ R s _
      have hinv : (2 * approxCarlesonConst μ R s)⁻¹ ≤ (2 * avgHeight μ R s)⁻¹ :=
        ENNReal.inv_le_inv' (by gcongr)
      calc (2 * approxCarlesonConst μ R s)⁻¹ * μ (R (approxStep hs hRs hfins))
          ≤ (2 * avgHeight μ R s)⁻¹ * μ (R (approxStep hs hRs hfins)) := by gcongr
        _ ≤ ∫⁻ x in R (approxStep hs hRs hfins),
              generalSelectionFn μ R s (approxStep hs hRs hfins) x ∂μ :=
            approxStep_spec hs hRs hfins
        _ = ∫⁻ x in R (approxStep hs hRs hfins),
              approxCarlesonFun μ R s (approxStep hs hRs hfins) x ∂μ := by
            simp only [approxCarlesonFun_apply, approxCarlesonTail_head hs hRs hfins]
    · let _ : DecidableEq ι := Classical.decEq ι
      set s' := s.erase (approxStep hs hRs hfins)
      have hih := ih s' (Finset.erase_ssubset (approxStep_mem hs hRs hfins))
        (fun j hj ↦ hRs j (Finset.erase_subset _ _ hj))
        (fun j hj ↦ hfins j (Finset.erase_subset _ _ hj)) (Finset.mem_erase.2 ⟨heq, hi⟩)
      have hinv : (2 * approxCarlesonConst μ R s)⁻¹ ≤ (2 * approxCarlesonConst μ R s')⁻¹ :=
        ENNReal.inv_le_inv' (by gcongr; exact approxCarlesonConst_ge_erase hs hRs hfins)
      calc (2 * approxCarlesonConst μ R s)⁻¹ * μ (R i)
          ≤ (2 * approxCarlesonConst μ R s')⁻¹ * μ (R i) := by gcongr
        _ ≤ ∫⁻ x in R i, approxCarlesonFun μ R s' i x ∂μ := hih
        _ = ∫⁻ x in R i, approxCarlesonFun μ R s i x ∂μ := by
            simp only [approxCarlesonFun_apply, approxCarlesonTail_of_ne hs hRs hfins heq, s']

theorem approxCarlesonConst_le_carlesonConstFinset {μ : Measure α} {R : ι → Set α}
    {s : Finset ι} (hfin : ∀ j ∈ s, μ (R j) ≠ ⊤) (hpos : ∃ i ∈ s, 0 < μ (R i)) :
    approxCarlesonConst μ R s ≤ carlesonConstFinset μ R s := by
  let _ : DecidableEq ι := Classical.decEq ι
  have hsub : ∀ l : List ι, (∀ j ∈ l, j ∈ s) →
      maxAvgHeightTails μ R l ≤ carlesonConstFinset μ R s := by
    intro l hl
    induction l with
    | nil => simpa [maxAvgHeightTails] using one_le_carlesonConstFinset hpos hfin
    | cons a t ih =>
      dsimp [maxAvgHeightTails]
      refine max_le (avgHeight_le_carlesonConstFinset fun j hj ↦ ?_) (ih fun j hj ↦ ?_)
      · rw [List.mem_toFinset] at hj; exact hl j hj
      · exact hl j (List.mem_cons_of_mem a hj)
  exact hsub (approxCarlesonOrder μ R s) fun j hj ↦ approxCarlesonOrder_mem_imp s hj

end Algorithm

section Correctness

variable {α ι : Type*} [MeasurableSpace α]

private lemma mem_listSuffixFrom_of_drop [DecidableEq ι] {l : List ι} {P : ι → Prop}
    [DecidablePred P] (hnodup : l.Nodup) :
    ∀ {k : ℕ} (hk : k < (l.filter P).length) {j : ι},
      j ∈ (l.filter P).drop k → j ∈ listSuffixFrom l ((l.filter P)[k]) := by
  induction l with
  | nil => intro k hk; simp at hk
  | cons a t ih =>
    intro k hk j hj
    rw [List.nodup_cons] at hnodup
    by_cases hPa : P a
    · have hflt : (a :: t).filter P = a :: t.filter P := by simp [hPa]
      cases k with
      | zero =>
        simp only [hflt, List.drop_zero, List.getElem_cons_zero, listSuffixFrom, ↓reduceIte]
          at hj ⊢
        exact (List.mem_cons.1 hj).elim (fun h ↦ h ▸ List.mem_cons_self)
          fun h ↦ List.mem_cons_of_mem a (List.mem_of_mem_filter h)
      | succ k' =>
        have hk' : k' < (t.filter P).length := by simpa [hflt] using hk
        have hne : a ≠ (t.filter P)[k'] := fun heq ↦
          hnodup.1 (heq ▸ List.mem_of_mem_filter (List.getElem_mem hk'))
        rw [show ((a :: t).filter P)[k' + 1] = (t.filter P)[k'] by simp [hflt]]
        dsimp [listSuffixFrom]
        split_ifs with heq
        · exact absurd heq hne
        · exact ih hnodup.2 hk' (by simpa [hflt] using hj)
    · have hflt : (a :: t).filter P = t.filter P := by simp [hPa]
      have hk' : k < (t.filter P).length := by simpa [hflt] using hk
      have hne : a ≠ (t.filter P)[k] := fun heq ↦
        hnodup.1 (heq ▸ List.mem_of_mem_filter (List.getElem_mem hk'))
      rw [show ((a :: t).filter P)[k] = (t.filter P)[k] by simp [hflt]]
      dsimp [listSuffixFrom]
      split_ifs with heq
      · exact absurd heq hne
      · exact ih hnodup.2 hk' (by simpa [hflt] using hj)

private lemma harmonic_le_two_log_exp_add {N : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hN : (N : ℝ) ≤ 2 * A) :
    (harmonic N : ℝ) ≤ 2 * Real.log (Real.exp 1 + A) := by
  have he_lt : Real.exp 1 < Real.exp 1 + A := lt_add_of_pos_right _ (by linarith)
  have hlog_ge : 1 ≤ Real.log (Real.exp 1 + A) :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he_lt.le)
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp only [harmonic_zero, Rat.cast_zero]; linarith
  · have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
    have h2A_pos : 0 < 2 * A := by linarith
    calc (harmonic N : ℝ) ≤ 1 + Real.log N := harmonic_le_one_add_log N
      _ ≤ 1 + Real.log (2 * A) := by gcongr
      _ = Real.log (Real.exp 1) + Real.log (2 * A) := by rw [Real.log_exp]
      _ = Real.log (Real.exp 1 * (2 * A)) := (Real.log_mul (Real.exp_pos 1).ne' h2A_pos.ne').symm
      _ ≤ Real.log ((Real.exp 1 + A) ^ 2) :=
          Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (Real.exp 1), sq_nonneg A])
      _ = 2 * Real.log (Real.exp 1 + A) := by rw [Real.log_pow]; norm_num

private lemma harmonic_nonneg_real (N : ℕ) : (0 : ℝ) ≤ harmonic N := by
  induction N with
  | zero => simp
  | succ N ih => rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]; positivity

private lemma sum_inv_range_eq_ofReal_harmonic (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (harmonic N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      ENNReal.ofReal_add (harmonic_nonneg_real N) (by positivity)]
    congr 1
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (Nat.succ_pos N)), ENNReal.ofReal_natCast]

private lemma list_sum_map_eq_sum_toFinset [DecidableEq ι] {l : List ι} (hl : l.Nodup)
    (f : ι → ℝ≥0∞) :
    (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa [List.mem_toFinset] using hl.1), ih hl.2]

private lemma list_sum_map_eq_sum_range (l : List ι) (f : ι → ℝ≥0∞) :
    (l.map f).sum = ∑ k ∈ Finset.range l.length,
      if hk : k < l.length then f (l[k]) else 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
    rw [add_comm (f a), ih]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp [hk, Nat.succ_lt_succ hk]

private lemma sum_approxCarlesonFun_le (μ : Measure α) (R : ι → Set α) {s : Finset ι}
    (hR : ∀ i ∈ s, MeasurableSet (R i)) (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤) (x : α) :
    ∑ i ∈ s, approxCarlesonFun μ R s i x ≤
      2 * ENNReal.ofReal (Real.log (Real.exp 1 + (approxCarlesonConst μ R s).toReal)) := by
  classical
  let _ : DecidableEq ι := Classical.decEq ι
  let b := (approxCarlesonOrder μ R s).filter fun j ↦ approxCarlesonFun μ R s j x ≠ 0
  have hb_nodup : b.Nodup := (approxCarlesonOrder_nodup μ R s).filter _
  have hsum_eq : ∑ i ∈ s, approxCarlesonFun μ R s i x =
      (b.map fun j ↦ approxCarlesonFun μ R s j x).sum := by
    rw [list_sum_map_eq_sum_toFinset hb_nodup]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro j hj; rw [List.mem_toFinset, List.mem_filter] at hj
      exact (mem_approxCarlesonOrder_iff hR hfin).1 hj.1
    · intro j hjs hjnot; by_contra hne
      exact hjnot (List.mem_toFinset.2 (List.mem_filter.2
        ⟨(mem_approxCarlesonOrder_iff hR hfin).2 hjs, by simpa using hne⟩))
  have htail_ge : ∀ (k : ℕ) (hk : k < b.length),
      ((b.length - k : ℕ) : ℝ≥0∞) ≤ height R (approxCarlesonTail μ R s (b[k])) x := by
    intro k hk
    have hdrop_sub : (b.drop k).toFinset ⊆ approxCarlesonTail μ R s (b[k]) := fun j hj ↦ by
      rw [approxCarlesonTail, List.mem_toFinset]
      exact mem_listSuffixFrom_of_drop (approxCarlesonOrder_nodup μ R s) hk
        (List.mem_toFinset.1 hj)
    have hdrop_mem_R : ∀ j ∈ (b.drop k).toFinset, x ∈ R j := fun j hj ↦ by
      have hjb := List.mem_of_mem_drop (List.mem_toFinset.1 hj)
      exact (mem_of_generalSelectionFn_ne_zero (by simpa [b] using (List.mem_filter.1 hjb).2)).1
    calc ((b.length - k : ℕ) : ℝ≥0∞)
        = ((b.drop k).length : ℝ≥0∞) := by rw [List.length_drop]
      _ = ((b.drop k).toFinset.card : ℝ≥0∞) := by rw [List.toFinset_card_of_nodup hb_nodup.drop]
      _ = ∑ _j ∈ (b.drop k).toFinset, (1 : ℝ≥0∞) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ j ∈ (b.drop k).toFinset, (R j).indicator (1 : α → ℝ≥0∞) x :=
          Finset.sum_congr rfl fun j hj ↦ by rw [indicator_of_mem (hdrop_mem_R j hj)]; rfl
      _ ≤ ∑ j ∈ approxCarlesonTail μ R s (b[k]), (R j).indicator (1 : α → ℝ≥0∞) x :=
          Finset.sum_le_sum_of_subset hdrop_sub
      _ = height R (approxCarlesonTail μ R s (b[k])) x := (height_apply _ _ _).symm
  have hN_le : (b.length : ℝ) ≤ 2 * (approxCarlesonConst μ R s).toReal := by
    rcases Nat.eq_zero_or_pos b.length with h0 | hpos
    · simp only [h0, Nat.cast_zero]; positivity
    · have hb0_ne : approxCarlesonFun μ R s (b[0]) x ≠ 0 := by
        simpa [b] using (List.mem_filter.1 (List.getElem_mem hpos)).2
      have hb_enn : (b.length : ℝ≥0∞) ≤ 2 * approxCarlesonConst μ R s := calc
        (b.length : ℝ≥0∞) = ((b.length - 0 : ℕ) : ℝ≥0∞) := by simp
        _ ≤ height R (approxCarlesonTail μ R s (b[0])) x := htail_ge 0 hpos
        _ ≤ 2 * approxCarlesonLocalConst μ R s (b[0]) :=
            (mem_of_generalSelectionFn_ne_zero hb0_ne).2
        _ ≤ 2 * approxCarlesonConst μ R s :=
            mul_le_mul_right (approxCarlesonLocalConst_le_approxCarlesonConst μ R s _) 2
      have htoReal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (approxCarlesonConst_ne_top μ R s)) hb_enn
      simpa [ENNReal.toReal_mul] using htoReal
  have hmap_sum : (b.map fun j ↦ approxCarlesonFun μ R s j x).sum ≤
      ∑ k ∈ Finset.range b.length, ((b.length - k : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [list_sum_map_eq_sum_range]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; simp only [hk, ↓reduceDIte]
    exact (generalSelectionFn_le_inv_height μ R _ _ _).trans (ENNReal.inv_le_inv' (htail_ge k hk))
  have hreflect : ∑ k ∈ Finset.range b.length, ((b.length - k : ℕ) : ℝ≥0∞)⁻¹ =
      ∑ k ∈ Finset.range b.length, ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have hcongr : ∑ k ∈ Finset.range b.length, ((b.length - k : ℕ) : ℝ≥0∞)⁻¹ =
        ∑ k ∈ Finset.range b.length, ((b.length - 1 - k + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_range] at hk; congr 2; omega
    rw [hcongr]
    exact Finset.sum_range_reflect (fun k ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) b.length
  have hA_real : 1 ≤ (approxCarlesonConst μ R s).toReal := by
    simpa using ENNReal.toReal_mono (approxCarlesonConst_ne_top μ R s)
      (one_le_approxCarlesonConst μ R s)
  calc ∑ i ∈ s, approxCarlesonFun μ R s i x
      = (b.map fun j ↦ approxCarlesonFun μ R s j x).sum := hsum_eq
    _ ≤ ∑ k ∈ Finset.range b.length, ((b.length - k : ℕ) : ℝ≥0∞)⁻¹ := hmap_sum
    _ = ∑ k ∈ Finset.range b.length, ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := hreflect
    _ = ENNReal.ofReal (harmonic b.length : ℝ) := sum_inv_range_eq_ofReal_harmonic b.length
    _ ≤ ENNReal.ofReal (2 * Real.log (Real.exp 1 + (approxCarlesonConst μ R s).toReal)) :=
        ENNReal.ofReal_le_ofReal (harmonic_le_two_log_exp_add hA_real hN_le)
    _ = 2 * ENNReal.ofReal (Real.log (Real.exp 1 + (approxCarlesonConst μ R s).toReal)) := by
        rw [ENNReal.ofReal_mul (by norm_num)]; simp

/-- Upper half of Theorem 2.2 (`snippet.tex:421-427`, unconditional on nonzero measure). -/
theorem general_correctness_upper {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (hR : ∀ i ∈ s, MeasurableSet (R i)) (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤) :
    carlesonConstFinset μ R s ≤
      4 * approxCarlesonConst μ R s *
        ENNReal.ofReal (Real.log (Real.exp 1 + (approxCarlesonConst μ R s).toReal)) := by
  set A := approxCarlesonConst μ R s
  set L := ENNReal.ofReal (Real.log (Real.exp 1 + A.toReal))
  have hA0 : A ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_approxCarlesonConst μ R s)).ne'
  have hAtop : A ≠ ⊤ := approxCarlesonConst_ne_top μ R s
  have hL0 : L ≠ 0 := by
    have hA_real : 1 ≤ A.toReal := by
      simpa using ENNReal.toReal_mono hAtop (one_le_approxCarlesonConst μ R s)
    have hlog : 1 ≤ Real.log (Real.exp 1 + A.toReal) := (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (by linarith)))
    exact (lt_of_lt_of_le zero_lt_one (by simpa [L] using ENNReal.ofReal_le_ofReal hlog)).ne'
  have h2L0 : 2 * L ≠ 0 := mul_ne_zero (by norm_num) hL0
  have h2Ltop : 2 * L ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
  let φ : ι → α → ℝ≥0∞ := fun i x ↦ approxCarlesonFun μ R s i x / (2 * L)
  have hsp : IsSparseFinset μ R s (4 * A * L)⁻¹ := by
    rw [isSparseFinset_iff]
    refine ⟨φ, fun i hi ↦ ?_, fun i hi ↦ ?_, fun x ↦ ?_⟩
    · exact (measurable_generalSelectionFn μ
        (fun j hj ↦ hR j (approxCarlesonTail_subset μ R s i hj)) (hR i hi)).div_const _
    · have hmeas_f : Measurable (approxCarlesonFun μ R s i) := measurable_generalSelectionFn μ
        (fun j hj ↦ hR j (approxCarlesonTail_subset μ R s i hj)) (hR i hi)
      have hint_div : ∫⁻ x in R i, φ i x ∂μ =
          (∫⁻ x in R i, approxCarlesonFun μ R s i x ∂μ) / (2 * L) := by
        simp only [φ, div_eq_mul_inv]; exact lintegral_mul_const _ hmeas_f
      have hinv_eq : (4 * A * L)⁻¹ = (2 * A)⁻¹ * (2 * L)⁻¹ := by
        rw [show 4 * A * L = (2 * A) * (2 * L) by ring, ENNReal.mul_inv
          (Or.inl (mul_ne_zero (by norm_num) hA0))
          (Or.inl (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hAtop)), mul_comm]
      rw [hint_div, hinv_eq, div_eq_mul_inv, mul_assoc, mul_comm (2 * L)⁻¹, ← mul_assoc]
      exact mul_le_mul_left (approxCarlesonFun_integral_ge hR hfin hi) _
    · calc ∑ i ∈ s, φ i x
          = (∑ i ∈ s, approxCarlesonFun μ R s i x) * (2 * L)⁻¹ := by
            simp only [φ, div_eq_mul_inv, Finset.sum_mul]
        _ ≤ (2 * L) * (2 * L)⁻¹ := mul_le_mul_left (sum_approxCarlesonFun_le μ R hR hfin x) _
        _ = 1 := ENNReal.mul_inv_cancel h2L0 h2Ltop
  have hle := carlesonConstFinset_le_inv_of_isSparseFinset hR hfin
    (ENNReal.inv_ne_zero.2
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hAtop) ENNReal.ofReal_ne_top))
    (ENNReal.inv_ne_top.2 (mul_ne_zero (mul_ne_zero (by norm_num) hA0) hL0)) hsp
  simpa only [inv_inv] using hle

/-- Theorem 2.2 (`snippet.tex:421-427`): on any finite measurable collection with finite measures
and at least one positive-measure set, `ApproximateCarleson` approximates `carlesonConstFinset`
within the factor `4 log(e + A)`. -/
theorem general_correctness {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (hR : ∀ i ∈ s, MeasurableSet (R i)) (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤)
    (hpos : ∃ i ∈ s, 0 < μ (R i)) :
    approxCarlesonConst μ R s ≤ carlesonConstFinset μ R s ∧
      carlesonConstFinset μ R s ≤
        4 * approxCarlesonConst μ R s *
          ENNReal.ofReal (Real.log (Real.exp 1 + (approxCarlesonConst μ R s).toReal)) :=
  ⟨approxCarlesonConst_le_carlesonConstFinset hfin hpos, general_correctness_upper hR hfin⟩

end Correctness

end Papers.arxiv_2202_10267
