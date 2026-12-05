module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Farida Kachapova and Ilias Kachapov, "Formalizing Elements of Probabilistic Mechanics",
arXiv:2203.01390 (v1, 2022-03-02), https://arxiv.org/abs/2203.01390. Original paper copyright (c)
2022 Farida Kachapova and Ilias Kachapov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2203_01390.Defs

/-!
# Premeasure on the Event Algebra and Trajectory Probability Space

This module constructs the step probability mass functions `stepPMF`, the infinite-product
trajectory probability measure `trajProbMeasure` on `ℕ → Fin 7`, the real-valued plane weight
`planeWeight` and `planePremeasure`, and the additive premeasure `premeasure` on `eventAlgebra`,
establishing agreement and uniqueness on `(ℕ → Fin 7, eventSigma)`.

## Main declarations

- `Papers.arxiv_2203_01390.planeWeight`, `Papers.arxiv_2203_01390.planePremeasure`: finite
  product weight for prefix planes.
- `Papers.arxiv_2203_01390.stepPMF`, `Papers.arxiv_2203_01390.trajProbMeasure`: single-step
  distributions on `Fin 7` and the infinite product probability measure `Measure.infinitePi` on
  `ℕ → Fin 7`.
- `Papers.arxiv_2203_01390.planePremeasure_eq_sum_of_iUnion`,
  `Papers.arxiv_2203_01390.sum_planePremeasure_eq_of_iUnion_eq`: finite additivity of
  `planePremeasure` on disjoint plane covers and independence of decomposition.
- `Papers.arxiv_2203_01390.premeasure`: well-defined real-valued premeasure on `eventAlgebra`
  (`premeasure_eq_trajProbMeasure_real`, `premeasure_iInter_hyperplane`).
- `Papers.arxiv_2203_01390.trajProbMeasure_eq_premeasure`,
  `Papers.arxiv_2203_01390.eq_trajProbMeasure_of_eq_premeasure`,
  `Papers.arxiv_2203_01390.trajProbMeasure_iInter_hyperplane`: extension, uniqueness, and
  coordinate-independence product formulas for `trajProbMeasure`.

## Source correspondence

Formalized from `arXiv:2203.01390v1` (`Ilias12.tex`, Sections 2.2.2
and 2.2.3):

- Notation 2.9 and : `planeWeight`, `planePremeasure`, `stepPMF`,
  `trajProbMeasure`.
- : `planePremeasure_eq_sum_of_iUnion`.
- : `sum_planePremeasure_eq_of_iUnion_eq`.
- Definition 2.13: `premeasure` and its API (`premeasure_empty`, `premeasure_eq_sum_of_iUnion`,
  `premeasure_eq_trajProbMeasure_real`, `premeasure_plane`, `premeasure_hyperplane`,
  `premeasure_univ`, `premeasure_nonneg`, `premeasure_le_one`, `premeasure_union_of_disjoint`).
- : `premeasure_iInter_hyperplane`.
- Section 2.2.3 and : `trajProbMeasure_real_eq_premeasure`,
  `trajProbMeasure_eq_premeasure`, `eq_trajProbMeasure_of_eq_premeasure`,
  `eq_trajProbMeasure_of_eq_premeasure_eventSigma`, `trajProbMeasure_real_iInter_hyperplane`,
  `trajProbMeasure_iInter_hyperplane`.

## Formalization Notes

None.
-/

@[expose] public section

open Function MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2203_01390

/-! ### Plane weights and plane premeasure -/

/-- The finite product weight $\prod_{k=0}^n p_k(\mathrm{code}(k))$ associated with a prefix
code `code : Fin (n + 1) → Fin 7`. -/
noncomputable def planeWeight (p : ℕ → Fin 7 → ℝ) {n : ℕ} (code : Fin (n + 1) → Fin 7) : ℝ :=
  ∏ k : Fin (n + 1), p k.1 (code k)

/-- Definitional unfolding of `planeWeight`. -/
theorem planeWeight_def (p : ℕ → Fin 7 → ℝ) {n : ℕ} (code : Fin (n + 1) → Fin 7) :
    planeWeight p code = ∏ k : Fin (n + 1), p k.1 (code k) :=
  rfl

/-- `planeWeight p code` is nonnegative whenever all transition weights `p n i` are nonnegative. -/
theorem planeWeight_nonneg {p : ℕ → Fin 7 → ℝ} (hp_nonneg : ∀ n i, 0 ≤ p n i)
    {n : ℕ} (code : Fin (n + 1) → Fin 7) :
    0 ≤ planeWeight p code :=
  Finset.prod_nonneg fun k _ ↦ hp_nonneg k.1 (code k)

private lemma planeWeight_eq_of_plane_eq (p : ℕ → Fin 7 → ℝ) {n₁ n₂ : ℕ}
    {c₁ : Fin (n₁ + 1) → Fin 7} {c₂ : Fin (n₂ + 1) → Fin 7}
    (h : plane c₁ = plane c₂) :
    planeWeight p c₁ = planeWeight p c₂ := by
  obtain rfl : n₁ = n₂ := eq_of_plane_eq_plane h
  rw [plane_eq_plane_iff_of_eq.mp h]

/-- The premeasure assigned to a subset `D : Set (ℕ → Fin 7)`: `planeWeight p (planeCode hD)`
when `D` is a plane, and `0` otherwise. -/
noncomputable def planePremeasure (p : ℕ → Fin 7 → ℝ) (D : Set (ℕ → Fin 7)) : ℝ := by
  classical
  exact if hD : IsPlane D then planeWeight p (planeCode hD) else 0

/-- Definitional unfolding of `planePremeasure`. -/
theorem planePremeasure_def (p : ℕ → Fin 7 → ℝ) (D : Set (ℕ → Fin 7))
    [Decidable (IsPlane D)] :
    planePremeasure p D = if hD : IsPlane D then planeWeight p (planeCode hD) else 0 := by
  by_cases hD : IsPlane D
  · rw [planePremeasure, dite_eq_left hD, dite_eq_left hD]
  · rw [planePremeasure, dite_eq_right hD, dite_eq_right hD]

/-- Evaluating `planePremeasure p` on a plane `D` yields `planeWeight p (planeCode hD)`. -/
theorem planePremeasure_of_isPlane (p : ℕ → Fin 7 → ℝ) {D : Set (ℕ → Fin 7)}
    (hD : IsPlane D) :
    planePremeasure p D = planeWeight p (planeCode hD) := by
  classical
  rw [planePremeasure_def, dite_eq_left hD]

/-- Evaluating `planePremeasure p` on a non-plane yields `0`. -/
theorem planePremeasure_of_not_isPlane (p : ℕ → Fin 7 → ℝ) {D : Set (ℕ → Fin 7)}
    (hD : ¬ IsPlane D) :
    planePremeasure p D = 0 := by
  classical
  rw [planePremeasure_def, dite_eq_right hD]

/-- Evaluating `planePremeasure p` on `plane code` gives `planeWeight p code`. -/
@[simp, grind =]
theorem planePremeasure_plane (p : ℕ → Fin 7 → ℝ) {n : ℕ} (code : Fin (n + 1) → Fin 7) :
    planePremeasure p (plane code) = planeWeight p code := by
  have hD : IsPlane (plane code) := isPlane_plane code
  rw [planePremeasure_of_isPlane p hD]
  exact planeWeight_eq_of_plane_eq p (plane_planeCode hD)

/-- `planePremeasure p` assigns `0` to the empty set. -/
@[simp]
theorem planePremeasure_empty (p : ℕ → Fin 7 → ℝ) :
    planePremeasure p ∅ = 0 := by
  refine planePremeasure_of_not_isPlane p ?_
  intro hD
  exact hD.nonempty.ne_empty rfl

/-- `planePremeasure p D` is nonnegative whenever all transition weights `p n i` are
nonnegative. -/
theorem planePremeasure_nonneg {p : ℕ → Fin 7 → ℝ} (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (D : Set (ℕ → Fin 7)) :
    0 ≤ planePremeasure p D := by
  classical
  by_cases hD : IsPlane D
  · rw [planePremeasure_of_isPlane p hD]
    exact planeWeight_nonneg hp_nonneg _
  · rw [planePremeasure_of_not_isPlane p hD]

/-! ### Step PMF and trajectory probability measure -/

/-- The single-step probability mass function on `Fin 7` at step `n`, assigning mass
`ENNReal.ofReal (p n i)` to each direction `i : Fin 7`. -/
noncomputable def stepPMF (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) (n : ℕ) : PMF (Fin 7) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (p n i)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp_nonneg n i), hp_sum n, ENNReal.ofReal_one]

/-- Evaluation of `stepPMF p hp_nonneg hp_sum n` at `i : Fin 7`. -/
@[simp, grind =]
theorem stepPMF_apply (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) (n : ℕ) (i : Fin 7) :
    stepPMF p hp_nonneg hp_sum n i = ENNReal.ofReal (p n i) :=
  rfl

/-- Converting `stepPMF p hp_nonneg hp_sum n i` back to `ℝ` recovers `p n i`. -/
theorem toReal_stepPMF (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) (n : ℕ) (i : Fin 7) :
    (stepPMF p hp_nonneg hp_sum n i).toReal = p n i := by
  rw [stepPMF_apply, ENNReal.toReal_ofReal (hp_nonneg n i)]

/-- The infinite-product probability measure on trajectory space `ℕ → Fin 7` whose `n`-th
coordinate has distribution `(stepPMF p hp_nonneg hp_sum n).toMeasure`. -/
noncomputable def trajProbMeasure (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) : Measure (ℕ → Fin 7) :=
  Measure.infinitePi fun n ↦ (stepPMF p hp_nonneg hp_sum n).toMeasure

/-- Definitional unfolding of `trajProbMeasure`. -/
theorem trajProbMeasure_def (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) :
    trajProbMeasure p hp_nonneg hp_sum =
      Measure.infinitePi fun n ↦ (stepPMF p hp_nonneg hp_sum n).toMeasure :=
  rfl

/-- `trajProbMeasure p hp_nonneg hp_sum` is a probability measure on `ℕ → Fin 7`. -/
instance instIsProbabilityMeasureTrajProbMeasure (p : ℕ → Fin 7 → ℝ)
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) :
    IsProbabilityMeasure (trajProbMeasure p hp_nonneg hp_sum) := by
  rw [trajProbMeasure_def]
  infer_instance

/-- The `trajProbMeasure` mass of a prefix plane `plane code` is
`ENNReal.ofReal (planeWeight p code)`. -/
theorem trajProbMeasure_plane (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) {n : ℕ} (code : Fin (n + 1) → Fin 7) :
    trajProbMeasure p hp_nonneg hp_sum (plane code) = ENNReal.ofReal (planeWeight p code) := by
  rw [trajProbMeasure_def, plane_eq_wordCylinder, MeasureTheory.infinitePi_wordCylinder]
  let e : Fin (List.ofFn code).length ≃ Fin (n + 1) := finCongr List.length_ofFn
  have heq :
      (∏ i : Fin (List.ofFn code).length,
          (stepPMF p hp_nonneg hp_sum i.1).toMeasure {(List.ofFn code)[i.1]'i.2}) =
        ∏ k : Fin (n + 1), ENNReal.ofReal (p k.1 (code k)) := by
    refine Fintype.prod_equiv e _ _ fun i ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), stepPMF_apply]
    simp only [List.getElem_ofFn, e, finCongr_apply, Fin.val_cast]
    rfl
  rw [heq, planeWeight_def, ← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ hp_nonneg k.1 (code k)]

/-- The real-valued `trajProbMeasure` mass of `plane code` equals `planeWeight p code`. -/
theorem trajProbMeasure_real_plane (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) {n : ℕ} (code : Fin (n + 1) → Fin 7) :
    (trajProbMeasure p hp_nonneg hp_sum).real (plane code) = planeWeight p code := by
  rw [Measure.real, trajProbMeasure_plane,
    ENNReal.toReal_ofReal (planeWeight_nonneg hp_nonneg code)]

/-- On any plane `D`, the real-valued `trajProbMeasure` mass agrees with `planePremeasure p D`. -/
theorem trajProbMeasure_real_isPlane (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) {D : Set (ℕ → Fin 7)} (hD : IsPlane D) :
    (trajProbMeasure p hp_nonneg hp_sum).real D = planePremeasure p D := by
  obtain ⟨n, code, rfl⟩ := hD
  rw [trajProbMeasure_real_plane, planePremeasure_plane]

/-! ### Additivity on disjoint plane covers and the premeasure on `eventAlgebra` -/

/-- If a plane `D` equals a finite union of pairwise disjoint planes `D_fam j`, then
`planePremeasure p D = ∑ j, planePremeasure p (D_fam j)`. -/
theorem planePremeasure_eq_sum_of_iUnion {p : ℕ → Fin 7 → ℝ}
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    {D : Set (ℕ → Fin 7)} (hD : IsPlane D)
    {k : ℕ} {D_fam : Fin (k + 1) → Set (ℕ → Fin 7)}
    (hD_fam : ∀ j, IsPlane (D_fam j)) (hdisj : Pairwise (Disjoint on D_fam))
    (hu : D = ⋃ j, D_fam j) :
    planePremeasure p D = ∑ j : Fin (k + 1), planePremeasure p (D_fam j) := by
  rw [← trajProbMeasure_real_isPlane p hp_nonneg hp_sum hD, hu,
    measureReal_iUnion_fintype hdisj fun j ↦ (hD_fam j).measurableSet]
  exact Finset.sum_congr rfl fun j _ ↦ trajProbMeasure_real_isPlane p hp_nonneg hp_sum (hD_fam j)

/-- Any two finite pairwise-disjoint plane decompositions of the same set have equal total
`planePremeasure`. -/
theorem sum_planePremeasure_eq_of_iUnion_eq {p : ℕ → Fin 7 → ℝ}
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    {n m : ℕ} {D : Fin (n + 1) → Set (ℕ → Fin 7)} {D' : Fin (m + 1) → Set (ℕ → Fin 7)}
    (hD : ∀ j, IsPlane (D j)) (hD' : ∀ k, IsPlane (D' k))
    (hdisj : Pairwise (Disjoint on D)) (hdisj' : Pairwise (Disjoint on D'))
    (hu : (⋃ j, D j) = ⋃ k, D' k) :
    ∑ j : Fin (n + 1), planePremeasure p (D j) =
      ∑ k : Fin (m + 1), planePremeasure p (D' k) := by
  calc
    ∑ j : Fin (n + 1), planePremeasure p (D j)
      = ∑ j : Fin (n + 1), (trajProbMeasure p hp_nonneg hp_sum).real (D j) :=
        Finset.sum_congr rfl fun j _ ↦ (trajProbMeasure_real_isPlane p hp_nonneg hp_sum (hD j)).symm
    _ = (trajProbMeasure p hp_nonneg hp_sum).real (⋃ j, D j) :=
        (measureReal_iUnion_fintype hdisj fun j ↦ (hD j).measurableSet).symm
    _ = (trajProbMeasure p hp_nonneg hp_sum).real (⋃ k, D' k) := by rw [hu]
    _ = ∑ k : Fin (m + 1), (trajProbMeasure p hp_nonneg hp_sum).real (D' k) :=
        measureReal_iUnion_fintype hdisj' fun k ↦ (hD' k).measurableSet
    _ = ∑ k : Fin (m + 1), planePremeasure p (D' k) :=
        Finset.sum_congr rfl fun k _ ↦ trajProbMeasure_real_isPlane p hp_nonneg hp_sum (hD' k)

/-- Every set in `eventAlgebra` is measurable with respect to the product $\sigma$-algebra on
`ℕ → Fin 7`. -/
@[measurability]
theorem measurableSet_of_mem_eventAlgebra {A : Set (ℕ → Fin 7)} (hA : A ∈ eventAlgebra) :
    MeasurableSet A := by
  have heq : eventSigma = MeasurableSpace.pi := eventSigma_eq_pi
  exact heq ▸ MeasurableSpace.measurableSet_generateFrom hA

/-- The premeasure on `eventAlgebra`: `0` on `∅` (and outside `eventAlgebra`), and the sum of
`planePremeasure p` over a finite pairwise-disjoint plane decomposition for nonempty elements of
`eventAlgebra`. -/
noncomputable def premeasure (p : ℕ → Fin 7 → ℝ) (A : Set (ℕ → Fin 7)) : ℝ := by
  classical
  exact if hA : A ∈ eventAlgebra then
    if hne : A = ∅ then 0
    else
      let h :=
        (eq_empty_or_exists_pairwise_disjoint_iUnion_plane_of_mem_eventAlgebra hA).resolve_left hne
      ∑ j : Fin (h.choose + 1), planePremeasure p (h.choose_spec.choose j)
  else 0

/-- `premeasure p` assigns `0` to the empty set. -/
@[simp]
theorem premeasure_empty (p : ℕ → Fin 7 → ℝ) :
    premeasure p ∅ = 0 := by
  classical
  simp [premeasure, isSetAlgebra_eventAlgebra.empty_mem]

/-- Outside `eventAlgebra`, `premeasure p` evaluates to `0`. -/
theorem premeasure_of_notMem (p : ℕ → Fin 7 → ℝ) {A : Set (ℕ → Fin 7)} (hA : A ∉ eventAlgebra) :
    premeasure p A = 0 := by
  classical
  simp [premeasure, hA]

/-- If `A` is a finite union of pairwise disjoint planes `D j`, then `premeasure p A` equals
`∑ j, planePremeasure p (D j)`. -/
theorem premeasure_eq_sum_of_iUnion {p : ℕ → Fin 7 → ℝ}
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    {k : ℕ} {D : Fin (k + 1) → Set (ℕ → Fin 7)}
    (hD : ∀ j, IsPlane (D j)) (hdisj : Pairwise (Disjoint on D))
    {A : Set (ℕ → Fin 7)} (hu : A = ⋃ j, D j) :
    premeasure p A = ∑ j : Fin (k + 1), planePremeasure p (D j) := by
  classical
  have hA : A ∈ eventAlgebra := by
    rw [hu]
    have hbi : (⋃ j : Fin (k + 1), D j) = ⋃ j ∈ (Finset.univ : Finset (Fin (k + 1))), D j := by
      ext ω
      simp
    rw [hbi]
    exact isSetAlgebra_eventAlgebra.biUnion_mem Finset.univ fun j _ ↦ (hD j).mem_eventAlgebra
  have hne : A ≠ ∅ := by
    intro hemp
    have hsub : D 0 ⊆ ∅ := hemp ▸ hu ▸ Set.subset_iUnion D 0
    exact (hD 0).nonempty.ne_empty (Set.subset_empty_iff.mp hsub)
  simp only [premeasure, dite_eq_left hA, dite_eq_right hne]
  set h :=
    (eq_empty_or_exists_pairwise_disjoint_iUnion_plane_of_mem_eventAlgebra hA).resolve_left hne
  obtain ⟨hD', hdisj', hu'⟩ := h.choose_spec.choose_spec
  exact sum_planePremeasure_eq_of_iUnion_eq hp_nonneg hp_sum hD' hD hdisj' hdisj (hu'.symm.trans hu)

/-- On every set `A ∈ eventAlgebra`, `premeasure p A` agrees with
`(trajProbMeasure p hp_nonneg hp_sum).real A`. -/
theorem premeasure_eq_trajProbMeasure_real {p : ℕ → Fin 7 → ℝ}
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    {A : Set (ℕ → Fin 7)} (hA : A ∈ eventAlgebra) :
    premeasure p A = (trajProbMeasure p hp_nonneg hp_sum).real A := by
  rcases eq_empty_or_exists_pairwise_disjoint_iUnion_plane_of_mem_eventAlgebra hA with
      rfl | ⟨k, D, hD, hdisj, hu⟩
  · simp
  · rw [premeasure_eq_sum_of_iUnion hp_nonneg hp_sum hD hdisj hu, hu,
      measureReal_iUnion_fintype hdisj fun j ↦ (hD j).measurableSet]
    exact Finset.sum_congr rfl fun j _ ↦
      (trajProbMeasure_real_isPlane p hp_nonneg hp_sum (hD j)).symm

/-- `premeasure p` evaluates on any prefix plane `plane code` to `planeWeight p code`. -/
theorem premeasure_plane {p : ℕ → Fin 7 → ℝ}
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    {n : ℕ} (code : Fin (n + 1) → Fin 7) :
    premeasure p (plane code) = planeWeight p code := by
  rw [premeasure_eq_trajProbMeasure_real hp_nonneg hp_sum (plane_mem_eventAlgebra code),
    trajProbMeasure_real_plane]

/-- `trajProbMeasure p hp_nonneg hp_sum` assigns `ENNReal.ofReal (p n i)` to `hyperplane n i`. -/
theorem trajProbMeasure_hyperplane (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) (n : ℕ) (i : Fin 7) :
    trajProbMeasure p hp_nonneg hp_sum (hyperplane n i) = ENNReal.ofReal (p n i) := by
  have hpre : hyperplane n i = (fun ω : ℕ → Fin 7 ↦ ω n) ⁻¹' {i} := rfl
  rw [trajProbMeasure_def, hpre,
    ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton i),
    Measure.infinitePi_map_eval, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
    stepPMF_apply]

/-- The real-valued `trajProbMeasure` mass of `hyperplane n i` is `p n i`. -/
theorem trajProbMeasure_real_hyperplane (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) (n : ℕ) (i : Fin 7) :
    (trajProbMeasure p hp_nonneg hp_sum).real (hyperplane n i) = p n i := by
  rw [Measure.real, trajProbMeasure_hyperplane, ENNReal.toReal_ofReal (hp_nonneg n i)]

/-- `premeasure p` evaluates on `hyperplane n i` to `p n i`. -/
theorem premeasure_hyperplane {p : ℕ → Fin 7 → ℝ}
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    (n : ℕ) (i : Fin 7) :
    premeasure p (hyperplane n i) = p n i := by
  rw [premeasure_eq_trajProbMeasure_real hp_nonneg hp_sum (hyperplane_mem_eventAlgebra n i),
    trajProbMeasure_real_hyperplane]

/-- `premeasure p` assigns `1` to the full sample space `Set.univ`. -/
theorem premeasure_univ {p : ℕ → Fin 7 → ℝ}
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) :
    premeasure p Set.univ = 1 := by
  rw [premeasure_eq_trajProbMeasure_real hp_nonneg hp_sum isSetAlgebra_eventAlgebra.univ_mem,
    probReal_univ]

/-- `premeasure p A` is nonnegative for every set `A : Set (ℕ → Fin 7)` when all `p n i ≥ 0`. -/
theorem premeasure_nonneg {p : ℕ → Fin 7 → ℝ} (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (A : Set (ℕ → Fin 7)) :
    0 ≤ premeasure p A := by
  classical
  by_cases hA : A ∈ eventAlgebra
  · by_cases hne : A = ∅
    · subst hne
      simp
    · simp only [premeasure, dite_eq_left hA, dite_eq_right hne]
      exact Finset.sum_nonneg fun j _ ↦ planePremeasure_nonneg hp_nonneg _
  · rw [premeasure_of_notMem p hA]

/-- `premeasure p A ≤ 1` for every set `A : Set (ℕ → Fin 7)`. -/
theorem premeasure_le_one {p : ℕ → Fin 7 → ℝ}
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    (A : Set (ℕ → Fin 7)) :
    premeasure p A ≤ 1 := by
  by_cases hA : A ∈ eventAlgebra
  · rw [premeasure_eq_trajProbMeasure_real hp_nonneg hp_sum hA]
    exact (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  · rw [premeasure_of_notMem p hA]
    exact zero_le_one

/-- `premeasure p` is finitely additive on disjoint sets in `eventAlgebra`. -/
theorem premeasure_union_of_disjoint {p : ℕ → Fin 7 → ℝ}
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    {A B : Set (ℕ → Fin 7)} (hA : A ∈ eventAlgebra) (hB : B ∈ eventAlgebra)
    (hd : Disjoint A B) :
    premeasure p (A ∪ B) = premeasure p A + premeasure p B := by
  have hAB : A ∪ B ∈ eventAlgebra := isSetAlgebra_eventAlgebra.union_mem hA hB
  rw [premeasure_eq_trajProbMeasure_real hp_nonneg hp_sum hAB,
    premeasure_eq_trajProbMeasure_real hp_nonneg hp_sum hA,
    premeasure_eq_trajProbMeasure_real hp_nonneg hp_sum hB]
  exact measureReal_union hd (measurableSet_of_mem_eventAlgebra hB)

/-! ### Independence of distinct coordinates and uniqueness of `trajProbMeasure` -/

/-- `trajProbMeasure` factors over intersections of hyperplanes at distinct steps `n 0, ..., n m`.
-/
theorem trajProbMeasure_iInter_hyperplane (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) {m : ℕ} {n : Fin (m + 1) → ℕ}
    (hn : Function.Injective n) (i : Fin (m + 1) → Fin 7) :
    trajProbMeasure p hp_nonneg hp_sum (⋂ k : Fin (m + 1), hyperplane (n k) (i k)) =
      ∏ k : Fin (m + 1), trajProbMeasure p hp_nonneg hp_sum (hyperplane (n k) (i k)) := by
  classical
  let S : Finset ℕ := Finset.univ.image n
  let t : ℕ → Set (Fin 7) := fun r ↦ if h : ∃ k, n k = r then {i h.choose} else Set.univ
  have hpi : (⋂ k : Fin (m + 1), hyperplane (n k) (i k)) = (S : Set ℕ).pi t := by
    ext ω
    simp only [mem_iInter, mem_hyperplane_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and, S, t]
    constructor
    · intro h r hr
      obtain ⟨k, _, rfl⟩ := hr
      have hex : ∃ k', n k' = n k := ⟨k, rfl⟩
      have hch : hex.choose = k := hn hex.choose_spec
      rw [dite_eq_left hex, mem_singleton_iff, hch]
      exact h k
    · intro h k
      have hex : ∃ k', n k' = n k := ⟨k, rfl⟩
      have hch : hex.choose = k := hn hex.choose_spec
      have hk := h (n k) ⟨k, rfl⟩
      rwa [dite_eq_left hex, mem_singleton_iff, hch] at hk
  have hmt : ∀ r ∈ S, MeasurableSet (t r) := by
    intro r _
    by_cases hex : ∃ k, n k = r
    · simp only [t, dite_eq_left hex]
      exact measurableSet_singleton _
    · simp only [t, dite_eq_right hex]
      exact MeasurableSet.univ
  rw [hpi, trajProbMeasure_def, Measure.infinitePi_pi _ hmt, Finset.prod_image hn.injOn]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hex : ∃ k', n k' = n k := ⟨k, rfl⟩
  have hch : hex.choose = k := hn hex.choose_spec
  simp only [t, dite_eq_left hex, hch]
  rw [← trajProbMeasure_def, trajProbMeasure_hyperplane,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), stepPMF_apply]

/-- The real-valued `trajProbMeasure` mass factors over intersections of hyperplanes at distinct
steps `n 0, ..., n m`. -/
theorem trajProbMeasure_real_iInter_hyperplane (p : ℕ → Fin 7 → ℝ)
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    {m : ℕ} {n : Fin (m + 1) → ℕ} (hn : Function.Injective n) (i : Fin (m + 1) → Fin 7) :
    (trajProbMeasure p hp_nonneg hp_sum).real (⋂ k : Fin (m + 1), hyperplane (n k) (i k)) =
      ∏ k : Fin (m + 1), (trajProbMeasure p hp_nonneg hp_sum).real (hyperplane (n k) (i k)) := by
  simp only [Measure.real, trajProbMeasure_iInter_hyperplane p hp_nonneg hp_sum hn i]
  rw [ENNReal.toReal_prod]

/-- `premeasure p` factors over intersections of hyperplanes at distinct steps `n 0, ..., n m`. -/
theorem premeasure_iInter_hyperplane {p : ℕ → Fin 7 → ℝ}
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    {m : ℕ} {n : Fin (m + 1) → ℕ} (hn : Function.Injective n) (i : Fin (m + 1) → Fin 7) :
    premeasure p (⋂ k : Fin (m + 1), hyperplane (n k) (i k)) =
      ∏ k : Fin (m + 1), premeasure p (hyperplane (n k) (i k)) := by
  have hmem : (⋂ k : Fin (m + 1), hyperplane (n k) (i k)) ∈ eventAlgebra := by
    have hbi : (⋂ k : Fin (m + 1), hyperplane (n k) (i k)) =
        ⋂ k ∈ (Finset.univ : Finset (Fin (m + 1))), hyperplane (n k) (i k) := by
      ext ω
      simp
    rw [hbi]
    exact isSetAlgebra_eventAlgebra.biInter_mem Finset.univ fun k _ ↦
      hyperplane_mem_eventAlgebra (n k) (i k)
  rw [premeasure_eq_trajProbMeasure_real hp_nonneg hp_sum hmem,
    trajProbMeasure_real_iInter_hyperplane p hp_nonneg hp_sum hn i]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact (premeasure_eq_trajProbMeasure_real hp_nonneg hp_sum
    (hyperplane_mem_eventAlgebra (n k) (i k))).symm

/-- On `eventAlgebra`, the real-valued `trajProbMeasure` agrees with `premeasure p`. -/
theorem trajProbMeasure_real_eq_premeasure (p : ℕ → Fin 7 → ℝ)
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    {A : Set (ℕ → Fin 7)} (hA : A ∈ eventAlgebra) :
    (trajProbMeasure p hp_nonneg hp_sum).real A = premeasure p A :=
  (premeasure_eq_trajProbMeasure_real hp_nonneg hp_sum hA).symm

/-- On `eventAlgebra`, `trajProbMeasure` agrees with `ENNReal.ofReal (premeasure p A)`. -/
theorem trajProbMeasure_eq_premeasure (p : ℕ → Fin 7 → ℝ)
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    {A : Set (ℕ → Fin 7)} (hA : A ∈ eventAlgebra) :
    trajProbMeasure p hp_nonneg hp_sum A = ENNReal.ofReal (premeasure p A) := by
  rw [← trajProbMeasure_real_eq_premeasure p hp_nonneg hp_sum hA, ofReal_measureReal]

/-- Uniqueness of the extension: any probability measure `ν` on `ℕ → Fin 7` agreeing with
`premeasure p` on `eventAlgebra` coincides with `trajProbMeasure p hp_nonneg hp_sum`. -/
theorem eq_trajProbMeasure_of_eq_premeasure {p : ℕ → Fin 7 → ℝ}
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    {ν : Measure (ℕ → Fin 7)} [IsProbabilityMeasure ν]
    (hν : ∀ A ∈ eventAlgebra, ν.real A = premeasure p A) :
    ν = trajProbMeasure p hp_nonneg hp_sum := by
  refine MeasureTheory.measure_ext_of_wordCylinder fun w ↦ ?_
  cases w with
  | nil =>
    rw [PiNat.wordCylinder_nil, measure_univ, measure_univ]
  | cons a as =>
    let code : Fin (as.length + 1) → Fin 7 := fun k ↦ (a :: as)[k.1]'k.2
    have hofFn : List.ofFn code = a :: as := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp [code]
    have hcyl : PiNat.wordCylinder (a :: as) = plane code := by
      rw [plane_eq_wordCylinder, hofFn]
    have hmem : plane code ∈ eventAlgebra := plane_mem_eventAlgebra code
    rw [hcyl, ← ofReal_measureReal (measure_ne_top ν (plane code)), hν _ hmem,
      ← trajProbMeasure_eq_premeasure p hp_nonneg hp_sum hmem]

/-- Every `eventSigma`-measurable set is measurable with respect to the product $\sigma$-algebra on
`ℕ → Fin 7`. -/
theorem trajProbMeasure_measurableSet_eventSigma {A : Set (ℕ → Fin 7)}
    (hA : MeasurableSet[eventSigma] A) :
    MeasurableSet A := by
  have heq : eventSigma = MeasurableSpace.pi := eventSigma_eq_pi
  exact heq ▸ hA

private lemma eq_trajProbMeasure_apply_aux {p : ℕ → Fin 7 → ℝ}
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    {m : MeasurableSpace (ℕ → Fin 7)} (hm : m = MeasurableSpace.pi)
    {ν : @Measure (ℕ → Fin 7) m} [@IsProbabilityMeasure (ℕ → Fin 7) m ν]
    (hν : ∀ A ∈ eventAlgebra, @Measure.real (ℕ → Fin 7) m ν A = premeasure p A)
    (A : Set (ℕ → Fin 7)) :
    ν A = trajProbMeasure p hp_nonneg hp_sum A := by
  subst hm
  rw [eq_trajProbMeasure_of_eq_premeasure hp_nonneg hp_sum hν]

/-- Uniqueness of the extension on `(ℕ → Fin 7, eventSigma)`: any probability measure `ν` on
`eventSigma` whose real values agree with `premeasure p` on `eventAlgebra` evaluates identically to
`trajProbMeasure p hp_nonneg hp_sum` on every set. -/
theorem eq_trajProbMeasure_of_eq_premeasure_eventSigma {p : ℕ → Fin 7 → ℝ}
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    {ν : @Measure (ℕ → Fin 7) eventSigma} [@IsProbabilityMeasure (ℕ → Fin 7) eventSigma ν]
    (hν : ∀ A ∈ eventAlgebra, @Measure.real (ℕ → Fin 7) eventSigma ν A = premeasure p A)
    (A : Set (ℕ → Fin 7)) :
    ν A = trajProbMeasure p hp_nonneg hp_sum A :=
  eq_trajProbMeasure_apply_aux hp_nonneg hp_sum eventSigma_eq_pi hν A

end Papers.arxiv_2203_01390
