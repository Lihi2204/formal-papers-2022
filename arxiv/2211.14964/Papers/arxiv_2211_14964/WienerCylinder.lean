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

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2211_14964.Appendix
public import Papers.arxiv_2211_14964.Historical

import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Section 6.2 (Part 1): Wiener Path Space, Cylinder Algebra, and Gaussian Pre-Measure

This module formalizes Part 1 of Subsection 6.2 (*Stochastic processes*) of Adriaan de Clercq,
*The Daniell Integral: Integration without measure* (`arXiv:2211.14964v1`), under standard Lean
axioms:

* The canonical Wiener path space `WienerPathSpace` (`{f ∈ C([0, 1], ℝ) | f(0) = 0}`),
  rectangular cylinder sets `wienerCylinder P B` over finite partitions `P : IntervalPartition 0 1`
  and Borel tuples `B : Fin P.n → Set ℝ`, the collection `wienerRectangles`, the generated finite
  union algebra `wienerCylinderRing := supClosure wienerRectangles`, and general Borel cylinders
  `wienerBorelCylinders`.
* **Proposition 6.10** counterexample and sharp repairs: `wienerRectangles` fails to be closed
  under relative difference (`exists_counterexample_prop_6_10_rectangles`), whereas
  `wienerRectangles` forms a set semiring (`isSetSemiring_wienerRectangles`),
  `wienerCylinderRing` is an algebra and ring of sets (`isSetAlgebra_wienerCylinderRing`,
  `isSetRing_wienerCylinderRing`), `wienerBorelCylinders` is an algebra and ring of sets
  (`isSetAlgebra_wienerBorelCylinders`, `isSetRing_wienerBorelCylinders`), and all three families
  generate the same cylinder `σ`-algebra (`generateFrom_wienerRectangles_eq_wienerBorelCylinders`).
* **Equation (6.7)** (`\label{eqn:wiener_measure}`) disproof and repair: the unhalved-exponent
  iterated integral `wienerCylinderRawIntegral` fails representation independence on
  `{0, 1}` vs `{0, 1/2, 1}` (`exists_counterexample_eqn_wiener_measure`), whereas the repaired
  standard Wiener Gaussian transition integral `wienerCylinderGaussianIntegral` (with factor `1/2`
  in the exponent) matches the induced standard Wiener path measure `stdWienerPathMeasure`
  (`wienerCylinderGaussianIntegral_eq_stdWienerPathMeasure`).
* **Proposition 6.11**: constructive well-definedness of `wienerPreMeasure` via
  `AddContent.supClosure` on `wienerRectangles`, agreement with `stdWienerPathMeasure` on
  `wienerCylinderRing`, and countable additivity (`isPreMeasure_wienerPreMeasure`,
  `isPreMeasure_wienerBorelCylinders`).

## Source correspondence

* `Amalgamation.tex` (`arXiv:2211.14964v1`, lines 3465–3600):
  `\label{eqn:wiener_measure}`, Proposition 6.10, and Proposition 6.11.

## Formalization notes

* In Proposition 6.10 (lines 3501–3504, 3517–3567), the family `ℛ` of single rectangular cylinders
  `D(P_n, ℬ_n)` is not closed under relative difference (for example,
  `X \ D({0, 1/2, 1}, ([0, 1], [0, 1])) ∉ ℛ`, see `exists_counterexample_prop_6_10_rectangles`), so
  `ℛ` is a set semiring (`isSetSemiring_wienerRectangles`) rather than a ring; the generated ring
  of finite disjoint unions `wienerCylinderRing` (`supClosure wienerRectangles`) and the family
  `wienerBorelCylinders` of general finite-dimensional Borel cylinders are algebras and rings of
  sets (`isSetAlgebra_wienerCylinderRing`, `isSetAlgebra_wienerBorelCylinders`).
* In Equation `(6.7)` (`\label{eqn:wiener_measure}`, lines 3510–3514), the Gaussian exponent omits
  the variance factor `1/2`, writing `exp(-(x_i - x_{i-1})^2 / (t_i - t_{i-1}))` instead of
  `exp(-(x_i - x_{i-1})^2 / (2 * (t_i - t_{i-1})))`; this breaks representation independence even
  for the whole space `X` (`exists_counterexample_eqn_wiener_measure`), and is repaired by
  `wienerCylinderGaussianIntegral`.
-/

public section
noncomputable section

namespace Papers.arxiv_2211_14964

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal unitInterval

/-! ### Canonical Wiener path space and partition helpers -/

/-- Canonical Wiener path space `{f ∈ C([0, 1], ℝ) | f(0) = 0}`. -/
abbrev WienerPathSpace : Type := {f : C(unitInterval, ℝ) // f 0 = 0}

section PartitionHelpers

private theorem intervalPartition_n_pos_of_lt {a b : ℝ} (hab : a < b)
    (P : IntervalPartition a b) : 0 < P.n := by
  have hmem : {a, b} ⊆ P.pts :=
    Finset.insert_subset_iff.mpr ⟨P.a_mem, Finset.singleton_subset_iff.mpr P.b_mem⟩
  have hcard : 2 ≤ P.pts.card := by
    calc 2 = ({a, b} : Finset ℝ).card := (Finset.card_pair hab.ne).symm
      _ ≤ P.pts.card := Finset.card_le_card hmem
  have hpts := P.card_pts
  omega

/-- Strict monotonicity of `P.point` transported to `Fin (P.pts.card)`-sized partitions: using
`P.point` directly (avoiding unexposed `P.left`/`P.right` from `Historical.lean`), every partition
point `P.point k` lies in `[0, 1]`. -/
@[expose] def IntervalPartition.posPoint (P : IntervalPartition 0 1) (i : Fin P.n) : ℝ :=
  P.point i.succ

/-- The `i`-th positive partition node `t_{i+1}` viewed in `unitInterval`. -/
@[expose] def IntervalPartition.rightUnit (P : IntervalPartition 0 1) (i : Fin P.n) :
    unitInterval :=
  ⟨P.posPoint i, P.pts_sub_Icc zero_le_one (P.point_mem i.succ)⟩

theorem IntervalPartition.rightUnit_def (P : IntervalPartition 0 1) (i : Fin P.n) :
    (P.rightUnit i : ℝ) = P.posPoint i := rfl

@[simp] theorem IntervalPartition.coe_rightUnit (P : IntervalPartition 0 1) (i : Fin P.n) :
    (P.rightUnit i : ℝ) = P.point i.succ := rfl

/-- The `k`-th point `t_k` (`0 ≤ k ≤ P.n`) of a partition of `[0, 1]` viewed in `unitInterval`. -/
@[expose] def IntervalPartition.pointUnit (P : IntervalPartition 0 1) (k : Fin (P.n + 1)) :
    unitInterval :=
  ⟨P.point k, P.pts_sub_Icc zero_le_one (P.point_mem k)⟩

@[simp] theorem IntervalPartition.coe_pointUnit (P : IntervalPartition 0 1) (k : Fin (P.n + 1)) :
    (P.pointUnit k : ℝ) = P.point k := rfl

@[simp] theorem IntervalPartition.pointUnit_zero (P : IntervalPartition 0 1) :
    P.pointUnit 0 = 0 := by
  ext; exact P.point_zero zero_le_one

theorem IntervalPartition.strictMono_pointUnit (P : IntervalPartition 0 1) :
    StrictMono P.pointUnit := fun _ _ h ↦ P.strictMono_point h

theorem IntervalPartition.strictMono_rightUnit (P : IntervalPartition 0 1) :
    StrictMono P.rightUnit := fun _ _ h ↦ P.strictMono_point (Fin.succ_lt_succ_iff.mpr h)

private theorem intervalPartition_posPoint_pos (P : IntervalPartition 0 1) (i : Fin P.n) :
    0 < P.posPoint i := by
  have hlt := P.strictMono_point (Fin.succ_pos i)
  rwa [P.point_zero zero_le_one] at hlt

private theorem intervalPartition_exists_point_eq {a b : ℝ} (hab : a ≤ b)
    (P : IntervalPartition a b) {x : ℝ} (hx : x ∈ P.pts) (hxa : x ≠ a) :
    ∃ i : Fin P.n, P.point i.succ = x := by
  classical
  have hmem : ∃ k : Fin (P.n + 1), P.point k = x := by
    by_contra hnot
    have hcard_lt : (Finset.univ.image P.point).card < P.pts.card := by
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨x, hx, fun hxim ↦ by
          rcases Finset.mem_image.mp hxim with ⟨k, _, hk⟩; exact hnot ⟨k, hk⟩⟩
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
        exact P.point_mem k
    rw [Finset.card_image_of_injective _ P.strictMono_point.injective,
      Finset.card_univ, Fintype.card_fin, P.card_pts] at hcard_lt
    exact lt_irrefl _ hcard_lt
  obtain ⟨k, hk⟩ := hmem
  have hk0 : k ≠ 0 := by
    intro h0; rw [h0, P.point_zero hab] at hk; exact hxa hk.symm
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hk0
  exact ⟨i, hi ▸ hk⟩

private theorem intervalPartition_exists_rightUnit_eq (P : IntervalPartition 0 1) {x : ℝ}
    (hx : x ∈ P.pts) (hx0 : x ≠ 0) : ∃ i : Fin P.n, (P.rightUnit i : ℝ) = x :=
  intervalPartition_exists_point_eq zero_le_one P hx hx0

end PartitionHelpers

/-! ### Cylinder sets, semiring structure, and algebras of cylinder sets (Proposition 6.10) -/

section CylinderSets

/-- A rectangular cylinder set `D(P, B) = {f ∈ WienerPathSpace | ∀ i, f(t_{i+1}) ∈ B i}`
determined by a partition `P` of `[0, 1]` and coordinate sets `B : Fin P.n → Set ℝ`. -/
@[expose] def wienerCylinder (P : IntervalPartition 0 1) (B : Fin P.n → Set ℝ) :
    Set WienerPathSpace :=
  {f | ∀ i : Fin P.n, f.1 (P.rightUnit i) ∈ B i}

theorem wienerCylinder_def (P : IntervalPartition 0 1) (B : Fin P.n → Set ℝ) :
    wienerCylinder P B = {f : WienerPathSpace | ∀ i : Fin P.n, f.1 (P.rightUnit i) ∈ B i} := rfl

@[simp, grind =] theorem mem_wienerCylinder_iff (P : IntervalPartition 0 1)
    (B : Fin P.n → Set ℝ) (f : WienerPathSpace) :
    f ∈ wienerCylinder P B ↔ ∀ i : Fin P.n, f.1 (P.rightUnit i) ∈ B i := Iff.rfl

/-- Evaluation of a path `f ∈ WienerPathSpace` at the positive partition nodes `t₁, …, t_n`. -/
@[expose] def wienerEval (P : IntervalPartition 0 1) (f : WienerPathSpace) : Fin P.n → ℝ :=
  fun i ↦ f.1 (P.rightUnit i)

theorem wienerEval_def (P : IntervalPartition 0 1) (f : WienerPathSpace) :
    wienerEval P f = fun i : Fin P.n ↦ f.1 (P.rightUnit i) := rfl

@[simp, grind =] theorem wienerEval_apply (P : IntervalPartition 0 1) (f : WienerPathSpace)
    (i : Fin P.n) : wienerEval P f i = f.1 (P.rightUnit i) := rfl

theorem measurable_wienerEval (P : IntervalPartition 0 1) : Measurable (wienerEval P) :=
  Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (P.rightUnit i)).comp measurable_subtype_coe

theorem wienerCylinder_eq_preimage (P : IntervalPartition 0 1) (B : Fin P.n → Set ℝ) :
    wienerCylinder P B = wienerEval P ⁻¹' Set.pi Set.univ B := by
  ext f; simp

/-- The family `ℛ` of rectangular Borel cylinder sets `D(P_n, ℬ_n)` on `WienerPathSpace`. -/
@[expose] def wienerRectangles : Set (Set WienerPathSpace) :=
  {E | ∃ (P : IntervalPartition 0 1) (B : Fin P.n → Set ℝ),
    (∀ i, MeasurableSet (B i)) ∧ E = wienerCylinder P B}

theorem wienerRectangles_def :
    wienerRectangles = {E : Set WienerPathSpace | ∃ (P : IntervalPartition 0 1)
      (B : Fin P.n → Set ℝ), (∀ i, MeasurableSet (B i)) ∧ E = wienerCylinder P B} := rfl

@[simp, grind =] theorem mem_wienerRectangles_iff {E : Set WienerPathSpace} :
    E ∈ wienerRectangles ↔ ∃ (P : IntervalPartition 0 1) (B : Fin P.n → Set ℝ),
      (∀ i, MeasurableSet (B i)) ∧ E = wienerCylinder P B := Iff.rfl

theorem mem_wienerRectangles_iff_borel {E : Set WienerPathSpace} :
    E ∈ wienerRectangles ↔ ∃ (P : IntervalPartition 0 1) (B : Fin P.n → Set ℝ),
      (∀ i, MeasurableSet[borel ℝ] (B i)) ∧ E = wienerCylinder P B :=
  Iff.rfl

/-- Finite unions of rectangular Borel cylinders (`supClosure wienerRectangles`), forming the
canonical cylinder algebra / ring generated by `wienerRectangles`. -/
@[expose] def wienerCylinderRing : Set (Set WienerPathSpace) :=
  supClosure wienerRectangles

theorem wienerCylinderRing_def : wienerCylinderRing = supClosure wienerRectangles := rfl

/-- General finite-dimensional Borel cylinder sets `{f | (f(t₁), …, f(t_n)) ∈ S}` for a Borel
subset `S ⊆ (Fin P.n → ℝ)`. -/
@[expose] def wienerBorelCylinders : Set (Set WienerPathSpace) :=
  {E | ∃ (P : IntervalPartition 0 1) (S : Set (Fin P.n → ℝ)),
    MeasurableSet S ∧ E = wienerEval P ⁻¹' S}

theorem wienerBorelCylinders_def :
    wienerBorelCylinders = {E : Set WienerPathSpace | ∃ (P : IntervalPartition 0 1)
      (S : Set (Fin P.n → ℝ)), MeasurableSet S ∧ E = wienerEval P ⁻¹' S} := rfl

@[simp, grind =] theorem mem_wienerBorelCylinders_iff {E : Set WienerPathSpace} :
    E ∈ wienerBorelCylinders ↔ ∃ (P : IntervalPartition 0 1) (S : Set (Fin P.n → ℝ)),
      MeasurableSet S ∧ E = wienerEval P ⁻¹' S := Iff.rfl

/-- Coordinate projection map `ℝ^Q.n → ℝ^P.n` induced by a partition refinement `P ≤ Q`. -/
private def refineProj {P Q : IntervalPartition 0 1} (hPQ : P ≤ Q) (y : Fin Q.n → ℝ) :
    Fin P.n → ℝ :=
  fun i ↦ y (intervalPartition_exists_point_eq zero_le_one Q
    ((IntervalPartition.le_iff P Q).mp hPQ (P.point_mem i.succ))
    (intervalPartition_posPoint_pos P i).ne').choose

private theorem refineProj_wienerEval {P Q : IntervalPartition 0 1} (hPQ : P ≤ Q)
    (f : WienerPathSpace) : refineProj hPQ (wienerEval Q f) = wienerEval P f := by
  ext i
  dsimp [refineProj, wienerEval]
  have hspec := (intervalPartition_exists_point_eq zero_le_one Q
    ((IntervalPartition.le_iff P Q).mp hPQ (P.point_mem i.succ))
    (intervalPartition_posPoint_pos P i).ne').choose_spec
  congr 1
  ext
  exact hspec

private theorem measurable_refineProj {P Q : IntervalPartition 0 1} (hPQ : P ≤ Q) :
    Measurable (refineProj hPQ) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- Lifting a rectangular tuple `B` along a partition refinement `P ≤ Q`, matching the paper's
formula by inserting `Set.univ` at new partition points. -/
private noncomputable def refineTuple {P Q : IntervalPartition 0 1} (_hPQ : P ≤ Q)
    (B : Fin P.n → Set ℝ) (j : Fin Q.n) : Set ℝ :=
  by
    classical
    exact if h : ∃ i : Fin P.n, P.posPoint i = Q.posPoint j then B h.choose else Set.univ

private theorem measurableSet_refineTuple {P Q : IntervalPartition 0 1} (hPQ : P ≤ Q)
    {B : Fin P.n → Set ℝ} (hB : ∀ i, MeasurableSet (B i)) (j : Fin Q.n) :
    MeasurableSet (refineTuple hPQ B j) := by
  classical
  dsimp [refineTuple]
  split_ifs with h
  · exact hB h.choose
  · exact MeasurableSet.univ

private theorem wienerCylinder_refine {P Q : IntervalPartition 0 1} (hPQ : P ≤ Q)
    (B : Fin P.n → Set ℝ) :
    wienerCylinder P B = wienerCylinder Q (refineTuple hPQ B) := by
  classical
  ext f
  simp only [mem_wienerCylinder_iff]
  constructor
  · intro hf j
    dsimp [refineTuple]
    split_ifs with h
    · have hpt : P.rightUnit h.choose = Q.rightUnit j := by ext; exact h.choose_spec
      rw [← hpt]
      exact hf h.choose
    · exact Set.mem_univ _
  · intro hf i
    obtain ⟨j, hj⟩ := intervalPartition_exists_point_eq zero_le_one Q
      ((IntervalPartition.le_iff P Q).mp hPQ (P.point_mem i.succ))
      (intervalPartition_posPoint_pos P i).ne'
    have hfj := hf j
    dsimp [refineTuple] at hfj
    have hex : ∃ i' : Fin P.n, P.posPoint i' = Q.posPoint j := ⟨i, hj.symm⟩
    rw [dite_eq_left hex] at hfj
    have hi_eq : hex.choose = i := by
      have hsr : P.point hex.choose.succ = P.point i.succ := hex.choose_spec.trans hj
      exact Fin.succ_injective _ (P.strictMono_point.injective hsr)
    rw [hi_eq] at hfj
    have hpt : P.rightUnit i = Q.rightUnit j := by ext; exact hj.symm
    rwa [hpt]

theorem wienerCylinder_univ :
    wienerCylinder (⊥ : IntervalPartition 0 1) (fun _ ↦ Set.univ) = Set.univ := by
  ext f; simp

theorem univ_mem_wienerRectangles : (Set.univ : Set WienerPathSpace) ∈ wienerRectangles :=
  ⟨⊥, fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, wienerCylinder_univ.symm⟩

theorem empty_mem_wienerRectangles : (∅ : Set WienerPathSpace) ∈ wienerRectangles := by
  refine ⟨⊥, fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty, ?_⟩
  ext f
  simp only [Set.mem_empty_iff_false, mem_wienerCylinder_iff, false_iff, not_forall]
  exact ⟨⟨0, intervalPartition_n_pos_of_lt zero_lt_one ⊥⟩, id⟩

theorem wienerCylinder_inter_mem_wienerRectangles {P Q : IntervalPartition 0 1}
    {B : Fin P.n → Set ℝ} {C : Fin Q.n → Set ℝ}
    (hB : ∀ i, MeasurableSet (B i)) (hC : ∀ i, MeasurableSet (C i)) :
    wienerCylinder P B ∩ wienerCylinder Q C ∈ wienerRectangles := by
  refine ⟨P ⊔ Q, fun j ↦ refineTuple (le_sup_left : P ≤ P ⊔ Q) B j ∩
    refineTuple (le_sup_right : Q ≤ P ⊔ Q) C j,
    fun j ↦ (measurableSet_refineTuple _ hB j).inter (measurableSet_refineTuple _ hC j), ?_⟩
  rw [wienerCylinder_refine (le_sup_left : P ≤ P ⊔ Q) B,
    wienerCylinder_refine (le_sup_right : Q ≤ P ⊔ Q) C]
  ext f
  simp only [Set.mem_inter_iff, mem_wienerCylinder_iff]
  exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨h1 j, h2 j⟩, fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩

private theorem pi_univ_sdiff_eq_biUnion {n : ℕ} (B C : Fin n → Set ℝ) :
    Set.pi Set.univ B \ Set.pi Set.univ C =
      ⋃ i : Fin n, Set.pi Set.univ (fun j : Fin n ↦
        if j < i then B j ∩ C j else if j = i then B j \ C j else B j) := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_iUnion, not_forall]
  constructor
  · rintro ⟨hxB, hxC⟩
    classical
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ∉ C i
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hxC
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i₀ := S.min' hSne
    have hi₀_mem := Finset.mem_filter.mp (S.min'_mem hSne)
    refine ⟨i₀, fun j ↦ ?_⟩
    by_cases hlt : j < i₀
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      refine ⟨hxB j, ?_⟩
      by_contra hnot
      exact not_le_of_gt hlt (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      by_cases heq : j = i₀
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]
        exact ⟨hxB j, heq ▸ hi₀_mem.2⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
        exact hxB j
  · rintro ⟨i, hi⟩
    refine ⟨fun j ↦ ?_, ⟨i, ?_⟩⟩
    · have hij := hi j
      by_cases hlt : j < i
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hij; exact hij.1
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt] at hij
        by_cases heq : j = i
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h] at hij; exact hij.1
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq] at hij; exact hij
    · have hii := hi i
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl i)),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hii
      exact hii.2

private theorem pi_univ_sdiff_pairwiseDisjoint {n : ℕ} (B C : Fin n → Set ℝ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin n)) (fun i : Fin n ↦ Set.pi Set.univ
      fun j : Fin n ↦ if j < i then B j ∩ C j else if j = i then B j \ C j else B j) := by
  intro i _ k _ hik
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxk
  rcases lt_or_gt_of_ne hik with hlt | hgt
  · have h1 := hxi i (Set.mem_univ i)
    have h2 := hxk i (Set.mem_univ i)
    simp only [lt_self_iff_false, ↓reduceIte, hlt] at h1 h2
    exact h1.2 h2.2
  · have h1 := hxi k (Set.mem_univ k)
    have h2 := hxk k (Set.mem_univ k)
    simp only [lt_self_iff_false, ↓reduceIte, hgt] at h1 h2
    exact h2.2 h1.2

theorem isSetSemiring_wienerRectangles : IsSetSemiring wienerRectangles where
  empty_mem := empty_mem_wienerRectangles
  inter_mem := by
    rintro _ ⟨P, B, hB, rfl⟩ _ ⟨Q, C, hC, rfl⟩
    exact wienerCylinder_inter_mem_wienerRectangles hB hC
  sdiff_eq_sUnion' := by
    classical
    rintro _ ⟨P, B, hB, rfl⟩ _ ⟨Q, C, hC, rfl⟩
    let R := P ⊔ Q
    let B' := refineTuple (le_sup_left : P ≤ R) B
    let C' := refineTuple (le_sup_right : Q ≤ R) C
    have hB' : ∀ j, MeasurableSet (B' j) := measurableSet_refineTuple _ hB
    have hC' : ∀ j, MeasurableSet (C' j) := measurableSet_refineTuple _ hC
    let piece : Fin R.n → Set WienerPathSpace := fun i ↦ wienerCylinder R fun j ↦
      if j < i then B' j ∩ C' j else if j = i then B' j \ C' j else B' j
    have hpiece_mem : ∀ i, piece i ∈ wienerRectangles := fun i ↦ by
      refine ⟨R, _, fun j ↦ ?_, rfl⟩
      split_ifs
      · exact (hB' j).inter (hC' j)
      · exact (hB' j).diff (hC' j)
      · exact hB' j
    have hdiff_eq : wienerCylinder P B \ wienerCylinder Q C = ⋃ i : Fin R.n, piece i := by
      rw [wienerCylinder_refine (le_sup_left : P ≤ R) B,
        wienerCylinder_refine (le_sup_right : Q ≤ R) C,
        wienerCylinder_eq_preimage, wienerCylinder_eq_preimage, ← Set.preimage_sdiff,
        pi_univ_sdiff_eq_biUnion, Set.preimage_iUnion]
      refine Set.iUnion_congr fun i ↦ ?_
      exact (wienerCylinder_eq_preimage R _).symm
    have hpiece_disj : Pairwise (Disjoint on piece) := fun i k hik ↦ by
      have hp := pi_univ_sdiff_pairwiseDisjoint B' C' (Set.mem_univ i) (Set.mem_univ k) hik
      dsimp only [Function.onFun, piece]
      rw [wienerCylinder_eq_preimage, wienerCylinder_eq_preimage]
      exact hp.preimage (wienerEval R)
    let J : Finset (Set WienerPathSpace) := Finset.univ.image piece
    refine ⟨J, fun E hE ↦ ?_, fun E hE F hF hne ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp hE) with ⟨i, _, rfl⟩
      exact hpiece_mem i
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp hE) with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hF) with ⟨k, _, rfl⟩
      exact hpiece_disj (fun hik ↦ hne (congrArg piece hik))
    · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.sUnion_range]
      exact hdiff_eq

theorem univ_mem_wienerCylinderRing : (Set.univ : Set WienerPathSpace) ∈ wienerCylinderRing :=
  subset_supClosure univ_mem_wienerRectangles

theorem isSetRing_wienerCylinderRing : IsSetRing wienerCylinderRing :=
  isSetSemiring_wienerRectangles.isSetRing_supClosure

theorem isSetAlgebra_wienerCylinderRing : IsSetAlgebra wienerCylinderRing where
  empty_mem := isSetRing_wienerCylinderRing.empty_mem
  compl_mem _ hs := by
    rw [Set.compl_eq_univ_sdiff]
    exact isSetRing_wienerCylinderRing.sdiff_mem univ_mem_wienerCylinderRing hs
  union_mem _ _ h₁ h₂ := isSetRing_wienerCylinderRing.union_mem h₁ h₂

theorem isSetAlgebra_wienerBorelCylinders : IsSetAlgebra wienerBorelCylinders where
  empty_mem := ⟨⊥, ∅, MeasurableSet.empty, rfl⟩
  compl_mem := by
    rintro _ ⟨P, S, hS, rfl⟩
    exact ⟨P, Sᶜ, hS.compl, rfl⟩
  union_mem := by
    rintro _ _ ⟨P, S, hS, rfl⟩ ⟨Q, T, hT, rfl⟩
    refine ⟨P ⊔ Q, refineProj (le_sup_left : P ≤ P ⊔ Q) ⁻¹' S ∪
      refineProj (le_sup_right : Q ≤ P ⊔ Q) ⁻¹' T,
      (hS.preimage (measurable_refineProj _)).union (hT.preimage (measurable_refineProj _)), ?_⟩
    ext f
    simp only [Set.mem_union, Set.mem_preimage]
    rw [refineProj_wienerEval (le_sup_left : P ≤ P ⊔ Q) f,
      refineProj_wienerEval (le_sup_right : Q ≤ P ⊔ Q) f]

theorem isSetRing_wienerBorelCylinders : IsSetRing wienerBorelCylinders :=
  isSetAlgebra_wienerBorelCylinders.isSetRing

theorem wienerRectangles_subset_wienerCylinderRing :
    wienerRectangles ⊆ wienerCylinderRing := subset_supClosure

theorem wienerCylinderRing_subset_wienerBorelCylinders :
    wienerCylinderRing ⊆ wienerBorelCylinders := by
  refine supClosure_min (fun E hE ↦ ?_) fun _ hE _ hF ↦
    isSetAlgebra_wienerBorelCylinders.union_mem hE hF
  rcases hE with ⟨P, B, hB, rfl⟩
  exact ⟨P, Set.pi Set.univ B, MeasurableSet.univ_pi hB, wienerCylinder_eq_preimage P B⟩

theorem generateFrom_wienerRectangles_eq_wienerCylinderRing :
    MeasurableSpace.generateFrom wienerRectangles =
      MeasurableSpace.generateFrom wienerCylinderRing := by
  refine le_antisymm (MeasurableSpace.generateFrom_mono wienerRectangles_subset_wienerCylinderRing)
    (MeasurableSpace.generateFrom_le ?_)
  rintro E ⟨S, _, hSw, rfl⟩
  rw [Finset.sup'_eq_sup, Finset.sup_id_set_eq_sUnion]
  exact MeasurableSet.sUnion S.finite_toSet.countable fun s hs ↦
    MeasurableSpace.measurableSet_generateFrom (hSw hs)

theorem generateFrom_wienerRectangles_eq_wienerBorelCylinders :
    MeasurableSpace.generateFrom wienerRectangles =
      MeasurableSpace.generateFrom wienerBorelCylinders := by
  refine le_antisymm
    (MeasurableSpace.generateFrom_mono (wienerRectangles_subset_wienerCylinderRing.trans
      wienerCylinderRing_subset_wienerBorelCylinders))
    (MeasurableSpace.generateFrom_le ?_)
  rintro E ⟨P, S, hS, rfl⟩
  have hmeas : Measurable[MeasurableSpace.generateFrom wienerRectangles] (wienerEval P) := by
    refine @Measurable.of_eval _ _ _
      (MeasurableSpace.generateFrom wienerRectangles) _ (wienerEval P) fun i ↦ ?_
    refine fun A hA ↦ MeasurableSpace.measurableSet_generateFrom ?_
    refine ⟨P, Function.update (fun _ ↦ Set.univ) i A, fun j ↦ ?_, ?_⟩
    · by_cases hji : j = i
      · subst hji; simpa using hA
      · simp [hji]
    · ext f
      simp only [Set.mem_preimage, wienerEval_apply, mem_wienerCylinder_iff]
      constructor
      · intro h j
        by_cases hji : j = i
        · subst hji; simpa using h
        · simp [hji]
      · intro h
        simpa using h i
  exact hmeas hS

end CylinderSets

/-! ### Proposition 6.10 counterexample on `wienerRectangles` -/

section Prop610Counterexample

private def linearBump (a c b t : ℝ) : ℝ :=
  max 0 (min ((t - a) / (c - a)) ((b - t) / (b - c)))

private theorem continuous_linearBump (a c b : ℝ) : Continuous (linearBump a c b) := by
  unfold linearBump; fun_prop

private theorem linearBump_self {a c b : ℝ} (hac : a < c) (hcb : c < b) :
    linearBump a c b c = 1 := by
  dsimp [linearBump]
  rw [div_self (sub_pos.mpr hac).ne', div_self (sub_pos.mpr hcb).ne', min_self, max_eq_right]
  norm_num

private theorem linearBump_eq_zero_of_le_left {a c b t : ℝ} (hac : a < c) (ht : t ≤ a) :
    linearBump a c b t = 0 := by
  dsimp [linearBump]
  have hle : (t - a) / (c - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
    (sub_pos.mpr hac).le
  exact max_eq_left ((min_le_left _ _).trans hle)

private theorem linearBump_eq_zero_of_right_le {a c b t : ℝ} (hcb : c < b) (ht : b ≤ t) :
    linearBump a c b t = 0 := by
  dsimp [linearBump]
  have hle : (b - t) / (b - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
    (sub_pos.mpr hcb).le
  exact max_eq_left ((min_le_right _ _).trans hle)

private def linearRamp (a b t : ℝ) : ℝ :=
  max 0 ((t - a) / (b - a))

private theorem continuous_linearRamp (a b : ℝ) : Continuous (linearRamp a b) := by
  unfold linearRamp; fun_prop

private theorem linearRamp_self {a b : ℝ} (hab : a < b) : linearRamp a b b = 1 := by
  dsimp [linearRamp]
  rw [div_self (sub_pos.mpr hab).ne', max_eq_right]
  norm_num

private theorem linearRamp_eq_zero_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    linearRamp a b t = 0 := by
  dsimp [linearRamp]
  exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le)

private def halfPartition : IntervalPartition 0 1 where
  pts := {0, 1 / 2, 1}
  a_mem := by simp
  b_mem := by simp
  pts_sub x hx := by
    rw [uIcc_of_le zero_le_one]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num

private theorem half_mem_halfPartition : (1 / 2 : ℝ) ∈ halfPartition.pts := by
  simp [halfPartition]

private def zeroPath : WienerPathSpace := ⟨0, rfl⟩

/-- **Counterexample to Proposition 6.10 as stated in the paper**: the family `wienerRectangles`
of single rectangular cylinders `D(P_n, ℬ_n)` is not closed under relative difference (hence is not
a ring of sets). Specifically, `X \ D({0, 1/2, 1}, ([0, 1], [0, 1])) ∉ wienerRectangles`. -/
theorem exists_counterexample_prop_6_10_rectangles :
    ∃ E F : Set WienerPathSpace,
      E ∈ wienerRectangles ∧ F ∈ wienerRectangles ∧ E \ F ∉ wienerRectangles ∧
      ¬ IsSetRing wienerRectangles := by
  let E : Set WienerPathSpace := Set.univ
  let F : Set WienerPathSpace := wienerCylinder halfPartition (fun _ ↦ Set.Icc 0 1)
  have hE : E ∈ wienerRectangles := univ_mem_wienerRectangles
  have hF : F ∈ wienerRectangles := ⟨halfPartition, fun _ ↦ Set.Icc 0 1,
    fun _ ↦ measurableSet_Icc, rfl⟩
  have hnot : E \ F ∉ wienerRectangles := by
    rintro ⟨Q, D, -, hQ⟩
    let uHalf : unitInterval := ⟨1 / 2, by norm_num⟩
    have h0F : zeroPath ∈ F := fun i ↦ by
      change (0 : ℝ) ∈ Set.Icc 0 1; norm_num
    have h0_not_mem : zeroPath ∉ E \ F := fun h ↦ h.2 h0F
    by_cases hmem : (1 / 2 : ℝ) ∈ Q.pts
    · obtain ⟨j_half, hj_half⟩ := intervalPartition_exists_point_eq zero_le_one Q hmem
        (by norm_num)
      let k : Fin (Q.n + 1) := j_half.succ
      have hk : Q.point k = 1 / 2 := hj_half
      have hk_lt_n : k.val < Q.n := by
        by_contra hge
        have hkl : k = Fin.last Q.n := Fin.ext (by have := k.isLt; simp; omega)
        rw [hkl, Q.point_last zero_le_one] at hk
        norm_num at hk
      let kPred : Fin (Q.n + 1) := j_half.castSucc
      let kSucc : Fin (Q.n + 1) := ⟨k.val + 1, by omega⟩
      let a := Q.point kPred
      let b := Q.point kSucc
      have ha : a < 1 / 2 := hk ▸ Q.strictMono_point j_half.castSucc_lt_succ
      have hb : 1 / 2 < b := hk ▸ Q.strictMono_point (Fin.mk_lt_mk.mpr (by
        change k.val < k.val + 1; omega))
      have h0_le_a : (0 : ℝ) ≤ a := by
        have := Q.strictMono_point.monotone (Fin.zero_le kPred)
        rwa [Q.point_zero zero_le_one] at this
      have hb_le_1 : b ≤ 1 := by
        have := Q.strictMono_point.monotone (Fin.le_last kSucc)
        rwa [Q.point_last zero_le_one] at this
      let g₁ : WienerPathSpace :=
        ⟨⟨fun t ↦ 2 * linearBump a (1 / 2) b (t : ℝ),
            ((continuous_linearBump a (1 / 2) b).comp continuous_induced_dom).const_mul 2⟩,
          by change 2 * linearBump a (1 / 2) b (0 : ℝ) = 0
             rw [linearBump_eq_zero_of_le_left ha h0_le_a, mul_zero]⟩
      have hg₁_half : g₁.1 uHalf = 2 := by
        change 2 * linearBump a (1 / 2) b (1 / 2) = 2
        rw [linearBump_self ha hb, mul_one]
      have hg₁_mem : g₁ ∈ E \ F := ⟨Set.mem_univ _, fun hFmem ↦ by
        obtain ⟨j₁, hj₁⟩ := intervalPartition_exists_point_eq zero_le_one halfPartition
          half_mem_halfPartition (by norm_num)
        have hval := hFmem j₁
        have hpt : halfPartition.rightUnit j₁ = uHalf := by ext; exact hj₁
        rw [hpt, hg₁_half] at hval
        norm_num at hval⟩
      let mPrev : Fin (Q.n + 1) :=
        ⟨Q.n - 1, by have := intervalPartition_n_pos_of_lt zero_lt_one Q; omega⟩
      have hmPrev_lt : Q.point mPrev < 1 := by
        have hlt_fin : mPrev < Fin.last Q.n := Fin.mk_lt_mk.mpr (by
          have := intervalPartition_n_pos_of_lt zero_lt_one Q; simp; omega)
        have hlt := Q.strictMono_point hlt_fin
        rwa [Q.point_last zero_le_one] at hlt
      have h0_le_mPrev : (0 : ℝ) ≤ Q.point mPrev := by
        have := Q.strictMono_point.monotone (Fin.zero_le mPrev)
        rwa [Q.point_zero zero_le_one] at this
      let g₂ : WienerPathSpace :=
        ⟨⟨fun t ↦ 2 * linearRamp (Q.point mPrev) 1 (t : ℝ),
            ((continuous_linearRamp (Q.point mPrev) 1).comp continuous_induced_dom).const_mul 2⟩,
          by change 2 * linearRamp (Q.point mPrev) 1 (0 : ℝ) = 0
             rw [linearRamp_eq_zero_of_le hmPrev_lt h0_le_mPrev, mul_zero]⟩
      have hg₂_one : g₂.1 1 = 2 := by
        change 2 * linearRamp (Q.point mPrev) 1 1 = 2
        rw [linearRamp_self hmPrev_lt, mul_one]
      have hg₂_mem : g₂ ∈ E \ F := ⟨Set.mem_univ _, fun hFmem ↦ by
        obtain ⟨j₂, hj₂⟩ := intervalPartition_exists_point_eq zero_le_one halfPartition
          halfPartition.b_mem (by norm_num)
        have hval := hFmem j₂
        have hpt : halfPartition.rightUnit j₂ = 1 := by ext; exact hj₂
        rw [hpt, hg₂_one] at hval
        norm_num at hval⟩
      rw [hQ] at hg₁_mem hg₂_mem
      have h0_in : zeroPath ∈ wienerCylinder Q D := by
        intro i
        change (0 : ℝ) ∈ D i
        by_cases hi1 : Q.posPoint i = 1
        · have h1 : g₁.1 (Q.rightUnit i) = 0 := by
            change 2 * linearBump a (1 / 2) b (Q.posPoint i) = 0
            rw [hi1, linearBump_eq_zero_of_right_le hb hb_le_1, mul_zero]
          simpa [h1] using hg₁_mem i
        · have hm_ne_last : i.succ ≠ Fin.last Q.n := by
            intro heq
            apply hi1
            change Q.point i.succ = 1
            rw [heq, Q.point_last zero_le_one]
          have hm_le : i.succ ≤ mPrev := by
            change i.succ.val ≤ Q.n - 1
            have := i.succ.isLt
            have hval : i.succ.val ≠ Q.n := fun hv ↦ hm_ne_last (Fin.ext hv)
            omega
          have hqr_le : Q.posPoint i ≤ Q.point mPrev :=
            Q.strictMono_point.monotone hm_le
          have h2 : g₂.1 (Q.rightUnit i) = 0 := by
            change 2 * linearRamp (Q.point mPrev) 1 (Q.posPoint i) = 0
            rw [linearRamp_eq_zero_of_le hmPrev_lt hqr_le, mul_zero]
          simpa [h2] using hg₂_mem i
      exact h0_not_mem (hQ ▸ h0_in)
    · let S : Finset (Fin (Q.n + 1)) := Finset.univ.filter fun m ↦ Q.point m < 1 / 2
      have h0S : (0 : Fin (Q.n + 1)) ∈ S := by
        simp [S, Q.point_zero zero_le_one]
      let m := S.max' ⟨0, h0S⟩
      have hm_lt : Q.point m < 1 / 2 := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
      have hm_ne_last : m ≠ Fin.last Q.n := by
        intro heq; rw [heq, Q.point_last zero_le_one] at hm_lt; norm_num at hm_lt
      obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hm_ne_last
      have hleft_lt : Q.point j.castSucc < 1 / 2 := by
        rw [hj]; exact hm_lt
      have hhalf_lt_right : 1 / 2 < Q.posPoint j := by
        have hle : 1 / 2 ≤ Q.posPoint j := by
          by_contra hlt
          have hsucc_mem : j.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩
          have hle_m := S.le_max' j.succ hsucc_mem
          change j.succ ≤ m at hle_m
          rw [← hj] at hle_m
          exact not_le_of_gt j.castSucc_lt_succ hle_m
        refine lt_of_le_of_ne hle fun heq ↦ hmem ?_
        rw [heq]; exact Q.point_mem j.succ
      have h0_le_left : (0 : ℝ) ≤ Q.point j.castSucc := by
        have := Q.strictMono_point.monotone (Fin.zero_le j.castSucc)
        rwa [Q.point_zero zero_le_one] at this
      let f₁ : WienerPathSpace :=
        ⟨⟨fun t ↦ 2 * linearBump (Q.point j.castSucc) (1 / 2) (Q.posPoint j) (t : ℝ),
            ((continuous_linearBump _ _ _).comp continuous_induced_dom).const_mul 2⟩,
          by change 2 * linearBump (Q.point j.castSucc) (1 / 2) (Q.posPoint j) (0 : ℝ) = 0
             rw [linearBump_eq_zero_of_le_left hleft_lt h0_le_left, mul_zero]⟩
      have hf₁_half : f₁.1 uHalf = 2 := by
        change 2 * linearBump (Q.point j.castSucc) (1 / 2) (Q.posPoint j) (1 / 2) = 2
        rw [linearBump_self hleft_lt hhalf_lt_right, mul_one]
      have hf₁_mem : f₁ ∈ E \ F := ⟨Set.mem_univ _, fun hFmem ↦ by
        obtain ⟨j₁, hj₁⟩ := intervalPartition_exists_point_eq zero_le_one halfPartition
          half_mem_halfPartition (by norm_num)
        have hval := hFmem j₁
        have hpt : halfPartition.rightUnit j₁ = uHalf := by ext; exact hj₁
        rw [hpt, hf₁_half] at hval
        norm_num at hval⟩
      rw [hQ] at hf₁_mem
      have h0_in : zeroPath ∈ wienerCylinder Q D := fun i ↦ by
        change (0 : ℝ) ∈ D i
        have hi_eq : f₁.1 (Q.rightUnit i) = 0 := by
          change 2 * linearBump (Q.point j.castSucc) (1 / 2) (Q.posPoint j) (Q.posPoint i) = 0
          rcases lt_or_ge i j with hij | hji
          · have hle : Q.posPoint i ≤ Q.point j.castSucc :=
              Q.strictMono_point.monotone (Fin.succ_le_castSucc_iff.mpr hij)
            rw [linearBump_eq_zero_of_le_left hleft_lt hle, mul_zero]
          · have hle : Q.posPoint j ≤ Q.posPoint i :=
              Q.strictMono_point.monotone (Fin.succ_le_succ_iff.mpr hji)
            rw [linearBump_eq_zero_of_right_le hhalf_lt_right hle, mul_zero]
        simpa [hi_eq] using hf₁_mem i
      exact h0_not_mem (hQ ▸ h0_in)
  exact ⟨E, F, hE, hF, hnot, fun hring ↦ hnot (hring.sdiff_mem hE hF)⟩

end Prop610Counterexample

/-! ### Equation (6.4) raw integral disproof and repaired Wiener Gaussian transition integral -/

section WienerGaussianIntegral

/-- Unhalved-exponent transition kernel from Equation `(6.7)` (`\label{eqn:wiener_measure}`),
`(2π Δt)⁻¹/² exp(-(x - x₀)² / Δt)`. -/
@[expose] def wienerRawKernel (dt xPrev x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((√(2 * Real.pi * dt))⁻¹ * Real.exp (-(x - xPrev) ^ 2 / dt))

theorem wienerRawKernel_def (dt xPrev x : ℝ) :
    wienerRawKernel dt xPrev x =
      ENNReal.ofReal ((√(2 * Real.pi * dt))⁻¹ * Real.exp (-(x - xPrev) ^ 2 / dt)) := rfl

@[fun_prop] theorem measurable_wienerRawKernel (dt : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ wienerRawKernel dt p.1 p.2 := by
  unfold wienerRawKernel; fun_prop

theorem wienerRawKernel_eq_mul_gaussianPDF {dt : ℝ} (hdt : 0 < dt) (xPrev x : ℝ) :
    wienerRawKernel dt xPrev x =
      ENNReal.ofReal (√2)⁻¹ * gaussianPDF xPrev (Real.toNNReal (dt / 2)) x := by
  rw [wienerRawKernel_def, gaussianPDF_def, gaussianPDFReal_def,
    Real.coe_toNNReal _ (by positivity)]
  have h1 : (√(2 * Real.pi * dt))⁻¹ * Real.exp (-(x - xPrev) ^ 2 / dt) =
      (√2)⁻¹ * ((√(2 * Real.pi * (dt / 2 : ℝ)))⁻¹ *
        Real.exp (-(x - xPrev) ^ 2 / (2 * (dt / 2 : ℝ)))) := by
    have hmul : 2 * Real.pi * dt = 2 * (2 * Real.pi * (dt / 2)) := by ring
    rw [hmul, Real.sqrt_mul zero_le_two, mul_inv]
    ring_nf
  rw [h1, ENNReal.ofReal_mul (by positivity)]

/-- Standard Wiener Gaussian transition kernel `(2π Δt)⁻¹/² exp(-(x - x₀)² / (2 Δt))`,
matching `gaussianPDF xPrev (Real.toNNReal dt) x`. -/
@[expose] def wienerGaussKernel (dt xPrev x : ℝ) : ℝ≥0∞ :=
  gaussianPDF xPrev (Real.toNNReal dt) x

theorem wienerGaussKernel_def (dt xPrev x : ℝ) :
    wienerGaussKernel dt xPrev x = gaussianPDF xPrev (Real.toNNReal dt) x := rfl

theorem wienerGaussKernel_eq_ofReal {dt : ℝ} (hdt : 0 < dt) (xPrev x : ℝ) :
    wienerGaussKernel dt xPrev x =
      ENNReal.ofReal ((1 / √(2 * Real.pi * dt)) * Real.exp (-(x - xPrev) ^ 2 / (2 * dt))) := by
  rw [wienerGaussKernel_def, gaussianPDF_def, gaussianPDFReal_def, Real.coe_toNNReal _ hdt.le,
    one_div]

@[fun_prop] theorem measurable_wienerGaussKernel (dt : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ wienerGaussKernel dt p.1 p.2 := by
  rw [show (fun p : ℝ × ℝ ↦ wienerGaussKernel dt p.1 p.2) =
      fun p : ℝ × ℝ ↦ gaussianPDF p.1 (Real.toNNReal dt) p.2 from funext fun _ ↦
        wienerGaussKernel_def _ _ _]
  exact measurable_uncurry_gaussianPDF.comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

/-- Iterated transition integral helper over `k` remaining time points `t : Fin (k + 1) → ℝ`
starting at `xPrev`. -/
@[expose] def iterTransitionIntegral (K : ℝ → ℝ → ℝ → ℝ≥0∞) :
    (k : ℕ) → (Fin (k + 1) → ℝ) → (Fin k → Set ℝ) → ℝ → ℝ≥0∞
  | 0, _, _, _ => 1
  | k + 1, t, B, xPrev =>
      ∫⁻ x in B 0, K (t 1 - t 0) xPrev x *
        iterTransitionIntegral K k (fun j ↦ t j.succ) (fun j ↦ B j.succ) x

@[simp] theorem iterTransitionIntegral_zero (K : ℝ → ℝ → ℝ → ℝ≥0∞) (t : Fin 1 → ℝ)
    (B : Fin 0 → Set ℝ) (xPrev : ℝ) : iterTransitionIntegral K 0 t B xPrev = 1 := rfl

@[simp] theorem iterTransitionIntegral_succ (K : ℝ → ℝ → ℝ → ℝ≥0∞) (k : ℕ)
    (t : Fin (k + 2) → ℝ) (B : Fin (k + 1) → Set ℝ) (xPrev : ℝ) :
    iterTransitionIntegral K (k + 1) t B xPrev =
      ∫⁻ x in B 0, K (t 1 - t 0) xPrev x *
        iterTransitionIntegral K k (fun j ↦ t j.succ) (fun j ↦ B j.succ) x := rfl

/-- Raw iterated integral from Equation `(6.7)` (`\label{eqn:wiener_measure}`) without the `1/2`
factor in the exponent. -/
@[expose] def wienerCylinderRawIntegral (P : IntervalPartition 0 1) (B : Fin P.n → Set ℝ) :
    ℝ≥0∞ :=
  iterTransitionIntegral wienerRawKernel P.n P.point B 0

theorem wienerCylinderRawIntegral_def (P : IntervalPartition 0 1) (B : Fin P.n → Set ℝ) :
    wienerCylinderRawIntegral P B = iterTransitionIntegral wienerRawKernel P.n P.point B 0 := rfl

/-- Repaired standard Wiener Gaussian iterated transition integral over `B : Fin P.n → Set ℝ`:
`∫⁻ x₁ in B 0, p_{t₁}(x₁) * ∫⁻ x₂ in B 1, p_{t₂-t₁}(x₂ - x₁) * ...` matching Eq. `(6.7)` with
the restored `1/2` factor in the Gaussian exponents. -/
@[expose] def wienerCylinderGaussianIntegral (P : IntervalPartition 0 1) (B : Fin P.n → Set ℝ) :
    ℝ≥0∞ :=
  iterTransitionIntegral wienerGaussKernel P.n P.point B 0

theorem wienerCylinderGaussianIntegral_def (P : IntervalPartition 0 1) (B : Fin P.n → Set ℝ) :
    wienerCylinderGaussianIntegral P B =
      iterTransitionIntegral wienerGaussKernel P.n P.point B 0 := rfl

private theorem iterTransitionIntegral_cast {K : ℝ → ℝ → ℝ → ℝ≥0∞} {n m : ℕ} (hnm : n = m)
    (t : Fin (n + 1) → ℝ) (B : Fin n → Set ℝ) (xPrev : ℝ) :
    iterTransitionIntegral K n t B xPrev =
      iterTransitionIntegral K m (fun k ↦ t (k.cast (by omega)))
        (fun i ↦ B (i.cast hnm.symm)) xPrev := by
  subst hnm; rfl

private theorem intervalPartition_bot_n : (⊥ : IntervalPartition 0 1).n = 1 := by
  have hpts : (⊥ : IntervalPartition 0 1).pts = {0, 1} := rfl
  have hcard := (⊥ : IntervalPartition 0 1).card_pts
  rw [hpts, Finset.card_pair (by norm_num)] at hcard
  omega

private theorem intervalPartition_halfPartition_n : halfPartition.n = 2 := by
  have hpts : halfPartition.pts = {0, 1 / 2, 1} := rfl
  have hcard := halfPartition.card_pts
  have hc : ({0, 1 / 2, 1} : Finset ℝ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
  rw [hpts, hc] at hcard
  omega

private theorem lintegral_wienerRawKernel {dt : ℝ} (hdt : 0 < dt) (xPrev : ℝ) :
    ∫⁻ x : ℝ, wienerRawKernel dt xPrev x = ENNReal.ofReal (√2)⁻¹ := by
  simp_rw [wienerRawKernel_eq_mul_gaussianPDF hdt xPrev]
  rw [lintegral_const_mul _ (measurable_gaussianPDF _ _),
    lintegral_gaussianPDF_eq_one xPrev (Real.toNNReal_pos.mpr (by positivity)).ne', mul_one]

private theorem iterTransitionIntegral_two_raw_univ {t : Fin 3 → ℝ}
    (h01 : t 0 < t 1) (h12 : t 1 < t 2) (x₀ : ℝ) :
    iterTransitionIntegral wienerRawKernel 2 t (fun _ ↦ Set.univ) x₀ =
      ENNReal.ofReal (1 / 2) := by
  dsimp [iterTransitionIntegral]
  simp only [Measure.restrict_univ, mul_one]
  have hdt2 : 0 < t 2 - t 1 := sub_pos.mpr h12
  simp_rw [lintegral_wienerRawKernel hdt2]
  rw [lintegral_mul_const' (ENNReal.ofReal (√2)⁻¹) _ ENNReal.ofReal_ne_top,
    lintegral_wienerRawKernel (sub_pos.mpr h01) x₀, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  norm_num

/-- **Counterexample to Equation (6.7) (`\label{eqn:wiener_measure}`)**: omitting the factor
`1/2` in the Gaussian exponent makes the integral depend on the choice of partition even for the
whole space `X`: `D({0, 1}, (ℝ)) = X = D({0, 1/2, 1}, (ℝ, ℝ))`, yet the raw integral assigns
`1 / √2` on `{0, 1}` and `1 / 2` on `{0, 1/2, 1}`. -/
theorem exists_counterexample_eqn_wiener_measure :
    ∃ P₁ P₂ : IntervalPartition 0 1,
      wienerCylinder P₁ (fun _ ↦ Set.univ) = wienerCylinder P₂ (fun _ ↦ Set.univ) ∧
      wienerCylinderRawIntegral P₁ (fun _ ↦ Set.univ) = ENNReal.ofReal (1 / √2) ∧
      wienerCylinderRawIntegral P₂ (fun _ ↦ Set.univ) = ENNReal.ofReal (1 / 2) ∧
      wienerCylinderRawIntegral P₁ (fun _ ↦ Set.univ) ≠
        wienerCylinderRawIntegral P₂ (fun _ ↦ Set.univ) := by
  have h1 : wienerCylinderRawIntegral (⊥ : IntervalPartition 0 1) (fun _ ↦ Set.univ) =
      ENNReal.ofReal (1 / √2) := by
    rw [wienerCylinderRawIntegral_def, iterTransitionIntegral_cast intervalPartition_bot_n]
    dsimp [iterTransitionIntegral]
    have hpos : 0 < (⊥ : IntervalPartition 0 1).point (Fin.cast (by simp [intervalPartition_bot_n])
        (1 : Fin 2)) - (⊥ : IntervalPartition 0 1).point
        (Fin.cast (by simp [intervalPartition_bot_n]) (0 : Fin 2)) :=
      sub_pos.mpr ((⊥ : IntervalPartition 0 1).strictMono_point (by simp [Fin.lt_def]))
    simp only [Measure.restrict_univ, mul_one, one_div]
    exact lintegral_wienerRawKernel hpos 0
  have h2 : wienerCylinderRawIntegral halfPartition (fun _ ↦ Set.univ) =
      ENNReal.ofReal (1 / 2) := by
    rw [wienerCylinderRawIntegral_def,
      iterTransitionIntegral_cast intervalPartition_halfPartition_n]
    exact iterTransitionIntegral_two_raw_univ
      (halfPartition.strictMono_point (by simp [Fin.lt_def]))
      (halfPartition.strictMono_point (by simp [Fin.lt_def])) 0
  refine ⟨⊥, halfPartition, by ext f; simp, h1, h2, ?_⟩
  rw [h1, h2, ne_eq, ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]
  intro heq
  have hsq : (1 / √2 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [heq]
  rw [div_pow, one_pow, Real.sq_sqrt zero_le_two] at hsq
  norm_num at hsq

end WienerGaussianIntegral

/-! ### Identification with `stdWienerMeasure` and Proposition 6.11 -/

section WienerPreMeasure

/-- Standard Wiener probability measure induced on `WienerPathSpace` by restricting
`ProbabilityTheory.stdWienerMeasure` along `Subtype.val`. -/
@[expose] def stdWienerPathMeasure : Measure WienerPathSpace :=
  (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).comap Subtype.val

theorem stdWienerPathMeasure_def :
    stdWienerPathMeasure =
      (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).comap Subtype.val := rfl

private theorem measurableSet_wienerPathSet :
    MeasurableSet {γ : C(unitInterval, ℝ) | γ 0 = 0} :=
  (measurableSet_singleton (0 : ℝ)).preimage (ContinuousMap.measurable_eval 0)

private theorem measurableEmbedding_wienerPathVal :
    MeasurableEmbedding (Subtype.val : WienerPathSpace → C(unitInterval, ℝ)) :=
  MeasurableEmbedding.subtype_coe measurableSet_wienerPathSet

instance isProbabilityMeasure_stdWienerPathMeasure :
    IsProbabilityMeasure stdWienerPathMeasure := by
  refine measurableEmbedding_wienerPathVal.isProbabilityMeasure_comap ?_
  filter_upwards [ProbabilityTheory.ae_eval_zero_wienerMeasure 1] with γ hγ
  exact ⟨⟨γ, hγ⟩, rfl⟩

theorem stdWienerPathMeasure_apply (E : Set WienerPathSpace) :
    stdWienerPathMeasure E =
      (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)) (Subtype.val '' E) :=
  measurableEmbedding_wienerPathVal.comap_apply _ E

theorem stdWienerPathMeasure_preimage {S : Set C(unitInterval, ℝ)} :
    stdWienerPathMeasure (Subtype.val ⁻¹' S) =
      (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)) S := by
  rw [stdWienerPathMeasure_apply, Set.image_preimage_eq_inter_range]
  have hrange : Set.range (Subtype.val : WienerPathSpace → C(unitInterval, ℝ)) =
      {γ : C(unitInterval, ℝ) | γ 0 = 0} := by
    ext γ; simp
  rw [hrange]
  have hae : S ∩ {γ : C(unitInterval, ℝ) | γ 0 = 0} =ᵐ[
      (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ))] S := by
    filter_upwards [ProbabilityTheory.ae_eval_zero_wienerMeasure 1] with γ hγ
    simp [hγ]
  exact measure_congr hae

/-- Joint transition density of `(γ(t₁), …, γ(t_k))` at `y : Fin k → ℝ` starting from `0` at
`t₀ = 0`: `∏ i : Fin k, p_{t_{i+1} - t_i}(y_i - y_{i-1})`. -/
private def iterGaussProdDensity (k : ℕ) (t : Fin (k + 1) → ℝ) (y : Fin k → ℝ) : ℝ≥0∞ :=
  ∏ i : Fin k, wienerGaussKernel (t i.succ - t i.castSucc) (Fin.cases (0 : ℝ) y i.castSucc) (y i)

private theorem measurable_finCases_zero {k : ℕ} (j : Fin (k + 1)) :
    Measurable fun y : Fin k → ℝ ↦ (Fin.cases (0 : ℝ) y j : ℝ) := by
  cases j using Fin.cases with
  | zero =>
      simp only [Fin.cases_zero]
      exact measurable_const
  | succ m =>
      simp only [Fin.cases_succ]
      exact measurable_pi_apply m

private theorem measurable_iterGaussProdDensity {k : ℕ} (t : Fin (k + 1) → ℝ) :
    Measurable (iterGaussProdDensity k t) := by
  unfold iterGaussProdDensity
  induction (Finset.univ : Finset (Fin k)) using Finset.induction with
  | empty => simp
  | insert a s has ih =>
      simp_rw [Finset.prod_insert has]
      exact ((measurable_wienerGaussKernel _).comp
        ((measurable_finCases_zero a.castSucc).prodMk (measurable_pi_apply a))).mul ih

private theorem finCases_snoc_castSucc {k : ℕ} (y : Fin k → ℝ) (u : ℝ) (j : Fin (k + 1)) :
    (Fin.cases (0 : ℝ) (Fin.snoc y u) j.castSucc : ℝ) = Fin.cases (0 : ℝ) y j := by
  cases j using Fin.cases with
  | zero => rfl
  | succ m =>
      have hcs : m.succ.castSucc = m.castSucc.succ := (Fin.castSucc_succ m).symm
      rw [hcs, Fin.cases_succ, Fin.cases_succ, Fin.snoc_castSucc]

/-- Iterated left-recursive transition integral expressed as a product-measure `volume` integral
over `(Fin k → ℝ)`. -/
private def iterTransitionKernelPi (K : ℝ → ℝ → ℝ → ℝ≥0∞) :
    (k : ℕ) → (Fin (k + 1) → ℝ) → (Fin k → Set ℝ) → ℝ → (Fin k → ℝ) → ℝ≥0∞
  | 0, _, _, _, _ => 1
  | k + 1, t, B, xPrev, x =>
      (B 0).indicator (K (t 1 - t 0) xPrev) (x 0) *
        iterTransitionKernelPi K k (fun j ↦ t j.succ) (fun j ↦ B j.succ) (x 0)
          (fun i ↦ x i.succ)

@[fun_prop] private theorem measurable_iterTransitionKernelPi :
    ∀ (k : ℕ) (t : Fin (k + 1) → ℝ) (B : Fin k → Set ℝ), (∀ i, MeasurableSet (B i)) →
      Measurable fun p : ℝ × (Fin k → ℝ) ↦
        iterTransitionKernelPi wienerGaussKernel k t B p.1 p.2
  | 0, _, _, _ => measurable_const
  | k + 1, t, B, hB => by
      dsimp [iterTransitionKernelPi]
      have hK : Measurable fun p : ℝ × (Fin (k + 1) → ℝ) ↦
          (B 0).indicator (wienerGaussKernel (t 1 - t 0) p.1) (p.2 0) :=
        Measurable.indicator ((measurable_wienerGaussKernel _).comp
          (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)))
          ((hB 0).preimage ((measurable_pi_apply 0).comp measurable_snd))
      have hih := measurable_iterTransitionKernelPi k (fun j ↦ t j.succ) (fun j ↦ B j.succ)
        fun j ↦ hB j.succ
      have harg : Measurable fun p : ℝ × (Fin (k + 1) → ℝ) ↦
          (p.2 0, fun i : Fin k ↦ p.2 i.succ) :=
        ((measurable_pi_apply 0).comp measurable_snd).prodMk
          (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.succ).comp measurable_snd)
      exact hK.mul (hih.comp harg)

private theorem iterTransitionIntegral_eq_lintegral_pi :
    ∀ (k : ℕ) (t : Fin (k + 1) → ℝ) (B : Fin k → Set ℝ),
      (∀ i, MeasurableSet (B i)) → ∀ xPrev : ℝ,
      iterTransitionIntegral wienerGaussKernel k t B xPrev =
        ∫⁻ x : Fin k → ℝ, iterTransitionKernelPi wienerGaussKernel k t B xPrev x := by
  intro k
  induction k with
  | zero =>
      intro t B _ xPrev
      rw [iterTransitionIntegral_zero, volume_pi, Measure.pi_of_empty]
      simp [iterTransitionKernelPi]
  | succ k ih =>
      intro t B hB xPrev
      rw [iterTransitionIntegral_succ, ← lintegral_indicator (hB 0)]
      have hprod :
          (∫⁻ y : ℝ, (B 0).indicator (fun x ↦ wienerGaussKernel (t 1 - t 0) xPrev x *
            iterTransitionIntegral wienerGaussKernel k (fun j ↦ t j.succ)
              (fun j ↦ B j.succ) x) y) =
          ∫⁻ y : ℝ, (B 0).indicator (wienerGaussKernel (t 1 - t 0) xPrev) y *
            ∫⁻ z : Fin k → ℝ, iterTransitionKernelPi wienerGaussKernel k
              (fun j ↦ t j.succ) (fun j ↦ B j.succ) y z := by
        refine lintegral_congr fun y ↦ ?_
        rw [Set.indicator_mul_left, ih (fun j ↦ t j.succ) (fun j ↦ B j.succ) (fun j ↦ hB j.succ) y]
      rw [hprod]
      have hmeas_g : Measurable fun p : ℝ × (Fin k → ℝ) ↦
          (B 0).indicator (wienerGaussKernel (t 1 - t 0) xPrev) p.1 *
            iterTransitionKernelPi wienerGaussKernel k (fun j ↦ t j.succ)
              (fun j ↦ B j.succ) p.1 p.2 := by
        have h1 : Measurable fun p : ℝ × (Fin k → ℝ) ↦
            (B 0).indicator (wienerGaussKernel (t 1 - t 0) xPrev) p.1 :=
          (Measurable.indicator ((measurable_wienerGaussKernel _).comp
            (measurable_const.prodMk measurable_id)) (hB 0)).comp measurable_fst
        have h2 := measurable_iterTransitionKernelPi k (fun j ↦ t j.succ) (fun j ↦ B j.succ)
          fun j ↦ hB j.succ
        exact h1.mul h2
      have h1_rhs : ∀ y : ℝ,
          (B 0).indicator (wienerGaussKernel (t 1 - t 0) xPrev) y *
            ∫⁻ z : Fin k → ℝ, iterTransitionKernelPi wienerGaussKernel k
              (fun j ↦ t j.succ) (fun j ↦ B j.succ) y z =
          ∫⁻ z : Fin k → ℝ,
            (B 0).indicator (wienerGaussKernel (t 1 - t 0) xPrev) y *
              iterTransitionKernelPi wienerGaussKernel k
                (fun j ↦ t j.succ) (fun j ↦ B j.succ) y z := fun y ↦ by
        have hm : Measurable fun z : Fin k → ℝ ↦
            iterTransitionKernelPi wienerGaussKernel k (fun j ↦ t j.succ) (fun j ↦ B j.succ) y z :=
          (measurable_iterTransitionKernelPi k (fun j ↦ t j.succ) (fun j ↦ B j.succ)
            fun j ↦ hB j.succ).comp (measurable_const.prodMk measurable_id)
        exact (lintegral_const_mul _ hm).symm
      simp_rw [h1_rhs]
      rw [← lintegral_prod _ hmeas_g.aemeasurable, ← Measure.volume_eq_prod]
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
      rw [← hmp.lintegral_comp hmeas_g]
      refine lintegral_congr fun x ↦ ?_
      rfl

private theorem finCases_tail_castSucc {k : ℕ} (x : Fin (k + 1) → ℝ) (j : Fin k) :
    Fin.cases (x 0) (fun i ↦ x i.succ) j.castSucc = x j.castSucc := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ m =>
      cases j using Fin.cases with
      | zero => rfl
      | succ r =>
          have hr : (r.succ : Fin (m + 1)).castSucc = r.castSucc.succ := by
            simp [Fin.castSucc_succ]
          rw [hr, Fin.cases_succ]

private theorem iterTransitionKernelPi_eq_prod :
    ∀ (k : ℕ) (t : Fin (k + 1) → ℝ) (B : Fin k → Set ℝ) (xPrev : ℝ) (x : Fin k → ℝ),
      iterTransitionKernelPi wienerGaussKernel k t B xPrev x =
        (Set.pi Set.univ B).indicator
          (fun y ↦ ∏ i : Fin k,
            wienerGaussKernel (t i.succ - t i.castSucc)
              (Fin.cases xPrev y i.castSucc) (y i)) x
  | 0, _, _, _, _ => by simp [iterTransitionKernelPi]
  | k + 1, t, B, xPrev, x => by
      dsimp [iterTransitionKernelPi]
      rw [iterTransitionKernelPi_eq_prod k (fun j ↦ t j.succ) (fun j ↦ B j.succ) (x 0)
        (fun i ↦ x i.succ)]
      by_cases hx : x ∈ Set.pi Set.univ B
      · have hx0 : x 0 ∈ B 0 := hx 0 (Set.mem_univ 0)
        have hxtail : (fun i : Fin k ↦ x i.succ) ∈ Set.pi Set.univ (fun j ↦ B j.succ) :=
          fun j _ ↦ hx j.succ (Set.mem_univ _)
        simp only [Set.indicator_of_mem hx0, Set.indicator_of_mem hxtail, Set.indicator_of_mem hx]
        rw [Fin.prod_univ_succ]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj1 : j.succ.castSucc = j.castSucc.succ := (Fin.castSucc_succ j).symm
        rw [hj1, Fin.cases_succ, finCases_tail_castSucc]
      · simp only [Set.indicator_of_notMem hx]
        by_cases hx0 : x 0 ∈ B 0
        · have hnt : (fun i : Fin k ↦ x i.succ) ∉ Set.pi Set.univ (fun j ↦ B j.succ) := by
            intro ht; apply hx; intro i _
            cases i using Fin.cases with
            | zero => exact hx0
            | succ j => exact ht j (Set.mem_univ _)
          simp [Set.indicator_of_notMem hnt]
        · simp [Set.indicator_of_notMem hx0]

private theorem iterTransitionIntegral_eq_withDensity :
    ∀ (k : ℕ) (t : Fin (k + 1) → ℝ) (B : Fin k → Set ℝ),
      (∀ i, MeasurableSet (B i)) →
      iterTransitionIntegral wienerGaussKernel k t B 0 =
        (volume.withDensity (iterGaussProdDensity k t)) (Set.pi Set.univ B) := by
  intro k t B hB
  rw [iterTransitionIntegral_eq_lintegral_pi k t B hB 0,
    withDensity_apply _ (MeasurableSet.univ_pi hB),
    ← lintegral_indicator (MeasurableSet.univ_pi hB)]
  refine lintegral_congr fun x ↦ ?_
  exact iterTransitionKernelPi_eq_prod k t B 0 x

private theorem map_eval_wienerMeasure_eq_withDensity :
    ∀ (k : ℕ) (t : Fin (k + 1) → unitInterval),
      t 0 = 0 → StrictMono t →
      (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).map
        (fun γ (i : Fin k) ↦ γ (t i.succ)) =
        volume.withDensity (iterGaussProdDensity k fun j ↦ (t j : ℝ)) := by
  intro k
  induction k with
  | zero =>
      intro t _ _
      ext S _
      have heq0 : (fun (γ : C(unitInterval, ℝ)) (i : Fin 0) ↦ γ (t i.succ)) =
          fun _ ↦ Fin.elim0 := by
        ext γ i; exact Fin.elim0 i
      rw [heq0, Measure.map_apply measurable_const (MeasurableSet.of_discrete)]
      rw [withDensity_apply _ (MeasurableSet.of_discrete), volume_pi, Measure.pi_of_empty,
        ← lintegral_indicator (MeasurableSet.of_discrete), lintegral_dirac' _
          (Measurable.indicator (measurable_iterGaussProdDensity _) (MeasurableSet.of_discrete))]
      by_cases h0 : (Fin.elim0 : Fin 0 → ℝ) ∈ S
      · have hpre : (fun (_ : C(unitInterval, ℝ)) ↦ (Fin.elim0 : Fin 0 → ℝ)) ⁻¹' S = Set.univ := by
          ext γ; simp [h0]
        have h0' : (fun a : Fin 0 ↦ (isEmptyElim a : ℝ)) ∈ S := by convert h0
        rw [hpre, measure_univ, Set.indicator_of_mem h0']
        simp [iterGaussProdDensity]
      · have hpre : (fun (_ : C(unitInterval, ℝ)) ↦ (Fin.elim0 : Fin 0 → ℝ)) ⁻¹' S = ∅ := by
          ext γ; simp [h0]
        have h0' : (fun a : Fin 0 ↦ (isEmptyElim a : ℝ)) ∉ S := by convert h0
        rw [hpre, measure_empty, Set.indicator_of_notMem h0']
  | succ k ih =>
      intro t ht0 htmono
      let W : Measure C(unitInterval, ℝ) := ProbabilityTheory.stdWienerMeasure
      let tInit : Fin (k + 1) → unitInterval := fun j ↦ t j.castSucc
      have htInit0 : tInit 0 = 0 := by simp [tInit, ht0]
      have htInit_mono : StrictMono tInit := fun _ _ h ↦ htmono h
      have hih := ih tInit htInit0 htInit_mono
      let Y : C(unitInterval, ℝ) → (Fin k → ℝ) := fun γ i ↦ γ (tInit i.succ)
      let Z : C(unitInterval, ℝ) → ℝ := fun γ ↦
        γ (t (Fin.last k).succ) - γ (t (Fin.last k).castSucc)
      let J : Finset unitInterval := Finset.univ.image tInit
      have hJs : ∀ u ∈ J, u ≤ t (Fin.last k).castSucc := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
        exact htmono.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
      have hind_eval : IndepFun Z (ContinuousMap.evalFinset J) W :=
        ProbabilityTheory.indepFun_sub_eval_evalFinset_wienerMeasure 1
          (htmono.monotone (Fin.castSucc_le_succ (Fin.last k))) J hJs
      let φY : (J → ℝ) → (Fin k → ℝ) := fun v i ↦
        v ⟨tInit i.succ, Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, rfl⟩⟩
      have hφY_meas : Measurable φY := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      have hind : IndepFun Y Z W := by
        have hcomp : φY ∘ ContinuousMap.evalFinset J = Y := by
          ext γ i; simp [φY, ContinuousMap.evalFinset_apply, Y]
        simpa [hcomp] using (hind_eval.comp measurable_id hφY_meas).symm
      have hY_meas : Measurable Y :=
        measurable_pi_iff.mpr fun i ↦ ContinuousMap.measurable_eval (tInit i.succ)
      have hZ_meas : Measurable Z :=
        (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
      let dtLast : ℝ := (t (Fin.last k).succ : ℝ) - (t (Fin.last k).castSucc : ℝ)
      have hdtLast_pos : 0 < dtLast := sub_pos.mpr
        (htmono (Fin.castSucc_lt_succ (i := Fin.last k)))
      let vLast : ℝ≥0 := ⟨dtLast, hdtLast_pos.le⟩
      have hvLast_ne : vLast ≠ 0 := by
        intro hv; apply hdtLast_pos.ne'
        exact congrArg NNReal.toReal hv
      have hlawZ : W.map Z = gaussianReal 0 vLast := by
        have hle : t (Fin.last k).castSucc ≤ t (Fin.last k).succ :=
          (htmono (Fin.castSucc_lt_succ (i := Fin.last k))).le
        have hl := ProbabilityTheory.hasLaw_sub_eval_wienerMeasure 1 hle
        refine hl.map_eq.trans ?_
        congr 1
        exact one_mul vLast
      have hprod_map : W.map (fun γ ↦ (Y γ, Z γ)) = (W.map Y).prod (gaussianReal 0 vLast) := by
        rw [hind.map_prod_eq_prod_map_map hY_meas.aemeasurable hZ_meas.aemeasurable, hlawZ]
      let Ψ : (Fin k → ℝ) × ℝ → (Fin (k + 1) → ℝ) := fun p ↦
        Fin.snoc p.1 (Fin.cases (0 : ℝ) p.1 (Fin.last k) + p.2)
      have hΨ_meas : Measurable Ψ := by
        refine measurable_pi_iff.mpr fun i ↦ ?_
        cases i using Fin.lastCases with
        | last =>
            simp only [Ψ, Fin.snoc_last]
            exact ((measurable_finCases_zero (Fin.last k)).comp measurable_fst).add measurable_snd
        | cast j =>
            simp only [Ψ, Fin.snoc_castSucc]
            exact (measurable_pi_apply j).comp measurable_fst
      have hcomp_ae :
          (fun γ (i : Fin (k + 1)) ↦ γ (t i.succ)) =ᵐ[W] Ψ ∘ (fun γ ↦ (Y γ, Z γ)) := by
        filter_upwards [ProbabilityTheory.ae_eval_zero_wienerMeasure 1] with γ hγ0
        ext i
        cases i using Fin.lastCases with
        | last =>
            simp only [Function.comp_apply, Ψ, Fin.snoc_last, Fin.succ_last]
            cases k with
            | zero =>
                have hzero : (Fin.last 0 : Fin 1).castSucc = (0 : Fin 2) := rfl
                change γ (t (Fin.last 0).succ) =
                  (0 : ℝ) + (γ (t (Fin.last 0).succ) - γ (t (Fin.last 0).castSucc))
                rw [hzero, ht0, hγ0]; ring
            | succ m =>
                have hlast : (Fin.last (m + 1) : Fin (m + 2)) = (Fin.last m).succ := rfl
                rw [hlast, Fin.cases_succ]
                simp only [Y, tInit, Z]
                change γ (t (Fin.last (m + 1)).succ) =
                  γ (t (Fin.last m).succ.castSucc) +
                    (γ (t (Fin.last (m + 1)).succ) - γ (t (Fin.last (m + 1)).castSucc))
                have hpt : (Fin.last m).succ.castSucc = (Fin.last (m + 1)).castSucc := rfl
                rw [hpt]; ring
        | cast j =>
            simp only [Function.comp_apply, Ψ, Fin.snoc_castSucc, Y, tInit, Fin.succ_castSucc]
      rw [Measure.map_congr hcomp_ae, ← Measure.map_map hΨ_meas (hY_meas.prodMk hZ_meas),
        hprod_map, hih, gaussianReal_of_var_ne_zero _ hvLast_ne]
      ext S hS
      have hpair_meas : Measurable fun p : (Fin k → ℝ) × ℝ ↦
          iterGaussProdDensity k (fun j ↦ (tInit j : ℝ)) p.1 * gaussianPDF 0 vLast p.2 :=
        ((measurable_iterGaussProdDensity _).comp measurable_fst).mul
          ((measurable_gaussianPDF _ _).comp measurable_snd)
      rw [Measure.map_apply hΨ_meas hS, withDensity_apply _ hS,
        prod_withDensity (measurable_iterGaussProdDensity _) (measurable_gaussianPDF _ _),
        withDensity_apply _ (hS.preimage hΨ_meas), ← lintegral_indicator (hS.preimage hΨ_meas),
        ← lintegral_indicator hS,
        lintegral_prod _ (Measurable.indicator hpair_meas (hS.preimage hΨ_meas)).aemeasurable]
      have hinner : ∀ y : Fin k → ℝ,
          (∫⁻ z : ℝ, (Ψ ⁻¹' S).indicator
            (fun p ↦ iterGaussProdDensity k (fun j ↦ (tInit j : ℝ)) p.1 * gaussianPDF 0 vLast p.2)
            (y, z)) =
          ∫⁻ u : ℝ, S.indicator (iterGaussProdDensity (k + 1) fun j ↦ (t j : ℝ))
            (Fin.snoc y u) := by
        intro y
        let yLast : ℝ := Fin.cases (0 : ℝ) y (Fin.last k)
        rw [← lintegral_add_right_eq_self _ (-yLast)]
        refine lintegral_congr fun u ↦ ?_
        have hadd : yLast + (u + -yLast) = u := by ring
        have hΨu : Ψ (y, u + -yLast) = Fin.snoc y u := by
          dsimp [Ψ]; rw [hadd]
        have hpdf : gaussianPDF 0 vLast (u + -yLast) = wienerGaussKernel dtLast yLast u := by
          dsimp only [wienerGaussKernel, gaussianPDF]
          rw [← sub_eq_add_neg, gaussianPDFReal_sub, zero_add]
          congr 1
          exact congrArg (fun v ↦ gaussianPDFReal yLast v u)
            (Subtype.ext (by simp [vLast, Real.coe_toNNReal _ hdtLast_pos.le]))
        have hdens :
            iterGaussProdDensity k (fun j ↦ (tInit j : ℝ)) y * wienerGaussKernel dtLast yLast u =
              iterGaussProdDensity (k + 1) (fun j ↦ (t j : ℝ)) (Fin.snoc y u) := by
          dsimp [iterGaussProdDensity]
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun i _ ↦ ?_
            have hcases_cs := finCases_snoc_castSucc y u i.castSucc
            simp only [tInit, Fin.snoc_castSucc, hcases_cs, Fin.succ_castSucc]
          · have hcases_last : (Fin.cases (0 : ℝ) (Fin.snoc y u) (Fin.last k).castSucc : ℝ) =
                yLast := finCases_snoc_castSucc y u (Fin.last k)
            simp only [Fin.snoc_last, hcases_last, dtLast]
        by_cases hu : Fin.snoc y u ∈ S
        · have hpre : (y, u + -yLast) ∈ Ψ ⁻¹' S := by simpa [Set.mem_preimage, hΨu] using hu
          rw [Set.indicator_of_mem hpre, Set.indicator_of_mem hu, hpdf, hdens]
        · have hpre : (y, u + -yLast) ∉ Ψ ⁻¹' S := by simpa [Set.mem_preimage, hΨu] using hu
          rw [Set.indicator_of_notMem hpre, Set.indicator_of_notMem hu]
      simp_rw [hinner]
      have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm
      have hsn_map : ∀ p : ℝ × (Fin k → ℝ),
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ)
            (Fin.last k)).symm p = Fin.snoc p.2 p.1 := by
        intro ⟨z, y⟩
        ext i
        cases i using Fin.lastCases with
        | last =>
            rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
              Fin.insertNth_apply_same, Fin.snoc_last]
        | cast j =>
            rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
            have hsa : (Fin.last k).succAbove j = j.castSucc :=
              congrArg (· j) Fin.succAbove_last
            rw [← hsa, Fin.insertNth_apply_succAbove, hsa, Fin.snoc_castSucc]
      have hsn_meas : Measurable fun p : ℝ × (Fin k → ℝ) ↦
          S.indicator (iterGaussProdDensity (k + 1) fun j ↦ (t j : ℝ)) (Fin.snoc p.2 p.1) := by
        have hcomp : (fun p : ℝ × (Fin k → ℝ) ↦
            S.indicator (iterGaussProdDensity (k + 1) fun j ↦ (t j : ℝ)) (Fin.snoc p.2 p.1)) =
            (S.indicator (iterGaussProdDensity (k + 1) fun j ↦ (t j : ℝ))) ∘
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ)
                (Fin.last k)).symm :=
          funext fun p ↦ congrArg _ (hsn_map p).symm
        rw [hcomp]
        exact (Measurable.indicator (measurable_iterGaussProdDensity _) hS).comp
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ)
            (Fin.last k)).symm.measurable
      rw [← hmp.lintegral_comp (Measurable.indicator (measurable_iterGaussProdDensity _) hS)]
      simp_rw [hsn_map]
      rw [Measure.volume_eq_prod, lintegral_prod_symm' _ hsn_meas]

theorem wienerCylinderGaussianIntegral_eq_stdWienerPathMeasure (P : IntervalPartition 0 1)
    {B : Fin P.n → Set ℝ} (hB : ∀ i, MeasurableSet (B i)) :
    wienerCylinderGaussianIntegral P B = stdWienerPathMeasure (wienerCylinder P B) := by
  have h1 := iterTransitionIntegral_eq_withDensity P.n P.point B hB
  have h2 := map_eval_wienerMeasure_eq_withDensity P.n P.pointUnit
    P.pointUnit_zero P.strictMono_pointUnit
  have hcoe : (fun j : Fin (P.n + 1) ↦ (P.pointUnit j : ℝ)) = P.point := rfl
  rw [hcoe] at h2
  have hmeas_eval :
      Measurable fun γ : C(unitInterval, ℝ) ↦ fun i : Fin P.n ↦ γ (P.pointUnit i.succ) :=
    measurable_pi_iff.mpr fun i ↦ ContinuousMap.measurable_eval _
  have hS : MeasurableSet (Set.pi Set.univ B) := MeasurableSet.univ_pi hB
  have hpre : wienerCylinder P B = Subtype.val ⁻¹'
      ((fun γ : C(unitInterval, ℝ) ↦ fun i : Fin P.n ↦ γ (P.pointUnit i.succ)) ⁻¹'
        Set.pi Set.univ B) := by
    ext f; simp [wienerCylinder, IntervalPartition.rightUnit, IntervalPartition.pointUnit,
      IntervalPartition.posPoint]
  rw [wienerCylinderGaussianIntegral_def, h1, ← h2,
    Measure.map_apply hmeas_eval hS, hpre, stdWienerPathMeasure_preimage]

private noncomputable def wienerRectangleContentFun (E : Set WienerPathSpace) : ℝ≥0∞ := by
  classical
  exact if h : E ∈ wienerRectangles then
    wienerCylinderGaussianIntegral h.choose h.choose_spec.choose else 0

private theorem wienerRectangleContentFun_eq {E : Set WienerPathSpace}
    (hE : E ∈ wienerRectangles) :
    wienerRectangleContentFun E = stdWienerPathMeasure E := by
  classical
  unfold wienerRectangleContentFun
  rw [dite_eq_left hE,
    wienerCylinderGaussianIntegral_eq_stdWienerPathMeasure _ hE.choose_spec.choose_spec.1,
    ← hE.choose_spec.choose_spec.2]

/-- Constructive `AddContent ℝ≥0∞ wienerRectangles` assigning the Gaussian cylinder measure
to every rectangular cylinder `D(P, B) ∈ wienerRectangles`. -/
noncomputable def wienerRectangleContent : AddContent ℝ≥0∞ wienerRectangles where
  toFun := wienerRectangleContentFun
  empty' := by
    rw [wienerRectangleContentFun_eq empty_mem_wienerRectangles, measure_empty]
  sUnion' J hJ hdisj hmem := by
    have hJ_meas : ∀ u ∈ J, MeasurableSet u := by
      intro u hu
      rcases hJ hu with ⟨P, B, hB, rfl⟩
      rw [wienerCylinder_eq_preimage]
      exact (MeasurableSet.univ_pi hB).preimage (measurable_wienerEval P)
    have hU : (⋃₀ (J : Set (Set WienerPathSpace))) = ⋃ u ∈ J, u := by ext x; simp
    rw [wienerRectangleContentFun_eq hmem, hU]
    exact (measure_biUnion_finset hdisj hJ_meas).trans
      (Finset.sum_congr rfl fun u hu ↦ (wienerRectangleContentFun_eq (hJ hu)).symm)

private theorem wienerRectangleContent_apply (E : Set WienerPathSpace) :
    wienerRectangleContent E = wienerRectangleContentFun E := rfl

theorem wienerRectangleContent_wienerCylinder (P : IntervalPartition 0 1) {B : Fin P.n → Set ℝ}
    (hB : ∀ i, MeasurableSet (B i)) :
    wienerRectangleContent (wienerCylinder P B) = wienerCylinderGaussianIntegral P B := by
  rw [wienerRectangleContent_apply, wienerRectangleContentFun_eq ⟨P, B, hB, rfl⟩,
    wienerCylinderGaussianIntegral_eq_stdWienerPathMeasure P hB]

/-- Constructive Gaussian cylinder pre-measure on `wienerCylinderRing` obtained by extending
`wienerRectangleContent` via `AddContent.supClosure`. -/
@[expose] def wienerPreMeasure : Set WienerPathSpace → ℝ≥0∞ :=
  wienerRectangleContent.supClosure isSetSemiring_wienerRectangles

theorem wienerPreMeasure_def :
    wienerPreMeasure = wienerRectangleContent.supClosure isSetSemiring_wienerRectangles := rfl

@[simp] theorem wienerPreMeasure_wienerCylinder (P : IntervalPartition 0 1) {B : Fin P.n → Set ℝ}
    (hB : ∀ i, MeasurableSet (B i)) :
    wienerPreMeasure (wienerCylinder P B) = wienerCylinderGaussianIntegral P B := by
  rw [wienerPreMeasure_def,
    AddContent.supClosure_apply_of_mem isSetSemiring_wienerRectangles wienerRectangleContent
      ⟨P, B, hB, rfl⟩,
    wienerRectangleContent_wienerCylinder P hB]

theorem wienerPreMeasure_eq_stdWienerPathMeasure {E : Set WienerPathSpace}
    (hE : E ∈ wienerCylinderRing) :
    wienerPreMeasure E = stdWienerPathMeasure E := by
  obtain ⟨P, hP⟩ := isSetSemiring_wienerRectangles.mem_supClosure_iff.mp hE
  rw [wienerPreMeasure_def,
    AddContent.supClosure_apply_finpartition isSetSemiring_wienerRectangles
      wienerRectangleContent hP]
  have hparts_meas : ∀ u ∈ P.parts, MeasurableSet u := by
    intro u hu
    rcases hP hu with ⟨Q, B, hB, rfl⟩
    rw [wienerCylinder_eq_preimage]
    exact (MeasurableSet.univ_pi hB).preimage (measurable_wienerEval Q)
  have hEq : (⋃ u ∈ P.parts, u) = E := by
    rw [← Finset.sup_set_eq_biUnion]
    change P.parts.sup id = E
    exact P.sup_parts
  calc ∑ u ∈ P.parts, wienerRectangleContent u
      = ∑ u ∈ P.parts, stdWienerPathMeasure u := Finset.sum_congr rfl fun u hu ↦ by
        rcases hP hu with ⟨Q, B, hB, rfl⟩
        rw [wienerRectangleContent_wienerCylinder Q hB,
          wienerCylinderGaussianIntegral_eq_stdWienerPathMeasure Q hB]
    _ = stdWienerPathMeasure (⋃ u ∈ P.parts, u) :=
        (measure_biUnion_finset P.disjoint hparts_meas).symm
    _ = stdWienerPathMeasure E := congrArg stdWienerPathMeasure hEq

/-- **Proposition 6.11**: `wienerPreMeasure` is a pre-measure (`IsPreMeasure`) on the cylinder
algebra / ring `wienerCylinderRing`. -/
theorem isPreMeasure_wienerPreMeasure :
    IsPreMeasure wienerCylinderRing wienerPreMeasure := by
  rw [isPreMeasure_iff]
  refine ⟨by rw [wienerPreMeasure_def, addContent_empty], fun E hE hdisj hU ↦ ?_⟩
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    let ⟨P, S, hS, hEq⟩ := wienerCylinderRing_subset_wienerBorelCylinders (hE n)
    hEq ▸ hS.preimage (measurable_wienerEval P)
  rw [wienerPreMeasure_eq_stdWienerPathMeasure hU, measure_iUnion hdisj hE_meas]
  refine tsum_congr fun n ↦ (wienerPreMeasure_eq_stdWienerPathMeasure (hE n)).symm

/-- `stdWienerPathMeasure` is also a pre-measure on the algebra `wienerBorelCylinders`. -/
theorem isPreMeasure_wienerBorelCylinders :
    IsPreMeasure wienerBorelCylinders stdWienerPathMeasure := by
  rw [isPreMeasure_iff]
  refine ⟨measure_empty, fun E hE hdisj _ ↦ measure_iUnion hdisj fun n ↦ ?_⟩
  rcases hE n with ⟨P, S, hS, hEq⟩
  rw [hEq]
  exact hS.preimage (measurable_wienerEval P)

theorem isSigmaFinitePreMeasure_wienerPreMeasure :
    IsSigmaFinitePreMeasure wienerCylinderRing wienerPreMeasure :=
  isSigmaFinitePreMeasure_of_univ_lt_top univ_mem_wienerCylinderRing (by
    rw [wienerPreMeasure_eq_stdWienerPathMeasure univ_mem_wienerCylinderRing, measure_univ]
    exact ENNReal.one_lt_top)

theorem measurableSpace_generateFrom_wienerCylinderRing_le :
    MeasurableSpace.generateFrom wienerCylinderRing ≤
      (inferInstance : MeasurableSpace WienerPathSpace) :=
  (generateFrom_minimal_iff wienerCylinderRing
    (inferInstance : MeasurableSpace WienerPathSpace)).mpr fun _ hE ↦
      let ⟨P, _S, hS, hEq⟩ := wienerCylinderRing_subset_wienerBorelCylinders hE
      hEq ▸ hS.preimage (measurable_wienerEval P)

/-- Uniqueness of the Carathéodory extension: on the cylinder `σ`-algebra
`MeasurableSpace.generateFrom wienerCylinderRing`, `stdWienerPathMeasure` coincides with the
Carathéodory extension of `wienerPreMeasure`. -/
theorem stdWienerPathMeasure_eq_caratheodoryExtension :
    stdWienerPathMeasure.trim measurableSpace_generateFrom_wienerCylinderRing_le =
      caratheodoryExtension isSetRing_wienerCylinderRing isPreMeasure_wienerPreMeasure := by
  refine caratheodory_extension_unique isSetRing_wienerCylinderRing
    isSigmaFinitePreMeasure_wienerPreMeasure _ _ ?_ ?_
  · intro E hE
    have hEm : MeasurableSet[MeasurableSpace.generateFrom wienerCylinderRing] E :=
      MeasurableSpace.measurableSet_generateFrom hE
    rw [trim_measurableSet_eq measurableSpace_generateFrom_wienerCylinderRing_le hEm,
      wienerPreMeasure_eq_stdWienerPathMeasure hE]
  · intro E hE
    exact caratheodoryExtension_apply_of_mem isSetRing_wienerCylinderRing
      isPreMeasure_wienerPreMeasure hE

end WienerPreMeasure

end Papers.arxiv_2211_14964


