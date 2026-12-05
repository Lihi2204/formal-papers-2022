module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpan Sadhukhan, "A Combinatorial Proof of
   the Existence of Dense subsets in R without the "Steinhaus" like Property", arXiv:2201.03735,
   https://arxiv.org/abs/2201.03735, DOI: https://doi.org/10.1080/00029890.2022.2144665.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Papers.arxiv_2201_03735.DifferenceGraph

import PaperLib.MeasureTheory.Group.SteinhausWeil
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Dense Subsets of `ℝ` Without the Steinhaus Difference Property

This module completes the formalization of Sadhukhan's construction (arXiv:2201.03735), building
a dense subset `P ⊆ ℝ` via connected-component shortest-path parity in `triadicDiffGraph`,
showing that `P` and `Pᶜ` are dense and independent, deducing that neither `P - P` nor `Pᶜ - Pᶜ`
contains any non-degenerate interval in `ℝ`, and verifying Lebesgue non-measurability via the
Steinhaus theorem.

## Main declarations

* `Papers.arxiv_2201_03735.componentRep`, `Papers.arxiv_2201_03735.componentEvenPart`,
  `Papers.arxiv_2201_03735.nonSteinhausSet`: choice of a base vertex `v_α` in each connected
  component `α` of `triadicDiffGraph`, the even-distance subset `P_α`, and `P = ⋃ α, P_α`.
* `Papers.arxiv_2201_03735.isBipartiteWith_nonSteinhausSet`: `(P, Pᶜ)` forms a bipartition of
  `triadicDiffGraph`.
* `Papers.arxiv_2201_03735.dense_nonSteinhausSet` and
  `Papers.arxiv_2201_03735.dense_compl_nonSteinhausSet`: both `P` and `Pᶜ` are dense in `ℝ`.
* `Papers.arxiv_2201_03735.exists_dense_subset_no_interval_diff`,
  `Papers.arxiv_2201_03735.exists_dense_subset_no_Ioo_diff`,
  `Papers.arxiv_2201_03735.exists_dense_subset_interior_diff_empty`: main existence theorem in
  order-connected-interval, open-interval, and empty-interior forms.
* `Papers.arxiv_2201_03735.not_nullMeasurableSet_of_no_interval_diff`,
  `Papers.arxiv_2201_03735.not_nullMeasurableSet_nonSteinhausSet`: Steinhaus-theorem proof that
  such sets `P` cannot be Lebesgue measurable.

## Source correspondence

* `main.tex`:
  * Introduction (lines 44–45, Lebesgue non-measurability from Steinhaus's theorem):
    `not_nullMeasurableSet_of_no_interval_diff`, `not_measurableSet_of_no_interval_diff`,
    `not_nullMeasurableSet_nonSteinhausSet`, `not_measurableSet_nonSteinhausSet`.
  * Theorem (lines 47–49): `exists_dense_subset_no_interval_diff`,
    `exists_dense_subset_no_Ioo_diff`, `exists_dense_subset_interior_diff_empty`.
  * Proof (line 57, connected-component choice, even-distance subset `P`, density of `P` and
    `Pᶜ`, bipartition, and `(P - P) ∩ S = ∅` contradiction): `componentRep`, `componentEvenPart`,
    `nonSteinhausSet`, `isBipartiteWith_nonSteinhausSet`, `dense_nonSteinhausSet`,
    `dense_compl_nonSteinhausSet`, `disjoint_nonSteinhausSet_sub_triadicOddSet`,
    `disjoint_compl_nonSteinhausSet_sub_triadicOddSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_03735

open Filter MeasureTheory Set Topology
open scoped Pointwise

/-- A chosen representative vertex `v_α ∈ α.supp` in each connected component `α` of
`triadicDiffGraph`. -/
noncomputable def componentRep (α : triadicDiffGraph.ConnectedComponent) : ℝ :=
  Classical.choose α.nonempty_supp

/-- Definitional unfolding of `componentRep`. -/
theorem componentRep_def (α : triadicDiffGraph.ConnectedComponent) :
    componentRep α = Classical.choose α.nonempty_supp :=
  (rfl)

/-- The representative `componentRep α` belongs to the component `α`. -/
theorem componentRep_mem_supp (α : triadicDiffGraph.ConnectedComponent) :
    componentRep α ∈ α.supp :=
  Classical.choose_spec α.nonempty_supp

/-- Applying `triadicDiffGraph.connectedComponentMk` to `componentRep α` recovers `α`. -/
@[simp]
theorem connectedComponentMk_componentRep (α : triadicDiffGraph.ConnectedComponent) :
    triadicDiffGraph.connectedComponentMk (componentRep α) = α :=
  (α.mem_supp_iff (componentRep α)).mp (componentRep_mem_supp α)

/-- Every vertex `x : ℝ` is reachable from its component representative in `triadicDiffGraph`. -/
theorem reachable_componentRep (x : ℝ) :
    triadicDiffGraph.Reachable x (componentRep (triadicDiffGraph.connectedComponentMk x)) :=
  SimpleGraph.ConnectedComponent.exact (by simp)

/-- The subset `P_α` of vertices in component `α` whose shortest path to `componentRep α` has
even length. -/
noncomputable def componentEvenPart (α : triadicDiffGraph.ConnectedComponent) : Set ℝ :=
  {x : ℝ | x ∈ α.supp ∧ Even (triadicDiffGraph.dist x (componentRep α))}

/-- Definitional unfolding of `componentEvenPart`. -/
theorem componentEvenPart_def (α : triadicDiffGraph.ConnectedComponent) :
    componentEvenPart α =
      {x : ℝ | x ∈ α.supp ∧ Even (triadicDiffGraph.dist x (componentRep α))} :=
  (rfl)

/-- Membership characterization for `componentEvenPart`. -/
@[simp]
theorem mem_componentEvenPart_iff {α : triadicDiffGraph.ConnectedComponent} {x : ℝ} :
    x ∈ componentEvenPart α ↔ x ∈ α.supp ∧ Even (triadicDiffGraph.dist x (componentRep α)) :=
  Iff.rfl

/-- The dense subset `P = ⋃ α, P_α ⊆ ℝ` constructed by shortest-path parity per connected
component of `triadicDiffGraph`. -/
noncomputable def nonSteinhausSet : Set ℝ :=
  ⋃ α : triadicDiffGraph.ConnectedComponent, componentEvenPart α

/-- Definitional unfolding of `nonSteinhausSet`. -/
theorem nonSteinhausSet_def :
    nonSteinhausSet = ⋃ α : triadicDiffGraph.ConnectedComponent, componentEvenPart α :=
  (rfl)

/-- Membership characterization for `nonSteinhausSet`. -/
@[simp]
theorem mem_nonSteinhausSet_iff {x : ℝ} :
    x ∈ nonSteinhausSet ↔
      Even (triadicDiffGraph.dist x (componentRep (triadicDiffGraph.connectedComponentMk x))) := by
  constructor
  · rintro ⟨_, ⟨α, rfl⟩, hxα, heven⟩
    have hcomp : triadicDiffGraph.connectedComponentMk x = α :=
      (α.mem_supp_iff x).mp hxα
    rwa [hcomp]
  · intro heven
    refine Set.mem_iUnion.mpr ⟨triadicDiffGraph.connectedComponentMk x, ?_⟩
    exact ⟨rfl, heven⟩

/-- Adjacent vertices in `triadicDiffGraph` lie on opposite sides of `nonSteinhausSet`. -/
theorem mem_nonSteinhausSet_iff_not_of_adj {x y : ℝ} (hxy : triadicDiffGraph.Adj x y) :
    x ∈ nonSteinhausSet ↔ y ∉ nonSteinhausSet := by
  have hcomp : triadicDiffGraph.connectedComponentMk y =
      triadicDiffGraph.connectedComponentMk x :=
    (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hxy).symm
  let v : ℝ := componentRep (triadicDiffGraph.connectedComponentMk x)
  have hrx : triadicDiffGraph.Reachable x v := reachable_componentRep x
  have hry : triadicDiffGraph.Reachable y v := by
    dsimp only [v]
    rw [← hcomp]
    exact reachable_componentRep y
  obtain ⟨p, hp⟩ := hrx.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := hry.exists_walk_length_eq_dist
  let w : triadicDiffGraph.Walk x x := SimpleGraph.Walk.cons hxy (q.append p.reverse)
  have heven_w : Even w.length := even_length_closed_walk_triadicDiffGraph x w
  have hlen_w : w.length = 1 + triadicDiffGraph.dist y v + triadicDiffGraph.dist x v := by
    simp only [w, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.length_reverse, hq, hp]
    omega
  rw [hlen_w] at heven_w
  rw [mem_nonSteinhausSet_iff, mem_nonSteinhausSet_iff, hcomp]
  change Even (triadicDiffGraph.dist x v) ↔ ¬ Even (triadicDiffGraph.dist y v)
  rw [Nat.even_add, Nat.add_comm 1, Nat.even_add_one] at heven_w
  tauto

/-- No two vertices in `nonSteinhausSet` are adjacent in `triadicDiffGraph`. -/
theorem not_adj_of_mem_nonSteinhausSet {x y : ℝ}
    (hx : x ∈ nonSteinhausSet) (hy : y ∈ nonSteinhausSet) : ¬ triadicDiffGraph.Adj x y :=
  fun hxy ↦ ((mem_nonSteinhausSet_iff_not_of_adj hxy).mp hx) hy

/-- No two vertices in `nonSteinhausSetᶜ` are adjacent in `triadicDiffGraph`. -/
theorem not_adj_of_mem_compl_nonSteinhausSet {x y : ℝ}
    (hx : x ∈ nonSteinhausSetᶜ) (hy : y ∈ nonSteinhausSetᶜ) : ¬ triadicDiffGraph.Adj x y :=
  fun hxy ↦ hx ((mem_nonSteinhausSet_iff_not_of_adj hxy).mpr hy)

/-- `nonSteinhausSet` and its complement form a bipartition of `triadicDiffGraph`. -/
theorem isBipartiteWith_nonSteinhausSet :
    triadicDiffGraph.IsBipartiteWith nonSteinhausSet nonSteinhausSetᶜ where
  disjoint := disjoint_compl_right
  mem_of_adj x y hxy := by
    by_cases hx : x ∈ nonSteinhausSet
    · exact Or.inl ⟨hx, (mem_nonSteinhausSet_iff_not_of_adj hxy).mp hx⟩
    · exact Or.inr ⟨hx, not_not.mp ((mem_nonSteinhausSet_iff_not_of_adj hxy).not.mp hx)⟩

/-- Every nonempty open interval `(a, b)` meets both `nonSteinhausSet` and `nonSteinhausSetᶜ`. -/
theorem exists_mem_and_compl_mem_Ioo {a b : ℝ} (hab : a < b) :
    (∃ x ∈ Set.Ioo a b, x ∈ nonSteinhausSet) ∧
      (∃ y ∈ Set.Ioo a b, y ∈ nonSteinhausSetᶜ) := by
  let x₀ : ℝ := (a + b) / 2
  have hx₀ : x₀ ∈ Set.Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  obtain ⟨s, hs, hs_lo, hs_hi⟩ :=
    exists_mem_triadicOddSet_Ioo_zero (by linarith : 0 < (b - a) / 2)
  let y₀ : ℝ := x₀ + s
  have hy₀ : y₀ ∈ Set.Ioo a b := ⟨by dsimp [y₀, x₀]; linarith, by dsimp [y₀, x₀]; linarith⟩
  have hadj : triadicDiffGraph.Adj x₀ y₀ := by
    rw [triadicDiffGraph_adj]
    have hsub : |x₀ - y₀| = s := by
      have : x₀ - y₀ = -s := by dsimp [y₀]; ring
      rw [this, abs_neg, abs_of_pos hs_lo]
    rwa [hsub]
  have hflip := mem_nonSteinhausSet_iff_not_of_adj hadj
  by_cases hx₀_mem : x₀ ∈ nonSteinhausSet
  · exact ⟨⟨x₀, hx₀, hx₀_mem⟩, ⟨y₀, hy₀, hflip.mp hx₀_mem⟩⟩
  · exact ⟨⟨y₀, hy₀, not_not.mp (hflip.not.mp hx₀_mem)⟩, ⟨x₀, hx₀, hx₀_mem⟩⟩

/-- `nonSteinhausSet` is dense in `ℝ`. -/
theorem dense_nonSteinhausSet : Dense nonSteinhausSet := by
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨⟨z, hz, hzP⟩, _⟩ := exists_mem_and_compl_mem_Ioo (by linarith : x - r < x + r)
  refine ⟨z, ?_, hzP⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- `nonSteinhausSetᶜ` is dense in `ℝ`. -/
theorem dense_compl_nonSteinhausSet : Dense nonSteinhausSetᶜ := by
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨_, ⟨z, hz, hzPc⟩⟩ := exists_mem_and_compl_mem_Ioo (by linarith : x - r < x + r)
  refine ⟨z, ?_, hzPc⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

private lemma disjoint_sub_triadicOddSet_of_indep {A : Set ℝ}
    (hind : ∀ ⦃x y : ℝ⦄, x ∈ A → y ∈ A → ¬ triadicDiffGraph.Adj x y) :
    Disjoint (A - A) triadicOddSet := by
  rw [Set.disjoint_left]
  rintro d ⟨x, hx, y, hy, rfl⟩ hd
  apply hind hx hy
  rw [triadicDiffGraph_adj, abs_mem_triadicOddSet_iff]
  exact hd

/-- The difference set `nonSteinhausSet - nonSteinhausSet` is disjoint from `triadicOddSet`. -/
theorem disjoint_nonSteinhausSet_sub_triadicOddSet :
    Disjoint (nonSteinhausSet - nonSteinhausSet) triadicOddSet :=
  disjoint_sub_triadicOddSet_of_indep fun _ _ hx hy ↦ not_adj_of_mem_nonSteinhausSet hx hy

/-- The difference set `nonSteinhausSetᶜ - nonSteinhausSetᶜ` is disjoint from `triadicOddSet`. -/
theorem disjoint_compl_nonSteinhausSet_sub_triadicOddSet :
    Disjoint (nonSteinhausSetᶜ - nonSteinhausSetᶜ) triadicOddSet :=
  disjoint_sub_triadicOddSet_of_indep fun _ _ hx hy ↦ not_adj_of_mem_compl_nonSteinhausSet hx hy

private lemma not_Ioo_subset_of_disjoint_triadicOddSet {D : Set ℝ}
    (hdisj : Disjoint D triadicOddSet) {a b : ℝ} (hab : a < b) : ¬ Set.Ioo a b ⊆ D := by
  intro hsub
  obtain ⟨s, hs_S, hs_Ioo⟩ := exists_mem_triadicOddSet_Ioo hab
  exact Set.disjoint_left.mp hdisj (hsub hs_Ioo) hs_S

private lemma not_ordConnected_subset_of_no_Ioo {D : Set ℝ}
    (hno : ∀ a b : ℝ, a < b → ¬ Set.Ioo a b ⊆ D) {I : Set ℝ}
    (hI : I.OrdConnected) (hne : I.Nontrivial) : ¬ I ⊆ D := by
  intro hsub
  obtain ⟨x, hx, y, hy, hxy⟩ := hne
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact hno x y hlt (Set.Ioo_subset_Icc_self.trans ((hI.out hx hy).trans hsub))
  · exact hno y x hgt (Set.Ioo_subset_Icc_self.trans ((hI.out hy hx).trans hsub))

private lemma interior_eq_empty_of_no_Ioo {D : Set ℝ}
    (hno : ∀ a b : ℝ, a < b → ¬ Set.Ioo a b ⊆ D) : interior D = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine hno (x - ε) (x + ε) (by linarith) ?_
  intro y hy
  refine hball ?_
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- No nonempty open interval `(a, b)` is contained in `nonSteinhausSet - nonSteinhausSet`. -/
theorem not_Ioo_subset_nonSteinhausSet_sub {a b : ℝ} (hab : a < b) :
    ¬ Set.Ioo a b ⊆ nonSteinhausSet - nonSteinhausSet :=
  not_Ioo_subset_of_disjoint_triadicOddSet disjoint_nonSteinhausSet_sub_triadicOddSet hab

/-- No nonempty open interval `(a, b)` is contained in `nonSteinhausSetᶜ - nonSteinhausSetᶜ`. -/
theorem not_Ioo_subset_compl_nonSteinhausSet_sub {a b : ℝ} (hab : a < b) :
    ¬ Set.Ioo a b ⊆ nonSteinhausSetᶜ - nonSteinhausSetᶜ :=
  not_Ioo_subset_of_disjoint_triadicOddSet disjoint_compl_nonSteinhausSet_sub_triadicOddSet hab

/-- No non-degenerate interval in `ℝ` is contained in `nonSteinhausSet - nonSteinhausSet`. -/
theorem not_ordConnected_subset_nonSteinhausSet_sub {I : Set ℝ}
    (hI : I.OrdConnected) (hne : I.Nontrivial) : ¬ I ⊆ nonSteinhausSet - nonSteinhausSet :=
  not_ordConnected_subset_of_no_Ioo (fun _ _ h ↦ not_Ioo_subset_nonSteinhausSet_sub h) hI hne

/-- No non-degenerate interval in `ℝ` is contained in `nonSteinhausSetᶜ - nonSteinhausSetᶜ`. -/
theorem not_ordConnected_subset_compl_nonSteinhausSet_sub {I : Set ℝ}
    (hI : I.OrdConnected) (hne : I.Nontrivial) :
    ¬ I ⊆ nonSteinhausSetᶜ - nonSteinhausSetᶜ :=
  not_ordConnected_subset_of_no_Ioo (fun _ _ h ↦ not_Ioo_subset_compl_nonSteinhausSet_sub h) hI hne

/-- The difference set `nonSteinhausSet - nonSteinhausSet` has empty interior. -/
theorem interior_nonSteinhausSet_sub_eq_empty :
    interior (nonSteinhausSet - nonSteinhausSet) = ∅ :=
  interior_eq_empty_of_no_Ioo fun _ _ h ↦ not_Ioo_subset_nonSteinhausSet_sub h

/-- The difference set `nonSteinhausSetᶜ - nonSteinhausSetᶜ` has empty interior. -/
theorem interior_compl_nonSteinhausSet_sub_eq_empty :
    interior (nonSteinhausSetᶜ - nonSteinhausSetᶜ) = ∅ :=
  interior_eq_empty_of_no_Ioo fun _ _ h ↦ not_Ioo_subset_compl_nonSteinhausSet_sub h

/-- **Main Theorem** (Sadhukhan, arXiv:2201.03735): there exists a dense subset `P ⊆ ℝ` such that
neither `P - P` nor `Pᶜ - Pᶜ` contains any non-degenerate interval in `ℝ`. -/
theorem exists_dense_subset_no_interval_diff :
    ∃ P : Set ℝ, Dense P ∧
      (∀ I : Set ℝ, I.OrdConnected → I.Nontrivial → ¬ I ⊆ P - P) ∧
      (∀ I : Set ℝ, I.OrdConnected → I.Nontrivial → ¬ I ⊆ Pᶜ - Pᶜ) :=
  ⟨nonSteinhausSet, dense_nonSteinhausSet,
    fun _ hI hne ↦ not_ordConnected_subset_nonSteinhausSet_sub hI hne,
    fun _ hI hne ↦ not_ordConnected_subset_compl_nonSteinhausSet_sub hI hne⟩

/-- Open-interval formulation of the main theorem: there exists a dense subset `P ⊆ ℝ` such that
neither `P - P` nor `Pᶜ - Pᶜ` contains any nonempty open interval `(a, b)`. -/
theorem exists_dense_subset_no_Ioo_diff :
    ∃ P : Set ℝ, Dense P ∧
      (∀ a b : ℝ, a < b → ¬ Set.Ioo a b ⊆ P - P) ∧
      (∀ a b : ℝ, a < b → ¬ Set.Ioo a b ⊆ Pᶜ - Pᶜ) :=
  ⟨nonSteinhausSet, dense_nonSteinhausSet,
    fun _ _ h ↦ not_Ioo_subset_nonSteinhausSet_sub h,
    fun _ _ h ↦ not_Ioo_subset_compl_nonSteinhausSet_sub h⟩

/-- Empty-interior formulation of the main theorem: there exists a dense subset `P ⊆ ℝ` such that
both `P - P` and `Pᶜ - Pᶜ` have empty interior. -/
theorem exists_dense_subset_interior_diff_empty :
    ∃ P : Set ℝ, Dense P ∧ interior (P - P) = ∅ ∧ interior (Pᶜ - Pᶜ) = ∅ :=
  ⟨nonSteinhausSet, dense_nonSteinhausSet,
    interior_nonSteinhausSet_sub_eq_empty, interior_compl_nonSteinhausSet_sub_eq_empty⟩

private lemma no_Ioo_diff_contradiction_of_nullMeasurableSet_pos {E : Set ℝ}
    (hno : ∀ a b : ℝ, a < b → ¬ Set.Ioo a b ⊆ E - E)
    (hE : NullMeasurableSet E volume) (hpos : 0 < volume E) : False := by
  have hnhds : E - E ∈ 𝓝 (0 : ℝ) :=
    sub_mem_nhds_zero_of_nullMeasurableSet_addHaar_pos (volume : Measure ℝ) hE hpos
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine hno (-ε) ε (by linarith) ?_
  intro x hx
  refine hball ?_
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact ⟨hx.1, hx.2⟩

/-- **Non-measurability via Steinhaus's theorem** (introduction remark): any subset `P ⊆ ℝ`
for which neither `P - P` nor `Pᶜ - Pᶜ` contains an open interval fails to be Lebesgue
null-measurable. -/
theorem not_nullMeasurableSet_of_no_interval_diff {P : Set ℝ}
    (hP : ∀ a b : ℝ, a < b → ¬ Set.Ioo a b ⊆ P - P)
    (hPc : ∀ a b : ℝ, a < b → ¬ Set.Ioo a b ⊆ Pᶜ - Pᶜ) :
    ¬ NullMeasurableSet P volume := by
  intro hPm
  have hP0 : volume P = 0 := by
    by_contra hne0
    exact no_Ioo_diff_contradiction_of_nullMeasurableSet_pos hP hPm (pos_iff_ne_zero.mpr hne0)
  have hPc_m : NullMeasurableSet Pᶜ volume := hPm.compl
  have hPc_pos : 0 < volume Pᶜ := by
    have hcov : volume (Set.univ : Set ℝ) ≤ volume P + volume Pᶜ := by
      simpa only [Set.union_compl_self] using measure_union_le P Pᶜ
    rw [Real.volume_univ, hP0, zero_add] at hcov
    exact lt_of_lt_of_le (WithTop.top_pos) hcov
  exact no_Ioo_diff_contradiction_of_nullMeasurableSet_pos hPc hPc_m hPc_pos

/-- Any subset `P ⊆ ℝ` for which neither `P - P` nor `Pᶜ - Pᶜ` contains an open interval is not
Borel measurable. -/
theorem not_measurableSet_of_no_interval_diff {P : Set ℝ}
    (hP : ∀ a b : ℝ, a < b → ¬ Set.Ioo a b ⊆ P - P)
    (hPc : ∀ a b : ℝ, a < b → ¬ Set.Ioo a b ⊆ Pᶜ - Pᶜ) :
    ¬ MeasurableSet P :=
  fun hm ↦ not_nullMeasurableSet_of_no_interval_diff hP hPc hm.nullMeasurableSet

/-- `nonSteinhausSet` is not Lebesgue null-measurable. -/
theorem not_nullMeasurableSet_nonSteinhausSet : ¬ NullMeasurableSet nonSteinhausSet volume :=
  not_nullMeasurableSet_of_no_interval_diff
    (fun _ _ h ↦ not_Ioo_subset_nonSteinhausSet_sub h)
    (fun _ _ h ↦ not_Ioo_subset_compl_nonSteinhausSet_sub h)

/-- `nonSteinhausSet` is not Borel measurable. -/
theorem not_measurableSet_nonSteinhausSet : ¬ MeasurableSet nonSteinhausSet :=
  fun hm ↦ not_nullMeasurableSet_nonSteinhausSet hm.nullMeasurableSet

end Papers.arxiv_2201_03735
