module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hossein Hojjat, Philipp Rümmer, "OptiRica: Towards an Efficient Optimizing Horn Solver",
arXiv:2211.12229 (EPTCS 373, 2022, pp. 35-43, DOI 10.4204/EPTCS.373.4),
https://arxiv.org/abs/2211.12229. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Order.Antichain
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.WellFounded

/-!
# Optimization Lattices and Monadic Combinators

Formalization of the lattice-based optimization framework from Section 2 of Hossein Hojjat and
Philipp Rümmer, *OptiRica: Towards an Efficient Optimizing Horn Solver* (`arXiv:2211.12229`,
EPTCS 373, 2022, pp. 35–43):

- **Optimization lattices** (`OptLattice L D`): a complete lattice `L`, a downward-closed
  feasibility predicate `feasible : Set L`, and a monotone objective function `obj : L → D` into
  a linearly ordered codomain `D` (Definition 1).
- **Maximal feasible and optimal elements** (`OptLattice.IsMaximalFeasible`,
  `OptLattice.IsOptimal`, `OptLattice.maximalFeasibleSet`, `OptLattice.optimalSet`), plus
  lower-bounded variants (`OptLattice.maximalFeasibleAbove`, `OptLattice.optimalAbove`) matching
  the `maximalFeasibleObjects` and `optimalFeasibleObjects` operations of Section 2.2.
- **Structural theorems**: downward closure of feasibility and upward closure of infeasibility,
  antichain property of maximal feasible elements, dominance of every feasible element by a
  maximal feasible element on finite (or `WellFoundedGT`) lattices, and existence of optimal
  elements whenever the feasible set is finite and nonempty.
- **Optimization-lattice combinators** (Section 2.2): `OptLattice.filter` (strengthening
  feasibility by conjoining a downward-closed predicate), `OptLattice.withScore` (replacing the
  objective function), `OptLattice.mapScore` (post-composing the objective with a monotone map),
  `OptLattice.prod` (product optimization lattice on `L₁ × L₂` with monotone score combiner),
  `OptLattice.powerset` (the powerset optimization lattice on `Set α` for `[Fintype α]`, scored
  by cardinality), and `OptLattice.invertedPowerset` (the dual powerset optimization lattice on
  `(Set α)ᵒᵈ` for MUSes).
- **Labeled optimization lattices** (`LabeledOptLattice L D Λ`) carrying the `getLabel` map and
  `map`, `filter`, `withScore`, `mapScore`, and `prod` combinators of Section 2.2.

## Main declarations

- `OptLattice`, `OptLattice.feasible_of_le`, `OptLattice.not_feasible_of_le`
- `OptLattice.IsMaximalFeasible`, `OptLattice.IsOptimal`, `OptLattice.maximalFeasibleSet`,
  `OptLattice.optimalSet`, `OptLattice.maximalFeasibleAbove`, `OptLattice.optimalAbove`
- `OptLattice.isAntichain_maximalFeasibleSet`,
  `OptLattice.exists_le_isMaximalFeasible_of_wellFoundedGT`,
  `OptLattice.exists_isOptimal_of_finite`,
  `OptLattice.isOptimal_iff_forall_maximalFeasible`
- `OptLattice.filter`, `OptLattice.withScore`, `OptLattice.mapScore`, `OptLattice.prod`,
  `OptLattice.powerset`, `OptLattice.invertedPowerset`
- `LabeledOptLattice`, `LabeledOptLattice.map`, `LabeledOptLattice.filter`,
  `LabeledOptLattice.withScore`, `LabeledOptLattice.mapScore`, `LabeledOptLattice.prod`,
  `LabeledOptLattice.powerset`

## Source correspondence

- `main.tex` (arXiv:2211.12229 / EPTCS 373):
  - Section 2.1, Definition 1 (lines 100–105): `OptLattice`.
  - Section 2.1, lines 106–110: `OptLattice.feasible_of_le`, `OptLattice.not_feasible_of_le`,
    `OptLattice.IsMaximalFeasible`.
  - Section 2.1, Definition 2 (lines 112–117): `OptLattice.IsOptimal`, `OptLattice.optimalSet`.
  - Section 2.2, lines 153–187: `LabeledOptLattice`, `LabeledOptLattice.map`,
    `OptLattice.filter`, `OptLattice.withScore`, `OptLattice.mapScore`, `OptLattice.prod`,
    `OptLattice.maximalFeasibleAbove`, `OptLattice.optimalAbove`.
  - Section 3.1, lines 233–240: `OptLattice.powerset`, `OptLattice.invertedPowerset`.

## Formalization Notes

None. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2211_12229

/-! ### Optimization lattices -/

/-- An *optimization lattice* consists of a complete lattice `L`, a downward-closed feasibility
predicate `feasible ⊆ L`, and a monotone objective function `obj : L → D` into a linearly ordered
set `D`. -/
@[ext]
structure OptLattice (L : Type*) (D : Type*) [CompleteLattice L] [LinearOrder D] where
  /-- The downward-closed set of feasible elements of `L`. -/
  feasible : Set L
  /-- Feasibility is downward closed (`x ≤ y` and `y ∈ feasible` implies `x ∈ feasible`). -/
  isLowerSet_feasible : IsLowerSet feasible
  /-- The monotone objective function assigning a score in `D` to each element of `L`. -/
  obj : L → D
  /-- Monotonicity of the objective function. -/
  monotone_obj : Monotone obj

namespace OptLattice

section Basic

variable {L D : Type*} [CompleteLattice L] [LinearOrder D]

/-- Predecessors of feasible elements are feasible. -/
theorem feasible_of_le (O : OptLattice L D) {x y : L} (hxy : x ≤ y) (hy : y ∈ O.feasible) :
    x ∈ O.feasible :=
  O.isLowerSet_feasible hxy hy

/-- Successors of infeasible elements are infeasible. -/
theorem not_feasible_of_le (O : OptLattice L D) {x y : L} (hxy : x ≤ y) (hx : x ∉ O.feasible) :
    y ∉ O.feasible :=
  fun hy ↦ hx (O.feasible_of_le hxy hy)

/-- If the feasibility set is nonempty, then `⊥` is feasible. -/
theorem bot_mem_feasible_of_nonempty (O : OptLattice L D) (hne : O.feasible.Nonempty) :
    ⊥ ∈ O.feasible := by
  obtain ⟨x, hx⟩ := hne
  exact O.feasible_of_le bot_le hx

/-- An element `l ∈ L` is *maximal feasible* if it is feasible and every strict successor `l' > l`
is infeasible. -/
@[expose] def IsMaximalFeasible (O : OptLattice L D) (l : L) : Prop :=
  l ∈ O.feasible ∧ ∀ l' : L, l < l' → l' ∉ O.feasible

/-- Definitional equality for `OptLattice.IsMaximalFeasible`. -/
theorem isMaximalFeasible_def (O : OptLattice L D) (l : L) :
    O.IsMaximalFeasible l = (l ∈ O.feasible ∧ ∀ l' : L, l < l' → l' ∉ O.feasible) := rfl

@[simp, grind =]
lemma isMaximalFeasible_iff (O : OptLattice L D) {l : L} :
    O.IsMaximalFeasible l ↔ l ∈ O.feasible ∧ ∀ l' : L, l < l' → l' ∉ O.feasible := by rfl

/-- Equivalent non-strict formulation of `IsMaximalFeasible`: `l ∈ F` and any feasible `l' ≥ l`
equals `l`. -/
theorem isMaximalFeasible_iff_forall_le (O : OptLattice L D) {l : L} :
    O.IsMaximalFeasible l ↔ l ∈ O.feasible ∧ ∀ l' ∈ O.feasible, l ≤ l' → l' = l := by
  refine ⟨fun ⟨hl, hmax⟩ ↦ ⟨hl, fun l' hl' hle ↦ ?_⟩, fun ⟨hl, hmax⟩ ↦ ⟨hl, fun l' hlt hl' ↦ ?_⟩⟩
  · by_contra hne
    exact hmax l' (lt_of_le_of_ne hle (Ne.symm hne)) hl'
  · exact hlt.ne' (hmax l' hl' hlt.le)

/-- Bridge to Mathlib's `Maximal`. -/
theorem isMaximalFeasible_iff_maximal (O : OptLattice L D) {l : L} :
    O.IsMaximalFeasible l ↔ Maximal (· ∈ O.feasible) l := by
  rw [isMaximalFeasible_iff_forall_le]
  exact ⟨fun ⟨hl, h⟩ ↦ ⟨hl, fun _ hy hly ↦ (h _ hy hly).le⟩,
    fun ⟨hl, h⟩ ↦ ⟨hl, fun _ hy hly ↦ le_antisymm (h hy hly) hly⟩⟩

/-- The set of all maximal feasible elements of an optimization lattice. -/
@[expose] def maximalFeasibleSet (O : OptLattice L D) : Set L :=
  {l : L | O.IsMaximalFeasible l}

/-- Definitional equality for `OptLattice.maximalFeasibleSet`. -/
theorem maximalFeasibleSet_def (O : OptLattice L D) :
    O.maximalFeasibleSet = {l : L | O.IsMaximalFeasible l} := rfl

@[simp, grind =]
lemma mem_maximalFeasibleSet_iff (O : OptLattice L D) {l : L} :
    l ∈ O.maximalFeasibleSet ↔ O.IsMaximalFeasible l := by rfl

/-- Maximal feasible elements form an antichain in `L`. -/
theorem isAntichain_maximalFeasibleSet (O : OptLattice L D) :
    IsAntichain (· ≤ ·) O.maximalFeasibleSet := by
  intro x hx y hy hne hxy
  rw [O.mem_maximalFeasibleSet_iff, O.isMaximalFeasible_iff] at hx hy
  exact hx.2 y (lt_of_le_of_ne hxy hne) hy.1

/-- An element `l ∈ L` is *optimal* if it is maximal feasible and achieves the maximum objective
value over all feasible elements (`∀ l' ∈ F, obj l' ≤ obj l`). -/
@[expose] def IsOptimal (O : OptLattice L D) (l : L) : Prop :=
  O.IsMaximalFeasible l ∧ ∀ l' ∈ O.feasible, O.obj l' ≤ O.obj l

/-- Definitional equality for `OptLattice.IsOptimal`. -/
theorem isOptimal_def (O : OptLattice L D) (l : L) :
    O.IsOptimal l = (O.IsMaximalFeasible l ∧ ∀ l' ∈ O.feasible, O.obj l' ≤ O.obj l) := rfl

@[simp, grind =]
lemma isOptimal_iff (O : OptLattice L D) {l : L} :
    O.IsOptimal l ↔ O.IsMaximalFeasible l ∧ ∀ l' ∈ O.feasible, O.obj l' ≤ O.obj l := by rfl

/-- Equivalence with the `IsGreatest` formulation `IsGreatest (O.obj '' O.feasible) (O.obj l)`. -/
theorem isOptimal_iff_isGreatest (O : OptLattice L D) {l : L} :
    O.IsOptimal l ↔ O.IsMaximalFeasible l ∧ IsGreatest (O.obj '' O.feasible) (O.obj l) := by
  constructor
  · rintro ⟨hm, hopt⟩
    refine ⟨hm, ⟨l, hm.1, rfl⟩, ?_⟩
    rintro _ ⟨l', hl', rfl⟩
    exact hopt l' hl'
  · rintro ⟨hm, _, hub⟩
    exact ⟨hm, fun l' hl' ↦ hub ⟨l', hl', rfl⟩⟩

/-- The set of all optimal elements of an optimization lattice. -/
@[expose] def optimalSet (O : OptLattice L D) : Set L :=
  {l : L | O.IsOptimal l}

/-- Definitional equality for `OptLattice.optimalSet`. -/
theorem optimalSet_def (O : OptLattice L D) :
    O.optimalSet = {l : L | O.IsOptimal l} := rfl

@[simp, grind =]
lemma mem_optimalSet_iff (O : OptLattice L D) {l : L} :
    l ∈ O.optimalSet ↔ O.IsOptimal l := by rfl

/-- Every optimal element is maximal feasible. -/
theorem optimalSet_subset_maximalFeasibleSet (O : OptLattice L D) :
    O.optimalSet ⊆ O.maximalFeasibleSet :=
  fun _ (hl : O.IsOptimal _) ↦ hl.1

/-- Any two optimal elements attain the same objective value. -/
theorem obj_eq_of_isOptimal (O : OptLattice L D) {x y : L}
    (hx : O.IsOptimal x) (hy : O.IsOptimal y) : O.obj x = O.obj y :=
  le_antisymm ((O.isOptimal_iff.mp hy).2 x hx.1.1) ((O.isOptimal_iff.mp hx).2 y hy.1.1)

/-- Maximal feasible elements lying above a given lower bound `lb`. -/
@[expose] def maximalFeasibleAbove (O : OptLattice L D) (lb : L) : Set L :=
  {l : L | lb ≤ l ∧ O.IsMaximalFeasible l}

/-- Definitional equality for `OptLattice.maximalFeasibleAbove`. -/
theorem maximalFeasibleAbove_def (O : OptLattice L D) (lb : L) :
    O.maximalFeasibleAbove lb = {l : L | lb ≤ l ∧ O.IsMaximalFeasible l} := rfl

@[simp, grind =]
lemma mem_maximalFeasibleAbove_iff (O : OptLattice L D) {lb l : L} :
    l ∈ O.maximalFeasibleAbove lb ↔ lb ≤ l ∧ O.IsMaximalFeasible l := by rfl

/-- Maximal feasible elements above `⊥` coincide with all maximal feasible elements. -/
@[simp, grind =]
theorem maximalFeasibleAbove_bot (O : OptLattice L D) :
    O.maximalFeasibleAbove ⊥ = O.maximalFeasibleSet := by
  ext l
  simp [O.mem_maximalFeasibleAbove_iff, O.mem_maximalFeasibleSet_iff]

/-- Maximal feasible elements above `lb` attaining the maximum score among all feasible elements
above `lb`. -/
@[expose] def optimalAbove (O : OptLattice L D) (lb : L) : Set L :=
  {l : L | l ∈ O.maximalFeasibleAbove lb ∧ ∀ l' ∈ O.feasible, lb ≤ l' → O.obj l' ≤ O.obj l}

/-- Definitional equality for `OptLattice.optimalAbove`. -/
theorem optimalAbove_def (O : OptLattice L D) (lb : L) :
    O.optimalAbove lb =
      {l : L | l ∈ O.maximalFeasibleAbove lb ∧ ∀ l' ∈ O.feasible, lb ≤ l' → O.obj l' ≤ O.obj l} :=
  rfl

@[simp, grind =]
lemma mem_optimalAbove_iff (O : OptLattice L D) {lb l : L} :
    l ∈ O.optimalAbove lb ↔
      l ∈ O.maximalFeasibleAbove lb ∧ ∀ l' ∈ O.feasible, lb ≤ l' → O.obj l' ≤ O.obj l := by rfl

/-- Optimal elements above `⊥` coincide with all globally optimal elements. -/
@[simp, grind =]
theorem optimalAbove_bot (O : OptLattice L D) :
    O.optimalAbove ⊥ = O.optimalSet := by
  ext l
  simp [O.mem_optimalAbove_iff, O.mem_optimalSet_iff]

/-- If `lb` is infeasible, no element above `lb` is maximal feasible. -/
theorem maximalFeasibleAbove_eq_empty_of_not_feasible (O : OptLattice L D) {lb : L}
    (hlb : lb ∉ O.feasible) : O.maximalFeasibleAbove lb = ∅ := by
  ext l
  simp only [mem_maximalFeasibleAbove_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hle hl
  exact hlb (O.feasible_of_le hle hl.1)

/-- Under `[WellFoundedGT L]` (in particular, for every finite complete lattice), every feasible
element lies below a maximal feasible element. -/
theorem exists_le_isMaximalFeasible_of_wellFoundedGT [WellFoundedGT L] (O : OptLattice L D)
    {x : L} (hx : x ∈ O.feasible) :
    ∃ m : L, x ≤ m ∧ O.IsMaximalFeasible m := by
  obtain ⟨m, hm, hmax⟩ :=
    WellFounded.has_min (wellFounded_gt (α := L)) {y : L | y ∈ O.feasible ∧ x ≤ y}
      ⟨x, hx, le_rfl⟩
  refine ⟨m, hm.2, hm.1, fun l' hlt hl' ↦ hmax l' ⟨hl', hm.2.trans hlt.le⟩ hlt⟩

/-- Under `[WellFoundedGT L]`, every feasible element's score is bounded above by the score of some
maximal feasible element above it, so optimality over all feasible elements reduces to optimality
over maximal feasible elements. -/
theorem isOptimal_iff_forall_maximalFeasible [WellFoundedGT L] (O : OptLattice L D) {l : L} :
    O.IsOptimal l ↔
      O.IsMaximalFeasible l ∧ ∀ m ∈ O.maximalFeasibleSet, O.obj m ≤ O.obj l := by
  refine ⟨fun ⟨hm, hopt⟩ ↦ ⟨hm, fun m hm' ↦ hopt m hm'.1⟩, fun ⟨hm, hopt⟩ ↦ ⟨hm, fun x hx ↦ ?_⟩⟩
  obtain ⟨m, hxm, hm'⟩ := O.exists_le_isMaximalFeasible_of_wellFoundedGT hx
  exact (O.monotone_obj hxm).trans (hopt m hm')

/-- When `O.feasible` is finite and nonempty, the optimization lattice admits an optimal element. -/
theorem exists_isOptimal_of_finite (O : OptLattice L D)
    (hfin : O.feasible.Finite) (hne : O.feasible.Nonempty) :
    ∃ l : L, O.IsOptimal l := by
  classical
  have himg_fin : (O.obj '' O.feasible).Finite := hfin.image O.obj
  have himg_ne : (O.obj '' O.feasible).Nonempty := hne.image O.obj
  obtain ⟨dmax, hdmax_mem, hdmax_ge⟩ :=
    Finset.exists_max_image himg_fin.toFinset id (by simpa using himg_ne)
  have hdmax_img : dmax ∈ O.obj '' O.feasible := by simpa using hdmax_mem
  obtain ⟨x0, hx0_feas, hx0_obj⟩ := hdmax_img
  have hS_fin : {y : L | y ∈ O.feasible ∧ x0 ≤ y}.Finite := hfin.subset (fun _ hy ↦ hy.1)
  have : Finite {y : L // y ∈ O.feasible ∧ x0 ≤ y} := hS_fin.to_subtype
  obtain ⟨⟨m, hm_feas, hx0m⟩, _, hmax⟩ :=
    WellFounded.has_min (wellFounded_gt (α := {y : L // y ∈ O.feasible ∧ x0 ≤ y})) Set.univ
      ⟨⟨x0, hx0_feas, le_rfl⟩, trivial⟩
  refine ⟨m, ⟨hm_feas, fun l' hlt hl' ↦ ?_⟩, fun y hy ↦ ?_⟩
  · exact hmax ⟨l', hl', hx0m.trans hlt.le⟩ trivial hlt
  · have hle_dmax : O.obj y ≤ dmax := hdmax_ge (O.obj y) (by simpa using ⟨y, hy, rfl⟩)
    exact hle_dmax.trans (hx0_obj ▸ O.monotone_obj hx0m)

/-- On any finite complete lattice with a nonempty feasible set, `O.optimalSet` is nonempty. -/
theorem optimalSet_nonempty_of_finite [Finite L] (O : OptLattice L D)
    (hne : O.feasible.Nonempty) : O.optimalSet.Nonempty :=
  O.exists_isOptimal_of_finite (Set.toFinite O.feasible) hne

/-- Upper feasibility bound pruning: if `u` is an upper bound on every feasible element above `lb`,
then no feasible element above `lb` can exceed `O.obj u`. -/
theorem obj_le_of_upper_feasibility_bound (O : OptLattice L D) {lb u : L}
    (hu : ∀ l ∈ O.feasible, lb ≤ l → l ≤ u) {l : L} (hl : l ∈ O.feasible) (hlb : lb ≤ l) :
    O.obj l ≤ O.obj u :=
  O.monotone_obj (hu l hl hlb)

/-- Incomparable-element exploration: if `M` is a set of already-discovered maximal feasible
elements and `x` is a feasible element not below any element of `M`, then on a `WellFoundedGT`
lattice `x` lies below a new maximal feasible element outside `M`. -/
theorem exists_new_isMaximalFeasible_of_not_le [WellFoundedGT L] (O : OptLattice L D)
    {M : Set L} {x : L} (hx : x ∈ O.feasible) (hnot : ∀ m ∈ M, ¬ x ≤ m) :
    ∃ m' : L, x ≤ m' ∧ O.IsMaximalFeasible m' ∧ m' ∉ M := by
  obtain ⟨m', hxm', hm'⟩ := O.exists_le_isMaximalFeasible_of_wellFoundedGT hx
  refine ⟨m', hxm', hm', fun hm'M ↦ hnot m' hm'M hxm'⟩

end Basic

/-! ### Combinators on optimization lattices -/

section Combinators

variable {L L₁ L₂ D D₁ D₂ D' : Type*}
variable [CompleteLattice L] [CompleteLattice L₁] [CompleteLattice L₂]
variable [LinearOrder D] [LinearOrder D₁] [LinearOrder D₂] [LinearOrder D']

/-- Strengthen the feasibility predicate of `O` by intersecting with a downward-closed set `P`. -/
@[expose] def filter (O : OptLattice L D) (P : Set L) (hP : IsLowerSet P) : OptLattice L D where
  feasible := O.feasible ∩ P
  isLowerSet_feasible := O.isLowerSet_feasible.inter hP
  obj := O.obj
  monotone_obj := O.monotone_obj

@[simp, grind =]
lemma filter_feasible (O : OptLattice L D) (P : Set L) (hP : IsLowerSet P) :
    (O.filter P hP).feasible = O.feasible ∩ P := rfl

@[simp, grind =]
lemma filter_obj (O : OptLattice L D) (P : Set L) (hP : IsLowerSet P) :
    (O.filter P hP).obj = O.obj := rfl

/-- Replace the objective function of `O` with a new monotone objective `f`. -/
@[expose] def withScore (O : OptLattice L D) (f : L → D') (hf : Monotone f) : OptLattice L D' where
  feasible := O.feasible
  isLowerSet_feasible := O.isLowerSet_feasible
  obj := f
  monotone_obj := hf

@[simp, grind =]
lemma withScore_feasible (O : OptLattice L D) (f : L → D') (hf : Monotone f) :
    (O.withScore f hf).feasible = O.feasible := rfl

@[simp, grind =]
lemma withScore_obj (O : OptLattice L D) (f : L → D') (hf : Monotone f) :
    (O.withScore f hf).obj = f := rfl

/-- Replacing the score preserves the set of maximal feasible elements. -/
@[simp, grind =]
theorem maximalFeasibleSet_withScore (O : OptLattice L D) (f : L → D') (hf : Monotone f) :
    (O.withScore f hf).maximalFeasibleSet = O.maximalFeasibleSet := rfl

/-- Post-compose the objective function of `O` with a monotone map `g : D → D'`. -/
@[expose] def mapScore (O : OptLattice L D) (g : D → D') (hg : Monotone g) : OptLattice L D' where
  feasible := O.feasible
  isLowerSet_feasible := O.isLowerSet_feasible
  obj := g ∘ O.obj
  monotone_obj := hg.comp O.monotone_obj

@[simp, grind =]
lemma mapScore_feasible (O : OptLattice L D) (g : D → D') (hg : Monotone g) :
    (O.mapScore g hg).feasible = O.feasible := rfl

@[simp, grind =]
lemma mapScore_obj (O : OptLattice L D) (g : D → D') (hg : Monotone g) (l : L) :
    (O.mapScore g hg).obj l = g (O.obj l) := rfl

/-- Strictly monotone score transformations preserve optimal elements exactly. -/
theorem optimalSet_mapScore_of_strictMono (O : OptLattice L D) (g : D → D') (hg : StrictMono g) :
    (O.mapScore g hg.monotone).optimalSet = O.optimalSet := by
  ext l
  simp only [mem_optimalSet_iff, isOptimal_iff, isMaximalFeasible_iff, mapScore_feasible,
    mapScore_obj, hg.le_iff_le]

/-- Product of two optimization lattices `O₁` and `O₂` equipped with a monotone score combiner
`combine : D₁ → D₂ → D'`. -/
@[expose] def prod (O₁ : OptLattice L₁ D₁) (O₂ : OptLattice L₂ D₂)
    (combine : D₁ → D₂ → D')
    (hcomb : ∀ ⦃a₁ b₁ : D₁⦄ ⦃a₂ b₂ : D₂⦄, a₁ ≤ b₁ → a₂ ≤ b₂ → combine a₁ a₂ ≤ combine b₁ b₂) :
    OptLattice (L₁ × L₂) D' where
  feasible := O₁.feasible ×ˢ O₂.feasible
  isLowerSet_feasible := fun _ _ hle hx ↦
    ⟨O₁.feasible_of_le hle.1 hx.1, O₂.feasible_of_le hle.2 hx.2⟩
  obj := fun p ↦ combine (O₁.obj p.1) (O₂.obj p.2)
  monotone_obj := fun _ _ hle ↦ hcomb (O₁.monotone_obj hle.1) (O₂.monotone_obj hle.2)

@[simp, grind =]
lemma prod_feasible (O₁ : OptLattice L₁ D₁) (O₂ : OptLattice L₂ D₂)
    (combine : D₁ → D₂ → D')
    (hcomb : ∀ ⦃a₁ b₁ : D₁⦄ ⦃a₂ b₂ : D₂⦄, a₁ ≤ b₁ → a₂ ≤ b₂ → combine a₁ a₂ ≤ combine b₁ b₂) :
    (O₁.prod O₂ combine hcomb).feasible = O₁.feasible ×ˢ O₂.feasible := rfl

@[simp, grind =]
lemma prod_obj (O₁ : OptLattice L₁ D₁) (O₂ : OptLattice L₂ D₂)
    (combine : D₁ → D₂ → D')
    (hcomb : ∀ ⦃a₁ b₁ : D₁⦄ ⦃a₂ b₂ : D₂⦄, a₁ ≤ b₁ → a₂ ≤ b₂ → combine a₁ a₂ ≤ combine b₁ b₂)
    (p : L₁ × L₂) :
    (O₁.prod O₂ combine hcomb).obj p = combine (O₁.obj p.1) (O₂.obj p.2) := rfl

/-- Maximal feasible elements of a product optimization lattice are precisely pairs of maximal
feasible elements. -/
theorem maximalFeasibleSet_prod (O₁ : OptLattice L₁ D₁) (O₂ : OptLattice L₂ D₂)
    (combine : D₁ → D₂ → D')
    (hcomb : ∀ ⦃a₁ b₁ : D₁⦄ ⦃a₂ b₂ : D₂⦄, a₁ ≤ b₁ → a₂ ≤ b₂ → combine a₁ a₂ ≤ combine b₁ b₂) :
    (O₁.prod O₂ combine hcomb).maximalFeasibleSet =
      O₁.maximalFeasibleSet ×ˢ O₂.maximalFeasibleSet := by
  ext ⟨x₁, x₂⟩
  simp only [mem_maximalFeasibleSet_iff, Set.mem_prod, isMaximalFeasible_iff, prod_feasible]
  constructor
  · rintro ⟨⟨hx₁, hx₂⟩, hmax⟩
    refine ⟨⟨hx₁, fun y₁ hy₁ hy₁f ↦ hmax (y₁, x₂) ?_ ⟨hy₁f, hx₂⟩⟩,
            ⟨hx₂, fun y₂ hy₂ hy₂f ↦ hmax (x₁, y₂) ?_ ⟨hx₁, hy₂f⟩⟩⟩
    · exact Prod.mk_lt_mk_iff_left.mpr hy₁
    · exact Prod.mk_lt_mk_iff_right.mpr hy₂
  · rintro ⟨⟨hx₁, hmax₁⟩, ⟨hx₂, hmax₂⟩⟩
    refine ⟨⟨hx₁, hx₂⟩, fun ⟨y₁, y₂⟩ hlt ⟨hy₁f, hy₂f⟩ ↦ ?_⟩
    rcases Prod.lt_iff.mp hlt with ⟨hlt₁, _⟩ | ⟨_, hlt₂⟩
    · exact hmax₁ y₁ hlt₁ hy₁f
    · exact hmax₂ y₂ hlt₂ hy₂f

end Combinators

/-! ### Standard optimization lattices: powerset and inverted powerset lattices -/

section StandardLattices

variable {α : Type*}

/-- The unconstrained powerset optimization lattice on `Set α` for `[Fintype α]`, scored by
cardinality `Nat.card`. -/
@[expose] noncomputable def powerset [Fintype α] : OptLattice (Set α) ℕ where
  feasible := Set.univ
  isLowerSet_feasible := isLowerSet_univ
  obj := fun s ↦ Nat.card s
  monotone_obj := fun _ _ h ↦ Nat.card_mono (Set.toFinite _) h

@[simp, grind =]
lemma powerset_feasible [Fintype α] : (powerset (α := α)).feasible = Set.univ := rfl

@[simp, grind =]
lemma powerset_obj [Fintype α] (s : Set α) : (powerset (α := α)).obj s = Nat.card s := rfl

/-- The unconstrained inverted (dual) powerset optimization lattice on `(Set α)ᵒᵈ`, scored by
`Fintype.card α - Nat.card (OrderDual.ofDual s)` so that smaller subsets receive higher scores. -/
@[expose] noncomputable def invertedPowerset [Fintype α] : OptLattice (Set α)ᵒᵈ ℕ where
  feasible := Set.univ
  isLowerSet_feasible := isLowerSet_univ
  obj := fun s ↦ Fintype.card α - Nat.card ((OrderDual.ofDual s : Set α))
  monotone_obj := fun _ _ h ↦ Nat.sub_le_sub_left (Nat.card_mono (Set.toFinite _) h) _

@[simp, grind =]
lemma invertedPowerset_feasible [Fintype α] :
    (invertedPowerset (α := α)).feasible = Set.univ := rfl

@[simp, grind =]
lemma invertedPowerset_obj [Fintype α] (s : (Set α)ᵒᵈ) :
    (invertedPowerset (α := α)).obj s = Fintype.card α - Nat.card ((OrderDual.ofDual s : Set α)) :=
  rfl

/-- On an inverted powerset lattice filtered by an upward-closed predicate `P`, maximal feasible
elements are precisely inclusion-minimal sets satisfying `P`. -/
theorem isMaximalFeasible_invertedPowerset_filter_iff [Fintype α]
    (P : Set (Set α)) (hP : IsUpperSet P) (s : Set α) :
    ((invertedPowerset (α := α)).filter (OrderDual.ofDual ⁻¹' P)
        (fun _ _ hle hy ↦ hP hle hy)).IsMaximalFeasible (OrderDual.toDual s) ↔
      Minimal (· ∈ P) s := by
  have hmem : ∀ t : (Set α)ᵒᵈ,
      t ∈ ((invertedPowerset (α := α)).filter (OrderDual.ofDual ⁻¹' P)
        (fun _ _ hle hy ↦ hP hle hy)).feasible ↔ OrderDual.ofDual t ∈ P :=
    fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨Set.mem_univ _, h⟩⟩
  rw [isMaximalFeasible_iff]
  simp only [hmem, OrderDual.ofDual_toDual, Minimal]
  constructor
  · rintro ⟨hs, hmax⟩
    refine ⟨hs, fun t ht hts ↦ ?_⟩
    by_contra hnot
    have hlt : t ⊂ s := lt_of_le_not_ge hts hnot
    exact hmax (OrderDual.toDual t) hlt ht
  · rintro ⟨hs, hmin⟩
    refine ⟨hs, fun t' hlt ht' ↦ ?_⟩
    have hts : OrderDual.ofDual t' < s := hlt
    exact hts.not_ge (hmin ht' hts.le)

end StandardLattices

end OptLattice

/-! ### Labeled optimization lattices and monadic interface -/

/-- A *labeled optimization lattice* extends `OptLattice L D` with a labeling function
`getLabel : L → Λ` mapping lattice nodes to values of label type `Λ`. -/
@[ext]
structure LabeledOptLattice (L D Λ : Type*) [CompleteLattice L] [LinearOrder D]
    extends OptLattice L D where
  /-- The labeling map assigning a domain value in `Λ` to each lattice node. -/
  getLabel : L → Λ

namespace LabeledOptLattice

variable {L L₁ L₂ D D₁ D₂ D' Λ Λ₁ Λ₂ Λ' : Type*}
variable [CompleteLattice L] [CompleteLattice L₁] [CompleteLattice L₂]
variable [LinearOrder D] [LinearOrder D₁] [LinearOrder D₂] [LinearOrder D']

/-- Redefine the labeling of a lattice via `f : Λ → Λ'`. -/
@[expose] def map (O : LabeledOptLattice L D Λ) (f : Λ → Λ') : LabeledOptLattice L D Λ' where
  toOptLattice := O.toOptLattice
  getLabel := f ∘ O.getLabel

@[simp, grind =]
lemma map_toOptLattice (O : LabeledOptLattice L D Λ) (f : Λ → Λ') :
    (O.map f).toOptLattice = O.toOptLattice := rfl

@[simp, grind =]
lemma map_getLabel (O : LabeledOptLattice L D Λ) (f : Λ → Λ') (l : L) :
    (O.map f).getLabel l = f (O.getLabel l) := rfl

/-- Functoriality law: mapping by `id` is the identity. -/
@[simp]
theorem map_id (O : LabeledOptLattice L D Λ) : O.map id = O := rfl

/-- Functoriality law: mapping composes cleanly. -/
@[simp]
theorem map_comp (O : LabeledOptLattice L D Λ) (f : Λ → Λ₁) (g : Λ₁ → Λ₂) :
    (O.map f).map g = O.map (g ∘ f) := rfl

/-- Strengthen feasibility via a predicate on labels whose pullback along `getLabel` is downward
closed. -/
@[expose] def filter (O : LabeledOptLattice L D Λ) (P : Λ → Prop)
    (hP : IsLowerSet {l : L | P (O.getLabel l)}) : LabeledOptLattice L D Λ where
  toOptLattice := O.toOptLattice.filter {l : L | P (O.getLabel l)} hP
  getLabel := O.getLabel

@[simp, grind =]
lemma filter_toOptLattice (O : LabeledOptLattice L D Λ) (P : Λ → Prop)
    (hP : IsLowerSet {l : L | P (O.getLabel l)}) :
    (O.filter P hP).toOptLattice = O.toOptLattice.filter {l : L | P (O.getLabel l)} hP := rfl

@[simp, grind =]
lemma filter_getLabel (O : LabeledOptLattice L D Λ) (P : Λ → Prop)
    (hP : IsLowerSet {l : L | P (O.getLabel l)}) :
    (O.filter P hP).getLabel = O.getLabel := rfl

/-- Feasibility set of `LabeledOptLattice.filter`. -/
theorem filter_feasible (O : LabeledOptLattice L D Λ) (P : Λ → Prop)
    (hP : IsLowerSet {l : L | P (O.getLabel l)}) :
    (O.filter P hP).feasible = O.feasible ∩ {l : L | P (O.getLabel l)} := rfl

/-- Objective function of `LabeledOptLattice.filter`. -/
theorem filter_obj (O : LabeledOptLattice L D Λ) (P : Λ → Prop)
    (hP : IsLowerSet {l : L | P (O.getLabel l)}) :
    (O.filter P hP).obj = O.obj := rfl

/-- Redefine the objective function as a function of the node label. -/
@[expose] def withScore (O : LabeledOptLattice L D Λ) (f : Λ → D')
    (hf : Monotone (f ∘ O.getLabel)) :
    LabeledOptLattice L D' Λ where
  toOptLattice := O.toOptLattice.withScore (f ∘ O.getLabel) hf
  getLabel := O.getLabel

@[simp, grind =]
lemma withScore_toOptLattice (O : LabeledOptLattice L D Λ) (f : Λ → D')
    (hf : Monotone (f ∘ O.getLabel)) :
    (O.withScore f hf).toOptLattice = O.toOptLattice.withScore (f ∘ O.getLabel) hf := rfl

@[simp, grind =]
lemma withScore_getLabel (O : LabeledOptLattice L D Λ) (f : Λ → D')
    (hf : Monotone (f ∘ O.getLabel)) :
    (O.withScore f hf).getLabel = O.getLabel := rfl

/-- Feasibility set of `LabeledOptLattice.withScore`. -/
theorem withScore_feasible (O : LabeledOptLattice L D Λ) (f : Λ → D')
    (hf : Monotone (f ∘ O.getLabel)) :
    (O.withScore f hf).feasible = O.feasible := rfl

/-- Objective function of `LabeledOptLattice.withScore`. -/
theorem withScore_obj (O : LabeledOptLattice L D Λ) (f : Λ → D')
    (hf : Monotone (f ∘ O.getLabel)) (l : L) :
    (O.withScore f hf).obj l = f (O.getLabel l) := rfl

/-- Mutate the objective function by applying a monotone function `g : D → D'`. -/
@[expose] def mapScore (O : LabeledOptLattice L D Λ) (g : D → D') (hg : Monotone g) :
    LabeledOptLattice L D' Λ where
  toOptLattice := O.toOptLattice.mapScore g hg
  getLabel := O.getLabel

@[simp, grind =]
lemma mapScore_toOptLattice (O : LabeledOptLattice L D Λ) (g : D → D') (hg : Monotone g) :
    (O.mapScore g hg).toOptLattice = O.toOptLattice.mapScore g hg := rfl

@[simp, grind =]
lemma mapScore_getLabel (O : LabeledOptLattice L D Λ) (g : D → D') (hg : Monotone g) :
    (O.mapScore g hg).getLabel = O.getLabel := rfl

/-- Feasibility set of `LabeledOptLattice.mapScore`. -/
theorem mapScore_feasible (O : LabeledOptLattice L D Λ) (g : D → D') (hg : Monotone g) :
    (O.mapScore g hg).feasible = O.feasible := rfl

/-- Objective function of `LabeledOptLattice.mapScore`. -/
theorem mapScore_obj (O : LabeledOptLattice L D Λ) (g : D → D') (hg : Monotone g) (l : L) :
    (O.mapScore g hg).obj l = g (O.obj l) := rfl

/-- Product of two labeled optimization lattices, combining labels via `pairLabel` and scores via
`combine`. -/
@[expose] def prod (O₁ : LabeledOptLattice L₁ D₁ Λ₁) (O₂ : LabeledOptLattice L₂ D₂ Λ₂)
    (pairLabel : Λ₁ → Λ₂ → Λ')
    (combine : D₁ → D₂ → D')
    (hcomb : ∀ ⦃a₁ b₁ : D₁⦄ ⦃a₂ b₂ : D₂⦄, a₁ ≤ b₁ → a₂ ≤ b₂ → combine a₁ a₂ ≤ combine b₁ b₂) :
    LabeledOptLattice (L₁ × L₂) D' Λ' where
  toOptLattice := O₁.toOptLattice.prod O₂.toOptLattice combine hcomb
  getLabel := fun p ↦ pairLabel (O₁.getLabel p.1) (O₂.getLabel p.2)

@[simp, grind =]
lemma prod_toOptLattice (O₁ : LabeledOptLattice L₁ D₁ Λ₁) (O₂ : LabeledOptLattice L₂ D₂ Λ₂)
    (pairLabel : Λ₁ → Λ₂ → Λ')
    (combine : D₁ → D₂ → D')
    (hcomb : ∀ ⦃a₁ b₁ : D₁⦄ ⦃a₂ b₂ : D₂⦄, a₁ ≤ b₁ → a₂ ≤ b₂ → combine a₁ a₂ ≤ combine b₁ b₂) :
    (O₁.prod O₂ pairLabel combine hcomb).toOptLattice =
      O₁.toOptLattice.prod O₂.toOptLattice combine hcomb := rfl

@[simp, grind =]
lemma prod_getLabel (O₁ : LabeledOptLattice L₁ D₁ Λ₁) (O₂ : LabeledOptLattice L₂ D₂ Λ₂)
    (pairLabel : Λ₁ → Λ₂ → Λ')
    (combine : D₁ → D₂ → D')
    (hcomb : ∀ ⦃a₁ b₁ : D₁⦄ ⦃a₂ b₂ : D₂⦄, a₁ ≤ b₁ → a₂ ≤ b₂ → combine a₁ a₂ ≤ combine b₁ b₂)
    (p : L₁ × L₂) :
    (O₁.prod O₂ pairLabel combine hcomb).getLabel p =
      pairLabel (O₁.getLabel p.1) (O₂.getLabel p.2) := rfl

/-- Feasibility set of `LabeledOptLattice.prod`. -/
theorem prod_feasible (O₁ : LabeledOptLattice L₁ D₁ Λ₁) (O₂ : LabeledOptLattice L₂ D₂ Λ₂)
    (pairLabel : Λ₁ → Λ₂ → Λ')
    (combine : D₁ → D₂ → D')
    (hcomb : ∀ ⦃a₁ b₁ : D₁⦄ ⦃a₂ b₂ : D₂⦄, a₁ ≤ b₁ → a₂ ≤ b₂ → combine a₁ a₂ ≤ combine b₁ b₂) :
    (O₁.prod O₂ pairLabel combine hcomb).feasible = O₁.feasible ×ˢ O₂.feasible := rfl

/-- Objective function of `LabeledOptLattice.prod`. -/
theorem prod_obj (O₁ : LabeledOptLattice L₁ D₁ Λ₁) (O₂ : LabeledOptLattice L₂ D₂ Λ₂)
    (pairLabel : Λ₁ → Λ₂ → Λ')
    (combine : D₁ → D₂ → D')
    (hcomb : ∀ ⦃a₁ b₁ : D₁⦄ ⦃a₂ b₂ : D₂⦄, a₁ ≤ b₁ → a₂ ≤ b₂ → combine a₁ a₂ ≤ combine b₁ b₂)
    (p : L₁ × L₂) :
    (O₁.prod O₂ pairLabel combine hcomb).obj p = combine (O₁.obj p.1) (O₂.obj p.2) := rfl

/-- The self-labeled powerset optimization lattice on `Set α`. -/
@[expose]
noncomputable def powerset {α : Type*} [Fintype α] : LabeledOptLattice (Set α) ℕ (Set α) where
  toOptLattice := OptLattice.powerset
  getLabel := id

@[simp, grind =]
lemma powerset_toOptLattice {α : Type*} [Fintype α] :
    (powerset (α := α)).toOptLattice = OptLattice.powerset := rfl

@[simp, grind =]
lemma powerset_getLabel {α : Type*} [Fintype α] (s : Set α) :
    (powerset (α := α)).getLabel s = s := rfl

end LabeledOptLattice

end Papers.arxiv_2211_12229
