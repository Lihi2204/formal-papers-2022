module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Kaan Kurbanzade, Julia Gaudio, "Joint
   Facility and Demand Location Problem", arXiv:2211.12587, https://arxiv.org/abs/2211.12587.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Joint Facility and Demand Location Problem: Mathematical Formulations

Lean 4 formalization of the integer programming, linear relaxation, non-colocation, and
combinatorial formulations for the joint facility and demand location problem (JFDLP) under the
$k$-median and $k$-center objectives from Ali Kaan Kurbanzade and Julia Gaudio, *Joint Facility and
Demand Location Problem* (`arXiv:2211.12587`, 2022-11-22).

## Main declarations

- **Objectives and center epigraph**:
  `Papers.arxiv_2211_12587.medianObj`, `Papers.arxiv_2211_12587.medianObj_nonneg`,
  `Papers.arxiv_2211_12587.SatisfiesCenterEpigraph`,
  `Papers.arxiv_2211_12587.centerCost`,
  `Papers.arxiv_2211_12587.isLeast_satisfiesCenterEpigraph`,
  `Papers.arxiv_2211_12587.activeMaxCost`.
- **IP, LP, center, and non-colocation feasibility**:
  `Papers.arxiv_2211_12587.IsJfdlpLPFeasible`,
  `Papers.arxiv_2211_12587.IsJfdlpFeasible`,
  `Papers.arxiv_2211_12587.IsJfdlpFeasible.isJfdlpLPFeasible`,
  `Papers.arxiv_2211_12587.IsJfdlpCenterFeasible`,
  `Papers.arxiv_2211_12587.IsNonColocatedGen`,
  `Papers.arxiv_2211_12587.IsNonColocated`,
  `Papers.arxiv_2211_12587.isNonColocated_iff_gen`.
- **Combinatorial encoding**:
  `Papers.arxiv_2211_12587.IsCombinatorialFeasible`,
  `Papers.arxiv_2211_12587.combToBinaryX`, `Papers.arxiv_2211_12587.combToBinaryY`,
  `Papers.arxiv_2211_12587.combToBinaryZ`,
  `Papers.arxiv_2211_12587.extractAssign`,
  `Papers.arxiv_2211_12587.IsCombinatorialFeasible.isJfdlpFeasible`,
  `Papers.arxiv_2211_12587.medianObj_combToBinaryX`,
  `Papers.arxiv_2211_12587.centerCost_combToBinaryX`,
  `Papers.arxiv_2211_12587.activeMaxCost_lt_centerCost_of_neg`,
  `Papers.arxiv_2211_12587.activeMaxCost_lt_centerCost_witness`,
  `Papers.arxiv_2211_12587.isNonColocated_combToBinary_iff_disjoint`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2211.12587`, 2022-11-22):
- : `medianObj`.
- –: `IsJfdlpLPFeasible`, `IsJfdlpFeasible`.
- : `IsNonColocatedGen`, `IsNonColocated`, `isNonColocated_iff_gen`.
- : `SatisfiesCenterEpigraph`, `centerCost`, `isLeast_satisfiesCenterEpigraph`,
  `IsJfdlpCenterFeasible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_12587

/-! ### Objectives and center epigraph -/

section Objectives

variable {I J : Type*}

/-- Center-objective epigraph constraint `c i j * x i j ≤ δ` for all demand-facility pairs. -/
def SatisfiesCenterEpigraph (c : I → J → ℝ) (x : I → J → ℝ) (δ : ℝ) : Prop :=
  ∀ i j, c i j * x i j ≤ δ

lemma satisfiesCenterEpigraph_def (c x : I → J → ℝ) (δ : ℝ) :
    SatisfiesCenterEpigraph c x δ = (∀ i j, c i j * x i j ≤ δ) := rfl

@[simp, grind =]
lemma satisfiesCenterEpigraph_iff {c x : I → J → ℝ} {δ : ℝ} :
    SatisfiesCenterEpigraph c x δ ↔ ∀ i j, c i j * x i j ≤ δ := Iff.rfl

/-- Epigraph satisfaction is monotone upward in the threshold `δ`. -/
theorem SatisfiesCenterEpigraph.mono {c x : I → J → ℝ} {δ δ' : ℝ}
    (h : SatisfiesCenterEpigraph c x δ) (hle : δ ≤ δ') :
    SatisfiesCenterEpigraph c x δ' :=
  fun i j ↦ (h i j).trans hle

/-- Maximum assignment cost over a nonempty located demand subset `D` and assignment `assign`. -/
def activeMaxCost (c : I → J → ℝ) (D : Finset I) (assign : I → J) (hD : D.Nonempty) : ℝ :=
  D.sup' hD (fun i ↦ c i (assign i))

lemma activeMaxCost_def (c : I → J → ℝ) (D : Finset I) (assign : I → J) (hD : D.Nonempty) :
    activeMaxCost c D assign hD = D.sup' hD (fun i ↦ c i (assign i)) := rfl

@[simp, grind =]
lemma activeMaxCost_apply (c : I → J → ℝ) (D : Finset I) (assign : I → J) (hD : D.Nonempty) :
    activeMaxCost c D assign hD = D.sup' hD (fun i ↦ c i (assign i)) := rfl

/-- Every demand point `i ∈ D` has assignment cost at most `activeMaxCost c D assign hD`. -/
theorem le_activeMaxCost (c : I → J → ℝ) (D : Finset I) (assign : I → J) (hD : D.Nonempty)
    {i : I} (hi : i ∈ D) : c i (assign i) ≤ activeMaxCost c D assign hD :=
  Finset.le_sup' (fun i ↦ c i (assign i)) hi

/-- Upper-bound characterization of `activeMaxCost`. -/
theorem activeMaxCost_le_iff (c : I → J → ℝ) (D : Finset I) (assign : I → J) (hD : D.Nonempty)
    {δ : ℝ} : activeMaxCost c D assign hD ≤ δ ↔ ∀ i ∈ D, c i (assign i) ≤ δ :=
  Finset.sup'_le_iff hD (fun i ↦ c i (assign i))

end Objectives

section FiniteObjectives

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Total assignment cost objective for the joint facility-demand $k$-median problem. -/
def medianObj (c : I → J → ℝ) (x : I → J → ℝ) : ℝ :=
  ∑ i : I, ∑ j : J, c i j * x i j

lemma medianObj_def (c x : I → J → ℝ) :
    medianObj c x = ∑ i : I, ∑ j : J, c i j * x i j := rfl

@[simp, grind =]
lemma medianObj_apply (c x : I → J → ℝ) :
    medianObj c x = ∑ i : I, ∑ j : J, c i j * x i j := rfl

/-- The median objective is nonnegative whenever all costs and assignments are nonnegative. -/
theorem medianObj_nonneg {c x : I → J → ℝ} (hc : ∀ i j, 0 ≤ c i j) (hx : ∀ i j, 0 ≤ x i j) :
    0 ≤ medianObj c x :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc i j) (hx i j)

section NonemptyObjectives

variable [Nonempty I] [Nonempty J]

/-- Worst-case weighted assignment cost `max_{i, j} (c i j * x i j)` on nonempty candidate sets. -/
def centerCost (c : I → J → ℝ) (x : I → J → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : I × J ↦ c p.1 p.2 * x p.1 p.2)

lemma centerCost_def (c x : I → J → ℝ) :
    centerCost c x =
      Finset.univ.sup' Finset.univ_nonempty (fun p : I × J ↦ c p.1 p.2 * x p.1 p.2) := rfl

@[simp, grind =]
lemma centerCost_apply (c x : I → J → ℝ) :
    centerCost c x =
      Finset.univ.sup' Finset.univ_nonempty (fun p : I × J ↦ c p.1 p.2 * x p.1 p.2) := rfl

/-- Every pair `(i, j)` contributes at most `centerCost c x`. -/
theorem le_centerCost (c x : I → J → ℝ) (i : I) (j : J) :
    c i j * x i j ≤ centerCost c x :=
  Finset.le_sup' (fun p : I × J ↦ c p.1 p.2 * x p.1 p.2) (Finset.mem_univ (i, j))

/-- `centerCost c x ≤ δ` holds if and only if `SatisfiesCenterEpigraph c x δ`. -/
theorem centerCost_le_iff (c x : I → J → ℝ) (δ : ℝ) :
    centerCost c x ≤ δ ↔ SatisfiesCenterEpigraph c x δ := by
  rw [centerCost_apply, Finset.sup'_le_iff, satisfiesCenterEpigraph_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h p _ ↦ h p.1 p.2⟩

/-- `centerCost c x` itself satisfies the center epigraph constraints. -/
theorem satisfiesCenterEpigraph_centerCost (c x : I → J → ℝ) :
    SatisfiesCenterEpigraph c x (centerCost c x) :=
  (centerCost_le_iff c x (centerCost c x)).mp le_rfl

/-- `centerCost c x` is the least epigraph threshold satisfying `SatisfiesCenterEpigraph c x δ`. -/
theorem isLeast_satisfiesCenterEpigraph (c x : I → J → ℝ) :
    IsLeast {δ : ℝ | SatisfiesCenterEpigraph c x δ} (centerCost c x) :=
  ⟨satisfiesCenterEpigraph_centerCost c x,
    fun δ hδ ↦ (centerCost_le_iff c x δ).mpr hδ⟩

/-- `centerCost c x` is nonnegative whenever all costs and assignments are nonnegative. -/
theorem centerCost_nonneg {c x : I → J → ℝ} (hc : ∀ i j, 0 ≤ c i j) (hx : ∀ i j, 0 ≤ x i j) :
    0 ≤ centerCost c x := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨j₀⟩ := ‹Nonempty J›
  exact le_trans (mul_nonneg (hc i₀ j₀) (hx i₀ j₀)) (le_centerCost c x i₀ j₀)

end NonemptyObjectives
end FiniteObjectives

/-! ### IP, LP, center, and non-colocation feasibility -/

section NonColocated

/-- Generalized non-colocation constraint across embedded candidate sets `ιI : I → V` and
`ιJ : J → V`: no demand and facility may share the same image in `V`. -/
def IsNonColocatedGen {I J V : Type*} (ιI : I → V) (ιJ : J → V)
    (y : J → ℝ) (z : I → ℝ) : Prop :=
  ∀ i j, ιI i = ιJ j → z i + y j ≤ 1

lemma isNonColocatedGen_def {I J V : Type*} (ιI : I → V) (ιJ : J → V)
    (y : J → ℝ) (z : I → ℝ) :
    IsNonColocatedGen ιI ιJ y z = (∀ i j, ιI i = ιJ j → z i + y j ≤ 1) := rfl

@[simp, grind =]
lemma isNonColocatedGen_iff {I J V : Type*} {ιI : I → V} {ιJ : J → V}
    {y : J → ℝ} {z : I → ℝ} :
    IsNonColocatedGen ιI ιJ y z ↔ ∀ i j, ιI i = ιJ j → z i + y j ≤ 1 := Iff.rfl

/-- Non-colocation constraint when candidate demand and facility sets coincide (`I = J`):
`z j + y j ≤ 1` for every location `j`. -/
def IsNonColocated {J : Type*} (y : J → ℝ) (z : J → ℝ) : Prop :=
  ∀ j : J, z j + y j ≤ 1

lemma isNonColocated_def {J : Type*} (y z : J → ℝ) :
    IsNonColocated y z = (∀ j : J, z j + y j ≤ 1) := rfl

@[simp, grind =]
lemma isNonColocated_iff {J : Type*} {y z : J → ℝ} :
    IsNonColocated y z ↔ ∀ j : J, z j + y j ≤ 1 := Iff.rfl

/-- On coincident candidate sets (`ιI = id`, `ιJ = id`), `IsNonColocated` is equivalent to
`IsNonColocatedGen id id`. -/
theorem isNonColocated_iff_gen {J : Type*} (y z : J → ℝ) :
    IsNonColocated y z ↔ IsNonColocatedGen (id : J → J) (id : J → J) y z := by
  simp only [isNonColocated_iff, isNonColocatedGen_iff, id_eq]
  exact ⟨fun h i j hij ↦ hij ▸ h j, fun h j ↦ h j j rfl⟩

end NonColocated

section Feasibility

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Linear programming relaxation feasibility for the JFDLP with parameters `(d, k, C)`. -/
def IsJfdlpLPFeasible (d k C : ℕ) (x : I → J → ℝ) (y : J → ℝ) (z : I → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ Optimization.IsUnitIntervalVec y ∧
    Optimization.IsUnitIntervalVec z ∧ (∀ i, ∑ j, x i j = z i) ∧
    (∑ j, y j = (k : ℝ)) ∧ (∀ j, ∑ i, x i j ≤ (C : ℝ) * y j) ∧ (∑ i, z i = (d : ℝ))

lemma isJfdlpLPFeasible_def (d k C : ℕ) (x : I → J → ℝ) (y : J → ℝ) (z : I → ℝ) :
    IsJfdlpLPFeasible d k C x y z =
      ((∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ Optimization.IsUnitIntervalVec y ∧
        Optimization.IsUnitIntervalVec z ∧ (∀ i, ∑ j, x i j = z i) ∧
        (∑ j, y j = (k : ℝ)) ∧ (∀ j, ∑ i, x i j ≤ (C : ℝ) * y j) ∧
        (∑ i, z i = (d : ℝ))) := rfl

@[simp, grind =]
lemma isJfdlpLPFeasible_iff {d k C : ℕ} {x : I → J → ℝ} {y : J → ℝ} {z : I → ℝ} :
    IsJfdlpLPFeasible d k C x y z ↔
      (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ Optimization.IsUnitIntervalVec y ∧
        Optimization.IsUnitIntervalVec z ∧ (∀ i, ∑ j, x i j = z i) ∧
        (∑ j, y j = (k : ℝ)) ∧ (∀ j, ∑ i, x i j ≤ (C : ℝ) * y j) ∧
        (∑ i, z i = (d : ℝ)) := Iff.rfl

/-- Binary integer programming feasibility for the JFDLP with parameters `(d, k, C)`. -/
def IsJfdlpFeasible (d k C : ℕ) (x : I → J → ℝ) (y : J → ℝ) (z : I → ℝ) : Prop :=
  (∀ i j, Optimization.IsBinary (x i j)) ∧ Optimization.IsBinaryVec y ∧
    Optimization.IsBinaryVec z ∧ (∀ i, ∑ j, x i j = z i) ∧
    (∑ j, y j = (k : ℝ)) ∧ (∀ j, ∑ i, x i j ≤ (C : ℝ) * y j) ∧ (∑ i, z i = (d : ℝ))

lemma isJfdlpFeasible_def (d k C : ℕ) (x : I → J → ℝ) (y : J → ℝ) (z : I → ℝ) :
    IsJfdlpFeasible d k C x y z =
      ((∀ i j, Optimization.IsBinary (x i j)) ∧ Optimization.IsBinaryVec y ∧
        Optimization.IsBinaryVec z ∧ (∀ i, ∑ j, x i j = z i) ∧
        (∑ j, y j = (k : ℝ)) ∧ (∀ j, ∑ i, x i j ≤ (C : ℝ) * y j) ∧
        (∑ i, z i = (d : ℝ))) := rfl

@[simp, grind =]
lemma isJfdlpFeasible_iff {d k C : ℕ} {x : I → J → ℝ} {y : J → ℝ} {z : I → ℝ} :
    IsJfdlpFeasible d k C x y z ↔
      (∀ i j, Optimization.IsBinary (x i j)) ∧ Optimization.IsBinaryVec y ∧
        Optimization.IsBinaryVec z ∧ (∀ i, ∑ j, x i j = z i) ∧
        (∑ j, y j = (k : ℝ)) ∧ (∀ j, ∑ i, x i j ≤ (C : ℝ) * y j) ∧
        (∑ i, z i = (d : ℝ)) := Iff.rfl

/-- Every binary JFDLP-feasible solution is feasible for the LP relaxation. -/
theorem IsJfdlpFeasible.isJfdlpLPFeasible {d k C : ℕ} {x : I → J → ℝ} {y : J → ℝ} {z : I → ℝ}
    (h : IsJfdlpFeasible d k C x y z) : IsJfdlpLPFeasible d k C x y z :=
  ⟨fun i j ↦ (h.1 i j).mem_Icc, h.2.1.isUnitIntervalVec, h.2.2.1.isUnitIntervalVec, h.2.2.2⟩

/-- Binary feasibility for the JFDLP under the center objective with epigraph variable `δ`. -/
def IsJfdlpCenterFeasible (c : I → J → ℝ) (d k C : ℕ)
    (x : I → J → ℝ) (y : J → ℝ) (z : I → ℝ) (δ : ℝ) : Prop :=
  IsJfdlpFeasible d k C x y z ∧ SatisfiesCenterEpigraph c x δ

lemma isJfdlpCenterFeasible_def (c : I → J → ℝ) (d k C : ℕ)
    (x : I → J → ℝ) (y : J → ℝ) (z : I → ℝ) (δ : ℝ) :
    IsJfdlpCenterFeasible c d k C x y z δ =
      (IsJfdlpFeasible d k C x y z ∧ SatisfiesCenterEpigraph c x δ) := rfl

@[simp, grind =]
lemma isJfdlpCenterFeasible_iff {c : I → J → ℝ} {d k C : ℕ}
    {x : I → J → ℝ} {y : J → ℝ} {z : I → ℝ} {δ : ℝ} :
    IsJfdlpCenterFeasible c d k C x y z δ ↔
      IsJfdlpFeasible d k C x y z ∧ SatisfiesCenterEpigraph c x δ := Iff.rfl

/-- Every center-feasible tuple has underlying JFDLP binary feasibility. -/
theorem IsJfdlpCenterFeasible.isJfdlpFeasible {c : I → J → ℝ} {d k C : ℕ}
    {x : I → J → ℝ} {y : J → ℝ} {z : I → ℝ} {δ : ℝ}
    (h : IsJfdlpCenterFeasible c d k C x y z δ) : IsJfdlpFeasible d k C x y z :=
  h.1

/-- Every center-feasible tuple satisfies the center epigraph inequalities. -/
theorem IsJfdlpCenterFeasible.satisfiesCenterEpigraph {c : I → J → ℝ} {d k C : ℕ}
    {x : I → J → ℝ} {y : J → ℝ} {z : I → ℝ} {δ : ℝ}
    (h : IsJfdlpCenterFeasible c d k C x y z δ) : SatisfiesCenterEpigraph c x δ :=
  h.2

/-- On nonempty candidate sets, any center-feasible epigraph bound `δ` is at least `centerCost`. -/
theorem IsJfdlpCenterFeasible.centerCost_le [Nonempty I] [Nonempty J] {c : I → J → ℝ} {d k C : ℕ}
    {x : I → J → ℝ} {y : J → ℝ} {z : I → ℝ} {δ : ℝ}
    (h : IsJfdlpCenterFeasible c d k C x y z δ) : centerCost c x ≤ δ :=
  (centerCost_le_iff c x δ).mpr h.2

/-- On nonempty candidate sets, `centerCost c x` is feasible whenever `(x, y, z)` is
JFDLP-feasible. -/
theorem isJfdlpCenterFeasible_centerCost_iff [Nonempty I] [Nonempty J] (c : I → J → ℝ)
    (d k C : ℕ) (x : I → J → ℝ) (y : J → ℝ) (z : I → ℝ) :
    IsJfdlpCenterFeasible c d k C x y z (centerCost c x) ↔ IsJfdlpFeasible d k C x y z :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, satisfiesCenterEpigraph_centerCost c x⟩⟩

/-- Any LP-feasible JFDLP solution forces `d ≤ |I|`, `k ≤ |J|`, and `d ≤ C * k`. -/
theorem IsJfdlpLPFeasible.bounds {d k C : ℕ} {x : I → J → ℝ} {y : J → ℝ} {z : I → ℝ}
    (h : IsJfdlpLPFeasible d k C x y z) :
    d ≤ Fintype.card I ∧ k ≤ Fintype.card J ∧ d ≤ C * k := by
  rcases h with ⟨_, hyU, hzU, hrow, hySum, hcap, hzSum⟩
  rw [Optimization.isUnitIntervalVec_iff] at hyU hzU
  have hdI : (d : ℝ) ≤ (Fintype.card I : ℝ) := by
    calc
      (d : ℝ) = ∑ i : I, z i := hzSum.symm
      _ ≤ ∑ _i : I, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hzU i).2
      _ = (Fintype.card I : ℝ) := by simp
  have hkJ : (k : ℝ) ≤ (Fintype.card J : ℝ) := by
    calc
      (k : ℝ) = ∑ j : J, y j := hySum.symm
      _ ≤ ∑ _j : J, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ (hyU j).2
      _ = (Fintype.card J : ℝ) := by simp
  have hdCk : (d : ℝ) ≤ ((C * k : ℕ) : ℝ) := by
    calc
      (d : ℝ) = ∑ i : I, z i := hzSum.symm
      _ = ∑ i : I, ∑ j : J, x i j := by simp only [hrow]
      _ = ∑ j : J, ∑ i : I, x i j := Finset.sum_comm
      _ ≤ ∑ j : J, (C : ℝ) * y j := Finset.sum_le_sum fun j _ ↦ hcap j
      _ = (C : ℝ) * ∑ j : J, y j := (Finset.mul_sum _ _ _).symm
      _ = (C : ℝ) * (k : ℝ) := by rw [hySum]
      _ = ((C * k : ℕ) : ℝ) := by push_cast; rfl
  exact ⟨Nat.cast_le.mp hdI, Nat.cast_le.mp hkJ, Nat.cast_le.mp hdCk⟩

end Feasibility

section NonColocatedFeasibility

/-- Any non-colocated LP-feasible JFDLP solution on `J` forces `d + k ≤ |J|` and `d ≤ C * k`. -/
theorem IsJfdlpLPFeasible.nonColocated_bounds {J : Type*} [Fintype J] {d k C : ℕ}
    {x : J → J → ℝ} {y z : J → ℝ} (h : IsJfdlpLPFeasible d k C x y z)
    (hnc : IsNonColocated y z) : d + k ≤ Fintype.card J ∧ d ≤ C * k := by
  have hB := h.bounds
  rcases h with ⟨_, _, _, _, hySum, _, hzSum⟩
  have hdk : ((d + k : ℕ) : ℝ) ≤ (Fintype.card J : ℝ) := by
    calc
      ((d + k : ℕ) : ℝ) = (d : ℝ) + (k : ℝ) := by push_cast; rfl
      _ = (∑ j : J, z j) + (∑ j : J, y j) := by rw [hzSum, hySum]
      _ = ∑ j : J, (z j + y j) := Finset.sum_add_distrib.symm
      _ ≤ ∑ _j : J, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hnc j
      _ = (Fintype.card J : ℝ) := by simp
  exact ⟨Nat.cast_le.mp hdk, hB.2.2⟩

end NonColocatedFeasibility

/-! ### Combinatorial feasibility and equivalence with binary IP -/

section Combinatorial

variable {I J : Type*}

/-- Combinatorial feasibility of a facility set `F`, demand set `D`, and assignment `assign`:
`|F| = k`, `|D| = d`, every located demand is assigned to an open facility in `F`, and each open
facility serves at most `C` located demands. -/
def IsCombinatorialFeasible (d k C : ℕ) (F : Finset J) (D : Finset I) (assign : I → J) : Prop :=
  F.card = k ∧ D.card = d ∧ (∀ i ∈ D, assign i ∈ F) ∧
    ∀ j ∈ F, (@Finset.filter I (fun i ↦ assign i = j) (Classical.decPred _) D).card ≤ C

lemma isCombinatorialFeasible_def (d k C : ℕ) (F : Finset J) (D : Finset I) (assign : I → J) :
    IsCombinatorialFeasible d k C F D assign =
      (F.card = k ∧ D.card = d ∧ (∀ i ∈ D, assign i ∈ F) ∧
        ∀ j ∈ F,
          (@Finset.filter I (fun i ↦ assign i = j) (Classical.decPred _) D).card ≤ C) := rfl

@[simp, grind =]
lemma isCombinatorialFeasible_iff {d k C : ℕ} {F : Finset J} {D : Finset I}
    {assign : I → J} :
    IsCombinatorialFeasible d k C F D assign ↔
      F.card = k ∧ D.card = d ∧ (∀ i ∈ D, assign i ∈ F) ∧
        ∀ j ∈ F,
          (@Finset.filter I (fun i ↦ assign i = j) (Classical.decPred _) D).card ≤ C := Iff.rfl

/-- Decidable-equality form of `IsCombinatorialFeasible` using the ambient `DecidableEq J`. -/
theorem isCombinatorialFeasible_iff_decidable [DecidableEq J] {d k C : ℕ} {F : Finset J}
    {D : Finset I} {assign : I → J} :
    IsCombinatorialFeasible d k C F D assign ↔
      F.card = k ∧ D.card = d ∧ (∀ i ∈ D, assign i ∈ F) ∧
        ∀ j ∈ F, (D.filter (fun i ↦ assign i = j)).card ≤ C := by
  simp only [isCombinatorialFeasible_iff]
  refine and_congr_right' <| and_congr_right' <| and_congr_right' ?_
  refine forall₂_congr fun j _ ↦ ?_
  rw [Finset.filter_congr_decidable]

/-- Binary assignment indicator `x_{ij}` induced by located demands `D` and assignment
`assign`. -/
noncomputable def combToBinaryX (D : Finset I) (assign : I → J) : I → J → ℝ :=
  fun i j ↦ @ite ℝ (i ∈ D ∧ assign i = j) (Classical.propDecidable _) 1 0

lemma combToBinaryX_def (D : Finset I) (assign : I → J) (i : I) (j : J) :
    combToBinaryX D assign i j =
      @ite ℝ (i ∈ D ∧ assign i = j) (Classical.propDecidable _) 1 0 := rfl

/-- Evaluation of `combToBinaryX` using any decidable instance on `i ∈ D ∧ assign i = j`. -/
theorem combToBinaryX_eq_ite (D : Finset I) (assign : I → J) (i : I) (j : J)
    [Decidable (i ∈ D ∧ assign i = j)] :
    combToBinaryX D assign i j = if i ∈ D ∧ assign i = j then 1 else 0 := by
  classical
  rw [combToBinaryX_def]
  congr 1

@[simp, grind =]
lemma combToBinaryX_eq_one_iff {D : Finset I} {assign : I → J} {i : I} {j : J} :
    combToBinaryX D assign i j = 1 ↔ i ∈ D ∧ assign i = j := by
  rw [combToBinaryX_def]
  split_ifs with h <;> simp [h]

@[simp, grind =]
lemma combToBinaryX_eq_zero_iff {D : Finset I} {assign : I → J} {i : I} {j : J} :
    combToBinaryX D assign i j = 0 ↔ i ∉ D ∨ assign i ≠ j := by
  rw [combToBinaryX_def]
  split_ifs with h
  · refine ⟨fun h10 ↦ by norm_num at h10, fun hor ↦ ?_⟩
    rcases hor with hD | hne
    · exact absurd h.1 hD
    · exact absurd h.2 hne
  · exact ⟨fun _ ↦ not_and_or.mp h, fun _ ↦ rfl⟩

/-- Every entry of `combToBinaryX D assign` is binary. -/
theorem isBinary_combToBinaryX (D : Finset I) (assign : I → J) (i : I) (j : J) :
    Optimization.IsBinary (combToBinaryX D assign i j) :=
  @Optimization.isBinary_ite (i ∈ D ∧ assign i = j) (Classical.propDecidable _)

/-- Binary facility indicator `y_j` induced by the open facility set `F`. -/
noncomputable def combToBinaryY (F : Finset J) : J → ℝ :=
  fun j ↦ @ite ℝ (j ∈ F) (Classical.propDecidable _) 1 0

lemma combToBinaryY_def (F : Finset J) (j : J) :
    combToBinaryY F j = @ite ℝ (j ∈ F) (Classical.propDecidable _) 1 0 := rfl

/-- Evaluation of `combToBinaryY` using any decidable instance on `j ∈ F`. -/
theorem combToBinaryY_eq_ite (F : Finset J) (j : J) [Decidable (j ∈ F)] :
    combToBinaryY F j = if j ∈ F then 1 else 0 := by
  classical
  rw [combToBinaryY_def]
  congr 1

@[simp, grind =]
lemma combToBinaryY_eq_one_iff {F : Finset J} {j : J} :
    combToBinaryY F j = 1 ↔ j ∈ F := by
  rw [combToBinaryY_def]
  split_ifs with h <;> simp [h]

@[simp, grind =]
lemma combToBinaryY_eq_zero_iff {F : Finset J} {j : J} :
    combToBinaryY F j = 0 ↔ j ∉ F := by
  rw [combToBinaryY_def]
  split_ifs with h <;> simp [h]

/-- `combToBinaryY F` is a binary vector. -/
theorem isBinaryVec_combToBinaryY (F : Finset J) :
    Optimization.IsBinaryVec (combToBinaryY F) :=
  Optimization.isBinaryVec_iff.mpr fun j ↦
    @Optimization.isBinary_ite (j ∈ F) (Classical.propDecidable _)

/-- Binary demand indicator `z_i` induced by the located demand set `D`. -/
noncomputable def combToBinaryZ (D : Finset I) : I → ℝ :=
  fun i ↦ @ite ℝ (i ∈ D) (Classical.propDecidable _) 1 0

lemma combToBinaryZ_def (D : Finset I) (i : I) :
    combToBinaryZ D i = @ite ℝ (i ∈ D) (Classical.propDecidable _) 1 0 := rfl

/-- Evaluation of `combToBinaryZ` using any decidable instance on `i ∈ D`. -/
theorem combToBinaryZ_eq_ite (D : Finset I) (i : I) [Decidable (i ∈ D)] :
    combToBinaryZ D i = if i ∈ D then 1 else 0 := by
  classical
  rw [combToBinaryZ_def]
  congr 1

@[simp, grind =]
lemma combToBinaryZ_eq_one_iff {D : Finset I} {i : I} :
    combToBinaryZ D i = 1 ↔ i ∈ D := by
  rw [combToBinaryZ_def]
  split_ifs with h <;> simp [h]

@[simp, grind =]
lemma combToBinaryZ_eq_zero_iff {D : Finset I} {i : I} :
    combToBinaryZ D i = 0 ↔ i ∉ D := by
  rw [combToBinaryZ_def]
  split_ifs with h <;> simp [h]

/-- `combToBinaryZ D` is a binary vector. -/
theorem isBinaryVec_combToBinaryZ (D : Finset I) :
    Optimization.IsBinaryVec (combToBinaryZ D) :=
  Optimization.isBinaryVec_iff.mpr fun i ↦
    @Optimization.isBinary_ite (i ∈ D) (Classical.propDecidable _)

/-- Generalized non-colocation of combinatorial indicators is equivalent to disjointness of the
embedded images of `D` and `F` in `V`. -/
theorem isNonColocatedGen_combToBinary_iff {V : Type*} (ιI : I → V) (ιJ : J → V)
    (F : Finset J) (D : Finset I) :
    IsNonColocatedGen ιI ιJ (combToBinaryY F) (combToBinaryZ D) ↔
      ∀ i ∈ D, ∀ j ∈ F, ιI i ≠ ιJ j := by
  classical
  simp only [isNonColocatedGen_iff]
  constructor
  · intro h i hi j hj hij
    have hle := h i j hij
    rw [combToBinaryZ_eq_one_iff.mpr hi, combToBinaryY_eq_one_iff.mpr hj] at hle
    norm_num at hle
  · intro h i j hij
    by_cases hi : i ∈ D <;> by_cases hj : j ∈ F
    · exact absurd hij (h i hi j hj)
    · rw [combToBinaryZ_eq_one_iff.mpr hi, combToBinaryY_eq_zero_iff.mpr hj]; norm_num
    · rw [combToBinaryZ_eq_zero_iff.mpr hi, combToBinaryY_eq_one_iff.mpr hj]; norm_num
    · rw [combToBinaryZ_eq_zero_iff.mpr hi, combToBinaryY_eq_zero_iff.mpr hj]; norm_num

/-- On coincident candidate sets (`I = J`), combinatorial indicators satisfy `IsNonColocated` if
and only if `D` and `F` are disjoint. -/
theorem isNonColocated_combToBinary_iff_disjoint (F D : Finset J) :
    IsNonColocated (combToBinaryY F) (combToBinaryZ D) ↔ Disjoint D F := by
  rw [isNonColocated_iff_gen, isNonColocatedGen_combToBinary_iff, Finset.disjoint_left]
  exact ⟨fun h j hjD hjF ↦ h j hjD j hjF rfl,
    fun h i hiD j hjF hij ↦ by rw [id_eq, id_eq] at hij; exact h (hij ▸ hiD) hjF⟩

/-- Demand-to-facility assignment extracted from binary `x` by picking a facility `j` with
`x i j = 1` when one exists (and defaulting arbitrarily otherwise). -/
noncomputable def extractAssign [Nonempty J] (x : I → J → ℝ) (i : I) : J :=
  @dite J (∃ j : J, x i j = 1) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ Classical.arbitrary J)

lemma extractAssign_def [Nonempty J] (x : I → J → ℝ) (i : I) :
    extractAssign x i =
      @dite J (∃ j : J, x i j = 1) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ Classical.arbitrary J) := rfl

/-- Specification of `extractAssign`: whenever `∃ j, x i j = 1`, `x i (extractAssign x i) = 1`. -/
theorem extractAssign_spec [Nonempty J] {x : I → J → ℝ} {i : I} (h : ∃ j : J, x i j = 1) :
    x i (extractAssign x i) = 1 := by
  rw [extractAssign_def, dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

/-- Uniqueness characterization of `extractAssign` when `j` is the sole witness with
`x i j = 1`. -/
theorem extractAssign_eq_of_unique [Nonempty J] {x : I → J → ℝ} {i : I} {j : J}
    (hj : x i j = 1) (huniq : ∀ j', x i j' = 1 → j' = j) :
    extractAssign x i = j :=
  huniq _ (extractAssign_spec ⟨j, hj⟩)

end Combinatorial

section CombinatorialFinite

private lemma sum_ite_mem_eq_card {α : Type*} [Fintype α] (S : Finset α)
    (f : α → ℝ) (hf1 : ∀ a ∈ S, f a = 1) (hf0 : ∀ a ∉ S, f a = 0) :
    ∑ a : α, f a = (S.card : ℝ) := by
  classical
  have hEq : ∀ a : α, f a = if a ∈ S then (1 : ℝ) else 0 := by
    intro a
    by_cases ha : a ∈ S
    · simp only [ha, ↓reduceIte, hf1 a ha]
    · simp only [ha, ↓reduceIte, hf0 a ha]
  simp_rw [hEq, ← Finset.sum_filter (p := fun a ↦ a ∈ S) (f := fun _ ↦ (1 : ℝ)),
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The sum of `combToBinaryY F` over `J` equals `F.card`. -/
theorem sum_combToBinaryY {J : Type*} [Fintype J] (F : Finset J) :
    ∑ j : J, combToBinaryY F j = (F.card : ℝ) :=
  sum_ite_mem_eq_card F (combToBinaryY F)
    (fun _ hj ↦ combToBinaryY_eq_one_iff.mpr hj)
    (fun _ hj ↦ combToBinaryY_eq_zero_iff.mpr hj)

/-- The sum of `combToBinaryZ D` over `I` equals `D.card`. -/
theorem sum_combToBinaryZ {I : Type*} [Fintype I] (D : Finset I) :
    ∑ i : I, combToBinaryZ D i = (D.card : ℝ) :=
  sum_ite_mem_eq_card D (combToBinaryZ D)
    (fun _ hi ↦ combToBinaryZ_eq_one_iff.mpr hi)
    (fun _ hi ↦ combToBinaryZ_eq_zero_iff.mpr hi)

/-- Summing `combToBinaryX D assign i j` over `j : J` recovers `combToBinaryZ D i`. -/
theorem sum_combToBinaryX_right {I J : Type*} [Fintype J] (D : Finset I) (assign : I → J)
    (i : I) : ∑ j : J, combToBinaryX D assign i j = combToBinaryZ D i := by
  classical
  by_cases hi : i ∈ D
  · rw [combToBinaryZ_eq_one_iff.mpr hi, Finset.sum_eq_single (assign i)]
    · exact combToBinaryX_eq_one_iff.mpr ⟨hi, rfl⟩
    · intro j _ hne
      exact combToBinaryX_eq_zero_iff.mpr (Or.inr hne.symm)
    · intro hmem
      exact absurd (Finset.mem_univ (assign i)) hmem
  · rw [combToBinaryZ_eq_zero_iff.mpr hi]
    exact Finset.sum_eq_zero fun j _ ↦ combToBinaryX_eq_zero_iff.mpr (Or.inl hi)

/-- Summing `combToBinaryX D assign i j` over `i : I` counts demands in `D` assigned to `j`. -/
theorem sum_combToBinaryX_left {I J : Type*} [Fintype I] (D : Finset I) (assign : I → J)
    (j : J) : ∑ i : I, combToBinaryX D assign i j =
      ((@Finset.filter I (fun i ↦ assign i = j) (Classical.decPred _) D).card : ℝ) := by
  classical
  let S : Finset I := @Finset.filter I (fun i ↦ assign i = j) (Classical.decPred _) D
  refine sum_ite_mem_eq_card S (fun i ↦ combToBinaryX D assign i j) ?_ ?_
  · intro i hi
    rw [combToBinaryX_eq_one_iff]
    exact Finset.mem_filter.mp hi
  · intro i hi
    rw [combToBinaryX_eq_zero_iff]
    exact not_and_or.mp fun h ↦ hi (Finset.mem_filter.mpr h)

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Any combinatorially feasible `(F, D, assign)` induces a binary JFDLP-feasible solution. -/
theorem IsCombinatorialFeasible.isJfdlpFeasible {d k C : ℕ} {F : Finset J} {D : Finset I}
    {assign : I → J} (h : IsCombinatorialFeasible d k C F D assign) :
    IsJfdlpFeasible d k C (combToBinaryX D assign) (combToBinaryY F) (combToBinaryZ D) := by
  classical
  rcases h with ⟨hF, hD, hAssign, hCap⟩
  refine ⟨isBinary_combToBinaryX D assign, isBinaryVec_combToBinaryY F,
    isBinaryVec_combToBinaryZ D, sum_combToBinaryX_right D assign, ?_, ?_, ?_⟩
  · rw [sum_combToBinaryY, hF]
  · intro j
    rw [sum_combToBinaryX_left]
    by_cases hj : j ∈ F
    · rw [combToBinaryY_eq_one_iff.mpr hj, mul_one]
      exact_mod_cast hCap j hj
    · rw [combToBinaryY_eq_zero_iff.mpr hj, mul_zero]
      have hEmpty : @Finset.filter I (fun i ↦ assign i = j) (Classical.decPred _) D = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        simp only [Finset.mem_filter] at hi
        exact hj (hi.2 ▸ hAssign i hi.1)
      rw [hEmpty, Finset.card_empty, Nat.cast_zero]
  · rw [sum_combToBinaryZ, hD]

/-- The median objective of `combToBinaryX D assign` equals the sum of `c i (assign i)` over
`i ∈ D`. -/
theorem medianObj_combToBinaryX (c : I → J → ℝ) (D : Finset I) (assign : I → J) :
    medianObj c (combToBinaryX D assign) = ∑ i ∈ D, c i (assign i) := by
  classical
  rw [medianObj_apply]
  have hrow : ∀ i : I,
      (∑ j : J, c i j * combToBinaryX D assign i j) = if i ∈ D then c i (assign i) else 0 := by
    intro i
    by_cases hi : i ∈ D
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single (assign i)]
      · rw [combToBinaryX_eq_one_iff.mpr ⟨hi, rfl⟩, mul_one]
      · intro j _ hne
        rw [combToBinaryX_eq_zero_iff.mpr (Or.inr hne.symm), mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ (assign i)) hmem
    · simp only [hi, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [combToBinaryX_eq_zero_iff.mpr (Or.inl hi), mul_zero]
  simp_rw [hrow, ← Finset.sum_filter (p := fun i ↦ i ∈ D) (f := fun i ↦ c i (assign i))]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp

/-- When all costs are nonnegative and `D` is nonempty, `centerCost` of the combinatorial
indicator equals `activeMaxCost`. -/
theorem centerCost_combToBinaryX [Nonempty I] [Nonempty J] {c : I → J → ℝ}
    (hc : ∀ i j, 0 ≤ c i j) {D : Finset I} (hD : D.Nonempty) (assign : I → J) :
    centerCost c (combToBinaryX D assign) = activeMaxCost c D assign hD := by
  classical
  apply le_antisymm
  · rw [centerCost_le_iff, satisfiesCenterEpigraph_iff]
    intro i j
    by_cases hij : i ∈ D ∧ assign i = j
    · rw [combToBinaryX_eq_one_iff.mpr hij, mul_one, ← hij.2]
      exact le_activeMaxCost c D assign hD hij.1
    · rw [combToBinaryX_eq_zero_iff.mpr (not_and_or.mp hij), mul_zero]
      have ⟨i₀, hi₀⟩ := hD
      exact le_trans (hc i₀ (assign i₀)) (le_activeMaxCost c D assign hD hi₀)
  · rw [activeMaxCost_le_iff]
    intro i hi
    have hmul : c i (assign i) = c i (assign i) * combToBinaryX D assign i (assign i) := by
      rw [combToBinaryX_eq_one_iff.mpr ⟨hi, rfl⟩, mul_one]
    rw [hmul]
    exact le_centerCost c (combToBinaryX D assign) i (assign i)

/-- Under strictly negative costs `c < 0`, if any pair `(i₀, j₀)` is unused (`i₀ ∉ D ∨
assign i₀ ≠ j₀`), then `centerCost c (combToBinaryX D assign) = 0 > activeMaxCost c D assign hD`. -/
theorem activeMaxCost_lt_centerCost_of_neg [Nonempty I] [Nonempty J] {c : I → J → ℝ}
    (hc : ∀ i j, c i j < 0) {D : Finset I} (hD : D.Nonempty) (assign : I → J)
    {i₀ : I} {j₀ : J} (hUnused : i₀ ∉ D ∨ assign i₀ ≠ j₀) :
    centerCost c (combToBinaryX D assign) = 0 ∧
      activeMaxCost c D assign hD < centerCost c (combToBinaryX D assign) := by
  have hCenter : centerCost c (combToBinaryX D assign) = 0 := by
    apply le_antisymm
    · rw [centerCost_le_iff, satisfiesCenterEpigraph_iff]
      intro i j
      rcases isBinary_combToBinaryX D assign i j with h0 | h1
      · rw [h0, mul_zero]
      · rw [h1, mul_one]
        exact (hc i j).le
    · have h0 : c i₀ j₀ * combToBinaryX D assign i₀ j₀ = 0 := by
        rw [combToBinaryX_eq_zero_iff.mpr hUnused, mul_zero]
      rw [← h0]
      exact le_centerCost c (combToBinaryX D assign) i₀ j₀
  have hActive : activeMaxCost c D assign hD < 0 := by
    rw [activeMaxCost_apply, Finset.sup'_lt_iff]
    intro i _
    exact hc i (assign i)
  exact ⟨hCenter, hCenter.symm ▸ hActive⟩

/-- Concrete negative-cost witness showing that `c < 0` on a feasible JFDLP instance can produce
`centerCost c x = 0 > activeMaxCost c D assign hD` due to an unused demand-facility edge. -/
theorem activeMaxCost_lt_centerCost_witness :
    let c : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ -1
    let F : Finset (Fin 2) := {0}
    let D : Finset (Fin 1) := {0}
    let assign : Fin 1 → Fin 2 := fun _ ↦ 0
    have hD : D.Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
    IsCombinatorialFeasible 1 1 1 F D assign ∧
      IsJfdlpFeasible 1 1 1 (combToBinaryX D assign) (combToBinaryY F) (combToBinaryZ D) ∧
      centerCost c (combToBinaryX D assign) = 0 ∧
      activeMaxCost c D assign hD = -1 ∧
      activeMaxCost c D assign hD < centerCost c (combToBinaryX D assign) := by
  intro c F D assign hD
  have hComb : IsCombinatorialFeasible 1 1 1 F D assign := by
    refine ⟨by simp [F], by simp [D], fun i _ ↦ ?_, fun j _ ↦ ?_⟩
    · simp [F, assign]
    · have hcard := @Finset.card_filter_le (Fin 1) D (fun i ↦ assign i = j) (Classical.decPred _)
      simpa [D] using hcard
  have hFeas : IsJfdlpFeasible 1 1 1
      (combToBinaryX D assign) (combToBinaryY F) (combToBinaryZ D) :=
    hComb.isJfdlpFeasible
  have hNeg := activeMaxCost_lt_centerCost_of_neg (c := c) (fun _ _ ↦ by norm_num) hD
    assign (i₀ := 0) (j₀ := 1) (Or.inr (by simp [assign]))
  have hAct : activeMaxCost c D assign hD = -1 := by
    simp [activeMaxCost_apply, D, c]
  exact ⟨hComb, hFeas, hNeg.1, hAct, hNeg.2⟩


end CombinatorialFinite

end Papers.arxiv_2211_12587
