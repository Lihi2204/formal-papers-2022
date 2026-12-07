module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy Gotlib, Tali Kaufman, "List Agreement
   Expansion from Coboundary Expansion", arXiv:2210.15714, https://arxiv.org/abs/2210.15714.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2210_15714.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Assignments, `l`-Assignments, and Agreement Expansion

Formalizes Section 1 (`def:coboundary-struct`), Section 2.2
(`subsec:on-assignments-and-l-assignments`), Section 2.5 (`subsec:agreement-expansion`), and
Section 5 (`Test Graph`) of Gotlib and Kaufman, *List Agreement Expansion from Coboundary Expansion*
(`arXiv:2210.15714`).

## Main definitions

* `HasCoboundaryStructure`: coboundary structure of a group-valued function on pairs
  (`def:coboundary-struct`).
* `Assignment`, `IsAgreeingAssignment`, `assignmentDist`, `assignmentDistToAgreeing`:
  local assignments on `k`-faces and their weighted distances.
* `ListAssignment`, `IsAgreeingListAssignment`, `listAssignmentDist`,
  `listAssignmentDistToAgreeing`, `IsTwoLocallyDiffering`: `k`-dimensional `l`-assignments,
  list agreement, and the `2`-locally-differing property (`def:l-assignment`).
* `oneUpDisagreementProb`, `IsOneUpAgreementExpander`: `1`-up agreement expansion
  (Section 2.5).
* `TestGraph`: weighted test graph of a general agreement test (Section 5).

## Main results

* `listAssignmentDistToAgreeing_le_avg_slice`: distance decomposition across arbitrary face
  permutations (`distance-decomposition`, Section 2.2).
* `listAssignmentDistToAgreeing_eq_avg_slice`: exact equality for permutations matching a closest
  agreeing `l`-assignment (Section 2.2, Corollary).
* `agreement_expansion_literal_eq_false`: counterexample showing why the numerator of
  `a_{i, ξ}` (`main.tex:850`) must be the rejection (`≠`) rather than agreement (`=`) probability.
-/

public section

open Finset

namespace Papers.arxiv_2210_15714

/-! ### Coboundary Structure (Section 1, `def:coboundary-struct`) -/

/-- A function `f : S × S → G` has coboundary structure over `A ⊆ S × S` with coefficients in a
group `G` if there exists `g : S → G` such that `f(a, b) = g(b) * g(a)⁻¹` for all `(a, b) ∈ A`
(Definition `def:coboundary-struct`, `main.tex:351-357`). -/
def HasCoboundaryStructure {S G : Type*} [Group G] (A : Set (S × S)) (f : S × S → G) : Prop :=
  ∃ g : S → G, ∀ p ∈ A, f p = g p.2 * (g p.1)⁻¹

/-! ### Assignments and `l`-Assignments (Section 2.2) -/

/-- A local assignment assigning a Boolean (`ZMod 2`) function on vertices to each face
(evaluated on vertices `v ∈ σ` for `k`-faces `σ ∈ K.facesOfDim k`). -/
abbrev Assignment (V : Type*) := Finset V → V → ZMod 2

/-- A `k`-dimensional `l`-assignment assigning `l` local Boolean functions to each face
(Definition `def:l-assignment`, `main.tex:662-672`). -/
abbrev ListAssignment (V : Type*) (l : ℕ) := Finset V → Fin l → V → ZMod 2

section Assignments

variable {V : Type*} {d : ℕ}

/-- An assignment `F` agrees with a global function `g : V → ZMod 2` on `K(k)` if `F σ` matches
`g` on every vertex `v ∈ σ` for every `σ ∈ K(k)`. -/
def AgreesWithGlobal (K : PureComplex V d) (k : ℕ) (F : Assignment V) (g : V → ZMod 2) : Prop :=
  ∀ σ ∈ K.facesOfDim k, ∀ v ∈ σ, F σ v = g v

/-- The set of agreeing `k`-assignments `𝐀` (Definition in Section 2.2, `main.tex:643-649`). -/
def IsAgreeingAssignment (K : PureComplex V d) (k : ℕ) (F : Assignment V) : Prop :=
  ∃ g : V → ZMod 2, AgreesWithGlobal K k F g

/-- Unfolding characterization of `AgreesWithGlobal`. -/
theorem agreesWithGlobal_iff (K : PureComplex V d) (k : ℕ) (F : Assignment V) (g : V → ZMod 2) :
    AgreesWithGlobal K k F g ↔ ∀ σ ∈ K.facesOfDim k, ∀ v ∈ σ, F σ v = g v := by rfl

/-- Unfolding characterization of `IsAgreeingAssignment`. -/
theorem isAgreeingAssignment_iff (K : PureComplex V d) (k : ℕ) (F : Assignment V) :
    IsAgreeingAssignment K k F ↔ ∃ g : V → ZMod 2, AgreesWithGlobal K k F g := by rfl

/-- The canonical agreeing `k`-assignment induced by a global function `g : V → ZMod 2`. -/
def globalAssignment (g : V → ZMod 2) : Assignment V := fun _ v => g v

@[simp]
theorem globalAssignment_apply (g : V → ZMod 2) (σ : Finset V) (v : V) :
    globalAssignment g σ v = g v := (rfl)

theorem isAgreeingAssignment_globalAssignment (K : PureComplex V d) (k : ℕ) (g : V → ZMod 2) :
    IsAgreeingAssignment K k (globalAssignment g) :=
  ⟨g, fun _ _ _ _ => rfl⟩

/-- Distance between two `k`-assignments: the face norm of the `k`-faces on which their local
functions differ (Definition in Section 2.2, `main.tex:650-659`). -/
noncomputable def assignmentDist (K : PureComplex V d) (k : ℕ) (F G : Assignment V) : ℝ := by
  classical
  exact K.faceNorm ((K.facesOfDim k).filter (fun σ => ∃ v ∈ σ, F σ v ≠ G σ v))

/-- Express `assignmentDist` with any `DecidablePred` instance. -/
theorem assignmentDist_eq (K : PureComplex V d) (k : ℕ) (F G : Assignment V)
    [DecidablePred (fun σ : Finset V => ∃ v ∈ σ, F σ v ≠ G σ v)] :
    assignmentDist K k F G =
      K.faceNorm ((K.facesOfDim k).filter (fun σ => ∃ v ∈ σ, F σ v ≠ G σ v)) := by
  unfold assignmentDist
  refine congrArg K.faceNorm ?_
  ext σ
  simp

theorem assignmentDist_nonneg (K : PureComplex V d) (k : ℕ) (F G : Assignment V) :
    0 ≤ assignmentDist K k F G :=
  K.faceNorm_nonneg _

@[simp]
theorem assignmentDist_self (K : PureComplex V d) (k : ℕ) (F : Assignment V) :
    assignmentDist K k F F = 0 := by
  classical
  simp [assignmentDist, K.faceNorm_empty]

theorem assignmentDist_comm (K : PureComplex V d) (k : ℕ) (F G : Assignment V) :
    assignmentDist K k F G = assignmentDist K k G F := by
  classical
  unfold assignmentDist
  refine congrArg K.faceNorm ?_
  ext σ
  simp only [mem_filter, ne_comm]

theorem assignmentDist_eq_of_agreesOn (K : PureComplex V d) (k : ℕ) {F G G' : Assignment V}
    (h : ∀ σ ∈ K.facesOfDim k, ∀ v ∈ σ, G σ v = G' σ v) :
    assignmentDist K k F G = assignmentDist K k F G' := by
  classical
  unfold assignmentDist
  refine congrArg K.faceNorm ?_
  ext σ
  simp only [mem_filter]
  refine and_congr_right fun hσ => exists_congr fun v => and_congr_right fun hv => ?_
  rw [h σ hσ v hv]

/-- Distance from a `k`-assignment `F` to the set of agreeing `k`-assignments `𝐀`. -/
noncomputable def assignmentDistToAgreeing (K : PureComplex V d) (k : ℕ) (F : Assignment V) : ℝ :=
  sInf {r : ℝ | ∃ G : Assignment V, IsAgreeingAssignment K k G ∧ r = assignmentDist K k F G}

theorem bddBelow_assignmentDistToAgreeing (K : PureComplex V d) (k : ℕ) (F : Assignment V) :
    BddBelow {r : ℝ | ∃ G : Assignment V, IsAgreeingAssignment K k G ∧
      r = assignmentDist K k F G} :=
  ⟨0, by rintro _ ⟨G, _, rfl⟩; exact assignmentDist_nonneg K k F G⟩

theorem assignmentDistToAgreeing_nonneg (K : PureComplex V d) (k : ℕ) (F : Assignment V) :
    0 ≤ assignmentDistToAgreeing K k F :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ => hr ▸ assignmentDist_nonneg K k F _

theorem assignmentDistToAgreeing_le (K : PureComplex V d) (k : ℕ) (F G : Assignment V)
    (hG : IsAgreeingAssignment K k G) :
    assignmentDistToAgreeing K k F ≤ assignmentDist K k F G :=
  csInf_le (bddBelow_assignmentDistToAgreeing K k F) ⟨G, hG, rfl⟩

/-- The infimum defining `assignmentDistToAgreeing` is attained by some global function. -/
theorem exists_global_assignmentDist_eq_distToAgreeing (K : PureComplex V d) (k : ℕ)
    (F : Assignment V) :
    ∃ g : V → ZMod 2, assignmentDist K k F (globalAssignment g) =
      assignmentDistToAgreeing K k F := by
  classical
  let S := {r : ℝ | ∃ G : Assignment V, IsAgreeingAssignment K k G ∧ r = assignmentDist K k F G}
  have hne : S.Nonempty := ⟨assignmentDist K k F (globalAssignment 0),
    globalAssignment 0, isAgreeingAssignment_globalAssignment K k 0, rfl⟩
  let Vset : Finset V := (K.facesOfDim k).biUnion id
  have hfin : S.Finite := by
    refine (Set.finite_range (fun g : Vset → ZMod 2 =>
      assignmentDist K k F
        (globalAssignment fun v => if hv : v ∈ Vset then g ⟨v, hv⟩ else 0))).subset ?_
    rintro r ⟨G, ⟨g, hg⟩, rfl⟩
    refine ⟨fun v => g v.1, ?_⟩
    apply assignmentDist_eq_of_agreesOn K k
    intro σ hσ v hv
    have hv' : v ∈ Vset := mem_biUnion.mpr ⟨σ, hσ, hv⟩
    simp only [globalAssignment, hv', dite_true]
    exact (hg σ hσ v hv).symm
  obtain ⟨G, ⟨g, hg⟩, hmem⟩ := hne.csInf_mem hfin
  refine ⟨g, ?_⟩
  change assignmentDist K k F (globalAssignment g) = sInf S
  rw [hmem]
  exact assignmentDist_eq_of_agreesOn K k fun σ hσ v hv => (hg σ hσ v hv).symm

/-- The infimum defining `assignmentDistToAgreeing` is attained by an agreeing assignment. -/
theorem exists_assignmentDist_eq_distToAgreeing (K : PureComplex V d) (k : ℕ) (F : Assignment V) :
    ∃ G : Assignment V, IsAgreeingAssignment K k G ∧
      assignmentDist K k F G = assignmentDistToAgreeing K k F := by
  obtain ⟨g, hg⟩ := exists_global_assignmentDist_eq_distToAgreeing K k F
  exact ⟨globalAssignment g, isAgreeingAssignment_globalAssignment K k g, hg⟩

/-- Distance between two `k`-dimensional `l`-assignments (Definition in Section 2.2,
`main.tex:674-683`). -/
noncomputable def listAssignmentDist (K : PureComplex V d) (k l : ℕ)
    (F G : ListAssignment V l) : ℝ := by
  classical
  exact ∑ σ ∈ K.facesOfDim k,
    K.weight σ * (((Finset.univ.filter (fun i : Fin l => ∃ v ∈ σ, F σ i v ≠ G σ i v)).card : ℝ) /
      (l : ℝ))

/-- Express `listAssignmentDist` with any `DecidablePred` instance. -/
theorem listAssignmentDist_eq (K : PureComplex V d) (k l : ℕ) (F G : ListAssignment V l)
    [∀ σ : Finset V, DecidablePred (fun i : Fin l => ∃ v ∈ σ, F σ i v ≠ G σ i v)] :
    listAssignmentDist K k l F G =
      ∑ σ ∈ K.facesOfDim k,
        K.weight σ *
          (((Finset.univ.filter (fun i : Fin l => ∃ v ∈ σ, F σ i v ≠ G σ i v)).card : ℝ) /
            (l : ℝ)) := by
  unfold listAssignmentDist
  refine Finset.sum_congr (s₁ := K.facesOfDim k) rfl fun σ _ => ?_
  congr 4
  ext i
  simp

theorem listAssignmentDist_nonneg (K : PureComplex V d) (k l : ℕ) (F G : ListAssignment V l) :
    0 ≤ listAssignmentDist K k l F G := by
  classical
  refine Finset.sum_nonneg fun σ _ => ?_
  have hw := K.weight_nonneg σ
  positivity

@[simp]
theorem listAssignmentDist_self (K : PureComplex V d) (k l : ℕ) (F : ListAssignment V l) :
    listAssignmentDist K k l F F = 0 := by
  classical
  rw [listAssignmentDist_eq (K := K)]
  simp

/-- An `l`-assignment `F` is agreeing if there exist `l` global functions `g₁, ..., g_l` and a
permutation `π_σ ∈ S_l` for each `k`-face `σ` such that `F σ (π σ i)` agrees with `g i` on `σ`
(Definition in Section 2.2, `main.tex:687-690`). -/
def IsAgreeingListAssignment (K : PureComplex V d) (k l : ℕ) (F : ListAssignment V l) : Prop :=
  ∃ (g : Fin l → V → ZMod 2) (π : Finset V → Equiv.Perm (Fin l)),
    ∀ σ ∈ K.facesOfDim k, ∀ i : Fin l, ∀ v ∈ σ, F σ (π σ i) v = g i v

/-- Unfolding characterization of `IsAgreeingListAssignment`. -/
theorem isAgreeingListAssignment_iff (K : PureComplex V d) (k l : ℕ) (F : ListAssignment V l) :
    IsAgreeingListAssignment K k l F ↔
      ∃ (g : Fin l → V → ZMod 2) (π : Finset V → Equiv.Perm (Fin l)),
        ∀ σ ∈ K.facesOfDim k, ∀ i : Fin l, ∀ v ∈ σ, F σ (π σ i) v = g i v := by rfl

/-- Distance from an `l`-assignment `F` to the set of agreeing `l`-assignments. -/
noncomputable def listAssignmentDistToAgreeing (K : PureComplex V d) (k l : ℕ)
    (F : ListAssignment V l) : ℝ :=
  sInf {r : ℝ | ∃ G : ListAssignment V l, IsAgreeingListAssignment K k l G ∧
    r = listAssignmentDist K k l F G}

theorem bddBelow_listAssignmentDistToAgreeing (K : PureComplex V d) (k l : ℕ)
    (F : ListAssignment V l) :
    BddBelow {r : ℝ | ∃ G : ListAssignment V l, IsAgreeingListAssignment K k l G ∧
      r = listAssignmentDist K k l F G} :=
  ⟨0, by rintro _ ⟨G, _, rfl⟩; exact listAssignmentDist_nonneg K k l F G⟩

theorem listAssignmentDistToAgreeing_nonneg (K : PureComplex V d) (k l : ℕ)
    (F : ListAssignment V l) : 0 ≤ listAssignmentDistToAgreeing K k l F :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ => hr ▸ listAssignmentDist_nonneg K k l F _

theorem listAssignmentDistToAgreeing_le (K : PureComplex V d) (k l : ℕ)
    (F G : ListAssignment V l) (hG : IsAgreeingListAssignment K k l G) :
    listAssignmentDistToAgreeing K k l F ≤ listAssignmentDist K k l F G :=
  csInf_le (bddBelow_listAssignmentDistToAgreeing K k l F) ⟨G, hG, rfl⟩

/-- The infimum defining `listAssignmentDistToAgreeing` is attained by some agreeing
`l`-assignment. -/
theorem exists_listAssignmentDist_eq_distToAgreeing (K : PureComplex V d) (k l : ℕ)
    (F : ListAssignment V l) :
    ∃ G : ListAssignment V l, IsAgreeingListAssignment K k l G ∧
      listAssignmentDist K k l F G = listAssignmentDistToAgreeing K k l F := by
  classical
  let S := {r : ℝ | ∃ G : ListAssignment V l, IsAgreeingListAssignment K k l G ∧
    r = listAssignmentDist K k l F G}
  have hne : S.Nonempty := by
    refine ⟨listAssignmentDist K k l F (fun _ _ _ => 0), fun _ _ _ => 0, ?_, rfl⟩
    exact ⟨fun _ _ => 0, fun _ => 1, fun _ _ _ _ _ => rfl⟩
  let Vset : Finset V := (K.facesOfDim k).biUnion id
  have hfin : S.Finite := by
    let param := (Fin l → Vset → ZMod 2) × ((K.facesOfDim k) → Equiv.Perm (Fin l))
    let mkG : param → ListAssignment V l := fun p σ i v =>
      if hσ : σ ∈ K.facesOfDim k then
        if hv : v ∈ Vset then p.1 ((p.2 ⟨σ, hσ⟩).symm i) ⟨v, hv⟩ else 0
      else 0
    refine (Set.finite_range (fun p : param => listAssignmentDist K k l F (mkG p))).subset ?_
    rintro r ⟨G, ⟨g, π, hG⟩, rfl⟩
    refine ⟨(fun i v => g i v.1, fun σ => π σ.1), ?_⟩
    unfold listAssignmentDist
    refine Finset.sum_congr rfl fun σ hσ => ?_
    congr 1
    congr 1
    congr 1
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    refine exists_congr fun v => and_congr_right fun hv => ?_
    have hv' : v ∈ Vset := mem_biUnion.mpr ⟨σ, hσ, hv⟩
    have hval := hG σ hσ ((π σ).symm i) v hv
    simp only [Equiv.apply_symm_apply] at hval
    simp only [mkG, hσ, hv', dite_true, hval]
  obtain ⟨G, hG, hmem⟩ := hne.csInf_mem hfin
  exact ⟨G, hG, hmem.symm⟩

/-- An `l`-assignment `F` is `2`-locally-differing if on every `k`-face `σ` and every `i ≠ j`,
`F σ i` and `F σ j` differ on at least two distinct vertices of `σ`
(Definition in Section 2.2, `main.tex:701-707`). -/
def IsTwoLocallyDiffering (K : PureComplex V d) (k l : ℕ) (F : ListAssignment V l) : Prop :=
  ∀ σ ∈ K.facesOfDim k, ∀ i j : Fin l, i ≠ j →
    ∃ x ∈ σ, ∃ y ∈ σ, x ≠ y ∧ F σ i x ≠ F σ j x ∧ F σ i y ≠ F σ j y

/-- Unfolding characterization of `IsTwoLocallyDiffering`. -/
theorem isTwoLocallyDiffering_iff (K : PureComplex V d) (k l : ℕ) (F : ListAssignment V l) :
    IsTwoLocallyDiffering K k l F ↔
      ∀ σ ∈ K.facesOfDim k, ∀ i j : Fin l, i ≠ j →
        ∃ x ∈ σ, ∃ y ∈ σ, x ≠ y ∧ F σ i x ≠ F σ j x ∧ F σ i y ≠ F σ j y := by rfl

/-- Helper identity expressing `listAssignmentDist` as the average of permuted slice distances. -/
theorem listAssignmentDist_eq_avg_slice (K : PureComplex V d) (k l : ℕ)
    (F G : ListAssignment V l) (π : Finset V → Equiv.Perm (Fin l)) :
    listAssignmentDist K k l F G =
      (1 / (l : ℝ)) * ∑ i : Fin l,
        assignmentDist K k (fun σ => F σ (π σ i)) (fun σ => G σ (π σ i)) := by
  classical
  unfold listAssignmentDist assignmentDist
  simp only [PureComplex.faceNorm_eq_sum]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hcard :
      ((Finset.univ.filter (fun i : Fin l => ∃ v ∈ σ, F σ i v ≠ G σ i v)).card : ℝ) =
        ∑ i : Fin l, if ∃ v ∈ σ, F σ (π σ i) v ≠ G σ (π σ i) v then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Fintype.sum_equiv (π σ).symm _ _ fun i => ?_
    simp only [Equiv.apply_symm_apply]
    split_ifs <;> simp
  have hsum :
      ∑ i : Fin l, (if ∃ v ∈ σ, F σ (π σ i) v ≠ G σ (π σ i) v then K.weight σ else 0) =
        K.weight σ *
          ∑ i : Fin l, if ∃ v ∈ σ, F σ (π σ i) v ≠ G σ (π σ i) v then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [hcard, hsum]
  ring

/-- Lemma `distance-decomposition` (Section 2.2, `main.tex:709-735`): for every family of
permutations `π`, the distance from `F` to agreeing `l`-assignments is at most the average of
the distances of the `l` permuted slice assignments to agreeing assignments. -/
theorem listAssignmentDistToAgreeing_le_avg_slice (K : PureComplex V d) (k l : ℕ)
    (F : ListAssignment V l) (π : Finset V → Equiv.Perm (Fin l)) :
    listAssignmentDistToAgreeing K k l F ≤
      (1 / (l : ℝ)) * ∑ i : Fin l, assignmentDistToAgreeing K k (fun σ => F σ (π σ i)) := by
  classical
  choose g hg using fun i : Fin l =>
    exists_global_assignmentDist_eq_distToAgreeing K k (fun σ => F σ (π σ i))
  let G : ListAssignment V l := fun σ j => g ((π σ).symm j)
  have hG : IsAgreeingListAssignment K k l G :=
    ⟨g, π, fun σ _ i v _ => by simp [G]⟩
  calc listAssignmentDistToAgreeing K k l F
      ≤ listAssignmentDist K k l F G := listAssignmentDistToAgreeing_le K k l F G hG
    _ = (1 / (l : ℝ)) * ∑ i : Fin l,
          assignmentDist K k (fun σ => F σ (π σ i)) (fun σ => G σ (π σ i)) :=
        listAssignmentDist_eq_avg_slice K k l F G π
    _ = (1 / (l : ℝ)) * ∑ i : Fin l, assignmentDistToAgreeing K k (fun σ => F σ (π σ i)) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hslice : (fun σ => G σ (π σ i)) = globalAssignment (g i) := by
          ext σ v; simp [G, globalAssignment]
        rw [hslice, hg i]

/-- Corollary (Section 2.2, `main.tex:736-748`): if `F̃` is an agreeing `l`-assignment minimizing
`listAssignmentDist K k l F F̃` and `π` aligns each slice of `F̃` with a global function, then
`listAssignmentDistToAgreeing` equals the average of the slice distances. -/
theorem listAssignmentDistToAgreeing_eq_avg_slice (K : PureComplex V d) (k l : ℕ)
    (F Ftilde : ListAssignment V l) (π : Finset V → Equiv.Perm (Fin l))
    (hmin : listAssignmentDist K k l F Ftilde = listAssignmentDistToAgreeing K k l F)
    (hslice : ∀ i : Fin l, IsAgreeingAssignment K k (fun σ => Ftilde σ (π σ i))) :
    listAssignmentDistToAgreeing K k l F =
      (1 / (l : ℝ)) * ∑ i : Fin l, assignmentDistToAgreeing K k (fun σ => F σ (π σ i)) := by
  refine le_antisymm (listAssignmentDistToAgreeing_le_avg_slice K k l F π) ?_
  rw [← hmin, listAssignmentDist_eq_avg_slice K k l F Ftilde π]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  exact assignmentDistToAgreeing_le K k _ _ (hslice i)

/-! ### Agreement Expansion and Test Graphs (Section 2.5 & Section 5) -/

/-- Rejection probability of the `1`-up agreement test on a `k`-assignment `F`: sample a
`(k + 1)`-face `η` according to `K.weight`, then sample two distinct `k`-subfaces `σ₁, σ₂ ⊂ η`
uniformly at random, and check whether `F σ₁` and `F σ₂` disagree on `σ₁ ∩ σ₂`. -/
noncomputable def oneUpDisagreementProb [DecidableEq V] (K : PureComplex V d) (k : ℕ)
    (F : Assignment V) : ℝ := by
  classical
  exact ∑ η ∈ K.facesOfDim (k + 1),
    K.weight η *
      ((((η.powersetCard (k + 1)).powersetCard 2).filter (fun p =>
          ∃ σ₁ ∈ p, ∃ σ₂ ∈ p, ∃ v ∈ σ₁ ∩ σ₂, F σ₁ v ≠ F σ₂ v)).card : ℝ) /
        (((k + 2).choose 2 : ℝ))

theorem oneUpDisagreementProb_nonneg [DecidableEq V] (K : PureComplex V d) (k : ℕ)
    (F : Assignment V) : 0 ≤ oneUpDisagreementProb K k F := by
  classical
  refine Finset.sum_nonneg fun η _ => ?_
  have hw := K.weight_nonneg η
  positivity

/-- Express `oneUpDisagreementProb` using any `DecidablePred` instance. -/
theorem oneUpDisagreementProb_eq [DecidableEq V] (K : PureComplex V d) (k : ℕ)
    (F : Assignment V)
    [DecidablePred (fun p : Finset (Finset V) =>
      ∃ σ₁ ∈ p, ∃ σ₂ ∈ p, ∃ v ∈ σ₁ ∩ σ₂, F σ₁ v ≠ F σ₂ v)] :
    oneUpDisagreementProb K k F =
      ∑ η ∈ K.facesOfDim (k + 1),
        K.weight η *
          ((((η.powersetCard (k + 1)).powersetCard 2).filter (fun p =>
              ∃ σ₁ ∈ p, ∃ σ₂ ∈ p, ∃ v ∈ σ₁ ∩ σ₂, F σ₁ v ≠ F σ₂ v)).card : ℝ) /
            (((k + 2).choose 2 : ℝ)) := by
  unfold oneUpDisagreementProb
  refine Finset.sum_congr (s₁ := K.facesOfDim (k + 1)) rfl fun η _ => ?_
  congr 1
  congr 1
  congr 1
  congr 1
  ext p
  simp

/-- A pure `d`-dimensional complex `K` is an `α`-`1`-up agreement expander (Section 2.5,
`main.tex:854-868`) if `0 < α` and for every `1 ≤ k` with `k + 1 ≤ d` and every `k`-assignment `F`,
`(α / k) * dist(F, 𝐀) ≤ Pr_{D_↑}[F disagrees]`. -/
def IsOneUpAgreementExpander [DecidableEq V] (K : PureComplex V d) (α : ℝ) : Prop :=
  0 < α ∧ ∀ k : ℕ, 1 ≤ k → k + 1 ≤ d → ∀ F : Assignment V,
    (α / (k : ℝ)) * assignmentDistToAgreeing K k F ≤ oneUpDisagreementProb K k F

/-- Unfolding lemma for `IsOneUpAgreementExpander`. -/
theorem isOneUpAgreementExpander_iff [DecidableEq V] (K : PureComplex V d) (α : ℝ) :
    IsOneUpAgreementExpander K α ↔
      0 < α ∧ ∀ k : ℕ, 1 ≤ k → k + 1 ≤ d → ∀ F : Assignment V,
        (α / (k : ℝ)) * assignmentDistToAgreeing K k F ≤ oneUpDisagreementProb K k F :=
  by rfl

/-- A weighted test graph `G = (V, E, w_T)` of a general symmetric agreement test on `k`-faces
of `K` (Definition in Section 5, `main.tex:1514-1523`). -/
structure TestGraph (K : PureComplex V d) (k : ℕ) where
  /-- The probability weight assigned to each unordered pair of distinct `k`-faces. -/
  pairWeight : Finset (Finset V) → ℝ
  /-- Pair weights are nonnegative. -/
  pairWeight_nonneg : ∀ e, 0 ≤ pairWeight e
  /-- Support edges: unordered pairs `{σ₁, σ₂}` of `k`-faces with strictly positive weight. -/
  edges : Finset (Finset (Finset V))
  /-- Every edge in `edges` is a 2-element subset of `K.facesOfDim k`. -/
  edges_subset : ∀ e ∈ edges, e.card = 2 ∧ ∀ σ ∈ e, σ ∈ K.facesOfDim k
  /-- Edges have positive weight. -/
  pairWeight_pos : ∀ e ∈ edges, 0 < pairWeight e
  /-- Total probability mass sums to `1`. -/
  sum_pairWeight : ∑ e ∈ edges, pairWeight e = 1

/-- Rejection probability of a general agreement test described by its `TestGraph`. -/
noncomputable def TestGraph.disagreementProb [DecidableEq V] {K : PureComplex V d} {k : ℕ}
    (T : TestGraph K k) (F : Assignment V) : ℝ := by
  classical
  exact ∑ e ∈ T.edges.filter (fun e => ∃ σ₁ ∈ e, ∃ σ₂ ∈ e, ∃ v ∈ σ₁ ∩ σ₂, F σ₁ v ≠ F σ₂ v),
    T.pairWeight e

/-- Express `TestGraph.disagreementProb` using any `DecidablePred` instance. -/
theorem TestGraph.disagreementProb_eq [DecidableEq V] {K : PureComplex V d} {k : ℕ}
    (T : TestGraph K k) (F : Assignment V)
    [DecidablePred (fun e : Finset (Finset V) =>
      ∃ σ₁ ∈ e, ∃ σ₂ ∈ e, ∃ v ∈ σ₁ ∩ σ₂, F σ₁ v ≠ F σ₂ v)] :
    T.disagreementProb F =
      ∑ e ∈ T.edges.filter (fun e => ∃ σ₁ ∈ e, ∃ σ₂ ∈ e, ∃ v ∈ σ₁ ∩ σ₂, F σ₁ v ≠ F σ₂ v),
        T.pairWeight e := by
  unfold TestGraph.disagreementProb
  refine congrArg (fun s => ∑ e ∈ s, T.pairWeight e) ?_
  ext e
  simp

/-- A general agreement test `T` on `K(k)` has agreement expansion `β > 0` if
`β * dist(F, 𝐀) ≤ T.disagreementProb F` for every `k`-assignment `F`. -/
def TestGraph.IsAgreementTest [DecidableEq V] {K : PureComplex V d} {k : ℕ}
    (T : TestGraph K k) (β : ℝ) : Prop :=
  0 < β ∧ ∀ F : Assignment V, β * assignmentDistToAgreeing K k F ≤ T.disagreementProb F

/-- Unfolding lemma for `TestGraph.IsAgreementTest`. -/
theorem TestGraph.isAgreementTest_iff [DecidableEq V] {K : PureComplex V d} {k : ℕ}
    (T : TestGraph K k) (β : ℝ) :
    T.IsAgreementTest β ↔
      0 < β ∧ ∀ F : Assignment V, β * assignmentDistToAgreeing K k F ≤ T.disagreementProb F :=
  by rfl

/-- Counterexample witnessing that the literal `=` in Definition `Agreement expansion in the i-th
dimension` (`main.tex:850`) cannot hold for any positive `α`: for a single triangle `Δ₂` (`d = 2`)
and `k = 1`, there exists a non-agreeing `1`-assignment with `0` agreement probability on `D_↑`
and strictly positive distance to agreeing assignments. -/
theorem agreement_expansion_literal_eq_false :
    ∃ (K : PureComplex (Fin 3) 2) (F : Assignment (Fin 3)),
      0 < assignmentDistToAgreeing K 1 F ∧
      (∀ η ∈ K.facesOfDim 2, ∀ σ₁ ∈ η.powersetCard 2, ∀ σ₂ ∈ η.powersetCard 2,
        σ₁ ≠ σ₂ → ∃ v ∈ σ₁ ∩ σ₂, F σ₁ v ≠ F σ₂ v) := by
  let K : PureComplex (Fin 3) 2 :=
    { toComplex :=
        { faces := {σ : Finset (Fin 3) | σ.Nonempty}
          isRelLowerSet_faces := fun {_} h => ⟨h, fun _ _ ht => ht⟩ }
      finite_faces := Set.toFinite _
      card_le := fun σ _ => by
        have := Finset.card_le_univ σ
        simpa using this
      exists_top_superset := fun σ _ =>
        ⟨Finset.univ, Finset.univ_nonempty, by simp, Finset.subset_univ σ⟩
      exists_top := ⟨Finset.univ, Finset.univ_nonempty, by simp⟩ }
  -- Define `F` on edges of `Δ₂`: `{0,1} ↦ (0,0)`, `{1,2} ↦ (1,0)`, `{0,2} ↦ (1,1)`
  -- so every two distinct edges disagree on their shared vertex!
  let F : Assignment (Fin 3) := fun σ v =>
    if σ = ({0, 1} : Finset (Fin 3)) then 0
    else if σ = ({1, 2} : Finset (Fin 3)) then (if v = 1 then 1 else 0)
    else 1
  refine ⟨K, F, ?_, ?_⟩
  · -- Distance to agreeing is positive because `F` is not agreeing (cannot match all 3 edges).
    obtain ⟨g, hg⟩ := exists_global_assignmentDist_eq_distToAgreeing K 1 F
    rw [← hg]
    have hne : ¬ AgreesWithGlobal K 1 F g := by
      intro hag
      have h01 : ({0, 1} : Finset (Fin 3)) ∈ K.facesOfDim 1 :=
        (K.mem_facesOfDim 1).mpr ⟨Finset.insert_nonempty _ _, by decide⟩
      have h12 : ({1, 2} : Finset (Fin 3)) ∈ K.facesOfDim 1 :=
        (K.mem_facesOfDim 1).mpr ⟨Finset.insert_nonempty _ _, by decide⟩
      have h02 : ({0, 2} : Finset (Fin 3)) ∈ K.facesOfDim 1 :=
        (K.mem_facesOfDim 1).mpr ⟨Finset.insert_nonempty _ _, by decide⟩
      have e1 : (0 : ZMod 2) = g 1 := by simpa [F] using hag {0, 1} h01 1 (by simp)
      have e2 : (1 : ZMod 2) = g 1 := by
        have := hag {1, 2} h12 1 (by simp)
        have hne12 : ({1, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
        simpa [F, hne12] using this
      have : (0 : ZMod 2) = 1 := e1.trans e2.symm
      exact absurd this (by decide)
    unfold AgreesWithGlobal at hne
    push Not at hne
    obtain ⟨σ, hσ, v, hv, hfv⟩ := hne
    unfold assignmentDist
    rw [PureComplex.faceNorm_eq_sum]
    refine Finset.sum_pos' (fun τ _ => K.weight_nonneg τ)
      ⟨σ, ?_, K.weight_pos_of_mem ((K.mem_facesOfDim 1).mp hσ).1⟩
    simp only [mem_filter]
    exact ⟨hσ, v, hv, hfv⟩
  · intro η hη σ₁ hσ₁ σ₂ hσ₂ hne
    have hη_univ : η = Finset.univ := by
      have hcard := ((K.mem_facesOfDim 2).mp hη).2
      exact Finset.eq_univ_of_card η (by simpa using hcard)
    subst hη_univ
    revert σ₁ σ₂
    decide

end Assignments

end Papers.arxiv_2210_15714
