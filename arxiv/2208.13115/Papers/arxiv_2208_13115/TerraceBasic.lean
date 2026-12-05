module

/- Source paper attribution (adapted work):
Mark Holmes and Thomas S. Salisbury, "Percolation of terraces, and enhancements for the orthant
model", Transactions of the American Mathematical Society, Series B (2025), arXiv:2208.13115,
https://arxiv.org/abs/2208.13115, https://doi.org/10.1090/btran/220.
Copyright © 2022–2025 Mark Holmes and Thomas S. Salisbury.
Source licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranty (see Section 5
of CC BY 4.0). This Lean 4 file is an AI-generated formalization adapted from the source preprint.
No endorsement by the authors is implied. -/

public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Order.Int.LeastGreatest

import Mathlib.Algebra.Order.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Terraces in the Integer Lattice $\mathbb{Z}^d$

This module formalizes the basic discrete geometry of good sets and terraces in the integer
lattice $\mathbb{Z}^d$ (`Fin d → ℤ`) from Holmes and Salisbury, *Percolation of terraces, and
enhancements for the orthant model* (`arXiv:2208.13115`).

## Main declarations

- `Papers.«arxiv-2208.13115».stdBasis`, `Papers.«arxiv-2208.13115».onesVec`: standard basis
  vectors $e_i$ and the all-ones vector $\mathbf{1}$ in $\mathbb{Z}^d$.
- `Papers.«arxiv-2208.13115».upperCone`, `Papers.«arxiv-2208.13115».lowerCone`,
  `Papers.«arxiv-2208.13115».upperClosureZ`, `Papers.«arxiv-2208.13115».lowerClosureZ`,
  `Papers.«arxiv-2208.13115».latticeBox`: cones $z_+, z_-$, closures $C_+, C_-$, and lattice boxes
  $[a, b]$.
- `Papers.«arxiv-2208.13115».IsSaturated`, `Papers.«arxiv-2208.13115».IsSolidAbove`,
  `Papers.«arxiv-2208.13115».IsSolidBelow`, `Papers.«arxiv-2208.13115».IsCoordBddBelow`,
  `Papers.«arxiv-2208.13115».IsBddBelowZ`, `Papers.«arxiv-2208.13115».IsCoordBddAbove`,
  `Papers.«arxiv-2208.13115».IsBddAboveZ`, `Papers.«arxiv-2208.13115».IsGoodSet`: basic order
  and finiteness properties defining good sets.
- `Papers.«arxiv-2208.13115».leastCoordIn`, `Papers.«arxiv-2208.13115».terraceMap`,
  `Papers.«arxiv-2208.13115».terraceOf`, `Papers.«arxiv-2208.13115».IsTerrace`: the projection map
  $\gamma_C$, the terrace $\lambda_C$, and the terrace predicate.
- `Papers.«arxiv-2208.13115».IsTerrace.isSaturated` through
  `Papers.«arxiv-2208.13115».IsTerrace.mem_iff_mem_upperClosureZ_and_exists_sub_notMem`:
  structural properties of terraces (`lem:terrace` `(i)`–`(ix)` and `rem:terrace_neighbour`).
- `Papers.«arxiv-2208.13115».isGoodSet_iInter_upperClosureZ_of_antitone`,
  `Papers.«arxiv-2208.13115».iInter_eq_terraceOf_of_antitone`,
  `Papers.«arxiv-2208.13115».isTerrace_iInter_of_antitone`: decreasing sequences of terraces.
- `Papers.«arxiv-2208.13115».terraceInterior`, `Papers.«arxiv-2208.13115».IsIrreducibleTerrace`,
  `Papers.«arxiv-2208.13115».IsTerrace.neg_iff_terraceInterior_eq_empty`: terrace interiors
  $H_\Lambda$, irreducible terraces, and negation duality.
- `Papers.«arxiv-2208.13115».IsTerraceStep`,
  `Papers.«arxiv-2208.13115».IsTerrace.exists_monotone_path`,
  `Papers.«arxiv-2208.13115».exists_selfAvoiding_path_compl_upperClosureZ`,
  `Papers.«arxiv-2208.13115».exists_selfAvoiding_path_upperClosureZ_diff`: monotone paths on
  terraces and self-avoiding paths in $(\Lambda_+)^c$ and $\Lambda_+ \setminus \Lambda$.
- `Papers.«arxiv-2208.13115».diagHyperplane_isIrreducibleTerrace`,
  `Papers.«arxiv-2208.13115».reducibleTerrace_witness`: concrete witnesses in $\mathbb{Z}^2$.

## Source correspondence

- `Enhancements_Final.tex` (`arXiv:2208.13115`):
  - `\label{C_+def}`, `\label{+subset}`: `upperCone`, `lowerCone`, `upperClosureZ`,
    `lowerClosureZ`, `upperClosureZ_empty`, `upperClosureZ_mono`.
  - `\label{solidabove_union}`, `\label{boundedbelow_union}`, `\label{def:good}`,
    `\label{good_union}`: `IsSolidAbove.union`, `IsBddBelowZ.union`, `IsGoodSet`,
    `IsGoodSet.union`.
  - `\label{def:terrace}`, `\label{boxdef}`: `terraceMap`, `terraceOf`, `IsTerrace`, `latticeBox`.
  - `\label{lem:terrace}` parts `(i)`–`(ix)` and `\label{rem:terrace_neighbour}`:
    `IsTerrace.isSaturated` through `IsTerrace.mem_iff_mem_upperClosureZ_and_exists_sub_notMem`.
  - `\label{lem:decreasing_terraces}`: `isGoodSet_iInter_upperClosureZ_of_antitone`,
    `iInter_eq_terraceOf_of_antitone`, `isTerrace_iInter_of_antitone`.
  - `\label{lem:minus_terrace}`: `IsTerrace.neg_iff_terraceInterior_eq_empty`.
  - `\label{standardpath}`: `IsTerrace.exists_monotone_path`.
  - `\label{lem:connected}`: `exists_selfAvoiding_path_compl_upperClosureZ`,
    `exists_selfAvoiding_path_upperClosureZ_diff`.
-/

@[expose] public section

open Combinatorics.Grid SimpleGraph
open scoped Pointwise

namespace Papers.arxiv_2208_13115

/-! ### Standard Basis Vectors, Cones, Closures, and Boxes -/

section BasicVectorsAndCones

/-- The $i$-th standard basis vector $e_i \in \mathbb{Z}^d$ (`Fin d → ℤ`). -/
def stdBasis {d : ℕ} (i : Fin d) : Fin d → ℤ := Pi.single i 1

lemma stdBasis_def {d : ℕ} (i : Fin d) : stdBasis i = Pi.single i 1 := rfl

@[simp, grind =]
lemma stdBasis_apply {d : ℕ} (i j : Fin d) :
    stdBasis i j = if j = i then 1 else 0 := Pi.single_apply i 1 j

lemma stdBasis_eq_intAxisPoint {d : ℕ} (i : Fin d) : stdBasis i = intAxisPoint d i 1 := rfl

lemma smul_stdBasis_eq_intAxisPoint {d : ℕ} (k : ℤ) (i : Fin d) :
    k • stdBasis i = intAxisPoint d i k := by
  ext j; simp only [Pi.smul_apply, smul_eq_mul, stdBasis_apply, intAxisPoint_apply]
  split_ifs <;> simp

@[grind =]
lemma add_stdBasis_apply {d : ℕ} (x : Fin d → ℤ) (i j : Fin d) :
    (x + stdBasis i) j = if j = i then x i + 1 else x j := by
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

@[grind =]
lemma sub_stdBasis_apply {d : ℕ} (x : Fin d → ℤ) (i j : Fin d) :
    (x - stdBasis i) j = if j = i then x i - 1 else x j := by
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

lemma add_smul_stdBasis_apply {d : ℕ} (x : Fin d → ℤ) (k : ℤ) (i j : Fin d) :
    (x + k • stdBasis i) j = if j = i then x i + k else x j := by
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

lemma le_add_stdBasis {d : ℕ} (x : Fin d → ℤ) (i : Fin d) : x ≤ x + stdBasis i := fun j ↦ by
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

lemma sub_stdBasis_le {d : ℕ} (x : Fin d → ℤ) (i : Fin d) : x - stdBasis i ≤ x := fun j ↦ by
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

lemma add_smul_stdBasis_le_of_le {d : ℕ} (x : Fin d → ℤ) (i : Fin d) {k l : ℤ} (hkl : k ≤ l) :
    x + k • stdBasis i ≤ x + l • stdBasis i := fun j ↦ by
  by_cases hj : j = i
  · subst hj; simp [hkl]
  · simp [hj]

lemma intLatticeGraph_adj_iff_exists_stdBasis {d : ℕ} {x y : Fin d → ℤ} :
    (intLatticeGraph d).Adj x y ↔ ∃ i : Fin d, y = x + stdBasis i ∨ y = x - stdBasis i := by
  rw [← mem_intLatticeNeighbors, intLatticeNeighbors_def, Finset.mem_union,
    Finset.mem_image, Finset.mem_image]
  exact ⟨by rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩); exacts [⟨i, Or.inl rfl⟩, ⟨i, Or.inr rfl⟩],
    by rintro ⟨i, rfl | rfl⟩; exacts [Or.inl ⟨i, Finset.mem_univ i, rfl⟩,
      Or.inr ⟨i, Finset.mem_univ i, rfl⟩]⟩

/-- The all-ones vector $\mathbf{1} = (1, \dots, 1) \in \mathbb{Z}^d$. -/
def onesVec (d : ℕ) : Fin d → ℤ := fun _ ↦ 1

lemma onesVec_def (d : ℕ) : onesVec d = fun _ ↦ 1 := rfl

@[simp, grind =]
lemma onesVec_apply (d : ℕ) (i : Fin d) : onesVec d i = 1 := rfl

/-- The upper orthant cone $z_+ = \{y \in \mathbb{Z}^d \mid z \le y\}$. -/
def upperCone {d : ℕ} (z : Fin d → ℤ) : Set (Fin d → ℤ) := Set.Ici z

lemma upperCone_def {d : ℕ} (z : Fin d → ℤ) : upperCone z = Set.Ici z := rfl

@[simp, grind =]
lemma mem_upperCone {d : ℕ} {z y : Fin d → ℤ} : y ∈ upperCone z ↔ z ≤ y := Iff.rfl

/-- The lower orthant cone $z_- = \{y \in \mathbb{Z}^d \mid y \le z\}$. -/
def lowerCone {d : ℕ} (z : Fin d → ℤ) : Set (Fin d → ℤ) := Set.Iic z

lemma lowerCone_def {d : ℕ} (z : Fin d → ℤ) : lowerCone z = Set.Iic z := rfl

@[simp, grind =]
lemma mem_lowerCone {d : ℕ} {z y : Fin d → ℤ} : y ∈ lowerCone z ↔ y ≤ z := Iff.rfl

/-- The upper closure $C_+ = \{y \in \mathbb{Z}^d \mid \exists z \in C,\; z \le y\}$. -/
def upperClosureZ {d : ℕ} (C : Set (Fin d → ℤ)) : Set (Fin d → ℤ) := {y | ∃ z ∈ C, z ≤ y}

lemma upperClosureZ_def {d : ℕ} (C : Set (Fin d → ℤ)) :
    upperClosureZ C = {y | ∃ z ∈ C, z ≤ y} := rfl

@[simp, grind =]
lemma mem_upperClosureZ {d : ℕ} {C : Set (Fin d → ℤ)} {y : Fin d → ℤ} :
    y ∈ upperClosureZ C ↔ ∃ z ∈ C, z ≤ y := Iff.rfl

@[simp, grind =]
lemma upperClosureZ_empty (d : ℕ) : upperClosureZ (∅ : Set (Fin d → ℤ)) = ∅ := by ext y; simp

lemma upperClosureZ_mono {d : ℕ} {A B : Set (Fin d → ℤ)} (h : A ⊆ B) :
    upperClosureZ A ⊆ upperClosureZ B := fun _ ⟨z, hz, hzy⟩ ↦ ⟨z, h hz, hzy⟩

lemma subset_upperClosureZ {d : ℕ} (C : Set (Fin d → ℤ)) : C ⊆ upperClosureZ C :=
  fun z hz ↦ ⟨z, hz, le_rfl⟩

@[simp, grind =]
lemma upperClosureZ_idem {d : ℕ} (C : Set (Fin d → ℤ)) :
    upperClosureZ (upperClosureZ C) = upperClosureZ C := by
  ext y
  exact ⟨fun ⟨_, ⟨z, hz, hzw⟩, hwy⟩ ↦ ⟨z, hz, hzw.trans hwy⟩, fun h ↦ subset_upperClosureZ _ h⟩

@[simp, grind =]
lemma upperClosureZ_union {d : ℕ} (A B : Set (Fin d → ℤ)) :
    upperClosureZ (A ∪ B) = upperClosureZ A ∪ upperClosureZ B := by
  ext y; simp only [mem_upperClosureZ, Set.mem_union]
  exact ⟨by rintro ⟨z, hz | hz, hzy⟩; exacts [Or.inl ⟨z, hz, hzy⟩, Or.inr ⟨z, hz, hzy⟩],
    by rintro (⟨z, hz, hzy⟩ | ⟨z, hz, hzy⟩); exacts [⟨z, Or.inl hz, hzy⟩, ⟨z, Or.inr hz, hzy⟩]⟩

/-- The lower closure $C_- = \{y \in \mathbb{Z}^d \mid \exists z \in C,\; y \le z\}$. -/
def lowerClosureZ {d : ℕ} (C : Set (Fin d → ℤ)) : Set (Fin d → ℤ) := {y | ∃ z ∈ C, y ≤ z}

lemma lowerClosureZ_def {d : ℕ} (C : Set (Fin d → ℤ)) :
    lowerClosureZ C = {y | ∃ z ∈ C, y ≤ z} := rfl

@[simp, grind =]
lemma mem_lowerClosureZ {d : ℕ} {C : Set (Fin d → ℤ)} {y : Fin d → ℤ} :
    y ∈ lowerClosureZ C ↔ ∃ z ∈ C, y ≤ z := Iff.rfl

@[simp, grind =]
lemma lowerClosureZ_empty (d : ℕ) : lowerClosureZ (∅ : Set (Fin d → ℤ)) = ∅ := by ext y; simp

lemma lowerClosureZ_mono {d : ℕ} {A B : Set (Fin d → ℤ)} (h : A ⊆ B) :
    lowerClosureZ A ⊆ lowerClosureZ B := fun _ ⟨z, hz, hyz⟩ ↦ ⟨z, h hz, hyz⟩

lemma subset_lowerClosureZ {d : ℕ} (C : Set (Fin d → ℤ)) : C ⊆ lowerClosureZ C :=
  fun z hz ↦ ⟨z, hz, le_rfl⟩

@[simp, grind =]
lemma lowerClosureZ_idem {d : ℕ} (C : Set (Fin d → ℤ)) :
    lowerClosureZ (lowerClosureZ C) = lowerClosureZ C := by
  ext y
  exact ⟨fun ⟨_, ⟨z, hz, hwz⟩, hyw⟩ ↦ ⟨z, hz, hyw.trans hwz⟩, fun h ↦ subset_lowerClosureZ _ h⟩

@[simp, grind =]
lemma lowerClosureZ_union {d : ℕ} (A B : Set (Fin d → ℤ)) :
    lowerClosureZ (A ∪ B) = lowerClosureZ A ∪ lowerClosureZ B := by
  ext y; simp only [mem_lowerClosureZ, Set.mem_union]
  exact ⟨by rintro ⟨z, hz | hz, hyz⟩; exacts [Or.inl ⟨z, hz, hyz⟩, Or.inr ⟨z, hz, hyz⟩],
    by rintro (⟨z, hz, hyz⟩ | ⟨z, hz, hyz⟩); exacts [⟨z, Or.inl hz, hyz⟩, ⟨z, Or.inr hz, hyz⟩]⟩

/-- The closed lattice box $[a, b] = \{z \in \mathbb{Z}^d \mid a \le z \le b\}$. -/
def latticeBox {d : ℕ} (a b : Fin d → ℤ) : Set (Fin d → ℤ) := Set.Icc a b

lemma latticeBox_def {d : ℕ} (a b : Fin d → ℤ) : latticeBox a b = Set.Icc a b := rfl

@[simp, grind =]
lemma mem_latticeBox {d : ℕ} {a b z : Fin d → ℤ} :
    z ∈ latticeBox a b ↔ a ≤ z ∧ z ≤ b := Iff.rfl

end BasicVectorsAndCones

/-! ### Saturated, Solid, Bounded, and Good Sets -/

section GoodSets

/-- A set $C \subseteq \mathbb{Z}^d$ is *saturated* if every axis-parallel line meets $C$. -/
def IsSaturated {d : ℕ} (C : Set (Fin d → ℤ)) : Prop :=
  ∀ y (i : Fin d), ∃ k : ℤ, y + k • stdBasis i ∈ C

lemma isSaturated_def {d : ℕ} (C : Set (Fin d → ℤ)) :
    IsSaturated C ↔ ∀ y (i : Fin d), ∃ k : ℤ, y + k • stdBasis i ∈ C := Iff.rfl

lemma IsSaturated.mono {d : ℕ} {A B : Set (Fin d → ℤ)} (hA : IsSaturated A) (hAB : A ⊆ B) :
    IsSaturated B := fun y i ↦ let ⟨k, hk⟩ := hA y i; ⟨k, hAB hk⟩

lemma IsSaturated.neg {d : ℕ} {C : Set (Fin d → ℤ)} (hC : IsSaturated C) : IsSaturated (-C) := by
  intro y i
  obtain ⟨k, hk⟩ := hC (-y) i
  refine ⟨-k, ?_⟩
  rw [Set.mem_neg, neg_add, neg_zsmul, neg_neg]
  exact hk

/-- A set $C \subseteq \mathbb{Z}^d$ is *solid above* if $C_+ = C$. -/
def IsSolidAbove {d : ℕ} (C : Set (Fin d → ℤ)) : Prop := upperClosureZ C = C

lemma isSolidAbove_def {d : ℕ} (C : Set (Fin d → ℤ)) :
    IsSolidAbove C ↔ upperClosureZ C = C := Iff.rfl

lemma isSolidAbove_iff {d : ℕ} {C : Set (Fin d → ℤ)} :
    IsSolidAbove C ↔ ∀ z ∈ C, ∀ y, z ≤ y → y ∈ C :=
  ⟨fun h z hz _ hzy ↦ h ▸ ⟨z, hz, hzy⟩,
    fun h ↦ Set.Subset.antisymm (fun _ ⟨z, hz, hzy⟩ ↦ h z hz _ hzy) (subset_upperClosureZ C)⟩

lemma isSolidAbove_upperClosureZ {d : ℕ} (C : Set (Fin d → ℤ)) :
    IsSolidAbove (upperClosureZ C) := upperClosureZ_idem C

lemma IsSolidAbove.union {d : ℕ} {A B : Set (Fin d → ℤ)}
    (hA : IsSolidAbove A) (hB : IsSolidAbove B) : IsSolidAbove (A ∪ B) := by
  rw [isSolidAbove_def, upperClosureZ_union, hA, hB]

/-- A set $C \subseteq \mathbb{Z}^d$ is *solid below* if $C_- = C$. -/
def IsSolidBelow {d : ℕ} (C : Set (Fin d → ℤ)) : Prop := lowerClosureZ C = C

lemma isSolidBelow_def {d : ℕ} (C : Set (Fin d → ℤ)) :
    IsSolidBelow C ↔ lowerClosureZ C = C := Iff.rfl

lemma isSolidBelow_iff {d : ℕ} {C : Set (Fin d → ℤ)} :
    IsSolidBelow C ↔ ∀ z ∈ C, ∀ y, y ≤ z → y ∈ C :=
  ⟨fun h z hz _ hyz ↦ h ▸ ⟨z, hz, hyz⟩,
    fun h ↦ Set.Subset.antisymm (fun _ ⟨z, hz, hyz⟩ ↦ h z hz _ hyz) (subset_lowerClosureZ C)⟩

lemma isSolidBelow_lowerClosureZ {d : ℕ} (C : Set (Fin d → ℤ)) :
    IsSolidBelow (lowerClosureZ C) := lowerClosureZ_idem C

lemma IsSolidBelow.union {d : ℕ} {A B : Set (Fin d → ℤ)}
    (hA : IsSolidBelow A) (hB : IsSolidBelow B) : IsSolidBelow (A ∪ B) := by
  rw [isSolidBelow_def, lowerClosureZ_union, hA, hB]

lemma isSolidAbove_neg_iff {d : ℕ} {C : Set (Fin d → ℤ)} :
    IsSolidAbove (-C) ↔ IsSolidBelow C := by
  rw [isSolidAbove_iff, isSolidBelow_iff]
  exact ⟨fun h z hz y hyz ↦ by simpa using h (-z) (by simpa using hz) (-y) (neg_le_neg hyz),
    fun h z hz y hzy ↦ h (-z) (Set.mem_neg.mp hz) (-y) (neg_le_neg hzy)⟩

/-- A set $C \subseteq \mathbb{Z}^d$ is *$i$-bounded below* if $\{k \in \mathbb{Z} \mid
y + k e_i \in C\}$ is bounded below for every $y \in \mathbb{Z}^d$. -/
def IsCoordBddBelow {d : ℕ} (i : Fin d) (C : Set (Fin d → ℤ)) : Prop :=
  ∀ y, BddBelow {k : ℤ | y + k • stdBasis i ∈ C}

lemma isCoordBddBelow_def {d : ℕ} (i : Fin d) (C : Set (Fin d → ℤ)) :
    IsCoordBddBelow i C ↔ ∀ y, BddBelow {k : ℤ | y + k • stdBasis i ∈ C} := Iff.rfl

/-- A set $C \subseteq \mathbb{Z}^d$ is *bounded below* if it is $i$-bounded below for every $i$. -/
def IsBddBelowZ {d : ℕ} (C : Set (Fin d → ℤ)) : Prop := ∀ i, IsCoordBddBelow i C

lemma isBddBelowZ_def {d : ℕ} (C : Set (Fin d → ℤ)) :
    IsBddBelowZ C ↔ ∀ i, IsCoordBddBelow i C := Iff.rfl

lemma IsBddBelowZ.mono {d : ℕ} {A B : Set (Fin d → ℤ)} (hB : IsBddBelowZ B) (hAB : A ⊆ B) :
    IsBddBelowZ A := fun i y ↦ (hB i y).mono fun _ hk ↦ hAB hk

lemma IsBddBelowZ.union {d : ℕ} {A B : Set (Fin d → ℤ)}
    (hA : IsBddBelowZ A) (hB : IsBddBelowZ B) : IsBddBelowZ (A ∪ B) :=
  fun i y ↦ ((hA i y).union (hB i y)).mono fun _ hk ↦ hk

/-- A set $C \subseteq \mathbb{Z}^d$ is *$i$-bounded above* if $\{k \in \mathbb{Z} \mid
y + k e_i \in C\}$ is bounded above for every $y \in \mathbb{Z}^d$. -/
def IsCoordBddAbove {d : ℕ} (i : Fin d) (C : Set (Fin d → ℤ)) : Prop :=
  ∀ y, BddAbove {k : ℤ | y + k • stdBasis i ∈ C}

lemma isCoordBddAbove_def {d : ℕ} (i : Fin d) (C : Set (Fin d → ℤ)) :
    IsCoordBddAbove i C ↔ ∀ y, BddAbove {k : ℤ | y + k • stdBasis i ∈ C} := Iff.rfl

/-- A set $C \subseteq \mathbb{Z}^d$ is *bounded above* if it is $i$-bounded above for every $i$. -/
def IsBddAboveZ {d : ℕ} (C : Set (Fin d → ℤ)) : Prop := ∀ i, IsCoordBddAbove i C

lemma isBddAboveZ_def {d : ℕ} (C : Set (Fin d → ℤ)) :
    IsBddAboveZ C ↔ ∀ i, IsCoordBddAbove i C := Iff.rfl

lemma IsBddAboveZ.union {d : ℕ} {A B : Set (Fin d → ℤ)}
    (hA : IsBddAboveZ A) (hB : IsBddAboveZ B) : IsBddAboveZ (A ∪ B) :=
  fun i y ↦ ((hA i y).union (hB i y)).mono fun _ hk ↦ hk

lemma isBddBelowZ_neg_iff {d : ℕ} {C : Set (Fin d → ℤ)} :
    IsBddBelowZ (-C) ↔ IsBddAboveZ C := by
  constructor <;> intro h i y <;> obtain ⟨b, hb⟩ := h i (-y) <;> refine ⟨-b, fun k hk ↦ ?_⟩
  · have hmem : -k ∈ {m : ℤ | -y + m • stdBasis i ∈ -C} := by
      rw [Set.mem_ofPred_eq, Set.mem_neg, neg_add, neg_zsmul, neg_neg, neg_neg]; exact hk
    have := hb hmem; omega
  · have hmem : -k ∈ {m : ℤ | -y + m • stdBasis i ∈ C} := by
      rw [Set.mem_ofPred_eq]; rw [Set.mem_ofPred_eq, Set.mem_neg] at hk
      convert hk using 1; rw [neg_add, neg_zsmul]
    have := hb hmem; omega

/-- A subset $C \subseteq \mathbb{Z}^d$ is *good* if it is saturated, solid above, and bounded
below. -/
def IsGoodSet {d : ℕ} (C : Set (Fin d → ℤ)) : Prop :=
  IsSaturated C ∧ IsSolidAbove C ∧ IsBddBelowZ C

lemma isGoodSet_def {d : ℕ} (C : Set (Fin d → ℤ)) :
    IsGoodSet C ↔ IsSaturated C ∧ IsSolidAbove C ∧ IsBddBelowZ C := Iff.rfl

lemma IsGoodSet.isSaturated {d : ℕ} {C : Set (Fin d → ℤ)} (h : IsGoodSet C) :
    IsSaturated C := h.1

lemma IsGoodSet.isSolidAbove {d : ℕ} {C : Set (Fin d → ℤ)} (h : IsGoodSet C) :
    IsSolidAbove C := h.2.1

lemma IsGoodSet.isBddBelowZ {d : ℕ} {C : Set (Fin d → ℤ)} (h : IsGoodSet C) :
    IsBddBelowZ C := h.2.2

/-- The union of two good sets is good. -/
theorem IsGoodSet.union {d : ℕ} {G G' : Set (Fin d → ℤ)}
    (hG : IsGoodSet G) (hG' : IsGoodSet G') : IsGoodSet (G ∪ G') :=
  ⟨hG.1.mono Set.subset_union_left, hG.2.1.union hG'.2.1, hG.2.2.union hG'.2.2⟩

end GoodSets

/-! ### Terrace Map, Terrace Definition, and Characterization -/

section TerraceDefinition

/-- The least integer $k$ such that $y + k e_i \in C$ when $\{k \mid y + k e_i \in C\}$ is
nonempty and bounded below, and $0$ otherwise. -/
noncomputable def leastCoordIn {d : ℕ} (C : Set (Fin d → ℤ)) (y : Fin d → ℤ) (i : Fin d) : ℤ := by
  classical
  exact if h : (∃ k : ℤ, y + k • stdBasis i ∈ C) ∧ BddBelow {k : ℤ | y + k • stdBasis i ∈ C} then
    Classical.choose (Int.exists_least_of_bdd h.2 h.1)
  else 0

lemma leastCoordIn_spec {d : ℕ} {C : Set (Fin d → ℤ)} {y : Fin d → ℤ} {i : Fin d}
    (hne : ∃ k : ℤ, y + k • stdBasis i ∈ C)
    (hbdd : BddBelow {k : ℤ | y + k • stdBasis i ∈ C}) :
    y + leastCoordIn C y i • stdBasis i ∈ C ∧
      ∀ k : ℤ, y + k • stdBasis i ∈ C → leastCoordIn C y i ≤ k := by
  classical
  have h : (∃ k : ℤ, y + k • stdBasis i ∈ C) ∧ BddBelow {k : ℤ | y + k • stdBasis i ∈ C} :=
    ⟨hne, hbdd⟩
  have hEq : leastCoordIn C y i = Classical.choose (Int.exists_least_of_bdd h.2 h.1) := by
    unfold leastCoordIn
    split_ifs
    rfl
  rw [hEq]
  exact Classical.choose_spec (Int.exists_least_of_bdd h.2 h.1)

lemma leastCoordIn_mem {d : ℕ} {C : Set (Fin d → ℤ)} {y : Fin d → ℤ} {i : Fin d}
    (hne : ∃ k : ℤ, y + k • stdBasis i ∈ C)
    (hbdd : BddBelow {k : ℤ | y + k • stdBasis i ∈ C}) :
    y + leastCoordIn C y i • stdBasis i ∈ C := (leastCoordIn_spec hne hbdd).1

lemma leastCoordIn_le {d : ℕ} {C : Set (Fin d → ℤ)} {y : Fin d → ℤ} {i : Fin d}
    (hbdd : BddBelow {k : ℤ | y + k • stdBasis i ∈ C}) {k : ℤ}
    (hk : y + k • stdBasis i ∈ C) : leastCoordIn C y i ≤ k :=
  (leastCoordIn_spec ⟨k, hk⟩ hbdd).2 k hk

lemma leastCoordIn_eq_iff {d : ℕ} {C : Set (Fin d → ℤ)} {y : Fin d → ℤ} {i : Fin d}
    (hne : ∃ k : ℤ, y + k • stdBasis i ∈ C)
    (hbdd : BddBelow {k : ℤ | y + k • stdBasis i ∈ C}) {m : ℤ} :
    leastCoordIn C y i = m ↔
      (y + m • stdBasis i ∈ C ∧ ∀ k : ℤ, y + k • stdBasis i ∈ C → m ≤ k) :=
  ⟨fun h ↦ h ▸ leastCoordIn_spec hne hbdd,
    fun ⟨hm, hmin⟩ ↦ le_antisymm (leastCoordIn_le hbdd hm) (hmin _ (leastCoordIn_mem hne hbdd))⟩

/-- The terrace projection map $\gamma_C(y, i) = y + \mathrm{leastCoordIn}(C, y, i) e_i$. -/
noncomputable def terraceMap {d : ℕ} (C : Set (Fin d → ℤ)) (y : Fin d → ℤ) (i : Fin d) :
    Fin d → ℤ := y + leastCoordIn C y i • stdBasis i

lemma terraceMap_def {d : ℕ} (C : Set (Fin d → ℤ)) (y : Fin d → ℤ) (i : Fin d) :
    terraceMap C y i = y + leastCoordIn C y i • stdBasis i := rfl

/-- The terrace $\lambda_C = \{\gamma_C(y, i) \mid y \in \mathbb{Z}^d,\; i \in \mathrm{Fin}\,d\}$
associated with a set $C \subseteq \mathbb{Z}^d$. -/
def terraceOf {d : ℕ} (C : Set (Fin d → ℤ)) : Set (Fin d → ℤ) := {z | ∃ y i, terraceMap C y i = z}

lemma terraceOf_def {d : ℕ} (C : Set (Fin d → ℤ)) :
    terraceOf C = {z | ∃ y i, terraceMap C y i = z} := rfl

@[simp, grind =]
lemma mem_terraceOf {d : ℕ} {C : Set (Fin d → ℤ)} {z : Fin d → ℤ} :
    z ∈ terraceOf C ↔ ∃ y i, terraceMap C y i = z := Iff.rfl

/-- A set $\Lambda \subseteq \mathbb{Z}^d$ is a *terrace* if $\Lambda = \lambda_C$ for some good
set $C$. -/
def IsTerrace {d : ℕ} (Λ : Set (Fin d → ℤ)) : Prop := ∃ C, IsGoodSet C ∧ Λ = terraceOf C

lemma isTerrace_def {d : ℕ} (Λ : Set (Fin d → ℤ)) :
    IsTerrace Λ ↔ ∃ C, IsGoodSet C ∧ Λ = terraceOf C := Iff.rfl

lemma terraceMap_mem_of_isGoodSet {d : ℕ} {C : Set (Fin d → ℤ)} (hC : IsGoodSet C)
    (y : Fin d → ℤ) (i : Fin d) : terraceMap C y i ∈ C :=
  leastCoordIn_mem (hC.isSaturated y i) (hC.isBddBelowZ i y)

lemma terraceMap_sub_stdBasis_notMem {d : ℕ} {C : Set (Fin d → ℤ)} (hC : IsGoodSet C)
    (y : Fin d → ℤ) (i : Fin d) : terraceMap C y i - stdBasis i ∉ C := by
  intro hmem
  have hrew : terraceMap C y i - stdBasis i = y + (leastCoordIn C y i - 1) • stdBasis i := by
    rw [terraceMap_def, sub_zsmul, one_zsmul]; abel
  rw [hrew] at hmem
  have hle := leastCoordIn_le (hC.isBddBelowZ i y) hmem
  omega

lemma terraceOf_subset_of_isGoodSet {d : ℕ} {C : Set (Fin d → ℤ)} (hC : IsGoodSet C) :
    terraceOf C ⊆ C := fun _ ⟨y, i, hy⟩ ↦ hy ▸ terraceMap_mem_of_isGoodSet hC y i

lemma terraceMap_self_of_sub_notMem {d : ℕ} {C : Set (Fin d → ℤ)} (hC : IsGoodSet C)
    {z : Fin d → ℤ} (hz : z ∈ C) {i : Fin d} (hsub : z - stdBasis i ∉ C) :
    terraceMap C z i = z := by
  have hzero : leastCoordIn C z i = 0 := by
    refine le_antisymm (leastCoordIn_le (hC.isBddBelowZ i z) (by simpa using hz)) ?_
    by_contra! hlt
    have hmem := leastCoordIn_mem (hC.isSaturated z i) (hC.isBddBelowZ i z)
    have hle : z + leastCoordIn C z i • stdBasis i ≤ z - stdBasis i := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj]
    exact hsub (isSolidAbove_iff.mp hC.isSolidAbove _ hmem _ hle)
  rw [terraceMap_def, hzero, zero_zsmul, add_zero]

/-- Characterization of the terrace $\lambda_C$ of a good set $C$: $z \in \lambda_C$ if and only
if $z \in C$ and $z - e_i \notin C$ for some $i : \mathrm{Fin}\,d$. -/
theorem mem_terraceOf_iff_of_isGoodSet {d : ℕ} {C : Set (Fin d → ℤ)} (hC : IsGoodSet C)
    {z : Fin d → ℤ} :
    z ∈ terraceOf C ↔ z ∈ C ∧ ∃ i : Fin d, z - stdBasis i ∉ C :=
  ⟨fun ⟨y, i, hy⟩ ↦ hy ▸ ⟨terraceMap_mem_of_isGoodSet hC y i, i,
      terraceMap_sub_stdBasis_notMem hC y i⟩,
    fun ⟨hz, i, hsub⟩ ↦ ⟨z, i, terraceMap_self_of_sub_notMem hC hz hsub⟩⟩

end TerraceDefinition

/-! ### Structural Properties of Terraces (`lem:terrace` and `rem:terrace_neighbour`) -/

section TerraceProperties

/-- Part (i) of `lem:terrace`: every terrace is saturated. -/
theorem IsTerrace.isSaturated {d : ℕ} {Λ : Set (Fin d → ℤ)} (hΛ : IsTerrace Λ) :
    IsSaturated Λ := by
  rcases hΛ with ⟨C, _, rfl⟩
  exact fun y i ↦ ⟨leastCoordIn C y i, y, i, rfl⟩

/-- Part (i) of `lem:terrace`: every terrace is bounded below. -/
theorem IsTerrace.isBddBelowZ {d : ℕ} {Λ : Set (Fin d → ℤ)} (hΛ : IsTerrace Λ) :
    IsBddBelowZ Λ := by
  rcases hΛ with ⟨C, hC, rfl⟩
  exact hC.isBddBelowZ.mono (terraceOf_subset_of_isGoodSet hC)

/-- Part (i) of `lem:terrace`: for each $z \in \Lambda$ there is $i$ with $z - e_i \notin
\Lambda_+$. -/
theorem IsTerrace.exists_sub_stdBasis_notMem_upperClosureZ {d : ℕ} {Λ : Set (Fin d → ℤ)}
    (hΛ : IsTerrace Λ) {z : Fin d → ℤ} (hz : z ∈ Λ) :
    ∃ i : Fin d, z - stdBasis i ∉ upperClosureZ Λ := by
  rcases hΛ with ⟨C, hC, rfl⟩
  obtain ⟨_, i, hi⟩ := (mem_terraceOf_iff_of_isGoodSet hC).mp hz
  refine ⟨i, fun hmem ↦ hi ?_⟩
  have hsub : upperClosureZ (terraceOf C) ⊆ upperClosureZ C :=
    upperClosureZ_mono (terraceOf_subset_of_isGoodSet hC)
  rw [hC.isSolidAbove] at hsub
  exact hsub hmem

/-- Part (ii) of `lem:terrace`: in positive dimension $d > 0$, if $C$ is good and
$\Lambda = \lambda_C$, then $C = \Lambda_+$. -/
theorem IsTerrace.eq_upperClosureZ_of_eq_terraceOf {d : ℕ} [NeZero d] {C Λ : Set (Fin d → ℤ)}
    (hC : IsGoodSet C) (hΛ : Λ = terraceOf C) : C = upperClosureZ Λ := by
  subst hΛ
  refine Set.Subset.antisymm (fun z hz ↦ ?_) ?_
  · let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    have hle : leastCoordIn C z i₀ ≤ 0 :=
      leastCoordIn_le (hC.isBddBelowZ i₀ z) (by simpa using hz)
    refine ⟨terraceMap C z i₀, ⟨z, i₀, rfl⟩, fun j ↦ ?_⟩
    by_cases hj : j = i₀
    · subst hj; rw [terraceMap_def, add_smul_stdBasis_apply]; simp; omega
    · rw [terraceMap_def, add_smul_stdBasis_apply]; simp [hj]
  · have hsub : upperClosureZ (terraceOf C) ⊆ upperClosureZ C :=
      upperClosureZ_mono (terraceOf_subset_of_isGoodSet hC)
    rwa [hC.isSolidAbove] at hsub

/-- Part (ii) of `lem:terrace`: in positive dimension $d > 0$, $\Lambda_+$ is good. -/
theorem IsTerrace.isGoodSet_upperClosureZ {d : ℕ} [NeZero d] {Λ : Set (Fin d → ℤ)}
    (hΛ : IsTerrace Λ) : IsGoodSet (upperClosureZ Λ) := by
  rcases hΛ with ⟨C, hC, rfl⟩
  rwa [← IsTerrace.eq_upperClosureZ_of_eq_terraceOf hC rfl]

/-- Remark `rem:terrace_neighbour`: $x \in \Lambda$ if and only if $x \in \Lambda_+$ and
$x - e_i \notin \Lambda_+$ for some $i$. -/
theorem IsTerrace.mem_iff_mem_upperClosureZ_and_exists_sub_notMem {d : ℕ} [NeZero d]
    {Λ : Set (Fin d → ℤ)} (hΛ : IsTerrace Λ) {x : Fin d → ℤ} :
    x ∈ Λ ↔ x ∈ upperClosureZ Λ ∧ ∃ i : Fin d, x - stdBasis i ∉ upperClosureZ Λ := by
  rcases hΛ with ⟨C, hC, rfl⟩
  have hEq : C = upperClosureZ (terraceOf C) :=
    IsTerrace.eq_upperClosureZ_of_eq_terraceOf hC rfl
  rw [mem_terraceOf_iff_of_isGoodSet hC]
  exact ⟨fun ⟨hx, i, hi⟩ ↦ ⟨hEq ▸ hx, i, fun hm ↦ hi (hEq.symm ▸ hm)⟩,
    fun ⟨hx, i, hi⟩ ↦ ⟨hEq.symm ▸ hx, i, fun hm ↦ hi (hEq ▸ hm)⟩⟩

private lemma isBddAboveZ_of_isTerrace {d : ℕ} {Λ : Set (Fin d → ℤ)} (hΛ : IsTerrace Λ) :
    IsBddAboveZ Λ := by
  rcases hΛ with ⟨C, hC, rfl⟩
  intro i y
  choose f hf using fun j : Fin d ↦ hC.isSaturated (y - stdBasis j) i
  refine ⟨Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ f, fun k hk ↦ ?_⟩
  obtain ⟨_, j, hj⟩ := (mem_terraceOf_iff_of_isGoodSet hC).mp hk
  have hlt : k < f j := by
    by_contra! hge
    have hle : y - stdBasis j + f j • stdBasis i ≤ y + k • stdBasis i - stdBasis j := fun l ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
      by_cases hli : l = i <;> by_cases hlj : l = j <;> simp [hli, hlj] <;> omega
    exact hj (isSolidAbove_iff.mp hC.isSolidAbove _ (hf j) _ hle)
  exact le_trans (le_of_lt hlt) (Finset.le_sup' f (Finset.mem_univ j))

/-- Part (iii) of `lem:terrace`: $\Lambda \cap L$ is finite for every axis-parallel line $L$. -/
theorem IsTerrace.finite_inter_axisLine {d : ℕ} {Λ : Set (Fin d → ℤ)} (hΛ : IsTerrace Λ)
    (y : Fin d → ℤ) (i : Fin d) : {k : ℤ | y + k • stdBasis i ∈ Λ}.Finite := by
  obtain ⟨a, ha⟩ := hΛ.isBddBelowZ i y
  obtain ⟨b, hb⟩ := isBddAboveZ_of_isTerrace hΛ i y
  exact (Set.finite_Icc a b).subset fun _ hk ↦ ⟨ha hk, hb hk⟩

/-- Part (iv) of `lem:terrace`: $\Lambda_+ \cap \Lambda_- = \Lambda$. -/
theorem IsTerrace.upperClosureZ_inter_lowerClosureZ {d : ℕ} [NeZero d] {Λ : Set (Fin d → ℤ)}
    (hΛ : IsTerrace Λ) : upperClosureZ Λ ∩ lowerClosureZ Λ = Λ := by
  ext x
  refine ⟨fun ⟨hxpos, z, hz, hxz⟩ ↦ ?_,
    fun hx ↦ ⟨subset_upperClosureZ Λ hx, subset_lowerClosureZ Λ hx⟩⟩
  obtain ⟨j, hj⟩ := hΛ.exists_sub_stdBasis_notMem_upperClosureZ hz
  refine hΛ.mem_iff_mem_upperClosureZ_and_exists_sub_notMem.mpr ⟨hxpos, j, fun hm ↦ hj ?_⟩
  exact isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Λ) _ hm _ (sub_le_sub_right hxz _)

/-- Part (v)(a) of `lem:terrace`: $(\Lambda_+)^c$ is solid below. -/
theorem IsTerrace.isSolidBelow_compl_upperClosureZ {d : ℕ} {Λ : Set (Fin d → ℤ)} :
    IsSolidBelow (upperClosureZ Λ)ᶜ := by
  rw [isSolidBelow_iff]
  exact fun z hz y hyz hypos ↦ hz (isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Λ) y hypos z hyz)

/-- Part (v)(b) of `lem:terrace`: $-((\Lambda_+)^c \cup \Lambda)$ is good. -/
theorem IsTerrace.isGoodSet_neg_compl_union {d : ℕ} [NeZero d] {Λ : Set (Fin d → ℤ)}
    (hΛ : IsTerrace Λ) : IsGoodSet (-((upperClosureZ Λ)ᶜ ∪ Λ)) := by
  refine ⟨(hΛ.isSaturated.mono Set.subset_union_right).neg, ?_, ?_⟩
  · rw [isSolidAbove_neg_iff, isSolidBelow_iff]
    intro x hx y hyx
    rcases hx with hxc | hxΛ
    · exact Or.inl (isSolidBelow_iff.mp IsTerrace.isSolidBelow_compl_upperClosureZ x hxc y hyx)
    · by_cases hy : y ∈ upperClosureZ Λ
      · exact Or.inr (hΛ.upperClosureZ_inter_lowerClosureZ ▸ ⟨hy, ⟨x, hxΛ, hyx⟩⟩)
      · exact Or.inl hy
  · rw [isBddBelowZ_neg_iff]
    refine IsBddAboveZ.union (fun i y ↦ ?_) (isBddAboveZ_of_isTerrace hΛ)
    obtain ⟨k₀, hk₀⟩ := hΛ.isSaturated y i
    refine ⟨k₀, fun k hk ↦ ?_⟩
    by_contra! hgt
    exact hk ⟨y + k₀ • stdBasis i, hk₀, add_smul_stdBasis_le_of_le y i hgt.le⟩

/-- Part (vi) of `lem:terrace`: $\Lambda_+ \setminus \Lambda$ is solid above. -/
theorem IsTerrace.isSolidAbove_upperClosureZ_diff {d : ℕ} [NeZero d] {Λ : Set (Fin d → ℤ)}
    (hΛ : IsTerrace Λ) : IsSolidAbove (upperClosureZ Λ \ Λ) := by
  rw [isSolidAbove_iff]
  intro x ⟨hxpos, hxnot⟩ y hxy
  refine ⟨isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Λ) x hxpos y hxy, fun hyΛ ↦ hxnot ?_⟩
  obtain ⟨j, hj⟩ := hΛ.exists_sub_stdBasis_notMem_upperClosureZ hyΛ
  refine hΛ.mem_iff_mem_upperClosureZ_and_exists_sub_notMem.mpr ⟨hxpos, j, fun hm ↦ hj ?_⟩
  exact isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Λ) _ hm _ (sub_le_sub_right hxy _)

/-- Part (vii) of `lem:terrace`: a nearest-neighbor path from $\Lambda_+$ to $(\Lambda_+)^c$
exits $\Lambda_+$ from a vertex in $\Lambda$ via a step $-e_j$. -/
theorem IsTerrace.exists_exit_mem_terrace {d : ℕ} [NeZero d] {Λ : Set (Fin d → ℤ)}
    (hΛ : IsTerrace Λ) {n : ℕ} (z : Fin (n + 1) → (Fin d → ℤ))
    (hstep : ∀ k : Fin n, (intLatticeGraph d).Adj (z k.castSucc) (z k.succ))
    (hstart : z 0 ∈ upperClosureZ Λ) (hend : z ⟨n, Nat.lt_succ_self n⟩ ∈ (upperClosureZ Λ)ᶜ) :
    ∃ k : Fin n, (∀ m : Fin (n + 1), m.val ≤ k.val → z m ∈ upperClosureZ Λ) ∧
      z k.succ ∈ (upperClosureZ Λ)ᶜ ∧ z k.castSucc ∈ Λ ∧
      ∃ j : Fin d, z k.succ = z k.castSucc - stdBasis j := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : m < n + 1, z ⟨m, hm⟩ ∈ (upperClosureZ Λ)ᶜ :=
    ⟨n, Nat.lt_succ_self n, hend⟩
  let m₀ := Nat.find hex
  obtain ⟨hm₀_lt, hm₀_out⟩ := Nat.find_spec hex
  have hm₀_pos : 0 < m₀ := by
    by_contra h0
    have hzero : (⟨m₀, hm₀_lt⟩ : Fin (n + 1)) = 0 := by ext; simp; omega
    exact hm₀_out (hzero ▸ hstart)
  let k : Fin n := ⟨m₀ - 1, by omega⟩
  have hk_succ : k.succ = ⟨m₀, hm₀_lt⟩ := by ext; simp [k]; omega
  have hbefore : ∀ m : Fin (n + 1), m.val ≤ k.val → z m ∈ upperClosureZ Λ := by
    intro m hm; by_contra hout
    have hle : m₀ ≤ m.val := Nat.find_min' hex ⟨m.isLt, hout⟩
    simp only [k] at hm; omega
  have hk_in : z k.castSucc ∈ upperClosureZ Λ := hbefore k.castSucc (by simp)
  obtain ⟨j, hplus | hminus⟩ := intLatticeGraph_adj_iff_exists_stdBasis.mp (hstep k)
  · exfalso; rw [hk_succ] at hplus
    exact hm₀_out (hplus ▸ isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Λ) _ hk_in _
      (le_add_stdBasis _ j))
  · have hsub_out : z k.castSucc - stdBasis j ∉ upperClosureZ Λ := by
      rw [← hminus, hk_succ]; exact hm₀_out
    exact ⟨k, hbefore, hk_succ ▸ hm₀_out,
      hΛ.mem_iff_mem_upperClosureZ_and_exists_sub_notMem.mpr ⟨hk_in, j, hsub_out⟩, j, hminus⟩

/-- Part (viii) of `lem:terrace`: $\Lambda_+ \cap x_-$ is finite for every $x \in \mathbb{Z}^d$. -/
theorem IsTerrace.finite_upperClosureZ_inter_lowerCone {d : ℕ} [NeZero d] {Λ : Set (Fin d → ℤ)}
    (hΛ : IsTerrace Λ) (x : Fin d → ℤ) : (upperClosureZ Λ ∩ lowerCone x).Finite := by
  have hgood := hΛ.isGoodSet_upperClosureZ
  have hlb : ∀ i : Fin d, ∃ b : ℤ, ∀ y ∈ upperClosureZ Λ ∩ lowerCone x, b ≤ y i := by
    intro i
    obtain ⟨b, hb⟩ := hgood.isBddBelowZ i x
    refine ⟨x i + b, fun y ⟨hypos, hyx⟩ ↦ ?_⟩
    have hle : y ≤ x + (y i - x i) • stdBasis i := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, hyx j]
    have := hb (isSolidAbove_iff.mp hgood.isSolidAbove y hypos _ hle)
    omega
  choose b hb using hlb
  have hbox_fin : (Set.Icc b x).Finite := by
    have hsub : Set.Icc b x ⊆ ↑(Fintype.piFinset fun i : Fin d ↦ Finset.Icc (b i) (x i)) := by
      intro y ⟨hby, hyx⟩
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
      exact fun i ↦ ⟨hby i, hyx i⟩
    exact (Finset.finite_toSet _).subset hsub
  exact hbox_fin.subset fun y hy ↦ ⟨fun i ↦ hb i y hy, hy.2⟩

/-- Part (ix) of `lem:terrace`: if $x \in \Lambda_+$ and $y \in \Lambda$, then
$[x, y] \subseteq \Lambda$. -/
theorem IsTerrace.Icc_subset_of_mem_upperClosureZ_of_mem {d : ℕ} [NeZero d] {Λ : Set (Fin d → ℤ)}
    (hΛ : IsTerrace Λ) {x y : Fin d → ℤ} (hx : x ∈ upperClosureZ Λ) (hy : y ∈ Λ) :
    Set.Icc x y ⊆ Λ := by
  intro z ⟨hxz, hzy⟩
  have hzpos : z ∈ upperClosureZ Λ :=
    isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Λ) x hx z hxz
  by_contra hznot
  exact (isSolidAbove_iff.mp hΛ.isSolidAbove_upperClosureZ_diff z ⟨hzpos, hznot⟩ y hzy).2 hy

end TerraceProperties

/-! ### Decreasing Sequences of Terraces (`lem:decreasing_terraces`) -/

section DecreasingTerraces

private lemma nonempty_iInter_of_antitone_finite {α : Type*} {F : ℕ → Set α}
    (hanti : Antitone F) (hfin : (F 0).Finite) (hne : ∀ s, (F s).Nonempty) :
    (⋂ s, F s).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hchoose : ∀ x : F 0, ∃ s : ℕ, x.1 ∉ F s := fun x ↦ by
    by_contra! hall
    have hx : x.1 ∈ ⋂ s, F s := Set.mem_iInter.mpr hall
    rw [hempty] at hx; exact hx
  choose g hg using hchoose
  let : Fintype (F 0) := hfin.fintype
  let N : ℕ := Finset.univ.sup g
  obtain ⟨x, hx⟩ := hne N
  have hx0 : x ∈ F 0 := hanti (Nat.zero_le N) hx
  exact hg ⟨x, hx0⟩ (hanti (Finset.le_sup (Finset.mem_univ (⟨x, hx0⟩ : F 0))) hx)

/-- First part of `lem:decreasing_terraces`: for a decreasing sequence of terraces
$\Lambda^{(s)}$ in positive dimension $d > 0$, $G = \bigcap_s \Lambda^{(s)}_+$ is good. -/
theorem isGoodSet_iInter_upperClosureZ_of_antitone {d : ℕ} [NeZero d]
    {Λ : ℕ → Set (Fin d → ℤ)} (hT : ∀ s, IsTerrace (Λ s)) (hanti : Antitone Λ) :
    IsGoodSet (⋂ s, upperClosureZ (Λ s)) := by
  refine ⟨?_, ?_, (hT 0).isGoodSet_upperClosureZ.isBddBelowZ.mono (Set.iInter_subset _ 0)⟩
  · intro y i
    obtain ⟨k, hk⟩ := nonempty_iInter_of_antitone_finite
      (F := fun s ↦ {k : ℤ | y + k • stdBasis i ∈ Λ s})
      (fun s t hst _ h ↦ hanti hst h) ((hT 0).finite_inter_axisLine y i)
      (fun s ↦ (hT s).isSaturated y i)
    exact ⟨k, Set.mem_iInter.mpr fun s ↦ subset_upperClosureZ (Λ s) (Set.mem_iInter.mp hk s)⟩
  · rw [isSolidAbove_iff]
    intro z hz y hzy
    exact Set.mem_iInter.mpr fun s ↦
      isSolidAbove_iff.mp (isSolidAbove_upperClosureZ (Λ s)) z (Set.mem_iInter.mp hz s) y hzy

/-- Second part of `lem:decreasing_terraces`: $\bigcap_s \Lambda^{(s)} = \lambda_G$ where
$G = \bigcap_s \Lambda^{(s)}_+$. -/
theorem iInter_eq_terraceOf_of_antitone {d : ℕ} [NeZero d]
    {Λ : ℕ → Set (Fin d → ℤ)} (hT : ∀ s, IsTerrace (Λ s)) (hanti : Antitone Λ) :
    (⋂ s, Λ s) = terraceOf (⋂ s, upperClosureZ (Λ s)) := by
  have hG := isGoodSet_iInter_upperClosureZ_of_antitone hT hanti
  have hantiPos : Antitone (fun s ↦ upperClosureZ (Λ s)) :=
    fun _ _ hst ↦ upperClosureZ_mono (hanti hst)
  ext x
  rw [mem_terraceOf_iff_of_isGoodSet hG]
  constructor
  · intro hx; rw [Set.mem_iInter] at hx
    obtain ⟨i, hi⟩ := (hT 0).exists_sub_stdBasis_notMem_upperClosureZ (hx 0)
    exact ⟨Set.mem_iInter.mpr fun s ↦ subset_upperClosureZ (Λ s) (hx s),
      i, fun hm ↦ hi (Set.mem_iInter.mp hm 0)⟩
  · rintro ⟨hxG, i, hsub⟩
    rw [Set.mem_iInter] at hxG hsub; push Not at hsub
    obtain ⟨s₀, hs₀⟩ := hsub
    refine Set.mem_iInter.mpr fun s ↦ ?_
    let t := max s s₀
    have hxt : x ∈ Λ t := (hT t).mem_iff_mem_upperClosureZ_and_exists_sub_notMem.mpr
      ⟨hxG t, i, fun hm ↦ hs₀ (hantiPos (le_max_right s s₀) hm)⟩
    exact hanti (le_max_left s s₀) hxt

/-- Corollary of `lem:decreasing_terraces`: the intersection of a decreasing sequence of terraces
in positive dimension $d > 0$ is a terrace. -/
theorem isTerrace_iInter_of_antitone {d : ℕ} [NeZero d]
    {Λ : ℕ → Set (Fin d → ℤ)} (hT : ∀ s, IsTerrace (Λ s)) (hanti : Antitone Λ) :
    IsTerrace (⋂ s, Λ s) :=
  ⟨⋂ s, upperClosureZ (Λ s), isGoodSet_iInter_upperClosureZ_of_antitone hT hanti,
    iInter_eq_terraceOf_of_antitone hT hanti⟩

end DecreasingTerraces

/-! ### Terrace Interior, Irreducibility, and Negation (`lem:minus_terrace`) -/

section IrreducibleTerraces

/-- The interior $H_\Lambda = \{x \in \Lambda \mid \forall i,\; x + e_i \in \Lambda\}$ of a
terrace $\Lambda$. -/
def terraceInterior {d : ℕ} (Λ : Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {x ∈ Λ | ∀ i : Fin d, x + stdBasis i ∈ Λ}

lemma terraceInterior_def {d : ℕ} (Λ : Set (Fin d → ℤ)) :
    terraceInterior Λ = {x ∈ Λ | ∀ i : Fin d, x + stdBasis i ∈ Λ} := rfl

@[simp, grind =]
lemma mem_terraceInterior {d : ℕ} {Λ : Set (Fin d → ℤ)} {x : Fin d → ℤ} :
    x ∈ terraceInterior Λ ↔ x ∈ Λ ∧ ∀ i : Fin d, x + stdBasis i ∈ Λ := Iff.rfl

/-- A terrace $\Lambda$ is *irreducible* if its interior $H_\Lambda$ is empty. -/
def IsIrreducibleTerrace {d : ℕ} (Λ : Set (Fin d → ℤ)) : Prop :=
  IsTerrace Λ ∧ terraceInterior Λ = ∅

lemma isIrreducibleTerrace_def {d : ℕ} (Λ : Set (Fin d → ℤ)) :
    IsIrreducibleTerrace Λ ↔ IsTerrace Λ ∧ terraceInterior Λ = ∅ := Iff.rfl

/-- Lemma `lem:minus_terrace`: for a terrace $\Lambda$ in positive dimension $d > 0$, $-\Lambda$
is a terrace if and only if $H_\Lambda = \varnothing$. -/
theorem IsTerrace.neg_iff_terraceInterior_eq_empty {d : ℕ} [NeZero d] {Λ : Set (Fin d → ℤ)}
    (hΛ : IsTerrace Λ) : IsTerrace (-Λ) ↔ terraceInterior Λ = ∅ := by
  constructor
  · intro hneg
    by_contra hne
    obtain ⟨x, hxΛ, hxall⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨i, hi⟩ := hneg.exists_sub_stdBasis_notMem_upperClosureZ (show -x ∈ -Λ by simpa)
    have hsub : -x - stdBasis i ∈ -Λ := by
      rw [Set.mem_neg]; convert hxall i using 1; abel
    exact hi (subset_upperClosureZ (-Λ) hsub)
  · intro hempty
    have hK := hΛ.isGoodSet_neg_compl_union
    refine ⟨-((upperClosureZ Λ)ᶜ ∪ Λ), hK, ?_⟩
    ext u
    rw [mem_terraceOf_iff_of_isGoodSet hK]
    constructor
    · intro hu
      have hv : -u ∈ Λ := Set.mem_neg.mp hu
      have hnotint : -u ∉ terraceInterior Λ := by rw [hempty]; simp
      simp only [mem_terraceInterior, not_and, not_forall] at hnotint
      obtain ⟨i, hi⟩ := hnotint hv
      refine ⟨Or.inr hv, i, fun hm ↦ ?_⟩
      rw [Set.mem_neg, show -(u - stdBasis i) = -u + stdBasis i by abel] at hm
      rcases hm with hout | hin
      · exact hout (isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Λ) (-u)
          (subset_upperClosureZ Λ hv) (-u + stdBasis i) (le_add_stdBasis _ i))
      · exact hi hin
    · rintro ⟨huK, i, hsub⟩
      rw [Set.mem_neg] at huK hsub ⊢
      rw [show -(u - stdBasis i) = -u + stdBasis i by abel] at hsub
      have hpos : -u + stdBasis i ∈ upperClosureZ Λ := by
        by_contra hout; exact hsub (Or.inl hout)
      have hvpos : -u ∈ upperClosureZ Λ := by
        by_contra hvout
        exact hsub (Or.inr (hΛ.mem_iff_mem_upperClosureZ_and_exists_sub_notMem.mpr
          ⟨hpos, i, by simpa using hvout⟩))
      exact huK.resolve_left (not_not.mpr hvpos)

end IrreducibleTerraces

/-! ### Monotone Paths on Terraces (`standardpath`) and Connectivity (`lem:connected`) -/

section TerracePaths

/-- Single step predicate for `standardpath`: $w - z$ is $e_i$, $-e_k$, or $e_i - e_k$ with
$i \ne k$. -/
def IsTerraceStep {d : ℕ} (z w : Fin d → ℤ) : Prop :=
  (∃ i : Fin d, w - z = stdBasis i) ∨
    (∃ k : Fin d, w - z = -stdBasis k) ∨
    (∃ i k : Fin d, i ≠ k ∧ w - z = stdBasis i - stdBasis k)

lemma isTerraceStep_def {d : ℕ} (z w : Fin d → ℤ) :
    IsTerraceStep z w ↔
      (∃ i : Fin d, w - z = stdBasis i) ∨
        (∃ k : Fin d, w - z = -stdBasis k) ∨
        (∃ i k : Fin d, i ≠ k ∧ w - z = stdBasis i - stdBasis k) := Iff.rfl

private lemma intL1Dist_step_of_lt {d : ℕ} {x y : Fin d → ℤ} {i : Fin d}
    (s : ℤ) (hs : (s = 1 ∧ x i < y i) ∨ (s = -1 ∧ y i < x i)) :
    intL1Dist (x + s • stdBasis i) y + 1 = intL1Dist x y := by
  have hcast : ((intL1Dist (x + s • stdBasis i) y + 1 : ℕ) : ℤ) = (intL1Dist x y : ℤ) := by
    push_cast
    rw [natCast_intL1Dist, natCast_intL1Dist,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ |(x + s • stdBasis i) j - y j|)
        (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ |x j - y j|) (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, |(x + s • stdBasis i) j - y j| =
        ∑ j ∈ Finset.univ.erase i, |x j - y j| :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [add_smul_stdBasis_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)]
    rw [hrest, add_smul_stdBasis_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rcases hs with ⟨rfl, hlt⟩ | ⟨rfl, hgt⟩
    · rw [abs_of_nonpos (by omega), abs_of_neg (by omega)]; omega
    · rw [abs_of_nonneg (by omega), abs_of_pos (by omega)]; omega
  exact Int.ofNat.inj hcast

private lemma intL1Dist_add_stdBasis_of_lt {d : ℕ} {x y : Fin d → ℤ} {i : Fin d} (h : x i < y i) :
    intL1Dist (x + stdBasis i) y + 1 = intL1Dist x y := by
  simpa using intL1Dist_step_of_lt 1 (Or.inl ⟨rfl, h⟩)

private lemma intL1Dist_sub_stdBasis_of_gt {d : ℕ} {x y : Fin d → ℤ} {k : Fin d} (h : y k < x k) :
    intL1Dist (x - stdBasis k) y + 1 = intL1Dist x y := by
  simpa [sub_eq_add_neg] using intL1Dist_step_of_lt (-1) (Or.inr ⟨rfl, h⟩)

private lemma intL1Dist_add_of_between {d : ℕ} {a b c : Fin d → ℤ}
    (h : ∀ j : Fin d, (a j ≤ b j ∧ b j ≤ c j) ∨ (c j ≤ b j ∧ b j ≤ a j)) :
    intL1Dist a b + intL1Dist b c = intL1Dist a c := by
  have hcast : ((intL1Dist a b + intL1Dist b c : ℕ) : ℤ) = (intL1Dist a c : ℤ) := by
    push_cast
    rw [natCast_intL1Dist, natCast_intL1Dist, natCast_intL1Dist, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases h j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega), abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega
  exact Int.ofNat.inj hcast

private lemma intL1Dist_pos_of_ne {d : ℕ} {x y : Fin d → ℤ} (h : x ≠ y) : 0 < intL1Dist x y :=
  Nat.pos_of_ne_zero fun h0 ↦ h (intL1Dist_eq_zero_iff.mp h0)

private lemma exists_monotone_step_of_isTerrace {d : ℕ} [NeZero d] {Λ : Set (Fin d → ℤ)}
    (hΛ : IsTerrace Λ) {x y : Fin d → ℤ} (hx : x ∈ Λ) (hy : y ∈ Λ) (hne : x ≠ y) :
    ∃ x' ∈ Λ, IsTerraceStep x x' ∧
      (∀ j : Fin d, (x j ≤ x' j ∧ x' j ≤ y j) ∨ (y j ≤ x' j ∧ x' j ≤ x j)) ∧
      intL1Dist x' y < intL1Dist x y ∧ 0 < intL1Dist x x' := by
  have hbet_add : ∀ {i : Fin d}, x i < y i → ∀ j,
      (x j ≤ (x + stdBasis i) j ∧ (x + stdBasis i) j ≤ y j) ∨
        (y j ≤ (x + stdBasis i) j ∧ (x + stdBasis i) j ≤ x j) := fun {i} hi j ↦ by
    by_cases hj : j = i
    · subst hj; left; simp; omega
    · by_cases hxy : x j ≤ y j
      · left; simp [hj, hxy]
      · right; simp [hj]; omega
  have hbet_sub : ∀ {k : Fin d}, y k < x k → ∀ j,
      (x j ≤ (x - stdBasis k) j ∧ (x - stdBasis k) j ≤ y j) ∨
        (y j ≤ (x - stdBasis k) j ∧ (x - stdBasis k) j ≤ x j) := fun {k} hk j ↦ by
    by_cases hj : j = k
    · subst hj; right; simp; omega
    · by_cases hxy : x j ≤ y j
      · left; simp [hj, hxy]
      · right; simp [hj]; omega
  have hne_add : ∀ i : Fin d, x ≠ x + stdBasis i :=
    fun i heq ↦ by have := congr_fun heq i; simp at this
  have hne_sub : ∀ k : Fin d, x ≠ x - stdBasis k :=
    fun k heq ↦ by have := congr_fun heq k; simp at this; omega
  by_cases hlt : ∃ i : Fin d, x i < y i
  · by_cases hgt : ∃ k : Fin d, y k < x k
    · obtain ⟨i, hi⟩ := hlt
      obtain ⟨k, hk⟩ := hgt
      have hik : i ≠ k := fun h ↦ by subst h; omega
      by_cases h1 : x - stdBasis k ∈ upperClosureZ Λ
      · exact ⟨x - stdBasis k,
          hΛ.Icc_subset_of_mem_upperClosureZ_of_mem h1 hx ⟨le_rfl, sub_stdBasis_le x k⟩,
          Or.inr (Or.inl ⟨k, by simp⟩), hbet_sub hk,
          by have := intL1Dist_sub_stdBasis_of_gt hk; omega, intL1Dist_pos_of_ne (hne_sub k)⟩
      · by_cases h2 : x + stdBasis i - stdBasis k ∈ upperClosureZ Λ
        · have hx' : x + stdBasis i - stdBasis k ∈ Λ :=
            hΛ.mem_iff_mem_upperClosureZ_and_exists_sub_notMem.mpr
              ⟨h2, i, by convert h1 using 1; abel_nf⟩
          have hdist : intL1Dist (x + stdBasis i - stdBasis k) y + 2 = intL1Dist x y := by
            have hd1 := intL1Dist_add_stdBasis_of_lt hi
            have hk' : y k < (x + stdBasis i) k := by
              rw [add_stdBasis_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hik]; exact hk
            have hd2 := intL1Dist_sub_stdBasis_of_gt hk'
            omega
          refine ⟨x + stdBasis i - stdBasis k, hx', Or.inr (Or.inr ⟨i, k, hik, by abel⟩),
            fun j ↦ ?_, by omega, intL1Dist_pos_of_ne fun heq ↦ by
              have := congr_fun heq i
              simp only [Pi.sub_apply, add_stdBasis_apply, stdBasis_apply, ↓reduceIte, hik,
                sub_zero] at this; omega⟩
          by_cases hji : j = i
          · subst hji; left
            simp only [Pi.sub_apply, add_stdBasis_apply, stdBasis_apply, ↓reduceIte, hik, sub_zero]
            omega
          · by_cases hjk : j = k
            · subst hjk; right
              simp only [Pi.sub_apply, add_stdBasis_apply, stdBasis_apply, ↓reduceIte, hik.symm]
              omega
            · by_cases hxy : x j ≤ y j
              · left; simp [hji, hjk, hxy]
              · right; simp [hji, hjk]; omega
        · have hpos : x + stdBasis i ∈ upperClosureZ Λ :=
            isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Λ) x (subset_upperClosureZ Λ hx)
              _ (le_add_stdBasis x i)
          exact ⟨x + stdBasis i,
            hΛ.mem_iff_mem_upperClosureZ_and_exists_sub_notMem.mpr ⟨hpos, k, h2⟩,
            Or.inl ⟨i, by simp⟩, hbet_add hi,
            by have := intL1Dist_add_stdBasis_of_lt hi; omega, intL1Dist_pos_of_ne (hne_add i)⟩
    · push Not at hgt
      obtain ⟨i, hi⟩ := hlt
      have hpos : x + stdBasis i ∈ upperClosureZ Λ :=
        isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Λ) x (subset_upperClosureZ Λ hx)
          _ (le_add_stdBasis x i)
      have hle_y : x + stdBasis i ≤ y := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj, hgt j]
      exact ⟨x + stdBasis i,
        hΛ.Icc_subset_of_mem_upperClosureZ_of_mem hpos hy ⟨le_rfl, hle_y⟩,
        Or.inl ⟨i, by simp⟩, hbet_add hi,
        by have := intL1Dist_add_stdBasis_of_lt hi; omega, intL1Dist_pos_of_ne (hne_add i)⟩
  · push Not at hlt
    have hgt : ∃ k : Fin d, y k < x k := by
      by_contra! hle; exact hne (funext fun j ↦ le_antisymm (hle j) (hlt j))
    obtain ⟨k, hk⟩ := hgt
    have hy_le : y ≤ x - stdBasis k := fun j ↦ by
      by_cases hj : j = k
      · subst hj; simp; omega
      · simp [hj, hlt j]
    have hpos : x - stdBasis k ∈ upperClosureZ Λ :=
      isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Λ) y (subset_upperClosureZ Λ hy) _ hy_le
    exact ⟨x - stdBasis k,
      hΛ.Icc_subset_of_mem_upperClosureZ_of_mem hpos hx ⟨le_rfl, sub_stdBasis_le x k⟩,
      Or.inr (Or.inl ⟨k, by simp⟩), hbet_sub hk,
      by have := intL1Dist_sub_stdBasis_of_gt hk; omega, intL1Dist_pos_of_ne (hne_sub k)⟩

/-- Lemma `standardpath`: between any two points $x, y$ of a terrace $\Lambda$ in positive
dimension $d > 0$, there exists a finite path $z_0, \dots, z_n$ in $\Lambda$ from $x$ to $y$
whose $\ell_1$ distance from $x$ is strictly increasing, whose $\ell_1$ distance to $y$ is
strictly decreasing, whose steps satisfy `IsTerraceStep`, whose coordinates are monotone in the
step index, and which stays inside $[x \sqcap y, x \sqcup y]$. -/
theorem IsTerrace.exists_monotone_path {d : ℕ} [NeZero d] {Λ : Set (Fin d → ℤ)}
    (hΛ : IsTerrace Λ) {x y : Fin d → ℤ} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    ∃ (n : ℕ) (z : Fin (n + 1) → (Fin d → ℤ)),
      (∀ k, z k ∈ Λ) ∧ z 0 = x ∧ z ⟨n, Nat.lt_succ_self n⟩ = y ∧
      StrictMono (fun k ↦ intL1Dist x (z k)) ∧
      StrictAnti (fun k ↦ intL1Dist (z k) y) ∧
      (∀ k : Fin n, IsTerraceStep (z k.castSucc) (z k.succ)) ∧
      (∀ i : Fin d, Monotone (fun k ↦ z k i) ∨ Antitone (fun k ↦ z k i)) ∧
      (∀ k, z k ∈ Set.Icc (x ⊓ y) (x ⊔ y)) := by
  suffices hstrong : ∀ m : ℕ, ∀ x ∈ Λ, intL1Dist x y ≤ m →
      ∃ (n : ℕ) (z : Fin (n + 1) → (Fin d → ℤ)),
        (∀ k, z k ∈ Λ) ∧ z 0 = x ∧ z ⟨n, Nat.lt_succ_self n⟩ = y ∧
        StrictMono (fun k ↦ intL1Dist x (z k)) ∧
        StrictAnti (fun k ↦ intL1Dist (z k) y) ∧
        (∀ k : Fin n, IsTerraceStep (z k.castSucc) (z k.succ)) ∧
        (∀ k : Fin n, ∀ i : Fin d,
          (x i ≤ y i → z k.castSucc i ≤ z k.succ i) ∧
          (y i ≤ x i → z k.succ i ≤ z k.castSucc i)) ∧
        (∀ k, z k ∈ Set.Icc (x ⊓ y) (x ⊔ y)) by
    obtain ⟨n, z, hmem, h0, hn, hinc, hdec, hstep, hcoord, hbox⟩ :=
      hstrong (intL1Dist x y) x hx le_rfl
    refine ⟨n, z, hmem, h0, hn, hinc, hdec, hstep, fun i ↦ ?_, hbox⟩
    rcases le_total (x i) (y i) with hxy | hyx
    · exact Or.inl (Fin.monotone_iff_le_succ.mpr fun k ↦ (hcoord k i).1 hxy)
    · exact Or.inr (Fin.antitone_iff_succ_le.mpr fun k ↦ (hcoord k i).2 hyx)
  intro m
  induction m with
  | zero =>
    intro x hx hdist
    have hxy : x = y := intL1Dist_eq_zero_iff.mp (Nat.le_zero.mp hdist); subst hxy
    exact ⟨0, fun _ ↦ x, fun _ ↦ hx, rfl, rfl, fun _ _ h ↦ absurd h (by omega),
      fun _ _ h ↦ absurd h (by omega), fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun _ ↦ by simp⟩
  | succ m ih =>
    intro x hx hdist
    by_cases hxy : x = y
    · subst hxy
      exact ⟨0, fun _ ↦ x, fun _ ↦ hx, rfl, rfl, fun _ _ h ↦ absurd h (by omega),
        fun _ _ h ↦ absurd h (by omega), fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun _ ↦ by simp⟩
    · obtain ⟨x', hx', hstep0, hbet, hlt, hpos0⟩ :=
        exists_monotone_step_of_isTerrace hΛ hx hy hxy
      obtain ⟨n, w, hwmem, hw0, hwn, hwinc, hwdec, hwstep, hwcoord, hwbox⟩ :=
        ih x' hx' (by omega)
      let z : Fin (n + 2) → (Fin d → ℤ) := Fin.cons x w
      have hzn : z ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = y :=
        (Fin.cons_succ (α := fun _ ↦ Fin d → ℤ) x w ⟨n, Nat.lt_succ_self n⟩).trans hwn
      have hbox_z : ∀ k : Fin (n + 2), z k ∈ Set.Icc (x ⊓ y) (x ⊔ y) := fun k ↦
        Fin.cases ⟨inf_le_left, le_sup_left⟩ (fun k' ↦ by
          obtain ⟨hlo, hhi⟩ := hwbox k'
          refine ⟨fun i ↦ le_trans ?_ (hlo i), fun i ↦ le_trans (hhi i) ?_⟩
          · simp only [Pi.inf_apply, le_inf_iff]
            rcases hbet i with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact ⟨inf_le_of_left_le h1, inf_le_right⟩
            · exact ⟨inf_le_of_right_le h1, inf_le_right⟩
          · simp only [Pi.sup_apply, sup_le_iff]
            rcases hbet i with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact ⟨le_sup_of_le_right h2, le_sup_right⟩
            · exact ⟨le_sup_of_le_left h2, le_sup_right⟩) k
      have hdist_add : ∀ k' : Fin (n + 1),
          intL1Dist x (w k') = intL1Dist x x' + intL1Dist x' (w k') := fun k' ↦
        (intL1Dist_add_of_between fun i ↦ by
          obtain ⟨hlo, hhi⟩ := hwbox k'
          rcases hbet i with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; refine ⟨h1, ?_⟩
            have := hlo i; rwa [Pi.inf_apply, inf_eq_left.mpr h2] at this
          · right; refine ⟨?_, h2⟩
            have := hhi i; rwa [Pi.sup_apply, sup_eq_left.mpr h1] at this).symm
      refine ⟨n + 1, z, fun k ↦ Fin.cases hx hwmem k, rfl, hzn, ?_, ?_, ?_, ?_, hbox_z⟩
      · refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ Fin.cases ?_ (fun k' ↦ ?_) k
        · change intL1Dist x x < intL1Dist x (w 0)
          rw [hw0, intL1Dist_self]; exact hpos0
        · change intL1Dist x (w k'.castSucc) < intL1Dist x (w k'.succ)
          rw [hdist_add, hdist_add]
          exact Nat.add_lt_add_left (hwinc (Fin.castSucc_lt_succ (i := k'))) _
      · refine Fin.strictAnti_iff_succ_lt.mpr fun k ↦ Fin.cases ?_ (fun k' ↦ ?_) k
        · change intL1Dist (w 0) y < intL1Dist x y; rw [hw0]; exact hlt
        · change intL1Dist (w k'.succ) y < intL1Dist (w k'.castSucc) y
          exact hwdec (Fin.castSucc_lt_succ (i := k'))
      · intro k
        refine Fin.cases ?_ (fun k' ↦ by simpa [z] using hwstep k') k
        change IsTerraceStep x (w 0); rw [hw0]; exact hstep0
      · intro k i
        refine Fin.cases ?_ (fun k' ↦ ?_) k
        · change (x i ≤ y i → x i ≤ w 0 i) ∧ (y i ≤ x i → w 0 i ≤ x i)
          rw [hw0]
          rcases hbet i with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨fun _ ↦ h1, fun hyx ↦ by omega⟩
          · exact ⟨fun hxy ↦ by omega, fun _ ↦ h2⟩
        · change (x i ≤ y i → w k'.castSucc i ≤ w k'.succ i) ∧
            (y i ≤ x i → w k'.succ i ≤ w k'.castSucc i)
          rcases hbet i with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨fun _ ↦ (hwcoord k' i).1 h2, fun hyx ↦ (hwcoord k' i).2 (by omega)⟩
          · exact ⟨fun hxy ↦ (hwcoord k' i).1 (by omega), fun _ ↦ (hwcoord k' i).2 h1⟩

private lemma exists_decreasing_nn_path {d : ℕ} {x y : Fin d → ℤ} (hyx : y ≤ x) :
    ∃ (n : ℕ) (z : Fin (n + 1) → (Fin d → ℤ)),
      z 0 = x ∧ z ⟨n, Nat.lt_succ_self n⟩ = y ∧
      (∀ k : Fin n, (intLatticeGraph d).Adj (z k.castSucc) (z k.succ)) ∧
      (∀ k, z k ∈ Set.Icc y x) := by
  suffices hstrong : ∀ m : ℕ, ∀ x, y ≤ x → intL1Dist x y ≤ m →
      ∃ (n : ℕ) (z : Fin (n + 1) → (Fin d → ℤ)),
        z 0 = x ∧ z ⟨n, Nat.lt_succ_self n⟩ = y ∧
        (∀ k : Fin n, (intLatticeGraph d).Adj (z k.castSucc) (z k.succ)) ∧
        (∀ k, z k ∈ Set.Icc y x) by
    exact hstrong (intL1Dist x y) x hyx le_rfl
  intro m
  induction m with
  | zero =>
    intro x _ hdist
    have hxy : x = y := intL1Dist_eq_zero_iff.mp (Nat.le_zero.mp hdist); subst hxy
    exact ⟨0, fun _ ↦ x, rfl, rfl, fun k ↦ Fin.elim0 k, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  | succ m ih =>
    intro x hyx hdist
    by_cases hxy : x = y
    · subst hxy
      exact ⟨0, fun _ ↦ x, rfl, rfl, fun k ↦ Fin.elim0 k, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
    · have hex : ∃ i : Fin d, y i < x i := by
        by_contra! hle; exact hxy (funext fun j ↦ le_antisymm (hle j) (hyx j))
      obtain ⟨i, hi⟩ := hex
      have hyx' : y ≤ x - stdBasis i := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj, hyx j]
      have hdist' := intL1Dist_sub_stdBasis_of_gt hi
      obtain ⟨n, w, hw0, hwn, hwadj, hwbox⟩ := ih (x - stdBasis i) hyx' (by omega)
      refine ⟨n + 1, Fin.cons x w, rfl,
        (Fin.cons_succ (α := fun _ ↦ Fin d → ℤ) x w ⟨n, Nat.lt_succ_self n⟩).trans hwn, ?_,
        fun k ↦ Fin.cases ⟨hyx, le_rfl⟩
          (fun k' ↦ ⟨(hwbox k').1, (hwbox k').2.trans (sub_stdBasis_le x i)⟩) k⟩
      intro k
      refine Fin.cases ?_ (fun k' ↦ by simpa using hwadj k') k
      change (intLatticeGraph d).Adj x (w 0)
      rw [hw0]; exact intLatticeGraph_adj_iff_exists_stdBasis.mpr ⟨i, Or.inr rfl⟩

private lemma exists_increasing_nn_path {d : ℕ} {x y : Fin d → ℤ} (hxy : x ≤ y) :
    ∃ (n : ℕ) (z : Fin (n + 1) → (Fin d → ℤ)),
      z 0 = x ∧ z ⟨n, Nat.lt_succ_self n⟩ = y ∧
      (∀ k : Fin n, (intLatticeGraph d).Adj (z k.castSucc) (z k.succ)) ∧
      (∀ k, z k ∈ Set.Icc x y) := by
  obtain ⟨n, w, hw0, hwn, hwadj, hwbox⟩ :=
    exists_decreasing_nn_path (x := -x) (y := -y) (neg_le_neg hxy)
  refine ⟨n, fun k ↦ -w k, by simp [hw0], by simp [hwn], fun k ↦ ?_,
    fun k ↦ ⟨le_neg.mp (hwbox k).2, neg_le.mp (hwbox k).1⟩⟩
  have hadj := hwadj k
  rw [intLatticeGraph_adj_iff_intL1Dist_eq_one] at hadj ⊢
  simpa [intL1Dist_neg] using hadj

private def concatPath {α : Type*} {n₁ n₂ : ℕ}
    (z₁ : Fin (n₁ + 1) → α) (z₂ : Fin (n₂ + 1) → α) : Fin (n₁ + n₂ + 1) → α :=
  fun k ↦ if h : k.val ≤ n₁ then z₁ ⟨k.val, Nat.lt_succ_of_le h⟩ else z₂ ⟨k.val - n₁, by omega⟩

private lemma concatPath_adj {d : ℕ} {n₁ n₂ : ℕ}
    {z₁ : Fin (n₁ + 1) → (Fin d → ℤ)} {z₂ : Fin (n₂ + 1) → (Fin d → ℤ)}
    (hmid : z₁ ⟨n₁, Nat.lt_succ_self n₁⟩ = z₂ 0)
    (hadj₁ : ∀ k : Fin n₁, (intLatticeGraph d).Adj (z₁ k.castSucc) (z₁ k.succ))
    (hadj₂ : ∀ k : Fin n₂, (intLatticeGraph d).Adj (z₂ k.castSucc) (z₂ k.succ)) :
    ∀ k : Fin (n₁ + n₂),
      (intLatticeGraph d).Adj (concatPath z₁ z₂ k.castSucc) (concatPath z₁ z₂ k.succ) := by
  intro k
  dsimp only [concatPath]
  simp only [Fin.val_castSucc, Fin.val_succ]
  split_ifs with h1 h2 h2
  · exact hadj₁ ⟨k.val, by omega⟩
  · have ha : (⟨k.val, Nat.lt_succ_of_le h1⟩ : Fin (n₁ + 1)) = ⟨n₁, Nat.lt_succ_self n₁⟩ := by
      ext; simp; omega
    have hb : (⟨k.val + 1 - n₁, by omega⟩ : Fin (n₂ + 1)) =
        (⟨0, by omega⟩ : Fin n₂).succ := by ext; simp; omega
    rw [ha, hmid, hb]; exact hadj₂ ⟨0, by omega⟩
  · omega
  · have ha : (⟨k.val - n₁, by omega⟩ : Fin (n₂ + 1)) =
        (⟨k.val - n₁, by omega⟩ : Fin n₂).castSucc := by ext; rfl
    have hb : (⟨k.val + 1 - n₁, by omega⟩ : Fin (n₂ + 1)) =
        (⟨k.val - n₁, by omega⟩ : Fin n₂).succ := by ext; simp; omega
    rw [ha, hb]; exact hadj₂ ⟨k.val - n₁, by omega⟩

private lemma exists_injective_nn_path_of_nn_path {d : ℕ} {S : Set (Fin d → ℤ)} {x y : Fin d → ℤ}
    {n : ℕ} (z : Fin (n + 1) → (Fin d → ℤ))
    (hS : ∀ k, z k ∈ S) (h0 : z 0 = x) (hn : z ⟨n, Nat.lt_succ_self n⟩ = y)
    (hadj : ∀ k : Fin n, (intLatticeGraph d).Adj (z k.castSucc) (z k.succ)) :
    ∃ (m : ℕ) (w : Fin (m + 1) → (Fin d → ℤ)),
      (∀ k, w k ∈ S) ∧ w 0 = x ∧ w ⟨m, Nat.lt_succ_self m⟩ = y ∧
      (∀ k : Fin m, (intLatticeGraph d).Adj (w k.castSucc) (w k.succ)) ∧
      Function.Injective w := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    classical
    by_cases hinj : Function.Injective z
    · exact ⟨n, z, hS, h0, hn, hadj, hinj⟩
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨a, b, hab, hne⟩ := hinj
      wlog hlt : a.val < b.val generalizing a b
      · exact this b a hab.symm (Ne.symm hne) (by omega)
      let len := n - (b.val - a.val)
      let w : Fin (len + 1) → (Fin d → ℤ) := fun k ↦
        if hk : k.val ≤ a.val then z ⟨k.val, by omega⟩
        else z ⟨k.val + (b.val - a.val), by omega⟩
      have hwS : ∀ k, w k ∈ S := fun k ↦ by dsimp only [w]; split_ifs <;> exact hS _
      have hw0 : w 0 = x := by simp [w, h0]
      have hwn : w ⟨len, Nat.lt_succ_self len⟩ = y := by
        dsimp only [w]; split_ifs with hle
        · have haeq : (⟨len, by omega⟩ : Fin (n + 1)) = a := by ext; simp [len]; omega
          have hbeq : b = ⟨n, Nat.lt_succ_self n⟩ := by
            ext; change b.val = n; simp only [len] at hle; omega
          rw [haeq, hab, hbeq, hn]
        · have heq : (⟨len + (b.val - a.val), by omega⟩ : Fin (n + 1)) =
              ⟨n, Nat.lt_succ_self n⟩ := by ext; simp [len]; omega
          rw [heq, hn]
      have hwadj : ∀ k : Fin len, (intLatticeGraph d).Adj (w k.castSucc) (w k.succ) := by
        intro k; dsimp only [w]; simp only [Fin.val_castSucc, Fin.val_succ]
        split_ifs with h1 h2 h2
        · exact hadj ⟨k.val, by omega⟩
        · have ha' : (⟨k.val, by omega⟩ : Fin (n + 1)) = a := by ext; simp; omega
          have hb' : (⟨k.val + 1 + (b.val - a.val), by omega⟩ : Fin (n + 1)) =
              (⟨b.val, by omega⟩ : Fin n).succ := by ext; simp; omega
          rw [ha', hab, hb']; exact hadj ⟨b.val, by omega⟩
        · omega
        · have h1' : (⟨k.val + (b.val - a.val), by omega⟩ : Fin (n + 1)) =
              (⟨k.val + (b.val - a.val), by omega⟩ : Fin n).castSucc := by ext; rfl
          have h2' : (⟨k.val + 1 + (b.val - a.val), by omega⟩ : Fin (n + 1)) =
              (⟨k.val + (b.val - a.val), by omega⟩ : Fin n).succ := by ext; simp; omega
          rw [h1', h2']; exact hadj ⟨k.val + (b.val - a.val), by omega⟩
      exact ih len (by omega) w hwS hw0 hwn hwadj

private lemma exists_selfAvoiding_concat_nn_path {d : ℕ} {S : Set (Fin d → ℤ)} {x y : Fin d → ℤ}
    {n₁ n₂ : ℕ} {z₁ : Fin (n₁ + 1) → (Fin d → ℤ)} {z₂ : Fin (n₂ + 1) → (Fin d → ℤ)}
    (hz₁0 : z₁ 0 = x) (hmid : z₁ ⟨n₁, Nat.lt_succ_self n₁⟩ = z₂ 0)
    (hz₂n : z₂ ⟨n₂, Nat.lt_succ_self n₂⟩ = y)
    (hadj₁ : ∀ k : Fin n₁, (intLatticeGraph d).Adj (z₁ k.castSucc) (z₁ k.succ))
    (hadj₂ : ∀ k : Fin n₂, (intLatticeGraph d).Adj (z₂ k.castSucc) (z₂ k.succ))
    (hS₁ : ∀ k, z₁ k ∈ S) (hS₂ : ∀ k, z₂ k ∈ S) :
    ∃ (n : ℕ) (z : Fin (n + 1) → (Fin d → ℤ)),
      (∀ k, z k ∈ S) ∧ z 0 = x ∧ z ⟨n, Nat.lt_succ_self n⟩ = y ∧
      (∀ k : Fin n, (intLatticeGraph d).Adj (z k.castSucc) (z k.succ)) ∧
      Function.Injective z := by
  have hzS : ∀ k, concatPath z₁ z₂ k ∈ S := fun k ↦ by
    dsimp only [concatPath]; split_ifs <;> [exact hS₁ _; exact hS₂ _]
  have hlast : concatPath z₁ z₂ ⟨n₁ + n₂, Nat.lt_succ_self _⟩ = y := by
    dsimp only [concatPath]; split_ifs with h
    · have hn₂ : n₂ = 0 := by omega
      subst hn₂; simpa [hmid] using hz₂n
    · rw [show (⟨n₁ + n₂ - n₁, by omega⟩ : Fin (n₂ + 1)) = ⟨n₂, Nat.lt_succ_self n₂⟩ by ext; simp]
      exact hz₂n
  exact exists_injective_nn_path_of_nn_path (concatPath z₁ z₂) hzS
    (by simp [concatPath, hz₁0]) hlast (concatPath_adj hmid hadj₁ hadj₂)

/-- Lemma `lem:connected` (first case): if $x, y \in (\Lambda_+)^c$, then there is a
self-avoiding nearest-neighbor path from $x$ to $y$ staying inside
$(\Lambda_+)^c \cap [x \sqcap y, x \sqcup y]$ (and in particular disjoint from $\Lambda$). -/
theorem exists_selfAvoiding_path_compl_upperClosureZ {d : ℕ} {Λ : Set (Fin d → ℤ)}
    {x y : Fin d → ℤ} (hx : x ∈ (upperClosureZ Λ)ᶜ) (hy : y ∈ (upperClosureZ Λ)ᶜ) :
    ∃ (n : ℕ) (z : Fin (n + 1) → (Fin d → ℤ)),
      (∀ k, z k ∈ (upperClosureZ Λ)ᶜ) ∧ (∀ k, z k ∉ Λ) ∧
      (∀ k, z k ∈ Set.Icc (x ⊓ y) (x ⊔ y)) ∧
      z 0 = x ∧ z ⟨n, Nat.lt_succ_self n⟩ = y ∧
      (∀ k : Fin n, (intLatticeGraph d).Adj (z k.castSucc) (z k.succ)) ∧
      Function.Injective z := by
  obtain ⟨n₁, z₁, hz₁0, hz₁n, hz₁adj, hz₁box⟩ :=
    exists_decreasing_nn_path (x := x) (y := x ⊓ y) inf_le_left
  obtain ⟨n₂, z₂, hz₂0, hz₂n, hz₂adj, hz₂box⟩ :=
    exists_increasing_nn_path (x := x ⊓ y) (y := y) inf_le_right
  obtain ⟨r, w, hwS, hw0, hwn, hwadj, hwinj⟩ :=
    exists_selfAvoiding_concat_nn_path (S := (upperClosureZ Λ)ᶜ ∩ Set.Icc (x ⊓ y) (x ⊔ y))
      hz₁0 (hz₁n.trans hz₂0.symm) hz₂n hz₁adj hz₂adj
      (fun k ↦ ⟨isSolidBelow_iff.mp IsTerrace.isSolidBelow_compl_upperClosureZ x hx _ (hz₁box k).2,
        (hz₁box k).1, (hz₁box k).2.trans le_sup_left⟩)
      (fun k ↦ ⟨isSolidBelow_iff.mp IsTerrace.isSolidBelow_compl_upperClosureZ y hy _ (hz₂box k).2,
        (hz₂box k).1, (hz₂box k).2.trans le_sup_right⟩)
  exact ⟨r, w, fun k ↦ (hwS k).1, fun k hk ↦ (hwS k).1 (subset_upperClosureZ Λ hk),
    fun k ↦ (hwS k).2, hw0, hwn, hwadj, hwinj⟩

/-- Lemma `lem:connected` (second case): if $\Lambda$ is a terrace in positive dimension $d > 0$
and $x, y \in \Lambda_+ \setminus \Lambda$, then there is a self-avoiding nearest-neighbor path
from $x$ to $y$ staying inside $(\Lambda_+ \setminus \Lambda) \cap [x \sqcap y, x \sqcup y]$. -/
theorem exists_selfAvoiding_path_upperClosureZ_diff {d : ℕ} [NeZero d] {Λ : Set (Fin d → ℤ)}
    (hΛ : IsTerrace Λ) {x y : Fin d → ℤ}
    (hx : x ∈ upperClosureZ Λ \ Λ) (hy : y ∈ upperClosureZ Λ \ Λ) :
    ∃ (n : ℕ) (z : Fin (n + 1) → (Fin d → ℤ)),
      (∀ k, z k ∈ upperClosureZ Λ \ Λ) ∧ (∀ k, z k ∉ Λ) ∧
      (∀ k, z k ∈ Set.Icc (x ⊓ y) (x ⊔ y)) ∧
      z 0 = x ∧ z ⟨n, Nat.lt_succ_self n⟩ = y ∧
      (∀ k : Fin n, (intLatticeGraph d).Adj (z k.castSucc) (z k.succ)) ∧
      Function.Injective z := by
  obtain ⟨n₁, z₁, hz₁0, hz₁n, hz₁adj, hz₁box⟩ :=
    exists_increasing_nn_path (x := x) (y := x ⊔ y) le_sup_left
  obtain ⟨n₂, z₂, hz₂0, hz₂n, hz₂adj, hz₂box⟩ :=
    exists_decreasing_nn_path (x := x ⊔ y) (y := y) le_sup_right
  obtain ⟨r, w, hwS, hw0, hwn, hwadj, hwinj⟩ :=
    exists_selfAvoiding_concat_nn_path (S := (upperClosureZ Λ \ Λ) ∩ Set.Icc (x ⊓ y) (x ⊔ y))
      hz₁0 (hz₁n.trans hz₂0.symm) hz₂n hz₁adj hz₂adj
      (fun k ↦ ⟨isSolidAbove_iff.mp hΛ.isSolidAbove_upperClosureZ_diff x hx _ (hz₁box k).1,
        inf_le_left.trans (hz₁box k).1, (hz₁box k).2⟩)
      (fun k ↦ ⟨isSolidAbove_iff.mp hΛ.isSolidAbove_upperClosureZ_diff y hy _ (hz₂box k).1,
        inf_le_right.trans (hz₂box k).1, (hz₂box k).2⟩)
  exact ⟨r, w, fun k ↦ (hwS k).1, fun k ↦ (hwS k).1.2,
    fun k ↦ (hwS k).2, hw0, hwn, hwadj, hwinj⟩

end TerracePaths

/-! ### Concrete Non-Vacuity Witnesses in $\mathbb{Z}^2$ -/

section ConcreteWitnesses

private lemma coordSum2_add_smul (y : Fin 2 → ℤ) (k : ℤ) (i : Fin 2) :
    (y + k • stdBasis i) 0 + (y + k • stdBasis i) 1 = y 0 + y 1 + k := by
  fin_cases i
  · simp only [Fin.zero_eta, add_smul_stdBasis_apply, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff]; omega
  · simp only [Fin.mk_one, add_smul_stdBasis_apply, Fin.isValue, ↓reduceIte,
      Fin.zero_eq_one_iff]; omega

private lemma coordSum2_sub_stdBasis (z : Fin 2 → ℤ) (i : Fin 2) :
    (z - stdBasis i) 0 + (z - stdBasis i) 1 = z 0 + z 1 - 1 := by
  fin_cases i
  · simp only [Fin.zero_eta, sub_stdBasis_apply, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff]; omega
  · simp only [Fin.mk_one, sub_stdBasis_apply, Fin.isValue, ↓reduceIte,
      Fin.zero_eq_one_iff]; omega

/-- The diagonal hyperplane $\{z \in \mathbb{Z}^2 \mid z_0 + z_1 = 0\}$ is an irreducible terrace
in $\mathbb{Z}^2$. -/
theorem diagHyperplane_isIrreducibleTerrace :
    IsIrreducibleTerrace {z : Fin 2 → ℤ | z 0 + z 1 = 0} := by
  let C : Set (Fin 2 → ℤ) := {z : Fin 2 → ℤ | 0 ≤ z 0 + z 1}
  have hC : IsGoodSet C := by
    refine ⟨fun y i ↦ ⟨-(y 0 + y 1), ?_⟩, isSolidAbove_iff.mpr fun z hz y hzy ↦ ?_,
      fun i y ↦ ⟨-(y 0 + y 1), fun k hk ↦ ?_⟩⟩
    · simp only [C, Set.mem_ofPred_eq, coordSum2_add_smul]; omega
    · have h0 : z 0 ≤ y 0 := hzy 0
      have h1 : z 1 ≤ y 1 := hzy 1
      change 0 ≤ z 0 + z 1 at hz; change 0 ≤ y 0 + y 1; omega
    · simp only [C, Set.mem_ofPred_eq, coordSum2_add_smul] at hk; omega
  have hterrace : {z : Fin 2 → ℤ | z 0 + z 1 = 0} = terraceOf C := by
    ext z; rw [mem_terraceOf_iff_of_isGoodSet hC]; simp only [C, Set.mem_ofPred_eq]
    refine ⟨fun hz ↦ ⟨by omega, 0, ?_⟩, fun ⟨hge, i, hi⟩ ↦ ?_⟩
    · rw [coordSum2_sub_stdBasis]; omega
    · rw [coordSum2_sub_stdBasis] at hi; omega
  refine ⟨⟨C, hC, hterrace⟩, ?_⟩
  ext x
  simp only [mem_terraceInterior, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
    not_forall]
  intro hx
  refine ⟨0, ?_⟩
  have hsum := coordSum2_add_smul x 1 0
  rw [one_zsmul] at hsum; omega

/-- Concrete non-irreducible terrace in $\mathbb{Z}^2$: the terrace of
$C = \{z \in \mathbb{Z}^2 \mid 1 \le z_0 + z_1\} \cup \{0\}$ satisfies $0 \in H_\Lambda$, so
$-\Lambda$ is not a terrace. -/
theorem reducibleTerrace_witness :
    ∃ Λ : Set (Fin 2 → ℤ),
      IsTerrace Λ ∧ (0 : Fin 2 → ℤ) ∈ terraceInterior Λ ∧ ¬ IsTerrace (-Λ) := by
  let C : Set (Fin 2 → ℤ) := {z : Fin 2 → ℤ | 1 ≤ z 0 + z 1} ∪ {0}
  have hC : IsGoodSet C := by
    refine ⟨fun y i ↦ ⟨1 - (y 0 + y 1), Or.inl ?_⟩, isSolidAbove_iff.mpr fun z hz y hzy ↦ ?_,
      fun i y ↦ ⟨-(y 0 + y 1), fun k hk ↦ ?_⟩⟩
    · simp only [Set.mem_ofPred_eq, coordSum2_add_smul]; omega
    · have h0 : z 0 ≤ y 0 := hzy 0
      have h1 : z 1 ≤ y 1 := hzy 1
      rcases hz with hsum | rfl
      · exact Or.inl (by change 1 ≤ z 0 + z 1 at hsum; change 1 ≤ y 0 + y 1; omega)
      · by_cases hy0 : y = 0
        · exact Or.inr hy0
        · refine Or.inl ?_; change 1 ≤ y 0 + y 1
          have : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
            by_contra! hb; exact hy0 (funext fun j ↦ by fin_cases j <;> simp [hb.1, hb.2])
          simp only [Pi.zero_apply] at h0 h1; omega
    · rcases hk with hsum | hzero
      · simp only [Set.mem_ofPred_eq, coordSum2_add_smul] at hsum; omega
      · rw [Set.mem_singleton_iff] at hzero
        have hsum : (y + k • stdBasis i) 0 + (y + k • stdBasis i) 1 = 0 := by rw [hzero]; simp
        rw [coordSum2_add_smul] at hsum; omega
  let Λ := terraceOf C
  have hΛ : IsTerrace Λ := ⟨C, hC, rfl⟩
  have h0_mem : (0 : Fin 2 → ℤ) ∈ Λ := by
    rw [mem_terraceOf_iff_of_isGoodSet hC]
    refine ⟨Or.inr rfl, 0, ?_⟩
    rintro (hsum | hzero)
    · simp only [Set.mem_ofPred_eq, coordSum2_sub_stdBasis, Pi.zero_apply] at hsum; omega
    · have := congr_fun hzero 0; simp at this
  have h0_int : (0 : Fin 2 → ℤ) ∈ terraceInterior Λ := by
    refine ⟨h0_mem, fun i ↦ ?_⟩
    rw [zero_add, mem_terraceOf_iff_of_isGoodSet hC]
    fin_cases i
    · refine ⟨Or.inl (by simp), 1, ?_⟩
      rintro (hsum | hzero)
      · simp only [Set.mem_ofPred_eq, coordSum2_sub_stdBasis, Fin.isValue] at hsum
        simp at hsum
      · have := congr_fun hzero 0; simp at this
    · refine ⟨Or.inl (by simp), 0, ?_⟩
      rintro (hsum | hzero)
      · simp only [Set.mem_ofPred_eq, coordSum2_sub_stdBasis, Fin.isValue] at hsum
        simp at hsum
      · have := congr_fun hzero 1; simp at this
  refine ⟨Λ, hΛ, h0_int, ?_⟩
  rw [hΛ.neg_iff_terraceInterior_eq_empty]
  intro hempty; rw [hempty] at h0_int; exact h0_int

end ConcreteWitnesses

end Papers.arxiv_2208_13115
