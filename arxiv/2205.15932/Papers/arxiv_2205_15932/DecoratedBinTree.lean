module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Aldous, Alice Contat, Nicolas Curien,
   Olivier Hénard, "Parking on the infinite binary tree", arXiv:2205.15932,
   https://arxiv.org/abs/2205.15932, DOI: https://doi.org/10.1007/s00440-023-01189-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decorated Binary Subtrees and Finite Enumeration of Fully Parked Trees

This module formalizes decorated rooted binary subtrees of the infinite binary tree `𝔹`,
fully parked trees with outgoing root flux, their finite enumeration sets `𝕋_n^{(p)}`, the
`μ`-weights and weighted counts `c_{n, p}` and `𝐜_{n, p}`, Tutte's root-splitting coefficient
recurrence, and the binary `0/k` combinatorial weight factorization.

## Main declarations

* `Papers.arxiv_2205_15932.DecoratedBinTree`: rooted finite binary subtrees decorated with
  nonnegative integer car arrivals at each vertex, with `size`, `vertices`, `outerBoundary`,
  `arrivalAt`, `treeVisits`, `treeFlux`, `visitsAt`, and `IsFullyParked`.
* `Papers.arxiv_2205_15932.fptFinset`, `weight`, `fptCoeff`, `fptBoldCoeff`: finite enumeration
  `𝕋_n^{(p)}`, `μ`-weights, weighted counts `c_{n, p}`, `𝐜_{n, p}`, and
  `fptCoeff_tutte_recurrence`.
* `Papers.arxiv_2205_15932.fptCoeff_two_zero`, `fptCoeff_two_one`, and `weight_of_binary0k`:
  exact two-vertex counts (`p = 0, 1`) and binary `0/k` weight identity, together with
  counterexample witnesses `fptCoeff_two_zero_counterexample`,
  `fptCoeff_two_one_counterexample`, and `weight_of_binary0k_counterexample`.

## Source correspondence

From `ParkingBinary.tex` (arXiv:2205.15932):
* Section `\label{def-fpt}`: `DecoratedBinTree`, `DecoratedBinTree.size`,
  `DecoratedBinTree.vertices`, `DecoratedBinTree.outerBoundary`,
  `DecoratedBinTree.card_outerBoundary`, `DecoratedBinTree.arrivalAt`,
  `DecoratedBinTree.treeVisits`, `DecoratedBinTree.treeFlux`, `DecoratedBinTree.IsFullyParked`,
  `fptFinset`, `weight`, `fptCoeff`, `fptBoldCoeff`, `fptCoeff_one`, `fptCoeff_two_zero`,
  `fptCoeff_two_one`.
* Section `\label{sec:enumeration}`: `fptCoeff_tutte_recurrence`.
* Combinatorial counting remark (Binary `0/k` arrivals, Section 5.3): `weight_of_binary0k`.

## Formalization Notes

* In Section `\label{def-fpt}`, the displayed expansion of `F(x, y)` writes the `x^2 y^0` and
  `x^2 y^1` coefficients as `2(μ_2 + μ_1^2)` and `2(μ_3 + 2 μ_1 μ_2)`, omitting the factor `μ_0`
  on `μ_2` and `μ_3`; the exact values are `2(μ_2 μ_0 + μ_1^2)` (`fptCoeff_two_zero`, witnessed
  in `fptCoeff_two_zero_counterexample`) and `2(μ_3 μ_0 + 2 μ_1 μ_2)` (`fptCoeff_two_one`,
  witnessed in `fptCoeff_two_one_counterexample`).
* In the combinatorial counting remark for `0/k` arrivals (Section 5.3), the exponents on `μ_0`
  and `μ_k` in `∏_v μ_{a(v)}` are swapped in print (`μ_0^{n/k} μ_k^{(1 - 1/k)n}` instead of
  `μ_0^{n - n/k} μ_k^{n/k}`); proved in `weight_of_binary0k` and witnessed against the printed
  exponents in `weight_of_binary0k_counterexample`.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace Papers.arxiv_2205_15932

/-! ### Decorated Rooted Binary Subtrees and Fully Parked Trees -/

/-- A finite rooted nonempty subtree of the infinite binary tree `𝔹`, decorated at each vertex
with a nonnegative integer number of arriving cars. -/
inductive DecoratedBinTree : Type
  | node (arr : ℕ) (left right : Option DecoratedBinTree) : DecoratedBinTree

namespace DecoratedBinTree

/-- Decidable equality on `DecoratedBinTree`. -/
def decEq : (t₁ t₂ : DecoratedBinTree) → Decidable (t₁ = t₂)
  | .node a₁ l₁ r₁, .node a₂ l₂ r₂ =>
      match Nat.decEq a₁ a₂ with
      | isFalse h => isFalse fun heq ↦ h (by cases heq; rfl)
      | isTrue ha =>
        match decEqOpt l₁ l₂ with
        | isFalse h => isFalse fun heq ↦ h (by cases heq; rfl)
        | isTrue hl =>
          match decEqOpt r₁ r₂ with
          | isFalse h => isFalse fun heq ↦ h (by cases heq; rfl)
          | isTrue hr => isTrue (by subst ha hl hr; rfl)
where
  decEqOpt : (o₁ o₂ : Option DecoratedBinTree) → Decidable (o₁ = o₂)
    | none, none => isTrue rfl
    | none, some _ => isFalse fun h ↦ by cases h
    | some _, none => isFalse fun h ↦ by cases h
    | some t₁, some t₂ =>
        match decEq t₁ t₂ with
        | isTrue h => isTrue (congrArg some h)
        | isFalse h => isFalse fun heq ↦ h (Option.some.inj heq)

/-- Decidable equality instance on `DecoratedBinTree`. -/
instance instDecidableEq : DecidableEq DecoratedBinTree := decEq

@[elab_as_elim]
private theorem recOnNode {P : DecoratedBinTree → Prop}
    (hnode : ∀ a l r, (∀ tl ∈ l, P tl) → (∀ tr ∈ r, P tr) → P (.node a l r)) : ∀ t, P t
  | .node a l r =>
      hnode a l r
        (match l with
          | none => fun _ h ↦ by cases h
          | some tl => fun _ h ↦ by cases h; exact recOnNode hnode tl)
        (match r with
          | none => fun _ h ↦ by cases h
          | some tr => fun _ h ↦ by cases h; exact recOnNode hnode tr)

/-- Number of vertices of a decorated binary tree. -/
def size : DecoratedBinTree → ℕ
  | .node _ l r =>
      1 + (match l with | none => 0 | some tl => size tl) +
        (match r with | none => 0 | some tr => size tr)

theorem size_def (a : ℕ) (l r : Option DecoratedBinTree) :
    size (.node a l r) = 1 + l.elim 0 size + r.elim 0 size := by cases l <;> cases r <;> rfl

@[simp, grind =]
theorem size_node (a : ℕ) (l r : Option DecoratedBinTree) :
    size (.node a l r) = 1 + l.elim 0 size + r.elim 0 size := size_def a l r

/-- Every decorated binary tree has at least one vertex. -/
theorem size_pos (t : DecoratedBinTree) : 0 < t.size := by
  cases t with | node a l r => rw [size_node]; omega

/-- Set of vertices of a decorated binary tree as finite binary words in `List Bool`. -/
def vertices : DecoratedBinTree → Finset (List Bool)
  | .node _ l r =>
      {[]} ∪ (match l with | none => ∅ | some tl => tl.vertices.image (false :: ·))
        ∪ (match r with | none => ∅ | some tr => tr.vertices.image (true :: ·))

theorem vertices_def (a : ℕ) (l r : Option DecoratedBinTree) :
    vertices (.node a l r) =
      {[]} ∪ l.elim ∅ (fun t ↦ t.vertices.image (false :: ·))
        ∪ r.elim ∅ (fun t ↦ t.vertices.image (true :: ·)) := by cases l <;> cases r <;> rfl

@[simp, grind =]
theorem vertices_node (a : ℕ) (l r : Option DecoratedBinTree) :
    vertices (.node a l r) =
      {[]} ∪ l.elim ∅ (fun t ↦ t.vertices.image (false :: ·))
        ∪ r.elim ∅ (fun t ↦ t.vertices.image (true :: ·)) := vertices_def a l r

theorem disjoint_root_left (l : Option DecoratedBinTree) :
    Disjoint ({[]} : Finset (List Bool)) (l.elim ∅ (fun t ↦ t.vertices.image (false :: ·))) := by
  cases l <;> simp

theorem disjoint_rootLeft_right (l r : Option DecoratedBinTree) :
    Disjoint ({[]} ∪ l.elim ∅ (fun t ↦ t.vertices.image (false :: ·)))
      (r.elim ∅ (fun t ↦ t.vertices.image (true :: ·))) := by
  cases l <;> cases r <;> simp [Finset.disjoint_left]

@[simp]
theorem nil_mem_vertices (t : DecoratedBinTree) : [] ∈ t.vertices := by
  cases t with | node a l r => simp

theorem cons_false_mem_vertices_iff (a : ℕ) (l r : Option DecoratedBinTree) (w : List Bool) :
    false :: w ∈ (node a l r).vertices ↔ ∃ t ∈ l, w ∈ t.vertices := by
  cases l <;> cases r <;> simp

theorem cons_true_mem_vertices_iff (a : ℕ) (l r : Option DecoratedBinTree) (w : List Bool) :
    true :: w ∈ (node a l r).vertices ↔ ∃ t ∈ r, w ∈ t.vertices := by
  cases l <;> cases r <;> simp

/-- The number of vertices in `t.vertices` equals `t.size`. -/
@[simp]
theorem card_vertices (t : DecoratedBinTree) : t.vertices.card = t.size := by
  refine recOnNode (fun a l r ihl ihr ↦ ?_) t
  rw [vertices_node, Finset.card_union_of_disjoint (disjoint_rootLeft_right l r),
    Finset.card_union_of_disjoint (disjoint_root_left l), Finset.card_singleton, size_node]
  have hcard : ∀ (c : Bool) (o : Option DecoratedBinTree),
      (∀ s ∈ o, s.vertices.card = s.size) →
      (o.elim ∅ (fun s ↦ s.vertices.image (c :: ·))).card = o.elim 0 size := by
    intro c o ih; cases o with
    | none => simp
    | some s =>
      simp only [Option.elim_some]
      rw [Finset.card_image_of_injective _ List.cons_injective, ih s rfl]
  rw [hcard false l ihl, hcard true r ihr]

/-- The vertex set of a decorated binary tree is closed under taking parent prefixes. -/
theorem vertices_prefix_closed {t : DecoratedBinTree} {u : List Bool} {b : Bool}
    (h : u ++ [b] ∈ t.vertices) : u ∈ t.vertices := by
  revert h
  refine recOnNode (P := fun s ↦ ∀ u, u ++ [b] ∈ s.vertices → u ∈ s.vertices)
    (fun a l r ihl ihr u h ↦ ?_) t u
  cases u with
  | nil => exact nil_mem_vertices _
  | cons c w =>
    cases c with
    | false =>
      obtain ⟨tl, htl, hw⟩ := (cons_false_mem_vertices_iff _ _ _ _).mp h
      exact (cons_false_mem_vertices_iff _ _ _ _).mpr ⟨tl, htl, ihl tl htl w hw⟩
    | true =>
      obtain ⟨tr, htr, hw⟩ := (cons_true_mem_vertices_iff _ _ _ _).mp h
      exact (cons_true_mem_vertices_iff _ _ _ _).mpr ⟨tr, htr, ihr tr htr w hw⟩

/-- The outer vertex boundary of `t`: children of vertices of `t` lying outside `t`. -/
def outerBoundary : DecoratedBinTree → Finset (List Bool)
  | .node _ l r =>
      (match l with | none => {[false]} | some tl => tl.outerBoundary.image (false :: ·))
        ∪ (match r with | none => {[true]} | some tr => tr.outerBoundary.image (true :: ·))

theorem outerBoundary_def (a : ℕ) (l r : Option DecoratedBinTree) :
    outerBoundary (.node a l r) =
      l.elim {[false]} (fun t ↦ t.outerBoundary.image (false :: ·))
        ∪ r.elim {[true]} (fun t ↦ t.outerBoundary.image (true :: ·)) := by
  cases l <;> cases r <;> rfl

@[simp, grind =]
theorem outerBoundary_node (a : ℕ) (l r : Option DecoratedBinTree) :
    outerBoundary (.node a l r) =
      l.elim {[false]} (fun t ↦ t.outerBoundary.image (false :: ·))
        ∪ r.elim {[true]} (fun t ↦ t.outerBoundary.image (true :: ·)) := outerBoundary_def a l r

@[simp]
theorem nil_notMem_outerBoundary (t : DecoratedBinTree) : [] ∉ t.outerBoundary := by
  cases t with | node a l r => cases l <;> cases r <;> simp

theorem cons_false_mem_outerBoundary_iff (a : ℕ) (l r : Option DecoratedBinTree) (w : List Bool) :
    false :: w ∈ (node a l r).outerBoundary ↔
      (l = none ∧ w = []) ∨ ∃ t ∈ l, w ∈ t.outerBoundary := by cases l <;> cases r <;> simp

theorem cons_true_mem_outerBoundary_iff (a : ℕ) (l r : Option DecoratedBinTree) (w : List Bool) :
    true :: w ∈ (node a l r).outerBoundary ↔
      (r = none ∧ w = []) ∨ ∃ t ∈ r, w ∈ t.outerBoundary := by cases l <;> cases r <;> simp

/-- A rooted binary tree of size `n` has exactly `n + 1` vertices on its outer boundary. -/
@[simp]
theorem card_outerBoundary (t : DecoratedBinTree) : t.outerBoundary.card = t.size + 1 := by
  refine recOnNode (fun a l r ihl ihr ↦ ?_) t
  have hdisj : Disjoint (l.elim {[false]} (fun t ↦ t.outerBoundary.image (false :: ·)))
      (r.elim {[true]} (fun t ↦ t.outerBoundary.image (true :: ·))) := by
    cases l <;> cases r <;> simp [Finset.disjoint_left]
  rw [outerBoundary_node, Finset.card_union_of_disjoint hdisj, size_node]
  have hcard : ∀ (c : Bool) (o : Option DecoratedBinTree),
      (∀ s ∈ o, s.outerBoundary.card = s.size + 1) →
      (o.elim {[c]} (fun s ↦ s.outerBoundary.image (c :: ·))).card = o.elim 0 size + 1 := by
    intro c o ih; cases o with
    | none => simp
    | some s =>
      simp only [Option.elim_some]
      rw [Finset.card_image_of_injective _ List.cons_injective, ih s rfl]
  rw [hcard false l ihl, hcard true r ihr]; omega

/-- The vertices of `t` and its outer boundary are disjoint. -/
theorem disjoint_vertices_outerBoundary (t : DecoratedBinTree) :
    Disjoint t.vertices t.outerBoundary := by
  refine recOnNode (fun a l r ihl ihr ↦ ?_) t
  rw [Finset.disjoint_left]
  intro v hv hvo
  cases v with
  | nil => exact nil_notMem_outerBoundary _ hvo
  | cons b w =>
    cases b with
    | false =>
      obtain ⟨tl, htl, hwl⟩ := (cons_false_mem_vertices_iff _ _ _ _).mp hv
      rcases (cons_false_mem_outerBoundary_iff _ _ _ _).mp hvo with ⟨rfl, _⟩ | ⟨tl', htl', hwo⟩
      · simp at htl
      · exact Finset.disjoint_left.mp (ihl tl htl) hwl
          ((Option.some.inj (htl.symm.trans htl')) ▸ hwo)
    | true =>
      obtain ⟨tr, htr, hwr⟩ := (cons_true_mem_vertices_iff _ _ _ _).mp hv
      rcases (cons_true_mem_outerBoundary_iff _ _ _ _).mp hvo with ⟨rfl, _⟩ | ⟨tr', htr', hwo⟩
      · simp at htr
      · exact Finset.disjoint_left.mp (ihr tr htr) hwr
          ((Option.some.inj (htr.symm.trans htr')) ▸ hwo)

private lemma mem_outerBoundary_cons_branch {c : Bool} {s : Option DecoratedBinTree}
    {ih : ∀ t ∈ s, ∀ w, w ∈ t.outerBoundary ↔ w ∉ t.vertices ∧ ∃ u b, u ∈ t.vertices ∧ w = u ++ [b]}
    {a : ℕ} {l r : Option DecoratedBinTree}
    (hv_iff : ∀ w, c :: w ∈ (node a l r).vertices ↔ ∃ t ∈ s, w ∈ t.vertices)
    (ho_iff : ∀ w, c :: w ∈ (node a l r).outerBoundary ↔
      (s = none ∧ w = []) ∨ ∃ t ∈ s, w ∈ t.outerBoundary)
    (w : List Bool) :
    c :: w ∈ (node a l r).outerBoundary ↔
      c :: w ∉ (node a l r).vertices ∧ ∃ u b, u ∈ (node a l r).vertices ∧ c :: w = u ++ [b] := by
  rw [ho_iff, hv_iff]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨t, ht, hw⟩)
    · exact ⟨by simp, [], c, nil_mem_vertices _, rfl⟩
    · obtain ⟨hw_not, u, b, hu, rfl⟩ := (ih t ht w).mp hw
      refine ⟨?_, c :: u, b, (hv_iff u).mpr ⟨t, ht, hu⟩, rfl⟩
      rintro ⟨t', ht', hmem⟩
      exact hw_not ((Option.some.inj (ht.symm.trans ht')) ▸ hmem)
  · rintro ⟨hv_not, u, b, hu, hvu⟩
    cases u with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hvu; rcases hvu with ⟨rfl, rfl⟩
      cases s with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some t => exact absurd ⟨t, rfl, nil_mem_vertices t⟩ hv_not
    | cons c' u' =>
      simp only [List.cons_append, List.cons.injEq] at hvu; rcases hvu with ⟨rfl, rfl⟩
      obtain ⟨t, ht, hu'⟩ := (hv_iff u').mp hu
      exact Or.inr ⟨t, ht, (ih t ht _).mpr ⟨fun h ↦ hv_not ⟨t, ht, h⟩, u', b, hu', rfl⟩⟩

/-- Characterization of the outer boundary as non-tree children of vertices in `t`. -/
theorem mem_outerBoundary_iff {t : DecoratedBinTree} {v : List Bool} :
    v ∈ t.outerBoundary ↔ v ∉ t.vertices ∧ ∃ u b, u ∈ t.vertices ∧ v = u ++ [b] := by
  refine recOnNode
    (P := fun s ↦ ∀ v, v ∈ s.outerBoundary ↔ v ∉ s.vertices ∧ ∃ u b, u ∈ s.vertices ∧ v = u ++ [b])
    (fun a l r ihl ihr v ↦ ?_) t v
  cases v with
  | nil => simp only [nil_notMem_outerBoundary, nil_mem_vertices, not_true_eq_false, false_and]
  | cons c w =>
    cases c with
    | false =>
      exact mem_outerBoundary_cons_branch (ih := ihl)
        (cons_false_mem_vertices_iff a l r) (cons_false_mem_outerBoundary_iff a l r) w
    | true =>
      exact mem_outerBoundary_cons_branch (ih := ihr)
        (cons_true_mem_vertices_iff a l r) (cons_true_mem_outerBoundary_iff a l r) w

private lemma outerBoundary_prefix_free_branch {s : Option DecoratedBinTree} {w₁ w₂ : List Bool}
    (ih : ∀ t ∈ s, ∀ x y, x ∈ t.outerBoundary → y ∈ t.outerBoundary → x <+: y → x = y)
    (h₁ : (s = none ∧ w₁ = []) ∨ ∃ t ∈ s, w₁ ∈ t.outerBoundary)
    (h₂ : (s = none ∧ w₂ = []) ∨ ∃ t ∈ s, w₂ ∈ t.outerBoundary)
    (hw : w₁ <+: w₂) : w₁ = w₂ := by
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨t₁, ht₁, hw₁⟩
  · rcases h₂ with ⟨_, rfl⟩ | ⟨_, ht₂, _⟩ <;> [rfl; simp at ht₂]
  · rcases h₂ with ⟨rfl, _⟩ | ⟨t₂, ht₂, hw₂⟩
    · simp at ht₁
    · exact ih t₁ ht₁ w₁ w₂ hw₁ ((Option.some.inj (ht₁.symm.trans ht₂)) ▸ hw₂) hw

/-- The outer boundary is prefix-free: no outer boundary vertex is a strict prefix of another. -/
theorem outerBoundary_prefix_free {t : DecoratedBinTree} {v₁ v₂ : List Bool}
    (hv₁ : v₁ ∈ t.outerBoundary) (hv₂ : v₂ ∈ t.outerBoundary) (hpref : v₁ <+: v₂) :
    v₁ = v₂ := by
  revert hv₁ hv₂ hpref
  refine recOnNode
    (P := fun s ↦ ∀ v₁ v₂, v₁ ∈ s.outerBoundary → v₂ ∈ s.outerBoundary → v₁ <+: v₂ → v₁ = v₂)
    (fun a l r ihl ihr v₁ v₂ hv₁ hv₂ hpref ↦ ?_) t v₁ v₂
  cases v₁ with
  | nil => exact absurd hv₁ (nil_notMem_outerBoundary _)
  | cons c₁ w₁ =>
    cases v₂ with
    | nil => exact absurd hv₂ (nil_notMem_outerBoundary _)
    | cons c₂ w₂ =>
      obtain ⟨rfl, hw⟩ : c₁ = c₂ ∧ w₁ <+: w₂ := by
        obtain ⟨s, hs⟩ := hpref; simp only [List.cons_append, List.cons.injEq] at hs
        exact ⟨hs.1, s, hs.2⟩
      cases c₁ with
      | false =>
        rw [outerBoundary_prefix_free_branch ihl ((cons_false_mem_outerBoundary_iff _ _ _ _).mp hv₁)
          ((cons_false_mem_outerBoundary_iff _ _ _ _).mp hv₂) hw]
      | true =>
        rw [outerBoundary_prefix_free_branch ihr ((cons_true_mem_outerBoundary_iff _ _ _ _).mp hv₁)
          ((cons_true_mem_outerBoundary_iff _ _ _ _).mp hv₂) hw]

/-- No outer boundary vertex of `t` is a prefix of any vertex of `t`. -/
theorem not_prefix_vertices_of_mem_outerBoundary {t : DecoratedBinTree} {v u : List Bool}
    (hv : v ∈ t.outerBoundary) (hu : u ∈ t.vertices) : ¬(v <+: u) := by
  rintro ⟨s, rfl⟩
  have hmem : ∀ w : List Bool, v ++ w ∈ t.vertices → v ∈ t.vertices := fun w ↦ by
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton w b ih =>
      intro h; rw [← List.append_assoc] at h; exact ih (vertices_prefix_closed h)
  exact Finset.disjoint_left.mp (disjoint_vertices_outerBoundary t) (hmem s hu) hv

/-- Number of cars arriving at vertex `u` in `t`, and `0` for `u ∉ t.vertices`. -/
def arrivalAt : DecoratedBinTree → List Bool → ℕ
  | .node a _ _, [] => a
  | .node _ l _, false :: w => match l with | none => 0 | some tl => tl.arrivalAt w
  | .node _ _ r, true :: w => match r with | none => 0 | some tr => tr.arrivalAt w

theorem arrivalAt_def (t : DecoratedBinTree) (u : List Bool) :
    t.arrivalAt u = match t, u with
      | .node a _ _, [] => a
      | .node _ l _, false :: w => l.elim 0 (fun s ↦ s.arrivalAt w)
      | .node _ _ r, true :: w => r.elim 0 (fun s ↦ s.arrivalAt w) := by
  cases t with | node a l r => cases u with
    | nil => rfl
    | cons b w => cases b <;> cases l <;> cases r <;> rfl

@[simp, grind =]
theorem arrivalAt_nil (a : ℕ) (l r : Option DecoratedBinTree) : (node a l r).arrivalAt [] = a := by
  rfl

@[simp, grind =]
theorem arrivalAt_cons_false (a : ℕ) (l r : Option DecoratedBinTree) (w : List Bool) :
    (node a l r).arrivalAt (false :: w) = l.elim 0 (fun t ↦ t.arrivalAt w) := by cases l <;> rfl

@[simp, grind =]
theorem arrivalAt_cons_true (a : ℕ) (l r : Option DecoratedBinTree) (w : List Bool) :
    (node a l r).arrivalAt (true :: w) = r.elim 0 (fun t ↦ t.arrivalAt w) := by cases r <;> rfl

/-- Total number of cars visiting the root when parking on `t` alone. -/
def treeVisits : DecoratedBinTree → ℕ
  | .node a l r =>
      a + (match l with | none => 0 | some tl => tl.treeVisits - 1) +
        (match r with | none => 0 | some tr => tr.treeVisits - 1)

/-- Outgoing flux of cars leaving the root of `t` after parking on `t` alone. -/
def treeFlux (t : DecoratedBinTree) : ℕ := t.treeVisits - 1

theorem treeFlux_def (t : DecoratedBinTree) : t.treeFlux = t.treeVisits - 1 := by rfl

theorem treeVisits_def (a : ℕ) (l r : Option DecoratedBinTree) :
    (node a l r).treeVisits = a + l.elim 0 treeFlux + r.elim 0 treeFlux := by
  cases l <;> cases r <;> rfl

@[simp, grind =]
theorem treeVisits_node (a : ℕ) (l r : Option DecoratedBinTree) :
    (node a l r).treeVisits = a + l.elim 0 treeFlux + r.elim 0 treeFlux := treeVisits_def a l r

@[simp, grind =]
theorem treeFlux_node (a : ℕ) (l r : Option DecoratedBinTree) :
    (node a l r).treeFlux = a + l.elim 0 treeFlux + r.elim 0 treeFlux - 1 := by
  rw [treeFlux_def, treeVisits_node]

/-- Number of cars visiting vertex `u` when parking on `t` alone (and `0` outside `t`). -/
def visitsAt : DecoratedBinTree → List Bool → ℕ
  | t, [] => t.treeVisits
  | .node _ l _, false :: w => match l with | none => 0 | some tl => tl.visitsAt w
  | .node _ _ r, true :: w => match r with | none => 0 | some tr => tr.visitsAt w

theorem visitsAt_def (t : DecoratedBinTree) (u : List Bool) :
    t.visitsAt u = match t, u with
      | t, [] => t.treeVisits
      | .node _ l _, false :: w => l.elim 0 (fun s ↦ s.visitsAt w)
      | .node _ _ r, true :: w => r.elim 0 (fun s ↦ s.visitsAt w) := by
  cases t with | node a l r => cases u with
    | nil => rfl
    | cons b w => cases b <;> cases l <;> cases r <;> rfl

@[simp, grind =]
theorem visitsAt_nil (t : DecoratedBinTree) : t.visitsAt [] = t.treeVisits := by cases t; rfl

@[simp, grind =]
theorem visitsAt_cons_false (a : ℕ) (l r : Option DecoratedBinTree) (w : List Bool) :
    (node a l r).visitsAt (false :: w) = l.elim 0 (fun s ↦ s.visitsAt w) := by cases l <;> rfl

@[simp, grind =]
theorem visitsAt_cons_true (a : ℕ) (l r : Option DecoratedBinTree) (w : List Bool) :
    (node a l r).visitsAt (true :: w) = r.elim 0 (fun s ↦ s.visitsAt w) := by cases r <;> rfl

/-- A decorated binary tree is *fully parked* if every vertex receives at least one visiting car
when parking on the tree alone. -/
def IsFullyParked : DecoratedBinTree → Prop
  | .node a l r =>
      (match l with | none => True | some tl => IsFullyParked tl) ∧
      (match r with | none => True | some tr => IsFullyParked tr) ∧
      1 ≤ a + l.elim 0 treeFlux + r.elim 0 treeFlux

theorem isFullyParked_def (a : ℕ) (l r : Option DecoratedBinTree) :
    IsFullyParked (.node a l r) ↔
      (∀ t ∈ l, IsFullyParked t) ∧ (∀ t ∈ r, IsFullyParked t) ∧
        1 ≤ a + l.elim 0 treeFlux + r.elim 0 treeFlux := by
  cases l <;> cases r <;> simp [IsFullyParked]

@[simp, grind =]
theorem isFullyParked_node (a : ℕ) (l r : Option DecoratedBinTree) :
    IsFullyParked (.node a l r) ↔
      (∀ t ∈ l, IsFullyParked t) ∧ (∀ t ∈ r, IsFullyParked t) ∧
        1 ≤ a + l.elim 0 treeFlux + r.elim 0 treeFlux := isFullyParked_def a l r

/-- Decidability of `IsFullyParked` by structural recursion. -/
def decIsFullyParked : (t : DecoratedBinTree) → Decidable (IsFullyParked t)
  | .node a l r =>
      have dl : Decidable (∀ t ∈ l, IsFullyParked t) := match l with
        | none => isTrue fun _ h ↦ by cases h
        | some tl => match decIsFullyParked tl with
          | isTrue h => isTrue fun _ ht ↦ by cases ht; exact h
          | isFalse h => isFalse fun hall ↦ h (hall tl rfl)
      have dr : Decidable (∀ t ∈ r, IsFullyParked t) := match r with
        | none => isTrue fun _ h ↦ by cases h
        | some tr => match decIsFullyParked tr with
          | isTrue h => isTrue fun _ ht ↦ by cases ht; exact h
          | isFalse h => isFalse fun hall ↦ h (hall tr rfl)
      decidable_of_iff _ (isFullyParked_node a l r).symm

/-- Decidable predicate instance for `IsFullyParked`. -/
instance instDecidablePredIsFullyParked : DecidablePred IsFullyParked := decIsFullyParked

/-- In a fully parked tree, at least one car visits the root. -/
theorem IsFullyParked.one_le_treeVisits {t : DecoratedBinTree} (ht : t.IsFullyParked) :
    1 ≤ t.treeVisits := by
  cases t with | node a l r => rw [treeVisits_node]; exact ((isFullyParked_node a l r).mp ht).2.2

/-- A tree is fully parked if and only if every vertex in `t.vertices` is visited by at least one
car. -/
theorem isFullyParked_iff_forall_visitsAt_pos {t : DecoratedBinTree} :
    t.IsFullyParked ↔ ∀ u ∈ t.vertices, 1 ≤ t.visitsAt u := by
  refine recOnNode (fun a l r ihl ihr ↦ ?_) t
  rw [isFullyParked_node]
  constructor
  · rintro ⟨hl, hr, hroot⟩ u hu
    cases u with
    | nil => rw [visitsAt_nil, treeVisits_node]; exact hroot
    | cons b w =>
      cases b with
      | false =>
        obtain ⟨tl, rfl, hwl⟩ := (cons_false_mem_vertices_iff _ _ _ _).mp hu
        exact (ihl tl rfl).mp (hl tl rfl) w hwl
      | true =>
        obtain ⟨tr, rfl, hwr⟩ := (cons_true_mem_vertices_iff _ _ _ _).mp hu
        exact (ihr tr rfl).mp (hr tr rfl) w hwr
  · intro h
    refine ⟨fun tl htl ↦ (ihl tl htl).mpr fun w hw ↦ ?_,
      fun tr htr ↦ (ihr tr htr).mpr fun w hw ↦ ?_, ?_⟩
    · have h1 := h (false :: w) ((cons_false_mem_vertices_iff _ _ _ _).mpr ⟨tl, htl, hw⟩)
      rw [visitsAt_cons_false, htl] at h1; exact h1
    · have h1 := h (true :: w) ((cons_true_mem_vertices_iff _ _ _ _).mpr ⟨tr, htr, hw⟩)
      rw [visitsAt_cons_true, htr] at h1; exact h1
    · have h1 := h [] (nil_mem_vertices _); rwa [visitsAt_nil, treeVisits_node] at h1

/-- The sum of car arrivals over all vertices of a fully parked tree equals
`t.size + t.treeFlux`. -/
theorem sum_arrivals_eq_size_add_flux {t : DecoratedBinTree} (ht : t.IsFullyParked) :
    ∑ u ∈ t.vertices, t.arrivalAt u = t.size + t.treeFlux := by
  revert ht
  refine recOnNode (fun a l r ihl ihr ht ↦ ?_) t
  rcases (isFullyParked_node a l r).mp ht with ⟨hl, hr, hroot⟩
  rw [vertices_node, Finset.sum_union (disjoint_rootLeft_right l r),
    Finset.sum_union (disjoint_root_left l), Finset.sum_singleton, arrivalAt_nil,
    size_node, treeFlux_node]
  have hsum : ∀ (c : Bool) (o : Option DecoratedBinTree)
      (hcons : ∀ w, (node a l r).arrivalAt (c :: w) = o.elim 0 (fun s ↦ s.arrivalAt w)),
      (∀ s ∈ o, s.IsFullyParked → ∑ u ∈ s.vertices, s.arrivalAt u = s.size + s.treeFlux) →
      (∀ s ∈ o, s.IsFullyParked) →
      ∑ u ∈ o.elim ∅ (fun s ↦ s.vertices.image (c :: ·)), (node a l r).arrivalAt u =
        o.elim 0 size + o.elim 0 treeFlux := by
    intro c o hcons ih ho; cases o with
    | none => simp
    | some s =>
      simp only [Option.elim_some]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ List.cons_injective h)]
      simpa [hcons] using ih s rfl (ho s rfl)
  rw [hsum false l (arrivalAt_cons_false a l r) ihl hl,
    hsum true r (arrivalAt_cons_true a l r) ihr hr]; omega

/-- In a fully parked tree, every vertex arrival is bounded by `t.size + t.treeFlux`. -/
theorem arrivalAt_le_size_add_flux {t : DecoratedBinTree} (ht : t.IsFullyParked)
    {u : List Bool} (hu : u ∈ t.vertices) : t.arrivalAt u ≤ t.size + t.treeFlux := by
  rw [← sum_arrivals_eq_size_add_flux ht]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu

end DecoratedBinTree

/-! ### Finite Enumeration `𝕋_n^{(p)}`, Weights, and Tutte Recurrence -/

private def optFptLift (m p : ℕ) (S : Finset DecoratedBinTree) : Finset (Option DecoratedBinTree) :=
  if m = 0 then (if p = 0 then {none} else ∅) else S.image some

/-- The finite set `𝕋_n^{(p)}` of fully parked trees with `n` vertices and root flux `p`. -/
def fptFinset (n p : ℕ) : Finset DecoratedBinTree :=
  match n with
  | 0 => ∅
  | m + 1 =>
      (Finset.range (m + 1)).attach.biUnion fun ⟨n₁, hn₁⟩ ↦
        (Finset.range (p + 2)).biUnion fun q ↦
          (Finset.range (q + 1)).biUnion fun p₁ ↦
            have : n₁ < m + 1 := Finset.mem_range.mp hn₁
            have : m - n₁ < m + 1 := by omega
            let L := optFptLift n₁ p₁ (fptFinset n₁ p₁)
            let R := optFptLift (m - n₁) (q - p₁) (fptFinset (m - n₁) (q - p₁))
            (L ×ˢ R).image fun lr ↦ DecoratedBinTree.node (p + 1 - q) lr.1 lr.2
termination_by n

@[simp]
theorem fptFinset_zero (p : ℕ) : fptFinset 0 p = ∅ := by rw [fptFinset]

private lemma fptFinset_succ_eq (m p : ℕ) :
    fptFinset (m + 1) p =
      (Finset.range (m + 1)).biUnion fun n₁ ↦
        (Finset.range (p + 2)).biUnion fun q ↦
          (Finset.range (q + 1)).biUnion fun p₁ ↦
            ((optFptLift n₁ p₁ (fptFinset n₁ p₁)) ×ˢ
              (optFptLift (m - n₁) (q - p₁) (fptFinset (m - n₁) (q - p₁)))).image
              fun lr ↦ DecoratedBinTree.node (p + 1 - q) lr.1 lr.2 := by
  rw [fptFinset.eq_def]; ext t
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩

private lemma mem_optFptLift_iff {m p : ℕ} {S : Finset DecoratedBinTree}
    (ih : ∀ t : DecoratedBinTree, t ∈ S ↔ t.IsFullyParked ∧ t.size = m ∧ t.treeFlux = p)
    {o : Option DecoratedBinTree} :
    o ∈ optFptLift m p S ↔
      (∀ t ∈ o, t.IsFullyParked) ∧ o.elim 0 DecoratedBinTree.size = m ∧
        o.elim 0 DecoratedBinTree.treeFlux = p := by
  unfold optFptLift
  cases o with
  | none =>
    by_cases hm : m = 0
    · by_cases hp : p = 0 <;> simp [hm, hp, eq_comm]
    · simp [hm, eq_comm]
  | some t =>
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte, Option.mem_def, Option.some.injEq, Option.elim_some]
      by_cases hp : p = 0
      · simp only [hp, ↓reduceIte, Finset.mem_singleton, reduceCtorEq, false_iff, not_and]
        intro _ hsz _; exact t.size_pos.ne' hsz
      · simp only [hp, ↓reduceIte, Finset.notMem_empty, false_iff, not_and]
        intro _ hsz _; exact t.size_pos.ne' hsz
    · simp only [hm, ↓reduceIte, Finset.mem_image, Option.some.injEq, exists_eq_right, ih t,
        Option.mem_def, Option.elim_some]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun _ h ↦ h ▸ h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1 t rfl, h2, h3⟩⟩

/-- Membership in `fptFinset n p` characterizes exactly the fully parked trees of size `n` and
outgoing flux `p`. -/
theorem mem_fptFinset_iff {n p : ℕ} {t : DecoratedBinTree} :
    t ∈ fptFinset n p ↔ t.IsFullyParked ∧ t.size = n ∧ t.treeFlux = p := by
  induction n using Nat.strong_induction_on generalizing p t with
  | ind n ih =>
    cases n with
    | zero =>
      rw [fptFinset_zero]; simp only [Finset.notMem_empty, false_iff, not_and]
      intro _ hsz _; exact t.size_pos.ne' hsz
    | succ m =>
      rw [fptFinset_succ_eq]
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        Finset.mem_product, Prod.exists]
      cases t with
      | node a l r =>
        constructor
        · rintro ⟨n₁, hn₁, q, hq, p₁, hp₁, l', r', ⟨hl', hr'⟩, hEq⟩
          injection hEq with ha hl hr; subst hl hr ha
          rw [mem_optFptLift_iff (fun _ ↦ ih n₁ hn₁)] at hl'
          rw [mem_optFptLift_iff (fun _ ↦ ih (m - n₁) (by omega))] at hr'
          rcases hl' with ⟨hlfp, hlsz, hlfl⟩; rcases hr' with ⟨hrfp, hrsz, hrfl⟩
          refine ⟨(DecoratedBinTree.isFullyParked_node _ _ _).mpr ⟨hlfp, hrfp, ?_⟩, ?_, ?_⟩
          · rw [hlfl, hrfl]; omega
          · rw [DecoratedBinTree.size_node, hlsz, hrsz]; omega
          · rw [DecoratedBinTree.treeFlux_node, hlfl, hrfl]; omega
        · rintro ⟨hfp, hsz, hfl⟩
          rcases (DecoratedBinTree.isFullyParked_node _ _ _).mp hfp with ⟨hlfp, hrfp, hroot⟩
          rw [DecoratedBinTree.size_node] at hsz; rw [DecoratedBinTree.treeFlux_node] at hfl
          let n₁ := l.elim 0 DecoratedBinTree.size
          let p₁ := l.elim 0 DecoratedBinTree.treeFlux
          let p₂ := r.elim 0 DecoratedBinTree.treeFlux
          refine ⟨n₁, by omega, p₁ + p₂, by omega, p₁, by omega, l, r, ⟨?_, ?_⟩, ?_⟩
          · exact (mem_optFptLift_iff (fun _ ↦ ih n₁ (by omega))).mpr ⟨hlfp, rfl, rfl⟩
          · exact (mem_optFptLift_iff (fun _ ↦ ih (m - n₁) (by omega))).mpr
              ⟨hrfp, by omega, by omega⟩
          · congr 1; omega

/-- A tree in `fptFinset 1 p` is necessarily the single-vertex tree with `p + 1` cars. -/
@[simp]
theorem fptFinset_one (p : ℕ) :
    fptFinset 1 p = {DecoratedBinTree.node (p + 1) none none} := by
  ext t; rw [mem_fptFinset_iff, Finset.mem_singleton]
  cases t with
  | node a l r =>
    simp only [DecoratedBinTree.isFullyParked_node, DecoratedBinTree.size_node,
      DecoratedBinTree.treeFlux_node, DecoratedBinTree.node.injEq]
    constructor
    · rintro ⟨⟨_, _, hroot⟩, hsz, hfl⟩
      have hl : l = none := by
        cases l with | none => rfl | some tl => have := tl.size_pos; simp at hsz; omega
      have hr : r = none := by
        cases r with | none => rfl | some tr => have := tr.size_pos; simp at hsz; omega
      subst hl hr; simp only [Option.elim_none, add_zero] at hroot hfl
      exact ⟨by omega, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩; simp

/-- The `μ`-weight of a decorated binary tree: `∏_{u ∈ t} μ({a_u})`. -/
noncomputable def weight (μ : Measure ℕ) (t : DecoratedBinTree) : ℝ :=
  ∏ u ∈ t.vertices, μ.real {t.arrivalAt u}

theorem weight_def (μ : Measure ℕ) (t : DecoratedBinTree) :
    weight μ t = ∏ u ∈ t.vertices, μ.real {t.arrivalAt u} := by rfl

theorem weight_nonneg (μ : Measure ℕ) (t : DecoratedBinTree) : 0 ≤ weight μ t :=
  Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg

/-- Multiplicative recursion of `weight` at the root node. -/
@[simp]
theorem weight_node (μ : Measure ℕ) (a : ℕ) (l r : Option DecoratedBinTree) :
    weight μ (.node a l r) = μ.real {a} * l.elim 1 (weight μ) * r.elim 1 (weight μ) := by
  rw [weight_def, DecoratedBinTree.vertices_node,
    Finset.prod_union (DecoratedBinTree.disjoint_rootLeft_right l r),
    Finset.prod_union (DecoratedBinTree.disjoint_root_left l),
    Finset.prod_singleton, DecoratedBinTree.arrivalAt_nil]
  have hprod : ∀ (c : Bool) (o : Option DecoratedBinTree)
      (hcons : ∀ w, (DecoratedBinTree.node a l r).arrivalAt (c :: w) =
        o.elim 0 (fun s ↦ s.arrivalAt w)),
      ∏ u ∈ o.elim ∅ (fun s ↦ s.vertices.image (c :: ·)),
        μ.real {(DecoratedBinTree.node a l r).arrivalAt u} = o.elim 1 (weight μ) := by
    intro c o hcons; cases o with
    | none => simp
    | some s =>
      simp only [Option.elim_some]
      rw [Finset.prod_image (fun _ _ _ _ h ↦ List.cons_injective h)]
      simp [hcons, weight_def]
  rw [hprod false l (DecoratedBinTree.arrivalAt_cons_false a l r),
    hprod true r (DecoratedBinTree.arrivalAt_cons_true a l r)]

/-- Weighted count `c_{n, p} = ∑_{t ∈ 𝕋_n^{(p)}} w(t)` of fully parked trees of size `n` and
flux `p`. -/
noncomputable def fptCoeff (μ : Measure ℕ) (n p : ℕ) : ℝ :=
  ∑ t ∈ fptFinset n p, weight μ t

theorem fptCoeff_def (μ : Measure ℕ) (n p : ℕ) :
    fptCoeff μ n p = ∑ t ∈ fptFinset n p, weight μ t := by rfl

@[simp]
theorem fptCoeff_zero_left (μ : Measure ℕ) (p : ℕ) : fptCoeff μ 0 p = 0 := by
  simp [fptCoeff_def]

theorem fptCoeff_nonneg (μ : Measure ℕ) (n p : ℕ) : 0 ≤ fptCoeff μ n p :=
  Finset.sum_nonneg fun _ _ ↦ weight_nonneg μ _

/-- Augmented coefficient `𝐜_{n, p}` of `x^n y^p` in `𝐅(x, y) = 1 + F(x, y)`. -/
noncomputable def fptBoldCoeff (μ : Measure ℕ) (n p : ℕ) : ℝ :=
  if n = 0 ∧ p = 0 then 1 else fptCoeff μ n p

theorem fptBoldCoeff_def (μ : Measure ℕ) (n p : ℕ) :
    fptBoldCoeff μ n p = if n = 0 ∧ p = 0 then 1 else fptCoeff μ n p := by rfl

@[simp]
theorem fptBoldCoeff_zero_zero (μ : Measure ℕ) : fptBoldCoeff μ 0 0 = 1 := by
  simp [fptBoldCoeff_def]

@[simp]
theorem fptBoldCoeff_zero_succ (μ : Measure ℕ) (p : ℕ) : fptBoldCoeff μ 0 (p + 1) = 0 := by
  simp [fptBoldCoeff_def]

@[simp]
theorem fptBoldCoeff_succ (μ : Measure ℕ) (n p : ℕ) :
    fptBoldCoeff μ (n + 1) p = fptCoeff μ (n + 1) p := by simp [fptBoldCoeff_def]

theorem fptBoldCoeff_nonneg (μ : Measure ℕ) (n p : ℕ) : 0 ≤ fptBoldCoeff μ n p := by
  rw [fptBoldCoeff_def]; split_ifs <;> [exact zero_le_one; exact fptCoeff_nonneg μ n p]

private lemma sum_optFptLift_weight (μ : Measure ℕ) (m p : ℕ) :
    ∑ o ∈ optFptLift m p (fptFinset m p), o.elim 1 (weight μ) = fptBoldCoeff μ m p := by
  unfold optFptLift; rw [fptBoldCoeff_def]
  by_cases hm : m = 0
  · subst hm; by_cases hp : p = 0 <;> simp [hp]
  · simp only [hm, false_and, ↓reduceIte]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]; simp [fptCoeff_def]

/-- **Tutte's coefficient recurrence**: for `n ≥ 1` and `p ≥ 0`, decomposing a fully parked tree
at its root expresses `c_{n, p}` as a triple convolution of `𝐜` with `μ`. -/
theorem fptCoeff_tutte_recurrence (μ : Measure ℕ) {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    fptCoeff μ n p =
      ∑ n₁ ∈ Finset.range n,
        ∑ q ∈ Finset.range (p + 2),
          (∑ p₁ ∈ Finset.range (q + 1),
            fptBoldCoeff μ n₁ p₁ * fptBoldCoeff μ (n - 1 - n₁) (q - p₁)) *
          μ.real {p + 1 - q} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [fptCoeff_def, fptFinset_succ_eq]; simp only [Nat.add_sub_cancel]
  have hmem : ∀ k q o, o ∈ optFptLift k q (fptFinset k q) ↔
      (∀ t ∈ o, t.IsFullyParked) ∧ o.elim 0 DecoratedBinTree.size = k ∧
        o.elim 0 DecoratedBinTree.treeFlux = q :=
    fun k q _ ↦ mem_optFptLift_iff (fun _ ↦ mem_fptFinset_iff)
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_biUnion, Finset.sum_mul]
      · refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
        have hinj : ∀ x ∈ optFptLift n₁ p₁ (fptFinset n₁ p₁) ×ˢ
            optFptLift (m - n₁) (q - p₁) (fptFinset (m - n₁) (q - p₁)),
            ∀ y ∈ optFptLift n₁ p₁ (fptFinset n₁ p₁) ×ˢ
            optFptLift (m - n₁) (q - p₁) (fptFinset (m - n₁) (q - p₁)),
            DecoratedBinTree.node (p + 1 - q) x.1 x.2 =
              DecoratedBinTree.node (p + 1 - q) y.1 y.2 → x = y := fun _ _ _ _ hEq ↦ by
          injection hEq with _ h1 h2; exact Prod.ext h1 h2
        rw [Finset.sum_image hinj, Finset.sum_product]
        simp_rw [weight_node, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_optFptLift_weight]
        ring
      · intro p₁ _ p₂ _ hpne
        refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
        simp only [Finset.mem_image, Finset.mem_product, Prod.exists] at ht₁ ht₂
        obtain ⟨l₁, _, ⟨hl₁, _⟩, rfl⟩ := ht₁
        obtain ⟨l₂, _, ⟨hl₂, _⟩, hEq⟩ := ht₂
        injection hEq with _ hl _; rw [hl] at hl₂
        exact hpne (((hmem n₁ p₁ l₁).mp hl₁).2.2.symm.trans ((hmem n₁ p₂ l₁).mp hl₂).2.2)
    · intro q₁ hq₁ q₂ hq₂ hqne
      refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_product,
        Prod.exists] at ht₁ ht₂
      obtain ⟨_, _, _, _, _, rfl⟩ := ht₁
      obtain ⟨_, _, _, _, _, hEq⟩ := ht₂
      injection hEq with ha _ _
      have hq₁' : q₁ < p + 2 := Finset.mem_range.mp hq₁
      have hq₂' : q₂ < p + 2 := Finset.mem_range.mp hq₂
      exact hqne (by omega)
  · intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_product,
      Prod.exists] at ht₁ ht₂
    obtain ⟨_, _, p₁, _, l₁, _, ⟨hl₁, _⟩, rfl⟩ := ht₁
    obtain ⟨_, _, p₂, _, l₂, _, ⟨hl₂, _⟩, hEq⟩ := ht₂
    injection hEq with _ hl _; rw [hl] at hl₂
    exact hxy (((hmem x p₁ l₁).mp hl₁).2.1.symm.trans ((hmem y p₂ l₁).mp hl₂).2.1)

/-- Single-vertex fully parked trees with flux `p` have total weight `μ({p + 1})`. -/
@[simp]
theorem fptCoeff_one (μ : Measure ℕ) (p : ℕ) : fptCoeff μ 1 p = μ.real {p + 1} := by
  rw [fptCoeff_def, fptFinset_one, Finset.sum_singleton, weight_node]; simp

/-- Two-vertex fully parked trees with zero flux have total weight
`2 * (μ({2}) * μ({0}) + μ({1})^2)`. -/
theorem fptCoeff_two_zero (μ : Measure ℕ) :
    fptCoeff μ 2 0 = 2 * (μ.real {2} * μ.real {0} + μ.real {1} ^ 2) := by
  rw [fptCoeff_tutte_recurrence μ (by omega) 0]; simp [Finset.sum_range_succ]; ring

/-- Counterexample to the printed `x^2 y^0` coefficient `2(μ_2 + μ_1^2)` in Section 3.1: on the
non-degenerate probability measure `(27/28) δ_0 + (1/28) δ_2`, `fptCoeff μ 2 0 = 27/392` whereas
`2 * (μ({2}) + μ({1})^2) = 1/14`. -/
theorem fptCoeff_two_zero_counterexample :
    ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧ μ.real {0} + μ.real {1} < 1 ∧
      fptCoeff μ 2 0 ≠ 2 * (μ.real {2} + μ.real {1} ^ 2) := by
  let μ : Measure ℕ :=
    ENNReal.ofReal (27 / 28 : ℝ) • Measure.dirac 0 + ENNReal.ofReal (1 / 28 : ℝ) • Measure.dirac 2
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  have h0 : μ.real {0} = 27 / 28 := by
    simp only [μ, measureReal_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    norm_num
  have h1 : μ.real {1} = 0 := by simp [μ, measureReal_def]
  have h2 : μ.real {2} = 1 / 28 := by
    simp only [μ, measureReal_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    norm_num
  refine ⟨μ, hprob, by linarith, ?_⟩
  rw [fptCoeff_two_zero, h0, h1, h2]
  norm_num

/-- Two-vertex fully parked trees with flux `1` have total weight
`2 * (μ({3}) * μ({0}) + 2 * μ({1}) * μ({2}))`. -/
theorem fptCoeff_two_one (μ : Measure ℕ) :
    fptCoeff μ 2 1 = 2 * (μ.real {3} * μ.real {0} + 2 * μ.real {1} * μ.real {2}) := by
  rw [fptCoeff_tutte_recurrence μ (by omega) 1]; simp [Finset.sum_range_succ]; ring

/-- Counterexample to the printed `x^2 y^1` coefficient `2(μ_3 + 2 μ_1 μ_2)` in Section 3.1: on
the non-degenerate probability measure `(8/9) δ_0 + (1/9) δ_3`, `fptCoeff μ 2 1 = 16/81` whereas
`2 * (μ({3}) + 2 * μ({1}) * μ({2})) = 2/9`. -/
theorem fptCoeff_two_one_counterexample :
    ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧ μ.real {0} + μ.real {1} < 1 ∧
      fptCoeff μ 2 1 ≠ 2 * (μ.real {3} + 2 * μ.real {1} * μ.real {2}) := by
  let μ : Measure ℕ :=
    ENNReal.ofReal (8 / 9 : ℝ) • Measure.dirac 0 + ENNReal.ofReal (1 / 9 : ℝ) • Measure.dirac 3
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  have h0 : μ.real {0} = 8 / 9 := by
    simp only [μ, measureReal_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    norm_num
  have h1 : μ.real {1} = 0 := by simp [μ, measureReal_def]
  have h2 : μ.real {2} = 0 := by simp [μ, measureReal_def]
  have h3 : μ.real {3} = 1 / 9 := by
    simp only [μ, measureReal_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    norm_num
  refine ⟨μ, hprob, by linarith, ?_⟩
  rw [fptCoeff_two_one, h0, h1, h2, h3]
  norm_num

/-! ### Binary `0/k` Combinatorial Weight Factorization -/

/-- For `k ≥ 1`, any zero-flux fully parked tree `t ∈ 𝕋_n^{(0)}` whose arrivals all lie in `{0, k}`
has size divisible by `k` and weight `μ({0})^(n - n / k) * μ({k})^(n / k)`. -/
theorem weight_of_binary0k (μ : Measure ℕ) {n k : ℕ} (hk : 1 ≤ k) {t : DecoratedBinTree}
    (ht : t ∈ fptFinset n 0) (hbin : ∀ u ∈ t.vertices, t.arrivalAt u = 0 ∨ t.arrivalAt u = k) :
    k ∣ n ∧ weight μ t = (μ.real {0}) ^ (n - n / k) * (μ.real {k}) ^ (n / k) := by
  obtain ⟨hfp, hsz, hfl⟩ := mem_fptFinset_iff.mp ht
  let s_k : Finset (List Bool) := t.vertices.filter fun u ↦ t.arrivalAt u = k
  let s_0 : Finset (List Bool) := t.vertices.filter fun u ↦ t.arrivalAt u ≠ k
  have hsum_arr : ∑ u ∈ t.vertices, t.arrivalAt u = n := by
    rw [DecoratedBinTree.sum_arrivals_eq_size_add_flux hfp, hsz, hfl, add_zero]
  have hsum_k : ∑ u ∈ t.vertices, t.arrivalAt u = s_k.card * k := by
    rw [← Finset.sum_filter_add_sum_filter_not t.vertices (fun u ↦ t.arrivalAt u = k)]
    have h1 : ∑ u ∈ s_k, t.arrivalAt u = s_k.card * k := by
      rw [Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2, Finset.sum_const,
        smul_eq_mul]
    have h2 : ∑ u ∈ s_0, t.arrivalAt u = 0 := Finset.sum_eq_zero fun u hu ↦
      (hbin u (Finset.mem_filter.mp hu).1).resolve_right (Finset.mem_filter.mp hu).2
    exact (congrArg₂ (· + ·) h1 h2).trans (add_zero _)
  have hn_eq : n = s_k.card * k := hsum_arr.symm.trans hsum_k
  have hcard_k : s_k.card = n / k := by rw [hn_eq, Nat.mul_div_cancel _ hk]
  have hcard_0 : s_0.card = n - n / k := by
    have hadd : s_k.card + s_0.card = n := by
      simpa [s_k, s_0, DecoratedBinTree.card_vertices, hsz] using
        Finset.card_filter_add_card_filter_not (s := t.vertices) (p := fun u ↦ t.arrivalAt u = k)
    omega
  refine ⟨⟨s_k.card, by rw [hn_eq, mul_comm]⟩, ?_⟩
  rw [weight_def, ← Finset.prod_filter_mul_prod_filter_not t.vertices (fun u ↦ t.arrivalAt u = k)]
  have hp_k : ∏ u ∈ s_k, μ.real {t.arrivalAt u} = (μ.real {k}) ^ (n / k) := by
    rw [Finset.prod_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2],
      Finset.prod_const, hcard_k]
  have hp_0 : ∏ u ∈ s_0, μ.real {t.arrivalAt u} = (μ.real {0}) ^ (n - n / k) := by
    rw [Finset.prod_congr rfl fun u hu ↦ by
      rw [(hbin u (Finset.mem_filter.mp hu).1).resolve_right (Finset.mem_filter.mp hu).2],
      Finset.prod_const, hcard_0]
  exact (congrArg₂ (· * ·) hp_k hp_0).trans (mul_comm _ _)

/-- Counterexample to the swapped exponents `μ_0^{n/k} μ_k^{n - n/k}` printed in the binary `0/k`
combinatorial counting remark (Section 5.3): for `k = 3`, `n = 3`, and
`μ = (8/9) δ_0 + (1/9) δ_3`, a zero-flux `0/3` fully parked tree of size `3` has weight `64/729`
whereas `μ_0^{3/3} μ_3^{3 - 3/3} = 8/729`. -/
theorem weight_of_binary0k_counterexample :
    ∃ (μ : Measure ℕ) (t : DecoratedBinTree),
      IsProbabilityMeasure μ ∧ μ.real {0} + μ.real {1} < 1 ∧
      t ∈ fptFinset 3 0 ∧ (∀ u ∈ t.vertices, t.arrivalAt u = 0 ∨ t.arrivalAt u = 3) ∧
      weight μ t ≠ (μ.real {0}) ^ (3 / 3) * (μ.real {3}) ^ (3 - 3 / 3) := by
  let μ : Measure ℕ :=
    ENNReal.ofReal (8 / 9 : ℝ) • Measure.dirac 0 + ENNReal.ofReal (1 / 9 : ℝ) • Measure.dirac 3
  let root3 : DecoratedBinTree := .node 3 none none
  let t : DecoratedBinTree := .node 0 (some (.node 0 (some root3) none)) none
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  have h0 : μ.real {0} = 8 / 9 := by
    simp only [μ, measureReal_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    norm_num
  have h1 : μ.real {1} = 0 := by simp [μ, measureReal_def]
  have h3 : μ.real {3} = 1 / 9 := by
    simp only [μ, measureReal_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    norm_num
  have ht : t ∈ fptFinset 3 0 := by
    rw [mem_fptFinset_iff]
    simp [t, root3]
  have hbin : ∀ u ∈ t.vertices, t.arrivalAt u = 0 ∨ t.arrivalAt u = 3 := by
    intro u hu
    have hverts : t.vertices = {[], [false], [false, false]} := by decide
    rw [hverts] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> simp [t, root3]
  refine ⟨μ, t, hprob, by linarith, ht, hbin, ?_⟩
  rw [(weight_of_binary0k μ (by omega : 1 ≤ 3) ht hbin).2, h0, h3]
  norm_num

end Papers.arxiv_2205_15932
