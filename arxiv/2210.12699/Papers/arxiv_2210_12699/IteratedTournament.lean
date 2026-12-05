module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Steiner, "Subdigraphs of prescribed
   size and out‐degree", arXiv:2210.12699, https://arxiv.org/abs/2210.12699v1, DOI:
   https://doi.org/10.1002/jgt.23016. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Subgraph

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Iterated Tournament Construction and Induced Subdigraph Minimum Out-Degree Bound

This module formalizes the recursive construction of the `3 ^ k`-vertex regular tournaments
`steinerTournament k` (`(T_k)_{k ≥ 0}`) and proves under standard Lean axioms that every induced
subdigraph of `steinerTournament k` on at most `(3 ^ k - 1) / 2` vertices has minimum out-degree at
most `((3 ^ k - 1) / 2 - k) / 2`, together with exact tightness of this bound for all `k ≥ 0`.

1. **Iterated tournament construction (`steinerTournament`, `steinerPart`)**:
   - `steinerTournament 0 = ⊥` on `Fin 0 → Fin 3` (`1` vertex) and `steinerTournament (k + 1)` on
     `Fin (k + 1) → Fin 3` placing copies of `steinerTournament k` on the three coordinate fibers
     `steinerPart k 0`, `steinerPart k 1`, `steinerPart k 2` (`A_k, B_k, C_k`) with all cross-part
     arcs directed along `0 → 1 → 2 → 0`.
   - Induced-part isomorphism `steinerPartIso` (`Fin.cons i`) and cyclic part-rotating automorphism
     `steinerShiftIso` (`u ↦ Fin.cons (u 0 + c) (Fin.tail u)`).
2. **Tournament structure, exact regularity, and parity identities**:
   - `isTournament_steinerTournament`, `outDegree_steinerTournament`, `inDegree_steinerTournament`,
     `outDegree_steinerTournament_real`, and `minOutDegree_steinerTournament`, showing every vertex
     of `steinerTournament k` has out-degree and in-degree `(3 ^ k - 1) / 2`.
   - Exact divisibility `two_mul_le_three_pow_sub_one` (`2 * k ≤ 3 ^ k - 1`) and
     `even_half_three_pow_sub_one_sub` (`2 ∣ (3 ^ k - 1) / 2 - k`), ensuring the natural-number and
     real-valued bounds `(((3 ^ k - 1) / 2 - k) / 2 : ℝ) = (((3 : ℝ) ^ k - 1) / 2 - k) / 2` agree
     without rounding gap.
3. **Induced subdigraph minimum out-degree bound**:
   - Loopless vertex-addition bound `induce_minOutDegree_le_add_ncard_sub`: adding `|Y| - |S|`
     vertices to `S ⊆ Y` increases `minOutDegree` of an induced subdigraph by at most `|Y| - |S|`.
   - Positive-fibers formula `induce_minOutDegree_steinerTournament_succ_eq_min`: when all three
     fibers `X ∩ steinerPart k i` are nonempty, the minimum out-degree of
     `(steinerTournament (k + 1)).induce X` equals the minimum over `i ∈ {0, 1, 2}` of the fiber
     induced minimum out-degree plus the next fiber's size.
   - Inductive upper bounds `induce_minOutDegree_steinerTournament_le`,
     `induce_minOutDegree_steinerTournament_le_real`,
     `induceSubgraph_minOutDegree_steinerTournament_le_real`, and the `Fin (3 ^ k)` formulation
     `exists_tournament_pow_three_induce_minOutDegree_le`.
4. **Exact tightness for all `k ≥ 0` and concrete benchmark at `k = 3`**:
   - Explicit extremal subset family `steinerTightSet k` (mutually constructed with
     `steinerUpperSet k`) of cardinality `(3 ^ k - 1) / 2` achieving minimum out-degree exactly
     `((3 ^ k - 1) / 2 - k) / 2`, plus the `27`-vertex benchmark at `k = 3` (`outDegree = 13`,
     `|X| = 13`, `minOutDegree = 5`).

## Main declarations

- `Papers.arxiv_2210_12699.steinerTournament`,
  `Papers.arxiv_2210_12699.steinerPart`,
  `Papers.arxiv_2210_12699.steinerPartIso`,
  `Papers.arxiv_2210_12699.steinerShiftIso`
- `Papers.arxiv_2210_12699.isTournament_steinerTournament`,
  `Papers.arxiv_2210_12699.outDegree_steinerTournament`,
  `Papers.arxiv_2210_12699.inDegree_steinerTournament`,
  `Papers.arxiv_2210_12699.outDegree_steinerTournament_real`,
  `Papers.arxiv_2210_12699.minOutDegree_steinerTournament`
- `Papers.arxiv_2210_12699.induce_minOutDegree_le_add_ncard_sub`,
  `Papers.arxiv_2210_12699.induce_minOutDegree_steinerTournament_succ_eq_min`,
  `Papers.arxiv_2210_12699.induce_minOutDegree_steinerTournament_le`,
  `Papers.arxiv_2210_12699.induce_minOutDegree_steinerTournament_le_real`,
  `Papers.arxiv_2210_12699.induceSubgraph_minOutDegree_steinerTournament_le_real`,
  `Papers.arxiv_2210_12699.exists_tournament_pow_three_induce_minOutDegree_le`,
  `Papers.arxiv_2210_12699.exists_tournament_pow_three_induceSubgraph_minOutDegree_le`
- `Papers.arxiv_2210_12699.steinerTightSet`,
  `Papers.arxiv_2210_12699.steinerUpperSet`,
  `Papers.arxiv_2210_12699.ncard_steinerTightSet`,
  `Papers.arxiv_2210_12699.induceSubgraph_minOutDegree_steinerTightSet`,
  `Papers.arxiv_2210_12699.induce_minOutDegree_steinerTightSet`,
  `Papers.arxiv_2210_12699.induce_minOutDegree_steinerTightSet_real`,
  `Papers.arxiv_2210_12699.steinerTournament_three_benchmark`

## Source correspondence

- `main.tex` (`arXiv:2210.12699v1`):
  - Section 2, recursive construction of `(T_k)_{k ≥ 0}` (lines 112–118): `steinerTournament`,
    `steinerPart`, `steinerPartIso`, `steinerShiftIso`, `isTournament_steinerTournament`,
    `outDegree_steinerTournament`, `inDegree_steinerTournament`,
    `outDegree_steinerTournament_real`, `minOutDegree_steinerTournament`.
  - Section 2, `\label{thm:main}` and its inductive proof (lines 103–105, 120–147):
    `induce_minOutDegree_le_add_ncard_sub` (vertex-addition estimate, line 135),
    `induce_minOutDegree_steinerTournament_succ_eq_min` (positive-fibers formula, line 128),
    `induce_minOutDegree_steinerTournament_le`, `induce_minOutDegree_steinerTournament_le_real`,
    `induceSubgraph_minOutDegree_steinerTournament_le_real`, and
    `exists_tournament_pow_three_induce_minOutDegree_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_12699

open Finset Function

private lemma finCons_injective (k : ℕ) (i : Fin 3) :
    Injective (Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) i) := fun _ _ h ↦ by
  have ht := congrArg Fin.tail h; rwa [Fin.tail_cons, Fin.tail_cons] at ht

private lemma fin3_eq_zero_or_one_or_two (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma fin3_add_one_ne_self (i : Fin 3) : i + 1 ≠ i := by fin_cases i <;> decide

private lemma fin3_dichotomy {a b : Fin 3} (hne : a ≠ b) : b = a + 1 ↔ a ≠ b + 1 := by
  fin_cases a <;> fin_cases b <;> simp at hne ⊢

private lemma minOutDegree_fintype_congr {V : Type*} (D : Digraph V) (inst₁ inst₂ : Fintype V) :
    @Digraph.minOutDegree V inst₁ D = @Digraph.minOutDegree V inst₂ D := by
  rw [@Digraph.minOutDegree_def V inst₁, @Digraph.minOutDegree_def V inst₂]
  have hfun : @Digraph.outDegree V inst₁ D = @Digraph.outDegree V inst₂ D :=
    funext fun v ↦ by rw [@Digraph.outDegree_def V inst₁, @Digraph.outDegree_def V inst₂]
  rw [hfun]

private lemma induce_minOutDegree_eq_of_set_eq {V : Type*} (D : Digraph V) {S₁ S₂ : Set V}
    [inst₁ : Fintype S₁] [inst₂ : Fintype S₂] (h : S₁ = S₂) :
    @Digraph.minOutDegree S₁ inst₁ (D.induce S₁) =
      @Digraph.minOutDegree S₂ inst₂ (D.induce S₂) := by
  subst h; exact minOutDegree_fintype_congr (D.induce S₁) inst₁ inst₂

private lemma induce_empty_minOutDegree {V : Type*} (D : Digraph V) [inst : Fintype (∅ : Set V)] :
    @Digraph.minOutDegree (∅ : Set V) inst (D.induce ∅) = 0 := by
  have : IsEmpty (∅ : Set V) := Set.isEmpty_coe_sort.mpr rfl
  rw [@Digraph.minOutDegree_def (∅ : Set V) inst, Set.range_eq_empty, Nat.sInf_empty]

/-! ### 1. Iterated Tournament Construction and Fiber Symmetries -/

section Construction

/-- The recursively constructed tournament `T_k` on vertex type `Fin k → Fin 3` (`3 ^ k` vertices):
at `k = 0`, `steinerTournament 0 = ⊥` on the singleton `Fin 0 → Fin 3`; at `k + 1`, vertices are
partitioned by their head coordinate `u 0 : Fin 3` into three copies of `steinerTournament k` with
all cross-part arcs directed from `i` to `i + 1` modulo `3`. -/
def steinerTournament : ∀ k : ℕ, Digraph (Fin k → Fin 3)
  | 0 => ⊥
  | k + 1 =>
    { Adj := fun u v ↦
        (u 0 = v 0 ∧ (steinerTournament k).Adj (Fin.tail u) (Fin.tail v)) ∨ v 0 = u 0 + 1 }

@[simp] theorem steinerTournament_zero : steinerTournament 0 = ⊥ := by rfl

/-- Recursive unfolding of `steinerTournament (k + 1)`. -/
lemma steinerTournament_succ_def (k : ℕ) :
    steinerTournament (k + 1) =
      { Adj := fun u v ↦
          (u 0 = v 0 ∧ (steinerTournament k).Adj (Fin.tail u) (Fin.tail v)) ∨ v 0 = u 0 + 1 } := by
  rfl

@[simp, grind =] theorem steinerTournament_succ_adj (k : ℕ) (u v : Fin (k + 1) → Fin 3) :
    (steinerTournament (k + 1)).Adj u v ↔
      (u 0 = v 0 ∧ (steinerTournament k).Adj (Fin.tail u) (Fin.tail v)) ∨ v 0 = u 0 + 1 :=
  .rfl

/-- The `i`-th coordinate part `{u | u 0 = i}` (`i : Fin 3`) of `steinerTournament (k + 1)`,
representing the three vertex classes `A_k, B_k, C_k` for `i = 0, 1, 2`. -/
def steinerPart (k : ℕ) (i : Fin 3) : Set (Fin (k + 1) → Fin 3) := {u | u 0 = i}

lemma steinerPart_def (k : ℕ) (i : Fin 3) : steinerPart k i = {u | u 0 = i} := by rfl

@[simp, grind =] theorem mem_steinerPart_iff {k : ℕ} {i : Fin 3} {u : Fin (k + 1) → Fin 3} :
    u ∈ steinerPart k i ↔ u 0 = i := .rfl

/-- Distinct coordinate parts `steinerPart k i` and `steinerPart k j` (`i ≠ j`) are disjoint. -/
theorem disjoint_steinerPart (k : ℕ) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (steinerPart k i) (steinerPart k j) :=
  Set.disjoint_left.mpr fun _ hui huj ↦ hij (hui.symm.trans huj)

/-- Pairwise disjointness of `steinerPart k 0`, `steinerPart k 1`, and `steinerPart k 2`. -/
theorem pairwise_disjoint_steinerPart (k : ℕ) :
    Pairwise (fun i j : Fin 3 ↦ Disjoint (steinerPart k i) (steinerPart k j)) :=
  fun _ _ hij ↦ disjoint_steinerPart k hij

/-- The three coordinate parts `steinerPart k i` (`i : Fin 3`) cover `Fin (k + 1) → Fin 3`. -/
theorem iUnion_steinerPart (k : ℕ) : (⋃ i : Fin 3, steinerPart k i) = Set.univ :=
  Set.eq_univ_of_forall fun u ↦ Set.mem_iUnion.mpr ⟨u 0, rfl⟩

/-- Every vertex of `steinerPart k i` dominates every vertex of `steinerPart k (i + 1)` in
`steinerTournament (k + 1)`. -/
theorem adj_of_mem_steinerPart_succ {k : ℕ} {i : Fin 3} {u v : Fin (k + 1) → Fin 3}
    (hu : u ∈ steinerPart k i) (hv : v ∈ steinerPart k (i + 1)) :
    (steinerTournament (k + 1)).Adj u v :=
  .inr (hv.trans (congrArg (· + 1) hu.symm))

/-- No arc of `steinerTournament (k + 1)` goes backward from `steinerPart k (i + 1)` to
`steinerPart k i`. -/
theorem not_adj_of_mem_steinerPart_succ {k : ℕ} {i : Fin 3} {u v : Fin (k + 1) → Fin 3}
    (hv : v ∈ steinerPart k i) (hu : u ∈ steinerPart k (i + 1)) :
    ¬ (steinerTournament (k + 1)).Adj u v := by
  rw [steinerTournament_succ_adj]; rw [mem_steinerPart_iff] at hu hv; rw [hu, hv]
  rintro (⟨h1, _⟩ | h2)
  · exact fin3_add_one_ne_self i h1
  · revert h2; fin_cases i <;> decide

/-- Within the same part `steinerPart k i`, adjacency in `steinerTournament (k + 1)` coincides with
adjacency of tails in `steinerTournament k`. -/
theorem adj_steinerTournament_succ_iff_of_mem_steinerPart {k : ℕ} {i : Fin 3}
    {u v : Fin (k + 1) → Fin 3} (hu : u ∈ steinerPart k i) (hv : v ∈ steinerPart k i) :
    (steinerTournament (k + 1)).Adj u v ↔ (steinerTournament k).Adj (Fin.tail u) (Fin.tail v) := by
  rw [steinerTournament_succ_adj, hu, hv]
  exact ⟨fun h ↦ h.elim And.right (fun h1 ↦ (fin3_add_one_ne_self i h1.symm).elim),
    fun h ↦ .inl ⟨rfl, h⟩⟩

/-- Canonical digraph isomorphism from `steinerTournament k` onto the subdigraph of
`steinerTournament (k + 1)` induced on `steinerPart k i`, embedding `w` as `Fin.cons i w`. -/
def steinerPartIso (k : ℕ) (i : Fin 3) :
    (steinerTournament k).Iso ((steinerTournament (k + 1)).induce (steinerPart k i)) where
  toFun w := ⟨Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) i w,
    Fin.cons_zero (α := fun _ : Fin (k + 1) ↦ Fin 3) i w⟩
  invFun u := Fin.tail u.1
  left_inv w := by exact Fin.tail_cons (α := fun _ : Fin (k + 1) ↦ Fin 3) i w
  right_inv u := by
    apply Subtype.ext
    have hcons : Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) (u.1 0) (Fin.tail u.1) = u.1 :=
      Fin.cons_self_tail u.1
    rwa [u.2] at hcons
  map_rel_iff' := by
    intro w₁ w₂; dsimp only [Equiv.coe_fn_mk]
    rw [Digraph.induce_adj,
      adj_steinerTournament_succ_iff_of_mem_steinerPart
        (Fin.cons_zero (α := fun _ : Fin (k + 1) ↦ Fin 3) i w₁)
        (Fin.cons_zero (α := fun _ : Fin (k + 1) ↦ Fin 3) i w₂),
      Fin.tail_cons, Fin.tail_cons]

@[simp] theorem steinerPartIso_apply_coe (k : ℕ) (i : Fin 3) (w : Fin k → Fin 3) :
    ((steinerPartIso k i w : steinerPart k i) : Fin (k + 1) → Fin 3) =
      Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) i w := by rfl

@[simp] theorem steinerPartIso_symm_apply (k : ℕ) (i : Fin 3) (u : steinerPart k i) :
    (steinerPartIso k i).symm u = Fin.tail u.1 := by rfl

/-- Each coordinate part `steinerPart k i` has cardinality `3 ^ k`. -/
theorem ncard_steinerPart (k : ℕ) (i : Fin 3) : (steinerPart k i).ncard = 3 ^ k := by
  have himg : steinerPart k i = Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) i '' Set.univ := by
    ext u; simp only [mem_steinerPart_iff, Set.mem_image, Set.mem_univ, true_and]
    refine ⟨fun hu ↦ ⟨Fin.tail u, ?_⟩,
      fun ⟨w, hw⟩ ↦ hw ▸ Fin.cons_zero (α := fun _ : Fin (k + 1) ↦ Fin 3) i w⟩
    have hcons : Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) (u 0) (Fin.tail u) = u :=
      Fin.cons_self_tail u
    rwa [hu] at hcons
  rw [himg, Set.ncard_image_of_injective _ (finCons_injective k i), Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Cyclic coordinate-rotating automorphism of `steinerTournament (k + 1)`, shifting the head
coordinate by `c : Fin 3` via `u ↦ Fin.cons (u 0 + c) (Fin.tail u)`. -/
def steinerShiftIso (k : ℕ) (c : Fin 3) :
    (steinerTournament (k + 1)).Iso (steinerTournament (k + 1)) where
  toFun u := Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) (u 0 + c) (Fin.tail u)
  invFun u := Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) (u 0 - c) (Fin.tail u)
  left_inv u := by simp [Fin.cons_self_tail]
  right_inv u := by simp [Fin.cons_self_tail]
  map_rel_iff' := by
    intro u v; dsimp only [Equiv.coe_fn_mk]
    simp only [steinerTournament_succ_adj, Fin.cons_zero, Fin.tail_cons]
    refine or_congr (and_congr_left' ⟨add_right_cancel, fun h ↦ congrArg (· + c) h⟩) ?_
    exact ⟨fun h ↦ add_right_cancel (h.trans (add_right_comm (u 0) c 1)),
      fun h ↦ by rw [h, add_right_comm]⟩

@[simp] theorem steinerShiftIso_apply (k : ℕ) (c : Fin 3) (u : Fin (k + 1) → Fin 3) :
    steinerShiftIso k c u =
      Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) (u 0 + c) (Fin.tail u) := by rfl

@[simp] theorem steinerShiftIso_symm_apply (k : ℕ) (c : Fin 3) (u : Fin (k + 1) → Fin 3) :
    (steinerShiftIso k c).symm u =
      Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) (u 0 - c) (Fin.tail u) := by rfl

/-- Applying `steinerShiftIso k c` maps `steinerPart k i` onto `steinerPart k (i + c)`. -/
theorem image_steinerShiftIso_steinerPart (k : ℕ) (c i : Fin 3) :
    steinerShiftIso k c '' steinerPart k i = steinerPart k (i + c) := by
  ext u; simp only [Set.mem_image, mem_steinerPart_iff]
  refine ⟨by rintro ⟨w, rfl, rfl⟩; simp,
    fun hu ↦ ⟨(steinerShiftIso k c).symm u, by simp [hu], (steinerShiftIso k c).apply_symm_apply u⟩⟩

/-- Decomposition of any vertex set `X ⊆ Fin (k + 1) → Fin 3` as the union of its three part
intersections, together with additivity of `Set.ncard`. -/
theorem ncard_eq_sum_steinerPart (k : ℕ) (X : Set (Fin (k + 1) → Fin 3)) :
    X.ncard = (X ∩ steinerPart k 0).ncard + (X ∩ steinerPart k 1).ncard +
      (X ∩ steinerPart k 2).ncard := by
  have hdisj01 : Disjoint (X ∩ steinerPart k 0) (X ∩ steinerPart k 1) :=
    (disjoint_steinerPart k (by decide)).mono Set.inter_subset_right Set.inter_subset_right
  have hdisj01_2 :
      Disjoint ((X ∩ steinerPart k 0) ∪ (X ∩ steinerPart k 1)) (X ∩ steinerPart k 2) :=
    Disjoint.union_left
      ((disjoint_steinerPart k (by decide)).mono Set.inter_subset_right Set.inter_subset_right)
      ((disjoint_steinerPart k (by decide)).mono Set.inter_subset_right Set.inter_subset_right)
  have hunion : (X ∩ steinerPart k 0) ∪ (X ∩ steinerPart k 1) ∪ (X ∩ steinerPart k 2) = X := by
    ext u; simp only [Set.mem_union, Set.mem_inter_iff, mem_steinerPart_iff]
    refine ⟨fun h ↦ ?_, fun hu ↦ ?_⟩
    · rcases h with (⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩ <;> exact hu
    · rcases fin3_eq_zero_or_one_or_two (u 0) with h0 | h1 | h2
      exacts [.inl (.inl ⟨hu, h0⟩), .inl (.inr ⟨hu, h1⟩), .inr ⟨hu, h2⟩]
  conv_lhs => rw [← hunion]
  rw [Set.ncard_union_eq hdisj01_2 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hdisj01 (Set.toFinite _) (Set.toFinite _)]

end Construction

/-! ### 2. Tournament Property, Regularity, and Arithmetic Identities -/

section RegularityAndArithmetic

private lemma card_steinerVerts (k : ℕ) : Fintype.card (Fin k → Fin 3) = 3 ^ k := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private lemma odd_three_pow (k : ℕ) : 2 * ((3 ^ k - 1) / 2) + 1 = 3 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => have := @Nat.pow_succ' 3 k; omega

/-- Arithmetic inequality `2 * k ≤ 3 ^ k - 1` for every `k : ℕ`. -/
theorem two_mul_le_three_pow_sub_one (k : ℕ) : 2 * k ≤ 3 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    have := @Nat.pow_succ' 3 k; omega

/-- Exact parity divisibility `2 ∣ (3 ^ k - 1) / 2 - k` for every `k : ℕ`. -/
theorem even_half_three_pow_sub_one_sub (k : ℕ) : 2 ∣ (3 ^ k - 1) / 2 - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    have hodd := odd_three_pow k
    have h2k := two_mul_le_three_pow_sub_one k
    have := @Nat.pow_succ' 3 k
    exact ⟨m + (3 ^ k - 1) / 2, by omega⟩

/-- Exact real-cast identity `(((3 ^ k - 1) / 2 : ℕ) : ℝ) = ((3 : ℝ) ^ k - 1) / 2`. -/
theorem cast_half_three_pow_sub_one (k : ℕ) :
    (((3 ^ k - 1) / 2 : ℕ) : ℝ) = ((3 : ℝ) ^ k - 1) / 2 := by
  have hodd : (2 : ℝ) * (((3 ^ k - 1) / 2 : ℕ) : ℝ) + 1 = (3 : ℝ) ^ k := by
    exact_mod_cast odd_three_pow k
  linarith

/-- Exact real-cast identity for the upper bound `((3 ^ k - 1) / 2 - k) / 2`. -/
theorem cast_steinerBound (k : ℕ) :
    ((((3 ^ k - 1) / 2 - k) / 2 : ℕ) : ℝ) = (((3 : ℝ) ^ k - 1) / 2 - (k : ℝ)) / 2 := by
  obtain ⟨m, hm⟩ := even_half_three_pow_sub_one_sub k
  have h2k := two_mul_le_three_pow_sub_one k
  have hdiv : ((3 ^ k - 1) / 2 - k) / 2 = m := by omega
  have hm_nat : (3 ^ k - 1) / 2 = 2 * m + k := by omega
  have hcast : (((3 ^ k - 1) / 2 : ℕ) : ℝ) = 2 * (m : ℝ) + (k : ℝ) := by exact_mod_cast hm_nat
  rw [hdiv, ← cast_half_three_pow_sub_one k, hcast]
  ring

/-- For every `k : ℕ`, `steinerTournament k` is a tournament on `Fin k → Fin 3`. -/
theorem isTournament_steinerTournament (k : ℕ) : (steinerTournament k).IsTournament := by
  induction k with
  | zero =>
    rw [steinerTournament_zero, Digraph.isTournament_iff_isLoopless_and_forall_ne]
    exact ⟨Digraph.isLoopless_bot, fun u v hne ↦ (hne (Subsingleton.elim u v)).elim⟩
  | succ k ih =>
    rw [Digraph.isTournament_iff_isLoopless_and_forall_ne] at ih ⊢
    rcases ih with ⟨hloop, hdich⟩
    refine ⟨fun v hv ↦ ?_, fun u v hne ↦ ?_⟩
    · rw [steinerTournament_succ_adj] at hv
      exact hv.elim (fun h ↦ hloop (Fin.tail v) h.2) (fun h ↦ fin3_add_one_ne_self (v 0) h.symm)
    · simp only [steinerTournament_succ_adj]
      by_cases h0 : u 0 = v 0
      · have htail_ne : Fin.tail u ≠ Fin.tail v := fun ht ↦
          hne (by rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail v, h0, ht])
        have hn1 : v 0 ≠ v 0 + 1 := (fin3_add_one_ne_self (v 0)).symm
        rw [h0]; simp only [true_and]
        exact ⟨fun h h' ↦ h'.elim ((hdich htail_ne).mp (h.resolve_right hn1)) hn1,
          fun h ↦ .inl ((hdich htail_ne).mpr fun hvu ↦ h (.inl hvu))⟩
      · simp [h0, Ne.symm h0, fin3_dichotomy h0]

/-- Explicit out-neighborhood decomposition in `steinerTournament (k + 1)`: the out-neighbors of
`v` consist of its intra-part out-neighbors disjointly united with `steinerPart k (v 0 + 1)`. -/
theorem outNeighborSet_steinerTournament_succ (k : ℕ) (v : Fin (k + 1) → Fin 3) :
    (steinerTournament (k + 1)).outNeighborSet v =
      Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) (v 0) ''
          (steinerTournament k).outNeighborSet (Fin.tail v) ∪
        steinerPart k (v 0 + 1) := by
  ext u
  simp only [Digraph.mem_outNeighborSet_iff, steinerTournament_succ_adj, Set.mem_union,
    Set.mem_image, mem_steinerPart_iff]
  refine or_congr ⟨fun ⟨h0, hadj⟩ ↦ ⟨Fin.tail u, hadj, ?_⟩, ?_⟩ .rfl
  · have hcons : Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) (u 0) (Fin.tail u) = u :=
      Fin.cons_self_tail u
    rwa [← h0] at hcons
  · rintro ⟨w, hadj, rfl⟩
    exact ⟨(Fin.cons_zero (α := fun _ : Fin (k + 1) ↦ Fin 3) (v 0) w).symm, by simpa using hadj⟩

/-- Every vertex of `steinerTournament k` has out-degree `(3 ^ k - 1) / 2`. -/
theorem outDegree_steinerTournament (k : ℕ) (v : Fin k → Fin 3) :
    (steinerTournament k).outDegree v = (3 ^ k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Digraph.outDegree_def, outNeighborSet_steinerTournament_succ]
    let S₁ : Set (Fin (k + 1) → Fin 3) :=
      Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) (v 0) ''
        (steinerTournament k).outNeighborSet (Fin.tail v)
    have hsub₁ : S₁ ⊆ steinerPart k (v 0) := by rintro _ ⟨w, -, rfl⟩; simp
    have hdisj : Disjoint S₁ (steinerPart k (v 0 + 1)) :=
      (disjoint_steinerPart k (fin3_add_one_ne_self (v 0)).symm).mono_left hsub₁
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (finCons_injective k (v 0)), ← Digraph.outDegree_def,
      ih (Fin.tail v), ncard_steinerPart]
    have := odd_three_pow k; have := @Nat.pow_succ' 3 k; omega

/-- Every vertex of `steinerTournament k` has in-degree `(3 ^ k - 1) / 2`. -/
theorem inDegree_steinerTournament (k : ℕ) (v : Fin k → Fin 3) :
    (steinerTournament k).inDegree v = (3 ^ k - 1) / 2 := by
  have hsum := (isTournament_steinerTournament k).outDegree_add_inDegree v
  rw [outDegree_steinerTournament, card_steinerVerts] at hsum
  have := odd_three_pow k; omega

/-- Real-valued out-degree formula for `steinerTournament k`. -/
theorem outDegree_steinerTournament_real (k : ℕ) (v : Fin k → Fin 3) :
    ((steinerTournament k).outDegree v : ℝ) = ((3 : ℝ) ^ k - 1) / 2 := by
  rw [outDegree_steinerTournament, cast_half_three_pow_sub_one]

/-- The minimum out-degree of `steinerTournament k` is `(3 ^ k - 1) / 2`. -/
theorem minOutDegree_steinerTournament (k : ℕ) :
    (steinerTournament k).minOutDegree = (3 ^ k - 1) / 2 := by
  have v₀ : Fin k → Fin 3 := fun _ ↦ 0
  have : Nonempty (Fin k → Fin 3) := ⟨v₀⟩
  exact le_antisymm
    (((steinerTournament k).minOutDegree_le v₀).trans_eq (outDegree_steinerTournament k v₀))
    (Digraph.le_minOutDegree_iff.mpr fun v ↦ (outDegree_steinerTournament k v).ge)

end RegularityAndArithmetic

/-! ### 3. Induced Subdigraph Minimum Out-Degree Proof -/

section InducedMinOutDegree

/-- Out-degree of a vertex `x : X` in the induced subdigraph `D.induce X` equals the `Set.ncard`
of `D.outNeighborSet x.1 ∩ X`. -/
theorem outDegree_induce_eq_ncard_inter {V : Type*} (D : Digraph V) (X : Set V) [Fintype X]
    (x : X) : (D.induce X).outDegree x = (D.outNeighborSet x.1 ∩ X).ncard := by
  rw [Digraph.outDegree_def, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1; ext u
  simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Digraph.induce_adj, Set.mem_inter_iff,
    Subtype.exists]
  exact ⟨fun ⟨w, hw, hadj, hwu⟩ ↦ hwu ▸ ⟨hadj, hw⟩, fun ⟨hadj, hu⟩ ↦ ⟨u, hu, hadj, rfl⟩⟩

/-- **Loopless vertex-addition bound**: for any loopless digraph `D : Digraph V` and finite subsets
`S ⊆ Y`, adding the `Y.ncard - S.ncard` vertices of `Y \ S` increases the minimum out-degree of the
induced subdigraph by at most `Y.ncard - S.ncard`. -/
theorem induce_minOutDegree_le_add_ncard_sub {V : Type*} {D : Digraph V}
    (hD : D.IsLoopless) {S Y : Set V} [Fintype S] [Fintype Y] (hSY : S ⊆ Y) :
    (D.induce Y).minOutDegree ≤ (D.induce S).minOutDegree + (Y.ncard - S.ncard) := by
  classical
  have hYfin : Y.Finite := Set.toFinite Y
  rcases S.eq_empty_or_nonempty with hSemp | hSne
  · subst hSemp; simp only [Set.ncard_empty, Nat.sub_zero]
    rcases Y.eq_empty_or_nonempty with hYemp | ⟨y, hy⟩
    · subst hYemp; rw [induce_empty_minOutDegree, induce_empty_minOutDegree]; exact Nat.zero_le _
    · calc
        (D.induce Y).minOutDegree ≤ (D.induce Y).outDegree ⟨y, hy⟩ :=
          (D.induce Y).minOutDegree_le ⟨y, hy⟩
        _ = (D.outNeighborSet y ∩ Y).ncard := outDegree_induce_eq_ncard_inter D Y ⟨y, hy⟩
        _ ≤ (Y \ {y}).ncard := Set.ncard_le_ncard
          (fun w ⟨hyw, hwY⟩ ↦ ⟨hwY, fun hwy ↦ hD.not_adj_self y (hwy ▸ hyw)⟩) hYfin.sdiff
        _ ≤ Y.ncard := Set.ncard_le_ncard Set.sdiff_subset hYfin
        _ ≤ (D.induce ∅).minOutDegree + Y.ncard := Nat.le_add_left _ _
  · have : Nonempty S := hSne.to_subtype
    obtain ⟨s, hs_eq⟩ := Nat.sInf_mem (Set.range_nonempty (D.induce S).outDegree)
    rw [← Digraph.minOutDegree_def] at hs_eq
    have hsplit : D.outNeighborSet s.1 ∩ Y ⊆ (D.outNeighborSet s.1 ∩ S) ∪ (Y \ S) :=
      fun w ⟨hsw, hwY⟩ ↦ if hwS : w ∈ S then .inl ⟨hsw, hwS⟩ else .inr ⟨hwY, hwS⟩
    have hfin_rhs : ((D.outNeighborSet s.1 ∩ S) ∪ (Y \ S)).Finite :=
      ((Set.toFinite S).subset Set.inter_subset_right).union hYfin.sdiff
    calc
      (D.induce Y).minOutDegree ≤ (D.induce Y).outDegree ⟨s.1, hSY s.2⟩ :=
        (D.induce Y).minOutDegree_le ⟨s.1, hSY s.2⟩
      _ = (D.outNeighborSet s.1 ∩ Y).ncard := outDegree_induce_eq_ncard_inter D Y _
      _ ≤ ((D.outNeighborSet s.1 ∩ S) ∪ (Y \ S)).ncard := Set.ncard_le_ncard hsplit hfin_rhs
      _ ≤ (D.outNeighborSet s.1 ∩ S).ncard + (Y \ S).ncard := Set.ncard_union_le _ _
      _ = (D.induce S).minOutDegree + (Y.ncard - S.ncard) := by
        rw [← outDegree_induce_eq_ncard_inter D S s, hs_eq, Set.ncard_sdiff' hSY hYfin]

/-- For a vertex `u` lying in `X ∩ steinerPart k i`, its out-degree in
`(steinerTournament (k + 1)).induce X` equals its out-degree in
`(steinerTournament (k + 1)).induce (X ∩ steinerPart k i)` plus `(X ∩ steinerPart k (i + 1)).ncard`.
-/
theorem outDegree_induce_steinerTournament_succ_of_mem_part (k : ℕ)
    (X : Set (Fin (k + 1) → Fin 3)) [Fintype X] (i : Fin 3)
    [Fintype ↑(X ∩ steinerPart k i)] {u : Fin (k + 1) → Fin 3}
    (huX : u ∈ X) (hui : u ∈ steinerPart k i) :
    ((steinerTournament (k + 1)).induce X).outDegree ⟨u, huX⟩ =
      ((steinerTournament (k + 1)).induce (X ∩ steinerPart k i)).outDegree
          ⟨u, Set.mem_inter huX hui⟩ +
        (X ∩ steinerPart k (i + 1)).ncard := by
  rw [outDegree_induce_eq_ncard_inter, outDegree_induce_eq_ncard_inter]
  have heq : (steinerTournament (k + 1)).outNeighborSet u ∩ X =
      ((steinerTournament (k + 1)).outNeighborSet u ∩ (X ∩ steinerPart k i)) ∪
        (X ∩ steinerPart k (i + 1)) := by
    ext w; simp only [Set.mem_inter_iff, Digraph.mem_outNeighborSet_iff, steinerTournament_succ_adj,
      Set.mem_union, mem_steinerPart_iff]
    rw [mem_steinerPart_iff] at hui; rw [hui]
    exact ⟨fun ⟨h, hwX⟩ ↦ h.elim (fun ⟨hw0, hadj⟩ ↦ .inl ⟨.inl ⟨hw0, hadj⟩, hwX, hw0.symm⟩)
        fun hw1 ↦ .inr ⟨hwX, hw1⟩,
      fun h ↦ h.elim (fun ⟨hadj, hwX, _⟩ ↦ ⟨hadj, hwX⟩) fun ⟨hwX, hw1⟩ ↦ ⟨.inr hw1, hwX⟩⟩
  have hdisj : Disjoint ((steinerTournament (k + 1)).outNeighborSet u ∩ (X ∩ steinerPart k i))
      (X ∩ steinerPart k (i + 1)) :=
    (disjoint_steinerPart k (fin3_add_one_ne_self i).symm).mono
      (Set.inter_subset_right.trans Set.inter_subset_right) Set.inter_subset_right
  rw [heq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]

/-- **Positive-fibers minimum out-degree formula**: when `X ∩ steinerPart k i` is nonempty for all
`i ∈ {0, 1, 2}`, the minimum out-degree of `(steinerTournament (k + 1)).induce X` equals the
minimum over `i ∈ {0, 1, 2}` of the fiber induced minimum out-degree plus the next fiber's size. -/
theorem induce_minOutDegree_steinerTournament_succ_eq_min (k : ℕ) (X : Set (Fin (k + 1) → Fin 3))
    [Fintype X] [Fintype ↑(X ∩ steinerPart k 0)] [Fintype ↑(X ∩ steinerPart k 1)]
    [Fintype ↑(X ∩ steinerPart k 2)]
    (hne : ∀ i : Fin 3, (X ∩ steinerPart k i).Nonempty) :
    ((steinerTournament (k + 1)).induce X).minOutDegree =
      min
        (min
          (((steinerTournament (k + 1)).induce (X ∩ steinerPart k 0)).minOutDegree +
            (X ∩ steinerPart k 1).ncard)
          (((steinerTournament (k + 1)).induce (X ∩ steinerPart k 1)).minOutDegree +
            (X ∩ steinerPart k 2).ncard))
        (((steinerTournament (k + 1)).induce (X ∩ steinerPart k 2)).minOutDegree +
          (X ∩ steinerPart k 0).ncard) := by
  have hXne : Nonempty X := ⟨⟨(hne 0).some, (hne 0).some_mem.1⟩⟩
  have hpart_bound : ∀ (i : Fin 3) [Fintype ↑(X ∩ steinerPart k i)],
      ((steinerTournament (k + 1)).induce X).minOutDegree ≤
        ((steinerTournament (k + 1)).induce (X ∩ steinerPart k i)).minOutDegree +
          (X ∩ steinerPart k (i + 1)).ncard := by
    intro i _
    have : Nonempty ↑(X ∩ steinerPart k i) := (hne i).to_subtype
    obtain ⟨y, hy_eq⟩ := Nat.sInf_mem
      (Set.range_nonempty ((steinerTournament (k + 1)).induce (X ∩ steinerPart k i)).outDegree)
    rw [← Digraph.minOutDegree_def] at hy_eq
    calc
      ((steinerTournament (k + 1)).induce X).minOutDegree
          ≤ ((steinerTournament (k + 1)).induce X).outDegree ⟨y.1, y.2.1⟩ :=
            ((steinerTournament (k + 1)).induce X).minOutDegree_le ⟨y.1, y.2.1⟩
      _ = ((steinerTournament (k + 1)).induce (X ∩ steinerPart k i)).minOutDegree +
            (X ∩ steinerPart k (i + 1)).ncard := by
            rw [outDegree_induce_steinerTournament_succ_of_mem_part k X i y.2.1 y.2.2, hy_eq]
  refine le_antisymm (le_min (le_min (hpart_bound 0) (hpart_bound 1)) (hpart_bound 2)) ?_
  rw [Digraph.le_minOutDegree_iff]
  rintro ⟨u, huX⟩
  rcases fin3_eq_zero_or_one_or_two (u 0) with h0 | h1 | h2
  · rw [outDegree_induce_steinerTournament_succ_of_mem_part k X 0 huX h0]
    exact ((min_le_left _ _).trans (min_le_left _ _)).trans (Nat.add_le_add_right
      (((steinerTournament (k + 1)).induce (X ∩ steinerPart k 0)).minOutDegree_le
        ⟨u, Set.mem_inter huX h0⟩) _)
  · rw [outDegree_induce_steinerTournament_succ_of_mem_part k X 1 huX h1]
    exact ((min_le_left _ _).trans (min_le_right _ _)).trans (Nat.add_le_add_right
      (((steinerTournament (k + 1)).induce (X ∩ steinerPart k 1)).minOutDegree_le
        ⟨u, Set.mem_inter huX h1⟩) _)
  · rw [outDegree_induce_steinerTournament_succ_of_mem_part k X 2 huX h2]
    exact (min_le_right _ _).trans (Nat.add_le_add_right
      (((steinerTournament (k + 1)).induce (X ∩ steinerPart k 2)).minOutDegree_le
        ⟨u, Set.mem_inter huX h2⟩) _)

private def induceSteinerPartSubsetIso (k : ℕ) (i : Fin 3)
    {S : Set (Fin (k + 1) → Fin 3)} (hS : S ⊆ steinerPart k i) :
    ((steinerTournament k).induce
        {w : Fin k → Fin 3 | Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) i w ∈ S}).Iso
      ((steinerTournament (k + 1)).induce S) where
  toFun w := ⟨Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) i w.1, w.2⟩
  invFun u := ⟨Fin.tail u.1, by
    have hcons : Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) (u.1 0) (Fin.tail u.1) = u.1 :=
      Fin.cons_self_tail u.1
    rw [hS u.2] at hcons; exact hcons.symm ▸ u.2⟩
  left_inv w := Subtype.ext (Fin.tail_cons (α := fun _ : Fin (k + 1) ↦ Fin 3) i w.1)
  right_inv u := Subtype.ext (by
    have hcons : Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) (u.1 0) (Fin.tail u.1) = u.1 :=
      Fin.cons_self_tail u.1
    rwa [hS u.2] at hcons)
  map_rel_iff' := by
    intro w₁ w₂; dsimp only [Equiv.coe_fn_mk]
    rw [Digraph.induce_adj, Digraph.induce_adj,
      adj_steinerTournament_succ_iff_of_mem_steinerPart
        (Fin.cons_zero (α := fun _ : Fin (k + 1) ↦ Fin 3) i w₁.1)
        (Fin.cons_zero (α := fun _ : Fin (k + 1) ↦ Fin 3) i w₂.1),
      Fin.tail_cons, Fin.tail_cons]

private lemma ncard_preimage_finCons_eq {k : ℕ} {i : Fin 3} {S : Set (Fin (k + 1) → Fin 3)}
    (hS : S ⊆ steinerPart k i) :
    {w : Fin k → Fin 3 | Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) i w ∈ S}.ncard = S.ncard := by
  have himg : Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) i ''
      {w : Fin k → Fin 3 | Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) i w ∈ S} = S := by
    ext u; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun hu ↦ ⟨Fin.tail u, ?_, ?_⟩⟩
    · have hcons : Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) (u 0) (Fin.tail u) = u :=
        Fin.cons_self_tail u
      rw [hS hu] at hcons; exact hcons.symm ▸ hu
    · have hcons : Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) (u 0) (Fin.tail u) = u :=
        Fin.cons_self_tail u
      rwa [hS hu] at hcons
  conv_rhs => rw [← himg]
  exact (Set.ncard_image_of_injective _ (finCons_injective k i)).symm

private lemma induce_part_subset_minOutDegree_le (k : ℕ) (i : Fin 3)
    (ih : ∀ {W : Set (Fin k → Fin 3)} [Fintype W], W.ncard ≤ (3 ^ k - 1) / 2 →
      ((steinerTournament k).induce W).minOutDegree ≤ ((3 ^ k - 1) / 2 - k) / 2)
    {S : Set (Fin (k + 1) → Fin 3)} [Fintype S] (hSi : S ⊆ steinerPart k i)
    (hS : S.ncard ≤ (3 ^ k - 1) / 2) :
    ((steinerTournament (k + 1)).induce S).minOutDegree ≤ ((3 ^ k - 1) / 2 - k) / 2 := by
  classical
  rw [(induceSteinerPartSubsetIso k i hSi).minOutDegree_eq]
  exact ih ((ncard_preimage_finCons_eq hSi).trans_le hS)

private lemma normalized_succ_bound (k : ℕ)
    (ih : ∀ {W : Set (Fin k → Fin 3)} [Fintype W], W.ncard ≤ (3 ^ k - 1) / 2 →
      ((steinerTournament k).induce W).minOutDegree ≤ ((3 ^ k - 1) / 2 - k) / 2)
    {Y : Set (Fin (k + 1) → Fin 3)} [Fintype Y] (hY : Y.ncard ≤ (3 ^ (k + 1) - 1) / 2)
    (hcase :
      ((Y ∩ steinerPart k 0).Nonempty ∧ Y ∩ steinerPart k 1 = ∅) ∨
      ((∀ i : Fin 3, (Y ∩ steinerPart k i).Nonempty) ∧
        (((3 ^ k + 1) / 2 ≤ (Y ∩ steinerPart k 0).ncard ∧
            (3 ^ k + 1) / 2 ≤ (Y ∩ steinerPart k 1).ncard) ∨
          ((Y ∩ steinerPart k 0).ncard ≤ (3 ^ k - 1) / 2 ∧
            (Y ∩ steinerPart k 1).ncard ≤ (3 ^ k - 1) / 2)))) :
    ((steinerTournament (k + 1)).induce Y).minOutDegree ≤
      ((3 ^ (k + 1) - 1) / 2 - (k + 1)) / 2 := by
  classical
  have hodd := odd_three_pow k
  have h2k := two_mul_le_three_pow_sub_one k
  obtain ⟨m, hm⟩ := even_half_three_pow_sub_one_sub k
  have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := Nat.pow_succ'
  rcases hcase with ⟨⟨u, huY, hu0⟩, hemp1⟩ | ⟨hne, ⟨hxA, hxB⟩ | ⟨hxA, hxB⟩⟩
  · have hdeg_u := outDegree_induce_steinerTournament_succ_of_mem_part k Y 0 huY hu0
    change _ = _ + (Y ∩ steinerPart k 1).ncard at hdeg_u
    rw [hemp1, Set.ncard_empty, add_zero] at hdeg_u
    have htail_sub : Fin.tail ''
        ((steinerTournament (k + 1)).outNeighborSet u ∩ (Y ∩ steinerPart k 0)) ⊆
          (steinerTournament k).outNeighborSet (Fin.tail u) := by
      rintro _ ⟨w, ⟨huw, -, hw0⟩, rfl⟩
      exact (adj_steinerTournament_succ_iff_of_mem_steinerPart hu0 hw0).mp huw
    have hinj_on : Set.InjOn Fin.tail
        ((steinerTournament (k + 1)).outNeighborSet u ∩ (Y ∩ steinerPart k 0)) :=
      fun w₁ hw₁ w₂ hw₂ htail ↦ by
        rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂, hw₁.2.2, hw₂.2.2, htail]
    have hpart_le : ((steinerTournament (k + 1)).induce (Y ∩ steinerPart k 0)).outDegree
        ⟨u, Set.mem_inter huY hu0⟩ ≤ (3 ^ k - 1) / 2 := by
      rw [outDegree_induce_eq_ncard_inter, ← hinj_on.ncard_image]
      exact (Set.ncard_le_ncard htail_sub (Set.toFinite _)).trans_eq
        ((Digraph.outDegree_def _ _).symm.trans (outDegree_steinerTournament k (Fin.tail u)))
    calc
      ((steinerTournament (k + 1)).induce Y).minOutDegree
          ≤ ((steinerTournament (k + 1)).induce Y).outDegree ⟨u, huY⟩ :=
            ((steinerTournament (k + 1)).induce Y).minOutDegree_le ⟨u, huY⟩
      _ ≤ (3 ^ k - 1) / 2 := hdeg_u.trans_le hpart_le
      _ ≤ ((3 ^ (k + 1) - 1) / 2 - (k + 1)) / 2 := by omega
  · have hsum := ncard_eq_sum_steinerPart k Y
    have hle_BC : ((steinerTournament (k + 1)).induce Y).minOutDegree ≤
        ((steinerTournament (k + 1)).induce (Y ∩ steinerPart k 1)).minOutDegree +
          (Y ∩ steinerPart k 2).ncard := by
      rw [induce_minOutDegree_steinerTournament_succ_eq_min k Y hne]
      exact (min_le_left _ _).trans (min_le_right _ _)
    obtain ⟨S, hSY1, hScard⟩ : ∃ S : Set (Fin (k + 1) → Fin 3),
        S ⊆ Y ∩ steinerPart k 1 ∧ S.ncard = (3 ^ k - 1) / 2 :=
      Set.exists_subset_card_eq (by omega)
    have hS_bound :=
      induce_part_subset_minOutDegree_le k 1 ih (hSY1.trans Set.inter_subset_right) hScard.le
    have hadd := induce_minOutDegree_le_add_ncard_sub
      (isTournament_steinerTournament (k + 1)).isLoopless hSY1
    rw [hScard] at hadd
    have hxb_ge : (3 ^ k - 1) / 2 ≤ (Y ∩ steinerPart k 1).ncard := by omega
    omega
  · have hle_AB : ((steinerTournament (k + 1)).induce Y).minOutDegree ≤
        ((steinerTournament (k + 1)).induce (Y ∩ steinerPart k 0)).minOutDegree +
          (Y ∩ steinerPart k 1).ncard := by
      rw [induce_minOutDegree_steinerTournament_succ_eq_min k Y hne]
      exact (min_le_left _ _).trans (min_le_left _ _)
    have hXA_bound := induce_part_subset_minOutDegree_le k 0 ih Set.inter_subset_right hxA
    omega

private lemma shift_preimage_part_eq (k : ℕ) (c i : Fin 3) (X : Set (Fin (k + 1) → Fin 3)) :
    (steinerShiftIso k c '' X) ∩ steinerPart k i =
      steinerShiftIso k c '' (X ∩ steinerPart k (i - c)) := by
  ext u; simp only [Set.mem_inter_iff, Set.mem_image, mem_steinerPart_iff]
  refine ⟨fun ⟨⟨x, hxX, hxu⟩, hu0⟩ ↦ ?_, fun ⟨x, ⟨hxX, hx0⟩, hxu⟩ ↦ ?_⟩
  · subst hxu; simp only [steinerShiftIso_apply, Fin.cons_zero] at hu0
    exact ⟨x, ⟨hxX, eq_sub_of_add_eq hu0⟩, rfl⟩
  · subst hxu; exact ⟨⟨x, hxX, rfl⟩, by simp [hx0]⟩

/-- **Steiner's induced minimum out-degree bound (natural-number form)**: for every `k : ℕ` and
every subset `X` of `steinerTournament k` of size at most `(3 ^ k - 1) / 2`, the induced subdigraph
`(steinerTournament k).induce X` has minimum out-degree at most `((3 ^ k - 1) / 2 - k) / 2`. -/
theorem induce_minOutDegree_steinerTournament_le (k : ℕ) {X : Set (Fin k → Fin 3)} [Fintype X]
    (hX : X.ncard ≤ (3 ^ k - 1) / 2) :
    ((steinerTournament k).induce X).minOutDegree ≤ ((3 ^ k - 1) / 2 - k) / 2 := by
  classical
  induction k with
  | zero =>
    have hemp : X = ∅ := (Set.ncard_eq_zero (Set.toFinite X)).mp (by simpa using hX)
    subst hemp; rw [induce_empty_minOutDegree]; exact Nat.zero_le _
  | succ k ih =>
    rcases X.eq_empty_or_nonempty with hemp | hXne
    · subst hemp; rw [induce_empty_minOutDegree]; exact Nat.zero_le _
    let x0 := (X ∩ steinerPart k 0).ncard
    let x1 := (X ∩ steinerPart k 1).ncard
    let x2 := (X ∩ steinerPart k 2).ncard
    have hshift_red : ∀ c : Fin 3,
        (((steinerShiftIso k c '' X) ∩ steinerPart k 0).Nonempty ∧
            (steinerShiftIso k c '' X) ∩ steinerPart k 1 = ∅ ∨
          (∀ i : Fin 3, ((steinerShiftIso k c '' X) ∩ steinerPart k i).Nonempty) ∧
            (((3 ^ k + 1) / 2 ≤ ((steinerShiftIso k c '' X) ∩ steinerPart k 0).ncard ∧
                (3 ^ k + 1) / 2 ≤ ((steinerShiftIso k c '' X) ∩ steinerPart k 1).ncard) ∨
              (((steinerShiftIso k c '' X) ∩ steinerPart k 0).ncard ≤ (3 ^ k - 1) / 2 ∧
                ((steinerShiftIso k c '' X) ∩ steinerPart k 1).ncard ≤ (3 ^ k - 1) / 2))) →
        ((steinerTournament (k + 1)).induce X).minOutDegree ≤
          ((3 ^ (k + 1) - 1) / 2 - (k + 1)) / 2 := by
      intro c hc
      have hYcard : (steinerShiftIso k c '' X).ncard ≤ (3 ^ (k + 1) - 1) / 2 := by
        rwa [Set.ncard_image_of_injective X (steinerShiftIso k c).injective]
      rw [← ((steinerShiftIso k c).induce (S := X) rfl).minOutDegree_eq]
      exact normalized_succ_bound k ih hYcard hc
    have hn0 : ∀ c i : Fin 3,
        ((steinerShiftIso k c '' X) ∩ steinerPart k i).ncard =
          (X ∩ steinerPart k (i - c)).ncard := fun c i ↦ by
      rw [shift_preimage_part_eq, Set.ncard_image_of_injective _ (steinerShiftIso k c).injective]
    have hne_shift : ∀ c i : Fin 3,
        ((steinerShiftIso k c '' X) ∩ steinerPart k i).Nonempty ↔
          (X ∩ steinerPart k (i - c)).Nonempty := fun c i ↦ by
      rw [shift_preimage_part_eq, Set.image_nonempty]
    have hemp_shift : ∀ c i : Fin 3,
        (steinerShiftIso k c '' X) ∩ steinerPart k i = ∅ ↔
          X ∩ steinerPart k (i - c) = ∅ := fun c i ↦ by
      rw [shift_preimage_part_eq, Set.image_eq_empty]
    by_cases hall_pos : ∀ i : Fin 3, (X ∩ steinerPart k i).Nonempty
    · have hall_c : ∀ c i : Fin 3, ((steinerShiftIso k c '' X) ∩ steinerPart k i).Nonempty :=
        fun c i ↦ (hne_shift c i).mpr (hall_pos (i - c))
      have hodd := odd_three_pow k
      have hpigeon : ∃ c : Fin 3,
          ((3 ^ k + 1) / 2 ≤ (X ∩ steinerPart k (0 - c)).ncard ∧
            (3 ^ k + 1) / 2 ≤ (X ∩ steinerPart k (1 - c)).ncard) ∨
          ((X ∩ steinerPart k (0 - c)).ncard ≤ (3 ^ k - 1) / 2 ∧
            (X ∩ steinerPart k (1 - c)).ncard ≤ (3 ^ k - 1) / 2) := by
        by_cases h0 : x0 ≤ (3 ^ k - 1) / 2 <;>
          by_cases h1 : x1 ≤ (3 ^ k - 1) / 2 <;>
          by_cases h2 : x2 ≤ (3 ^ k - 1) / 2
        · exact ⟨0, .inr ⟨h0, h1⟩⟩
        · exact ⟨0, .inr ⟨h0, h1⟩⟩
        · exact ⟨1, .inr ⟨by simpa [show (0 : Fin 3) - 1 = 2 by decide] using h2,
            by simpa [show (1 : Fin 3) - 1 = 0 by decide] using h0⟩⟩
        · exact ⟨2, .inl ⟨by change _ ≤ (X ∩ steinerPart k 1).ncard; change _ ≤ x1; omega,
            by change _ ≤ (X ∩ steinerPart k 2).ncard; change _ ≤ x2; omega⟩⟩
        · exact ⟨2, .inr ⟨by simpa [show (0 : Fin 3) - 2 = 1 by decide] using h1,
            by simpa [show (1 : Fin 3) - 2 = 2 by decide] using h2⟩⟩
        · exact ⟨1, .inl ⟨by change _ ≤ (X ∩ steinerPart k 2).ncard; change _ ≤ x2; omega,
            by change _ ≤ (X ∩ steinerPart k 0).ncard; change _ ≤ x0; omega⟩⟩
        · exact ⟨0, .inl ⟨by change _ ≤ x0; omega, by change _ ≤ x1; omega⟩⟩
        · exact ⟨0, .inl ⟨by change _ ≤ x0; omega, by change _ ≤ x1; omega⟩⟩
      obtain ⟨c, hc⟩ := hpigeon
      refine hshift_red c (.inr ⟨hall_c c, ?_⟩)
      rw [hn0 c 0, hn0 c 1]; exact hc
    · have hex_zero : ∃ c : Fin 3,
          (X ∩ steinerPart k (0 - c)).Nonempty ∧ X ∩ steinerPart k (1 - c) = ∅ := by
        obtain ⟨u, hu⟩ := hXne
        by_cases he0 : (X ∩ steinerPart k 0).Nonempty <;>
          by_cases he1 : (X ∩ steinerPart k 1).Nonempty <;>
          by_cases he2 : (X ∩ steinerPart k 2).Nonempty
        · refine (hall_pos fun i ↦ ?_).elim
          rcases fin3_eq_zero_or_one_or_two i with rfl | rfl | rfl <;> assumption
        · exact ⟨2, he1, Set.not_nonempty_iff_eq_empty.mp he2⟩
        · exact ⟨0, he0, Set.not_nonempty_iff_eq_empty.mp he1⟩
        · exact ⟨0, he0, Set.not_nonempty_iff_eq_empty.mp he1⟩
        · exact ⟨1, he2, Set.not_nonempty_iff_eq_empty.mp he0⟩
        · exact ⟨2, he1, Set.not_nonempty_iff_eq_empty.mp he2⟩
        · exact ⟨1, he2, Set.not_nonempty_iff_eq_empty.mp he0⟩
        · rcases fin3_eq_zero_or_one_or_two (u 0) with h0 | h1 | h2
          exacts [(he0 ⟨u, hu, h0⟩).elim, (he1 ⟨u, hu, h1⟩).elim, (he2 ⟨u, hu, h2⟩).elim]
      obtain ⟨c, hc0, hc1⟩ := hex_zero
      exact hshift_red c (.inl ⟨(hne_shift c 0).mpr hc0, (hemp_shift c 1).mpr hc1⟩)

/-- **Steiner's induced minimum out-degree bound (real-valued form)**: for every `k : ℕ` and every
subset `X` of `steinerTournament k` with `(X.ncard : ℝ) ≤ ((3 : ℝ) ^ k - 1) / 2`, the induced
subdigraph `(steinerTournament k).induce X` has minimum out-degree at most
`(((3 : ℝ) ^ k - 1) / 2 - k) / 2`. -/
theorem induce_minOutDegree_steinerTournament_le_real (k : ℕ) {X : Set (Fin k → Fin 3)}
    [Fintype X] (hX : (X.ncard : ℝ) ≤ ((3 : ℝ) ^ k - 1) / 2) :
    (((steinerTournament k).induce X).minOutDegree : ℝ) ≤
      (((3 : ℝ) ^ k - 1) / 2 - (k : ℝ)) / 2 := by
  rw [← cast_half_three_pow_sub_one k] at hX
  rw [← cast_steinerBound k]
  exact Nat.cast_le.mpr (induce_minOutDegree_steinerTournament_le k (Nat.cast_le.mp hX))

/-- **Steiner's induced `Subgraph` minimum out-degree bound (real-valued form)** via
`Digraph.induceSubgraph`: for every `k : ℕ` and every subset `X` of `steinerTournament k` with
`(X.ncard : ℝ) ≤ ((3 : ℝ) ^ k - 1) / 2`, `((steinerTournament k).induceSubgraph X).minOutDegree` is
at most `(((3 : ℝ) ^ k - 1) / 2 - k) / 2`. -/
theorem induceSubgraph_minOutDegree_steinerTournament_le_real (k : ℕ) {X : Set (Fin k → Fin 3)}
    (hX : (X.ncard : ℝ) ≤ ((3 : ℝ) ^ k - 1) / 2) :
    (((steinerTournament k).induceSubgraph X).minOutDegree : ℝ) ≤
      (((3 : ℝ) ^ k - 1) / 2 - (k : ℝ)) / 2 := by
  classical
  rw [Digraph.induceSubgraph_minOutDegree]
  exact induce_minOutDegree_steinerTournament_le_real k hX

private def mapEquivDigraph {U V : Type*} (D : Digraph U) (e : U ≃ V) : Digraph V where
  Adj x y := D.Adj (e.symm x) (e.symm y)

private def isoMapEquivDigraph {U V : Type*} (D : Digraph U) (e : U ≃ V) :
    D.Iso (mapEquivDigraph D e) where
  toEquiv := e
  map_rel_iff' := by intro _ _; simp [mapEquivDigraph]

/-- **Existence of regular `3 ^ k`-vertex tournaments without induced subdigraphs of large minimum
out-degree**: for every `k : ℕ`, there exists a tournament `T` on `Fin (3 ^ k)` in which every
vertex has out-degree `((3 : ℝ) ^ k - 1) / 2` and every subset `X ⊆ Fin (3 ^ k)` of size at most
`((3 : ℝ) ^ k - 1) / 2` induces a subdigraph of minimum out-degree at most
`(((3 : ℝ) ^ k - 1) / 2 - k) / 2`. -/
theorem exists_tournament_pow_three_induce_minOutDegree_le (k : ℕ) :
    ∃ T : Digraph (Fin (3 ^ k)),
      T.IsTournament ∧
      (∀ v : Fin (3 ^ k), (T.outDegree v : ℝ) = ((3 : ℝ) ^ k - 1) / 2) ∧
      ∀ (X : Set (Fin (3 ^ k))) [Fintype X], (X.ncard : ℝ) ≤ ((3 : ℝ) ^ k - 1) / 2 →
        ((T.induce X).minOutDegree : ℝ) ≤ (((3 : ℝ) ^ k - 1) / 2 - (k : ℝ)) / 2 := by
  classical
  let e : (Fin k → Fin 3) ≃ Fin (3 ^ k) :=
    Fintype.equivOfCardEq ((card_steinerVerts k).trans (Fintype.card_fin (3 ^ k)).symm)
  let T : Digraph (Fin (3 ^ k)) := mapEquivDigraph (steinerTournament k) e
  let φ : (steinerTournament k).Iso T := isoMapEquivDigraph (steinerTournament k) e
  refine ⟨T, φ.isTournament_iff.mp (isTournament_steinerTournament k), fun v ↦ ?_,
    fun X _ hX ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := φ.surjective v
    rw [φ.outDegree_eq u, outDegree_steinerTournament_real]
  · let Y : Set (Fin k → Fin 3) := φ.symm '' X
    have hY_img : φ '' Y = X := by
      ext v; simp only [Set.mem_image, Y]
      refine ⟨?_, fun hv ↦ ⟨φ.symm v, ⟨v, hv, rfl⟩, φ.apply_symm_apply v⟩⟩
      rintro ⟨u, ⟨x, hx, rfl⟩, rfl⟩; rwa [φ.apply_symm_apply]
    have hY_card : (Y.ncard : ℝ) ≤ ((3 : ℝ) ^ k - 1) / 2 := by
      rwa [Set.ncard_image_of_injective X φ.symm.injective]
    rw [(φ.induce hY_img).minOutDegree_eq]
    exact induce_minOutDegree_steinerTournament_le_real k hY_card

/-- **`Digraph.Subgraph` form of Theorem 2**: for every `k : ℕ`, there exists a tournament `T` on
`Fin (3 ^ k)` in which every vertex has out-degree `((3 : ℝ) ^ k - 1) / 2` and every subset
`X ⊆ Fin (3 ^ k)` of size at most `((3 : ℝ) ^ k - 1) / 2` has induced `Subgraph` minimum
out-degree at most `(((3 : ℝ) ^ k - 1) / 2 - k) / 2`. -/
theorem exists_tournament_pow_three_induceSubgraph_minOutDegree_le (k : ℕ) :
    ∃ T : Digraph (Fin (3 ^ k)),
      T.IsTournament ∧
      (∀ v : Fin (3 ^ k), (T.outDegree v : ℝ) = ((3 : ℝ) ^ k - 1) / 2) ∧
      ∀ X : Set (Fin (3 ^ k)), (X.ncard : ℝ) ≤ ((3 : ℝ) ^ k - 1) / 2 →
        ((T.induceSubgraph X).minOutDegree : ℝ) ≤ (((3 : ℝ) ^ k - 1) / 2 - (k : ℝ)) / 2 := by
  classical
  obtain ⟨T, hT, hdeg, hbound⟩ := exists_tournament_pow_three_induce_minOutDegree_le k
  refine ⟨T, hT, hdeg, fun X hX ↦ ?_⟩
  rw [Digraph.induceSubgraph_minOutDegree]
  exact hbound X hX

end InducedMinOutDegree

/-! ### 4. Exact Tightness for All `k ≥ 0` and `k = 3` Benchmark -/

section Tightness

/-- Auxiliary pair of subsets `(steinerTightSet k, steinerUpperSet k)` in `Fin k → Fin 3` of sizes
`(3 ^ k - 1) / 2` and `(3 ^ k + 1) / 2`, constructed simultaneously by recursion on `k`:
- at `k = 0`: `(∅, Set.univ)`;
- at `k + 1`: `steinerTightSet` places `(steinerTightSet k, steinerTightSet k, steinerUpperSet k)`
  in parts `0, 1, 2`, while `steinerUpperSet` places
  `(steinerUpperSet k, steinerTightSet k, steinerUpperSet k)` in parts `0, 1, 2`. -/
def steinerExtremalPair :
    ∀ k : ℕ, Set (Fin k → Fin 3) × Set (Fin k → Fin 3)
  | 0 => (∅, Set.univ)
  | k + 1 =>
    let p := steinerExtremalPair k
    ({u | (u 0 = 0 ∧ (Fin.tail u : Fin k → Fin 3) ∈ p.1) ∨
          (u 0 = 1 ∧ (Fin.tail u : Fin k → Fin 3) ∈ p.1) ∨
          (u 0 = 2 ∧ (Fin.tail u : Fin k → Fin 3) ∈ p.2)},
     {u | (u 0 = 0 ∧ (Fin.tail u : Fin k → Fin 3) ∈ p.2) ∨
          (u 0 = 1 ∧ (Fin.tail u : Fin k → Fin 3) ∈ p.1) ∨
          (u 0 = 2 ∧ (Fin.tail u : Fin k → Fin 3) ∈ p.2)})

/-- Explicit `(3 ^ k - 1) / 2`-element subset of `steinerTournament k` achieving minimum out-degree
exactly `((3 ^ k - 1) / 2 - k) / 2`. -/
def steinerTightSet (k : ℕ) : Set (Fin k → Fin 3) := (steinerExtremalPair k).1

/-- Explicit `(3 ^ k + 1) / 2`-element companion subset of `steinerTournament k` achieving minimum
out-degree at least `((3 ^ k - 1) / 2 - k) / 2` (and `(3 ^ k - 1) / 2` at `k = 0`). -/
def steinerUpperSet (k : ℕ) : Set (Fin k → Fin 3) := (steinerExtremalPair k).2

@[simp] theorem steinerTightSet_zero : steinerTightSet 0 = ∅ := by rfl
@[simp] theorem steinerUpperSet_zero : steinerUpperSet 0 = Set.univ := by rfl

lemma steinerTightSet_succ_def (k : ℕ) :
    steinerTightSet (k + 1) =
      {u | (u 0 = 0 ∧ (Fin.tail u : Fin k → Fin 3) ∈ steinerTightSet k) ∨
           (u 0 = 1 ∧ (Fin.tail u : Fin k → Fin 3) ∈ steinerTightSet k) ∨
           (u 0 = 2 ∧ (Fin.tail u : Fin k → Fin 3) ∈ steinerUpperSet k)} := by rfl

lemma steinerUpperSet_succ_def (k : ℕ) :
    steinerUpperSet (k + 1) =
      {u | (u 0 = 0 ∧ (Fin.tail u : Fin k → Fin 3) ∈ steinerUpperSet k) ∨
           (u 0 = 1 ∧ (Fin.tail u : Fin k → Fin 3) ∈ steinerTightSet k) ∨
           (u 0 = 2 ∧ (Fin.tail u : Fin k → Fin 3) ∈ steinerUpperSet k)} := by rfl

private def threeFiberFamily (k : ℕ) (F : Fin 3 → Set (Fin k → Fin 3)) :
    Set (Fin (k + 1) → Fin 3) :=
  {u | (u 0 = 0 ∧ (Fin.tail u : Fin k → Fin 3) ∈ F 0) ∨
       (u 0 = 1 ∧ (Fin.tail u : Fin k → Fin 3) ∈ F 1) ∨
       (u 0 = 2 ∧ (Fin.tail u : Fin k → Fin 3) ∈ F 2)}

private lemma threeFiberFamily_inter_part (k : ℕ) (F : Fin 3 → Set (Fin k → Fin 3)) (i : Fin 3) :
    threeFiberFamily k F ∩ steinerPart k i =
      Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) i '' F i := by
  ext u
  simp only [threeFiberFamily, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_steinerPart_iff,
    Set.mem_image]
  refine ⟨?_, fun ⟨w, hw, hwu⟩ ↦ ?_⟩
  · rintro ⟨hmem, rfl⟩
    refine ⟨Fin.tail u, ?_, Fin.cons_self_tail u⟩
    rcases fin3_eq_zero_or_one_or_two (u 0) with h0 | h1 | h2
    · rw [h0] at hmem ⊢
      exact hmem.elim And.right fun h ↦
        h.elim (fun h' ↦ absurd h'.1 (by decide)) (fun h' ↦ absurd h'.1 (by decide))
    · rw [h1] at hmem ⊢
      exact hmem.elim (fun h' ↦ absurd h'.1 (by decide)) fun h ↦
        h.elim And.right (fun h' ↦ absurd h'.1 (by decide))
    · rw [h2] at hmem ⊢
      exact hmem.elim (fun h' ↦ absurd h'.1 (by decide)) fun h ↦
        h.elim (fun h' ↦ absurd h'.1 (by decide)) And.right
  · subst hwu; simp only [Fin.cons_zero, Fin.tail_cons, and_true]
    rcases fin3_eq_zero_or_one_or_two i with rfl | rfl | rfl
    exacts [.inl ⟨rfl, hw⟩, .inr (.inl ⟨rfl, hw⟩), .inr (.inr ⟨rfl, hw⟩)]

private lemma ncard_threeFiberFamily_part (k : ℕ) (F : Fin 3 → Set (Fin k → Fin 3)) (i : Fin 3) :
    (threeFiberFamily k F ∩ steinerPart k i).ncard = (F i).ncard := by
  rw [threeFiberFamily_inter_part, Set.ncard_image_of_injective _ (finCons_injective k i)]

private lemma induce_threeFiberFamily_part_minOutDegree (k : ℕ)
    (F : Fin 3 → Set (Fin k → Fin 3)) (i : Fin 3) [Fintype ↑(F i)]
    [Fintype ↑(threeFiberFamily k F ∩ steinerPart k i)] :
    ((steinerTournament (k + 1)).induce (threeFiberFamily k F ∩ steinerPart k i)).minOutDegree =
      ((steinerTournament k).induce (F i)).minOutDegree := by
  classical
  have hsub : Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) i '' F i ⊆ steinerPart k i := by
    rintro _ ⟨w, -, rfl⟩; simp
  have hpre :
      {w : Fin k → Fin 3 |
        Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) i w ∈
          Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin 3) i '' F i} = F i := by
    ext w; simp [(finCons_injective k i).eq_iff]
  exact (induce_minOutDegree_eq_of_set_eq (steinerTournament (k + 1))
    (threeFiberFamily_inter_part k F i)).trans
    (((induceSteinerPartSubsetIso k i hsub).minOutDegree_eq).trans
      (induce_minOutDegree_eq_of_set_eq (steinerTournament k) hpre))

private lemma threeFiberFamily_minOutDegree_ge (k : ℕ) (F : Fin 3 → Set (Fin k → Fin 3))
    {b₀ b₁ b₂ c₀ c₁ c₂ : ℕ} (hc₀ : (F 0).ncard = c₀) (hc₁ : (F 1).ncard = c₁)
    (hc₂ : (F 2).ncard = c₂) (hp₀ : 0 < c₀) (hp₁ : 0 < c₁) (hp₂ : 0 < c₂)
    (hb₀ : b₀ ≤ ((steinerTournament k).induceSubgraph (F 0)).minOutDegree)
    (hb₁ : b₁ ≤ ((steinerTournament k).induceSubgraph (F 1)).minOutDegree)
    (hb₂ : b₂ ≤ ((steinerTournament k).induceSubgraph (F 2)).minOutDegree) :
    min (min (b₀ + c₁) (b₁ + c₂)) (b₂ + c₀) ≤
      ((steinerTournament (k + 1)).induceSubgraph (threeFiberFamily k F)).minOutDegree := by
  classical
  rw [Digraph.induceSubgraph_minOutDegree] at hb₀ hb₁ hb₂ ⊢
  have hpart_ne : ∀ i : Fin 3, (threeFiberFamily k F ∩ steinerPart k i).Nonempty := by
    intro i; refine (Set.ncard_pos (Set.toFinite _)).mp ?_
    rw [ncard_threeFiberFamily_part]
    rcases fin3_eq_zero_or_one_or_two i with rfl | rfl | rfl <;> omega
  rw [induce_minOutDegree_steinerTournament_succ_eq_min k (threeFiberFamily k F) hpart_ne,
    induce_threeFiberFamily_part_minOutDegree k F 0,
    induce_threeFiberFamily_part_minOutDegree k F 1,
    induce_threeFiberFamily_part_minOutDegree k F 2,
    ncard_threeFiberFamily_part k F 0, ncard_threeFiberFamily_part k F 1,
    ncard_threeFiberFamily_part k F 2, hc₀, hc₁, hc₂]
  omega

private lemma steinerExtremal_props (k : ℕ) :
    (steinerTightSet k).ncard = (3 ^ k - 1) / 2 ∧
    (steinerUpperSet k).ncard = (3 ^ k + 1) / 2 ∧
    (0 < k → ((3 ^ k - 1) / 2 - k) / 2 ≤
      ((steinerTournament k).induceSubgraph (steinerTightSet k)).minOutDegree) ∧
    ((3 ^ k - 1) / 2 - k) / 2 ≤
      ((steinerTournament k).induceSubgraph (steinerUpperSet k)).minOutDegree := by
  induction k with
  | zero =>
    refine ⟨by simp, ?_, fun h ↦ (Nat.lt_irrefl 0 h).elim, by simp⟩
    rw [steinerUpperSet_zero, Set.ncard_univ, Nat.card_eq_fintype_card, card_steinerVerts]; rfl
  | succ k ih =>
    rcases ih with ⟨hcardT, hcardU, hminT, hminU⟩
    have hodd := odd_three_pow k
    have h2k := two_mul_le_three_pow_sub_one k
    obtain ⟨m, hm⟩ := even_half_three_pow_sub_one_sub k
    have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := Nat.pow_succ'
    let FT : Fin 3 → Set (Fin k → Fin 3) :=
      ![steinerTightSet k, steinerTightSet k, steinerUpperSet k]
    let FU : Fin 3 → Set (Fin k → Fin 3) :=
      ![steinerUpperSet k, steinerTightSet k, steinerUpperSet k]
    have hcardT_succ : (steinerTightSet (k + 1)).ncard = (3 ^ (k + 1) - 1) / 2 := by
      change (threeFiberFamily k FT).ncard = _
      rw [ncard_eq_sum_steinerPart, ncard_threeFiberFamily_part,
        ncard_threeFiberFamily_part, ncard_threeFiberFamily_part]
      change (steinerTightSet k).ncard + (steinerTightSet k).ncard + (steinerUpperSet k).ncard = _
      omega
    have hcardU_succ : (steinerUpperSet (k + 1)).ncard = (3 ^ (k + 1) + 1) / 2 := by
      change (threeFiberFamily k FU).ncard = _
      rw [ncard_eq_sum_steinerPart, ncard_threeFiberFamily_part,
        ncard_threeFiberFamily_part, ncard_threeFiberFamily_part]
      change (steinerUpperSet k).ncard + (steinerTightSet k).ncard + (steinerUpperSet k).ncard = _
      omega
    refine ⟨hcardT_succ, hcardU_succ, fun _ ↦ ?_, ?_⟩
    · rcases k with _ | k'
      · simp
      · have hposT : 0 < (3 ^ (k' + 1) - 1) / 2 := by
          have : 3 ≤ 3 ^ (k' + 1) := by
            simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) (Nat.succ_pos k')
          omega
        have hdT := hminT (Nat.succ_pos k')
        have hge := threeFiberFamily_minOutDegree_ge (k' + 1) FT hcardT hcardT hcardU
          hposT hposT (by omega) hdT hdT hminU
        exact le_trans (by omega) hge
    · rcases k with _ | k'
      · simp
      · have hposT : 0 < (3 ^ (k' + 1) - 1) / 2 := by
          have : 3 ≤ 3 ^ (k' + 1) := by
            simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) (Nat.succ_pos k')
          omega
        have hdT := hminT (Nat.succ_pos k')
        have hge := threeFiberFamily_minOutDegree_ge (k' + 1) FU hcardU hcardT hcardU
          (by omega) hposT (by omega) hminU hdT hminU
        exact le_trans (by omega) hge

/-- For every `k : ℕ`, `steinerTightSet k` has cardinality `(3 ^ k - 1) / 2`. -/
theorem ncard_steinerTightSet (k : ℕ) : (steinerTightSet k).ncard = (3 ^ k - 1) / 2 :=
  (steinerExtremal_props k).1

/-- For every `k : ℕ`, `steinerUpperSet k` has cardinality `(3 ^ k + 1) / 2`. -/
theorem ncard_steinerUpperSet (k : ℕ) : (steinerUpperSet k).ncard = (3 ^ k + 1) / 2 :=
  (steinerExtremal_props k).2.1

/-- **Exact tightness of the minimum out-degree bound (`Subgraph` form)**: for every `k : ℕ`,
`steinerTightSet k` achieves minimum out-degree `((3 ^ k - 1) / 2 - k) / 2` in
`steinerTournament k`. -/
theorem induceSubgraph_minOutDegree_steinerTightSet (k : ℕ) :
    ((steinerTournament k).induceSubgraph (steinerTightSet k)).minOutDegree =
      ((3 ^ k - 1) / 2 - k) / 2 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [Digraph.induceSubgraph_minOutDegree]
    exact induce_minOutDegree_steinerTournament_le k (ncard_steinerTightSet k).le
  · rcases k with _ | k
    · simp
    · exact (steinerExtremal_props (k + 1)).2.2.1 (Nat.succ_pos k)

/-- **Exact tightness of the minimum out-degree bound (natural-number form)**: for every `k : ℕ`,
`steinerTightSet k` achieves minimum out-degree `((3 ^ k - 1) / 2 - k) / 2` in
`steinerTournament k`. -/
theorem induce_minOutDegree_steinerTightSet (k : ℕ) [Fintype ↑(steinerTightSet k)] :
    ((steinerTournament k).induce (steinerTightSet k)).minOutDegree =
      ((3 ^ k - 1) / 2 - k) / 2 := by
  rw [← Digraph.induceSubgraph_minOutDegree]
  exact induceSubgraph_minOutDegree_steinerTightSet k

/-- **Exact tightness of the minimum out-degree bound (real-valued form)**: for every `k : ℕ`,
`steinerTightSet k` achieves real-valued minimum out-degree `(((3 : ℝ) ^ k - 1) / 2 - k) / 2` in
`steinerTournament k`. -/
theorem induce_minOutDegree_steinerTightSet_real (k : ℕ) [Fintype ↑(steinerTightSet k)] :
    (((steinerTournament k).induce (steinerTightSet k)).minOutDegree : ℝ) =
      (((3 : ℝ) ^ k - 1) / 2 - (k : ℝ)) / 2 := by
  rw [induce_minOutDegree_steinerTightSet, cast_steinerBound]

/-- Concrete intended-domain benchmark at `k = 3`: `steinerTournament 3` is a `27`-vertex
`13`-out-regular tournament in which every induced subdigraph on at most `13` vertices has minimum
out-degree at most `5`, and `steinerTightSet 3` is an explicit `13`-vertex subset achieving minimum
out-degree `5`. -/
theorem steinerTournament_three_benchmark :
    Fintype.card (Fin 3 → Fin 3) = 27 ∧
    (steinerTournament 3).IsTournament ∧
    (∀ v : Fin 3 → Fin 3, (steinerTournament 3).outDegree v = 13) ∧
    (∀ (X : Set (Fin 3 → Fin 3)) [Fintype X], X.ncard ≤ 13 →
      ((steinerTournament 3).induce X).minOutDegree ≤ 5) ∧
    (steinerTightSet 3).ncard = 13 ∧
    ((steinerTournament 3).induceSubgraph (steinerTightSet 3)).minOutDegree = 5 := by
  refine ⟨by decide, isTournament_steinerTournament 3, fun v ↦ ?_, fun X _ hX ↦ ?_, ?_, ?_⟩
  · simpa using outDegree_steinerTournament 3 v
  · simpa using induce_minOutDegree_steinerTournament_le 3 (X := X) (by simpa using hX)
  · simpa using ncard_steinerTightSet 3
  · simpa using induceSubgraph_minOutDegree_steinerTightSet 3

end Tightness

end Papers.arxiv_2210_12699
