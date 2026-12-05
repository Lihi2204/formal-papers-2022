module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Kozachinskiy, "Energy Games over Totally Ordered Groups", arXiv:2205.04508,
https://arxiv.org/abs/2205.04508. Original paper copyright (c) 2022 Alexander Kozachinskiy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Computability.Automata.ParityGame.Defs

import Mathlib.Data.List.TakeWhile

/-!
# Infinite Words, Edge-Colored Finite Arenas, Positionality, and Fairly Mixing Conditions

This module formalizes the word-combinatorial and game-theoretic preliminaries from Section 2 of
Alexander Kozachinskiy's paper *Energy Games over Totally Ordered Groups* (`arXiv:2205.04508`),
including finite prefix concatenation, periodic words `x^ω`, cyclic shifts, infinite concatenation
of nonempty words, edge-colored finite turn-based arenas `Arena V C`, general and positional
strategies, half-positionality, bi-positionality, and the Gimbert–Zielonka fairly mixing condition.

## Main declarations

* `Papers.arxiv_2205_04508.prependWord`, `periodicWord`, `IsCyclicShift`, `flattenInf`,
  `periods`, `PrefixIndependent`, `IsPermuting`: finite and infinite word operations, period sets,
  prefix-independence, and letter-permutation invariance.
* `Papers.arxiv_2205_04508.Edge`, `Arena`, `Arena.IsSinkFree`, `Arena.IsPlay`, `Arena.IsPlayFrom`,
  `playColors`, `Strategy`, `PositionalStrategy`, `Arena.IsLegalStrategy`,
  `Arena.IsLegalPositionalStrategy`, `Arena.FollowsStrategy`, `Arena.FollowsPositionalStrategy`,
  `Arena.jointPlay`: edge-colored turn-based arenas over vertex type `V` and color set `C` (reusing
  `ParityPlayer` for Alice = `.eve` and Bob = `.adam`).
* `Papers.arxiv_2205_04508.Arena.IsWinningStrategyFrom`, `Arena.IsWinningPositionalStrategyFrom`,
  `Arena.WinsFrom`, `Arena.WinsPositionallyFrom`, `Arena.not_winsFrom_and_opp`: winning strategies
  and mutual exclusivity.
* `Papers.arxiv_2205_04508.HalfPositional`, `BiPositional`, `FairlyMixing`: positionality
  notions and Definition 1.

## Source correspondence

* `main.tex` (`arXiv:2205.04508`, Section 2):
  * Word notation `C^*`, `C^+`, `C^ω`, `x^ω`, `per(W)`, `PrefixIndependent`, `IsPermuting`
  * Edge-colored arena `⟨V_A, V_B, E⟩`, plays, general and positional strategies, half- or
    bi-positional winning conditions
  * : `FairlyMixing`

## Formalization Notes

None (the minor typesetting typo `V_E` for `V_B` in Section 2 is normalized to `V_A ∪ V_B`).
-/

@[expose] public section

namespace Papers.arxiv_2205_04508

/-! ### 1. Finite, Periodic, and Infinite Words -/

section Words

variable {C : Type*}

/-- Prepends a finite word `x : List C` in front of an infinite sequence `α : ℕ → C`. -/
def prependWord (x : List C) (α : ℕ → C) (n : ℕ) : C :=
  if h : n < x.length then x[n] else α (n - x.length)

/-- Definitional unfolding of `prependWord`. -/
lemma prependWord_def (x : List C) (α : ℕ → C) (n : ℕ) :
    prependWord x α n = if h : n < x.length then x[n] else α (n - x.length) := rfl

/-- Evaluation of `prependWord` strictly inside the prefix `x`. -/
@[simp] lemma prependWord_lt {x : List C} {α : ℕ → C} {n : ℕ} (h : n < x.length) :
    prependWord x α n = x[n] := by simp [prependWord, h]

/-- Evaluation of `prependWord` at or beyond `x.length`. -/
@[simp] lemma prependWord_ge {x : List C} {α : ℕ → C} {n : ℕ} (h : x.length ≤ n) :
    prependWord x α n = α (n - x.length) := by simp [prependWord, Nat.not_lt.mpr h]

/-- Evaluation of `prependWord x α` at `x.length + k`. -/
lemma prependWord_add_length (x : List C) (α : ℕ → C) (k : ℕ) :
    prependWord x α (x.length + k) = α k := by
  rw [prependWord_ge (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Prepending the empty word leaves `α` unchanged. -/
@[simp, grind =] lemma prependWord_nil (α : ℕ → C) : prependWord [] α = α := by
  funext n; simp [prependWord]

/-- Prepending `x ++ y` equals prepending `x` then `y`. -/
@[simp, grind =] lemma prependWord_append (x y : List C) (α : ℕ → C) :
    prependWord (x ++ y) α = prependWord x (prependWord y α) := by
  funext n
  by_cases hx : n < x.length
  · have hxy : n < (x ++ y).length := by simp; omega
    rw [prependWord_lt hxy, prependWord_lt hx, List.getElem_append_left hx]
  · rw [prependWord_ge (Nat.not_lt.mp hx)]
    by_cases hy : n - x.length < y.length
    · have hxy : n < (x ++ y).length := by simp; omega
      rw [prependWord_lt hxy, prependWord_lt hy, List.getElem_append_right (Nat.not_lt.mp hx)]
    · have hxy : (x ++ y).length ≤ n := by simp; omega
      rw [prependWord_ge hxy, prependWord_ge (Nat.not_lt.mp hy), List.length_append, Nat.sub_sub]

/-- Prepending a single letter `c :: x`. -/
lemma prependWord_cons (c : C) (x : List C) (α : ℕ → C) :
    prependWord (c :: x) α = prependWord [c] (prependWord x α) := by
  simpa using prependWord_append [c] x α

/-- Injectivity of `prependWord x` on infinite words. -/
lemma prependWord_right_injective (x : List C) : Function.Injective (prependWord x (C := C)) := by
  intro α β h
  funext k
  have hk := congrFun h (x.length + k)
  simpa using hk

/-- Dropping a finite prefix of length `n` from an infinite word `α`. -/
def dropWord (n : ℕ) (α : ℕ → C) (k : ℕ) : C := α (n + k)

/-- Definitional unfolding of `dropWord`. -/
lemma dropWord_def (n : ℕ) (α : ℕ → C) (k : ℕ) : dropWord n α k = α (n + k) := rfl

/-- Evaluation of `dropWord`. -/
@[simp, grind =] lemma dropWord_apply (n : ℕ) (α : ℕ → C) (k : ℕ) :
    dropWord n α k = α (n + k) := rfl

/-- Taking the first `n` letters of an infinite word `α` as a list of length `n`. -/
def takeWord (n : ℕ) (α : ℕ → C) : List C := (List.range n).map α

/-- Definitional unfolding of `takeWord`. -/
lemma takeWord_def (n : ℕ) (α : ℕ → C) : takeWord n α = (List.range n).map α := rfl

/-- Length of `takeWord n α` is `n`. -/
@[simp, grind =] lemma length_takeWord (n : ℕ) (α : ℕ → C) : (takeWord n α).length = n := by
  simp [takeWord]

/-- Indexing into `takeWord n α`. -/
@[simp, grind =] lemma getElem_takeWord {n : ℕ} {α : ℕ → C} {i : ℕ}
    (hi : i < (takeWord n α).length) : (takeWord n α)[i] = α i := by
  simp [takeWord]

/-- Splitting `α` at position `n` into `takeWord n α` and `dropWord n α`. -/
@[simp] lemma prependWord_takeWord_dropWord (n : ℕ) (α : ℕ → C) :
    prependWord (takeWord n α) (dropWord n α) = α := by
  funext k
  by_cases hk : k < n
  · have hk' : k < (takeWord n α).length := by simpa using hk
    rw [prependWord_lt hk', getElem_takeWord]
  · have hk' : (takeWord n α).length ≤ k := by simpa using Nat.not_lt.mp hk
    rw [prependWord_ge hk', dropWord_apply, length_takeWord, Nat.add_sub_cancel' (Nat.not_lt.mp hk)]

/-- The infinite periodic word `x^ω` obtained by repeating a nonempty word `x : List C`. -/
def periodicWord (x : List C) (hx : x ≠ []) (n : ℕ) : C :=
  x[n % x.length]'(Nat.mod_lt n (List.length_pos_of_ne_nil hx))

/-- Definitional unfolding of `periodicWord`. -/
lemma periodicWord_def (x : List C) (hx : x ≠ []) (n : ℕ) :
    periodicWord x hx n = x[n % x.length]'(Nat.mod_lt n (List.length_pos_of_ne_nil hx)) := rfl

/-- Shifting by `x.length` preserves `periodicWord x hx`. -/
@[simp] lemma periodicWord_add_length (x : List C) (hx : x ≠ []) (n : ℕ) :
    periodicWord x hx (n + x.length) = periodicWord x hx n := by
  simp [periodicWord, Nat.add_mod_right]

/-- Prepending `x` to `periodicWord x hx` recovers `periodicWord x hx`. -/
@[simp] lemma prependWord_periodicWord (x : List C) (hx : x ≠ []) :
    prependWord x (periodicWord x hx) = periodicWord x hx := by
  funext n
  by_cases hn : n < x.length
  · simp [prependWord_lt hn, periodicWord_def, Nat.mod_eq_of_lt hn]
  · have hge := Nat.not_lt.mp hn
    rw [prependWord_ge hge]
    have hpos : 0 < x.length := List.length_pos_of_ne_nil hx
    have hsub : n - x.length + x.length = n := Nat.sub_add_cancel hge
    calc periodicWord x hx (n - x.length)
      _ = periodicWord x hx (n - x.length + x.length) := (periodicWord_add_length x hx _).symm
      _ = periodicWord x hx n := by rw [hsub]

/-- Any fixed point of `prependWord x` for nonempty `x` equals `periodicWord x hx`. -/
lemma eq_periodicWord_of_prependWord_eq {x : List C} (hx : x ≠ []) {α : ℕ → C}
    (h : prependWord x α = α) : α = periodicWord x hx := by
  funext n
  have hpos : 0 < x.length := List.length_pos_of_ne_nil hx
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < x.length
    · have h0 := congrFun h m
      rw [prependWord_lt hm] at h0
      simp [← h0, periodicWord_def, Nat.mod_eq_of_lt hm]
    · have hge := Nat.not_lt.mp hm
      have hsub : m - x.length < m := Nat.sub_lt (lt_of_lt_of_le hpos hge) hpos
      have h0 := congrFun h m
      rw [prependWord_ge hge] at h0
      rw [← h0, ih (m - x.length) hsub]
      have h1 := (periodicWord_add_length x hx (m - x.length)).symm
      rwa [Nat.sub_add_cancel hge] at h1

/-- Repeating `periodicWord x hx` after `k` copies of `x` (`replicate` flattened). -/
lemma periodicWord_replicate_flatten (x : List C) (hx : x ≠ []) {k : ℕ} (hk : 1 ≤ k) :
    periodicWord ((List.replicate k x).flatten) (by
      intro h
      have hlen := congrArg List.length h
      simp only [List.length_flatten, List.map_replicate, List.sum_replicate, nsmul_eq_mul,
        List.length_nil] at hlen
      have hxpos : 0 < x.length := List.length_pos_of_ne_nil hx
      exact Nat.ne_of_gt (Nat.mul_pos (Nat.succ_le_iff.mp hk) hxpos) hlen) =
      periodicWord x hx := by
  have hrep_ne : (List.replicate k x).flatten ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate, nsmul_eq_mul,
      List.length_nil] at hlen
    have hxpos : 0 < x.length := List.length_pos_of_ne_nil hx
    exact Nat.ne_of_gt (Nat.mul_pos (Nat.succ_le_iff.mp hk) hxpos) hlen
  have hpref : ∀ m : ℕ, prependWord ((List.replicate m x).flatten) (periodicWord x hx) =
      periodicWord x hx := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons, prependWord_append, ih, prependWord_periodicWord]
  exact (eq_periodicWord_of_prependWord_eq hrep_ne (hpref k)).symm

/-- Two finite words `x` and `y` are cyclic shifts of each other if `x = u ++ v` and `y = v ++ u`
for some `u, v : List C`. -/
def IsCyclicShift (x y : List C) : Prop :=
  ∃ u v : List C, x = u ++ v ∧ y = v ++ u

/-- Definitional unfolding of `IsCyclicShift`. -/
lemma isCyclicShift_def (x y : List C) :
    IsCyclicShift x y = ∃ u v : List C, x = u ++ v ∧ y = v ++ u := rfl

/-- Characterization of `IsCyclicShift`. -/
@[simp, grind =] lemma isCyclicShift_iff (x y : List C) :
    IsCyclicShift x y ↔ ∃ u v : List C, x = u ++ v ∧ y = v ++ u := Iff.rfl

/-- Reflexivity of `IsCyclicShift`. -/
lemma IsCyclicShift.refl (x : List C) : IsCyclicShift x x := ⟨[], x, rfl, (List.append_nil x).symm⟩

/-- Symmetry of `IsCyclicShift`. -/
lemma IsCyclicShift.symm {x y : List C} (h : IsCyclicShift x y) : IsCyclicShift y x := by
  obtain ⟨u, v, rfl, rfl⟩ := h; exact ⟨v, u, rfl, rfl⟩

/-- Length equality of cyclic shifts. -/
lemma IsCyclicShift.length_eq {x y : List C} (h : IsCyclicShift x y) : x.length = y.length := by
  obtain ⟨u, v, rfl, rfl⟩ := h; simp [Nat.add_comm]

/-- Nonemptiness transfers along `IsCyclicShift`. -/
lemma IsCyclicShift.ne_nil {x y : List C} (h : IsCyclicShift x y) (hx : x ≠ []) : y ≠ [] := by
  intro hy
  apply hx
  rw [← List.length_eq_zero_iff, h.length_eq, hy, List.length_nil]

/-- If `x = u ++ v` and `y = v ++ u` are nonempty cyclic shifts, then `x^ω = u ++ y^ω`. -/
lemma prependWord_periodicWord_cyclicShift {u v : List C} (huv : u ++ v ≠ [])
    (hvu : v ++ u ≠ []) :
    prependWord u (periodicWord (v ++ u) hvu) = periodicWord (u ++ v) huv := by
  apply eq_periodicWord_of_prependWord_eq huv
  calc prependWord (u ++ v) (prependWord u (periodicWord (v ++ u) hvu))
    _ = prependWord u (prependWord (v ++ u) (periodicWord (v ++ u) hvu)) := by
      rw [← prependWord_append, ← prependWord_append, List.append_assoc]
    _ = prependWord u (periodicWord (v ++ u) hvu) := by
      rw [prependWord_periodicWord]

/-- Auxiliary recursion for infinite concatenation `xs k ++ xs (k + 1) ++ ...`. -/
def flattenInfAt {C : Type*} (xs : ℕ → List C) (hxs : ∀ n, xs n ≠ [])
    (k m : ℕ) : C :=
  if h : m < (xs k).length then (xs k)[m]
  else flattenInfAt xs hxs (k + 1) (m - (xs k).length)
termination_by m
decreasing_by
  have hpos : 0 < (xs k).length := List.length_pos_of_ne_nil (hxs k)
  omega

/-- Unfolding lemma for `flattenInfAt` when `m < (xs k).length`. -/
@[simp] lemma flattenInfAt_lt {xs : ℕ → List C} {hxs : ∀ n, xs n ≠ []} {k m : ℕ}
    (h : m < (xs k).length) : flattenInfAt xs hxs k m = (xs k)[m] := by
  rw [flattenInfAt]; simp [h]

/-- Unfolding lemma for `flattenInfAt` when `(xs k).length ≤ m`. -/
lemma flattenInfAt_ge {xs : ℕ → List C} {hxs : ∀ n, xs n ≠ []} {k m : ℕ}
    (h : (xs k).length ≤ m) :
    flattenInfAt xs hxs k m = flattenInfAt xs hxs (k + 1) (m - (xs k).length) := by
  rw [flattenInfAt]; simp [Nat.not_lt.mpr h]

/-- Infinite concatenation `xs 0 ++ xs 1 ++ xs 2 ++ ...` of nonempty finite words. -/
def flattenInf (xs : ℕ → List C) (hxs : ∀ n, xs n ≠ []) : ℕ → C :=
  flattenInfAt xs hxs 0

/-- Definitional unfolding of `flattenInf`. -/
lemma flattenInf_def (xs : ℕ → List C) (hxs : ∀ n, xs n ≠ []) :
    flattenInf xs hxs = flattenInfAt xs hxs 0 := rfl

private lemma flattenInf_congr {xs ys : ℕ → List C} (hxy : xs = ys)
    (hxs : ∀ n, xs n ≠ []) (hys : ∀ n, ys n ≠ []) :
    flattenInf xs hxs = flattenInf ys hys := by
  subst hxy; rfl

/-- `flattenInfAt xs hxs k` equals prepending `xs k` onto `flattenInfAt xs hxs (k + 1)`. -/
lemma flattenInfAt_eq_prependWord (xs : ℕ → List C) (hxs : ∀ n, xs n ≠ []) (k : ℕ) :
    flattenInfAt xs hxs k = prependWord (xs k) (flattenInfAt xs hxs (k + 1)) := by
  funext m
  by_cases hm : m < (xs k).length
  · rw [flattenInfAt_lt hm, prependWord_lt hm]
  · rw [flattenInfAt_ge (Nat.not_lt.mp hm), prependWord_ge (Nat.not_lt.mp hm)]

/-- Shifting `flattenInfAt` index by `k` matches `flattenInf` of the shifted sequence. -/
lemma flattenInfAt_eq_flattenInf_shift (xs : ℕ → List C) (hxs : ∀ n, xs n ≠ []) (k : ℕ) :
    flattenInfAt xs hxs k = flattenInf (fun n ↦ xs (k + n)) (fun n ↦ hxs (k + n)) := by
  funext m
  induction m using Nat.strong_induction_on generalizing xs hxs k with
  | ind m ih =>
    by_cases hm : m < (xs k).length
    · have hm0 : m < ((fun n ↦ xs (k + n)) 0).length := by simpa using hm
      rw [flattenInf_def, flattenInfAt_lt hm, flattenInfAt_lt (xs := fun n ↦ xs (k + n)) hm0]
      simp
    · have hge := Nat.not_lt.mp hm
      have hge0 : ((fun n ↦ xs (k + n)) 0).length ≤ m := by simpa using hge
      have hpos : 0 < (xs k).length := List.length_pos_of_ne_nil (hxs k)
      have hsub : m - (xs k).length < m := by omega
      rw [flattenInf_def, flattenInfAt_ge hge, flattenInfAt_ge (xs := fun n ↦ xs (k + n)) hge0]
      have ih1 := ih (m - (xs k).length) hsub xs hxs (k + 1)
      have ih2 := ih (m - (xs k).length) hsub (fun n ↦ xs (k + n)) (fun n ↦ hxs (k + n)) 1
      have hshift : (fun n ↦ xs (k + 1 + n)) = (fun n ↦ xs (k + (1 + n))) := by
        funext n; congr 1; omega
      have hcongr := congrFun (flattenInf_congr hshift
        (fun n ↦ hxs (k + 1 + n)) (fun n ↦ hxs (k + (1 + n)))) (m - (xs k).length)
      exact ih1.trans (hcongr.trans ih2.symm)

/-- `flattenInf xs hxs` equals `prependWord (xs 0) (flattenInf (fun n ↦ xs (n + 1)) _)`. -/
lemma flattenInf_eq_prependWord (xs : ℕ → List C) (hxs : ∀ n, xs n ≠ []) :
    flattenInf xs hxs =
      prependWord (xs 0) (flattenInf (fun n ↦ xs (n + 1)) (fun n ↦ hxs (n + 1))) := by
  rw [flattenInf_def, flattenInfAt_eq_prependWord, flattenInfAt_eq_flattenInf_shift]
  have hshift : (fun n ↦ xs (1 + n)) = (fun n ↦ xs (n + 1)) := by
    funext n; congr 1; omega
  rw [flattenInf_congr hshift (fun n ↦ hxs (1 + n)) (fun n ↦ hxs (n + 1))]

/-- `flattenInf` of a constant nonempty word `x` equals `periodicWord x hx`. -/
@[simp] lemma flattenInf_const (x : List C) (hx : x ≠ []) :
    flattenInf (fun _ ↦ x) (fun _ ↦ hx) = periodicWord x hx := by
  apply eq_periodicWord_of_prependWord_eq hx
  exact (flattenInf_eq_prependWord (fun _ ↦ x) (fun _ ↦ hx)).symm

/-- Prefix-extraction for `flattenInf`: extracting the first `n` blocks gives a finite prefix. -/
lemma flattenInf_split (xs : ℕ → List C) (hxs : ∀ n, xs n ≠ []) (n : ℕ) :
    prependWord ((List.range n).map xs).flatten
      (flattenInf (fun k ↦ xs (n + k)) (fun k ↦ hxs (n + k))) = flattenInf xs hxs := by
  induction n with
  | zero =>
    have h0 : (fun k ↦ xs (0 + k)) = xs := funext fun k ↦ by simp
    rw [flattenInf_congr h0 (fun k ↦ hxs (0 + k)) hxs]
    simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, prependWord_append]
    have hshift : flattenInf (fun m ↦ xs (k + m)) (fun m ↦ hxs (k + m)) =
        prependWord (xs k) (flattenInf (fun m ↦ xs (k + 1 + m)) (fun m ↦ hxs (k + 1 + m))) := by
      have h := flattenInf_eq_prependWord (fun m ↦ xs (k + m)) (fun m ↦ hxs (k + m))
      have h1 : (fun n ↦ xs (k + (n + 1))) = (fun m ↦ xs (k + 1 + m)) := by
        funext m; congr 1; omega
      rw [flattenInf_congr h1 (fun n ↦ hxs (k + (n + 1))) (fun m ↦ hxs (k + 1 + m))] at h
      exact h
    rw [← hshift]
    exact ih

/-- The set `per(W) = {x ∈ C^+ | x^ω ∈ W}` of periods of periodic words belonging to `W`. -/
def periods (W : Set (ℕ → C)) : Set (List C) :=
  {x : List C | ∃ hx : x ≠ [], periodicWord x hx ∈ W}

/-- Definitional unfolding of `periods`. -/
lemma periods_def (W : Set (ℕ → C)) :
    periods W = {x : List C | ∃ hx : x ≠ [], periodicWord x hx ∈ W} := rfl

/-- Membership characterization for `periods`. -/
@[simp, grind =] lemma mem_periods_iff {W : Set (ℕ → C)} {x : List C} :
    x ∈ periods W ↔ ∃ hx : x ≠ [], periodicWord x hx ∈ W := Iff.rfl

/-- Every word in `periods W` is nonempty. -/
lemma ne_nil_of_mem_periods {W : Set (ℕ → C)} {x : List C} (hx : x ∈ periods W) : x ≠ [] :=
  hx.1

/-- A winning condition `W ⊆ C^ω` is **prefix-independent** if for all `x ∈ C^*` and `α ∈ C^ω`,
`α ∈ W ↔ xα ∈ W`. -/
def PrefixIndependent (W : Set (ℕ → C)) : Prop :=
  ∀ (x : List C) (α : ℕ → C), α ∈ W ↔ prependWord x α ∈ W

/-- Definitional unfolding of `PrefixIndependent`. -/
lemma prefixIndependent_def (W : Set (ℕ → C)) :
    PrefixIndependent W = ∀ (x : List C) (α : ℕ → C), α ∈ W ↔ prependWord x α ∈ W := rfl

/-- Characterization of `PrefixIndependent`. -/
@[simp, grind =] lemma prefixIndependent_iff (W : Set (ℕ → C)) :
    PrefixIndependent W ↔ ∀ (x : List C) (α : ℕ → C), α ∈ W ↔ prependWord x α ∈ W := Iff.rfl

/-- Complement of a prefix-independent winning condition is prefix-independent. -/
lemma PrefixIndependent.compl {W : Set (ℕ → C)} (hW : PrefixIndependent W) :
    PrefixIndependent Wᶜ := fun x α ↦ (hW x α).not

/-- Finite union of two prefix-independent winning conditions is prefix-independent. -/
lemma PrefixIndependent.union {W₁ W₂ : Set (ℕ → C)} (h₁ : PrefixIndependent W₁)
    (h₂ : PrefixIndependent W₂) : PrefixIndependent (W₁ ∪ W₂) := fun x α ↦ by
  simp [h₁ x α, h₂ x α]

/-- A winning condition `W ⊆ C^ω` is **permuting** if it is closed under permuting periods of
periodic sequences. -/
def IsPermuting (W : Set (ℕ → C)) : Prop :=
  ∀ (x y : List C) (hx : x ≠ []) (hy : y ≠ []),
    x.Perm y → periodicWord x hx ∈ W → periodicWord y hy ∈ W

/-- Definitional unfolding of `IsPermuting`. -/
lemma isPermuting_def (W : Set (ℕ → C)) :
    IsPermuting W = ∀ (x y : List C) (hx : x ≠ []) (hy : y ≠ []),
      x.Perm y → periodicWord x hx ∈ W → periodicWord y hy ∈ W := rfl

/-- Characterization of `IsPermuting`. -/
@[simp, grind =] lemma isPermuting_iff (W : Set (ℕ → C)) :
    IsPermuting W ↔ ∀ (x y : List C) (hx : x ≠ []) (hy : y ≠ []),
      x.Perm y → periodicWord x hx ∈ W → periodicWord y hy ∈ W := Iff.rfl

end Words

/-! ### 2. Edge-Colored Finite Arenas, Plays, Strategies, and Positionality -/

section Arenas

/-- An edge `(s, c, t)` in an edge-colored arena over vertices `V` and colors `C`. -/
abbrev Edge (V C : Type*) : Type _ := V × C × V

/-- Source vertex of an edge `(s, c, t)`. -/
def Edge.source {V C : Type*} (e : Edge V C) : V := e.1

/-- Color label of an edge `(s, c, t)`. -/
def Edge.color {V C : Type*} (e : Edge V C) : C := e.2.1

/-- Target vertex of an edge `(s, c, t)`. -/
def Edge.target {V C : Type*} (e : Edge V C) : V := e.2.2

@[simp, grind =] lemma Edge.source_mk {V C : Type*} (s : V) (c : C) (t : V) :
    Edge.source (s, c, t) = s := rfl

@[simp, grind =] lemma Edge.color_mk {V C : Type*} (s : V) (c : C) (t : V) :
    Edge.color (s, c, t) = c := rfl

@[simp, grind =] lemma Edge.target_mk {V C : Type*} (s : V) (c : C) (t : V) :
    Edge.target (s, c, t) = t := rfl

/-- A two-player edge-colored turn-based arena over vertex set `V` and color set `C`, with vertex
ownership (`ParityPlayer.eve` for Alice, `ParityPlayer.adam` for Bob) and edge relation
`edges ⊆ V × C × V`. -/
@[ext]
structure Arena (V C : Type*) where
  /-- Owner of each vertex: `.eve` denotes Alice and `.adam` denotes Bob. -/
  owner : V → ParityPlayer
  /-- Set of directed `C`-colored edges `(s, c, t)`. -/
  edges : Set (Edge V C)

namespace Arena

variable {V C : Type*}

/-- Swapping players (Alice ↔ Bob) on an arena preserves vertices and edges. -/
def swapPlayers (A : Arena V C) : Arena V C where
  owner v := (A.owner v).opp
  edges := A.edges

/-- Definitional unfolding of `Arena.swapPlayers`. -/
lemma swapPlayers_def (A : Arena V C) :
    A.swapPlayers = ⟨fun v ↦ (A.owner v).opp, A.edges⟩ := rfl

@[simp, grind =] lemma swapPlayers_owner (A : Arena V C) (v : V) :
    A.swapPlayers.owner v = (A.owner v).opp := rfl

@[simp, grind =] lemma swapPlayers_edges (A : Arena V C) :
    A.swapPlayers.edges = A.edges := rfl

@[simp, grind =] lemma swapPlayers_swapPlayers (A : Arena V C) :
    A.swapPlayers.swapPlayers = A := by ext <;> simp

/-- Every vertex `v : V` has at least one outgoing edge in `A.edges`. -/
def IsSinkFree (A : Arena V C) : Prop :=
  ∀ v : V, ∃ e ∈ A.edges, e.source = v

/-- Characterization of `Arena.IsSinkFree`. -/
@[simp, grind =] lemma isSinkFree_iff (A : Arena V C) :
    A.IsSinkFree ↔ ∀ v : V, ∃ e ∈ A.edges, e.source = v := Iff.rfl

/-- Sink-freeness is preserved under swapping players. -/
lemma isSinkFree_swapPlayers_iff (A : Arena V C) :
    A.swapPlayers.IsSinkFree ↔ A.IsSinkFree := Iff.rfl

/-- Selects an arbitrary outgoing edge at vertex `v` in a sink-free arena `A`. -/
noncomputable def defaultEdge (A : Arena V C) (hA : A.IsSinkFree) (v : V) : Edge V C :=
  (hA v).choose

/-- `defaultEdge` belongs to `A.edges`. -/
lemma defaultEdge_mem (A : Arena V C) (hA : A.IsSinkFree) (v : V) :
    A.defaultEdge hA v ∈ A.edges := (hA v).choose_spec.1

/-- `defaultEdge` has source `v`. -/
@[simp] lemma defaultEdge_source (A : Arena V C) (hA : A.IsSinkFree) (v : V) :
    (A.defaultEdge hA v).source = v := (hA v).choose_spec.2

/-- An infinite edge sequence `p : ℕ → Edge V C` is a valid play in `A` if every edge belongs to
`A.edges` and consecutive edges match target to source. -/
def IsPlay (A : Arena V C) (p : ℕ → Edge V C) : Prop :=
  ∀ n : ℕ, p n ∈ A.edges ∧ (p (n + 1)).source = (p n).target

/-- Characterization of `Arena.IsPlay`. -/
@[simp, grind =] lemma isPlay_iff (A : Arena V C) (p : ℕ → Edge V C) :
    A.IsPlay p ↔ ∀ n : ℕ, p n ∈ A.edges ∧ (p (n + 1)).source = (p n).target := Iff.rfl

/-- `p` is a valid infinite play starting from vertex `s : V`. -/
def IsPlayFrom (A : Arena V C) (s : V) (p : ℕ → Edge V C) : Prop :=
  (p 0).source = s ∧ A.IsPlay p

/-- Characterization of `Arena.IsPlayFrom`. -/
@[simp, grind =] lemma isPlayFrom_iff (A : Arena V C) (s : V) (p : ℕ → Edge V C) :
    A.IsPlayFrom s p ↔ (p 0).source = s ∧ A.IsPlay p := Iff.rfl

lemma isPlay_swapPlayers_iff (A : Arena V C) (p : ℕ → Edge V C) :
    A.swapPlayers.IsPlay p ↔ A.IsPlay p := Iff.rfl

lemma isPlayFrom_swapPlayers_iff (A : Arena V C) (s : V) (p : ℕ → Edge V C) :
    A.swapPlayers.IsPlayFrom s p ↔ A.IsPlayFrom s p := Iff.rfl

/-- Tail shift `fun n ↦ p (k + n)` of a valid play is a valid play starting from `(p k).source`. -/
lemma IsPlay.shift {A : Arena V C} {p : ℕ → Edge V C} (hp : A.IsPlay p) (k : ℕ) :
    A.IsPlayFrom (p k).source (fun n ↦ p (k + n)) :=
  ⟨rfl, fun n ↦ ⟨(hp (k + n)).1, by simpa [Nat.add_assoc] using (hp (k + n)).2⟩⟩

end Arena

/-- The infinite color word `playColors p = (p 0).color (p 1).color ...` induced by a play. -/
def playColors {V C : Type*} (p : ℕ → Edge V C) (n : ℕ) : C :=
  (p n).color

/-- Definitional unfolding of `playColors`. -/
lemma playColors_def {V C : Type*} (p : ℕ → Edge V C) (n : ℕ) :
    playColors p n = (p n).color := rfl

@[simp, grind =] lemma playColors_apply {V C : Type*} (p : ℕ → Edge V C) (n : ℕ) :
    playColors p n = (p n).color := rfl

/-- Shifting `playColors` by `k` equals `dropWord k (playColors p)`. -/
lemma playColors_shift {V C : Type*} (p : ℕ → Edge V C) (k : ℕ) :
    playColors (fun n ↦ p (k + n)) = dropWord k (playColors p) := rfl

/-- Prepending prefix colors of `k` steps before shifted play recovers `playColors p`. -/
lemma prependWord_playColors_shift {V C : Type*} (p : ℕ → Edge V C) (k : ℕ) :
    prependWord ((List.range k).map (fun i ↦ (p i).color)) (playColors (fun n ↦ p (k + n))) =
      playColors p := by
  change prependWord (takeWord k (playColors p)) (dropWord k (playColors p)) = playColors p
  exact prependWord_takeWord_dropWord k (playColors p)

/-- General (history-dependent) strategy selecting an outgoing edge from the edge history and
current vertex. -/
abbrev Strategy (V C : Type*) : Type _ := List (Edge V C) → V → Edge V C

/-- Positional (memoryless) strategy selecting one outgoing edge per vertex. -/
abbrev PositionalStrategy (V C : Type*) : Type _ := V → Edge V C

namespace Arena

variable {V C : Type*}

/-- Embeds a positional strategy as a history-independent general strategy. -/
def PositionalStrategy.toStrategy (σ : PositionalStrategy V C) : Strategy V C :=
  fun _ v ↦ σ v

/-- Definitional unfolding of `PositionalStrategy.toStrategy`. -/
lemma PositionalStrategy.toStrategy_def (σ : PositionalStrategy V C) :
    PositionalStrategy.toStrategy σ = fun _ v ↦ σ v := rfl

@[simp, grind =] lemma PositionalStrategy.toStrategy_apply (σ : PositionalStrategy V C)
    (hist : List (Edge V C)) (v : V) : PositionalStrategy.toStrategy σ hist v = σ v := rfl

/-- A general strategy `σ` is legal for `player` in `A` if at every vertex owned by `player`, it
chooses an edge in `A.edges` sourced at that vertex. -/
def IsLegalStrategy (A : Arena V C) (player : ParityPlayer) (σ : Strategy V C) : Prop :=
  ∀ (hist : List (Edge V C)) (v : V),
    A.owner v = player → σ hist v ∈ A.edges ∧ (σ hist v).source = v

/-- Characterization of `Arena.IsLegalStrategy`. -/
@[simp, grind =] lemma isLegalStrategy_iff (A : Arena V C) (player : ParityPlayer)
    (σ : Strategy V C) : A.IsLegalStrategy player σ ↔
      ∀ (hist : List (Edge V C)) (v : V),
        A.owner v = player → σ hist v ∈ A.edges ∧ (σ hist v).source = v := Iff.rfl

/-- A positional strategy `σ` is legal for `player` in `A` if for every `v` owned by `player`,
`σ v ∈ A.edges` and `(σ v).source = v`. -/
def IsLegalPositionalStrategy (A : Arena V C) (player : ParityPlayer)
    (σ : PositionalStrategy V C) : Prop :=
  ∀ v : V, A.owner v = player → σ v ∈ A.edges ∧ (σ v).source = v

/-- Characterization of `Arena.IsLegalPositionalStrategy`. -/
@[simp, grind =] lemma isLegalPositionalStrategy_iff (A : Arena V C) (player : ParityPlayer)
    (σ : PositionalStrategy V C) : A.IsLegalPositionalStrategy player σ ↔
      ∀ v : V, A.owner v = player → σ v ∈ A.edges ∧ (σ v).source = v := Iff.rfl

/-- A legal positional strategy lifts to a legal general strategy. -/
lemma IsLegalPositionalStrategy.isLegalStrategy {A : Arena V C} {player : ParityPlayer}
    {σ : PositionalStrategy V C} (hσ : A.IsLegalPositionalStrategy player σ) :
    A.IsLegalStrategy player (PositionalStrategy.toStrategy σ) :=
  fun _ v hv ↦ hσ v hv

lemma isLegalStrategy_swapPlayers_iff (A : Arena V C) (player : ParityPlayer)
    (σ : Strategy V C) :
    A.swapPlayers.IsLegalStrategy player σ ↔ A.IsLegalStrategy player.opp σ := by
  simp [IsLegalStrategy, ParityPlayer.opp_eq_iff]

lemma isLegalPositionalStrategy_swapPlayers_iff (A : Arena V C) (player : ParityPlayer)
    (σ : PositionalStrategy V C) :
    A.swapPlayers.IsLegalPositionalStrategy player σ ↔
      A.IsLegalPositionalStrategy player.opp σ := by
  simp [IsLegalPositionalStrategy, ParityPlayer.opp_eq_iff]

/-- Infinite play `p` conforms to general strategy `σ` for `player` in `A`. -/
def FollowsStrategy (A : Arena V C) (player : ParityPlayer) (σ : Strategy V C)
    (p : ℕ → Edge V C) : Prop :=
  ∀ n : ℕ, A.owner (p n).source = player → p n = σ ((List.range n).map p) (p n).source

/-- Characterization of `Arena.FollowsStrategy`. -/
@[simp, grind =] lemma followsStrategy_iff (A : Arena V C) (player : ParityPlayer)
    (σ : Strategy V C) (p : ℕ → Edge V C) : A.FollowsStrategy player σ p ↔
      ∀ n : ℕ, A.owner (p n).source = player → p n = σ ((List.range n).map p) (p n).source :=
  Iff.rfl

/-- Infinite play `p` conforms to positional strategy `σ` for `player` in `A`. -/
def FollowsPositionalStrategy (A : Arena V C) (player : ParityPlayer)
    (σ : PositionalStrategy V C) (p : ℕ → Edge V C) : Prop :=
  ∀ n : ℕ, A.owner (p n).source = player → p n = σ (p n).source

/-- Characterization of `Arena.FollowsPositionalStrategy`. -/
@[simp, grind =] lemma followsPositionalStrategy_iff (A : Arena V C) (player : ParityPlayer)
    (σ : PositionalStrategy V C) (p : ℕ → Edge V C) : A.FollowsPositionalStrategy player σ p ↔
      ∀ n : ℕ, A.owner (p n).source = player → p n = σ (p n).source := Iff.rfl

lemma followsStrategy_toStrategy_iff (A : Arena V C) (player : ParityPlayer)
    (σ : PositionalStrategy V C) (p : ℕ → Edge V C) :
    A.FollowsStrategy player (PositionalStrategy.toStrategy σ) p ↔
      A.FollowsPositionalStrategy player σ p := Iff.rfl

lemma followsStrategy_swapPlayers_iff (A : Arena V C) (player : ParityPlayer)
    (σ : Strategy V C) (p : ℕ → Edge V C) :
    A.swapPlayers.FollowsStrategy player σ p ↔ A.FollowsStrategy player.opp σ p := by
  simp [FollowsStrategy, ParityPlayer.opp_eq_iff]

lemma followsPositionalStrategy_swapPlayers_iff (A : Arena V C) (player : ParityPlayer)
    (σ : PositionalStrategy V C) (p : ℕ → Edge V C) :
    A.swapPlayers.FollowsPositionalStrategy player σ p ↔
      A.FollowsPositionalStrategy player.opp σ p := by
  simp [FollowsPositionalStrategy, ParityPlayer.opp_eq_iff]

/-- Shifting a play preserves conformity to a positional strategy. -/
lemma FollowsPositionalStrategy.shift {A : Arena V C} {player : ParityPlayer}
    {σ : PositionalStrategy V C} {p : ℕ → Edge V C}
    (h : A.FollowsPositionalStrategy player σ p) (k : ℕ) :
    A.FollowsPositionalStrategy player σ (fun n ↦ p (k + n)) :=
  fun n hn ↦ h (k + n) hn

/-- Next edge selected jointly by Alice's `σ` and Bob's `τ` from history and current vertex. -/
def jointEdge (A : Arena V C) (σ τ : Strategy V C) (hist : List (Edge V C)) (v : V) : Edge V C :=
  match A.owner v with
  | .eve => σ hist v
  | .adam => τ hist v

@[simp, grind =] lemma jointEdge_eve (A : Arena V C) (σ τ : Strategy V C)
    (hist : List (Edge V C)) (v : V) (h : A.owner v = .eve) :
    A.jointEdge σ τ hist v = σ hist v := by simp [jointEdge, h]

@[simp, grind =] lemma jointEdge_adam (A : Arena V C) (σ τ : Strategy V C)
    (hist : List (Edge V C)) (v : V) (h : A.owner v = .adam) :
    A.jointEdge σ τ hist v = τ hist v := by simp [jointEdge, h]

/-- Joint edge prefix `(edges, nextVertex)` after `n` moves from `s`. -/
def jointPrefix (A : Arena V C) (σ τ : Strategy V C) (s : V) : ℕ → List (Edge V C) × V
  | 0 => ([], s)
  | n + 1 =>
    let cur := A.jointPrefix σ τ s n
    let e := A.jointEdge σ τ cur.1 cur.2
    (cur.1 ++ [e], e.target)

@[simp, grind =] lemma jointPrefix_zero (A : Arena V C) (σ τ : Strategy V C) (s : V) :
    A.jointPrefix σ τ s 0 = ([], s) := rfl

lemma jointPrefix_succ (A : Arena V C) (σ τ : Strategy V C) (s : V) (n : ℕ) :
    A.jointPrefix σ τ s (n + 1) =
      let cur := A.jointPrefix σ τ s n
      let e := A.jointEdge σ τ cur.1 cur.2
      (cur.1 ++ [e], e.target) := rfl

/-- The unique infinite play generated by Alice's strategy `σ` and Bob's strategy `τ` from `s`. -/
def jointPlay (A : Arena V C) (σ τ : Strategy V C) (s : V) (n : ℕ) : Edge V C :=
  let cur := A.jointPrefix σ τ s n
  A.jointEdge σ τ cur.1 cur.2

/-- Definitional unfolding of `Arena.jointPlay`. -/
lemma jointPlay_def (A : Arena V C) (σ τ : Strategy V C) (s : V) (n : ℕ) :
    A.jointPlay σ τ s n =
      A.jointEdge σ τ (A.jointPrefix σ τ s n).1 (A.jointPrefix σ τ s n).2 := rfl

private lemma jointPrefix_fst_eq_map_range (A : Arena V C) (σ τ : Strategy V C) (s : V) :
    ∀ n : ℕ, (A.jointPrefix σ τ s n).1 = (List.range n).map (A.jointPlay σ τ s)
  | 0 => rfl
  | n + 1 => by
    rw [jointPrefix_succ]
    dsimp only
    rw [List.range_succ, List.map_append, List.map_singleton,
      ← jointPrefix_fst_eq_map_range A σ τ s n]
    rfl

private lemma jointPlay_source_eq_snd (A : Arena V C) {σ τ : Strategy V C}
    (hσ : A.IsLegalStrategy .eve σ) (hτ : A.IsLegalStrategy .adam τ) (s : V) (n : ℕ) :
    (A.jointPlay σ τ s n).source = (A.jointPrefix σ τ s n).2 := by
  rw [jointPlay_def]
  cases hown : A.owner (A.jointPrefix σ τ s n).2 with
  | eve => rw [jointEdge_eve A σ τ _ _ hown]; exact (hσ _ _ hown).2
  | adam => rw [jointEdge_adam A σ τ _ _ hown]; exact (hτ _ _ hown).2

/-- If `σ` is legal for Alice and `τ` is legal for Bob, `A.jointPlay σ τ s` is a valid play
starting from `s`. -/
theorem isPlayFrom_jointPlay {A : Arena V C} {σ τ : Strategy V C}
    (hσ : A.IsLegalStrategy .eve σ) (hτ : A.IsLegalStrategy .adam τ) (s : V) :
    A.IsPlayFrom s (A.jointPlay σ τ s) := by
  refine ⟨jointPlay_source_eq_snd A hσ hτ s 0, fun n ↦ ⟨?_, ?_⟩⟩
  · rw [jointPlay_def]
    cases hown : A.owner (A.jointPrefix σ τ s n).2 with
    | eve => rw [jointEdge_eve A σ τ _ _ hown]; exact (hσ _ _ hown).1
    | adam => rw [jointEdge_adam A σ τ _ _ hown]; exact (hτ _ _ hown).1
  · rw [jointPlay_source_eq_snd A hσ hτ s (n + 1), jointPrefix_succ]; rfl

/-- `A.jointPlay σ τ s` conforms to Alice's strategy `σ`. -/
lemma followsStrategy_eve_jointPlay {A : Arena V C} {σ τ : Strategy V C}
    (hσ : A.IsLegalStrategy .eve σ) (hτ : A.IsLegalStrategy .adam τ) (s : V) :
    A.FollowsStrategy .eve σ (A.jointPlay σ τ s) := fun n hn ↦ by
  have hsrc := jointPlay_source_eq_snd A hσ hτ s n
  rw [jointPlay_def, jointEdge_eve A σ τ _ _ (hsrc ▸ hn), jointPrefix_fst_eq_map_range]
  congr 1
  exact (hσ _ _ (hsrc ▸ hn)).2.symm

/-- `A.jointPlay σ τ s` conforms to Bob's strategy `τ`. -/
lemma followsStrategy_adam_jointPlay {A : Arena V C} {σ τ : Strategy V C}
    (hσ : A.IsLegalStrategy .eve σ) (hτ : A.IsLegalStrategy .adam τ) (s : V) :
    A.FollowsStrategy .adam τ (A.jointPlay σ τ s) := fun n hn ↦ by
  have hsrc := jointPlay_source_eq_snd A hσ hτ s n
  rw [jointPlay_def, jointEdge_adam A σ τ _ _ (hsrc ▸ hn), jointPrefix_fst_eq_map_range]
  congr 1
  exact (hτ _ _ (hsrc ▸ hn)).2.symm

/-- Uniqueness of the infinite play from `s` conforming to both `σ` (Alice) and `τ` (Bob). -/
theorem jointPlay_unique {A : Arena V C} {σ τ : Strategy V C}
    {s : V} {p : ℕ → Edge V C} (hp : A.IsPlayFrom s p)
    (hFolE : A.FollowsStrategy .eve σ p) (hFolA : A.FollowsStrategy .adam τ p) :
    p = A.jointPlay σ τ s := by
  funext n
  have hsrc : ∀ k : ℕ, (p k).source = (A.jointPrefix σ τ s k).2 ∧
      (List.range k).map p = (A.jointPrefix σ τ s k).1 ∧ p k = A.jointPlay σ τ s k := by
    intro k
    induction k with
    | zero =>
      refine ⟨hp.1, rfl, ?_⟩
      rw [jointPlay_def, jointPrefix_zero]
      cases hown : A.owner s with
      | eve => rw [jointEdge_eve A σ τ _ _ hown]; simpa [hp.1] using hFolE 0 (hp.1 ▸ hown)
      | adam => rw [jointEdge_adam A σ τ _ _ hown]; simpa [hp.1] using hFolA 0 (hp.1 ▸ hown)
    | succ m ih =>
      have hs : (p (m + 1)).source = (A.jointPrefix σ τ s (m + 1)).2 := by
        rw [(hp.2 m).2, ih.2.2, jointPrefix_succ]
        rfl
      have hlist : (List.range (m + 1)).map p = (A.jointPrefix σ τ s (m + 1)).1 := by
        rw [List.range_succ, List.map_append, List.map_singleton, ih.2.1, ih.2.2,
          jointPrefix_succ, jointPlay_def]
      refine ⟨hs, hlist, ?_⟩
      rw [jointPlay_def, ← hs, ← hlist]
      cases hown : A.owner (p (m + 1)).source with
      | eve => rw [jointEdge_eve A σ τ _ _ hown]; exact hFolE (m + 1) hown
      | adam => rw [jointEdge_adam A σ τ _ _ hown]; exact hFolA (m + 1) hown
  exact (hsrc n).2.2

/-- A general strategy `σ` is winning for `player` from `s` w.r.t. winning condition `W` if `σ` is
legal for `player` and every valid play from `s` conforming to `σ` has color word in `W` (for
Alice = `.eve`) or outside `W` (for Bob = `.adam`). -/
def IsWinningStrategyFrom (A : Arena V C) (player : ParityPlayer) (W : Set (ℕ → C))
    (σ : Strategy V C) (s : V) : Prop :=
  A.IsLegalStrategy player σ ∧
    ∀ p : ℕ → Edge V C, A.IsPlayFrom s p → A.FollowsStrategy player σ p →
      match player with
      | .eve => playColors p ∈ W
      | .adam => playColors p ∉ W

/-- Characterization of `Arena.IsWinningStrategyFrom` for Alice (`.eve`). -/
@[simp, grind =] lemma isWinningStrategyFrom_eve_iff (A : Arena V C) (W : Set (ℕ → C))
    (σ : Strategy V C) (s : V) : A.IsWinningStrategyFrom .eve W σ s ↔
      A.IsLegalStrategy .eve σ ∧
        ∀ p : ℕ → Edge V C, A.IsPlayFrom s p → A.FollowsStrategy .eve σ p → playColors p ∈ W :=
  Iff.rfl

/-- Characterization of `Arena.IsWinningStrategyFrom` for Bob (`.adam`). -/
@[simp, grind =] lemma isWinningStrategyFrom_adam_iff (A : Arena V C) (W : Set (ℕ → C))
    (σ : Strategy V C) (s : V) : A.IsWinningStrategyFrom .adam W σ s ↔
      A.IsLegalStrategy .adam σ ∧
        ∀ p : ℕ → Edge V C, A.IsPlayFrom s p → A.FollowsStrategy .adam σ p → playColors p ∉ W :=
  Iff.rfl

/-- Positional winning strategy predicate for `player` from `s` w.r.t. `W`. -/
def IsWinningPositionalStrategyFrom (A : Arena V C) (player : ParityPlayer) (W : Set (ℕ → C))
    (σ : PositionalStrategy V C) (s : V) : Prop :=
  A.IsWinningStrategyFrom player W (PositionalStrategy.toStrategy σ) s

/-- Characterization of `Arena.IsWinningPositionalStrategyFrom` for Alice (`.eve`). -/
@[simp, grind =] lemma isWinningPositionalStrategyFrom_eve_iff (A : Arena V C) (W : Set (ℕ → C))
    (σ : PositionalStrategy V C) (s : V) : A.IsWinningPositionalStrategyFrom .eve W σ s ↔
      A.IsLegalPositionalStrategy .eve σ ∧
        ∀ p : ℕ → Edge V C, A.IsPlayFrom s p → A.FollowsPositionalStrategy .eve σ p →
          playColors p ∈ W := by
  simp [IsWinningPositionalStrategyFrom, IsLegalPositionalStrategy, IsLegalStrategy]

/-- Characterization of `Arena.IsWinningPositionalStrategyFrom` for Bob (`.adam`). -/
@[simp, grind =] lemma isWinningPositionalStrategyFrom_adam_iff (A : Arena V C) (W : Set (ℕ → C))
    (σ : PositionalStrategy V C) (s : V) : A.IsWinningPositionalStrategyFrom .adam W σ s ↔
      A.IsLegalPositionalStrategy .adam σ ∧
        ∀ p : ℕ → Edge V C, A.IsPlayFrom s p → A.FollowsPositionalStrategy .adam σ p →
          playColors p ∉ W := by
  simp [IsWinningPositionalStrategyFrom, IsLegalPositionalStrategy, IsLegalStrategy]

lemma isWinningStrategyFrom_swapPlayers_eve_iff (A : Arena V C) (W : Set (ℕ → C))
    (σ : Strategy V C) (s : V) :
    A.swapPlayers.IsWinningStrategyFrom .eve Wᶜ σ s ↔ A.IsWinningStrategyFrom .adam W σ s := by
  simp [IsWinningStrategyFrom, IsLegalStrategy, FollowsStrategy, ParityPlayer.opp_eq_iff]

lemma isWinningPositionalStrategyFrom_swapPlayers_eve_iff (A : Arena V C)
    (W : Set (ℕ → C)) (σ : PositionalStrategy V C) (s : V) :
    A.swapPlayers.IsWinningPositionalStrategyFrom .eve Wᶜ σ s ↔
      A.IsWinningPositionalStrategyFrom .adam W σ s := by
  simp only [IsWinningPositionalStrategyFrom, isWinningStrategyFrom_swapPlayers_eve_iff]

/-- `player` has a (general) winning strategy from `s` in `A` w.r.t. `W`. -/
def WinsFrom (A : Arena V C) (player : ParityPlayer) (W : Set (ℕ → C)) (s : V) : Prop :=
  ∃ σ : Strategy V C, A.IsWinningStrategyFrom player W σ s

/-- Characterization of `Arena.WinsFrom`. -/
@[simp, grind =] lemma winsFrom_iff (A : Arena V C) (player : ParityPlayer) (W : Set (ℕ → C))
    (s : V) : A.WinsFrom player W s ↔ ∃ σ : Strategy V C, A.IsWinningStrategyFrom player W σ s :=
  Iff.rfl

/-- `player` has a positional winning strategy from `s` in `A` w.r.t. `W`. -/
def WinsPositionallyFrom (A : Arena V C) (player : ParityPlayer) (W : Set (ℕ → C)) (s : V) :
    Prop :=
  ∃ σ : PositionalStrategy V C, A.IsWinningPositionalStrategyFrom player W σ s

/-- Characterization of `Arena.WinsPositionallyFrom`. -/
@[simp, grind =] lemma winsPositionallyFrom_iff (A : Arena V C) (player : ParityPlayer)
    (W : Set (ℕ → C)) (s : V) : A.WinsPositionallyFrom player W s ↔
      ∃ σ : PositionalStrategy V C, A.IsWinningPositionalStrategyFrom player W σ s := Iff.rfl

lemma winsFrom_swapPlayers_eve_iff (A : Arena V C) (W : Set (ℕ → C)) (s : V) :
    A.swapPlayers.WinsFrom .eve Wᶜ s ↔ A.WinsFrom .adam W s := by
  simp only [WinsFrom, isWinningStrategyFrom_swapPlayers_eve_iff]

/-- Mutual exclusivity: Alice and Bob cannot both have winning strategies from `s` w.r.t. `W`. -/
theorem not_winsFrom_and_opp (A : Arena V C) (player : ParityPlayer) (W : Set (ℕ → C)) (s : V) :
    ¬ (A.WinsFrom player W s ∧ A.WinsFrom player.opp W s) := by
  cases player with
  | eve =>
    rintro ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩
    have hp := A.isPlayFrom_jointPlay hσ.1 hτ.1 s
    have hE := hσ.2 _ hp (A.followsStrategy_eve_jointPlay hσ.1 hτ.1 s)
    have hA := hτ.2 _ hp (A.followsStrategy_adam_jointPlay hσ.1 hτ.1 s)
    exact hA hE
  | adam =>
    rintro ⟨⟨τ, hτ⟩, ⟨σ, hσ⟩⟩
    have hp := A.isPlayFrom_jointPlay hσ.1 hτ.1 s
    have hE := hσ.2 _ hp (A.followsStrategy_eve_jointPlay hσ.1 hτ.1 s)
    have hA := hτ.2 _ hp (A.followsStrategy_adam_jointPlay hσ.1 hτ.1 s)
    exact hA hE

end Arena

end Arenas

/-! ### 3. Half-Positionality, Bi-Positionality, and Fairly Mixing Winning Conditions -/

section Positionality

/-- A winning condition `W ⊆ C^ω` over a color set `C` is **half-positional** (uniformly over every
finite sink-free arena `A` over `C`) if there exists a positional strategy `σ` of Alice such that
for every node `s`, if `σ` is not winning w.r.t. `W` from `s`, then Bob has a winning strategy
w.r.t. `W` from `s`. -/
def HalfPositional {C : Type*} (W : Set (ℕ → C)) : Prop :=
  ∀ (V : Type) [Finite V] (A : Arena V C), A.IsSinkFree →
    ∃ σ : PositionalStrategy V C, A.IsLegalPositionalStrategy .eve σ ∧
      ∀ s : V, ¬ A.IsWinningPositionalStrategyFrom .eve W σ s → A.WinsFrom .adam W s

/-- Definitional unfolding of `HalfPositional`. -/
lemma halfPositional_def {C : Type*} (W : Set (ℕ → C)) :
    HalfPositional W = (∀ (V : Type) [Finite V] (A : Arena V C), A.IsSinkFree →
      ∃ σ : PositionalStrategy V C, A.IsLegalPositionalStrategy .eve σ ∧
        ∀ s : V, ¬ A.IsWinningPositionalStrategyFrom .eve W σ s → A.WinsFrom .adam W s) := rfl

/-- Characterization of `HalfPositional`. -/
@[simp, grind =] lemma halfPositional_iff {C : Type*} (W : Set (ℕ → C)) :
    HalfPositional W ↔ ∀ (V : Type) [Finite V] (A : Arena V C), A.IsSinkFree →
      ∃ σ : PositionalStrategy V C, A.IsLegalPositionalStrategy .eve σ ∧
        ∀ s : V, ¬ A.IsWinningPositionalStrategyFrom .eve W σ s → A.WinsFrom .adam W s := Iff.rfl

/-- A winning condition `W ⊆ C^ω` over a color set `C` is **bi-positional** if both `W` and `Wᶜ`
are half-positional. -/
def BiPositional {C : Type*} (W : Set (ℕ → C)) : Prop :=
  HalfPositional W ∧ HalfPositional Wᶜ

/-- Definitional unfolding of `BiPositional`. -/
lemma biPositional_def {C : Type*} (W : Set (ℕ → C)) :
    BiPositional W = (HalfPositional W ∧ HalfPositional Wᶜ) := rfl

/-- Characterization of `BiPositional`. -/
@[simp, grind =] lemma biPositional_iff {C : Type*} (W : Set (ℕ → C)) :
    BiPositional W ↔ HalfPositional W ∧ HalfPositional Wᶜ := Iff.rfl

/-- Symmetry of `BiPositional` under complementation. -/
lemma BiPositional.compl {C : Type*} {W : Set (ℕ → C)} (h : BiPositional W) :
    BiPositional Wᶜ :=
  ⟨h.2, by simpa only [compl_compl] using h.1⟩

/-- If `W` is half-positional on `V : Type`, it transfers to finite arenas in arbitrary
universes. -/
theorem HalfPositional.of_finite {C V : Type*} [Finite V] {W : Set (ℕ → C)}
    (hW : HalfPositional W) {A : Arena V C} (hSink : A.IsSinkFree) :
    ∃ σ : PositionalStrategy V C, A.IsLegalPositionalStrategy .eve σ ∧
      ∀ s : V, ¬ A.IsWinningPositionalStrategyFrom .eve W σ s → A.WinsFrom .adam W s := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let mapEdge (ed : Edge (Fin n) C) : Edge V C := (e.symm ed.1, ed.2.1, e.symm ed.2.2)
  let unmapEdge (ed : Edge V C) : Edge (Fin n) C := (e ed.1, ed.2.1, e ed.2.2)
  let A' : Arena (Fin n) C :=
    { owner := fun i ↦ A.owner (e.symm i)
      edges := {edge | mapEdge edge ∈ A.edges} }
  have hSink' : A'.IsSinkFree := fun i ↦ by
    obtain ⟨ed, hed, hsrc⟩ := hSink (e.symm i)
    refine ⟨unmapEdge ed, ?_, ?_⟩
    · have hmem : mapEdge (unmapEdge ed) = ed := by
        rcases ed with ⟨s, c, t⟩
        simp [mapEdge, unmapEdge]
      simpa [A', hmem] using hed
    · change e ed.source = i
      rw [hsrc, e.apply_symm_apply]
  obtain ⟨σ', hσ'_leg, hσ'_win⟩ := hW (Fin n) A' hSink'
  let σ : PositionalStrategy V C := fun v ↦ mapEdge (σ' (e v))
  have hσ_leg : A.IsLegalPositionalStrategy .eve σ := fun v hv ↦ by
    have hleg' := hσ'_leg (e v) (by simpa [A'] using hv)
    refine ⟨hleg'.1, ?_⟩
    change e.symm (σ' (e v)).source = v
    rw [hleg'.2, e.symm_apply_apply]
  refine ⟨σ, hσ_leg, fun s hs ↦ ?_⟩
  have unmap_play (p : ℕ → Edge V C) (hp : A.IsPlayFrom s p) :
      A'.IsPlayFrom (e s) (fun k ↦ unmapEdge (p k)) := by
    refine ⟨?_, fun k ↦ ⟨?_, ?_⟩⟩
    · change e (p 0).source = e s
      rw [hp.1]
    · have hmem : mapEdge (unmapEdge (p k)) = p k := by
        rcases p k with ⟨u, c, w⟩
        simp [mapEdge, unmapEdge]
      simpa [A', hmem] using (hp.2 k).1
    · change e (p (k + 1)).source = e (p k).target
      rw [(hp.2 k).2]
  have unmap_map (ed : Edge (Fin n) C) : unmapEdge (mapEdge ed) = ed := by
    rcases ed with ⟨u, c, w⟩
    simp [mapEdge, unmapEdge]
  have hs' : ¬ A'.IsWinningPositionalStrategyFrom .eve W σ' (e s) := by
    intro hwin
    apply hs
    refine (A.isWinningPositionalStrategyFrom_eve_iff W σ s).mpr ⟨hσ_leg, fun p hp hfol ↦ ?_⟩
    let p' : ℕ → Edge (Fin n) C := fun k ↦ unmapEdge (p k)
    have hfol' : A'.FollowsPositionalStrategy .eve σ' p' := fun k hk ↦ by
      have hown : A.owner (p k).source = .eve := by
        simpa [A', p', unmapEdge, Edge.source] using hk
      have hpk := hfol k hown
      have hsrc_eq : (σ (p k).source).source = (p k).source := (hσ_leg (p k).source hown).2
      change unmapEdge (p k) = σ' (e (p k).source)
      rw [hpk, hsrc_eq]
      exact unmap_map (σ' (e (p k).source))
    have hcol : playColors p = playColors p' := funext fun k ↦ rfl
    rw [hcol]
    exact ((A'.isWinningPositionalStrategyFrom_eve_iff W σ' (e s)).mp hwin).2
      p' (unmap_play p hp) hfol'
  obtain ⟨τ', hτ'_leg, hτ'_win⟩ := hσ'_win (e s) hs'
  let τ : Strategy V C := fun hist v ↦ mapEdge (τ' (hist.map unmapEdge) (e v))
  have hτ_leg : A.IsLegalStrategy .adam τ := fun hist v hv ↦ by
    have hleg' := hτ'_leg (hist.map unmapEdge) (e v) (by simpa [A'] using hv)
    refine ⟨hleg'.1, ?_⟩
    change e.symm (τ' (hist.map unmapEdge) (e v)).source = v
    rw [hleg'.2, e.symm_apply_apply]
  refine ⟨τ, hτ_leg, fun p hp hfol ↦ ?_⟩
  let p' : ℕ → Edge (Fin n) C := fun k ↦ unmapEdge (p k)
  have hfol' : A'.FollowsStrategy .adam τ' p' := fun k hk ↦ by
    have hown : A.owner (p k).source = .adam := by
      simpa [A', p', unmapEdge, Edge.source] using hk
    have hpk := hfol k hown
    have hsrc_eq : (τ ((List.range k).map p) (p k).source).source = (p k).source :=
      (hτ_leg ((List.range k).map p) (p k).source hown).2
    have hmap : (List.range k).map p' = ((List.range k).map p).map unmapEdge := by
      simp [p', List.map_map, Function.comp_def]
    change unmapEdge (p k) = τ' ((List.range k).map p') (e (p k).source)
    rw [hpk, hsrc_eq, hmap]
    exact unmap_map (τ' (((List.range k).map p).map unmapEdge) (e (p k).source))
  have hcol : playColors p = playColors p' := funext fun k ↦ rfl
  rw [hcol]
  exact hτ'_win p' (unmap_play p hp) hfol'

/-- Gimbert–Zielonka (2004) fairly mixing condition (Definition 1, )
for a winning condition `W ⊆ C^ω`. -/
def FairlyMixing {C : Type*} (W : Set (ℕ → C)) : Prop :=
  (∀ (x : List C) (α β : ℕ → C),
    prependWord x α ∉ W ∧ prependWord x β ∈ W → α ∉ W ∧ β ∈ W) ∧
  (∀ S ∈ ({W, Wᶜ} : Set (Set (ℕ → C))), ∀ (x : List C) (hx : x ≠ []) (α : ℕ → C),
    periodicWord x hx ∈ S ∧ α ∈ S → prependWord x α ∈ S) ∧
  (∀ S ∈ ({W, Wᶜ} : Set (Set (ℕ → C))), ∀ (xs : ℕ → List C) (hxs : ∀ n, xs n ≠ []),
    flattenInf (fun k ↦ xs (2 * k)) (fun k ↦ hxs (2 * k)) ∈ S ∧
    flattenInf (fun k ↦ xs (2 * k + 1)) (fun k ↦ hxs (2 * k + 1)) ∈ S ∧
    (∀ n, periodicWord (xs n) (hxs n) ∈ S) →
    flattenInf xs hxs ∈ S)

/-- Definitional unfolding of `FairlyMixing`. -/
lemma fairlyMixing_def {C : Type*} (W : Set (ℕ → C)) :
    FairlyMixing W =
      ((∀ (x : List C) (α β : ℕ → C),
        prependWord x α ∉ W ∧ prependWord x β ∈ W → α ∉ W ∧ β ∈ W) ∧
      (∀ S ∈ ({W, Wᶜ} : Set (Set (ℕ → C))), ∀ (x : List C) (hx : x ≠ []) (α : ℕ → C),
        periodicWord x hx ∈ S ∧ α ∈ S → prependWord x α ∈ S) ∧
      (∀ S ∈ ({W, Wᶜ} : Set (Set (ℕ → C))), ∀ (xs : ℕ → List C) (hxs : ∀ n, xs n ≠ []),
        flattenInf (fun k ↦ xs (2 * k)) (fun k ↦ hxs (2 * k)) ∈ S ∧
        flattenInf (fun k ↦ xs (2 * k + 1)) (fun k ↦ hxs (2 * k + 1)) ∈ S ∧
        (∀ n, periodicWord (xs n) (hxs n) ∈ S) →
        flattenInf xs hxs ∈ S)) := rfl

/-- Characterization of `FairlyMixing`. -/
@[simp, grind =] lemma fairlyMixing_iff {C : Type*} (W : Set (ℕ → C)) :
    FairlyMixing W ↔
      (∀ (x : List C) (α β : ℕ → C),
        prependWord x α ∉ W ∧ prependWord x β ∈ W → α ∉ W ∧ β ∈ W) ∧
      (∀ S ∈ ({W, Wᶜ} : Set (Set (ℕ → C))), ∀ (x : List C) (hx : x ≠ []) (α : ℕ → C),
        periodicWord x hx ∈ S ∧ α ∈ S → prependWord x α ∈ S) ∧
      (∀ S ∈ ({W, Wᶜ} : Set (Set (ℕ → C))), ∀ (xs : ℕ → List C) (hxs : ∀ n, xs n ≠ []),
        flattenInf (fun k ↦ xs (2 * k)) (fun k ↦ hxs (2 * k)) ∈ S ∧
        flattenInf (fun k ↦ xs (2 * k + 1)) (fun k ↦ hxs (2 * k + 1)) ∈ S ∧
        (∀ n, periodicWord (xs n) (hxs n) ∈ S) →
        flattenInf xs hxs ∈ S) := Iff.rfl

/-- Symmetry of `FairlyMixing` under complementation. -/
lemma FairlyMixing.compl {C : Type*} {W : Set (ℕ → C)} (hW : FairlyMixing W) :
    FairlyMixing Wᶜ := by
  refine ⟨fun x α β ⟨hα, hβ⟩ ↦ ?_, ?_, ?_⟩
  · have h := hW.1 x β α ⟨by simpa using hβ, by simpa using hα⟩
    exact ⟨by simpa using h.2, by simpa using h.1⟩
  · intro S hS
    apply hW.2.1 S
    simpa [compl_compl, Set.pair_comm] using hS
  · intro S hS
    apply hW.2.2 S
    simpa [compl_compl, Set.pair_comm] using hS

end Positionality

end Papers.arxiv_2205_04508
