module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Jin, István Tomon, "Ramsey numbers
   of semi-algebraic and semi-linear hypergraphs", arXiv:2208.01010,
   https://arxiv.org/abs/2208.01010, DOI: https://doi.org/10.1016/j.jctb.2023.07.002. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Monotone.RowMonotone
public import PaperLib.Combinatorics.Hypergraph.CliqueIndep
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Domination Hypergraphs: Definitions, Concrete Witness, and Reduction Helpers

This module provides the core definitions, concrete `3 × 5` matrix verification, and reusable
arithmetic and submatrix-reduction lemmas for Section 3.3 ("Integer matrices and domination
hypergraphs") of Jin and Tomon, *Ramsey numbers of semi-algebraic and semi-linear hypergraphs*
(`arXiv:2208.01010`), under standard Lean axioms.

Given an integer matrix `P : Matrix (Fin r) (Fin N) ℤ` and an integer threshold `h : ℤ`, the
**domination hypergraph** of `(P, h)` is the partial edge-coloring of the complete `r`-uniform
hypergraph on `Fin N` with `r + 1` colors (`0, 1, ..., r`) in which an ordered `r`-tuple
`q₀ < ⋯ < q_{r-1}` receives:
- color `0` if `P i (q i) ≤ h` for every `i : Fin r`;
- color `j.succ` (for `j : Fin r`) if `h + 4 ≤ P j (q j)` and `P i (q i) + 2 ≤ P j (q j)` for
  every `i ≠ j`;
- no color otherwise.

## Main declarations

- `Papers.arxiv_2208_01010.dominationColor`, `dominationColor_def`,
  `dominationColor_eq_some_zero_iff`, `dominationColor_eq_some_succ_iff`,
  `dominationColor_eq_none_iff`, `dominationColor_eq_some_iff`, `dominationColor_unique_succ`
- `Papers.arxiv_2208_01010.dominationColorHypergraph`, `dominationColorHypergraph_def`,
  `mem_dominationColorHypergraph_edges_iff`, `mem_dominationColorHypergraph_edges_of_card`
- `Papers.arxiv_2208_01010.IsDominationMonoClique`, `isDominationMonoClique_def`,
  `isDominationMonoClique_iff`, `isDominationMonoClique_iff_strictMono`,
  `isDominationMonoClique_one_zero_iff`, `isDominationMonoClique_one_succ_iff`
- `Papers.arxiv_2208_01010.fig1Matrix`, `isRowIncreasing_fig1Matrix`, `fig1_domination_edges`
- Reduction helpers for `Papers/arxiv_2208_01010/Domination.lean`:
  `strictMono_fin_int_add_le`, `strictAnti_fin_int_add_le`, `rpow_scale_div_three`,
  `rpow_case12_bound`, `case3_card_bound`, `add_two_le_rpow_alpha`,
  `isDominationMonoClique_of_submatrix_cast`, `not_isDominationMonoClique_zero_of_star`,
  `exists_color_of_row_drop`, `reduce_update_row_submatrix`.

## Source correspondence

Source file: `main.tex` (`arXiv:2208.01010v2`).

- Section 3.3 (domination hypergraph definition): `dominationColor`, `dominationColorHypergraph`,
  `IsDominationMonoClique`.
- Figure 1 (`fig:domination-coloring`): `fig1Matrix`, `isRowIncreasing_fig1Matrix`,
  `fig1_domination_edges_zero`, `fig1_domination_edges_one`, `fig1_domination_edges_two`,
  `fig1_domination_edges_three`, `fig1_domination_edges`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_01010

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Domination coloring and hypergraph definitions -/

section DominationDef

variable {r N : ℕ}

/-- The partial `(r + 1)`-coloring assigned by an integer matrix `P : Matrix (Fin r) (Fin N) ℤ`
and threshold `h : ℤ` to an `r`-tuple of column indices `q : Fin r → Fin N`.
Returns `some 0` when all `P i (q i) ≤ h`, `some j.succ` when `h + 4 ≤ P j (q j)` and
`P i (q i) + 2 ≤ P j (q j)` for all `i ≠ j`, and `none` otherwise. -/
def dominationColor (P : Matrix (Fin r) (Fin N) ℤ) (h : ℤ) (q : Fin r → Fin N) :
    Option (Fin (r + 1)) :=
  if ∀ i : Fin r, P i (q i) ≤ h then
    some 0
  else
    ((List.finRange r).find? fun j ↦
      decide (h + 4 ≤ P j (q j) ∧ ∀ i : Fin r, i ≠ j → P i (q i) + 2 ≤ P j (q j))).map Fin.succ

/-- Definitional unfolding of `dominationColor`. -/
lemma dominationColor_def (P : Matrix (Fin r) (Fin N) ℤ) (h : ℤ) (q : Fin r → Fin N) :
    dominationColor P h q =
      if ∀ i : Fin r, P i (q i) ≤ h then
        some 0
      else
        ((List.finRange r).find? fun j ↦
          decide (h + 4 ≤ P j (q j) ∧
            ∀ i : Fin r, i ≠ j → P i (q i) + 2 ≤ P j (q j))).map Fin.succ := by
  rfl

/-- Uniqueness of a dominating row index `j`: at most one `j : Fin r` can satisfy
`∀ i ≠ j, P i (q i) + 2 ≤ P j (q j)`. -/
lemma dominationColor_unique_succ {P : Matrix (Fin r) (Fin N) ℤ} {q : Fin r → Fin N}
    {j₁ j₂ : Fin r}
    (h₁ : ∀ i : Fin r, i ≠ j₁ → P i (q i) + 2 ≤ P j₁ (q j₁))
    (h₂ : ∀ i : Fin r, i ≠ j₂ → P i (q i) + 2 ≤ P j₂ (q j₂)) : j₁ = j₂ := by
  by_contra hne
  have := h₁ j₂ (Ne.symm hne)
  have := h₂ j₁ hne
  omega

/-- Characterization of color `0` in `dominationColor`. -/
@[simp, grind =]
lemma dominationColor_eq_some_zero_iff {P : Matrix (Fin r) (Fin N) ℤ} {h : ℤ} {q : Fin r → Fin N} :
    dominationColor P h q = some 0 ↔ ∀ i : Fin r, P i (q i) ≤ h := by
  rw [dominationColor_def]
  split_ifs with h0
  · simp [h0]
  · simp only [h0, iff_false]
    intro hmap
    rcases Option.map_eq_some_iff.mp hmap with ⟨j, -, hj⟩
    exact Fin.succ_ne_zero j hj

/-- Characterization of color `j.succ` in `dominationColor`. -/
@[simp, grind =]
lemma dominationColor_eq_some_succ_iff {P : Matrix (Fin r) (Fin N) ℤ} {h : ℤ} {q : Fin r → Fin N}
    {j : Fin r} :
    dominationColor P h q = some j.succ ↔
      h + 4 ≤ P j (q j) ∧ ∀ i : Fin r, i ≠ j → P i (q i) + 2 ≤ P j (q j) := by
  rw [dominationColor_def]
  split_ifs with h0
  · constructor
    · intro hEq
      exact absurd (Option.some.inj hEq) (Fin.succ_ne_zero j).symm
    · rintro ⟨hge, -⟩
      have := h0 j
      omega
  · rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨j', hfind, hsucc⟩
      have hjj : j' = j := Fin.succ_injective _ hsucc
      subst hjj
      have hdec := List.find?_some hfind
      exact of_decide_eq_true hdec
    · intro hj
      have hisSome : ((List.finRange r).find? fun j' ↦
          decide (h + 4 ≤ P j' (q j') ∧
            ∀ i : Fin r, i ≠ j' → P i (q i) + 2 ≤ P j' (q j'))).isSome :=
        List.find?_isSome.mpr ⟨j, List.mem_finRange j, decide_eq_true hj⟩
      rcases Option.isSome_iff_exists.mp hisSome with ⟨j', hfind⟩
      have hdec := List.find?_some hfind
      have hj' := of_decide_eq_true hdec
      have hjj : j' = j := dominationColor_unique_succ hj'.2 hj.2
      exact ⟨j', hfind, congrArg Fin.succ hjj⟩

/-- Characterization of an uncolored tuple (`none`) in `dominationColor`. -/
lemma dominationColor_eq_none_iff {P : Matrix (Fin r) (Fin N) ℤ} {h : ℤ} {q : Fin r → Fin N} :
    dominationColor P h q = none ↔
      (∃ i : Fin r, h < P i (q i)) ∧
      ∀ j : Fin r, P j (q j) < h + 4 ∨ ∃ i : Fin r, i ≠ j ∧ P j (q j) < P i (q i) + 2 := by
  constructor
  · intro hnone
    constructor
    · by_contra hall
      push Not at hall
      have := dominationColor_eq_some_zero_iff.mpr hall
      rw [hnone] at this
      exact Option.some_ne_none _ this.symm
    · intro j
      by_contra hneg
      push Not at hneg
      have := dominationColor_eq_some_succ_iff.mpr hneg
      rw [hnone] at this
      exact Option.some_ne_none _ this.symm
  · rintro ⟨⟨i, hi⟩, hno⟩
    cases hc : dominationColor P h q with
    | none => rfl
    | some c =>
      refine Fin.cases ?_ ?_ c hc
      · intro h0
        have := dominationColor_eq_some_zero_iff.mp h0 i
        omega
      · intro j hj
        rcases dominationColor_eq_some_succ_iff.mp hj with ⟨hge, hdom⟩
        rcases hno j with hlt | ⟨i', hne, hlt⟩
        · omega
        · have := hdom i' hne
          omega

/-- Case-split characterization of `dominationColor P h q = some c`. -/
lemma dominationColor_eq_some_iff {P : Matrix (Fin r) (Fin N) ℤ} {h : ℤ} {q : Fin r → Fin N}
    {c : Fin (r + 1)} :
    dominationColor P h q = some c ↔
      Fin.cases (∀ i : Fin r, P i (q i) ≤ h)
        (fun j : Fin r ↦ h + 4 ≤ P j (q j) ∧ ∀ i : Fin r, i ≠ j → P i (q i) + 2 ≤ P j (q j))
        c := by
  refine Fin.cases ?_ ?_ c
  · simp
  · intro j
    simp

/-- The color-`c` monochromatic subhypergraph of the domination hypergraph of `(P, h)`: the
`r`-uniform hypergraph on `Fin N` whose edges are the `r`-element subsets `e` whose increasing
enumeration `e.orderEmbOfFin` receives color `c`. -/
def dominationColorHypergraph (P : Matrix (Fin r) (Fin N) ℤ) (h : ℤ) (c : Fin (r + 1)) :
    UniformHypergraph r (Fin N) :=
  { edges :=
      (((univ : Finset (Fin N)).powersetCard r).attach.filter fun e ↦
          dominationColor P h (e.1.orderEmbOfFin (mem_powersetCard.mp e.2).2) = some c).map
        (Function.Embedding.subtype _)
    edge_card := fun _ he ↦ by
      rcases mem_map.mp he with ⟨⟨_, hf⟩, -, rfl⟩
      exact (mem_powersetCard.mp hf).2 }

/-- Definitional unfolding of `dominationColorHypergraph`. -/
lemma dominationColorHypergraph_def (P : Matrix (Fin r) (Fin N) ℤ) (h : ℤ) (c : Fin (r + 1)) :
    dominationColorHypergraph P h c =
      { edges :=
          (((univ : Finset (Fin N)).powersetCard r).attach.filter fun e ↦
              dominationColor P h (e.1.orderEmbOfFin (mem_powersetCard.mp e.2).2) = some c).map
            (Function.Embedding.subtype _)
        edge_card := fun _ he ↦ by
          rcases mem_map.mp he with ⟨⟨_, hf⟩, -, rfl⟩
          exact (mem_powersetCard.mp hf).2 } := by
  rfl

/-- Membership characterization for `(dominationColorHypergraph P h c).edges`. -/
lemma mem_dominationColorHypergraph_edges_iff {P : Matrix (Fin r) (Fin N) ℤ} {h : ℤ}
    {c : Fin (r + 1)} {e : Finset (Fin N)} :
    e ∈ (dominationColorHypergraph P h c).edges ↔
      ∃ he : #e = r, dominationColor P h (e.orderEmbOfFin he) = some c := by
  simp only [dominationColorHypergraph_def, mem_map, mem_filter, mem_attach, true_and,
    Function.Embedding.coe_subtype, Subtype.exists]
  constructor
  · rintro ⟨e', he', hcol, rfl⟩
    exact ⟨(mem_powersetCard.mp he').2, hcol⟩
  · rintro ⟨he, hcol⟩
    exact ⟨e, mem_powersetCard.mpr ⟨subset_univ e, he⟩, hcol, rfl⟩

/-- Edge membership characterization when `#e = r` is already known. -/
lemma mem_dominationColorHypergraph_edges_of_card {P : Matrix (Fin r) (Fin N) ℤ} {h : ℤ}
    {c : Fin (r + 1)} {e : Finset (Fin N)} (he : #e = r) :
    e ∈ (dominationColorHypergraph P h c).edges ↔
      dominationColor P h (e.orderEmbOfFin he) = some c := by
  rw [mem_dominationColorHypergraph_edges_iff]
  exact ⟨fun ⟨_, hcol⟩ ↦ hcol, fun hcol ↦ ⟨he, hcol⟩⟩

/-- A subset `C ⊆ Fin N` is a monochromatic clique of color `c` in the domination hypergraph of
`(P, h)` if it is a clique in `dominationColorHypergraph P h c`. -/
def IsDominationMonoClique (P : Matrix (Fin r) (Fin N) ℤ) (h : ℤ) (C : Finset (Fin N))
    (c : Fin (r + 1)) : Prop :=
  (dominationColorHypergraph P h c).IsClique C

/-- Definitional unfolding of `IsDominationMonoClique`. -/
lemma isDominationMonoClique_def (P : Matrix (Fin r) (Fin N) ℤ) (h : ℤ) (C : Finset (Fin N))
    (c : Fin (r + 1)) :
    IsDominationMonoClique P h C c = (dominationColorHypergraph P h c).IsClique C := by
  rfl

/-- Characterization of `IsDominationMonoClique` in terms of `Fin r ↪o Fin N`. -/
lemma isDominationMonoClique_iff {P : Matrix (Fin r) (Fin N) ℤ} {h : ℤ} {C : Finset (Fin N)}
    {c : Fin (r + 1)} :
    IsDominationMonoClique P h C c ↔
      ∀ q : Fin r ↪o Fin N, (∀ i : Fin r, q i ∈ C) → dominationColor P h q = some c := by
  rw [isDominationMonoClique_def, isClique_iff]
  constructor
  · intro hC q hq
    let e : Finset (Fin N) := univ.image q
    have he : #e = r := by rw [card_image_of_injective _ q.injective, card_fin]
    have heC : e ⊆ C := fun x hx ↦ by
      rcases mem_image.mp hx with ⟨i, -, rfl⟩
      exact hq i
    have hmem := hC he heC
    rw [mem_dominationColorHypergraph_edges_of_card he] at hmem
    have hemb : e.orderEmbOfFin he = q := by
      apply OrderEmbedding.eq_of_range_eq
      rw [range_orderEmbOfFin]
      ext x
      simp [e]
    rwa [hemb] at hmem
  · intro hC e he heC
    rw [mem_dominationColorHypergraph_edges_of_card he]
    exact hC (e.orderEmbOfFin he) fun i ↦ heC (orderEmbOfFin_mem e he i)

/-- Characterization of `IsDominationMonoClique` in terms of strictly monotone maps
`q : Fin r → Fin N`. -/
lemma isDominationMonoClique_iff_strictMono {P : Matrix (Fin r) (Fin N) ℤ} {h : ℤ}
    {C : Finset (Fin N)} {c : Fin (r + 1)} :
    IsDominationMonoClique P h C c ↔
      ∀ q : Fin r → Fin N, StrictMono q → (∀ i : Fin r, q i ∈ C) →
        dominationColor P h q = some c := by
  rw [isDominationMonoClique_iff]
  exact ⟨fun hC q hq hmem ↦ hC (OrderEmbedding.ofStrictMono q hq) hmem,
    fun hC q hmem ↦ hC q q.strictMono hmem⟩

/-- For `r = 1`, `C` is a monochromatic clique of color `0` iff every `q ∈ C` has `P 0 q ≤ h`. -/
@[simp, grind =]
lemma isDominationMonoClique_one_zero_iff {P : Matrix (Fin 1) (Fin N) ℤ} {h : ℤ}
    {C : Finset (Fin N)} :
    IsDominationMonoClique P h C 0 ↔ ∀ q ∈ C, P 0 q ≤ h := by
  rw [isDominationMonoClique_iff_strictMono]
  constructor
  · intro hC q hq
    have h0 := hC (fun _ ↦ q) (fun a b hab ↦ absurd (Subsingleton.elim a b) hab.ne) (fun _ ↦ hq)
    exact (dominationColor_eq_some_zero_iff.mp h0) 0
  · intro hC q _ hq
    rw [dominationColor_eq_some_zero_iff]
    intro i
    rw [Subsingleton.elim i 0]
    exact hC (q 0) (hq 0)

/-- For `r = 1`, `C` is a monochromatic clique of color `1` iff every `q ∈ C` has
`h + 4 ≤ P 0 q`. -/
@[simp, grind =]
lemma isDominationMonoClique_one_succ_iff {P : Matrix (Fin 1) (Fin N) ℤ} {h : ℤ}
    {C : Finset (Fin N)} :
    IsDominationMonoClique P h C 1 ↔ ∀ q ∈ C, h + 4 ≤ P 0 q := by
  rw [isDominationMonoClique_iff_strictMono]
  constructor
  · intro hC q hq
    have h1 := hC (fun _ ↦ q) (fun a b hab ↦ absurd (Subsingleton.elim a b) hab.ne) (fun _ ↦ hq)
    change dominationColor P h (fun _ ↦ q) = some (0 : Fin 1).succ at h1
    exact (dominationColor_eq_some_succ_iff.mp h1).1
  · intro hC q _ hq
    change dominationColor P h q = some (0 : Fin 1).succ
    rw [dominationColor_eq_some_succ_iff]
    exact ⟨hC (q 0) (hq 0), fun i hi ↦ absurd (Subsingleton.elim i 0) hi⟩

/-- Subsets of monochromatic domination cliques remain monochromatic domination cliques. -/
lemma IsDominationMonoClique.subset {P : Matrix (Fin r) (Fin N) ℤ} {h : ℤ}
    {C₁ C₂ : Finset (Fin N)} {c : Fin (r + 1)}
    (hC₂ : IsDominationMonoClique P h C₂ c) (hsub : C₁ ⊆ C₂) :
    IsDominationMonoClique P h C₁ c := by
  rw [isDominationMonoClique_def] at hC₂ ⊢
  exact TauCeti.UniformHypergraph.IsClique.subset hC₂ hsub

/-- Any subset of size `< r` is vacuously a monochromatic clique of any color. -/
lemma isDominationMonoClique_of_card_lt (P : Matrix (Fin r) (Fin N) ℤ) (h : ℤ)
    {C : Finset (Fin N)} (hC : #C < r) (c : Fin (r + 1)) :
    IsDominationMonoClique P h C c := by
  rw [isDominationMonoClique_def]
  exact isClique_of_card_lt (dominationColorHypergraph P h c) hC

/-- Pulling back a monochromatic clique along a strictly monotone column selection
`φ : Fin N' → Fin N` produces a monochromatic clique of the same color in the original matrix. -/
lemma IsDominationMonoClique.image_of_strictMono {N' : ℕ} {P : Matrix (Fin r) (Fin N) ℤ} {h : ℤ}
    {φ : Fin N' → Fin N} (hφ : StrictMono φ) {C' : Finset (Fin N')} {c : Fin (r + 1)}
    (hC' : IsDominationMonoClique (P.submatrix id φ) h C' c) :
    IsDominationMonoClique P h (C'.image φ) c := by
  rw [isDominationMonoClique_iff_strictMono] at hC' ⊢
  intro q hq hmem
  have hlift : ∀ i : Fin r, ∃ u : Fin N', u ∈ C' ∧ φ u = q i := fun i ↦ mem_image.mp (hmem i)
  choose q' hq'mem hq'eq using hlift
  have hq'mono : StrictMono q' := fun a b hab ↦
    hφ.lt_iff_lt.mp (by rw [hq'eq a, hq'eq b]; exact hq hab)
  have hcol := hC' q' hq'mono hq'mem
  rw [dominationColor_eq_some_iff] at hcol ⊢
  refine Fin.cases ?_ ?_ c hcol
  · intro h0 i
    simpa [Matrix.submatrix_apply, hq'eq i] using h0 i
  · intro j ⟨hge, hdom⟩
    exact ⟨by simpa [Matrix.submatrix_apply, hq'eq j] using hge,
      fun i hi ↦ by simpa [Matrix.submatrix_apply, hq'eq i, hq'eq j] using hdom i hi⟩

/-- If every entry of `P` in columns of `C` is at most `h`, then `C` is a monochromatic clique of
color `0`. -/
lemma isDominationMonoClique_zero_of_forall_le {P : Matrix (Fin r) (Fin N) ℤ} {h : ℤ}
    {C : Finset (Fin N)} (hle : ∀ i : Fin r, ∀ q ∈ C, P i q ≤ h) :
    IsDominationMonoClique P h C 0 := by
  rw [isDominationMonoClique_iff_strictMono]
  intro q _ hmem
  rw [dominationColor_eq_some_zero_iff]
  exact fun i ↦ hle i (q i) (hmem i)

end DominationDef

/-! ### Concrete `3 × 5` matrix witness -/

section Figure1

/-- The concrete `3 × 5` row-increasing integer matrix illustrating the domination hypergraph
coloring with threshold `h = 0`. -/
def fig1Matrix : Matrix (Fin 3) (Fin 5) ℤ :=
  ![![4, 5, 6, 7, 8], ![0, 1, 2, 8, 9], ![0, 1, 2, 3, 6]]

/-- Definitional unfolding of `fig1Matrix`. -/
lemma fig1Matrix_def :
    fig1Matrix = ![![4, 5, 6, 7, 8], ![0, 1, 2, 8, 9], ![0, 1, 2, 3, 6]] := by
  rfl

/-- `fig1Matrix` is strictly row-increasing. -/
theorem isRowIncreasing_fig1Matrix : fig1Matrix.IsRowIncreasing := by
  rw [Matrix.isRowIncreasing_iff]
  intro i a b hab
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [fig1Matrix_def]

/-- Characterization of edges of `fig1Matrix` as ordered triples `a < b < c`. -/
private lemma mem_fig1_edges_iff {c : Fin 4} {e : Finset (Fin 5)} :
    e ∈ (dominationColorHypergraph fig1Matrix 0 c).edges ↔
      ∃ (a b d : Fin 5), a < b ∧ b < d ∧ e = {a, b, d} ∧
        dominationColor fig1Matrix 0 ![a, b, d] = some c := by
  rw [mem_dominationColorHypergraph_edges_iff]
  constructor
  · rintro ⟨he, hcol⟩
    let q := e.orderEmbOfFin he
    have hab : q 0 < q 1 := q.strictMono (by decide : (0 : Fin 3) < 1)
    have hbd : q 1 < q 2 := q.strictMono (by decide : (1 : Fin 3) < 2)
    have hqeq : (q : Fin 3 → Fin 5) = ![q 0, q 1, q 2] := by
      ext i
      fin_cases i <;> rfl
    refine ⟨q 0, q 1, q 2, hab, hbd, ?_, by rwa [← hqeq]⟩
    ext x
    rw [← mem_coe, ← range_orderEmbOfFin e he]
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, IsEmpty.exists_iff, or_false,
      mem_insert, mem_singleton, eq_comm]
    rfl
  · rintro ⟨a, b, d, hab, hbd, rfl, hcol⟩
    have hcard : #({a, b, d} : Finset (Fin 5)) = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hbd.ne]
      · simp [hab.ne, (hab.trans hbd).ne]
    refine ⟨hcard, ?_⟩
    have hmono : StrictMono ![a, b, d] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [hab.trans hbd]
    have hemb : ({a, b, d} : Finset (Fin 5)).orderEmbOfFin hcard =
        OrderEmbedding.ofStrictMono ![a, b, d] hmono := by
      apply OrderEmbedding.eq_of_range_eq
      rw [range_orderEmbOfFin]
      ext x
      simp only [OrderEmbedding.coe_ofStrictMono, Set.mem_range, Fin.exists_fin_succ,
        Fin.isValue, IsEmpty.exists_iff, or_false, mem_coe, mem_insert, mem_singleton]
      tauto
    rwa [hemb]

/-- `fig1Matrix` has no edges of color `0` at threshold `h = 0`. -/
theorem fig1_domination_edges_zero :
    (dominationColorHypergraph fig1Matrix 0 0).edges = ∅ := by
  ext e
  simp only [mem_fig1_edges_iff, notMem_empty, iff_false, not_exists, not_and]
  intro a b d _ _ _ hcol
  have h0 := dominationColor_eq_some_zero_iff.mp hcol 0
  fin_cases a <;> simp_all [fig1Matrix_def]

/-- Color-`1` edges of `fig1Matrix` at threshold `h = 0` are `{0, 1, 2}` and `{1, 2, 3}`. -/
theorem fig1_domination_edges_one :
    (dominationColorHypergraph fig1Matrix 0 1).edges = {{0, 1, 2}, {1, 2, 3}} := by
  ext e
  rw [mem_fig1_edges_iff]
  constructor
  · rintro ⟨a, b, d, hab, hbd, rfl, hcol⟩
    change dominationColor fig1Matrix 0 ![a, b, d] = some (0 : Fin 3).succ at hcol
    rcases dominationColor_eq_some_succ_iff.mp hcol with ⟨hge, hdom⟩
    have hd1 := hdom 1 (by decide)
    have hd2 := hdom 2 (by decide)
    fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all [fig1Matrix_def]
  · intro he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · refine ⟨0, 1, 2, by decide, by decide, rfl, ?_⟩
      change dominationColor fig1Matrix 0 ![0, 1, 2] = some (0 : Fin 3).succ
      rw [dominationColor_eq_some_succ_iff]
      exact ⟨by simp [fig1Matrix_def], fun i hi ↦ by fin_cases i <;> simp_all [fig1Matrix_def]⟩
    · refine ⟨1, 2, 3, by decide, by decide, rfl, ?_⟩
      change dominationColor fig1Matrix 0 ![1, 2, 3] = some (0 : Fin 3).succ
      rw [dominationColor_eq_some_succ_iff]
      exact ⟨by simp [fig1Matrix_def], fun i hi ↦ by fin_cases i <;> simp_all [fig1Matrix_def]⟩

/-- Color-`2` edges of `fig1Matrix` at threshold `h = 0` are `{0, 3, 4}`, `{1, 3, 4}`, and
`{2, 3, 4}`. -/
theorem fig1_domination_edges_two :
    (dominationColorHypergraph fig1Matrix 0 2).edges = {{0, 3, 4}, {1, 3, 4}, {2, 3, 4}} := by
  ext e
  rw [mem_fig1_edges_iff]
  constructor
  · rintro ⟨a, b, d, hab, hbd, rfl, hcol⟩
    change dominationColor fig1Matrix 0 ![a, b, d] = some (1 : Fin 3).succ at hcol
    rcases dominationColor_eq_some_succ_iff.mp hcol with ⟨hge, hdom⟩
    have hd0 := hdom 0 (by decide)
    have hd2 := hdom 2 (by decide)
    fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all [fig1Matrix_def]
  · intro he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · refine ⟨0, 3, 4, by decide, by decide, rfl, ?_⟩
      change dominationColor fig1Matrix 0 ![0, 3, 4] = some (1 : Fin 3).succ
      rw [dominationColor_eq_some_succ_iff]
      exact ⟨by simp [fig1Matrix_def], fun i hi ↦ by fin_cases i <;> simp_all [fig1Matrix_def]⟩
    · refine ⟨1, 3, 4, by decide, by decide, rfl, ?_⟩
      change dominationColor fig1Matrix 0 ![1, 3, 4] = some (1 : Fin 3).succ
      rw [dominationColor_eq_some_succ_iff]
      exact ⟨by simp [fig1Matrix_def], fun i hi ↦ by fin_cases i <;> simp_all [fig1Matrix_def]⟩
    · refine ⟨2, 3, 4, by decide, by decide, rfl, ?_⟩
      change dominationColor fig1Matrix 0 ![2, 3, 4] = some (1 : Fin 3).succ
      rw [dominationColor_eq_some_succ_iff]
      exact ⟨by simp [fig1Matrix_def], fun i hi ↦ by fin_cases i <;> simp_all [fig1Matrix_def]⟩

/-- Color-`3` edges of `fig1Matrix` at threshold `h = 0` are `{0, 1, 4}` and `{0, 2, 4}`. -/
theorem fig1_domination_edges_three :
    (dominationColorHypergraph fig1Matrix 0 3).edges = {{0, 1, 4}, {0, 2, 4}} := by
  ext e
  rw [mem_fig1_edges_iff]
  constructor
  · rintro ⟨a, b, d, hab, hbd, rfl, hcol⟩
    change dominationColor fig1Matrix 0 ![a, b, d] = some (2 : Fin 3).succ at hcol
    rcases dominationColor_eq_some_succ_iff.mp hcol with ⟨hge, hdom⟩
    have hd0 := hdom 0 (by decide)
    have hd1 := hdom 1 (by decide)
    fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all [fig1Matrix_def]
  · intro he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · refine ⟨0, 1, 4, by decide, by decide, rfl, ?_⟩
      change dominationColor fig1Matrix 0 ![0, 1, 4] = some (2 : Fin 3).succ
      rw [dominationColor_eq_some_succ_iff]
      exact ⟨by simp [fig1Matrix_def], fun i hi ↦ by fin_cases i <;> simp_all [fig1Matrix_def]⟩
    · refine ⟨0, 2, 4, by decide, by decide, rfl, ?_⟩
      change dominationColor fig1Matrix 0 ![0, 2, 4] = some (2 : Fin 3).succ
      rw [dominationColor_eq_some_succ_iff]
      exact ⟨by simp [fig1Matrix_def], fun i hi ↦ by fin_cases i <;> simp_all [fig1Matrix_def]⟩

/-- Full edge verification for `fig1Matrix` at threshold `h = 0`. -/
theorem fig1_domination_edges :
    fig1Matrix.IsRowIncreasing ∧
    (dominationColorHypergraph fig1Matrix 0 0).edges = ∅ ∧
    (dominationColorHypergraph fig1Matrix 0 1).edges = {{0, 1, 2}, {1, 2, 3}} ∧
    (dominationColorHypergraph fig1Matrix 0 2).edges = {{0, 3, 4}, {1, 3, 4}, {2, 3, 4}} ∧
    (dominationColorHypergraph fig1Matrix 0 3).edges = {{0, 1, 4}, {0, 2, 4}} :=
  ⟨isRowIncreasing_fig1Matrix, fig1_domination_edges_zero, fig1_domination_edges_one,
    fig1_domination_edges_two, fig1_domination_edges_three⟩

end Figure1

/-! ### Arithmetic and submatrix-reduction helpers -/

section DominationHelpers

/-- A strictly increasing integer sequence on `Fin N` grows by at least `b - a` between `a ≤ b`. -/
lemma strictMono_fin_int_add_le {N : ℕ} {f : Fin N → ℤ} (hf : StrictMono f)
    {a b : Fin N} (hab : a ≤ b) :
    f a + ((b.1 - a.1 : ℕ) : ℤ) ≤ f b := by
  have haux : ∀ d : ℕ, ∀ (ha : a.1 + d < N), f a + (d : ℤ) ≤ f ⟨a.1 + d, ha⟩ := by
    intro d
    induction d with
    | zero => intro ha; simp
    | succ d ih =>
      intro ha
      have hlt : f ⟨a.1 + d, by omega⟩ < f ⟨a.1 + (d + 1), ha⟩ :=
        hf (Fin.mk_lt_mk.mpr (by omega))
      have hprev := ih (by omega)
      push_cast
      omega
  have h := haux (b.1 - a.1) (by omega)
  have heq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin N) = b := Fin.ext (Nat.add_sub_of_le hab)
  rwa [heq] at h

/-- A strictly decreasing integer sequence on `Fin N` drops by at least `b - a` between `a ≤ b`. -/
lemma strictAnti_fin_int_add_le {N : ℕ} {f : Fin N → ℤ} (hf : StrictAnti f)
    {a b : Fin N} (hab : a ≤ b) :
    f b + ((b.1 - a.1 : ℕ) : ℤ) ≤ f a := by
  have hneg : StrictMono (fun x ↦ -f x) := fun _ _ hlt ↦ neg_lt_neg (hf hlt)
  have h := strictMono_fin_int_add_le hneg hab
  omega

/-- Exponent-and-scaling comparison: if `N' ≥ N / 3`, `N' ≥ 1`, and `1 ≤ D' ≤ D`, then
`(1 / 3^(m + 1)) * N^(1 / D) ≤ (1 / 3^m) * (N')^(1 / D')`. -/
lemma rpow_scale_div_three {m D D' N N' : ℕ} (hD' : 1 ≤ D') (hDD : D' ≤ D)
    (hN'1 : 1 ≤ N') (hN' : N ≤ 3 * N') :
    (1 / (3 : ℝ) ^ (m + 1)) * (N : ℝ) ^ (1 / (D : ℝ)) ≤
      (1 / (3 : ℝ) ^ m) * (N' : ℝ) ^ (1 / (D' : ℝ)) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD'pos : (0 : ℝ) < (D' : ℝ) := by exact_mod_cast (by omega : 0 < D')
  have hN'pos : (1 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN'1
  have hNdiv : (N : ℝ) / 3 ≤ (N' : ℝ) := by
    have : (N : ℝ) ≤ 3 * (N' : ℝ) := by exact_mod_cast hN'
    linarith
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hexp_le : (1 : ℝ) / (D : ℝ) ≤ 1 / (D' : ℝ) :=
    one_div_le_one_div_of_le hD'pos (by exact_mod_cast hDD)
  have hexp_le_one : (1 : ℝ) / (D : ℝ) ≤ 1 := by
    rw [div_le_one hDpos]
    exact_mod_cast (by omega : 1 ≤ D)
  have h3le : (3 : ℝ) ^ (1 / (D : ℝ)) ≤ 3 := by
    calc (3 : ℝ) ^ (1 / (D : ℝ)) ≤ (3 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le_one
      _ = 3 := Real.rpow_one 3
  have hcomb : (N : ℝ) ^ (1 / (D : ℝ)) / 3 ≤ (N' : ℝ) ^ (1 / (D' : ℝ)) := by
    calc (N : ℝ) ^ (1 / (D : ℝ)) / 3
        ≤ (N : ℝ) ^ (1 / (D : ℝ)) / (3 : ℝ) ^ (1 / (D : ℝ)) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hNnonneg _) (by positivity) h3le
      _ = ((N : ℝ) / 3) ^ (1 / (D : ℝ)) := (Real.div_rpow hNnonneg (by positivity) _).symm
      _ ≤ (N' : ℝ) ^ (1 / (D : ℝ)) := Real.rpow_le_rpow (by positivity) hNdiv (by positivity)
      _ ≤ (N' : ℝ) ^ (1 / (D' : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN'pos hexp_le
  have hpow : (1 / (3 : ℝ) ^ (m + 1)) * (N : ℝ) ^ (1 / (D : ℝ)) =
      (1 / (3 : ℝ) ^ m) * ((N : ℝ) ^ (1 / (D : ℝ)) / 3) := by rw [pow_succ]; ring
  rw [hpow]
  exact mul_le_mul_of_nonneg_left hcomb (by positivity)

/-- Exponent comparison in Cases 1 and 2: if `1 ≤ d`, `9 ≤ N`, and `N^(d/(d+1)) - 1 < N'`, then
`(1 / 3^(m + 1)) * N^(1/(d+1)) ≤ (1 / 3^m) * (N')^(1/d)`. -/
lemma rpow_case12_bound {m d N N' : ℕ} (hd : 1 ≤ d) (hN9 : 9 ≤ N)
    (hN' : (N : ℝ) ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) - 1 < (N' : ℝ)) :
    (1 / (3 : ℝ) ^ (m + 1)) * (N : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ)) ≤
      (1 / (3 : ℝ) ^ m) * (N' : ℝ) ^ (1 / (d : ℝ)) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d + 1)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hhalf : (1 / 2 : ℝ) ≤ (d : ℝ) / ((d + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hd1pos]
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    push_cast; linarith
  have hNalpha3 : (3 : ℝ) ≤ (N : ℝ) ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
    calc (3 : ℝ) = (9 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN9) (by norm_num)
      _ ≤ (N : ℝ) ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hN1 hhalf
  have hN'div3 : (N : ℝ) ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) / 3 ≤ (N' : ℝ) := by linarith
  have hdiv : ((N : ℝ) ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) / 3) ^ (1 / (d : ℝ)) =
      (N : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ)) / (3 : ℝ) ^ (1 / (d : ℝ)) := by
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hNpos)]
    congr 2
    field_simp
  have h3le : (3 : ℝ) ^ (1 / (d : ℝ)) ≤ 3 := by
    have h1d : (1 : ℝ) / (d : ℝ) ≤ 1 := by rw [div_le_one hdpos]; exact_mod_cast hd
    calc (3 : ℝ) ^ (1 / (d : ℝ)) ≤ (3 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1d
      _ = 3 := Real.rpow_one 3
  have hstep2 : (N : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ)) / 3 ≤ (N' : ℝ) ^ (1 / (d : ℝ)) := by
    calc (N : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ)) / 3
        ≤ (N : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ)) / (3 : ℝ) ^ (1 / (d : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h3le
      _ = ((N : ℝ) ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) / 3) ^ (1 / (d : ℝ)) := hdiv.symm
      _ ≤ (N' : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_le_rpow (by positivity) hN'div3 (by positivity)
  have hpow : (1 / (3 : ℝ) ^ (m + 1)) * (N : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ)) =
      (1 / (3 : ℝ) ^ m) * ((N : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ)) / 3) := by rw [pow_succ]; ring
  rw [hpow]
  exact mul_le_mul_of_nonneg_left hstep2 (by positivity)

/-- Cardinality bound for the periodic subset `C` in Case 3. -/
lemma case3_card_bound {R k N : ℕ} (hR2 : 2 ≤ R) (hk : 1 ≤ k) (hRk : k < R)
    (hN : 9 ^ R ≤ N) :
    let α : ℝ := ((R - k : ℕ) : ℝ) / ((R - k + 1 : ℕ) : ℝ)
    let z : ℕ := Nat.ceil ((N : ℝ) ^ α) + 2
    (1 / (3 : ℝ) ^ R) * (N : ℝ) ^ (1 / ((R - k + 1 : ℕ) : ℝ)) ≤ ((N / z - 2 : ℕ) : ℝ) := by
  intro α z
  set d : ℕ := R - k with hd_def
  have hd1 : 1 ≤ d := by omega
  have hdR : d + 1 ≤ R := by omega
  have hDpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d + 1)
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < 9 ^ R := by positivity
    exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ 9 ^ R := Nat.one_le_pow R 9 (by omega)
    exact_mod_cast (by omega : 1 ≤ N)
  have hN9 : 9 ≤ N := by
    have : 9 ^ 1 ≤ 9 ^ R := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hhalf : (1 / 2 : ℝ) ≤ α := by
    change (1 / 2 : ℝ) ≤ (d : ℝ) / ((d + 1 : ℕ) : ℝ)
    rw [div_le_div_iff₀ (by norm_num) hDpos]
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    push_cast; linarith
  have hNalpha3 : (3 : ℝ) ≤ (N : ℝ) ^ α := by
    calc (3 : ℝ) = (9 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN9) (by norm_num)
      _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hN1 hhalf
  have hzlt : (z : ℝ) < 2 * (N : ℝ) ^ α := by
    have hceil : (Nat.ceil ((N : ℝ) ^ α) : ℝ) < (N : ℝ) ^ α + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hzcast : (z : ℝ) = (Nat.ceil ((N : ℝ) ^ α) : ℝ) + 2 := by simp [z]
    linarith
  have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hNbeta9 : (9 : ℝ) ≤ (N : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ)) := by
    have h9pow : (9 : ℝ) ^ ((d + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      have hnat : 9 ^ (d + 1) ≤ N := (Nat.pow_le_pow_right (by omega) hdR).trans hN
      rw [Real.rpow_natCast]
      exact_mod_cast hnat
    calc (9 : ℝ) = ((9 : ℝ) ^ ((d + 1 : ℕ) : ℝ)) ^ (1 / ((d + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel (ne_of_gt hDpos), Real.rpow_one]
      _ ≤ (N : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h9pow (by positivity)
  have hprod : (N : ℝ) ^ α * (N : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ)) = (N : ℝ) := by
    rw [← Real.rpow_add hNpos]
    have hsum : α + 1 / ((d + 1 : ℕ) : ℝ) = 1 := by
      change (d : ℝ) / ((d + 1 : ℕ) : ℝ) + 1 / ((d + 1 : ℕ) : ℝ) = 1
      rw [← add_div]
      push_cast
      exact div_self (by positivity)
    rw [hsum, Real.rpow_one]
  have hdivN : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ)) < (N : ℝ) / (z : ℝ) := by
    rw [lt_div_iff₀ hzpos]
    calc (1 / 2 : ℝ) * (N : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ)) * (z : ℝ)
        < (1 / 2 : ℝ) * (N : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ)) * (2 * (N : ℝ) ^ α) :=
          mul_lt_mul_of_pos_left hzlt (by positivity)
      _ = (N : ℝ) ^ α * (N : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ)) := by ring
      _ = (N : ℝ) := hprod
  have hnatdiv : (N : ℝ) / (z : ℝ) < ((N / z : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hzpos]
    have hlt : N < (N / z + 1) * z := by
      have := Nat.lt_div_mul_add (a := N) (by omega : 0 < z)
      linarith
    exact_mod_cast hlt
  have hNz_ge2 : 2 ≤ N / z := by
    by_contra hlt
    have : ((N / z : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : N / z ≤ 1)
    linarith
  have hsubcast : ((N / z - 2 : ℕ) : ℝ) = ((N / z : ℕ) : ℝ) - 2 := by
    rw [Nat.cast_sub hNz_ge2]; norm_num
  have h3R : (6 : ℝ) ≤ (3 : ℝ) ^ R := by
    have hpow : 3 ^ 2 ≤ 3 ^ R := Nat.pow_le_pow_right (by decide) hR2
    have : (9 : ℝ) ≤ (3 : ℝ) ^ R := by exact_mod_cast hpow
    linarith
  have hinv : (1 : ℝ) / (3 : ℝ) ^ R ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) h3R
  have hmul : (1 / (3 : ℝ) ^ R) * (N : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ)) ≤
      (1 / 6 : ℝ) * (N : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_right hinv (by positivity)
  linarith

/-- Lower bound `M + 2 ≤ N^α` when `(M + 2)^2 ≤ N` and `α = d / (d + 1)` with `d ≥ 1`. -/
lemma add_two_le_rpow_alpha {M d N : ℕ} (hd : 1 ≤ d) (hN : (M + 2) ^ 2 ≤ N) :
    ((M + 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
  have hd1pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d + 1)
  have hhalf : (1 / 2 : ℝ) ≤ (d : ℝ) / ((d + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hd1pos]
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    push_cast; linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 4 ≤ (M + 2) ^ 2 :=
      Nat.le_trans (by decide) (Nat.pow_le_pow_left (show 2 ≤ M + 2 by omega) 2)
    exact_mod_cast (by omega : 1 ≤ N)
  calc ((M + 2 : ℕ) : ℝ)
      = (((M + 2 : ℕ) : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
    _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) (by norm_num)
    _ ≤ (N : ℝ) ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 hhalf

/-- Transport `IsDominationMonoClique` across `Fin.cast` of the row dimension. -/
lemma isDominationMonoClique_of_submatrix_cast {r₁ r₂ N : ℕ} (heq : r₁ = r₂)
    {P : Matrix (Fin r₂) (Fin N) ℤ} {h : ℤ} {C : Finset (Fin N)} {c : Fin (r₁ + 1)} :
    IsDominationMonoClique (P.submatrix (Fin.cast heq) id) h C c ↔
      IsDominationMonoClique P h C (Fin.cast (by omega) c) := by
  subst heq
  simp

/-- Under `(*)`, a row-increasing or row-decreasing matrix has no monochromatic clique of color `0`
of size at least `r`. -/
lemma not_isDominationMonoClique_zero_of_star {r N : ℕ} (hr : 1 ≤ r)
    {P : Matrix (Fin r) (Fin N) ℤ} {h : ℤ} {C : Finset (Fin N)}
    (hmono : P.IsRowIncreasing ∨ P.IsRowDecreasing)
    (hstar : ∀ q : Fin N, ∃ j : Fin r, h + 4 ≤ P j q)
    (hcard : r ≤ #C) (hC : IsDominationMonoClique P h C 0) : False := by
  let q : Fin r → Fin N := fun i ↦ (C.orderEmbOfFin rfl) ⟨i.1, by omega⟩
  have hqmono : StrictMono q := fun a b hab ↦
    (C.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr hab)
  have hqmem : ∀ i : Fin r, q i ∈ C := fun i ↦ orderEmbOfFin_mem C rfl ⟨i.1, by omega⟩
  have hall := dominationColor_eq_some_zero_iff.mp
    ((isDominationMonoClique_iff_strictMono.mp hC) q hqmono hqmem)
  rcases hmono with hinc | hdec
  · let q0 : Fin N := q ⟨0, by omega⟩
    rcases hstar q0 with ⟨j, hj⟩
    have hle : P j q0 ≤ P j (q j) :=
      (Matrix.isRowIncreasing_iff.mp hinc j).monotone
        (hqmono.monotone (Fin.le_def.mpr (Nat.zero_le j.1)))
    have := hall j
    omega
  · let ql : Fin N := q ⟨r - 1, by omega⟩
    rcases hstar ql with ⟨j, hj⟩
    have hle : P j ql ≤ P j (q j) :=
      (Matrix.isRowDecreasing_iff.mp hdec j).antitone
        (hqmono.monotone (Fin.le_def.mpr (show j.1 ≤ r - 1 by omega)))
    have := hall j
    omega

/-- Unified row-dropping transfer lemma: if `σ : Fin r' ↪o Fin r` (`1 ≤ r'`) selects rows whose
submatrix `P'' = P.submatrix σ id` is row-increasing or row-decreasing and satisfies `(*)`, and on
every strictly increasing `r`-tuple `q` in `C` every dropped row `i ∉ range σ` is dominated by `+ 2`
by some kept row `σ u`, then any monochromatic clique `C` of `P''` is a monochromatic clique of `P`.
-/
lemma exists_color_of_row_drop {r r' N : ℕ} (hr' : 1 ≤ r') (σ : Fin r' ↪o Fin r)
    {P : Matrix (Fin r) (Fin N) ℤ} {h : ℤ} {C : Finset (Fin N)} {c'' : Fin (r' + 1)}
    (hmono : (P.submatrix σ id).IsRowIncreasing ∨ (P.submatrix σ id).IsRowDecreasing)
    (hstar : ∀ q : Fin N, ∃ u : Fin r', h + 4 ≤ P (σ u) q)
    (hdom : ∀ q : Fin r → Fin N, StrictMono q → (∀ i, q i ∈ C) →
      ∀ i : Fin r, (∀ u : Fin r', σ u ≠ i) → ∃ u : Fin r', P i (q i) + 2 ≤ P (σ u) (q (σ u)))
    (hC : IsDominationMonoClique (P.submatrix σ id) h C c'') :
    ∃ c : Fin (r + 1), IsDominationMonoClique P h C c := by
  by_cases hsmall : #C < r'
  · have hr'r : r' ≤ r := by simpa using Fintype.card_le_of_injective σ σ.injective
    exact ⟨0, isDominationMonoClique_of_card_lt P h (lt_of_lt_of_le hsmall hr'r) 0⟩
  · push Not at hsmall
    refine Fin.cases ?_ ?_ c'' hC
    · intro hC0
      exact False.elim (not_isDominationMonoClique_zero_of_star hr' hmono hstar hsmall hC0)
    · intro j₀ hCj
      refine ⟨(σ j₀).succ, ?_⟩
      rw [isDominationMonoClique_iff_strictMono] at hCj ⊢
      intro q hq hmem
      have hcol := hCj (fun u ↦ q (σ u)) (hq.comp σ.strictMono) (fun u ↦ hmem (σ u))
      rw [dominationColor_eq_some_succ_iff] at hcol ⊢
      rcases hcol with ⟨hge, hdom'⟩
      simp only [Matrix.submatrix_apply, id_eq] at hge hdom'
      refine ⟨hge, fun i hi ↦ ?_⟩
      by_cases hmemσ : ∃ u : Fin r', σ u = i
      · rcases hmemσ with ⟨u, rfl⟩
        exact hdom' u (fun hEq ↦ hi (congrArg σ hEq))
      · push Not at hmemσ
        rcases hdom q hq hmem i hmemσ with ⟨u, hu⟩
        by_cases huj : u = j₀
        · subst huj; exact hu
        · have := hdom' u huj; omega

/-- Shared reduction step: restrict columns of all `k` matrices along `φ : Fin N' ↪o Fin N` and
restrict rows of matrix `ℓ` along `σ : Fin s ↪o Fin (r ℓ)` (`1 ≤ s < r ℓ`). Packages the updated
family `(r', P')`, proves row-monotonicity and `(*)`, and lifts any monochromatic clique back. -/
lemma reduce_update_row_submatrix {k N N' s : ℕ} (r : Fin k → ℕ) (hr : ∀ i, 1 ≤ r i)
    (P : ∀ i : Fin k, Matrix (Fin (r i)) (Fin N) ℤ) (h : Fin k → ℤ)
    (hmono : ∀ i, (P i).IsRowMonotone) (hstar : ∀ i q, ∃ j, h i + 4 ≤ P i j q)
    (ℓ : Fin k) (hs1 : 1 ≤ s) (_hs_lt : s < r ℓ)
    (φ : Fin N' ↪o Fin N) (σ : Fin s ↪o Fin (r ℓ))
    (hℓmono : ((P ℓ).submatrix σ φ).IsRowIncreasing ∨ ((P ℓ).submatrix σ φ).IsRowDecreasing)
    (hℓstar : ∀ u : Fin N', ∃ v : Fin s, h ℓ + 4 ≤ P ℓ (σ v) (φ u))
    (hℓdom : ∀ q : Fin (r ℓ) → Fin N', StrictMono q →
      ∀ t : Fin (r ℓ), (∀ v : Fin s, σ v ≠ t) →
        ∃ v : Fin s, P ℓ t (φ (q t)) + 2 ≤ P ℓ (σ v) (φ (q (σ v)))) :
    ∃ (r' : Fin k → ℕ) (P' : ∀ i : Fin k, Matrix (Fin (r' i)) (Fin N') ℤ),
      (∀ i, 1 ≤ r' i) ∧ ∑ i, r' i + r ℓ = ∑ i, r i + s ∧
      (∀ i, (P' i).IsRowMonotone) ∧ (∀ i u, ∃ j, h i + 4 ≤ P' i j u) ∧
      ∀ (C' : Finset (Fin N')) (col' : ∀ i, Fin (r' i + 1)),
        (∀ i, IsDominationMonoClique (P' i) (h i) C' (col' i)) →
        ∃ col : ∀ i, Fin (r i + 1),
          ∀ i, IsDominationMonoClique (P i) (h i) (C'.image φ) (col i) := by
  classical
  let r' : Fin k → ℕ := Function.update r ℓ s
  let P' : ∀ i : Fin k, Matrix (Fin (r' i)) (Fin N') ℤ := fun i ↦
    if hi : i = ℓ then
      ((P ℓ).submatrix σ φ).submatrix (Fin.cast (by simp [r', hi])) id
    else
      ((P i).submatrix id φ).submatrix (Fin.cast (by simp [r', hi])) id
  have hr'pos : ∀ i, 1 ≤ r' i := by
    intro i
    by_cases hi : i = ℓ
    · simp [r', hi, hs1]
    · simp [r', hi, hr i]
  have hsum : ∑ i, r' i + r ℓ = ∑ i, r i + s := by
    rw [← add_sum_erase _ r' (mem_univ ℓ), ← add_sum_erase _ r (mem_univ ℓ)]
    have heq : ∑ i ∈ univ.erase ℓ, r' i = ∑ i ∈ univ.erase ℓ, r i :=
      sum_congr rfl fun i hi ↦ by simp [r', (mem_erase.mp hi).1]
    simp only [r', Function.update_self, heq]
    omega
  refine ⟨r', P', hr'pos, hsum, ?_, ?_, ?_⟩
  · intro i
    dsimp only [P']
    split_ifs with hi
    · have hm : ((P ℓ).submatrix σ φ).IsRowMonotone :=
        hℓmono.elim Matrix.IsRowIncreasing.isRowMonotone Matrix.IsRowDecreasing.isRowMonotone
      exact hm.submatrix_id_right _
    · exact ((hmono i).submatrix_id_orderEmbedding φ).submatrix_id_right _
  · intro i u
    dsimp only [P']
    split_ifs with hi
    · rcases hℓstar u with ⟨v, hv⟩
      exact ⟨Fin.cast (by simp [r', hi]) v, by simpa [Matrix.submatrix_apply, hi] using hv⟩
    · rcases hstar i (φ u) with ⟨j, hj⟩
      exact ⟨Fin.cast (by simp [r', hi]) j, by simpa [Matrix.submatrix_apply] using hj⟩
  · intro C' col' hC'
    have hlift : ∀ i : Fin k, ∃ c : Fin (r i + 1),
        IsDominationMonoClique (P i) (h i) (C'.image φ) c := by
      intro i
      by_cases hi : i = ℓ
      · rw [hi]
        have hraw := hC' ℓ
        dsimp only [P'] at hraw
        split_ifs at hraw with hℓℓ
        · have hCℓ := (isDominationMonoClique_of_submatrix_cast (by simp [r'])).mp hraw
          have hsub : ((P ℓ).submatrix id φ).submatrix σ id = (P ℓ).submatrix σ φ := rfl
          rw [← hsub] at hCℓ hℓmono
          rcases exists_color_of_row_drop hs1 σ hℓmono hℓstar
              (fun q hq _ t ht ↦ hℓdom q hq t ht) hCℓ with ⟨c, hc⟩
          exact ⟨c, hc.image_of_strictMono φ.strictMono⟩
        · exact absurd rfl hℓℓ
      · have hraw := hC' i
        dsimp only [P'] at hraw
        split_ifs at hraw
        have hCi := (isDominationMonoClique_of_submatrix_cast (by simp [r', hi])).mp hraw
        exact ⟨Fin.cast (by simp [r', hi]) (col' i), hCi.image_of_strictMono φ.strictMono⟩
    choose col hcol using hlift
    exact ⟨col, hcol⟩

end DominationHelpers

end Papers.arxiv_2208_01010
