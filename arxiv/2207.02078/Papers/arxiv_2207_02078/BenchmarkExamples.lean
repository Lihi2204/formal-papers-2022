module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor McMeel and Panos Parpas,
   "Uncertainty quantification for subgradient descent, with applications to relaxations of
   discrete problems", arXiv:2207.02078 (v1), https://arxiv.org/abs/2207.02078. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02078.Foundations
public import Papers.arxiv_2207_02078.SubmodularMinCut
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.PairCutCapacity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Benchmark Examples: Canonical $s,t$-Cut Submodularity and Target-Curve Feasibility

Canonical undirected $s,t$-cut submodularity, equivalence with the 4-vertex path min-cut
benchmark (`exmp::IntroConvex`, `fig::stCutIntro`), and uniform $L^2$-ball feasibility for the
Section 6.1 quadratic experiment target curve in McMeel and Parpas (`arXiv:2207.02078v1`).

## Main declarations

- Canonical $s,t$-cut submodularity: `stCutFn`, `stCutNormalized`, `isSubmodular_stCutFn`,
  `isSubmodular_stCutNormalized`, `exists_stCutFn_eq_iff`,
  `isMin_stCutFn_iff_isMin_pairCutCapacity`, `pathGraphCap`, `pathInternalEmb`,
  `pathCutFn_eq_pairCutCapacity`, `pathCutFn_eq_stCutFn`,
  `exists_minimizer_pathCutFn_two_not_corner`.
- Target curve feasibility: `quadTargetScalar`, `quadTargetScalar_nonneg`,
  `continuous_quadTargetScalar`, `quadTargetScalar_le_one`, `quadTargetVec`, `quadTargetPair`,
  `quadTargetPair_mem_closedBall`.

## Source correspondence

Anchored to `UQSubTex.tex` (`arXiv:2207.02078v1`):
- Sections 1 (`\label{exmp::Intro}`, lines 92–98), 2.1 (line 209), 6.2
  (`\label{exmp::IntroConvex}`, lines 613–648): `stCutFn`, `stCutNormalized`,
  `isSubmodular_stCutFn`,
  `isSubmodular_stCutNormalized`, `exists_stCutFn_eq_iff`, `pathGraphCap`, `pathInternalEmb`,
  `pathCutFn_eq_pairCutCapacity`, `pathCutFn_eq_stCutFn`,
  `exists_minimizer_pathCutFn_two_not_corner`.
- Section 6.1 (lines 588–590): `quadTargetScalar`, `quadTargetScalar_nonneg`,
  `continuous_quadTargetScalar`, `quadTargetScalar_le_one`, `quadTargetVec`, `quadTargetPair`,
  `quadTargetPair_mem_closedBall`.

## Formalization Notes

- Section 6.2 (`\label{exmp::IntroConvex}`, line 626): at `θ = 2`, `(1 / 2, 1)` minimizes
  `lovaszExtension` (`exists_minimizer_pathCutFn_two_not_corner`).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2207_02078

/-! ### Canonical $s,t$-cut submodularity and path-graph bridge -/

section StCutSubmodularity

/-- Undirected `s,t`-cut capacity on subsets `S` of internal vertices `{v : V // v ≠ s ∧ v ≠ t}`,
defined via `TauCeti.pairCutCapacity` of `insert s (S.map Subtype.val)`. -/
noncomputable def stCutFn {V : Type*} [Fintype V] (c : Sym2 V → ℝ) (s t : V)
    (S : Finset {v : V // v ≠ s ∧ v ≠ t}) : ℝ := by
  classical
  exact TauCeti.pairCutCapacity c (insert s (S.map ⟨Subtype.val, Subtype.val_injective⟩))

/-- Definitional formula for `stCutFn`. -/
theorem stCutFn_def {V : Type*} [Fintype V] [DecidableEq V] (c : Sym2 V → ℝ) (s t : V)
    (S : Finset {v : V // v ≠ s ∧ v ≠ t}) :
    stCutFn c s t S =
      TauCeti.pairCutCapacity c (insert s (S.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  dsimp only [stCutFn]; congr!

/-- Normalized `s,t`-cut capacity `stCutFn c s t S - stCutFn c s t ∅`, vanishing at `∅`. -/
noncomputable def stCutNormalized {V : Type*} [Fintype V] (c : Sym2 V → ℝ) (s t : V)
    (S : Finset {v : V // v ≠ s ∧ v ≠ t}) : ℝ :=
  stCutFn c s t S - stCutFn c s t ∅

/-- Definitional formula for `stCutNormalized`. -/
theorem stCutNormalized_def {V : Type*} [Fintype V] (c : Sym2 V → ℝ) (s t : V)
    (S : Finset {v : V // v ≠ s ∧ v ≠ t}) :
    stCutNormalized c s t S = stCutFn c s t S - stCutFn c s t ∅ := by rfl

@[simp, grind =]
theorem stCutNormalized_empty {V : Type*} [Fintype V] (c : Sym2 V → ℝ) (s t : V) :
    stCutNormalized c s t ∅ = 0 := by rw [stCutNormalized_def, sub_self]

private def insertSubtypeLatticeHom {V : Type*} [DecidableEq V] (s t : V) :
    LatticeHom (Finset {v : V // v ≠ s ∧ v ≠ t}) (Finset V) where
  toFun S := insert s (S.map ⟨Subtype.val, Subtype.val_injective⟩)
  map_sup' S T := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_union,
      Function.Embedding.coeFn_mk, Subtype.exists]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨v, hv, h | h, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨v, hv, h, rfl⟩)
      · exact Or.inr (Or.inr ⟨v, hv, h, rfl⟩)
    · rintro ((rfl | ⟨v, hv, h, rfl⟩) | (rfl | ⟨v, hv, h, rfl⟩))
      · exact Or.inl rfl
      · exact Or.inr ⟨v, hv, Or.inl h, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨v, hv, Or.inr h, rfl⟩
  map_inf' S T := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_inter,
      Function.Embedding.coeFn_mk, Subtype.exists]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨v, hv, hmem, rfl⟩)
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr ⟨v, hv, hmem.1, rfl⟩, Or.inr ⟨v, hv, hmem.2, rfl⟩⟩
    · rintro ⟨rfl | ⟨v, hv, hS, rfl⟩, h2⟩
      · exact Or.inl rfl
      · rcases h2 with hvs | ⟨w, hw, hT, hvw⟩
        · exact absurd hvs hv.1
        · obtain rfl : w = v := hvw; exact Or.inr ⟨w, hw, ⟨hS, hT⟩, rfl⟩

/-- Nonnegative off-diagonal pair capacities induce a submodular `s,t`-cut function `stCutFn`. -/
theorem isSubmodular_stCutFn {V : Type*} [Fintype V] [DecidableEq V] (c : Sym2 V → ℝ) (s t : V)
    (hc : ∀ u v : V, u ≠ v → 0 ≤ c s(u, v)) :
    TauCeti.IsSubmodular (stCutFn c s t) := by
  have hsub := (TauCeti.isSubmodular_pairCutCapacity c hc).comp_latticeHom
    (insertSubtypeLatticeHom s t)
  exact (show TauCeti.pairCutCapacity c ∘ insertSubtypeLatticeHom s t = stCutFn c s t from
    funext fun S ↦ (stCutFn_def c s t S).symm) ▸ hsub

/-- Nonnegative off-diagonal pair capacities induce a submodular normalized `s,t`-cut function
`stCutNormalized`. -/
theorem isSubmodular_stCutNormalized {V : Type*} [Fintype V] [DecidableEq V] (c : Sym2 V → ℝ)
    (s t : V) (hc : ∀ u v : V, u ≠ v → 0 ≤ c s(u, v)) :
    TauCeti.IsSubmodular (stCutNormalized c s t) := by
  have hsub := (isSubmodular_stCutFn c s t hc).add
    (TauCeti.isSubmodular_const (-stCutFn c s t ∅))
  exact (show (fun S ↦ stCutFn c s t S + -stCutFn c s t ∅) = stCutNormalized c s t from
    funext fun S ↦ by rw [stCutNormalized_def, sub_eq_add_neg]) ▸ hsub

/-- Bijection between `s,t`-cuts `A : Finset V` (`s ∈ A ∧ t ∉ A`) and subsets `S` of internal
vertices `{v : V // v ≠ s ∧ v ≠ t}` when `s ≠ t`. -/
theorem exists_stCutFn_eq_iff {V : Type*} [DecidableEq V] {s t : V} (hst : s ≠ t)
    (A : Finset V) :
    (s ∈ A ∧ t ∉ A) ↔
      ∃ S : Finset {v : V // v ≠ s ∧ v ≠ t},
        A = insert s (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  constructor
  · rintro ⟨hs, ht⟩
    refine ⟨A.subtype (fun v ↦ v ≠ s ∧ v ≠ t), ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_subtype,
      Function.Embedding.coeFn_mk, Subtype.exists]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · by_cases hxs : x = s
      · exact Or.inl hxs
      · exact Or.inr ⟨x, ⟨hxs, fun h ↦ ht (h ▸ hx)⟩, hx, rfl⟩
    · rintro (rfl | ⟨v, _, hv, rfl⟩) <;> assumption
  · rintro ⟨S, rfl⟩
    refine ⟨Finset.mem_insert_self _ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists,
      not_or, not_exists]
    exact ⟨hst.symm, fun _ hv ⟨_, hvt⟩ ↦ hv.2 hvt⟩

/-- Minimum `s,t`-cut equivalence: `S₀` minimizes `stCutFn c s t` iff its `V`-cut minimizes
`TauCeti.pairCutCapacity c` over all `s,t`-separated vertex sets `A` with `s ∈ A ∧ t ∉ A`. -/
theorem isMin_stCutFn_iff_isMin_pairCutCapacity {V : Type*} [Fintype V] [DecidableEq V]
    (c : Sym2 V → ℝ) {s t : V} (hst : s ≠ t) (S₀ : Finset {v : V // v ≠ s ∧ v ≠ t}) :
    (∀ S : Finset {v : V // v ≠ s ∧ v ≠ t}, stCutFn c s t S₀ ≤ stCutFn c s t S) ↔
      ∀ A : Finset V, s ∈ A ∧ t ∉ A →
        TauCeti.pairCutCapacity c (insert s (S₀.map ⟨Subtype.val, Subtype.val_injective⟩)) ≤
          TauCeti.pairCutCapacity c A := by
  constructor
  · intro hmin A hstA
    obtain ⟨S, rfl⟩ := (exists_stCutFn_eq_iff hst A).mp hstA
    simpa only [← stCutFn_def] using hmin S
  · intro hmin S; rw [stCutFn_def, stCutFn_def]
    exact hmin _ ((exists_stCutFn_eq_iff hst _).mpr ⟨S, rfl⟩)

/-- Undirected edge capacities on `Sym2 (Fin 4)` for the 4-vertex path `0 -(θ)- 1 -(2)- 2 -(3)- 3`.
-/
def pathGraphCap (θ : ℝ) : Sym2 (Fin 4) → ℝ := fun p ↦
  if p = s((0 : Fin 4), 1) then θ
  else if p = s((1 : Fin 4), 2) then 2
  else if p = s((2 : Fin 4), 3) then 3
  else 0

/-- Definitional formula for `pathGraphCap`. -/
theorem pathGraphCap_def (θ : ℝ) (p : Sym2 (Fin 4)) :
    pathGraphCap θ p =
      if p = s((0 : Fin 4), 1) then θ
      else if p = s((1 : Fin 4), 2) then 2
      else if p = s((2 : Fin 4), 3) then 3
      else 0 := by rfl

/-- Canonical embedding of `Fin 2` onto the internal vertices `{1, 2}` of `Fin 4` avoiding
source `0` and sink `3`. -/
def pathInternalEmb : Fin 2 ↪ {v : Fin 4 // v ≠ 0 ∧ v ≠ 3} where
  toFun i := if i = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
  inj' i j h := by fin_cases i <;> fin_cases j <;> simp_all

@[simp] theorem pathInternalEmb_zero : (pathInternalEmb 0 : Fin 4) = 1 := by rfl

@[simp] theorem pathInternalEmb_one : (pathInternalEmb 1 : Fin 4) = 2 := by rfl

private lemma pathGraphCap_crosses_val (θ : ℝ) (p : Sym2 (Fin 4)) (A : Set (Fin 4))
    [DecidablePred fun q : Sym2 (Fin 4) ↦ q.Crosses A] :
    (if p.Crosses A then pathGraphCap θ p else 0) =
      (if p = s(0, 1) ∧ p.Crosses A then θ else 0) +
        (if p = s(1, 2) ∧ p.Crosses A then 2 else 0) +
        (if p = s(2, 3) ∧ p.Crosses A then 3 else 0) := by
  by_cases hp : p.Crosses A
  · rw [pathGraphCap_def]; simp only [hp, ↓reduceIte, and_true]
    have h01_12 : (s((0 : Fin 4), 1) : Sym2 (Fin 4)) ≠ s(1, 2) := by decide
    have h01_23 : (s((0 : Fin 4), 1) : Sym2 (Fin 4)) ≠ s(2, 3) := by decide
    have h12_23 : (s((1 : Fin 4), 2) : Sym2 (Fin 4)) ≠ s(2, 3) := by decide
    by_cases h01 : p = s(0, 1)
    · subst h01; simp [h01_12, h01_23]
    · by_cases h12 : p = s(1, 2)
      · subst h12; simp [h01, h12_23]
      · by_cases h23 : p = s(2, 3) <;> simp [h01, h12, h23]
  · simp [hp]

private lemma mem_pathCut_iff (base : Fin 4) (S : Finset (Fin 2)) (v : Fin 4) :
    v ∈ insert base ((S.map pathInternalEmb).map ⟨Subtype.val, Subtype.val_injective⟩) ↔
      v = base ∨ (v = 1 ∧ (0 : Fin 2) ∈ S) ∨ (v = 2 ∧ (1 : Fin 2) ∈ S) := by
  simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
  constructor
  · rintro (rfl | ⟨w, _, ⟨i, hiS, hi⟩, rfl⟩)
    · exact Or.inl rfl
    · have hw := congrArg Subtype.val hi
      rcases i with ⟨i, hiLt⟩; interval_cases i
      · rw [show (⟨0, hiLt⟩ : Fin 2) = 0 from rfl, pathInternalEmb_zero] at hw
        exact Or.inr (Or.inl ⟨hw.symm, hiS⟩)
      · rw [show (⟨1, hiLt⟩ : Fin 2) = 1 from rfl, pathInternalEmb_one] at hw
        exact Or.inr (Or.inr ⟨hw.symm, hiS⟩)
  · rintro (rfl | ⟨rfl, h0⟩ | ⟨rfl, h1⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨1, by decide, ⟨0, h0, Subtype.ext pathInternalEmb_zero⟩, rfl⟩
    · exact Or.inr ⟨2, by decide, ⟨1, h1, Subtype.ext pathInternalEmb_one⟩, rfl⟩

/-- Equivalence of `pathCutFn θ S` with `TauCeti.pairCutCapacity (pathGraphCap θ)` on `Fin 4`
where `S` selects internal vertices on the sink (`3`) side of the cut. -/
theorem pathCutFn_eq_pairCutCapacity (θ : ℝ) (S : Finset (Fin 2)) :
    pathCutFn θ S = TauCeti.pairCutCapacity (pathGraphCap θ)
      (insert (3 : Fin 4) ((S.map pathInternalEmb).map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  let A : Finset (Fin 4) :=
    insert (3 : Fin 4) ((S.map pathInternalEmb).map ⟨Subtype.val, Subtype.val_injective⟩)
  have h0A : (0 : Fin 4) ∉ A := by dsimp [A]; rw [mem_pathCut_iff]; simp
  have h3A : (3 : Fin 4) ∈ A := by dsimp [A]; rw [mem_pathCut_iff]; simp
  have h1A : (1 : Fin 4) ∈ A ↔ (0 : Fin 2) ∈ S := by dsimp [A]; rw [mem_pathCut_iff]; simp
  have h2A : (2 : Fin 4) ∈ A ↔ (1 : Fin 2) ∈ S := by dsimp [A]; rw [mem_pathCut_iff]; simp
  classical
  rw [TauCeti.pairCutCapacity_def]; simp_rw [pathGraphCap_crosses_val, Finset.sum_add_distrib]
  have hc01 : (s((0 : Fin 4), 1) : Sym2 (Fin 4)).Crosses (A : Set (Fin 4)) ↔
      (0 : Fin 2) ∈ S := by rw [Sym2.crosses_mk_iff]; simp [h0A, h1A]
  have hc12 : (s((1 : Fin 4), 2) : Sym2 (Fin 4)).Crosses (A : Set (Fin 4)) ↔
      ((0 : Fin 2) ∈ S) ≠ ((1 : Fin 2) ∈ S) := by
    rw [Sym2.crosses_mk_iff]; simp only [Finset.mem_coe, h1A, h2A]; tauto
  have hc23 : (s((2 : Fin 4), 3) : Sym2 (Fin 4)).Crosses (A : Set (Fin 4)) ↔
      (1 : Fin 2) ∉ S := by rw [Sym2.crosses_mk_iff]; simp [h2A, h3A]
  change pathCutFn θ S =
    (∑ p : Sym2 (Fin 4), if p = s(0, 1) ∧ p.Crosses (A : Set (Fin 4)) then θ else 0) +
      (∑ p : Sym2 (Fin 4), if p = s(1, 2) ∧ p.Crosses (A : Set (Fin 4)) then 2 else 0) +
      (∑ p : Sym2 (Fin 4), if p = s(2, 3) ∧ p.Crosses (A : Set (Fin 4)) then 3 else 0)
  rw [Fintype.sum_eq_single s(0, 1) (fun p hp ↦ by simp [hp]),
    Fintype.sum_eq_single s(1, 2) (fun p hp ↦ by simp [hp]),
    Fintype.sum_eq_single s(2, 3) (fun p hp ↦ by simp [hp]), pathCutFn_def]
  simp [hc01, hc12, hc23]

/-- Equivalent `stCutFn` formulation of `pathCutFn θ S` via complement symmetry of
`TauCeti.pairCutCapacity`. -/
theorem pathCutFn_eq_stCutFn (θ : ℝ) (S : Finset (Fin 2)) :
    pathCutFn θ S = stCutFn (pathGraphCap θ) 0 3 (Sᶜ.map pathInternalEmb) := by
  rw [pathCutFn_eq_pairCutCapacity, stCutFn_def, ← TauCeti.pairCutCapacity_compl]
  congr 1; ext v
  fin_cases v <;> rw [Finset.mem_compl, mem_pathCut_iff, mem_pathCut_iff] <;> simp

/-- At `θ = 2`, the non-corner midpoint `![1 / 2, 1]` minimizes the normalized Lovász extension of
`pathCutFn 2` over `[0, 1]^2` while differing from both corners `![0, 1]` and `![1, 1]`. -/
theorem exists_minimizer_pathCutFn_two_not_corner :
    IsMinOn (lovaszExtension fun S ↦ pathCutFn 2 S - pathCutFn 2 ∅)
        {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} ![1 / 2, 1] ∧
      (![1 / 2, 1] : Fin 2 → ℝ) ≠ ![0, 1] ∧
      (![1 / 2, 1] : Fin 2 → ℝ) ≠ ![1, 1] := by
  have hmem : (![1 / 2, 1] : Fin 2 → ℝ) ∈ {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} :=
    fun i ↦ by fin_cases i <;> norm_num
  refine ⟨(isMinOn_lovaszExtension_pathCutFn_iff hmem).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_, ?_⟩
  · intro h; have h0 := congrFun h 0; norm_num at h0
  · intro h; have h0 := congrFun h 0; norm_num at h0

end StCutSubmodularity

/-! ### Target-curve feasibility on a closed ball -/

section QuadTargetFeasibility

/-- Target scalar curve `θ ↦ |4 / 5 + (1 / 4) exp(sin θ) - cosh((sin θ)^2)| * (1 + sin(2 θ))`
on `ℝ`. -/
noncomputable def quadTargetScalar (θ : ℝ) : ℝ :=
  |4 / 5 + 1 / 4 * Real.exp (Real.sin θ) - Real.cosh (Real.sin θ ^ 2)| *
    (1 + Real.sin (2 * θ))

/-- Definitional formula for `quadTargetScalar`. -/
theorem quadTargetScalar_def (θ : ℝ) :
    quadTargetScalar θ =
      |4 / 5 + 1 / 4 * Real.exp (Real.sin θ) - Real.cosh (Real.sin θ ^ 2)| *
        (1 + Real.sin (2 * θ)) := by rfl

/-- Nonnegativity of `quadTargetScalar`. -/
theorem quadTargetScalar_nonneg (θ : ℝ) : 0 ≤ quadTargetScalar θ := by
  rw [quadTargetScalar_def]
  exact mul_nonneg (abs_nonneg _) (by linarith [Real.neg_one_le_sin (2 * θ)])

/-- Continuity of `quadTargetScalar`. -/
theorem continuous_quadTargetScalar : Continuous quadTargetScalar := by
  rw [show quadTargetScalar = fun θ : ℝ ↦
      |4 / 5 + 1 / 4 * Real.exp (Real.sin θ) - Real.cosh (Real.sin θ ^ 2)| *
        (1 + Real.sin (2 * θ)) from funext quadTargetScalar_def]
  fun_prop

private lemma exp_half_bounds :
    (1648 / 1000 : ℝ) < Real.exp (1 / 2 : ℝ) ∧ Real.exp (1 / 2 : ℝ) < 165 / 100 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h1 : (1648 / 1000 : ℝ) ^ 2 < Real.exp (1 / 2 : ℝ) ^ 2 :=
    hsq ▸ (by norm_num : (1648 / 1000 : ℝ) ^ 2 < 2.7182818283).trans Real.exp_one_gt_d9
  have h2 : Real.exp (1 / 2 : ℝ) ^ 2 < (165 / 100 : ℝ) ^ 2 :=
    hsq ▸ Real.exp_one_lt_d9.trans (by norm_num)
  exact ⟨by nlinarith [Real.exp_pos (1 / 2 : ℝ)], by nlinarith [Real.exp_pos (1 / 2 : ℝ)]⟩

private lemma cosh_half_lt : Real.cosh (1 / 2 : ℝ) < 113 / 100 := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hinv : (Real.exp (1 / 2 : ℝ))⁻¹ < 1000 / 1648 := by
    rw [← one_div, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith [exp_half_bounds.1]
  linarith [exp_half_bounds.2]

private lemma cosh_one_lt : Real.cosh 1 < 1544 / 1000 := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hinv : (Real.exp (1 : ℝ))⁻¹ < 1000 / 2718 := by
    rw [← one_div, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  linarith [Real.exp_one_lt_d9]

/-- Uniform pointwise bound `quadTargetScalar θ ≤ 1` for all `θ : ℝ`. -/
theorem quadTargetScalar_le_one (θ : ℝ) : quadTargetScalar θ ≤ 1 := by
  rw [quadTargetScalar_def, Real.sin_two_mul]
  set s : ℝ := Real.sin θ
  set c : ℝ := Real.cos θ
  let A : ℝ := 4 / 5 + 1 / 4 * Real.exp s - Real.cosh (s ^ 2)
  let B : ℝ := 1 + 2 * s * c
  have hsc_id : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hs_ge : -1 ≤ s := Real.neg_one_le_sin θ
  have hs_le : s ≤ 1 := Real.sin_le_one θ
  have hs2_le : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  have hB_nn : 0 ≤ B := by dsimp only [B]; nlinarith [sq_nonneg (s + c)]
  have hB_le2 : B ≤ 2 := by dsimp only [B]; nlinarith [sq_nonneg (s - c)]
  have hcosh_ge1 : 1 ≤ Real.cosh (s ^ 2) := Real.one_le_cosh (s ^ 2)
  have hcosh_le1 : Real.cosh (s ^ 2) ≤ Real.cosh 1 :=
    Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (sq_nonneg s), abs_one]; exact hs2_le)
  have hcosh_half : s ^ 2 ≤ 1 / 2 → Real.cosh (s ^ 2) < 1325 / 1000 := fun hs2 ↦ by
    rw [Real.cosh_eq]
    have h1 := (Real.exp_le_exp.mpr hs2).trans_lt exp_half_bounds.2
    have h2 : Real.exp (-(s ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
    linarith
  by_cases hs0 : 0 ≤ s
  · have hA_up : A ≤ 1 / 2 := by
      dsimp only [A]; linarith [Real.exp_le_exp.mpr hs_le, Real.exp_one_lt_d9]
    have hA_lo : -(1 / 2 : ℝ) ≤ A := by
      dsimp only [A]
      by_cases hs2 : s ^ 2 ≤ 1 / 2
      · linarith [Real.one_le_exp hs0, hcosh_half hs2]
      · push Not at hs2
        have hs_gt : (1 / 2 : ℝ) ≤ s := by nlinarith
        have hexp_ge : (1648 / 1000 : ℝ) < Real.exp s :=
          exp_half_bounds.1.trans_le (Real.exp_le_exp.mpr hs_gt)
        linarith [cosh_one_lt]
    have hA_abs : |A| ≤ 1 / 2 := abs_le.mpr ⟨hA_lo, hA_up⟩
    nlinarith
  · push Not at hs0
    have hexp_le1 : Real.exp s ≤ 1 := Real.exp_le_one_iff.mpr hs0.le
    have hexp_neg1 : (3678 / 10000 : ℝ) < Real.exp (-1 : ℝ) := by
      rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 1)]; linarith [Real.exp_one_lt_d9]
    have hexp_ge_neg1 : (3678 / 10000 : ℝ) < Real.exp s :=
      hexp_neg1.trans_le (Real.exp_le_exp.mpr hs_ge)
    have hA_up : A ≤ 1 / 20 := by dsimp only [A]; linarith
    by_cases hc0 : 0 ≤ c
    · have hB_le1 : B ≤ 1 := by dsimp only [B]; nlinarith
      have hA_lo : -1 ≤ A := by dsimp only [A]; linarith [cosh_one_lt]
      have hA_abs : |A| ≤ 1 := abs_le.mpr ⟨hA_lo, by linarith⟩
      nlinarith
    · push Not at hc0
      by_cases hs2 : s ^ 2 ≤ 1 / 2
      · have hA_lo : -(1 / 2 : ℝ) ≤ A := by dsimp only [A]; linarith [hcosh_half hs2]
        have hA_abs : |A| ≤ 1 / 2 := abs_le.mpr ⟨hA_lo, by linarith⟩
        nlinarith
      · push Not at hs2
        have hw1 : 0 ≤ 2 * c ^ 2 := by positivity
        have hw2 : 0 ≤ 1 - 2 * c ^ 2 := by nlinarith
        have hsum_w : 2 * c ^ 2 + (1 - 2 * c ^ 2) = 1 := by ring
        have hexp1 : Real.exp (s ^ 2) ≤
            (2 * c ^ 2) * Real.exp (1 / 2) + (1 - 2 * c ^ 2) * Real.exp 1 := by
          simpa only [smul_eq_mul, show (2 * c ^ 2) * (1 / 2 : ℝ) + (1 - 2 * c ^ 2) * 1 =
              s ^ 2 by nlinarith] using
            convexOn_exp.2 (mem_univ (1 / 2 : ℝ)) (mem_univ (1 : ℝ)) hw1 hw2 hsum_w
        have hexp2 : Real.exp (-(s ^ 2)) ≤
            (2 * c ^ 2) * Real.exp (-(1 / 2 : ℝ)) + (1 - 2 * c ^ 2) * Real.exp (-1) := by
          simpa only [smul_eq_mul, show (2 * c ^ 2) * (-(1 / 2 : ℝ)) + (1 - 2 * c ^ 2) * (-1) =
              -(s ^ 2) by nlinarith] using
            convexOn_exp.2 (mem_univ (-(1 / 2 : ℝ))) (mem_univ (-1 : ℝ)) hw1 hw2 hsum_w
        have hcosh_conv : Real.cosh (s ^ 2) ≤
            (2 * c ^ 2) * Real.cosh (1 / 2) + (1 - 2 * c ^ 2) * Real.cosh 1 := by
          rw [Real.cosh_eq, Real.cosh_eq, Real.cosh_eq]; linarith
        have hcosh_num : Real.cosh (s ^ 2) ≤
            (2 * c ^ 2) * (113 / 100) + (1 - 2 * c ^ 2) * (1544 / 1000) := by
          linarith [mul_le_mul_of_nonneg_left cosh_half_lt.le hw1,
            mul_le_mul_of_nonneg_left cosh_one_lt.le hw2]
        have hA_lo_c : -(6521 / 10000 - 828 / 1000 * c ^ 2) ≤ A := by dsimp only [A]; linarith
        have hbound_pos : 1 / 20 ≤ 6521 / 10000 - 828 / 1000 * c ^ 2 := by nlinarith
        have hA_abs : |A| ≤ 6521 / 10000 - 828 / 1000 * c ^ 2 :=
          abs_le.mpr ⟨hA_lo_c, hA_up.trans hbound_pos⟩
        let x : ℝ := -c
        have hx_pos : 0 < x := neg_pos.mpr hc0
        have hx_sq : c ^ 2 = x ^ 2 := by dsimp [x]; ring
        have hB_le_x : B ≤ 1 + 2 * x := by
          have h0 : 0 ≤ 2 * x * (1 + s) := mul_nonneg (by linarith) (by linarith)
          dsimp only [B, x] at h0 ⊢; linarith
        have hpoly : (6521 / 10000 - 828 / 1000 * x ^ 2) * (1 + 2 * x) ≤ 1 := by
          nlinarith [mul_nonneg hx_pos.le (sq_nonneg (x - 3 / 8))]
        exact (mul_le_mul (hx_sq ▸ hA_abs) hB_le_x hB_nn
          (by linarith [hx_sq ▸ hbound_pos])).trans hpoly

/-- Two-coordinate target curve `θ ↦ (quadTargetScalar θ, quadTargetScalar θ)` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def quadTargetVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![quadTargetScalar θ, quadTargetScalar θ]

@[simp, grind =]
theorem quadTargetVec_apply_zero (θ : ℝ) : quadTargetVec θ 0 = quadTargetScalar θ := by rfl

@[simp, grind =]
theorem quadTargetVec_apply_one (θ : ℝ) : quadTargetVec θ 1 = quadTargetScalar θ := by rfl

/-- Continuity of `quadTargetVec`. -/
theorem continuous_quadTargetVec : Continuous quadTargetVec := by
  rw [show quadTargetVec = fun θ : ℝ ↦ WithLp.toLp 2 ![quadTargetScalar θ, quadTargetScalar θ]
    from funext fun _ ↦ rfl]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> exact continuous_quadTargetScalar)

/-- Uniform pointwise Euclidean norm bound `‖quadTargetVec θ‖ ≤ 3 / 2`. -/
theorem norm_quadTargetVec_le (θ : ℝ) : ‖quadTargetVec θ‖ ≤ 3 / 2 := by
  have hsq : ‖quadTargetVec θ‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, quadTargetVec_apply_zero, quadTargetVec_apply_one]
    nlinarith [quadTargetScalar_nonneg θ, quadTargetScalar_le_one θ]
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- `quadTargetVec` belongs to `MeasureTheory.Lp (EuclideanSpace ℝ (Fin 2)) 2 π` for any finite
measure `π` on `ℝ`. -/
theorem memLp_quadTargetVec (π : Measure ℝ) [IsFiniteMeasure π] : MemLp quadTargetVec 2 π :=
  MemLp.of_bound continuous_quadTargetVec.stronglyMeasurable.aestronglyMeasurable (3 / 2)
    (Eventually.of_forall norm_quadTargetVec_le)

/-- `Lp` element representing the target curve `(quadTargetScalar, quadTargetScalar)`. -/
noncomputable def quadTargetPair (π : Measure ℝ) [IsFiniteMeasure π] :
    Lp (EuclideanSpace ℝ (Fin 2)) 2 π :=
  (memLp_quadTargetVec π).toLp quadTargetVec

/-- Almost-everywhere pointwise identity for `quadTargetPair`. -/
theorem quadTargetPair_ae (π : Measure ℝ) [IsFiniteMeasure π] :
    quadTargetPair π =ᵐ[π] quadTargetVec :=
  (memLp_quadTargetVec π).coeFn_toLp

/-- `‖quadTargetPair π‖ ≤ 3 / 2` for every probability measure `π` on `ℝ`. -/
theorem norm_quadTargetPair_le (π : Measure ℝ) [IsProbabilityMeasure π] :
    ‖quadTargetPair π‖ ≤ 3 / 2 := by
  have hnorm_sq : ‖quadTargetPair π‖ ^ 2 = ∫ θ, ‖quadTargetPair π θ‖ ^ 2 ∂π := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae
      (Eventually.of_forall fun θ ↦ real_inner_self_eq_norm_sq (quadTargetPair π θ))
  have hae : (fun θ ↦ ‖quadTargetPair π θ‖ ^ 2) ≤ᵐ[π] fun _ ↦ (3 / 2 : ℝ) ^ 2 := by
    filter_upwards [quadTargetPair_ae π] with θ hθ
    rw [hθ]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_quadTargetVec_le θ) 2
  have hint_lhs : Integrable (fun θ ↦ ‖quadTargetPair π θ‖ ^ 2) π :=
    (L2.integrable_inner (𝕜 := ℝ) (quadTargetPair π) (quadTargetPair π)).congr
      (Eventually.of_forall fun θ ↦ real_inner_self_eq_norm_sq (quadTargetPair π θ))
  have hle : ‖quadTargetPair π‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
    rw [hnorm_sq]; simpa [integral_const] using integral_mono_ae hint_lhs (integrable_const _) hae
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hle

/-- Feasibility and global optimality of `quadTargetPair π` on `Metric.closedBall 0 (3 / 2)` for
every probability measure `π` on `ℝ` and `0 ≤ μ`, `0 ≤ L`. -/
theorem quadTargetPair_mem_closedBall (π : Measure ℝ) [IsProbabilityMeasure π]
    {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 ≤ L) :
    let F : Lp (EuclideanSpace ℝ (Fin 2)) 2 π → ℝ := expectedObj π
      (fun u θ ↦ quadRSGObj μ L (quadTargetScalar θ) (quadTargetScalar θ) (u 0) (u 1))
    let Ω : Set (Lp (EuclideanSpace ℝ (Fin 2)) 2 π) := Metric.closedBall 0 (3 / 2)
    ‖quadTargetPair π‖ ≤ 3 / 2 ∧ quadTargetPair π ∈ Ω ∧ F (quadTargetPair π) = 0 ∧
      BddBelow (F '' Ω) ∧ quadTargetPair π ∈ optSet F Ω := by
  intro F Ω
  have hnorm := norm_quadTargetPair_le π
  have hmem : quadTargetPair π ∈ Ω := by rwa [Metric.mem_closedBall, dist_zero_right]
  have hF_zero : F (quadTargetPair π) = 0 := by
    have hae : (fun θ ↦ quadRSGObj μ L (quadTargetScalar θ) (quadTargetScalar θ)
        (quadTargetPair π θ 0) (quadTargetPair π θ 1)) =ᵐ[π] fun _ ↦ (0 : ℝ) := by
      filter_upwards [quadTargetPair_ae π] with θ hθ
      rw [hθ, quadTargetVec_apply_zero, quadTargetVec_apply_one, quadRSGObj_self]
    dsimp only [F]; rw [expectedObj_def, integral_congr_ae hae, integral_zero]
  have hF_nonneg : ∀ y : Lp (EuclideanSpace ℝ (Fin 2)) 2 π, 0 ≤ F y := fun y ↦
    integral_nonneg fun θ ↦ quadRSGObj_nonneg hμ hL _ _ _ _
  have hbdd : BddBelow (F '' Ω) := ⟨0, forall_mem_image.mpr fun y _ ↦ hF_nonneg y⟩
  exact ⟨hnorm, hmem, hF_zero, hbdd,
    (mem_optSet_iff_forall_le hbdd).mpr ⟨hmem, fun y _ ↦ hF_zero.symm ▸ hF_nonneg y⟩⟩

end QuadTargetFeasibility

end Papers.arxiv_2207_02078
