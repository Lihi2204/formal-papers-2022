module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Hudson LaFayette, "The
   $t$-Tone Chromatic Number of Classes of Sparse Graphs", arXiv:2212.00610v2,
   https://arxiv.org/abs/2212.00610. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TToneColoring
public import Papers.arxiv_2212_00610.Defs

import Mathlib.Tactic

/-!
# Open Conjectures in `arXiv:2212.00610v2`

Faithful statements of the four open conjectures posed by Cranston and LaFayette in
`arXiv:2212.00610v2`, together with definitional expansions, direct equivalence theorems
linking them to the canonical conjecture predicates in
`PaperLib.Combinatorics.SimpleGraph.TToneColoring`, and implicational sanity checks among
the planar conjectures.

## Main declarations

* `Papers.arxiv_2212_00610.Conj3_6` & `Papers.arxiv_2212_00610.conj3_6_iff`: planar $2$-tone
  square-root bound conjecture `τ₂(G) ≤ √(3 * Δ(G)) + C`, equivalent to
  `SimpleGraph.TTonePlanarSqrtBoundConjecture`.
* `Papers.arxiv_2212_00610.Conj3_7` & `Papers.arxiv_2212_00610.conj3_7_iff`: sharp planar
  $2$-tone conjecture `τ₂(G) ≤ ⌈√(3 * Δ(G) + 121 / 4) + 1 / 4⌉₊`, equivalent to
  `SimpleGraph.TTonePlanarSharpConjecture`.
* `Papers.arxiv_2212_00610.Conj3_8` & `Papers.arxiv_2212_00610.conj3_8_iff`: planar
  girth-$5$ $2$-tone square-root bound conjecture, equivalent to
  `SimpleGraph.TTonePlanarGirthFiveConjecture`.
* `Papers.arxiv_2212_00610.Conj4_5` & `Papers.arxiv_2212_00610.conj4_5_iff`: cycle vs. path
  $t$-tone eventual equality conjecture `τ_t(C_n) = τ_t(P_n)` for sufficiently large `n ≥ 3`,
  equivalent to `SimpleGraph.TToneCyclePathEventuallyEqConjecture`.
* `Papers.arxiv_2212_00610.conj3_7_implies_conj3_6`,
  `Papers.arxiv_2212_00610.conj3_6_implies_conj3_8`: implications among the planar conjectures.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00610v2`):
- Section 3, Conjecture 3.6 (lines 797–800): `Conj3_6`.
- Section 3, Conjecture 3.7 (lines 804–807): `Conj3_7`.
- Section 3, Conjecture 3.8 (lines 812–815): `Conj3_8`.
- Section 4, Conjecture 4.5 (lines 1154–1157): `Conj4_5`.
-/

public section

namespace Papers.arxiv_2212_00610

open SimpleGraph

section Conjectures

universe u

/-- Open planar $2$-tone square-root bound conjecture: there exists an absolute constant `C : ℝ`
such that every finite topologically planar graph `G` satisfies `τ₂(G) ≤ √(3 * Δ(G)) + C`. -/
@[expose] def Conj3_6 : Prop :=
  ∃ C : ℝ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsTopologicallyPlanar →
      (G.tToneChromaticNumber 2 : ℝ) ≤ Real.sqrt (3 * (G.maxDegree : ℝ)) + C

lemma conj3_6_def :
    Conj3_6.{u} =
      (∃ C : ℝ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsTopologicallyPlanar →
          (G.tToneChromaticNumber 2 : ℝ) ≤ Real.sqrt (3 * (G.maxDegree : ℝ)) + C) :=
  rfl

/-- Equivalence between `Conj3_6` and `SimpleGraph.TTonePlanarSqrtBoundConjecture`. -/
@[simp]
theorem conj3_6_iff :
    Conj3_6.{u} ↔ SimpleGraph.TTonePlanarSqrtBoundConjecture :=
  tTonePlanarSqrtBoundConjecture_iff_forall_fintype.{u}.symm

/-- Open sharp planar $2$-tone conjecture: every finite topologically planar graph `G` satisfies
`τ₂(G) ≤ ⌈√(3 * Δ(G) + 121 / 4) + 1 / 4⌉₊` (equivalently `⌈√(3 * Δ(G) + 30.25) + 0.25⌉₊`). -/
@[expose] def Conj3_7 : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsTopologicallyPlanar →
      G.tToneChromaticNumber 2 ≤ ⌈Real.sqrt (3 * (G.maxDegree : ℝ) + 121 / 4) + 1 / 4⌉₊

lemma conj3_7_def :
    Conj3_7.{u} =
      (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsTopologicallyPlanar →
          G.tToneChromaticNumber 2 ≤
            ⌈Real.sqrt (3 * (G.maxDegree : ℝ) + 121 / 4) + 1 / 4⌉₊) :=
  rfl

/-- Equivalence between `Conj3_7` and `SimpleGraph.TTonePlanarSharpConjecture`. -/
@[simp]
theorem conj3_7_iff :
    Conj3_7.{u} ↔ SimpleGraph.TTonePlanarSharpConjecture :=
  tTonePlanarSharpConjecture_iff_forall_fintype.{u}.symm

/-- Open planar girth-$5$ $2$-tone square-root bound conjecture: there exists an absolute constant
`C : ℝ` such that every finite topologically planar graph `G` with girth at least `5`
(`(5 : ℕ∞) ≤ G.egirth`) satisfies `τ₂(G) ≤ √(3 * Δ(G)) + C`. -/
@[expose] def Conj3_8 : Prop :=
  ∃ C : ℝ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsTopologicallyPlanar → (5 : ℕ∞) ≤ G.egirth →
      (G.tToneChromaticNumber 2 : ℝ) ≤ Real.sqrt (3 * (G.maxDegree : ℝ)) + C

lemma conj3_8_def :
    Conj3_8.{u} =
      (∃ C : ℝ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsTopologicallyPlanar → (5 : ℕ∞) ≤ G.egirth →
          (G.tToneChromaticNumber 2 : ℝ) ≤ Real.sqrt (3 * (G.maxDegree : ℝ)) + C) :=
  rfl

/-- Equivalence between `Conj3_8` and `SimpleGraph.TTonePlanarGirthFiveConjecture`. -/
@[simp]
theorem conj3_8_iff :
    Conj3_8.{u} ↔ SimpleGraph.TTonePlanarGirthFiveConjecture :=
  tTonePlanarGirthFiveConjecture_iff_forall_fintype.{u}.symm

/-- Open cycle vs. path $t$-tone eventual equality conjecture: for every `t ≥ 2`, there exists
`N : ℕ` such that `τ_t(C_n) = τ_t(P_n)` for all `n ≥ N` with `3 ≤ n`. -/
@[expose] def Conj4_5 : Prop :=
  ∀ t : ℕ, 2 ≤ t → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 3 ≤ n →
    (cycleGraph n).tToneChromaticNumber t = (pathGraph n).tToneChromaticNumber t

lemma conj4_5_def :
    Conj4_5 =
      (∀ t : ℕ, 2 ≤ t → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 3 ≤ n →
        (cycleGraph n).tToneChromaticNumber t = (pathGraph n).tToneChromaticNumber t) :=
  rfl

/-- Equivalence between `Conj4_5` and `SimpleGraph.TToneCyclePathEventuallyEqConjecture`. -/
@[simp]
theorem conj4_5_iff :
    Conj4_5 ↔ SimpleGraph.TToneCyclePathEventuallyEqConjecture :=
  tToneCyclePathEventuallyEqConjecture_iff_three_le.symm

/-- The sharp planar $2$-tone conjecture `Conj3_7` implies the asymptotic square-root bound
conjecture `Conj3_6` with explicit constant `C = 27 / 4`. -/
theorem conj3_7_implies_conj3_6 : Conj3_7.{u} → Conj3_6.{u} := by
  intro h
  refine ⟨27 / 4, fun {V} _ G _ hpl ↦ ?_⟩
  have h1 : (G.tToneChromaticNumber 2 : ℝ) ≤
      (⌈Real.sqrt (3 * (G.maxDegree : ℝ) + 121 / 4) + 1 / 4⌉₊ : ℝ) :=
    Nat.cast_le.mpr (h G hpl)
  have hx_nonneg : 0 ≤ Real.sqrt (3 * (G.maxDegree : ℝ) + 121 / 4) + 1 / 4 := by positivity
  have h2 : (⌈Real.sqrt (3 * (G.maxDegree : ℝ) + 121 / 4) + 1 / 4⌉₊ : ℝ) <
      (Real.sqrt (3 * (G.maxDegree : ℝ) + 121 / 4) + 1 / 4) + 1 :=
    Nat.ceil_lt_add_one hx_nonneg
  have h3 : Real.sqrt (3 * (G.maxDegree : ℝ) + 121 / 4) ≤
      Real.sqrt (3 * (G.maxDegree : ℝ)) + 11 / 2 := by
    have hsqrt_le : Real.sqrt (3 * (G.maxDegree : ℝ) + 121 / 4) ≤
        Real.sqrt (3 * (G.maxDegree : ℝ)) + Real.sqrt (121 / 4) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq1 : Real.sqrt (3 * (G.maxDegree : ℝ)) ^ 2 = 3 * (G.maxDegree : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt (121 / 4 : ℝ) ^ 2 = 121 / 4 := Real.sq_sqrt (by norm_num)
      have hcross : 0 ≤ Real.sqrt (3 * (G.maxDegree : ℝ)) * Real.sqrt (121 / 4) := by
        positivity
      nlinarith
    have h121 : Real.sqrt (121 / 4 : ℝ) = 11 / 2 := by
      rw [show (121 / 4 : ℝ) = (11 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  linarith

/-- The unconditional planar $2$-tone square-root bound conjecture `Conj3_6` implies the
girth-$5$ restriction `Conj3_8`. -/
theorem conj3_6_implies_conj3_8 : Conj3_6.{u} → Conj3_8.{u} := by
  rintro ⟨C, hC⟩
  exact ⟨C, fun {V} _ G _ hpl _ ↦ hC G hpl⟩

end Conjectures

end Papers.arxiv_2212_00610
