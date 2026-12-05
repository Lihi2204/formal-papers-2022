module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nayana Shibu Deepthi, "Super edge-magic
   total strength of some unicyclic graphs", arXiv:2212.05329, https://arxiv.org/abs/2212.05329v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_05329.Basic
public import Papers.arxiv_2212_05329.PlusC
public import Papers.arxiv_2212_05329.PairPlusOneDefs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Statement Discrepancy Witnesses and Refutation of Conjecture `\label{cnj:main}`

This module provides compiling witnesses under standard Lean axioms for:

1. **Statement discrepancy in `\label{lem:SEM}` (`main.tex`,
   lines 84–88)**: the literal phrasing requiring only that the *set* `{f(u) + f(v) : u v ∈ E(G)}`
   be a consecutive interval (without requiring pairwise distinctness of edge vertex sums across
   `G.edgeSet`) fails both directions of Lemma `\ref{lem:SEM}`, as shown on `cycleGraph 4`
   and `pathGraph 4`. The sharp repaired characterization is
   `SimpleGraph.isSuperEdgeMagicTotal_iff_exists_bijOn_consecutive`.
2. **Proof-formula scope note (`\eqref{eq:semlabel2}`, lines 1082–1094)**:
   the closed-form labeling `\eqref{eq:semlabel2}` in the proof of Theorem `\label{thm:3}` assumes
   `k ≥ 1` and fails injectivity at `k = 0` (`n = 5, r = 1` assigns `4` to both `a_2` and
   `a_{4,1}`), while Theorem `\label{thm:3}` itself remains true for all `k : ℕ` via
   `Papers.arxiv_2212_05329.pairLabelingZero`.
3. **Disproof of Conjecture `\label{cnj:main}` (lines 150–153)**:
   the unicyclic graph `G(7; 0, 0, 0, 0, 0, 0, 4) = unicyclicPlusGraph 7 0 4` (which lies outside
   the bound `c < 2 * n * (k + 1) / (n - 3) = 7 / 2` of Theorem `\label{thm:k+c}`) is super
   edge-magic total with `sm = 26 < 27 = 2 * q + (n + 3) / 2`, refuting
   `Papers.arxiv_2212_05329.UnicyclicSuperEdgeMagicConjecture`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2212_05329`:

* `Papers.arxiv_2212_05329.HasConsecutiveEdgeVertexSumSet`,
  `Papers.arxiv_2212_05329.hasConsecutiveEdgeVertexSumSet_def`,
  `Papers.arxiv_2212_05329.hasConsecutiveEdgeVertexSumSet_iff`,
  `exists_hasConsecutiveEdgeVertexSumSet_not_isSuperEdgeMagicTotal_cycleGraph_four`
  (in `Papers.arxiv_2212_05329`),
  `Papers.arxiv_2212_05329.exists_hasConsecutiveEdgeVertexSumSet_not_extend_pathGraph_four`:
  counterexamples to the literal wording of `\label{lem:SEM}`.
* `Papers.arxiv_2212_05329.pairFormulaKEqZero`,
  `Papers.arxiv_2212_05329.pairFormulaKEqZero_def`,
  `Papers.arxiv_2212_05329.not_injective_pairFormulaKEqZero`:
  collision witness for `\eqref{eq:semlabel2}` at `k = 0` (`n = 5, r = 1`).
* `Papers.arxiv_2212_05329.cnjCounterexampleVertexLabeling`,
  `Papers.arxiv_2212_05329.cnjCounterexampleVertexLabeling_def`,
  `Papers.arxiv_2212_05329.cnjCounterexampleLabeling`,
  `Papers.arxiv_2212_05329.cnjCounterexampleLabeling_def`,
  `Papers.arxiv_2212_05329.isSuperEdgeMagicTotalWith_cnjCounterexampleLabeling`,
  `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicPlusGraph_seven_zero_four`,
  `Papers.arxiv_2212_05329.not_unicyclicSuperEdgeMagicConjecture`,
  `Papers.arxiv_2212_05329.nonvacuity_unicyclicSuperEdgeMagicConjecture`:
  explicit `G(7; 0, 0, 0, 0, 0, 0, 4)` labeling (`c(f) = 26`), strength proof (`sm = 26`),
  disproof of `Papers.arxiv_2212_05329.UnicyclicSuperEdgeMagicConjecture`, and standing-hypothesis
  non-vacuity witness.

## Source correspondence

* Section 1, Lemma `\label{lem:SEM}` (lines 84–88):
  `Papers.arxiv_2212_05329.HasConsecutiveEdgeVertexSumSet`,
  `exists_hasConsecutiveEdgeVertexSumSet_not_isSuperEdgeMagicTotal_cycleGraph_four`
  (in `Papers.arxiv_2212_05329`),
  `Papers.arxiv_2212_05329.exists_hasConsecutiveEdgeVertexSumSet_not_extend_pathGraph_four`.
* Section 1, Conjecture `\label{cnj:main}` (lines 150–153):
  `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicPlusGraph_seven_zero_four`,
  `Papers.arxiv_2212_05329.not_unicyclicSuperEdgeMagicConjecture`,
  `Papers.arxiv_2212_05329.nonvacuity_unicyclicSuperEdgeMagicConjecture`.
* Section 4, `\eqref{eq:semlabel2}` (lines 1082–1094):
  `Papers.arxiv_2212_05329.not_injective_pairFormulaKEqZero`.

## Formalization notes

Documents the missing edge-sum injectivity condition in `\label{lem:SEM}` (lines 84–88), the
`k ≥ 1` scope restriction of the proof formula `\eqref{eq:semlabel2}` (lines 1082–1094), and
the explicit refutation of Conjecture `\label{cnj:main}` (lines 150–153).
-/

public section

namespace Papers.arxiv_2212_05329

open SimpleGraph

/-! ### 1. Literal Formulation and Counterexamples for `\label{lem:SEM}` -/

section LemmaSemDiscrepancy

/-- Weakened edge-sum condition requiring only that `fV` bijects `V` onto `{1, ..., |V|}` and
the image set `{fV u + fV v : uv ∈ E(G)}` equals a nonempty consecutive integer interval
`Set.Ico s (s + k)`, without requiring distinct edges to have distinct sums. -/
def HasConsecutiveEdgeVertexSumSet {V : Type*} (G : SimpleGraph V) (fV : V → ℕ) : Prop :=
  Set.BijOn fV Set.univ (Set.Icc 1 (Nat.card V)) ∧
    ∃ s k : ℕ, 1 ≤ k ∧
      Set.range (fun e : G.edgeSet ↦ edgeVertexSum fV e.1) = Set.Ico s (s + k)

lemma hasConsecutiveEdgeVertexSumSet_def {V : Type*} (G : SimpleGraph V) (fV : V → ℕ) :
    HasConsecutiveEdgeVertexSumSet G fV =
      (Set.BijOn fV Set.univ (Set.Icc 1 (Nat.card V)) ∧
        ∃ s k : ℕ, 1 ≤ k ∧
          Set.range (fun e : G.edgeSet ↦ edgeVertexSum fV e.1) = Set.Ico s (s + k)) := by
  rfl

@[simp, grind =]
lemma hasConsecutiveEdgeVertexSumSet_iff {V : Type*} (G : SimpleGraph V) {fV : V → ℕ} :
    HasConsecutiveEdgeVertexSumSet G fV ↔
      Set.BijOn fV Set.univ (Set.Icc 1 (Nat.card V)) ∧
        ∃ s k : ℕ, 1 ≤ k ∧
          Set.range (fun e : G.edgeSet ↦ edgeVertexSum fV e.1) = Set.Ico s (s + k) := by
  rfl

/-- Counterexample showing that `HasConsecutiveEdgeVertexSumSet` does not imply
`IsSuperEdgeMagicTotal`: `cycleGraph 4` satisfies `HasConsecutiveEdgeVertexSumSet` via
`(1, 3, 2, 4)` (edge-sum image `{4, 5, 6}`), yet is not super edge-magic total. -/
theorem exists_hasConsecutiveEdgeVertexSumSet_not_isSuperEdgeMagicTotal_cycleGraph_four :
    ∃ fV : Fin 4 → ℕ,
      HasConsecutiveEdgeVertexSumSet (cycleGraph 4) fV ∧
        ¬ (cycleGraph 4).IsSuperEdgeMagicTotal := by
  obtain ⟨fV, s, k, hk, hfV, hrange, hnot⟩ :=
    exists_bijOn_consecutive_image_not_isSuperEdgeMagicTotal_cycleGraph_four
  exact ⟨fV, ⟨hfV, s, k, hk, hrange⟩, hnot⟩

/-- Counterexample showing that `HasConsecutiveEdgeVertexSumSet` does not guarantee a valid
`superEdgeMagicExtend`: on the super edge-magic total graph `pathGraph 4`, the vertex bijection
`(1, 4, 2, 3)` satisfies `HasConsecutiveEdgeVertexSumSet` (edge-sum image `{5, 6}`), yet
`superEdgeMagicExtend fV s'` is not a super edge-magic total labeling for any `s' : ℕ`. -/
theorem exists_hasConsecutiveEdgeVertexSumSet_not_extend_pathGraph_four :
    ∃ fV : Fin 4 → ℕ,
      HasConsecutiveEdgeVertexSumSet (pathGraph 4) fV ∧
        ∀ s' : ℕ, ¬ (pathGraph 4).IsSuperEdgeMagicTotalLabeling
          ((pathGraph 4).superEdgeMagicExtend fV s') := by
  obtain ⟨fV, s, k, hk, hfV, hrange, hnot⟩ :=
    exists_bijOn_consecutive_image_not_extend_pathGraph_four
  exact ⟨fV, ⟨hfV, s, k, hk, hrange⟩, hnot⟩

end LemmaSemDiscrepancy

/-! ### 2. Scope Witness for `\eqref{eq:semlabel2}` at `k = 0` -/

section PairFormulaKEqZero

/-- Evaluation at `k = 0` of the piecewise `1 ≤ k` vertex-labeling formula on
`G(5; 0, 1) = unicyclicPairGraph 5 0 1`, assigning cycle labels `(1, 4, 2, 5, 3)` and
extra-pendant labels `5 * 1 + 2 = 7` at vertex `0` and `5 * 0 + 1 + 3 = 4` at vertex `3`. -/
def pairFormulaKEqZero :
    (Fin 5 ⊕ Σ i : Fin 5, Fin (kPair 5 0 1 i)) → ℕ
  | Sum.inl i => if Even i.1 then i.1 / 2 + 1 else (5 + i.1) / 2 + 1
  | Sum.inr ⟨i, _⟩ => if i.1 + 1 = 1 then 5 * 1 + 2 else 5 * 0 + 1 + 3

lemma pairFormulaKEqZero_def :
    pairFormulaKEqZero = fun
      | Sum.inl i => if Even i.1 then i.1 / 2 + 1 else (5 + i.1) / 2 + 1
      | Sum.inr ⟨i, _⟩ => if i.1 + 1 = 1 then 5 * 1 + 2 else 5 * 0 + 1 + 3 := by
  funext x
  rcases x with i | ⟨i, j⟩ <;> simp only [pairFormulaKEqZero]

/-- At `k = 0`, `pairFormulaKEqZero` is not injective on `G(5; 0, 1)`: both the cycle vertex `1`
and the pendant attached to vertex `3` receive label `4`. -/
theorem not_injective_pairFormulaKEqZero : ¬ Function.Injective pairFormulaKEqZero := by
  intro hinj
  have hk3 : 0 < kPair 5 0 1 ⟨3, by decide⟩ := by
    rw [kPair_apply_mem (Or.inr rfl)]
    decide
  have heq :
      pairFormulaKEqZero (Sum.inl ⟨1, by decide⟩) =
        pairFormulaKEqZero (Sum.inr ⟨⟨3, by decide⟩, ⟨0, hk3⟩⟩) := by
    simp only [pairFormulaKEqZero]
    decide
  cases hinj heq

end PairFormulaKEqZero

/-! ### 3. Refutation of Conjecture `\label{cnj:main}` via `G(7; 0, 0, 0, 0, 0, 0, 4)` -/

section ConjectureCounterexample

private lemma bijOn_of_mapsTo_of_surjOn_err {α : Type*} [Fintype α] {f : α → ℕ} {S : Finset ℕ}
    (hcard : Fintype.card α = S.card)
    (hmaps : ∀ x : α, f x ∈ S)
    (hsurj : ∀ m ∈ S, ∃ x : α, f x = m) :
    Set.BijOn f Set.univ (S : Set ℕ) := by
  have himg : Finset.univ.image f = S := by
    refine Finset.Subset.antisymm ?_ ?_
    · intro m hm; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hm; exact hmaps x
    · intro m hm
      obtain ⟨x, hx⟩ := hsurj m hm
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩
  have hinj : Set.InjOn f (Finset.univ : Finset α) :=
    Finset.card_image_iff.mp (by rw [himg, Finset.card_univ, hcard])
  exact ⟨fun x _ ↦ hmaps x, fun x₁ _ x₂ _ h ↦ hinj (Finset.mem_univ x₁) (Finset.mem_univ x₂) h,
    fun m hm ↦ let ⟨x, hx⟩ := hsurj m hm; ⟨x, Set.mem_univ x, hx⟩⟩

/-- Explicit vertex labeling of `G(7; 0, 0, 0, 0, 0, 0, 4) = unicyclicPlusGraph 7 0 4` achieving
edge vertex sums `{4, 5, ..., 14}` and magic constant `26`. -/
def cnjCounterexampleVertexLabeling :
    (Fin 7 ⊕ Σ i : Fin 7, Fin (kPlus 7 0 4 i)) → ℕ
  | Sum.inl i => ![3, 2, 4, 5, 8, 6, 1] i
  | Sum.inr ⟨i, j⟩ =>
    if hi : i.1 = 6 then
      ![7, 9, 10, 11] ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (kPlus_apply_last (by omega))⟩
    else
      Fin.elim0 (Fin.cast (kPlus_apply_ne (by have := i.isLt; omega)) j)

lemma cnjCounterexampleVertexLabeling_def :
    cnjCounterexampleVertexLabeling = fun
      | Sum.inl i => ![3, 2, 4, 5, 8, 6, 1] i
      | Sum.inr ⟨i, j⟩ =>
        if hi : i.1 = 6 then
          ![7, 9, 10, 11] ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (kPlus_apply_last (by omega))⟩
        else
          Fin.elim0 (Fin.cast (kPlus_apply_ne (by have := i.isLt; omega)) j) := by
  funext x
  rcases x with i | ⟨i, j⟩ <;> simp only [cnjCounterexampleVertexLabeling]

private lemma cnjCounterexampleVertexLabeling_inl (i : Fin 7) :
    cnjCounterexampleVertexLabeling (Sum.inl i) = ![3, 2, 4, 5, 8, 6, 1] i := by
  simp only [cnjCounterexampleVertexLabeling]

private lemma cnjCounterexampleVertexLabeling_inr {i : Fin 7} (hi : i.1 = 6)
    (j : Fin (kPlus 7 0 4 i)) :
    cnjCounterexampleVertexLabeling (Sum.inr ⟨i, j⟩) =
      ![7, 9, 10, 11] ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (kPlus_apply_last (by omega))⟩ := by
  simp only [cnjCounterexampleVertexLabeling]
  split_ifs
  rfl

/-- Total labeling extending `cnjCounterexampleVertexLabeling` to `unicyclicPlusGraph 7 0 4` with
magic constant `26`. -/
noncomputable def cnjCounterexampleLabeling :
    (Fin 7 ⊕ Σ i : Fin 7, Fin (kPlus 7 0 4 i)) ⊕ (unicyclicPlusGraph 7 0 4).edgeSet → ℕ :=
  (unicyclicPlusGraph 7 0 4).superEdgeMagicExtend cnjCounterexampleVertexLabeling 4

lemma cnjCounterexampleLabeling_def :
    cnjCounterexampleLabeling =
      (unicyclicPlusGraph 7 0 4).superEdgeMagicExtend cnjCounterexampleVertexLabeling 4 := by
  rfl

private lemma bijOn_cnjCounterexampleVertexLabeling :
    Set.BijOn cnjCounterexampleVertexLabeling Set.univ (Set.Icc 1 11) := by
  rw [← Finset.coe_Icc]
  have hcard :
      Fintype.card (Fin 7 ⊕ Σ i : Fin 7, Fin (kPlus 7 0 4 i)) = (Finset.Icc 1 11).card := by
    rw [card_vertex_unicyclicPendantGraph, sum_kPlus_eq (by decide) 0 4]
    decide
  have hk6 : kPlus 7 0 4 6 = 4 := kPlus_apply_last rfl
  refine bijOn_of_mapsTo_of_surjOn_err hcard ?_ ?_
  · rintro (i | ⟨i, j⟩)
    · rw [cnjCounterexampleVertexLabeling_inl]
      fin_cases i <;> decide
    · by_cases hi : i.1 = 6
      · rw [cnjCounterexampleVertexLabeling_inr hi]
        exact (by decide : ∀ j' : Fin 4, ![7, 9, 10, 11] j' ∈ Finset.Icc 1 11)
          ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (kPlus_apply_last (by omega))⟩
      · exact Fin.elim0 (Fin.cast (kPlus_apply_ne (by have := i.isLt; omega)) j)
  · intro m hm
    rw [Finset.mem_Icc] at hm
    rcases hm with ⟨hm1, hm2⟩
    interval_cases m
    · exact ⟨Sum.inl 6, by rw [cnjCounterexampleVertexLabeling_inl]; decide⟩
    · exact ⟨Sum.inl 1, by rw [cnjCounterexampleVertexLabeling_inl]; decide⟩
    · exact ⟨Sum.inl 0, by rw [cnjCounterexampleVertexLabeling_inl]; decide⟩
    · exact ⟨Sum.inl 2, by rw [cnjCounterexampleVertexLabeling_inl]; decide⟩
    · exact ⟨Sum.inl 3, by rw [cnjCounterexampleVertexLabeling_inl]; decide⟩
    · exact ⟨Sum.inl 5, by rw [cnjCounterexampleVertexLabeling_inl]; decide⟩
    · exact ⟨Sum.inr ⟨6, ⟨0, by rw [hk6]; decide⟩⟩,
        by rw [cnjCounterexampleVertexLabeling_inr rfl]; rfl⟩
    · exact ⟨Sum.inl 4, by rw [cnjCounterexampleVertexLabeling_inl]; decide⟩
    · exact ⟨Sum.inr ⟨6, ⟨1, by rw [hk6]; decide⟩⟩,
        by rw [cnjCounterexampleVertexLabeling_inr rfl]; rfl⟩
    · exact ⟨Sum.inr ⟨6, ⟨2, by rw [hk6]; decide⟩⟩,
        by rw [cnjCounterexampleVertexLabeling_inr rfl]; rfl⟩
    · exact ⟨Sum.inr ⟨6, ⟨3, by rw [hk6]; decide⟩⟩,
        by rw [cnjCounterexampleVertexLabeling_inr rfl]; rfl⟩

private lemma bijOn_edgeVertexSum_cnjCounterexampleVertexLabeling :
    Set.BijOn
      (fun e : (unicyclicPlusGraph 7 0 4).edgeSet ↦
        edgeVertexSum cnjCounterexampleVertexLabeling e.1)
      Set.univ
      (Set.Ico 4 15) := by
  let eEquiv := unicyclicEdgeEquiv (by decide : 3 ≤ 7) (kPlus 7 0 4)
  let g : (Fin 7 ⊕ Σ i : Fin 7, Fin (kPlus 7 0 4 i)) → ℕ :=
    fun x ↦ edgeVertexSum cnjCounterexampleVertexLabeling (eEquiv x).1
  have hk6 : kPlus 7 0 4 6 = 4 := kPlus_apply_last rfl
  have hg_bij : Set.BijOn g Set.univ (Set.Ico 4 15) := by
    rw [← Finset.coe_Ico]
    have hcard :
        Fintype.card (Fin 7 ⊕ Σ i : Fin 7, Fin (kPlus 7 0 4 i)) = (Finset.Ico 4 15).card := by
      rw [card_vertex_unicyclicPendantGraph, sum_kPlus_eq (by decide) 0 4]
      decide
    refine bijOn_of_mapsTo_of_surjOn_err hcard ?_ ?_
    · rintro (i | ⟨i, j⟩)
      · dsimp only [g, eEquiv]
        rw [edgeVertexSum_unicyclicEdgeEquiv_inl, cnjCounterexampleVertexLabeling_inl,
          cnjCounterexampleVertexLabeling_inl]
        fin_cases i <;> decide
      · dsimp only [g, eEquiv]
        rw [edgeVertexSum_unicyclicEdgeEquiv_inr]
        by_cases hi : i.1 = 6
        · rw [cnjCounterexampleVertexLabeling_inl, cnjCounterexampleVertexLabeling_inr hi]
          dsimp only
          rw (occs := .pos [1]) [(Fin.ext hi : i = 6)]
          exact (by decide :
              ∀ j' : Fin 4, ![3, 2, 4, 5, 8, 6, 1] 6 + ![7, 9, 10, 11] j' ∈ Finset.Ico 4 15)
            ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (kPlus_apply_last (by omega))⟩
        · exact Fin.elim0 (Fin.cast (kPlus_apply_ne (by have := i.isLt; omega)) j)
    · intro m hm
      rw [Finset.mem_Ico] at hm
      rcases hm with ⟨hm1, hm2⟩
      interval_cases m
      · exact ⟨Sum.inl 6, by
          dsimp only [g, eEquiv]
          rw [edgeVertexSum_unicyclicEdgeEquiv_inl, cnjCounterexampleVertexLabeling_inl,
            cnjCounterexampleVertexLabeling_inl]
          decide⟩
      · exact ⟨Sum.inl 0, by
          dsimp only [g, eEquiv]
          rw [edgeVertexSum_unicyclicEdgeEquiv_inl, cnjCounterexampleVertexLabeling_inl,
            cnjCounterexampleVertexLabeling_inl]
          decide⟩
      · exact ⟨Sum.inl 1, by
          dsimp only [g, eEquiv]
          rw [edgeVertexSum_unicyclicEdgeEquiv_inl, cnjCounterexampleVertexLabeling_inl,
            cnjCounterexampleVertexLabeling_inl]
          decide⟩
      · exact ⟨Sum.inl 5, by
          dsimp only [g, eEquiv]
          rw [edgeVertexSum_unicyclicEdgeEquiv_inl, cnjCounterexampleVertexLabeling_inl,
            cnjCounterexampleVertexLabeling_inl]
          decide⟩
      · exact ⟨Sum.inr ⟨6, ⟨0, by rw [hk6]; decide⟩⟩, by
          dsimp only [g, eEquiv]
          rw [edgeVertexSum_unicyclicEdgeEquiv_inr, cnjCounterexampleVertexLabeling_inl,
            cnjCounterexampleVertexLabeling_inr rfl]
          rfl⟩
      · exact ⟨Sum.inl 2, by
          dsimp only [g, eEquiv]
          rw [edgeVertexSum_unicyclicEdgeEquiv_inl, cnjCounterexampleVertexLabeling_inl,
            cnjCounterexampleVertexLabeling_inl]
          decide⟩
      · exact ⟨Sum.inr ⟨6, ⟨1, by rw [hk6]; decide⟩⟩, by
          dsimp only [g, eEquiv]
          rw [edgeVertexSum_unicyclicEdgeEquiv_inr, cnjCounterexampleVertexLabeling_inl,
            cnjCounterexampleVertexLabeling_inr rfl]
          rfl⟩
      · exact ⟨Sum.inr ⟨6, ⟨2, by rw [hk6]; decide⟩⟩, by
          dsimp only [g, eEquiv]
          rw [edgeVertexSum_unicyclicEdgeEquiv_inr, cnjCounterexampleVertexLabeling_inl,
            cnjCounterexampleVertexLabeling_inr rfl]
          rfl⟩
      · exact ⟨Sum.inr ⟨6, ⟨3, by rw [hk6]; decide⟩⟩, by
          dsimp only [g, eEquiv]
          rw [edgeVertexSum_unicyclicEdgeEquiv_inr, cnjCounterexampleVertexLabeling_inl,
            cnjCounterexampleVertexLabeling_inr rfl]
          rfl⟩
      · exact ⟨Sum.inl 3, by
          dsimp only [g, eEquiv]
          rw [edgeVertexSum_unicyclicEdgeEquiv_inl, cnjCounterexampleVertexLabeling_inl,
            cnjCounterexampleVertexLabeling_inl]
          decide⟩
      · exact ⟨Sum.inl 4, by
          dsimp only [g, eEquiv]
          rw [edgeVertexSum_unicyclicEdgeEquiv_inl, cnjCounterexampleVertexLabeling_inl,
            cnjCounterexampleVertexLabeling_inl]
          decide⟩
  have hcomp :
      (fun e : (unicyclicPlusGraph 7 0 4).edgeSet ↦
        edgeVertexSum cnjCounterexampleVertexLabeling e.1) = g ∘ eEquiv.symm := by
    ext e; simp [g]
  rw [hcomp]
  exact hg_bij.comp eEquiv.symm.bijective.bijOn_univ

/-- `cnjCounterexampleLabeling` is a super edge-magic total labeling of `unicyclicPlusGraph 7 0 4`
with magic constant `26`. -/
theorem isSuperEdgeMagicTotalWith_cnjCounterexampleLabeling :
    (unicyclicPlusGraph 7 0 4).IsSuperEdgeMagicTotalWith cnjCounterexampleLabeling 26 := by
  have hfV := bijOn_cnjCounterexampleVertexLabeling
  rw [show (11 : ℕ) = 7 * (0 + 1) + 4 by norm_num,
    ← card_vertex_unicyclicPlusGraph (by decide) 0 4] at hfV
  have hbijE := bijOn_edgeVertexSum_cnjCounterexampleVertexLabeling
  rw [show (15 : ℕ) = 4 + 11 by norm_num,
    show (11 : ℕ) = 7 * (0 + 1) + 4 by norm_num,
    ← edgeSet_ncard_unicyclicPlusGraph (by decide) 0 4] at hbijE
  have hext := isSuperEdgeMagicTotalWith_superEdgeMagicExtend hfV hbijE
  have hc_eq :
      Nat.card (Fin 7 ⊕ Σ i : Fin 7, Fin (kPlus 7 0 4 i)) +
          (unicyclicPlusGraph 7 0 4).edgeSet.ncard + 4 = 26 := by
    rw [card_vertex_unicyclicPlusGraph (by decide) 0 4,
      edgeSet_ncard_unicyclicPlusGraph (by decide) 0 4]
  rwa [hc_eq] at hext

/-- Exact super edge-magic total strength `sm(G(7; 0, 0, 0, 0, 0, 0, 4)) = 26`. -/
theorem superEdgeMagicTotalStrength_unicyclicPlusGraph_seven_zero_four :
    (unicyclicPlusGraph 7 0 4).superEdgeMagicTotalStrength = 26 := by
  have hne := edgeSet_nonempty_unicyclicPendantGraph (by decide : 3 ≤ 7) (kPlus 7 0 4)
  refine le_antisymm
    (superEdgeMagicTotalStrength_le_of_isSuperEdgeMagicTotalWith hne
      isSuperEdgeMagicTotalWith_cnjCounterexampleLabeling) ?_
  rw [le_superEdgeMagicTotalStrength_iff]
  intro _ f c hf
  have hanti := antitone_kPlus_comp_swap (n := 7) (by decide) 0 4
  have hlb := le_magicConstant_of_isSuperEdgeMagicTotalWith_unicyclicPendantGraph
    (by decide : 3 ≤ 7) (kPlus 7 0 4) hanti hf
  have hsum_k_nat : ∑ i : Fin 7, kPlus 7 0 4 i = 4 := sum_kPlus_eq (by decide) 0 4
  have hsum_jk_nat :
      ∑ j : Fin 7, j.1 * kPlus 7 0 4 (Equiv.swap (0 : Fin 7) 6 j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    fin_cases j
    · simp
    all_goals
      rw [kPlus_apply_ne (by decide), mul_zero]
  have hsum_k : ∑ i : Fin 7, (kPlus 7 0 4 i : ℚ) = 4 := by exact_mod_cast hsum_k_nat
  have hsum_jk :
      ∑ j : Fin 7, (j.1 : ℚ) * (kPlus 7 0 4 (Equiv.swap (0 : Fin 7) 6 j) : ℚ) = 0 := by
    exact_mod_cast hsum_jk_nat
  push_cast at hlb
  rw [hsum_k, hsum_jk] at hlb
  have hc25 : (25 : ℚ) < (c : ℚ) := by linarith
  have hc_nat : 25 < c := by exact_mod_cast hc25
  exact_mod_cast (by omega : 26 ≤ c)

/-- Disproof of `UnicyclicSuperEdgeMagicConjecture`: `G(7; 0, 0, 0, 0, 0, 0, 4)` is a super
edge-magic total unicyclic graph on `n = 7` vertices and `q = 11` edges with
`sm = 26 ≠ 27 = 2 * q + (n + 3) / 2`. -/
theorem not_unicyclicSuperEdgeMagicConjecture : ¬ UnicyclicSuperEdgeMagicConjecture := by
  intro h
  have hsem := unicyclicPlusGraph_isSuperEdgeMagicTotal (by decide : 3 ≤ 7) ⟨3, rfl⟩ 0 4
  have hconj := h 7 (by decide) ⟨3, rfl⟩ (kPlus 7 0 4) hsem
  have hsum : ∑ i : Fin 7, kPlus 7 0 4 i = 4 := sum_kPlus_eq (by decide) 0 4
  rw [hsum] at hconj
  norm_num at hconj
  rw [superEdgeMagicTotalStrength_unicyclicPlusGraph_seven_zero_four] at hconj
  exact absurd hconj (by decide)

/-- Non-vacuity witness for the standing hypotheses of `UnicyclicSuperEdgeMagicConjecture`:
`G(7; 0, 0, 0, 0, 0, 0, 4) = unicyclicPlusGraph 7 0 4` is a unicyclic graph on an odd cycle of
length `7 ≥ 3` that is super edge-magic total. -/
theorem nonvacuity_unicyclicSuperEdgeMagicConjecture :
    ∃ (n : ℕ) (k : Fin n → ℕ),
      3 ≤ n ∧ Odd n ∧ (unicyclicPendantGraph n k).IsUnicyclic ∧
        (unicyclicPendantGraph n k).IsSuperEdgeMagicTotal :=
  ⟨7, kPlus 7 0 4, by decide, ⟨3, rfl⟩,
    isUnicyclic_unicyclicPendantGraph (by decide) (kPlus 7 0 4),
    unicyclicPlusGraph_isSuperEdgeMagicTotal (by decide) ⟨3, rfl⟩ 0 4⟩

end ConjectureCounterexample

end Papers.arxiv_2212_05329
