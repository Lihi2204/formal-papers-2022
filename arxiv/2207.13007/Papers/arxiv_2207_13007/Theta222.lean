module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Y. Chan, K. Morgan, J. Ugon, "Exact
   Counts of $C_{4}$s in Blow-Up Graphs", arXiv:2207.13007 (v1), https://arxiv.org/abs/2207.13007.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_13007.Basic
public import Papers.arxiv_2207_13007.LexProdCount
public import PaperLib.Combinatorics.SimpleGraph.TotalMutualVisibility.ThetaGraph
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Edge, Non-Edge, and $C_4$ Counts for $\Theta_{2,2,2}$ Blow-Ups (Theorem 2)

This module formalizes the structural invariants of the theta graph $\Theta_{2,2,2}$, its graph
isomorphism to the complete bipartite graph $K_{2,3}$, the exact edge and non-edge formulas for
its iterated nested blow-ups (Lemma 2), the exact induced $4$-cycle recurrence on
`nestedBlowup (thetaGraph ![2, 2, 2]) N`, and the exact closed-form solution for the number of
induced $4$-cycles in `nestedBlowup (thetaGraph ![2, 2, 2]) N` (Theorem 2).

## Main declarations

- `Papers.arxiv_2207_13007.thetaTwoTwoTwo`: the canonical theta graph
  `thetaGraph (![2, 2, 2] : Fin 3 → ℕ)`.
- `Papers.arxiv_2207_13007.isThetaParams_two_two_two`: admissibility of the arm-length tuple
  `![2, 2, 2]`.
- `Papers.arxiv_2207_13007.thetaTwoTwoTwoIsoCompleteBipartite`: graph isomorphism
  `thetaGraph (![2, 2, 2] : Fin 3 → ℕ) ≃g completeBipartiteGraph (Fin 2) (Fin 3)`.
- `Papers.arxiv_2207_13007.card_thetaTwoTwoTwoVert`,
  `Papers.arxiv_2207_13007.card_edgeFinset_thetaTwoTwoTwo`,
  `Papers.arxiv_2207_13007.nonEdgeCount_thetaTwoTwoTwo`,
  `Papers.arxiv_2207_13007.inducedCycleFourCount_thetaTwoTwoTwo`,
  `Papers.arxiv_2207_13007.inducedPathThreeCount_thetaTwoTwoTwo`: exact base invariants
  (`5`, `6`, `4`, `3`, `9`) of $\Theta_{2,2,2}$.
- `Papers.arxiv_2207_13007.card_edgeFinset_nestedBlowup_thetaTwoTwoTwo`,
  `Papers.arxiv_2207_13007.nonEdgeCount_nestedBlowup_thetaTwoTwoTwo_sum`,
  `Papers.arxiv_2207_13007.nonEdgeCount_nestedBlowup_thetaTwoTwoTwo`: exact edge and non-edge
  counts for the level-`N` nested blow-up of $\Theta_{2,2,2}$ (Lemma 2).
- `Papers.arxiv_2207_13007.thetaTwoTwoTwoCountFormula`,
  `Papers.arxiv_2207_13007.thetaTwoTwoTwoCountFormula_eq_sum`,
  `Papers.arxiv_2207_13007.one_thousand_two_hundred_forty_mul_thetaTwoTwoTwoCountFormula`,
  `Papers.arxiv_2207_13007.thetaTwoTwoTwoCountFormula_rat`: algebraic recurrence and closed forms.
- `Papers.arxiv_2207_13007.inducedCycleFourCount_nestedBlowup_thetaTwoTwoTwo_succ`,
  `Papers.arxiv_2207_13007.inducedCycleFourCount_nestedBlowup_thetaTwoTwoTwo_eq_formula`,
  `Papers.arxiv_2207_13007.theorem2_thetaTwoTwoTwo`,
  `Papers.arxiv_2207_13007.theorem2_thetaTwoTwoTwo_rat`: exact induced $4$-cycle recurrence and
  Theorem 2 closed-form counts for `nestedBlowup (thetaGraph ![2, 2, 2]) N`.
- `Papers.arxiv_2207_13007.theorem2_statement_typo_counterexample`: refutation at `N = 0` of
  the constant-term typographical discrepancy `-3877` versus `-7`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.13007v1`, Section 3.1,
lines 444–612):
- Figure `\label{fig:Theta}` (`main.tex:450-466`): `thetaTwoTwoTwo`,
  `isThetaParams_two_two_two`, and `thetaTwoTwoTwoIsoCompleteBipartite`.
- Lemma 2 (`\label{lemma2}`, `main.tex:468-491`):
  `card_edgeFinset_nestedBlowup_thetaTwoTwoTwo`,
  `nonEdgeCount_nestedBlowup_thetaTwoTwoTwo_sum`, and
  `nonEdgeCount_nestedBlowup_thetaTwoTwoTwo`.
- Theorem 2 (`main.tex:496-611`): `thetaTwoTwoTwoCountFormula`,
  `thetaTwoTwoTwoCountFormula_eq_sum` (`main.tex:562`),
  `thetaTwoTwoTwoSumQ_rat` (`main.tex:575`),
  `thetaTwoTwoTwoSumR_rat` (`main.tex:586`),
  `thetaTwoTwoTwoSumS_rat` (`main.tex:601`),
  `one_thousand_two_hundred_forty_mul_thetaTwoTwoTwoCountFormula` and
  `thetaTwoTwoTwoCountFormula_rat` (`main.tex:608`).

## Formalization Notes

- In `main.tex:497`, the displayed statement of Theorem 2 writes constant term `-3877`, whereas
  the derivation in the proof (`main.tex:606-608`) evaluates $-30 - 52 + 75 = -7$. At $N = 0$,
  the formula with `-3877` yields $-150 / 1240 \neq 3$; this discrepancy is formally witnessed by
  `theorem2_statement_typo_counterexample`, while the exact proof conclusion (`-7`) is established
  in `thetaTwoTwoTwoCountFormula_rat`.
-/

namespace Papers.arxiv_2207_13007

open SimpleGraph Finset PaperLib.SimpleGraph

public section

section BaseGraph

/-- The theta graph $\Theta_{2,2,2}$ consisting of two branch vertices joined by three internally
disjoint paths of length `2`. -/
abbrev thetaTwoTwoTwo :
    SimpleGraph (Fin 2 ⊕ Σ e : Fin 3, Fin ((![2, 2, 2] : Fin 3 → ℕ) e - 1)) :=
  thetaGraph (![2, 2, 2] : Fin 3 → ℕ)

/-- Definitional unfolding of `thetaTwoTwoTwo`. -/
lemma thetaTwoTwoTwo_def :
    thetaTwoTwoTwo = thetaGraph (![2, 2, 2] : Fin 3 → ℕ) := rfl

/-- The arm-length vector `![2, 2, 2]` satisfies `SimpleGraph.IsThetaParams`. -/
theorem isThetaParams_two_two_two : IsThetaParams (![2, 2, 2] : Fin 3 → ℕ) := by
  rw [isThetaParams_iff_of_two_le (by decide)]
  refine ⟨fun a b _ ↦ ?_, by decide, by decide⟩
  fin_cases a <;> fin_cases b <;> decide

private lemma k23_adj_iff_bool (u v : Fin 2 ⊕ Fin 3) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).Adj u v ↔
      ((u.isLeft && v.isRight) || (u.isRight && v.isLeft)) = true := by
  rcases u with _ | _ <;> rcases v with _ | _ <;> simp

/-- Graph isomorphism between $\Theta_{2,2,2}$ and the complete bipartite graph $K_{2,3}$,
sending branch vertices `Sum.inl b` to `Sum.inl b` and the unique internal vertex on arm `e` to
`Sum.inr e`. -/
def thetaTwoTwoTwoIsoCompleteBipartite :
    thetaGraph (![2, 2, 2] : Fin 3 → ℕ) ≃g completeBipartiteGraph (Fin 2) (Fin 3) where
  toFun := Sum.elim Sum.inl fun q ↦ Sum.inr q.1
  invFun := Sum.elim Sum.inl fun e ↦ Sum.inr ⟨e, ⟨0, by fin_cases e <;> decide⟩⟩
  left_inv x := by
    rcases x with b | ⟨e, i⟩
    · rfl
    · fin_cases e <;> fin_cases i <;> rfl
  right_inv y := by
    rcases y with b | e <;> rfl
  map_rel_iff' {x y} := by
    rw [k23_adj_iff_bool]
    rcases x with u | ⟨e₁, i₁⟩ <;> rcases y with v | ⟨e₂, i₂⟩
    · change (((Sum.inl u : Fin 2 ⊕ Fin 3).isLeft && (Sum.inl v : Fin 2 ⊕ Fin 3).isRight) ||
        ((Sum.inl u : Fin 2 ⊕ Fin 3).isRight && (Sum.inl v : Fin 2 ⊕ Fin 3).isLeft)) = true ↔ _
      fin_cases u <;> fin_cases v <;> decide
    · change (((Sum.inl u : Fin 2 ⊕ Fin 3).isLeft && (Sum.inr e₂ : Fin 2 ⊕ Fin 3).isRight) ||
        ((Sum.inl u : Fin 2 ⊕ Fin 3).isRight && (Sum.inr e₂ : Fin 2 ⊕ Fin 3).isLeft)) = true ↔ _
      fin_cases u <;> fin_cases e₂ <;> fin_cases i₂ <;> decide
    · change (((Sum.inr e₁ : Fin 2 ⊕ Fin 3).isLeft && (Sum.inl v : Fin 2 ⊕ Fin 3).isRight) ||
        ((Sum.inr e₁ : Fin 2 ⊕ Fin 3).isRight && (Sum.inl v : Fin 2 ⊕ Fin 3).isLeft)) = true ↔ _
      fin_cases e₁ <;> fin_cases i₁ <;> fin_cases v <;> decide
    · change (((Sum.inr e₁ : Fin 2 ⊕ Fin 3).isLeft && (Sum.inr e₂ : Fin 2 ⊕ Fin 3).isRight) ||
        ((Sum.inr e₁ : Fin 2 ⊕ Fin 3).isRight && (Sum.inr e₂ : Fin 2 ⊕ Fin 3).isLeft)) = true ↔ _
      fin_cases e₁ <;> fin_cases i₁ <;> fin_cases e₂ <;> fin_cases i₂ <;> decide

@[simp]
lemma thetaTwoTwoTwoIsoCompleteBipartite_inl (b : Fin 2) :
    thetaTwoTwoTwoIsoCompleteBipartite (Sum.inl b) = Sum.inl b := by
  rw [thetaTwoTwoTwoIsoCompleteBipartite]; rfl

@[simp]
lemma thetaTwoTwoTwoIsoCompleteBipartite_inr
    (q : Σ e : Fin 3, Fin ((![2, 2, 2] : Fin 3 → ℕ) e - 1)) :
    thetaTwoTwoTwoIsoCompleteBipartite (Sum.inr q) = Sum.inr q.1 := by
  rw [thetaTwoTwoTwoIsoCompleteBipartite]; rfl

/-- The vertex count of $\Theta_{2,2,2}$ is `5`. -/
theorem card_thetaTwoTwoTwoVert :
    Fintype.card (Fin 2 ⊕ Σ e : Fin 3, Fin ((![2, 2, 2] : Fin 3 → ℕ) e - 1)) = 5 := by
  rw [Fintype.card_congr thetaTwoTwoTwoIsoCompleteBipartite.toEquiv]
  decide

/-- The vertex count of the level-`N` nested blow-up of $\Theta_{2,2,2}$ is `5 ^ (N + 1)`. -/
theorem card_nestedBlowupVert_thetaTwoTwoTwo (N : ℕ) :
    Fintype.card
      (NestedBlowupVert (Fin 2 ⊕ Σ e : Fin 3, Fin ((![2, 2, 2] : Fin 3 → ℕ) e - 1)) N) =
      5 ^ (N + 1) := by
  rw [card_nestedBlowupVert, card_thetaTwoTwoTwoVert]

/-- The edge count of $\Theta_{2,2,2}$ is `6`. -/
theorem card_edgeFinset_thetaTwoTwoTwo :
    (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)).edgeFinset.card = 6 := by
  decide

/-- The non-edge count of $\Theta_{2,2,2}$ is `4`. -/
theorem nonEdgeCount_thetaTwoTwoTwo :
    nonEdgeCount (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) = 4 := by
  rw [nonEdgeCount_eq_choose_sub, card_thetaTwoTwoTwoVert, card_edgeFinset_thetaTwoTwoTwo]
  decide

private noncomputable def k23EraseInrIsoCycleFour (e : Fin 3) :
    cycleGraph 4 ≃g
      (completeBipartiteGraph (Fin 2) (Fin 3)).induce
        ((Finset.univ.erase (Sum.inr e : Fin 2 ⊕ Fin 3) : Finset (Fin 2 ⊕ Fin 3)) :
          Set (Fin 2 ⊕ Fin 3)) := by
  let c₁ : Fin 3 := match e with | 0 => 1 | 1 => 0 | 2 => 0
  let c₂ : Fin 3 := match e with | 0 => 2 | 1 => 2 | 2 => 1
  have hc₁ : (Sum.inr c₁ : Fin 2 ⊕ Fin 3) ∈ Finset.univ.erase (Sum.inr e) := by
    fin_cases e <;> decide
  have hc₂ : (Sum.inr c₂ : Fin 2 ⊕ Fin 3) ∈ Finset.univ.erase (Sum.inr e) := by
    fin_cases e <;> decide
  have hb₀ : (Sum.inl 0 : Fin 2 ⊕ Fin 3) ∈ Finset.univ.erase (Sum.inr e) := by
    fin_cases e <;> decide
  have hb₁ : (Sum.inl 1 : Fin 2 ⊕ Fin 3) ∈ Finset.univ.erase (Sum.inr e) := by
    fin_cases e <;> decide
  let f : Fin 4 →
      ((Finset.univ.erase (Sum.inr e : Fin 2 ⊕ Fin 3) : Finset (Fin 2 ⊕ Fin 3)) :
        Set (Fin 2 ⊕ Fin 3)) :=
    fun i ↦ match i with
      | 0 => ⟨Sum.inl 0, hb₀⟩
      | 1 => ⟨Sum.inr c₁, hc₁⟩
      | 2 => ⟨Sum.inl 1, hb₁⟩
      | 3 => ⟨Sum.inr c₂, hc₂⟩
  have hbij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩
    · intro a b hab
      have hv : (f a).1 = (f b).1 := congrArg Subtype.val hab
      dsimp only [f, c₁, c₂] at hv
      fin_cases e <;> fin_cases a <;> fin_cases b <;> first | rfl | nomatch hv
    · fin_cases e <;> decide
  exact
    { toEquiv := Equiv.ofBijective f hbij
      map_rel_iff' := fun {a b} ↦ by
        change (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (f a).1 (f b).1 ↔
          (cycleGraph 4).Adj a b
        rw [k23_adj_iff_bool]
        fin_cases e <;> fin_cases a <;> fin_cases b <;> dsimp only [f, c₁, c₂] <;> decide }

private lemma not_nonempty_cycleFour_iso_k23_erase_inl (b : Fin 2) :
    ¬ Nonempty
      (cycleGraph 4 ≃g
        (completeBipartiteGraph (Fin 2) (Fin 3)).induce
          ((Finset.univ.erase (Sum.inl b : Fin 2 ⊕ Fin 3) : Finset (Fin 2 ⊕ Fin 3)) :
            Set (Fin 2 ⊕ Fin 3))) := by
  rintro ⟨iso⟩
  let S : Finset (Fin 2 ⊕ Fin 3) := Finset.univ.erase (Sum.inl b)
  let r₀ : (S : Set (Fin 2 ⊕ Fin 3)) := ⟨Sum.inr 0, by fin_cases b <;> decide⟩
  let r₁ : (S : Set (Fin 2 ⊕ Fin 3)) := ⟨Sum.inr 1, by fin_cases b <;> decide⟩
  let r₂ : (S : Set (Fin 2 ⊕ Fin 3)) := ⟨Sum.inr 2, by fin_cases b <;> decide⟩
  let i₀ : Fin 4 := iso.symm r₀
  let i₁ : Fin 4 := iso.symm r₁
  let i₂ : Fin 4 := iso.symm r₂
  have h01 : i₀ ≠ i₁ := iso.symm.injective.ne fun h ↦ nomatch Subtype.ext_iff.mp h
  have h02 : i₀ ≠ i₂ := iso.symm.injective.ne fun h ↦ nomatch Subtype.ext_iff.mp h
  have h12 : i₁ ≠ i₂ := iso.symm.injective.ne fun h ↦ nomatch Subtype.ext_iff.mp h
  have hn01 : ¬ (cycleGraph 4).Adj i₀ i₁ := by
    intro ha
    have hadj : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (iso i₀).1 (iso i₁).1 :=
      iso.map_rel_iff'.mpr ha
    have heq0 : iso i₀ = r₀ := iso.apply_symm_apply r₀
    have heq1 : iso i₁ = r₁ := iso.apply_symm_apply r₁
    rw [heq0, heq1, k23_adj_iff_bool] at hadj
    dsimp only [r₀, r₁] at hadj
    exact absurd hadj (by decide)
  have hn02 : ¬ (cycleGraph 4).Adj i₀ i₂ := by
    intro ha
    have hadj : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (iso i₀).1 (iso i₂).1 :=
      iso.map_rel_iff'.mpr ha
    have heq0 : iso i₀ = r₀ := iso.apply_symm_apply r₀
    have heq2 : iso i₂ = r₂ := iso.apply_symm_apply r₂
    rw [heq0, heq2, k23_adj_iff_bool] at hadj
    dsimp only [r₀, r₂] at hadj
    exact absurd hadj (by decide)
  have hn12 : ¬ (cycleGraph 4).Adj i₁ i₂ := by
    intro ha
    have hadj : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (iso i₁).1 (iso i₂).1 :=
      iso.map_rel_iff'.mpr ha
    have heq1 : iso i₁ = r₁ := iso.apply_symm_apply r₁
    have heq2 : iso i₂ = r₂ := iso.apply_symm_apply r₂
    rw [heq1, heq2, k23_adj_iff_bool] at hadj
    dsimp only [r₁, r₂] at hadj
    exact absurd hadj (by decide)
  revert h01 h02 h12 hn01 hn02 hn12
  generalize i₀ = a₀, i₁ = a₁, i₂ = a₂
  fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;> decide

/-- The number of unlabeled induced $4$-cycles in $\Theta_{2,2,2}$ is `3`. -/
theorem inducedCycleFourCount_thetaTwoTwoTwo :
    inducedCycleFourCount (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) = 3 := by
  classical
  rw [inducedCycleFourCount_congr thetaTwoTwoTwoIsoCompleteBipartite, inducedCycleFourCount_def,
    inducedSubgraphCopyCount_eq_card_finset]
  have hfilter :
      (Finset.univ.filter fun S : Finset (Fin 2 ⊕ Fin 3) ↦
        Nonempty
          (cycleGraph 4 ≃g
            (completeBipartiteGraph (Fin 2) (Fin 3)).induce (S : Set (Fin 2 ⊕ Fin 3)))) =
      Finset.image (fun e : Fin 3 ↦ Finset.univ.erase (Sum.inr e : Fin 2 ⊕ Fin 3))
        Finset.univ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨iso⟩
      have hcard : S.card = 4 := by
        have hc := Fintype.card_congr iso.toEquiv
        simpa [Fintype.card_coe] using hc.symm
      have hcompl : (Sᶜ : Finset (Fin 2 ⊕ Fin 3)).card = 1 := by
        rw [Finset.card_compl, hcard]
        decide
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcompl
      have hS : S = Finset.univ.erase x := by
        ext y
        have hy : y ∈ Sᶜ ↔ y = x := by rw [hx, Finset.mem_singleton]
        rw [Finset.mem_compl] at hy
        simp [Finset.mem_erase, ← hy]
      subst hS
      rcases x with b | e
      · exact absurd ⟨iso⟩ (not_nonempty_cycleFour_iso_k23_erase_inl b)
      · exact ⟨e, rfl⟩
    · rintro ⟨e, rfl⟩
      exact ⟨k23EraseInrIsoCycleFour e⟩
  rw [hfilter, Finset.card_image_of_injective]
  · simp
  · intro e₁ e₂ h
    dsimp only at h
    have hmem : (Sum.inr e₁ : Fin 2 ⊕ Fin 3) ∉
        Finset.univ.erase (Sum.inr e₂ : Fin 2 ⊕ Fin 3) := by
      rw [← h]
      exact Finset.notMem_erase _ _
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not, Sum.inr.injEq] at hmem
    exact hmem

private lemma card_aut_pathGraph_three :
    Nat.card (pathGraph 3 ≃g pathGraph 3) = 2 := by
  have he : (pathGraph 3 ≃g pathGraph 3) ≃
      {σ : Equiv.Perm (Fin 3) //
        ∀ a b : Fin 3, (pathGraph 3).Adj (σ a) (σ b) ↔ (pathGraph 3).Adj a b} :=
    { toFun := fun e ↦ ⟨e.toEquiv, fun a b ↦ e.map_rel_iff'⟩
      invFun := fun σ ↦ ⟨σ.1, fun {a b} ↦ σ.2 a b⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr he, Nat.card_eq_fintype_card]
  decide

private lemma card_emb_pathGraph_three_k23 :
    Nat.card (pathGraph 3 ↪g completeBipartiteGraph (Fin 2) (Fin 3)) = 18 := by
  let adjB (u v : Fin 2 ⊕ Fin 3) : Bool :=
    (u.isLeft && v.isRight) || (u.isRight && v.isLeft)
  let P : (Fin 2 ⊕ Fin 3) × (Fin 2 ⊕ Fin 3) × (Fin 2 ⊕ Fin 3) → Prop :=
    fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      adjB t.1 t.2.1 = true ∧ adjB t.2.1 t.2.2 = true ∧ adjB t.1 t.2.2 = false
  have he : (pathGraph 3 ↪g completeBipartiteGraph (Fin 2) (Fin 3)) ≃ {t // P t} :=
    { toFun := fun f ↦
        ⟨(f 0, f 1, f 2), f.injective.ne (by decide), f.injective.ne (by decide),
          f.injective.ne (by decide),
          (k23_adj_iff_bool _ _).mp (f.map_rel_iff.mpr (by decide)),
          (k23_adj_iff_bool _ _).mp (f.map_rel_iff.mpr (by decide)),
          Bool.eq_false_iff.mpr fun h ↦
            absurd (f.map_rel_iff.mp ((k23_adj_iff_bool _ _).mpr h)) (by decide)⟩
      invFun := fun ⟨⟨v₀, v₁, v₂⟩, h01, h02, h12, ha01, ha12, hna02⟩ ↦
        let ha01' : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj v₀ v₁ :=
          (k23_adj_iff_bool _ _).mpr ha01
        let ha12' : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj v₁ v₂ :=
          (k23_adj_iff_bool _ _).mpr ha12
        let hna02' : ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).Adj v₀ v₂ :=
          fun h ↦ by
            have hb : adjB v₀ v₂ = true := (k23_adj_iff_bool _ _).mp h
            have hnb : adjB v₀ v₂ = false := hna02
            rw [hb] at hnb
            cases hnb
        { toFun := fun i ↦ match i with | 0 => v₀ | 1 => v₁ | 2 => v₂
          inj' := fun a b hab ↦ by
            fin_cases a <;> fin_cases b <;> simp_all [Ne.symm]
          map_rel_iff' := fun {a b} ↦ by
            fin_cases a <;> fin_cases b
            · exact iff_of_false ((completeBipartiteGraph (Fin 2) (Fin 3)).loopless.irrefl _)
                ((pathGraph 3).loopless.irrefl _)
            · exact iff_of_true ha01' (by decide)
            · exact iff_of_false hna02' (by decide)
            · exact iff_of_true ha01'.symm (by decide)
            · exact iff_of_false ((completeBipartiteGraph (Fin 2) (Fin 3)).loopless.irrefl _)
                ((pathGraph 3).loopless.irrefl _)
            · exact iff_of_true ha12' (by decide)
            · exact iff_of_false (fun h ↦ hna02' h.symm) (by decide)
            · exact iff_of_true ha12'.symm (by decide)
            · exact iff_of_false ((completeBipartiteGraph (Fin 2) (Fin 3)).loopless.irrefl _)
                ((pathGraph 3).loopless.irrefl _) }
      left_inv := fun f ↦ by
        ext i
        fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
  rw [Nat.card_congr he, Nat.card_eq_fintype_card]
  decide

/-- The number of unlabeled induced $3$-paths in $\Theta_{2,2,2}$ is `9`. -/
theorem inducedPathThreeCount_thetaTwoTwoTwo :
    inducedPathThreeCount (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) = 9 := by
  rw [inducedPathThreeCount_congr thetaTwoTwoTwoIsoCompleteBipartite, inducedPathThreeCount_def]
  have hmul :=
    inducedSubgraphCopyCount_mul_card_aut (completeBipartiteGraph (Fin 2) (Fin 3)) (pathGraph 3)
  rw [card_aut_pathGraph_three, card_emb_pathGraph_three_k23] at hmul
  omega

end BaseGraph

section NestedBlowupNonEdges

private lemma four_mul_sum_pow_five (k : ℕ) :
    4 * ∑ i ∈ Finset.range k, 5 ^ i = 5 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 1 ≤ 5 ^ k := Nat.one_le_pow k 5 (by decide)
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    omega

/-- Exact edge count of the level-`N` nested blow-up of $\Theta_{2,2,2}$:
`6 * 5 ^ N * ∑ i ∈ Finset.range (N + 1), 5 ^ i`. -/
theorem card_edgeFinset_nestedBlowup_thetaTwoTwoTwo (N : ℕ) :
    (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) N).edgeFinset.card =
      6 * 5 ^ N * ∑ i ∈ Finset.range (N + 1), 5 ^ i := by
  induction N with
  | zero =>
    change (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)).edgeFinset.card = _
    simp [card_edgeFinset_thetaTwoTwoTwo]
  | succ N ih =>
    change ((thetaGraph (![2, 2, 2] : Fin 3 → ℕ)).lexProd
      (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) N)).edgeFinset.card = _
    rw [card_edgeFinset_lexProd, card_nestedBlowupVert_thetaTwoTwoTwo, card_thetaTwoTwoTwoVert,
      card_edgeFinset_thetaTwoTwoTwo, ih, Finset.sum_range_succ (n := N + 1)]
    ring

/-- Finite-series form of the non-edge count of the level-`N` nested blow-up of $\Theta_{2,2,2}$:
`4 * 5 ^ N * ∑ i ∈ Finset.range (N + 1), 5 ^ i`. -/
theorem nonEdgeCount_nestedBlowup_thetaTwoTwoTwo_sum (N : ℕ) :
    nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) N) =
      4 * 5 ^ N * ∑ i ∈ Finset.range (N + 1), 5 ^ i := by
  induction N with
  | zero =>
    change nonEdgeCount (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) = _
    simp [nonEdgeCount_thetaTwoTwoTwo]
  | succ N _ =>
    rw [nonEdgeCount_eq_choose_sub, card_nestedBlowupVert_thetaTwoTwoTwo,
      card_edgeFinset_nestedBlowup_thetaTwoTwoTwo, Nat.choose_two_right]
    set S := ∑ i ∈ Finset.range (N + 2), 5 ^ i
    have h4S : 4 * S = 5 ^ (N + 2) - 1 := four_mul_sum_pow_five (N + 2)
    have hpow : 5 ^ (N + 2) = 5 * 5 ^ (N + 1) := by ring
    have hchoose : 5 ^ (N + 2) * (5 ^ (N + 2) - 1) / 2 = 10 * 5 ^ (N + 1) * S := by
      rw [← h4S, hpow]
      have hmul : 5 * 5 ^ (N + 1) * (4 * S) = (10 * 5 ^ (N + 1) * S) * 2 := by ring
      rw [hmul, Nat.mul_div_cancel _ (by decide)]
    rw [hchoose]
    calc 10 * 5 ^ (N + 1) * S - 6 * 5 ^ (N + 1) * S
        = 10 * (5 ^ (N + 1) * S) - 6 * (5 ^ (N + 1) * S) := by ring_nf
      _ = (10 - 6) * (5 ^ (N + 1) * S) := (Nat.sub_mul 10 6 (5 ^ (N + 1) * S)).symm
      _ = 4 * 5 ^ (N + 1) * S := by ring

/-- Closed-form non-edge count of the level-`N` nested blow-up of $\Theta_{2,2,2}$:
`5 ^ N * (5 ^ (N + 1) - 1)`. -/
theorem nonEdgeCount_nestedBlowup_thetaTwoTwoTwo (N : ℕ) :
    nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) N) =
      5 ^ N * (5 ^ (N + 1) - 1) := by
  rw [nonEdgeCount_nestedBlowup_thetaTwoTwoTwo_sum, mul_comm 4 (5 ^ N), mul_assoc,
    four_mul_sum_pow_five]

end NestedBlowupNonEdges

section CountRecurrenceAndClosedForm

/-- Algebraic recurrence sequence $T_N$ for the number of unlabeled induced $4$-cycles in the
level-`N` nested blow-up of $\Theta_{2,2,2}$, with base value `3` and step combining internal
blob copies, four-blob $4$-cycles, adjacent-blob non-edge pairs, and induced-$P_3$ triples. -/
noncomputable def thetaTwoTwoTwoCountFormula : ℕ → ℕ
  | 0 => 3
  | N + 1 =>
    5 * thetaTwoTwoTwoCountFormula N +
      3 * (5 ^ (N + 1)) ^ 4 +
      6 * nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) N) ^ 2 +
      9 * nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) N) *
        (5 ^ (N + 1)) ^ 2

@[simp]
theorem thetaTwoTwoTwoCountFormula_zero : thetaTwoTwoTwoCountFormula 0 = 3 := by
  rw [thetaTwoTwoTwoCountFormula]

@[simp]
theorem thetaTwoTwoTwoCountFormula_succ (N : ℕ) :
    thetaTwoTwoTwoCountFormula (N + 1) =
      5 * thetaTwoTwoTwoCountFormula N +
        3 * (5 ^ (N + 1)) ^ 4 +
        6 * nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) N) ^ 2 +
        9 * nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) N) *
          (5 ^ (N + 1)) ^ 2 := by
  rw [thetaTwoTwoTwoCountFormula]

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.Icc 1 N, f i = ∑ j ∈ Finset.range N, f (j + 1) := by
  refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact congrArg f (by omega)

private lemma sum_Icc_one_eq_sum_range_rev {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.Icc 1 N, f i = ∑ j ∈ Finset.range N, f (N - j) := by
  refine Finset.sum_bij (fun i _ ↦ N - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨N - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact congrArg f (by omega)

/-- Expansion of `thetaTwoTwoTwoCountFormula N` as the sum of the three finite series
$Q_N + R_N + S_N$. -/
theorem thetaTwoTwoTwoCountFormula_eq_sum (N : ℕ) :
    thetaTwoTwoTwoCountFormula N =
      3 * 5 ^ N * (∑ i ∈ Finset.range (N + 1), 5 ^ (3 * i)) +
        6 * (∑ i ∈ Finset.Icc 1 N,
          5 ^ (i - 1) *
            nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) (N - i)) ^ 2) +
        9 * (∑ i ∈ Finset.Icc 1 N,
          5 ^ (N + i) *
            nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) (i - 1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [thetaTwoTwoTwoCountFormula_succ, ih]
    have hQ :
        3 * 5 ^ (N + 1) * (∑ i ∈ Finset.range (N + 2), 5 ^ (3 * i)) =
          5 * (3 * 5 ^ N * (∑ i ∈ Finset.range (N + 1), 5 ^ (3 * i))) +
            3 * (5 ^ (N + 1)) ^ 4 := by
      rw [Finset.sum_range_succ]
      ring
    have hR :
        6 * (∑ i ∈ Finset.Icc 1 (N + 1),
          5 ^ (i - 1) *
            nonEdgeCount
              (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) (N + 1 - i)) ^ 2) =
        5 * (6 * (∑ i ∈ Finset.Icc 1 N,
          5 ^ (i - 1) *
            nonEdgeCount
              (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) (N - i)) ^ 2)) +
          6 * nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) N) ^ 2 := by
      rw [sum_Icc_one_eq_sum_range_rev (N + 1), sum_Icc_one_eq_sum_range_rev N,
        Finset.sum_range_succ]
      have hcongr :
          ∑ j ∈ Finset.range N,
              5 ^ (N + 1 - j - 1) *
                nonEdgeCount
                  (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) (N + 1 - (N + 1 - j))) ^
                  2 =
            5 * ∑ j ∈ Finset.range N,
              5 ^ (N - j - 1) *
                nonEdgeCount
                  (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) (N - (N - j))) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have h1 : N + 1 - j - 1 = (N - j - 1) + 1 := by omega
        have h2 : N + 1 - (N + 1 - j) = j := by omega
        have h3 : N - (N - j) = j := by omega
        rw [h1, h2, h3]
        ring
      have hlast : N + 1 - (N + 1 - N) = N := by omega
      have hzero : N + 1 - N - 1 = 0 := by omega
      rw [hcongr, hlast, hzero]
      ring
    have hS :
        9 * (∑ i ∈ Finset.Icc 1 (N + 1),
          5 ^ (N + 1 + i) *
            nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) (i - 1))) =
        5 * (9 * (∑ i ∈ Finset.Icc 1 N,
          5 ^ (N + i) *
            nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) (i - 1)))) +
          9 * nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) N) *
            (5 ^ (N + 1)) ^ 2 := by
      rw [sum_Icc_one_eq_sum_range (N + 1), sum_Icc_one_eq_sum_range N, Finset.sum_range_succ]
      have hcongr :
          ∑ j ∈ Finset.range N,
              5 ^ (N + 1 + (j + 1)) *
                nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) (j + 1 - 1)) =
            5 * ∑ j ∈ Finset.range N,
              5 ^ (N + (j + 1)) *
                nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) (j + 1 - 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hlast :
          nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) (N + 1 - 1)) =
            nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) N) := rfl
      rw [hcongr, hlast]
      ring
    rw [hQ, hR, hS]
    ring

private lemma geom_sum_rat {r : ℚ} (hr : r ≠ 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, r ^ i) = (r ^ n - 1) / (r - 1) := by
  have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    field_simp [hsub]
    ring

private lemma nonEdgeCount_nestedBlowup_thetaTwoTwoTwo_rat (k : ℕ) :
    (nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) k) : ℚ) =
      (5 : ℚ) ^ k * (5 * (5 : ℚ) ^ k - 1) := by
  rw [nonEdgeCount_nestedBlowup_thetaTwoTwoTwo]
  have hpos : 1 ≤ 5 ^ (k + 1) := Nat.one_le_pow (k + 1) 5 (by decide)
  rw [Nat.cast_mul, Nat.cast_sub hpos]
  push_cast
  ring

/-- Rational closed form for the first geometric series term $Q_N$ in the expansion of
`thetaTwoTwoTwoCountFormula N`. -/
theorem thetaTwoTwoTwoSumQ_rat (N : ℕ) :
    ((3 * 5 ^ N * (∑ i ∈ Finset.range (N + 1), 5 ^ (3 * i)) : ℕ) : ℚ) =
      3 * (5 : ℚ) ^ N / 124 * (125 * (5 : ℚ) ^ (3 * N) - 1) := by
  push_cast
  have hpow : ∑ i ∈ Finset.range (N + 1), (5 : ℚ) ^ (3 * i) =
      ∑ i ∈ Finset.range (N + 1), (125 : ℚ) ^ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_mul]
    norm_num
  have h125 : (125 : ℚ) ^ (N + 1) = 125 * (5 : ℚ) ^ (3 * N) := by
    rw [pow_succ', pow_mul]
    norm_num
  rw [hpow, geom_sum_rat (by norm_num) (N + 1), h125]
  ring

/-- Rational closed form for the second series term $R_N$ in the expansion of
`thetaTwoTwoTwoCountFormula N`. -/
theorem thetaTwoTwoTwoSumR_rat (N : ℕ) :
    ((6 * (∑ i ∈ Finset.Icc 1 N,
        5 ^ (i - 1) *
          nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) (N - i)) ^ 2) :
        ℕ) : ℚ) =
      (5 : ℚ) ^ N / 620 *
        (150 * (5 : ℚ) ^ (3 * N) - 310 * (5 : ℚ) ^ (2 * N) + 186 * (5 : ℚ) ^ N - 26) := by
  rw [sum_Icc_one_eq_sum_range_rev]
  push_cast
  have hterm :
      ∑ j ∈ Finset.range N,
          (5 : ℚ) ^ (N - j - 1) *
            (nonEdgeCount
              (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) (N - (N - j))) : ℚ) ^ 2 =
        (5 : ℚ) ^ N *
          (5 * (∑ j ∈ Finset.range N, (125 : ℚ) ^ j) -
            2 * (∑ j ∈ Finset.range N, (25 : ℚ) ^ j) +
            (1 / 5 : ℚ) * (∑ j ∈ Finset.range N, (5 : ℚ) ^ j)) := by
    have heach :
        ∀ j ∈ Finset.range N,
          (5 : ℚ) ^ (N - j - 1) *
              (nonEdgeCount
                (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) (N - (N - j))) : ℚ) ^ 2 =
            (5 : ℚ) ^ N *
              (5 * (125 : ℚ) ^ j - 2 * (25 : ℚ) ^ j + (1 / 5 : ℚ) * (5 : ℚ) ^ j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hjN : N - (N - j) = j := by omega
      rw [hjN, nonEdgeCount_nestedBlowup_thetaTwoTwoTwo_rat]
      have hexp : (5 : ℚ) ^ N = 5 * (5 : ℚ) ^ (N - j - 1) * (5 : ℚ) ^ j := by
        have hN : N = 1 + (N - j - 1) + j := by omega
        conv_lhs => rw [hN]
        rw [pow_add, pow_add, pow_one]
      have h125 : (125 : ℚ) ^ j = ((5 : ℚ) ^ j) ^ 3 := by
        rw [← pow_mul, mul_comm]
        norm_num [pow_mul]
      have h25 : (25 : ℚ) ^ j = ((5 : ℚ) ^ j) ^ 2 := by
        rw [← pow_mul, mul_comm]
        norm_num [pow_mul]
      rw [hexp, h125, h25]
      ring
    rw [Finset.sum_congr rfl heach, ← Finset.mul_sum]
    congr 1
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have h125 : (125 : ℚ) ^ N = (5 : ℚ) ^ (3 * N) := by rw [pow_mul]; norm_num
  have h25 : (25 : ℚ) ^ N = (5 : ℚ) ^ (2 * N) := by rw [pow_mul]; norm_num
  rw [hterm, geom_sum_rat (by norm_num) N, geom_sum_rat (by norm_num) N,
    geom_sum_rat (by norm_num) N, h125, h25]
  ring

/-- Rational closed form for the third series term $S_N$ in the expansion of
`thetaTwoTwoTwoCountFormula N`. -/
theorem thetaTwoTwoTwoSumS_rat (N : ℕ) :
    ((9 * (∑ i ∈ Finset.Icc 1 N,
        5 ^ (N + i) *
          nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) (i - 1))) :
        ℕ) : ℚ) =
      3 * (5 : ℚ) ^ N / 1240 * (750 * (5 : ℚ) ^ (3 * N) - 775 * (5 : ℚ) ^ (2 * N) + 25) := by
  rw [sum_Icc_one_eq_sum_range]
  push_cast
  have hterm :
      ∑ j ∈ Finset.range N,
          (5 : ℚ) ^ (N + (j + 1)) *
            (nonEdgeCount
              (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) (j + 1 - 1)) : ℚ) =
        (5 : ℚ) ^ N *
          (25 * (∑ j ∈ Finset.range N, (125 : ℚ) ^ j) -
            5 * (∑ j ∈ Finset.range N, (25 : ℚ) ^ j)) := by
    have heach :
        ∀ j ∈ Finset.range N,
          (5 : ℚ) ^ (N + (j + 1)) *
              (nonEdgeCount
                (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) (j + 1 - 1)) : ℚ) =
            (5 : ℚ) ^ N * (25 * (125 : ℚ) ^ j - 5 * (25 : ℚ) ^ j) := by
      intro j _
      have hj :
          nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) (j + 1 - 1)) =
            nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) j) := rfl
      rw [hj, nonEdgeCount_nestedBlowup_thetaTwoTwoTwo_rat]
      have h125 : (125 : ℚ) ^ j = ((5 : ℚ) ^ j) ^ 3 := by
        rw [← pow_mul, mul_comm]
        norm_num [pow_mul]
      have h25 : (25 : ℚ) ^ j = ((5 : ℚ) ^ j) ^ 2 := by
        rw [← pow_mul, mul_comm]
        norm_num [pow_mul]
      rw [pow_add, pow_add, pow_one, h125, h25]
      ring
    rw [Finset.sum_congr rfl heach, ← Finset.mul_sum]
    congr 1
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have h125 : (125 : ℚ) ^ N = (5 : ℚ) ^ (3 * N) := by rw [pow_mul]; norm_num
  have h25 : (25 : ℚ) ^ N = (5 : ℚ) ^ (2 * N) := by rw [pow_mul]; norm_num
  rw [hterm, geom_sum_rat (by norm_num) N, geom_sum_rat (by norm_num) N, h125, h25]
  ring

/-- Rational closed-form formula for `thetaTwoTwoTwoCountFormula N`:
`5 ^ N / 1240 * (6300 * 5 ^ (3 * N) - 2945 * 5 ^ (2 * N) + 372 * 5 ^ N - 7)`. -/
theorem thetaTwoTwoTwoCountFormula_rat (N : ℕ) :
    (thetaTwoTwoTwoCountFormula N : ℚ) =
      (5 : ℚ) ^ N / 1240 *
        (6300 * (5 : ℚ) ^ (3 * N) - 2945 * (5 : ℚ) ^ (2 * N) + 372 * (5 : ℚ) ^ N - 7) := by
  rw [thetaTwoTwoTwoCountFormula_eq_sum, Nat.cast_add, Nat.cast_add, thetaTwoTwoTwoSumQ_rat,
    thetaTwoTwoTwoSumR_rat, thetaTwoTwoTwoSumS_rat]
  ring

/-- Cleared-denominator closed-form formula for `thetaTwoTwoTwoCountFormula N` in `ℕ`, equating
`1240 * thetaTwoTwoTwoCountFormula N` with
`5 ^ N * (6300 * 5 ^ (3 * N) - 2945 * 5 ^ (2 * N) + 372 * 5 ^ N - 7)`. -/
theorem one_thousand_two_hundred_forty_mul_thetaTwoTwoTwoCountFormula (N : ℕ) :
    1240 * thetaTwoTwoTwoCountFormula N =
      5 ^ N * (6300 * 5 ^ (3 * N) - 2945 * 5 ^ (2 * N) + 372 * 5 ^ N - 7) := by
  have hle1 : 2945 * 5 ^ (2 * N) ≤ 6300 * 5 ^ (3 * N) := by
    have hpow : 5 ^ (2 * N) ≤ 5 ^ (3 * N) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hle2 : 7 ≤ 6300 * 5 ^ (3 * N) - 2945 * 5 ^ (2 * N) + 372 * 5 ^ N := by
    have hpow : 1 ≤ 5 ^ N := Nat.one_le_pow N 5 (by decide)
    omega
  refine Nat.cast_injective (R := ℚ) ?_
  rw [Nat.cast_mul, thetaTwoTwoTwoCountFormula_rat, Nat.cast_mul, Nat.cast_sub hle2,
    Nat.cast_add, Nat.cast_sub hle1]
  push_cast
  ring

/-- Exact recurrence for the number of induced $4$-cycles in the nested blow-up of $\Theta_{2,2,2}$:
$T_{N+1} = 5 T_N + 3 (5^{N+1})^4 + 6 (m_N^c)^2 + 9 m_N^c (5^{N+1})^2$. -/
theorem inducedCycleFourCount_nestedBlowup_thetaTwoTwoTwo_succ (N : ℕ) :
    inducedCycleFourCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) (N + 1)) =
      5 * inducedCycleFourCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) N) +
      3 * (5 ^ (N + 1)) ^ 4 +
      6 * nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) N) ^ 2 +
      9 * nonEdgeCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) N) *
        (5 ^ (N + 1)) ^ 2 := by
  change inducedCycleFourCount
    ((thetaGraph (![2, 2, 2] : Fin 3 → ℕ)).lexProd
      (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) N)) = _
  rw [inducedCycleFourCount_lexProd, card_nestedBlowupVert_thetaTwoTwoTwo,
    card_thetaTwoTwoTwoVert, inducedCycleFourCount_thetaTwoTwoTwo,
    inducedPathThreeCount_thetaTwoTwoTwo, card_edgeFinset_thetaTwoTwoTwo]
  ring

/-- The number of induced $4$-cycles in `nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) N`
equals `thetaTwoTwoTwoCountFormula N` for every `N : ℕ`. -/
theorem inducedCycleFourCount_nestedBlowup_thetaTwoTwoTwo_eq_formula :
    ∀ N : ℕ,
      inducedCycleFourCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) N) =
        thetaTwoTwoTwoCountFormula N
  | 0 => by
    change inducedCycleFourCount (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) =
      thetaTwoTwoTwoCountFormula 0
    rw [inducedCycleFourCount_thetaTwoTwoTwo, thetaTwoTwoTwoCountFormula_zero]
  | N + 1 => by
    rw [inducedCycleFourCount_nestedBlowup_thetaTwoTwoTwo_succ,
      inducedCycleFourCount_nestedBlowup_thetaTwoTwoTwo_eq_formula N,
      thetaTwoTwoTwoCountFormula_succ]

/-- Cleared-denominator natural-number closed form for the level-`N` nested blow-up
`nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) N`:
$1240 T_N = 5^N (6300 \cdot 5^{3N} - 2945 \cdot 5^{2N} + 372 \cdot 5^N - 7)$. -/
theorem theorem2_thetaTwoTwoTwo (N : ℕ) :
    1240 * inducedCycleFourCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) N) =
      5 ^ N * (6300 * 5 ^ (3 * N) - 2945 * 5 ^ (2 * N) + 372 * 5 ^ N - 7) := by
  rw [inducedCycleFourCount_nestedBlowup_thetaTwoTwoTwo_eq_formula,
    one_thousand_two_hundred_forty_mul_thetaTwoTwoTwoCountFormula]

/-- Exact rational closed form for the level-`N` nested blow-up
`nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) N`, giving precisely
$T_N = \frac{5^N}{1240}(6300 \cdot 5^{3N} - 2945 \cdot 5^{2N} + 372 \cdot 5^N - 7)$
induced subgraphs isomorphic to $C_4$. -/
theorem theorem2_thetaTwoTwoTwo_rat (N : ℕ) :
    (inducedCycleFourCount (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) N) : ℚ) =
      (5 : ℚ) ^ N / 1240 *
        (6300 * (5 : ℚ) ^ (3 * N) - 2945 * (5 : ℚ) ^ (2 * N) + 372 * (5 : ℚ) ^ N - 7) := by
  rw [inducedCycleFourCount_nestedBlowup_thetaTwoTwoTwo_eq_formula, thetaTwoTwoTwoCountFormula_rat]

/-- Refutation at `N = 0` of the typographical constant term `-3877` (in place of `-7`):
evaluating the expression with `-3877` at `N = 0` gives `-150 / 1240`, whereas the level-`0`
nested blow-up of $\Theta_{2,2,2}$ has `3` induced $4$-cycles. -/
theorem theorem2_statement_typo_counterexample :
    (5 : ℚ) ^ (0 : ℕ) / 1240 *
        (6300 * (5 : ℚ) ^ (3 * 0) - 2945 * (5 : ℚ) ^ (2 * 0) + 372 * (5 : ℚ) ^ (0 : ℕ) -
          3877) ≠
      (inducedCycleFourCount
        (nestedBlowup (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) 0) : ℚ) := by
  change _ ≠ (inducedCycleFourCount (thetaGraph (![2, 2, 2] : Fin 3 → ℕ)) : ℚ)
  rw [inducedCycleFourCount_thetaTwoTwoTwo]
  norm_num

end CountRecurrenceAndClosedForm

end

end Papers.arxiv_2207_13007
