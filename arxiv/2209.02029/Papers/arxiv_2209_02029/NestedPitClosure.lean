module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo A. Carrasco, Diego Fuentes, Eduardo
   Moreno, "Approximation algorithm for resource-constrained project scheduling problems with
   net present value objective", arXiv:2209.02029, https://arxiv.org/abs/2209.02029. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.ParametricCut
public import Papers.arxiv_2209_02029.ProblemFormulation

/-!
# Nested-Pit Maximum Closures and `Fin 4` Diamond DAG Witnesses

Formalization of the Section 5.3 nested-pit maximum-closure heuristic and `Fin 4` diamond-DAG
structural benchmarks for Carrasco, Fuentes, and Moreno
(`main_arXiv.tex`, `arXiv:2209.02029`, Section 5.3, line 450):

1. **Nested-pit max-closure monotonicity (Section 5.3)**: `nestedPitWeight`, monotonicity in
   the scaling parameter `α`, cross-parameter closure uncrossing (`nestedPit_inter_union_optimal`),
   existence of nested optimal closures `U₁ ⊆ U₂` (`exists_nested_optimal_closures`), and
   monotonicity of job count, total processing time, and total resource demand as `α` decreases.
2. **Non-degenerate `Fin 4` diamond DAG (`3 → {1, 2} → 0`)**: explicit verification of
   transitive closure/reduction, longest path $\Delta_{3,0} = 8$, priority Kahn sorting
   (`kahnPrioritySort_diamondDag_eq`), and nested optimal closures `∅ ⊂ {0, 1} ⊂ {0, 1, 2, 3}`.

## Main declarations

- `Papers.arxiv_2209_02029.nestedPitWeight`,
  `Papers.arxiv_2209_02029.nestedPitWeight_le_of_le`,
  `Papers.arxiv_2209_02029.isClosedSet_adjHom_iff`,
  `Papers.arxiv_2209_02029.nestedPit_inter_union_optimal`,
  `Papers.arxiv_2209_02029.exists_nested_optimal_closures`,
  `Papers.arxiv_2209_02029.nestedPit_closure_size_and_demand_mono`.
- `Papers.arxiv_2209_02029.diamondDag`, `Papers.arxiv_2209_02029.diamondDag_isAcyclic`,
  `Papers.arxiv_2209_02029.transClosure_diamondDag`,
  `Papers.arxiv_2209_02029.transReduction_diamondDag`,
  `Papers.arxiv_2209_02029.transReduction_transClosure_diamondDag`,
  `Papers.arxiv_2209_02029.diamondProc`,
  `Papers.arxiv_2209_02029.longestPathDuration_diamondDag_three_zero`,
  `Papers.arxiv_2209_02029.diamondProfit`, `Papers.arxiv_2209_02029.diamondInterval`,
  `Papers.arxiv_2209_02029.kahnPrioritySort_diamondDag_eq`,
  `Papers.arxiv_2209_02029.diamondDag_nestedPit_chain`.

## Source correspondence

- `main_arXiv.tex` (`arXiv:2209.02029`), Section 5.3 (line 450).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_02029

open Relation

/-! ### 1. Nested-Pit Max-Closure Monotonicity (Section 5.3, line 450) -/

section NestedPit
variable {J : Type*}

/-- Nested-pit scaled vertex weight from Section 5.3: nonpositive profits remain unscaled (`f j`),
while strictly positive profits are scaled by `α` (`α * f j`). -/
noncomputable def nestedPitWeight (f : J → ℝ) (α : ℝ) (j : J) : ℝ :=
  if f j ≤ 0 then f j else α * f j

/-- Definitional unfolding of `nestedPitWeight`. -/
lemma nestedPitWeight_def (f : J → ℝ) (α : ℝ) (j : J) :
    nestedPitWeight f α j = if f j ≤ 0 then f j else α * f j := rfl

/-- When `f j ≤ 0`, `nestedPitWeight f α j = f j`. -/
@[simp] theorem nestedPitWeight_of_nonpos (f : J → ℝ) (α : ℝ) {j : J} (hf : f j ≤ 0) :
    nestedPitWeight f α j = f j := by
  rw [nestedPitWeight_def, ite_eq_left_iff]
  exact fun h ↦ absurd hf h

/-- When `0 < f j`, `nestedPitWeight f α j = α * f j`. -/
@[simp] theorem nestedPitWeight_of_pos (f : J → ℝ) (α : ℝ) {j : J} (hf : 0 < f j) :
    nestedPitWeight f α j = α * f j := by
  rw [nestedPitWeight_def, ite_eq_right_iff]
  exact fun h ↦ absurd h (not_le_of_gt hf)

/-- At `α = 1`, `nestedPitWeight f 1` coincides with `f`. -/
@[simp] theorem nestedPitWeight_one (f : J → ℝ) (j : J) :
    nestedPitWeight f 1 j = f j := by
  rw [nestedPitWeight_def]
  split_ifs <;> simp

/-- Pointwise monotonicity of `nestedPitWeight` in the scaling parameter `α`: if `α₁ ≤ α₂`, then
`nestedPitWeight f α₁ j ≤ nestedPitWeight f α₂ j` for every `j`. -/
theorem nestedPitWeight_le_of_le (f : J → ℝ) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (j : J) :
    nestedPitWeight f α₁ j ≤ nestedPitWeight f α₂ j := by
  rw [nestedPitWeight_def, nestedPitWeight_def]
  split_ifs with hf
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_right hα (le_of_not_ge hf)

/-- A subset `U : Finset J` is `D.AdjHom`-closed iff whenever `j ∈ U` and `D.Adj j k` (`k ∈ P_j`),
we also have `k ∈ U`. -/
theorem isClosedSet_adjHom_iff {D : Digraph J} {U : Finset J} :
    TauCeti.IsClosedSet D.AdjHom U ↔ ∀ ⦃j k : J⦄, D.Adj j k → j ∈ U → k ∈ U := by
  simp only [TauCeti.isClosedSet_iff, Digraph.nonempty_adjHom_iff]

private lemma closureWeight_add_le_union_add_inter [DecidableEq J] {w₁ w₂ : J → ℝ}
    (hw : ∀ j : J, w₁ j ≤ w₂ j) (U₁ U₂ : Finset J) :
    TauCeti.closureWeight w₁ U₁ + TauCeti.closureWeight w₂ U₂ ≤
      TauCeti.closureWeight w₂ (U₁ ∪ U₂) + TauCeti.closureWeight w₁ (U₁ ∩ U₂) := by
  simp only [TauCeti.closureWeight_apply]
  rw [← Finset.sdiff_union_self_eq_union, Finset.sum_union Finset.sdiff_disjoint]
  conv_lhs =>
    rw [← Finset.sdiff_union_inter U₁ U₂, Finset.sum_union (Finset.disjoint_sdiff_inter U₁ U₂)]
  have hs : ∑ j ∈ U₁ \ U₂, w₁ j ≤ ∑ j ∈ U₁ \ U₂, w₂ j :=
    Finset.sum_le_sum fun j _ ↦ hw j
  linarith

/-- **Cross-parameter uncrossing for nested-pit max-closures**: if `α₁ ≤ α₂`, `U₁` attains
`maxClosureWeight D.AdjHom (nestedPitWeight f α₁)`, and `U₂` attains
`maxClosureWeight D.AdjHom (nestedPitWeight f α₂)`, then `U₁ ∩ U₂` also attains
`maxClosureWeight` at `α₁` and `U₁ ∪ U₂` also attains `maxClosureWeight` at `α₂`. -/
theorem nestedPit_inter_union_optimal [Finite J] [DecidableEq J] (D : Digraph J)
    (f : J → ℝ) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) {U₁ U₂ : Finset J}
    (hU₁_cl : TauCeti.IsClosedSet D.AdjHom U₁)
    (hU₁_opt : TauCeti.closureWeight (nestedPitWeight f α₁) U₁ =
      TauCeti.maxClosureWeight D.AdjHom (nestedPitWeight f α₁))
    (hU₂_cl : TauCeti.IsClosedSet D.AdjHom U₂)
    (hU₂_opt : TauCeti.closureWeight (nestedPitWeight f α₂) U₂ =
      TauCeti.maxClosureWeight D.AdjHom (nestedPitWeight f α₂)) :
    TauCeti.IsClosedSet D.AdjHom (U₁ ∩ U₂) ∧
    TauCeti.closureWeight (nestedPitWeight f α₁) (U₁ ∩ U₂) =
      TauCeti.maxClosureWeight D.AdjHom (nestedPitWeight f α₁) ∧
    TauCeti.IsClosedSet D.AdjHom (U₁ ∪ U₂) ∧
    TauCeti.closureWeight (nestedPitWeight f α₂) (U₁ ∪ U₂) =
      TauCeti.maxClosureWeight D.AdjHom (nestedPitWeight f α₂) := by
  have hinter_cl : TauCeti.IsClosedSet D.AdjHom (U₁ ∩ U₂) := hU₁_cl.inter hU₂_cl
  have hunion_cl : TauCeti.IsClosedSet D.AdjHom (U₁ ∪ U₂) := hU₁_cl.union hU₂_cl
  have hle_inter :
      TauCeti.closureWeight (nestedPitWeight f α₁) (U₁ ∩ U₂) ≤
        TauCeti.closureWeight (nestedPitWeight f α₁) U₁ := by
    rw [hU₁_opt]
    exact hinter_cl.closureWeight_le_maxClosureWeight (nestedPitWeight f α₁)
  have hle_union :
      TauCeti.closureWeight (nestedPitWeight f α₂) (U₁ ∪ U₂) ≤
        TauCeti.closureWeight (nestedPitWeight f α₂) U₂ := by
    rw [hU₂_opt]
    exact hunion_cl.closureWeight_le_maxClosureWeight (nestedPitWeight f α₂)
  have hdom := closureWeight_add_le_union_add_inter (nestedPitWeight_le_of_le f hα) U₁ U₂
  refine ⟨hinter_cl, ?_, hunion_cl, ?_⟩
  · linarith
  · linarith

/-- **Existence of nested optimal pit closures**: whenever `α₁ ≤ α₂`, there exist closed subsets
`U₁ ⊆ U₂` attaining `maxClosureWeight D.AdjHom (nestedPitWeight f α₁)` and
`maxClosureWeight D.AdjHom (nestedPitWeight f α₂)` respectively. -/
theorem exists_nested_optimal_closures [Finite J] (D : Digraph J)
    (f : J → ℝ) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    ∃ U₁ U₂ : Finset J,
      U₁ ⊆ U₂ ∧
      TauCeti.IsClosedSet D.AdjHom U₁ ∧
      TauCeti.closureWeight (nestedPitWeight f α₁) U₁ =
        TauCeti.maxClosureWeight D.AdjHom (nestedPitWeight f α₁) ∧
      TauCeti.IsClosedSet D.AdjHom U₂ ∧
      TauCeti.closureWeight (nestedPitWeight f α₂) U₂ =
        TauCeti.maxClosureWeight D.AdjHom (nestedPitWeight f α₂) := by
  classical
  obtain ⟨U₁, hU₁_cl, hU₁_opt⟩ :=
    TauCeti.exists_isClosedSet_closureWeight_eq_maxClosureWeight D.AdjHom (nestedPitWeight f α₁)
  obtain ⟨U₂, hU₂_cl, hU₂_opt⟩ :=
    TauCeti.exists_isClosedSet_closureWeight_eq_maxClosureWeight D.AdjHom (nestedPitWeight f α₂)
  obtain ⟨hinter_cl, hinter_opt, -, -⟩ :=
    nestedPit_inter_union_optimal D f hα hU₁_cl hU₁_opt hU₂_cl hU₂_opt
  exact ⟨U₁ ∩ U₂, U₂, Finset.inter_subset_right, hinter_cl, hinter_opt, hU₂_cl, hU₂_opt⟩

/-- **Problem-size and total resource demand monotonicity (Section 5.3, line 450)**: for nested
subsets `U₁ ⊆ U₂` (obtained when scaling parameter `α` decreases), `U₁` has fewer jobs, smaller
total processing duration, and under `HasNonnegDemand inst` smaller total per-period demand and
total cumulative resource requirement `∑ j ∈ U, p_j * q_{jk}` for every resource `k`. -/
theorem nestedPit_closure_size_and_demand_mono {K : Type*} (inst : ProjectInstance J K)
    (hq : HasNonnegDemand inst) {U₁ U₂ : Finset J} (hsub : U₁ ⊆ U₂) :
    U₁.card ≤ U₂.card ∧
    (∑ j ∈ U₁, inst.procTime j ≤ ∑ j ∈ U₂, inst.procTime j) ∧
    (∀ k : K, ∑ j ∈ U₁, inst.demand j k ≤ ∑ j ∈ U₂, inst.demand j k) ∧
    (∀ k : K, ∑ j ∈ U₁, (inst.procTime j : ℝ) * inst.demand j k ≤
      ∑ j ∈ U₂, (inst.procTime j : ℝ) * inst.demand j k) :=
  ⟨Finset.card_le_card hsub,
   Finset.sum_le_sum_of_subset hsub,
   fun k ↦ Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hq.demand_nonneg j k,
   fun k ↦ Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
     mul_nonneg (Nat.cast_nonneg _) (hq.demand_nonneg j k)⟩

end NestedPit

/-! ### 2. Non-Degenerate Intended-Domain Witnesses (`Fin 4` Diamond DAG) -/

section DiamondWitness

/-- Four-job diamond precedence DAG `3 → {1, 2} → 0`: job `0` must precede both `1` and `2`, and
both `1` and `2` must precede job `3`. -/
def diamondDag : Digraph (Fin 4) where
  Adj j k := (j = 3 ∧ (k = 1 ∨ k = 2)) ∨ ((j = 1 ∨ j = 2) ∧ k = 0)

/-- Decidable adjacency instance for `diamondDag`. -/
local instance instDecidableRelDiamondDagAdj : DecidableRel diamondDag.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable ((_ = _ ∧ (_ = _ ∨ _ = _)) ∨ ((_ = _ ∨ _ = _) ∧ _ = _)))

/-- `diamondDag` is acyclic, since every arc strictly decreases vertex index in `Fin 4`. -/
theorem diamondDag_isAcyclic : diamondDag.IsAcyclic := by
  have hlt : ∀ ⦃u v : Fin 4⦄, TransGen diamondDag.Adj u v → v < u := by
    intro u v huv
    induction huv with
    | single hadj =>
      rcases hadj with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;> decide
    | @tail b c _ hbc ih =>
      have hcb : c < b := by
        rcases hbc with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;> decide
      exact hcb.trans ih
  exact fun v hvv ↦ lt_irrefl v (hlt hvv)

/-- Explicit transitive closure of `diamondDag`, adding the shortcut arc `3 → 0`. -/
theorem transClosure_diamondDag :
    transClosure diamondDag =
      ⟨fun j k ↦ diamondDag.Adj j k ∨ (j = 3 ∧ k = 0)⟩ := by
  ext j k
  rw [transClosure_adj]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | single hadj => exact .inl hadj
    | @tail b c _ hbc ih =>
      rcases ih with hjb | ⟨rfl, rfl⟩
      · rcases hjb with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;>
          rcases hbc with ⟨hb, hc⟩ | ⟨hb, hc⟩ <;> simp_all [diamondDag]
      · rcases hbc with ⟨hb, hc⟩ | ⟨hb, hc⟩ <;> simp_all [diamondDag]
  · rcases h with hadj | ⟨rfl, rfl⟩
    · exact TransGen.single hadj
    · exact (TransGen.single (r := diamondDag.Adj) (Or.inl ⟨rfl, .inl rfl⟩)).tail
        (Or.inr ⟨.inl rfl, rfl⟩)

/-- `diamondDag` equals its own transitive reduction (`transReduction diamondDag = diamondDag`). -/
theorem transReduction_diamondDag : transReduction diamondDag = diamondDag := by
  refine le_antisymm (transReduction_le diamondDag) ?_
  intro j k hjk
  refine ⟨hjk, ?_⟩
  rintro ⟨m, hjm, hmk⟩
  have hjm' : diamondDag.Adj j m ∨ (j = 3 ∧ m = 0) := by
    rw [← transClosure_adj, transClosure_diamondDag] at hjm
    exact hjm
  have hmk' : diamondDag.Adj m k ∨ (m = 3 ∧ k = 0) := by
    rw [← transClosure_adj, transClosure_diamondDag] at hmk
    exact hmk
  fin_cases j <;> fin_cases k <;> fin_cases m <;>
    simp_all [diamondDag]

/-- Taking the transitive reduction of `transClosure diamondDag` deletes the redundant shortcut
arc `(3, 0)` and recovers `diamondDag`. -/
theorem transReduction_transClosure_diamondDag :
    transReduction (transClosure diamondDag) = diamondDag := by
  refine le_antisymm ?_ ?_
  · exact transReduction_le_of_transGen_iff fun u v ↦ (transGen_transClosure_iff diamondDag).symm
  · intro j k hjk
    have hred := transReduction_diamondDag ▸ hjk
    rw [transReduction_adj] at hred
    rw [transReduction_adj, transClosure_adj]
    refine ⟨.single hjk, ?_⟩
    rintro ⟨m, hjm, hmk⟩
    rw [transGen_transClosure_iff] at hjm hmk
    exact hred.2 ⟨m, hjm, hmk⟩

/-- Nontrivial processing times `(1, 2, 5, 3)` on the 4-job diamond DAG. -/
def diamondProc : Fin 4 → ℕ | 0 => 1 | 1 => 2 | 2 => 5 | 3 => 3

/-- The longest weighted path duration `\Delta_{3,0}` from job `3` to job `0` is `8`
(attained along `3 → 2 → 0` with `p 3 + p 2 = 3 + 5 = 8`, vs. `3 + 2 = 5` along `3 → 1 → 0`). -/
theorem longestPathDuration_diamondDag_three_zero :
    longestPathDuration diamondDag diamondDag_isAcyclic diamondProc 3 0 = 8 := by
  let q₂ : TauCeti.ArrowWalk diamondDag.AdjHom 3 0 :=
    ((TauCeti.ArrowWalk.nil (Q := diamondDag.AdjHom) 3).cons
      ⟨Or.inl ⟨rfl, Or.inr rfl⟩⟩).cons ⟨Or.inr ⟨Or.inr rfl, rfl⟩⟩
  have hq₂_dur : walkDuration diamondProc q₂ = 8 := by simp [q₂, diamondProc]
  have hge : 8 ≤ longestPathDuration diamondDag diamondDag_isAcyclic diamondProc 3 0 :=
    hq₂_dur ▸ walkDuration_le_longestPathDuration diamondDag_isAcyclic diamondProc q₂
  have hle : longestPathDuration diamondDag diamondDag_isAcyclic diamondProc 3 0 ≤ 8 := by
    rw [longestPathDuration_def]
    refine csSup_le ⟨8, q₂, hq₂_dur⟩ ?_
    rintro n ⟨q, rfl⟩
    cases q with
    | @cons t _ q₁ e₁ =>
      have ht : t = 1 ∨ t = 2 := by
        have hadj := e₁.down
        fin_cases t <;> simp_all [diamondDag]
      cases q₁ with
      | nil => rcases ht with h | h <;> cases h
      | @cons s _ q₀ e₀ =>
        have hs : s = 3 := by
          have hadj := e₀.down
          rcases ht with rfl | rfl <;> fin_cases s <;> simp_all [diamondDag]
        subst hs
        have hq₀ := walkDuration_self_eq_zero diamondDag_isAcyclic diamondProc q₀
        rcases ht with rfl | rfl
        · change walkDuration diamondProc q₀ + diamondProc 3 + diamondProc 1 ≤ 8
          rw [hq₀]; norm_num [diamondProc]
        · change walkDuration diamondProc q₀ + diamondProc 3 + diamondProc 2 ≤ 8
          rw [hq₀]; norm_num [diamondProc]
  exact le_antisymm hle hge

/-- Job profits `(-2, 6, -4, 5)` for the 4-job diamond DAG. -/
def diamondProfit : Fin 4 → ℝ | 0 => -2 | 1 => 6 | 2 => -4 | 3 => 5

/-- Aggregated interval assignment `(1, 1, 1, 2)` tying ready jobs `1` and `2` in interval `1`. -/
def diamondInterval : Fin 4 → ℕ | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 2

/-- Priority Kahn sorting with `profitPriorityKey diamondInterval diamondProfit` breaks the
interval-`1` tie between jobs `1` and `2` in favor of higher profit (`6 > -4`), returning
`[0, 1, 2, 3]`, which is a valid topological order. -/
theorem kahnPrioritySort_diamondDag_eq :
    kahnPrioritySort diamondDag diamondDag_isAcyclic
        (profitPriorityKey diamondInterval diamondProfit) Finset.univ = [0, 1, 2, 3] ∧
      IsTopologicalOrder diamondDag Finset.univ [0, 1, 2, 3] := by
  let key := profitPriorityKey diamondInterval diamondProfit
  have heq : kahnPrioritySort diamondDag diamondDag_isAcyclic key Finset.univ = [0, 1, 2, 3] := by
    rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
    rw [kahnPrioritySort_eq_cons_of_unique_min diamondDag diamondDag_isAcyclic key (j := 0)
        (by decide) (fun k _ ↦ by fin_cases k <;> simp [diamondDag])
        (fun j' _ hr hne ↦ by
          fin_cases j'
          · exact (hne rfl).elim
          · exact (hr 0 (by decide) (Or.inr ⟨Or.inl rfl, rfl⟩)).elim
          · exact (hr 0 (by decide) (Or.inr ⟨Or.inr rfl, rfl⟩)).elim
          · exact (hr 1 (by decide) (Or.inl ⟨rfl, Or.inl rfl⟩)).elim),
      show ({0, 1, 2, 3} : Finset (Fin 4)).erase 0 = {1, 2, 3} by decide]
    rw [kahnPrioritySort_eq_cons_of_unique_min diamondDag diamondDag_isAcyclic key (j := 1)
        (by decide) (fun k hk ↦ by fin_cases k <;> simp_all [diamondDag])
        (fun j' hj' hr hne ↦ by
          fin_cases j'
          · simp at hj'
          · exact (hne rfl).elim
          · rw [profitPriorityKey_lt_iff]
            right; exact ⟨rfl, by dsimp [diamondProfit]; norm_num⟩
          · exact (hr 1 (by decide) (Or.inl ⟨rfl, Or.inl rfl⟩)).elim),
      show ({1, 2, 3} : Finset (Fin 4)).erase 1 = {2, 3} by decide]
    rw [kahnPrioritySort_eq_cons_of_unique_min diamondDag diamondDag_isAcyclic key (j := 2)
        (by decide) (fun k hk ↦ by fin_cases k <;> simp_all [diamondDag])
        (fun j' hj' hr hne ↦ by
          fin_cases j' <;> simp_all [diamondDag]),
      show ({2, 3} : Finset (Fin 4)).erase 2 = {3} by decide]
    rw [kahnPrioritySort_eq_cons_of_unique_min diamondDag diamondDag_isAcyclic key (j := 3)
        (by decide) (fun k hk ↦ by fin_cases k <;> simp_all [diamondDag])
        (fun j' hj' _ hne ↦ by fin_cases j' <;> simp_all),
      show ({3} : Finset (Fin 4)).erase 3 = ∅ by decide, kahnPrioritySort_empty]
  refine ⟨heq, ?_⟩
  rw [← heq]
  exact isTopologicalOrder_profitPriority diamondDag_isAcyclic diamondInterval diamondProfit _

private lemma diamondDag_closed_cases {U : Finset (Fin 4)}
    (hU : TauCeti.IsClosedSet diamondDag.AdjHom U) :
    U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = {0, 2} ∨ U = {0, 1, 2} ∨ U = {0, 1, 2, 3} := by
  have hdec : ∀ S : Finset (Fin 4), (∀ j ∈ S, ∀ k, diamondDag.Adj j k → k ∈ S) →
      S = ∅ ∨ S = {0} ∨ S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 1, 2} ∨ S = {0, 1, 2, 3} := by
    decide
  exact hdec U fun j hj k hjk ↦ (isClosedSet_adjHom_iff.mp hU) hjk hj

private lemma diamondDag_nestedPit_le_of_closed {α : ℝ} {U : Finset (Fin 4)}
    (hU : TauCeti.IsClosedSet diamondDag.AdjHom U) :
    TauCeti.closureWeight (nestedPitWeight diamondProfit α) U ≤
      max (max 0 (6 * α - 2)) (11 * α - 6) := by
  have hw0 : nestedPitWeight diamondProfit α 0 = -2 := by
    rw [nestedPitWeight_of_nonpos _ _ (by change (-2 : ℝ) ≤ 0; norm_num)]; rfl
  have hw1 : nestedPitWeight diamondProfit α 1 = α * 6 := by
    rw [nestedPitWeight_of_pos _ _ (by change (0 : ℝ) < 6; norm_num)]; rfl
  have hw2 : nestedPitWeight diamondProfit α 2 = -4 := by
    rw [nestedPitWeight_of_nonpos _ _ (by change (-4 : ℝ) ≤ 0; norm_num)]; rfl
  have hw3 : nestedPitWeight diamondProfit α 3 = α * 5 := by
    rw [nestedPitWeight_of_pos _ _ (by change (0 : ℝ) < 5; norm_num)]; rfl
  rcases diamondDag_closed_cases hU with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [TauCeti.closureWeight_apply, Finset.sum_empty]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  · simp only [TauCeti.closureWeight_apply, Finset.sum_singleton, hw0]
    exact le_trans (by norm_num : (-2 : ℝ) ≤ 0) (le_trans (le_max_left _ _) (le_max_left _ _))
  · rw [TauCeti.closureWeight_apply, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), hw0, hw1]
    exact (by linarith : -2 + α * 6 ≤ 6 * α - 2).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · rw [TauCeti.closureWeight_apply, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2), hw0, hw2]
    exact le_trans (by norm_num : (-2 : ℝ) + -4 ≤ 0) (le_trans (le_max_left _ _) (le_max_left _ _))
  · rw [TauCeti.closureWeight_apply,
      Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), hw0, hw1, hw2]
    exact le_trans (by linarith : -2 + (α * 6 + -4) ≤ 6 * α - 2)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  · have hsum : ({0, 1, 2, 3} : Finset (Fin 4)) = Finset.univ := by decide
    rw [hsum, TauCeti.closureWeight_apply, Fin.sum_univ_four, hw0, hw1, hw2, hw3]
    exact le_trans (by linarith : -2 + α * 6 + -4 + α * 5 ≤ 11 * α - 6) (le_max_right _ _)

/-- Exact nested-pit optimal closures on `diamondDag` with `diamondProfit = (-2, 6, -4, 5)` across
`α₀ = 0`, `α₁ = 1/2`, and `α₂ = 1`: the optimal closures form the strictly nested chain
`∅ ⊂ {0, 1} ⊂ {0, 1, 2, 3}`, with maximum closure weights `0`, `1`, and `5`. -/
theorem diamondDag_nestedPit_chain :
    TauCeti.maxClosureWeight diamondDag.AdjHom (nestedPitWeight diamondProfit 0) = 0 ∧
    TauCeti.IsClosedSet diamondDag.AdjHom (∅ : Finset (Fin 4)) ∧
    TauCeti.closureWeight (nestedPitWeight diamondProfit 0) ∅ = 0 ∧
    TauCeti.maxClosureWeight diamondDag.AdjHom (nestedPitWeight diamondProfit (1 / 2)) = 1 ∧
    TauCeti.IsClosedSet diamondDag.AdjHom ({0, 1} : Finset (Fin 4)) ∧
    TauCeti.closureWeight (nestedPitWeight diamondProfit (1 / 2)) {0, 1} = 1 ∧
    TauCeti.maxClosureWeight diamondDag.AdjHom (nestedPitWeight diamondProfit 1) = 5 ∧
    TauCeti.IsClosedSet diamondDag.AdjHom ({0, 1, 2, 3} : Finset (Fin 4)) ∧
    TauCeti.closureWeight (nestedPitWeight diamondProfit 1) {0, 1, 2, 3} = 5 ∧
    (∅ : Finset (Fin 4)) ⊂ ({0, 1} : Finset (Fin 4)) ∧
    ({0, 1} : Finset (Fin 4)) ⊂ ({0, 1, 2, 3} : Finset (Fin 4)) := by
  have hcl_empty : TauCeti.IsClosedSet diamondDag.AdjHom (∅ : Finset (Fin 4)) :=
    TauCeti.isClosedSet_empty
  have hcl_01 : TauCeti.IsClosedSet diamondDag.AdjHom ({0, 1} : Finset (Fin 4)) := by
    rw [isClosedSet_adjHom_iff]
    intro j k hjk hj
    fin_cases j <;> fin_cases k <;> simp_all [diamondDag]
  have hcl_all : TauCeti.IsClosedSet diamondDag.AdjHom ({0, 1, 2, 3} : Finset (Fin 4)) := by
    rw [isClosedSet_adjHom_iff]; intro _ k _ _; fin_cases k <;> decide
  have hw_empty : TauCeti.closureWeight (nestedPitWeight diamondProfit 0) ∅ = 0 := by
    simp [TauCeti.closureWeight_apply]
  have hw_01 : TauCeti.closureWeight (nestedPitWeight diamondProfit (1 / 2)) {0, 1} = 1 := by
    rw [TauCeti.closureWeight_apply, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
      nestedPitWeight_of_nonpos _ _ (by change (-2 : ℝ) ≤ 0; norm_num),
      nestedPitWeight_of_pos _ _ (by change (0 : ℝ) < 6; norm_num)]
    change (-2 : ℝ) + (1 / 2 : ℝ) * 6 = 1; norm_num
  have hw_all : TauCeti.closureWeight (nestedPitWeight diamondProfit 1) {0, 1, 2, 3} = 5 := by
    have hsum : ({0, 1, 2, 3} : Finset (Fin 4)) = Finset.univ := by decide
    rw [hsum, TauCeti.closureWeight_apply, Fin.sum_univ_four]
    simp_rw [nestedPitWeight_one]
    change (-2 : ℝ) + 6 + -4 + 5 = 5; norm_num
  have hmax0 : TauCeti.maxClosureWeight diamondDag.AdjHom (nestedPitWeight diamondProfit 0) = 0 :=
    (hw_empty ▸ (hcl_empty.forall_closureWeight_le_iff.mp fun _ hU ↦
      (diamondDag_nestedPit_le_of_closed hU).trans (by rw [hw_empty]; norm_num))).symm
  have hmax12 :
      TauCeti.maxClosureWeight diamondDag.AdjHom (nestedPitWeight diamondProfit (1 / 2)) = 1 :=
    (hw_01 ▸ (hcl_01.forall_closureWeight_le_iff.mp fun _ hU ↦
      (diamondDag_nestedPit_le_of_closed hU).trans (by rw [hw_01]; norm_num))).symm
  have hmax1 : TauCeti.maxClosureWeight diamondDag.AdjHom (nestedPitWeight diamondProfit 1) = 5 :=
    (hw_all ▸ (hcl_all.forall_closureWeight_le_iff.mp fun _ hU ↦
      (diamondDag_nestedPit_le_of_closed hU).trans (by rw [hw_all]; norm_num))).symm
  exact ⟨hmax0, hcl_empty, hw_empty, hmax12, hcl_01, hw_01, hmax1, hcl_all, hw_all,
    by decide, by decide⟩

end DiamondWitness

end Papers.arxiv_2209_02029
