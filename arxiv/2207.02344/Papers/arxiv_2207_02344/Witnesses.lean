module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Kupfer, Noam Nisan, "Finding a Hidden
   Edge", arXiv:2207.02344, https://arxiv.org/abs/2207.02344. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2207_02344.Defs
public import Papers.arxiv_2207_02344.GeneralGraphs
public import Papers.arxiv_2207_02344.OXS
public import Papers.arxiv_2207_02344.Rounds
public import Papers.arxiv_2207_02344.RoundsLowerBound
public import Papers.arxiv_2207_02344.Singleton
public import Papers.arxiv_2207_02344.SpecialFamilies
public import Papers.arxiv_2207_02344.SpecialFamiliesDet

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Finding a Hidden Edge: Non-Degenerate Intended-Domain Witnesses

Concrete, unconditional, non-degenerate joint-hypothesis witnesses on finite vertex sets
(`Fin 6`, `Fin 8`, `Fin 16`) certifying that all graph-family predicates, 2-unit-demand OXS
valuations, algorithm specifications, and main theorem hypotheses are jointly inhabited by
nontrivial objects.

## Main results

* `witness_graph_families`: nontrivial Star, Clique, Matching, Overlapping-Product, and Singleton
  graphs on `Fin 6` (each having both edges and non-edges).
* `witness_oxs_nontrivial`: concrete 2-unit-demand OXS valuation on `Fin 6` inducing a nontrivial
  overlapping-product max-pair graph and satisfying `cor_oxs_value_queries`.
* `witness_main_theorems_joint`: concrete joint-hypothesis instantiations of `prop_single_edge`,
  `lemma_known_center_star`, `lemma_binary_search`, `theorem_general`, `theorem_special`, and
  `theorem_rounds` on `Fin 8` and `Fin 16`.
-/

public section

namespace Papers.arxiv_2207_02344

section GraphFamilyWitnesses

/-- Concrete 3-edge perfect matching on `Fin 6`: `{0, 1}`, `{2, 3}`, `{4, 5}`. -/
private def matching6 : SimpleGraph (Fin 6) where
  Adj x y :=
    (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
    (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨
    (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 4)
  symm := ⟨fun _ _ h => by rcases h with h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun x h => by fin_cases x <;> simp at h⟩

/-- Concrete overlapping-product graph on `Fin 6` with `A = {0, 1, 2}` and `B = {2, 3, 4}`. -/
private def overlapProd6 : SimpleGraph (Fin 6) where
  Adj x y := x ≠ y ∧
    ((x ∈ ({0, 1, 2} : Finset (Fin 6)) ∧ y ∈ ({2, 3, 4} : Finset (Fin 6))) ∨
     (x ∈ ({2, 3, 4} : Finset (Fin 6)) ∧ y ∈ ({0, 1, 2} : Finset (Fin 6))))
  symm := ⟨fun _ _ h => ⟨h.1.symm,
    h.2.elim (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ => Or.inl ⟨hy, hx⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Non-degenerate witnesses on `Fin 6` for every graph family studied in the paper:
each witness has both edges and non-edges (strictly between `⊥` and `⊤`). -/
theorem witness_graph_families :
    (∃ G : SimpleGraph (Fin 6), IsSingletonGraph G ∧ G.Adj 0 1 ∧ ¬ G.Adj 2 3) ∧
    (∃ G : SimpleGraph (Fin 6),
      IsStarWithCenter 0 G ∧ IsStarGraph G ∧ G.Adj 0 1 ∧ G.Adj 0 2 ∧ ¬ G.Adj 1 2) ∧
    (∃ G : SimpleGraph (Fin 6),
      IsCliqueGraph G ∧ G.Adj 0 1 ∧ G.Adj 1 2 ∧ G.Adj 0 2 ∧ ¬ G.Adj 0 4) ∧
    (∃ G : SimpleGraph (Fin 6),
      IsMatchingGraph G ∧ G.Adj 0 1 ∧ G.Adj 2 3 ∧ G.Adj 4 5 ∧ ¬ G.Adj 0 2) ∧
    (∃ G : SimpleGraph (Fin 6),
      IsOverlappingProductGraph G ∧ G.Adj 0 2 ∧ G.Adj 1 3 ∧ ¬ G.Adj 0 1 ∧ ¬ G.Adj 3 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨SimpleGraph.fromEdgeSet {s(0, 1)}, ⟨s(0, 1), ?_⟩, ?_, ?_⟩
    · rw [SimpleGraph.edgeSet_fromEdgeSet]
      ext e
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro h; exact h.1
      · rintro rfl; refine ⟨rfl, ?_⟩; simp [Sym2.mk_isDiag_iff]
    · simp [SimpleGraph.fromEdgeSet]
    · simp [SimpleGraph.fromEdgeSet]
  · refine ⟨starGraph 0 ({1, 2, 3, 4} : Finset (Fin 6)),
      isStarWithCenter_starGraph 0 _, isStarGraph_starGraph 0 _, ?_, ?_, ?_⟩
    · rw [starGraph_adj]; decide
    · rw [starGraph_adj]; decide
    · rw [starGraph_adj]; decide
  · refine ⟨cliqueGraph ({0, 1, 2, 3} : Finset (Fin 6)),
      isCliqueGraph_cliqueGraph _, ?_, ?_, ?_, ?_⟩
    · rw [cliqueGraph_adj]; decide
    · rw [cliqueGraph_adj]; decide
    · rw [cliqueGraph_adj]; decide
    · rw [cliqueGraph_adj]; decide
  · refine ⟨matching6, ?_, by simp [matching6], by simp [matching6], by simp [matching6],
      by simp [matching6]⟩
    intro v u w hu hw
    fin_cases v <;> fin_cases u <;> fin_cases w <;> simp [matching6] at hu hw ⊢
  · refine ⟨overlapProd6, ⟨{0, 1, 2}, {2, 3, 4}, fun _ _ => Iff.rfl⟩, ?_, ?_, ?_, ?_⟩
    · simp [overlapProd6]
    · simp [overlapProd6]
    · simp [overlapProd6]
    · simp [overlapProd6]

end GraphFamilyWitnesses

section OXSWitness

/-- Concrete 2-unit-demand OXS valuation on `Fin 6` (`w₁ = ![5, 5, 1, 0, 0, 0]`,
`w₂ = ![2, 5, 5, 0, 0, 0]`): its max-pair graph is a nontrivial overlapping-product graph
containing `s(0, 1)` and excluding `s(3, 4)`, and `cor_oxs_value_queries` finds a maximizing pair
achieving `f(Finset.univ) = 10`. -/
theorem witness_oxs_nontrivial :
    let w₁ : Fin 6 → ℝ := ![5, 5, 1, 0, 0, 0]
    let w₂ : Fin 6 → ℝ := ![2, 5, 5, 0, 0, 0]
    IsOverlappingProductGraph (oxsMaxPairGraph w₁ w₂) ∧
    (oxsMaxPairGraph w₁ w₂).Adj 0 1 ∧
    ¬ (oxsMaxPairGraph w₁ w₂).Adj 3 4 ∧
    ∃ x y : Fin 6, x ≠ y ∧
      (oxsMaxPairValueAlg (Fin 6)).eval (oxsValuation ![w₁, w₂]) = some s(x, y) ∧
      oxsValuation ![w₁, w₂] {x, y} = oxsValuation ![w₁, w₂] Finset.univ := by
  intro w₁ w₂
  have hM : 2 ≤ Fintype.card (Fin 6) := by norm_num
  have hcap := oxsValuation_two_capped w₁ w₂ (S := Finset.univ) (by norm_num)
  have h10_01 : oxsValuation ![w₁, w₂] {0, 1} = 10 := by
    rw [oxsValuation_pair_eq w₁ w₂ (by decide : (0 : Fin 6) ≠ 1)]
    norm_num [w₁, w₂]
  have h0_34 : oxsValuation ![w₁, w₂] {3, 4} = 0 := by
    rw [oxsValuation_pair_eq w₁ w₂ (by decide : (3 : Fin 6) ≠ 4)]
    norm_num [w₁, w₂]
  have h10_univ : oxsValuation ![w₁, w₂] Finset.univ = 10 := by
    apply le_antisymm
    · rcases hcap.2 with ⟨a, _, b, _, hab, hEq⟩
      rw [← hEq, oxsValuation_pair_eq w₁ w₂ hab]
      have ha1 : w₁ a ≤ 5 := by fin_cases a <;> norm_num [w₁]
      have hb1 : w₁ b ≤ 5 := by fin_cases b <;> norm_num [w₁]
      have ha2 : w₂ a ≤ 5 := by fin_cases a <;> norm_num [w₂]
      have hb2 : w₂ b ≤ 5 := by fin_cases b <;> norm_num [w₂]
      have h1 : max (w₁ a) 0 ≤ 5 := max_le ha1 (by norm_num)
      have h2 : max (w₂ b) 0 ≤ 5 := max_le hb2 (by norm_num)
      have h3 : max (w₁ b) 0 ≤ 5 := max_le hb1 (by norm_num)
      have h4 : max (w₂ a) 0 ≤ 5 := max_le ha2 (by norm_num)
      exact max_le (by linarith) (by linarith)
    · rw [← h10_01]
      exact oxsValuation_monotone ![w₁, w₂] (Finset.subset_univ _)
  obtain ⟨x, y, hxy, heval, hEq, _⟩ := (cor_oxs_value_queries (Fin 6) hM).2 w₁ w₂
  refine ⟨prop_oxs_overlapping_product hM w₁ w₂, ⟨by decide, h10_01.trans h10_univ.symm⟩,
    fun hadj => by linarith [hadj.2, h0_34, h10_univ], x, y, hxy, heval, hEq⟩

end OXSWitness

section MainTheoremWitnesses

/-- Helper: `1 / ln n ≤ 1` for every `n ≥ 8`. -/
private lemma inv_log_le_one_of_ge_eight {n : ℕ} (hn : 8 ≤ n) :
    1 / Real.log (n : ℝ) ≤ 1 := by
  have hln_gt : (1 : ℝ) < Real.log (n : ℝ) := by
    have he : Real.exp 1 < (n : ℝ) := by
      have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at hlog
  exact (div_le_one (by linarith)).mpr hln_gt.le

/-- Concrete joint-hypothesis instantiation of Proposition 1 (`prop_single_edge`),
Appendix B.1 Lemma 2 (`lemma_known_center_star`), Appendix B.4 (`lemma_binary_search`),
**Theorem 1** (`theorem_general`), **Theorem 2** (`theorem_special`), and **Theorem 3**
(`theorem_rounds`) on `Fin 8` and `Fin 16` with `c = 1` and `r = 2`. -/
theorem witness_main_theorems_joint :
    -- Proposition 1 on `Fin 8`
    (∃ alg : DetNonAdaptiveAlg (Fin 8) (SingleEdgeMsg (Fin 8)),
      alg.numQueries = singleEdgeQueryCount 8 ∧
      ∀ G : SimpleGraph (Fin 8), SolvesSingleEdge G (alg.eval G)) ∧
    -- Appendix B.1 Lemma 2 on `Fin 8`
    (∃ alg : DetNonAdaptiveAlg (Fin 8) (SingleEdgeMsg (Fin 8)),
      alg.numQueries = 6 ∧
      ∀ G : SimpleGraph (Fin 8), IsStarWithCenter 0 G → SolvesSingleEdge G (alg.eval G)) ∧
    -- Appendix B.4 Binary Search on `Fin 8`
    (∃ alg : DetAdaptiveAlg (Fin 8) (Option (Sym2 (Fin 8))) 3,
      alg.maxQueries ≤ 18 ∧ DetAdaptiveFindsEdge alg Set.univ) ∧
    -- Theorem 1 on `Fin 8`, `c = 1`
    (∃ μ : RandNonAdaptiveAlg (Fin 8) (Option (Sym2 (Fin 8))),
      (∀ alg ∈ μ.support, (alg.numQueries : ℝ) ≤ 108000) ∧
      ZeroFalsePositive μ ∧ RandFindsEdge μ Set.univ ((8 : ℝ) ^ (-1 : ℝ))) ∧
    -- Theorem 2 on `Fin 8`, `c = 1` (Stars, Cliques, Matchings)
    (∃ alg : DetNonAdaptiveAlg (Fin 8) (Option (Sym2 (Fin 8))),
      alg.numQueries ≤ 24 ∧ DetFindsEdge alg {G | IsStarGraph G}) ∧
    (∃ (μ : RandNonAdaptiveAlg (Fin 8) (Option (Sym2 (Fin 8)))) (q : ℕ),
      (q : ℝ) ≤ 13500 ∧ RandQueryBound μ q ∧ ZeroFalsePositive μ ∧
      RandFindsEdge μ {G | IsCliqueGraph G} ((8 : ℝ) ^ (-1 : ℝ))) ∧
    (∃ (μ : RandNonAdaptiveAlg (Fin 8) (Option (Sym2 (Fin 8)))) (q : ℕ),
      (q : ℝ) ≤ 13500 ∧ RandQueryBound μ q ∧ ZeroFalsePositive μ ∧
      RandFindsEdge μ {G | IsMatchingGraph G} ((8 : ℝ) ^ (-1 : ℝ))) ∧
    -- Theorem 3 on `Fin 16`, `r = 2`, `c = 1`: upper & lower bounds on the SAME algorithm
    (∃ alg : DetAdaptiveAlg (Fin 16) (Option (Sym2 (Fin 16))) 2,
      (8 : ℝ) ≤ (alg.maxQueries : ℝ) ∧ (alg.maxQueries : ℝ) ≤ 480 ∧
      DetAdaptiveFindsEdge alg Set.univ) ∧
    (∃ (μ : RandAdaptiveAlg (Fin 16) (Option (Sym2 (Fin 16))) 2) (q : ℕ),
      (q : ℝ) ≤ 15360000 ∧ RandAdaptiveQueryBound μ q ∧
      RandAdaptiveFindsEdge μ Set.univ ((16 : ℝ) ^ (-1 : ℝ))) := by
  have hlog8 : Real.logb 2 ((8 : ℕ) : ℝ) = 3 := by
    rw [show ((8 : ℕ) : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    norm_cast
  have hlog16 : Real.logb 2 ((16 : ℕ) : ℝ) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    norm_cast
  have hc8 : 1 / Real.log (Fintype.card (Fin 8) : ℝ) ≤ 1 := by
    rw [Fintype.card_fin]; exact inv_log_le_one_of_ge_eight le_rfl
  have hc16 : 1 / Real.log (Fintype.card (Fin 16) : ℝ) ≤ 1 := by
    rw [Fintype.card_fin]; exact inv_log_le_one_of_ge_eight (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hp := prop_single_edge (Fin 8)
    rw [Fintype.card_fin] at hp
    exact ⟨singleEdgeAlg (Fin 8), hp⟩
  · obtain ⟨hq, hsol⟩ := lemma_known_center_star (Fin 8) (by norm_num) 0
    have h6 : Nat.ceil (2 * Real.logb 2 (Fintype.card (Fin 8) : ℝ)) = 6 := by
      rw [Fintype.card_fin, hlog8, show (2 * (3 : ℝ)) = ((6 : ℕ) : ℝ) by norm_num,
        Nat.ceil_natCast]
    exact ⟨knownCenterStarAlg (Fin 8) (by norm_num) 0, hq.trans h6, hsol⟩
  · obtain ⟨alg, _, hmax, hfe⟩ := lemma_binary_search (Fin 8) (by norm_num)
    have hr3 : Nat.ceil (Real.logb 2 (Fintype.card (Fin 8) : ℝ)) = 3 := by
      rw [Fintype.card_fin, hlog8]
      exact Nat.ceil_natCast 3
    refine ⟨alg.castRoundsLe hr3.le, ?_, fun G _ => ?_⟩
    · rw [DetAdaptiveAlg.maxQueries_castRoundsLe]
      exact hmax.trans (by rw [hr3])
    · rw [DetAdaptiveAlg.eval_castRoundsLe]; exact hfe G (Set.mem_univ _)
  · obtain ⟨μ, hq, hzfp, hfe⟩ := theorem_general.{0, 0}.1 (Fin 8) (by norm_num) 1 hc8
    refine ⟨μ, fun alg halg => ?_, hzfp, by simpa using hfe⟩
    have h := hq alg halg
    rw [Fintype.card_fin, hlog8] at h
    norm_num at h ⊢; exact h
  · obtain ⟨alg, hq, hfe⟩ :=
      theorem_special.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.1 (Fin 8) (by norm_num)
    refine ⟨alg, ?_, hfe⟩
    rw [Fintype.card_fin, hlog8] at hq
    have h3 : Nat.ceil (3 : ℝ) = 3 := Nat.ceil_natCast 3
    rw [h3] at hq
    norm_num at hq ⊢; exact hq
  · obtain ⟨μ, q, hq, hqb, hzfp, hfe⟩ :=
      theorem_special.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.1 (Fin 8) (by norm_num) 1 hc8
    rw [Fintype.card_fin, hlog8] at hq
    rw [Fintype.card_fin] at hfe
    refine ⟨μ, q, by norm_num at hq ⊢; exact hq, hqb, hzfp, by simpa using hfe⟩
  · obtain ⟨μ, q, hq, hqb, hzfp, hfe⟩ :=
      theorem_special.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.2.2.2.1 (Fin 8)
        (by norm_num) 1 hc8
    rw [Fintype.card_fin, hlog8] at hq
    rw [Fintype.card_fin] at hfe
    refine ⟨μ, q, by norm_num at hq ⊢; exact hq, hqb, hzfp, by simpa using hfe⟩
  · obtain ⟨alg, hmax, hfe⟩ := theorem_rounds.{0, 0, 0}.1 (Fin 16) 2 (by norm_num) (by norm_num)
    have hlb := theorem_rounds.{0, 0, 0}.2.1 (Fin 16) 2 (by norm_num) (by norm_num)
      (by rw [Fintype.card_fin, hlog16]; norm_num) alg hfe
    rw [Fintype.card_fin] at hmax hlb
    have hpow : ((16 : ℕ) : ℝ) ^ ((2 : ℝ) / ((2 : ℕ) : ℝ)) = 16 := by norm_num
    rw [hpow] at hmax hlb
    exact ⟨alg, by norm_num at hlb ⊢; exact hlb, by norm_num at hmax ⊢; exact hmax, hfe⟩
  · obtain ⟨μ, q, hq, hqb, hfe⟩ :=
      theorem_rounds.{0, 0, 0}.2.2 (Fin 16) 2 (by norm_num) (by norm_num) 1 hc16
    rw [Fintype.card_fin, hlog16] at hq
    rw [Fintype.card_fin] at hfe
    have hsqrt : ((16 : ℕ) : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) = 4 := by
      rw [show ((16 : ℕ) : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hsqrt] at hq
    exact ⟨μ, q, by norm_num at hq ⊢; exact hq, hqb, by simpa using hfe⟩

end MainTheoremWitnesses

end Papers.arxiv_2207_02344
