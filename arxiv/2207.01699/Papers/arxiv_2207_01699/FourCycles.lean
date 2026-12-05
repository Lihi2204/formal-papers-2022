module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Felipe
   Hernández-Lorenzana, Rocío Sánchez-López, "Cycles of length 3 and 4 in edge-colored complete
   graphs with restrictions in the color transitions", arXiv:2207.01699,
   https://arxiv.org/abs/2207.01699. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01699.FourCyclesSmall
public import Papers.arxiv_2207_01699.FourCyclesLarge

/-!
# Unified Length-4 $H$-Cycle Corollary and Properly Colored $4$-Cycles ($n \ge 4$)

This module combines the small-order ($4 \le n < 9$) and large-order ($n \ge 9$) existence theorems
to establish the unified existence corollary for $H$-cycles of length $4$ through every vertex of
an $H$-colored complete graph of order $n \ge 4$, together with its specialization to properly
edge-colored cycles of length $4$, from Hortensia Galeana-Sánchez, Felipe Hernández-Lorenzana, and
Rocío Sánchez-López, *"Cycles of length 3 and 4 in edge-colored complete graphs with restrictions
in the color transitions"* (`arXiv:2207.01699`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2207.01699».exists_isHCycle_length_four_of_completePartiteNumber`,
  `Papers.«arxiv-2207.01699».exists_isHCycle_length_four`,
  `Papers.«arxiv-2207.01699».exists_isHCycle_length_four_mem_support`: every vertex of an
  $H$-colored $K_n$ ($n \ge 4$) under a symmetric transition digraph $H$ with complete
  $k_x$-partite Kotzig auxiliary graphs satisfying $k_x \ge (n + 1) / 2$, no $2$-obstructed
  $3$-cycle, and no $3$-obstructed $4$-cycle lies on an $H$-cycle of length $4$.
- `Papers.«arxiv-2207.01699».exists_isProperlyColoredCycle_length_four`,
  `Papers.«arxiv-2207.01699».exists_isProperlyColoredCycle_length_four_of_nat`,
  `Papers.«arxiv-2207.01699».exists_isProperlyColoredCycle_length_four_mem_support`: every vertex
  of an edge-colored $K_n$ ($n \ge 4$) with color degree $\delta^c(x) \ge (n + 1) / 2$ at every
  vertex lies on a properly edge-colored cycle of length $4$.

## Source correspondence

- `Cycles_of_length_3_and_4_in_edge-colored_complete_graphs.tex`
  (`arXiv:2207.01699`):
  - Corollary 1.1 (`\label{cor:4Hciclo}`, lines 157–166):
    `exists_isHCycle_length_four_of_completePartiteNumber`, `exists_isHCycle_length_four`,
    `exists_isHCycle_length_four_mem_support`.
  - Corollary 4.2 (`\label{cor:2}`, lines 679–681):
    `exists_isProperlyColoredCycle_length_four`,
    `exists_isProperlyColoredCycle_length_four_of_nat`,
    `exists_isProperlyColoredCycle_length_four_mem_support`.
-/

@[expose] public section

namespace Papers.arxiv_2207_01699

open SimpleGraph

/-! ### Unified Length-4 $H$-Cycle Corollary for $n \ge 4$ -/

section UnifiedFourHCycle

/-- Complete-partite-number and natural-number inequality form of the unified length-`4` `H`-cycle
corollary: if `H` is symmetric, `4 ≤ Fintype.card V`, every Kotzig auxiliary graph
`kotzigGraph H c x` is complete multipartite with
`Fintype.card V + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c x)`, and `(⊤ : SimpleGraph V)`
contains neither a simple `3`-cycle with `2` obstructions nor a simple `4`-cycle with `3`
obstructions, then every vertex `v : V` starts and ends an `H`-cycle of length `4`. -/
theorem exists_isHCycle_length_four_of_completePartiteNumber {V C : Type*} [Fintype V]
    {H : Digraph C} (hH : H.IsSymmetric) (c : TopEdgeLabeling V C)
    (hn4 : 4 ≤ Fintype.card V)
    (hK : ∀ x : V, (kotzigGraph H c x).IsCompleteMultipartite)
    (hk_ge : ∀ x : V, Fintype.card V + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c x))
    (hno3 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 3 ∧ cycleObstructionCount H c p = 2)
    (hno4 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    (v : V) :
    ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4 := by
  rcases lt_or_ge (Fintype.card V) 9 with hn9 | hn9
  · exact exists_isHCycle_length_four_of_lt_nine_completePartiteNumber hH c hn4 hn9 hK hk_ge hno4 v
  · exact exists_isHCycle_length_four_of_nine_le_completePartiteNumber hH c hn9 hK hk_ge hno3
      hno4 v

/-- Every vertex `v` of an `H`-colored complete graph `(⊤ : SimpleGraph V)` of order `n ≥ 4` under
a symmetric transition digraph `H` starts and ends an `H`-cycle of length `4`, provided each Kotzig
auxiliary graph `kotzigGraph H c x` is complete `k x`-partite with `(n + 1) / 2 ≤ k x` and
`(⊤ : SimpleGraph V)` contains neither a simple `3`-cycle with `2` obstructions nor a simple
`4`-cycle with `3` obstructions. -/
theorem exists_isHCycle_length_four {V C : Type*} [Fintype V]
    {H : Digraph C} (hH : H.IsSymmetric) (c : TopEdgeLabeling V C)
    (hn4 : 4 ≤ Fintype.card V)
    {k : V → ℕ} (hk_part : ∀ x : V, IsCompleteKPartite (kotzigGraph H c x) (k x))
    (hk_ge : ∀ x : V, ((Fintype.card V : ℝ) + 1) / 2 ≤ (k x : ℝ))
    (hno3 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 3 ∧ cycleObstructionCount H c p = 2)
    (hno4 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    (v : V) :
    ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4 := by
  rcases lt_or_ge (Fintype.card V) 9 with hn9 | hn9
  · exact exists_isHCycle_length_four_of_lt_nine hH c hn4 hn9 hk_part hk_ge hno4 v
  · exact exists_isHCycle_length_four_of_nine_le hH c hn9 hk_part hk_ge hno3 hno4 v

/-- Support-membership formulation of `exists_isHCycle_length_four`: under the hypotheses of the
unified length-`4` `H`-cycle corollary (`4 ≤ Fintype.card V`), every vertex `v` belongs to the
support of an `H`-cycle of length `4`. -/
theorem exists_isHCycle_length_four_mem_support {V C : Type*} [Fintype V]
    {H : Digraph C} (hH : H.IsSymmetric) (c : TopEdgeLabeling V C)
    (hn4 : 4 ≤ Fintype.card V)
    {k : V → ℕ} (hk_part : ∀ x : V, IsCompleteKPartite (kotzigGraph H c x) (k x))
    (hk_ge : ∀ x : V, ((Fintype.card V : ℝ) + 1) / 2 ≤ (k x : ℝ))
    (hno3 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 3 ∧ cycleObstructionCount H c p = 2)
    (hno4 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    (v : V) :
    ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      IsHCycle H c p ∧ p.length = 4 ∧ v ∈ p.support :=
  (exists_walk_self_isHCycle_iff_exists_mem_support H c v 4).mp
    (exists_isHCycle_length_four hH c hn4 hk_part hk_ge hno3 hno4 v)

end UnifiedFourHCycle

/-! ### Specialization to Properly Colored Cycles of Length $4$ -/

section ProperFourCycleCorollary

/-- Every vertex `v` of an edge-colored complete graph `(⊤ : SimpleGraph V)` of order `n ≥ 4`
satisfying `(n + 1) / 2 ≤ c.colorDegree x` at every vertex `x` lies on a properly edge-colored
cycle of length `4`. -/
theorem exists_isProperlyColoredCycle_length_four {V C : Type*} [Fintype V]
    (c : TopEdgeLabeling V C) (hn4 : 4 ≤ Fintype.card V)
    (hdeg : ∀ x : V, ((Fintype.card V : ℝ) + 1) / 2 ≤ (c.colorDegree x : ℝ)) (v : V) :
    ∃ p : (⊤ : SimpleGraph V).Walk v v, p.IsProperlyColoredCycle c ∧ p.length = 4 := by
  let H : Digraph C := (⊤ : SimpleGraph C).toDigraph
  have hk_part : ∀ x : V, IsCompleteKPartite (kotzigGraph H c x) (c.colorDegree x) := by
    intro x
    have _ : Finite ((⊤ : SimpleGraph V).incidenceSet x) := Set.toFinite _
    exact (isCompleteKPartite_iff_eq_completePartiteNumber
      (kotzigGraph_toDigraph_top_isCompleteMultipartite c x)).mpr
        (completePartiteNumber_kotzigGraph_toDigraph_top c x).symm
  have hno3 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 3 ∧ cycleObstructionCount H c p = 2 := by
    rintro ⟨u, p, _, hlen, hcnt⟩
    exact cycleObstructionCount_toDigraph_top_ne_two_of_length_three c p hlen hcnt
  have hno4 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3 := by
    rintro ⟨u, p, _, hlen, hcnt⟩
    exact cycleObstructionCount_toDigraph_top_ne_three_of_length_four c p hlen hcnt
  obtain ⟨p, hp, hlen⟩ :=
    exists_isHCycle_length_four isSymmetric_toDigraph_top c hn4 hk_part hdeg hno3 hno4 v
  exact ⟨p, (isHCycle_toDigraph_top_iff c p).mp hp, hlen⟩

/-- Natural-number color-degree inequality form of `exists_isProperlyColoredCycle_length_four`. -/
theorem exists_isProperlyColoredCycle_length_four_of_nat {V C : Type*} [Fintype V]
    (c : TopEdgeLabeling V C) (hn4 : 4 ≤ Fintype.card V)
    (hdeg : ∀ x : V, Fintype.card V + 1 ≤ 2 * c.colorDegree x) (v : V) :
    ∃ p : (⊤ : SimpleGraph V).Walk v v, p.IsProperlyColoredCycle c ∧ p.length = 4 := by
  refine exists_isProperlyColoredCycle_length_four c hn4 (fun x ↦ ?_) v
  rw [div_le_iff₀ (two_pos : (0 : ℝ) < 2)]
  have hcast : ((Fintype.card V + 1 : ℕ) : ℝ) ≤ ((2 * c.colorDegree x : ℕ) : ℝ) :=
    Nat.cast_le.mpr (hdeg x)
  simpa [Nat.cast_mul, mul_comm] using hcast

/-- Support-membership formulation of `exists_isProperlyColoredCycle_length_four`. -/
theorem exists_isProperlyColoredCycle_length_four_mem_support {V C : Type*} [Fintype V]
    (c : TopEdgeLabeling V C) (hn4 : 4 ≤ Fintype.card V)
    (hdeg : ∀ x : V, ((Fintype.card V : ℝ) + 1) / 2 ≤ (c.colorDegree x : ℝ)) (v : V) :
    ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsProperlyColoredCycle c ∧ p.length = 4 ∧ v ∈ p.support := by
  obtain ⟨p, hp, hlen⟩ := exists_isProperlyColoredCycle_length_four c hn4 hdeg v
  exact ⟨v, p, hp, hlen, Walk.start_mem_support p⟩

end ProperFourCycleCorollary

end Papers.arxiv_2207_01699
