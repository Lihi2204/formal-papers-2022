module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Chudnovsky, Paul Seymour, "Proof of a
   conjecture of Plummer and Zha", arXiv:2201.11505, https://arxiv.org/abs/2201.11505, DOI:
   https://doi.org/10.1002/jgt.22926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11505.Growing

/-!
# Counterexamples to Discrepancies in the Source Text

Compiling Lean 4 counterexamples documenting two compiled-source discrepancies in Maria Chudnovsky
and Paul Seymour, *Proof of a conjecture of Plummer and Zha* (`arXiv:2201.11505v2`), corresponding
to `README.md#formalization-notes`:

1. **Theorem 2.1 (`main.tex`, lines 231 & 234)**: the first two bullets print $v \in V(G) \setminus
   V(G)$ (the empty set) instead of $v \in V(G) \setminus V(H)$. On $G = \mathcal{P}$ and
   $H = \mathcal{P}^1$ (deleting `((0 : Fin 5), true)`), $G$ is a finite pentagraph with no clique
   cutset, $V(H) \neq V(G)$, and $|V(H)| = 9 \ge 3$, yet all three bullets of the literal statement
   fail (`erratum_growing_literal_false`).
2. **Theorem 2.3 (`main.tex`, line 345)**: the proof asserts that $(9, 10)$ is the only pair of
   vertices of $\mathcal{P}^0$ at distance greater than $2$. In fact, because the Petersen graph has
   girth $5$, deleting edge $(9, 10)$ leaves $\operatorname{dist}(9, 10) = 4$, so $\mathcal{P}^0$
   has five unordered pairs at distance greater than $2$: four pairs at distance $3$ ($\{9, 3\}$,
   $\{9, 7\}$, $\{10, 1\}$, $\{10, 5\}$) and one pair at distance $4$ ($\{9, 10\}$)
   (`erratum_petersenZero_not_unique_far_pair`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2201_11505

open SimpleGraph

/-- The Petersen graph does not admit a clique cutset (every clique has size at most $2$, while
`petersenGraph` is $3$-vertex-connected). -/
theorem not_hasCliqueCutset_petersenGraph : ¬ HasCliqueCutset petersenGraph := by
  intro hcut
  rw [hasCliqueCutset_iff] at hcut
  rcases hcut with ⟨X, hX⟩
  rw [isCliqueCutset_iff] at hX
  rcases hX with ⟨hcl, hdisc⟩
  have hle2 : X.encard ≤ 2 := by
    by_cases hpair : ∀ a ∈ X, ∀ b ∈ X, a = b
    · rcases Set.eq_empty_or_nonempty X with rfl | ⟨a, ha⟩
      · simp
      · have hsub : X ⊆ ({a} : Set (Fin 5 × Bool)) :=
          fun b hb ↦ Set.mem_singleton_iff.mpr (hpair b hb a ha)
        exact (Set.encard_le_encard hsub).trans (by simp)
    · push Not at hpair
      rcases hpair with ⟨a, ha, b, hb, hab⟩
      have hsub : X ⊆ ({a, b} : Set (Fin 5 × Bool)) := fun z hz ↦ by
        rcases isPentagraph_petersenGraph.eq_or_eq_or_eq_of_isClique hcl ha hb hz
          with h1 | h2 | h3
        · exact absurd h1 hab
        · simp [h2]
        · simp [h3]
      exact (Set.encard_le_encard hsub).trans (by rw [Set.encard_pair hab])
  have hlt3 : X.encard < 3 := lt_of_le_of_lt hle2 (by decide)
  exact hdisc ((isVertexConnected_iff.mp isVertexConnected_three_petersenGraph).2 hlt3)

/-- **Counterexample to the literal wording of Theorem 2.1 (`main.tex`, lines 231 & 234)**:
taking $G = \mathcal{P}$ and $V_H = V(\mathcal{P}) \setminus \{(0, \text{true})\}$ (so
$G[V_H] = \mathcal{P}^1$), $G$ is a finite pentagraph with no clique cutset, $V_H \neq V(G)$, and
$|V_H| \ge 3$, yet all three bullets fail when bullets 1–2 quantify over $v \in V(G) \setminus V(G)$
(i.e. `v ∈ (Set.univ \ Set.univ)`). -/
theorem erratum_growing_literal_false :
    let V_H : Set (Fin 5 × Bool) := {x | x ≠ ((0 : Fin 5), true)}
    IsPentagraph petersenGraph ∧ ¬ HasCliqueCutset petersenGraph ∧
      V_H ≠ Set.univ ∧ 3 ≤ V_H.ncard ∧
      ¬ ((∃ v ∈ (Set.univ \ Set.univ : Set (Fin 5 × Bool)),
            3 ≤ {u ∈ V_H | petersenGraph.Adj v u}.ncard) ∨
         (∃ s ∈ V_H, ∃ t ∈ V_H, s ≠ t ∧ ¬ petersenGraph.Adj s t ∧
            ∃ v ∈ (Set.univ \ Set.univ : Set (Fin 5 × Bool)),
              {u ∈ V_H | petersenGraph.Adj v u} = {s, t}) ∨
         (∀ v ∉ V_H, {u ∈ V_H | petersenGraph.Adj v u}.ncard ≤ 1)) := by
  dsimp only
  set V_H : Set (Fin 5 × Bool) := {x | x ≠ ((0 : Fin 5), true)}
  refine ⟨isPentagraph_petersenGraph, not_hasCliqueCutset_petersenGraph, ?_, ?_, ?_⟩
  · intro h
    have : ((0 : Fin 5), true) ∈ V_H := h ▸ Set.mem_univ _
    exact this rfl
  · have hsub : ({((0 : Fin 5), false), ((1 : Fin 5), false), ((2 : Fin 5), false)} :
        Set (Fin 5 × Bool)) ⊆ V_H := by
      rintro x (rfl | rfl | rfl) <;> decide
    have hcard : ({((0 : Fin 5), false), ((1 : Fin 5), false), ((2 : Fin 5), false)} :
        Set (Fin 5 × Bool)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton] <;> decide
    exact hcard ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  · rintro (⟨v, hv, _⟩ | ⟨_, _, _, _, _, _, v, hv, _⟩ | hle1)
    · exact hv.2 hv.1
    · exact hv.2 hv.1
    · have hv_not : ((0 : Fin 5), true) ∉ V_H := fun h ↦ h rfl
      have h3 : 3 ≤ {u ∈ V_H | petersenGraph.Adj ((0 : Fin 5), true) u}.ncard := by
        have hsub : ({((0 : Fin 5), false), ((2 : Fin 5), true), ((3 : Fin 5), true)} :
            Set (Fin 5 × Bool)) ⊆ {u ∈ V_H | petersenGraph.Adj ((0 : Fin 5), true) u} := by
          rintro x (rfl | rfl | rfl) <;> exact ⟨by decide, by decide⟩
        have hcard : ({((0 : Fin 5), false), ((2 : Fin 5), true), ((3 : Fin 5), true)} :
            Set (Fin 5 × Bool)).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
            Set.ncard_singleton] <;> decide
        exact hcard ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
      have h1 := hle1 ((0 : Fin 5), true) hv_not
      omega

/-- **Counterexample to the uniqueness claim in the proof of Theorem 2.3 (`main.tex`, line 345)**:
in $\mathcal{P}^0$ (`petersenZero`, obtained by deleting the edge between `(0, false)` and
`(0, true)` corresponding to vertices `9` and `10` in Figure 1), there is no single unordered
pair `{a, b}` accounting for all vertex pairs at distance greater than $2$; in particular, both
`((0, false), (0, true))` (at distance $4$) and `((0, false), (2, true))` (at distance $3$) have
`2 < petersenZero.edist u v`, and in fact five distinct unordered pairs have distance greater than
$2$ (four at distance $3$ and one at distance $4$). -/
theorem erratum_petersenZero_not_unique_far_pair :
    IsPentagraph petersenZero ∧
      ¬ ∃ a b : Fin 5 × Bool, ∀ u v : Fin 5 × Bool,
        2 < petersenZero.edist u v → s(u, v) = s(a, b) := by
  refine ⟨isPentagraph_petersenZero, ?_⟩
  rintro ⟨a, b, huniq⟩
  have h1 : 2 < petersenZero.edist ((0 : Fin 5), false) ((0 : Fin 5), true) :=
    (two_lt_edist_petersenZero_iff _ _).mpr (by simp)
  have h2 : 2 < petersenZero.edist ((0 : Fin 5), false) ((2 : Fin 5), true) :=
    (two_lt_edist_petersenZero_iff _ _).mpr (by simp)
  have heq : s(((0 : Fin 5), false), ((0 : Fin 5), true)) =
      s(((0 : Fin 5), false), ((2 : Fin 5), true)) :=
    (huniq _ _ h1).trans (huniq _ _ h2).symm
  exact absurd heq (by decide)

end Papers.arxiv_2201_11505
