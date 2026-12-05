module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony V. Petyuk, "On
   word-representability of simplified de Bruijn graphs", arXiv:2210.14762,
   https://arxiv.org/abs/2210.14762. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14762.AppendixCert

/-!
# Section 3 (Part 2) and Section 4: `S(3, k)` (`k ≥ 3`), Conjecture 1, and Problem 1

This module combines Lemma 7 (`lemma_exists_semiTransitive_with_source`), the soundness theorem
`RefutationTree.sound`, and the kernel-verified 100-line Appendix proof certificate
`checkTree_appendixRefutationTree` to establish:

- `theorem_S_not_wordRepresentable`: the 17-vertex induced subgraph $S$ of $S(3, 3)$ (Figure 2) is
  non-word-representable.
- `theorem_S33_not_wordRepresentable`: $S(3, 3)$ is non-word-representable.
- `theorem_S3k_not_wordRepresentable` (**Theorem 5**, ): $S(3, k)$ is
  non-word-representable for every `k ≥ 3`.

It also records the paper's two open statements from Section 4 as `Prop` definitions:

- `conjecture_nonWordRepresentable` (Conjecture 1): $S(n, k)$ is non-word-representable for all
  $n \ge 4$ and $k \ge 3$.
- `problem_minimalInducedSubgraph` (Problem 1): whether the 17-vertex graph $S$ is a minimum-order
  non-word-representable induced subgraph of $S(3, 3)$.
-/

namespace Papers.arxiv_2210_14762

public section

/-- The 17-vertex induced subgraph `S` of `S(3, 3)` (Figure 2) is non-word-representable
(Section 3 & Appendix). -/
theorem theorem_S_not_wordRepresentable : ¬ graphS.IsWordRepresentable := by
  intro hrep
  obtain ⟨D, hD, hsrc⟩ := lemma_exists_semiTransitive_with_source hrep 12
  exact RefutationTree.sound hD (initSource13Arcs_sound hD.isOrientationOf hsrc)
    appendixRefutationTree checkTree_appendixRefutationTree

/-- $S(3, 3)$ is non-word-representable, as it contains `graphS` as an induced subgraph
(Figure 2, Section 3). -/
theorem theorem_S33_not_wordRepresentable :
    ¬ (simplifiedDeBruijnGraph 3 3).IsWordRepresentable := fun h ↦
  theorem_S_not_wordRepresentable (h.of_embedding graphSEmbeddingS33)

/-- **Theorem 5** (, Section 3): the simplified de Bruijn graph $S(3, k)$ is
non-word-representable for any `k ≥ 3`. -/
theorem theorem_S3k_not_wordRepresentable {k : ℕ} (hk : 3 ≤ k) :
    ¬ (simplifiedDeBruijnGraph 3 k).IsWordRepresentable := fun h ↦
  theorem_S33_not_wordRepresentable (h.of_embedding (simplifiedDeBruijnGraphEmbedding hk))

/-- **Conjecture 1** (Section 4, open): $S(n, k)$ is non-word-representable for all $n \ge 4$
and $k \ge 3$. -/
def conjecture_nonWordRepresentable : Prop :=
  ∀ n k : ℕ, 4 ≤ n → 3 ≤ k → ¬ (simplifiedDeBruijnGraph n k).IsWordRepresentable

/-- **Problem 1** (Section 4, open): whether the 17-vertex graph $S$ of Figure 2 is a minimal
(by number of vertices) non-word-representable induced subgraph of $S(3, 3)$, i.e., every induced
subgraph of $S(3, 3)$ on strictly fewer than 17 vertices is word-representable. -/
def problem_minimalInducedSubgraph : Prop :=
  ∀ U : Finset (DeBruijnVertex (Fin 3) 3),
    U.card < 17 → ((simplifiedDeBruijnGraph 3 3).induce (U : Set _)).IsWordRepresentable

end

end Papers.arxiv_2210_14762
