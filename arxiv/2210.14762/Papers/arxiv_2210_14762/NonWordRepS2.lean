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

public import Papers.arxiv_2210_14762.Defs
public import Papers.arxiv_2210_14762.SemiTransitive

/-!
# Section 3 (Part 1): Non-Word-Representability of `S(2, k)` for `k ≥ 3`

This module formalizes Figure 1 and Theorem 4 of Petyuk, *On word-representability of simplified
de Bruijn graphs* (arXiv:2210.14762):

- `wheelFiveEmbeddingS23` exhibits the wheel graph $W_5$ as an induced subgraph of $S(2, 3)$ on
  the six vertices `01` (hub) and `00 - 20 - 12 - 11 - 10` (5-cycle rim), matching Figure 1.
- `theorem_S23_not_wordRepresentable` deduces that $S(2, 3)$ is non-word-representable.
- `theorem_S2k_not_wordRepresentable` (Theorem 4) deduces by induced-subgraph monotonicity
  (`simplifiedDeBruijnGraphEmbedding`) that $S(2, k)$ is non-word-representable for every `k ≥ 3`.
-/

namespace Papers.arxiv_2210_14762

public section

/-- The six vertices of Figure 1 mapping `Option (Fin 5)` into `DeBruijnVertex (Fin 3) 2`:
hub `none ↦ 01`, rim `0 ↦ 00`, `1 ↦ 20`, `2 ↦ 12`, `3 ↦ 11`, `4 ↦ 10`. -/
def wheelFiveVertex : Option (Fin 5) → DeBruijnVertex (Fin 3) 2
  | none => DeBruijnVertex.mk [0, 1] rfl
  | some 0 => DeBruijnVertex.mk [0, 0] rfl
  | some 1 => DeBruijnVertex.mk [2, 0] rfl
  | some 2 => DeBruijnVertex.mk [1, 2] rfl
  | some 3 => DeBruijnVertex.mk [1, 1] rfl
  | some 4 => DeBruijnVertex.mk [1, 0] rfl

/-- Figure 1: induced subgraph embedding of the wheel graph $W_5$ into $S(2, 3)$. -/
def wheelFiveEmbeddingS23 :
    SimpleGraph.wheelGraph 5 ↪g simplifiedDeBruijnGraph 2 3 where
  toFun := wheelFiveVertex
  inj' := by
    decide
  map_rel_iff' := by
    decide

/-- Evaluating `wheelFiveEmbeddingS23` on a vertex of $W_5$. -/
@[simp]
lemma wheelFiveEmbeddingS23_apply (v : Option (Fin 5)) :
    wheelFiveEmbeddingS23 v = wheelFiveVertex v := by
  rfl

/-- $S(2, 3)$ is non-word-representable, as it contains $W_5$ as an induced subgraph
(Figure 1, Section 3). -/
theorem theorem_S23_not_wordRepresentable :
    ¬ (simplifiedDeBruijnGraph 2 3).IsWordRepresentable := fun h ↦
  not_isWordRepresentable_wheelGraph_five (h.of_embedding wheelFiveEmbeddingS23)

/-- **Theorem 4** (Section 3): the simplified de Bruijn graph $S(2, k)$ is non-word-representable
for any `k ≥ 3`. -/
theorem theorem_S2k_not_wordRepresentable {k : ℕ} (hk : 3 ≤ k) :
    ¬ (simplifiedDeBruijnGraph 2 k).IsWordRepresentable := fun h ↦
  theorem_S23_not_wordRepresentable (h.of_embedding (simplifiedDeBruijnGraphEmbedding hk))

end

end Papers.arxiv_2210_14762
