# Dilation-Two Embedding of Particular Sub-Quadtrees into Crossed Cubes (`arXiv:2208.11172`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes all definitions, lemmas, and theorems of Aymen Takie Eddine Selmi,
Mohamed Faouzi Zerarka, and Abdelhakim Cheriet, *Dilation two embedding one-by-one particular
sub-quadtree into M-dimentional crossed cubes* (`arXiv:2208.11172`), unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Dilation two embedding one-by-one particular sub-quadtree into M-dimentional crossed cubes*
- **Author(s)**: Aymen Takie Eddine Selmi, Mohamed Faouzi Zerarka, Abdelhakim Cheriet
- **Copyright**: Copyright © 2022 Aymen Takie Eddine Selmi, Mohamed Faouzi Zerarka, Abdelhakim Cheriet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.11172 (`arXiv:2208.11172v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

For each height `n : ℕ`, the particular sub-quadtree `PQT_n` is the complete ternary rooted tree
of `n` levels (`(3^n - 1) / 2` vertices), obtained from the quadtree `QT_n` (`(4^n - 1) / 3`
vertices) by deleting every leftmost child. The target host network is the `m`-dimensional
crossed cube `CQ_m` (`SimpleGraph.crossedCubeGraph m` from `PaperLib`), with target dimension
`dimCQ n = ⌈log₂((3^n - 1) / 2)⌉` for `n ≤ 8` (matching Tables 1–5; `main.tex:231` omits the
ceiling brackets in the displayed formula) and `dimCQ n = 2(n - 8) + 12` for `n > 8`.

The formalization constructs an explicit one-to-one ("one-by-one") graph embedding
`pqtEmbedding n : GraphEmbedding (pqtGraph n) (crossedCubeGraph (dimCQ n))` for every `n : ℕ`
with route dilation at most `2` (and exact dilation `2` for every `n ≥ 2`), combining:

- A uniform `+2`-dimensional inductive lift `liftPQTEmbeddingTwo` mapping root `0 ↦ 00 0^m` and
  child subtrees `01, 02, 03` into `01 CQ_m, 10 CQ_m, 11 CQ_m`.
- An explicit `121`-vertex dilation-`2` packing `embedPQT5 : PQT_5 ↪ CQ_7` using eight `PQT_3`
  copies in the eight `CQ_4` blocks plus `17` skeleton vertices, leaving `0000001` unused.
- An explicit `31`-block dilation-`2` packing `embedPQT8 : PQT_8 ↪ CQ_12` placing all `27`
  sub-`PQT_5` subtrees into pairwise disjoint sub-`CQ_7` blocks (utilizing the free `0000001`
  slot in nine of those blocks for level-2 vertices).

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2208_11172.Defs` | Complete `k`-ary rooted trees `karyTreeGraph`, `QT_n`, `PQT_n`, tree proofs, `subPQT5Embedding`, `InSubCQ`, `GraphEmbedding`, `embeddingDilation`, and `dimCQ`. |
| `Papers.arxiv_2208_11172.CrossedCubeLift` | Bit-concatenation embeddings into `SimpleGraph.crossedCubeGraph` and the `+2` lift `liftPQTEmbeddingTwo`. |
| `Papers.arxiv_2208_11172.EmbedPQT5` | Small base embeddings `embedPQT0`–`embedPQT4` and the `121`-vertex dilation-`2` embedding `embedPQT5` (`PQT_5 ↪ CQ_7`). |
| `Papers.arxiv_2208_11172.EmbedPQT8` | `31`-block dilation-`2` embedding `embedPQT8` (`PQT_8 ↪ CQ_12`) with disjoint sub-`CQ_7` containment for all `27` sub-`PQT_5` subtrees. |
| `Papers.arxiv_2208_11172.Main` | Unified family `pqtEmbedding`, Lemmas 1–4, Theorems 1–2, table discrepancy witnesses/repairs, and concrete instances. |
| `Papers.arxiv_2208_11172` | Root export module. |

## Main Results

All declarations live in `namespace Papers.arxiv_2208_11172`.

| Source Item (`main.tex`) | Lean Declaration |
| :--- | :--- |
| Definition 01 (`main.tex:186-189`) | `qtGraph`, `card_qtVertex`, `pqtGraph`, `card_pqtVertex`, `pqtGraph_isTree`, `pqtToQT`, `subPQT5Embedding` |
| Definition 02 (`main.tex:190-200`) | `hypercube` (`SimpleGraph.hypercubeGraph`), `crossedCube` (`SimpleGraph.crossedCubeGraph`), `InSubCQ` |
| Definition 03 (`main.tex:180, 202-204`) | `GraphEmbedding`, `GraphEmbedding.route_edge_injective`, `GraphEmbedding.HasRouteDilationLe`, `embeddingDilation` |
| Section 3.1 (`main.tex:227-233`) | `dimCQ`, `card_pqtVertex_le_two_pow_dimCQ` |
| Lemma 1 (`main.tex:304-305`) | `lemma_1` (`n < 5` injective vertex embedding `PQT_n ↪ CQ_{dimCQ n}`) |
| Lemma 2 (`main.tex:370`) | `lemma_2` (`n = 5` injective vertex embedding `PQT_5 ↪ CQ_7`) |
| Theorem 1 (`main.tex:434`) | `theorem_1` (`n > 5` injective vertex embedding `PQT_n ↪ CQ_{dimCQ n}`) |
| Lemma 3 (`main.tex:590-591`) | `lemma_3` (`n < 5` dilation-`2` edge embedding, exact dilation `2` for `2 ≤ n < 5`) |
| Lemma 4 (`main.tex:630-631`) | `lemma_4` (`n ≥ 5` dilation-`2` routing of every sub-`PQT_5` inside a disjoint sub-`CQ_7`) |
| Theorem 2 (`main.tex:683`) | `theorem_2` (`n > 5` dilation-`2` edge embedding with exact dilation `2`) |
| Unified corollary (all `n : ℕ`) | `pqtEmbedding`, `pqt_dilation_two_embedding`, `pqt_embedding_concrete_instances` |

## Upstream Dependencies Reused

- `PaperLib.Combinatorics.SimpleGraph.CrossedCube`: `SimpleGraph.pairRelated`, `SimpleGraph.crossedCubeGraph`, `SimpleGraph.crossedCubeNbr`, `SimpleGraph.crossedCubeGraph_adj_iff_dim_char`, `SimpleGraph.crossedCubeGraph_adj_iff_exists_nbr`, `SimpleGraph.crossedCubeNbr_adj`.
- `PaperLib.Combinatorics.SimpleGraph.HammingGraph`: `SimpleGraph.hypercubeGraph`.
- `Mathlib.Combinatorics.SimpleGraph.*`: `SimpleGraph.Walk`, `SimpleGraph.IsTree`, `SimpleGraph.edist`, `SimpleGraph.dist`, `SimpleGraph.Embedding`.

## Formalization Notes

All six main claims of `arXiv:2208.11172` (Lemmas 1–4 and Theorems 1–2) hold unconditionally and
are proved in full. During verification of the explicit routing examples in Tables 7 and 9
against Definition 02 (`SimpleGraph.pairRelated`), several individual path steps in the proof
tables turned out not to be edges of the crossed cube; none of these affect the truth of
Lemmas 1–4 or Theorems 1–2, and each is accompanied by a verified counterexample and valid
crossed-cube routing:

1. **Table 7, Row A2 (`main.tex:643`, `arXiv:2208.11172`, `CQ_7`)**: The displayed length-`2`
   path `0000000 - 0010000 - 1010000` uses the non-edge `0010000 - 1010000` (at differing bit
   `d = 6`, the lower pair `(5, 4) = (0, 1)` is not pair-related to `(0, 1)`). Formally
   disproved by `Papers.arxiv_2208_11172.table7_rowA2_not_adj`; the valid length-`2` path
   `0000000 - 1000000 - 1010000` between the same endpoints is verified in
   `Papers.arxiv_2208_11172.table7_rowA2_repaired_path`.
2. **Table 7, Row B3 (`main.tex:647`, `arXiv:2208.11172`, `CQ_7`)**: The printed endpoints
   `0010010 - 0110000` are not adjacent in `CQ_7` (verified in
   `Papers.arxiv_2208_11172.table7_rowB3_not_adj`); replacing the first vertex with the node
   `0010000` from rows B1–B2 yields the valid edge `0010000 - 0110000`
   (`Papers.arxiv_2208_11172.table7_rowB3_repaired_adj`).
3. **Table 7, Rows D2–D3 (`main.tex:652-653`, `arXiv:2208.11172`, `CQ_7`)**: The step
   `1010010 - 0010010` fails pair-relatedness on bits `(5, 4) = (0, 1)` at `d = 6`
   (`Papers.arxiv_2208_11172.table7_rowD2_not_adj`). Our `EmbedPQT5` construction instead
   assigns `PQT_5 ↪ CQ_7` via eight XOR-coupled `PQT_3 ↪ CQ_4` blocks plus `17` skeleton
   vertices, verifying every edge step directly in `CQ_7`.
4. **Table 9, Row E2 (`main.tex:750`, `arXiv:2208.11172`, `CQ_12`)**: The displayed length-`2`
   path `001011000000 - 001011010000 - 001010010000` uses the non-edge
   `001011010000 - 001010010000` (pair `(5, 4) = (0, 1)` at `d = 6`; verified in
   `Papers.arxiv_2208_11172.table9_rowE2_not_adj`). The valid length-`2` path
   `001011000000 - 001010000000 - 001010010000` between the same endpoints is verified in
   `Papers.arxiv_2208_11172.table9_rowE2_repaired_path`.
