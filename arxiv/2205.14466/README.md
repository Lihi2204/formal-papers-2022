# Ramsey-type problems on induced covers and induced partitions toward the Gyárfás–Sumner conjecture (`arXiv:2205.14466`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper by Shuya Chiba and Michitaka Furuya, *"Ramsey-type problems on induced covers and induced partitions toward the Gyárfás–Sumner conjecture"*, `arXiv:2205.14466v2` (*Journal of Graph Theory*, 2024, `DOI: https://doi.org/10.1002/jgt.23124`).

## Formalization Notes

1. **Full `arXiv:2205.14466v2` alignment**:
   - All lemmas, propositions, claims, and main theorems match `arXiv:2205.14466v2`:
     - **Lemma 2.3** (`lem_2_indstar`, `lem_2_indstar_union`, `lem_2_indstar_exists_partition` in [`InducedStar.lean`](Papers/arxiv_2205_14466/InducedStar.lean)) is formalized in full generality for integers $n \ge m \ge 3$ with local $K_m$-freeness on $G[\{x\} \cup X]$ and bound $\xi_{n, m-2}$.
     - **Claim 3.2** (`cl2_rev_1_one`, `cl2_rev_1_two` in [`InducedSP.lean`](Papers/arxiv_2205_14466/InducedSP.lean)) formalizes the bounded-layer-interval induced star cover and partition bounds $|X_i|\,c_1(n, 2(i'-i))$ and $|X_i|\,c_2(n, 2(i'-i))$.
     - **Claim 3.5** (`h₀_le_two`, `sum_card_Iset_le_h₀`, `sum_card_Iset_le` in [`LayerDecomp.lean`](Papers/arxiv_2205_14466/LayerDecomp.lean)) formalizes the `v2` bounds $h_0 \le 2$, $\sum_{1 \le h \le h_0} |I_h| \le 2(n+1)$, and $\sum_{1 \le h \le h_0 + 1} |I_h| \le 4n + 3$.
     - **Claim 3.8** (`cl2_5_one`–`cl2_5_four` in [`InducedSP.lean`](Papers/arxiv_2205_14466/InducedSP.lean)) formalizes the exact `v2` bounds $2\nu\,c_1(n, 4n+4)$, $c_1(n, 8n+4)$, $2\nu\,c_2(n, 4n+4)$, and $c_2(n, 8n+4)$, together with the tightened $\{F^{(4)}_n, F^{(5)}_n\}$-free variant `cl2_5_three_of_F4_F5` ($2\,c_2(n, 4n+4)$, avoiding $F^{(3)}_n$-freeness in Proposition 3.1(ii)).

2. **Bounded-eccentricity variants and historical preprint-revision note**:
   - Lemma 2.1 and Proposition 2.4 rely on BFS layering from a chosen root vertex and therefore hold under the weaker hypothesis $\exists x_0,\, {\rm ecc}_H(x_0) \le l_0$. The formalization proves these bounded-eccentricity versions directly in [`DominationLemma.lean`](Papers/arxiv_2205_14466/DominationLemma.lean) (`furuya_domination_le_of_exists_ecc_le`) and [`LayerDecomp.lean`](Papers/arxiv_2205_14466/LayerDecomp.lean) (`prop_indstar_one_of_exists_ecc_le`, `prop_indstar_two_of_exists_ecc_le`), and deduces the diameter-hypothesis statements (`furuya_domination_le`, `prop_indstar_one`, `prop_indstar_two`) from them.
   - In an earlier preprint revision, intermediate steps wrote ${\rm diam}(H) \le {\rm ecc}_H(x_0)$ (resolved in `arXiv:2205.14466v2` via Claim 3.2 using ${\rm diam}(G_h) \le 2\,{\rm ecc}_{G_h}(u_h)$). As a historical check, `Papers.arxiv_2205_14466.errata_diam_gt_bfsEcc_path3` in [`Main.lean`](Papers/arxiv_2205_14466/Main.lean) verifies on $P_3$ (`pathGraph 3`) rooted at `1` that `bfsEcc (pathGraph 3) 1 = 1 < 2 ≤ (pathGraph 3).diam`.

## Source & Attribution

- **Title**: *Ramsey-type problems on induced covers and induced partitions toward the Gyárfás–Sumner conjecture*
- **Author(s)**: Shuya Chiba, Michitaka Furuya
- **Copyright**: Copyright © 2024 Shuya Chiba, Michitaka Furuya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.14466 (`arXiv:2205.14466v2`); DOI: https://doi.org/10.1002/jgt.23124; Journal of Graph Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All headline theorems, propositions, claims, and lemmas of `arXiv:2205.14466v2` are formalized in `Papers.arxiv_2205_14466` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including Conjecture 1 and its equivalence to the Gyárfás–Sumner conjecture (`chibaFuruyaGSConjecture_iff_gyarfasSumnerConjecture`), Lemma 2.1 (`furuya_domination_le`), Lemma 2.2 (`lem_path_chibounded`), Lemma 2.3 (`lem_2_indstar`), Proposition 2.4 (`prop_indstar_one`, `prop_indstar_two`), Claims 3.1–3.8, Propositions 3.1–3.2, Remark 1 (isometric path versions), Lemmas 4.1–4.2, and Theorems 1.1, 5.1, and 5.2 (`mainthm`, `mainthm_cor`, `mainthm_3`). The standalone theorems `mainthm_cor_i` and `mainthm_cor_ii` generalize Theorem 5.1(i)–(ii) by omitting the finiteness and connectedness hypotheses on $\mathcal{H}$ (which are only required for parts (iii)–(iv) and are retained on the bundled theorem `mainthm_cor`).

## Section-to-Module Map

| Paper section / result | Lean module (`Papers/arxiv_2205_14466/`) | Summary of formalized content |
|:--- |:--- |:--- |
| Section 1 (Conjecture 1) | [`Defs.lean`](Papers/arxiv_2205_14466/Defs.lean) | `FinGraph`, `IsFamilyFree`, `GraphFamilyLE`, `(P-μ)`, Conjecture 1 equivalence (`chibaFuruyaGSConjecture_iff_gyarfasSumnerConjecture`), induced/isometric star/path/SP sets, and the invariants `inspc`, `inspp`, `insc`, `insp`, `inpc`, `inpp`, `ispc`, `ispp`. |
| Section 1 (Figure 1, forbidden graphs) | [`ForbiddenGraphs.lean`](Papers/arxiv_2205_14466/ForbiddenGraphs.lean) | $\chi(G) \le 2\,\mathrm{inspc}(G)$, cover/partition inequalities, subadditivity, disjoint-sum additivity, and forbidden graphs $K^*_n$, $S^*_n$, $\tilde{S}_n$, $F^{(1)}_n$–$F^{(5)}_n$ with containment relations. |
| Section 2 (Lemma 2.1) | [`DominationLemma.lean`](Papers/arxiv_2205_14466/DominationLemma.lean) | Recursive sequence $\alpha_{n,h}$ and Furuya's Ramsey domination bound for bounded-eccentricity and bounded-diameter $\{K^*_n, S^*_n\}$-free graphs. |
| Section 2 (Lemmas 2.2–2.3) | [`InducedStar.lean`](Papers/arxiv_2205_14466/InducedStar.lean) | `graphF1IsoSubdividedStar`, CSS specialization `lem_path_chibounded`, $\xi_{n,i}$, and full neighborhood induced-star partition bound `lem_2_indstar` ($n \ge m \ge 3$, local $K_m$-freeness). |
| Section 2–3 (Proposition 2.4; Claims 3.1, 3.3–3.5) | [`LayerDecomp.lean`](Papers/arxiv_2205_14466/LayerDecomp.lean) | `prop_indstar_{one,two}` (and bounded-eccentricity variants), BFS layers, Claim 3.1, greedy geodesic path decomposition `LayerDecomp`, Claims 3.3–3.5 ($h_0 \le 2$, $\sum |I_h| \le 4n + 3$), and $K_{1,n} \le_{\mathrm{ind}} F^{(3)}_n$. |
| Section 3 (Claims 3.2, 3.6–3.8; Propositions 3.1–3.2; Remark 1) | [`InducedSP.lean`](Papers/arxiv_2205_14466/InducedSP.lean) | Claim 3.2 (`cl2_rev_1_{one,two}`), Claims 3.6–3.8, isometric-path SP-covers/partitions, Proposition 3.1, Proposition 3.2, and isometric path bounds `ispc`/`ispp`. |
| Section 4 (Lemma 4.1) | [`LowerBoundsComplete.lean`](Papers/arxiv_2205_14466/LowerBoundsComplete.lean) | Exact cover/partition formulas for $K_n$, $S^*_n$, $\tilde{S}_n$, $K_{1,n}$, and $P_n$ ($n \ge 2$). |
| Section 4 (Lemma 4.2) & Section 5 | [`LowerBoundsPath.lean`](Papers/arxiv_2205_14466/LowerBoundsPath.lean) | Path-chain graphs $H^{(1)}_{m,n}$–$H^{(5)}_{m,n}$, Lemma 4.2 lower bounds, and bounded-order induced embeddings into $F^{(1)}_n$–$F^{(5)}_n$. |
| Section 5 (Theorems 1.1, 5.1, 5.2) | [`Main.lean`](Papers/arxiv_2205_14466/Main.lean) | Theorems 1.1, 5.1, and 5.2, concrete `n = 4` / $K_{3,3}$ non-vacuity checks, and `pathGraph 3` eccentricity witness. |
| Formalization notes | `## Formalization Notes` | Summarizes `arXiv:2205.14466v2` alignment, bounded-eccentricity variants, and the historical `diam ≤ ecc` note. |
