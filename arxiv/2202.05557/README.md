# Polynomial Bounds for Chromatic Number. V. Excluding a Tree of Radius Two and a Complete Multipartite Graph

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alex Scott and Paul Seymour, *Polynomial bounds for chromatic number. V. Excluding a tree of radius two and a complete multipartite graph* (`arXiv:2202.05557v2` / staged source `main.tex`, published in *Journal of Combinatorial Theory, Series B* **164** (2024), 483–501, DOI `10.1016/j.jctb.2023.10.004`).

All definitions, lemmas, and theorems of the paper—including the main theorem (`mainthm`, ), its universal radius-two tree reduction (`mainthm_radiusTwoTree`), the Kierstead–Penrice theorem (`kierstead`, ), the biclique-free radius-two tree bound (`poly1better`, ), the Ramsey-type level extraction (`levels`, , and `levels2`, ), the feathering/tail extraction (`pinkverts`, ), the core and verbatim colour-dense bounds (`core`, , and `colourdense` / `colourdense_tight`, ), and the 1-nice through verbatim 8-nice template sequence reductions (`eightNiceBound`, )—are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or megatheorems.

## Source & Attribution

- **Title**: *Polynomial bounds for chromatic number. V. Excluding a tree of radius two and a complete multipartite graph*
- **Author(s)**: Alex Scott, Paul Seymour
- **Copyright**: Copyright © 2022 Alex Scott, Paul Seymour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.05557 (`arXiv:2202.05557v2`, formalized from `main.tex`); DOI: https://doi.org/10.1016/j.jctb.2023.10.004; *Journal of Combinatorial Theory, Series B* **164** (2024), 483–501.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Canonical Carriers

For a finite graph $G$ (`SimpleGraph V`) and an integer $d \ge 1$, let $\tau_d(G)$ (`Papers.arxiv_2202_05557.completeEquipartiteNum G d`) denote the largest integer $t$ such that the complete $d$-partite graph with parts of size $t$ (`SimpleGraph.completeEquipartiteGraph d t`) is a subgraph (`⊑`) of $G$. Strengthening Kierstead and Penrice's theorem that excluding any radius-two tree $H$ as an induced subgraph (`⊴`) yields a $\chi$-bounded class, Scott and Seymour prove that for every finite tree $H$ of radius at most $2$ (`H.IsTree`, `H.radius ≤ 2`) and every $d \ge 1$, there exists a polynomial $f$ (`Polynomial ℕ`) such that every finite induced-$H$-free graph $G$ satisfies

$$\chi(G) \le f(\tau_d(G)).$$

Taking $d = \omega(G) + 1$, where $\tau_{\omega(G)+1}(G) = 0$ (`completeEquipartiteNum_cliqueNum_succ`), recovers the Kierstead–Penrice theorem (`kierstead`, ) unconditionally with a doubly-exponential binding function in $\omega(G)$.

Every statement is expressed directly on canonical upstream types:
- `SimpleGraph`, `SimpleGraph.completeEquipartiteGraph`, `SimpleGraph.CompleteEquipartiteSubgraph`, `SimpleGraph.IsTree`, `SimpleGraph.IsAcyclic`, `SimpleGraph.radius`, `SimpleGraph.chromaticNumber`, `SimpleGraph.Colorable`, `SimpleGraph.cliqueNum`, and `Digraph.toSimpleGraphInclusive` from `Mathlib`;
- `SimpleGraph.radiusTwoTree`, `SimpleGraph.isIndContained_radiusTwoTree_of_isTree_of_radius_le_two`, `SimpleGraph.IsChiBoundedFor`, `SimpleGraph.IsChiBoundedForWith`, `SimpleGraph.GyarfasSumnerConjecture`, `SimpleGraph.IsSubgraphDegenerate`, and `SimpleGraph.exists_isNClique_or_isNIndepSet` from `PaperLib`;
- `SimpleGraph.IsPolyChiBoundedFor` and `SimpleGraph.EsperetForestConjecture`, together with the forest-in-tree equivalence `SimpleGraph.gyarfasSumnerConjecture_iff_forest`, in `PaperLib/Combinatorics/HereditaryGraph/PolynomialChiBounded.lean`.

Note on Section 1 background survey statements:  (`gyarfasSumnerConjecture` / `gyarfasSumnerConjecture_iff_forest`) and  (`esperetForestConjecture`) are open conjectures represented as `Prop` definitions (never assumed in `mainthm` or `kierstead`, and connected to $\tau_d(G)$ via `esperetForestConjecture_implies_poly_completeEquipartiteNum`). The introductory general-forest biclique results of Rödl and Scott–Seymour–Spirkl are cited in Section 1 strictly as motivational background for general forests; the actual radius-two special case used in Section 3 is proved unconditionally from scratch in `BicliqueFree.lean`.

## Module Structure & Source Correspondence

All declarations in `Papers/arxiv_2202_05557/` reside inside `namespace Papers.arxiv_2202_05557` and are exported via `Papers/arxiv_2202_05557.lean`.

| File | Source labels / sections | Main Lean declarations |
| :--- | :--- | :--- |
| `PaperLib/Combinatorics/HereditaryGraph/PolynomialChiBounded.lean` | Section 1 | `SimpleGraph.IsPolyChiBoundedFor`, `SimpleGraph.EsperetForestConjecture`, `SimpleGraph.isIndContained_tree_of_isAcyclic`, `SimpleGraph.gyarfasSumnerConjecture_iff_forest` |
| `Papers/arxiv_2202_05557/Defs.lean` | Sections 1, 3, 4 | `completeEquipartiteNum`, `IsStableCore`, `dicolour`, `dicolour_partition`, `exists_indep_cover_of_digraph_outDegree_le`, `radiusTwoTree_isIndContained_of_witness`, `HypothesisA` |
| `Papers/arxiv_2202_05557/RamseyBound.lean` | Section 2 | `exists_clique_or_indepSet_of_pow`, `exists_indepSet_subset_of_cliqueFree_of_pow`, `exists_indepSet_subset_of_cliqueFree_succ_mul`, `exists_indepSet_subset_of_cliqueFree_mul_pow` |
| `Papers/arxiv_2202_05557/PinkVerts.lean` | Section 2 | `pinkverts_tight`, `pinkverts`, `pinkverts_chromaticNumber` |
| `Papers/arxiv_2202_05557/Levels.lean` | Section 2 | `levelsK`, `levelsP`, `levels`, `levels2` |
| `Papers/arxiv_2202_05557/BicliqueFree.lean` | Section 3 | `isSubgraphDegenerate_of_radiusTwoTree_free_of_tau2_lt`, `colorable_poly1better`, `poly1better` |
| `Papers/arxiv_2202_05557/Cores.lean` | Section 3 | `core`, `core_chromaticNumber`, `core_in_subset`, `colourdense_tight`, `colourdense`, `colourdense_chromaticNumber` |
| `Papers/arxiv_2202_05557/TemplatesBasic.lean` | Section 4 (–) | `Template`, `TemplateSeq`, `TemplateSeq.Is1Nice`–`TemplateSeq.Is8Nice`, `oneNiceProp`, `twoNice`, `threeNice`, `fourNice`, `fiveNice` |
| `Papers/arxiv_2202_05557/TemplatesNice.lean` | Section 4 (–) | `sixNice`, `sevenNice`, `eightNice`, `eightNice_chromaticNumber` |
| `Papers/arxiv_2202_05557/TemplateBounds.lean` | Section 4 | `oneNice`, `oneNice_chromaticNumber`, `eightNiceBound`, `eightNiceBound_chromaticNumber` |
| `Papers/arxiv_2202_05557/Main.lean` | Sections 1, 3, 4 | `summaryPoly`, `summary`, `summary0`, `hypothesisA_succ`, `hypothesisA_two`, `exists_hypothesisA`, `mainthm_radiusTwoTree`, `mainthm`, `kierstead`, `gyarfasSumnerConjecture`, `gyarfasSumnerConjecture_iff_forest`, `esperetForestConjecture` |

## Formalization Notes

None of the formalization adjustments below affect any of the main results (, , , , , or ), all of which are proved verbatim under standard Lean axioms. Every minor discrepancy noted in `main.tex` is accompanied by a machine-checked counterexample in `Papers/arxiv_2202_05557/Main.lean`:

1. **Set count in  vs.  and `w = 1` remark (`main.tex` lines 482–515, `arXiv:2202.05557v2`)**:
   In the proof of , lines 502–508 assume $\chi(B) > s \lvert A \rvert^{2s-1} q(t)$ with $t^{s-1}$ neighbors per vertex of $B$ in $A$, invoke  (producing $k = s$ disjoint sets $L_1, \ldots, L_s \subseteq B$), and then apply  (lines 509–511), whose hypothesis requires $s^{2d+2}$ disjoint sets rather than $s$ (`Papers.arxiv_2202_05557.colourdense_levels2_counterexample`). Similarly, the parenthetical remark `(Thus V(C) ⊆ P.)` on line 487 requires $w \ge 2$ (`Papers.arxiv_2202_05557.colourdense_w1_core_not_subset` on $G = K_2$).
   - **Resolution (`Cores.lean`, `TemplateBounds.lean`)**:  is proved verbatim in `Cores.lean` (`colourdense`) along with the sharper $w^{2s - 1}$ bound `colourdense_tight` (which drops the redundant non-neighbor hypothesis in `C.verts`), replacing the call to  with `pinkverts_tight`, $s(s - 2)$ chromatic-peeling steps on the first $s - 2$ pools, and a Ramsey-supersaturation / core-packing argument on the final two pools. In `TemplateBounds.lean` (`template_colorable`), when $w < s t^{s-1}$ every $(w, t)$-template has `T.verts = T.core.verts` (directly $d$-colorable), while for $w \ge s t^{s-1}$ every vertex of `T.verts` has at least $t^{s-1}$ neighbors in some part of `T.core`, allowing a direct call to `colourdense_tight`.

2. **Intermediate exponent in  and choice of $w(t)$ in  (`main.tex` lines 835–866, `arXiv:2202.05557v2`)**:
   In the proof of  (lines 845–848), multiplying $\chi(G_1) \le s d^2 w^{2s} (\cdots)$ (line 845) by $\chi(G_2) \le 3 (dt)^{3s}$ (line 846) yields $w^{2s}$, whereas lines 839, 848, and 861 write $w^{2s-1}$. Furthermore, the proof of  (line 860) sets $w(t) = s^4 t^s + s$; at $t = 1$, this gives $w(1) = s^4 + s$, which is smaller than the threshold $(s - 1) s^2 t^{s-1} + s^4 t^{s-1} + s$ required by  (line 717; witnessed by `Papers.arxiv_2202_05557.summary_w_counterexample`, $18 < 22$ at $s = 2, t = 1$).
   - **Resolution (`TemplateBounds.lean`, `Main.lean`)**: Using `colourdense_tight` (with exponent $w^{2s-1}$) proves  verbatim as stated on line 839 (`eightNiceBound`). In `Main.lean`, `summaryPoly` sets $w(t) = 2 s^4 t^s + s$, which satisfies the lower bounds of both `twoNice` and `fourNice` for all $s \ge 2$ and $t \ge 1$, proving  and  verbatim.

3. **Clique bound and degree-exception indices in  (`main.tex` lines 715–739, `arXiv:2202.05557v2`)**:
   In the proof of , line 724 writes $\omega(G) \le dt$ under $t > \tau_{d+1}(G)$ (whereas $\tau_{d+1}(G) < t$ excludes cliques of size $(d+1)t$, allowing $\omega(G) = (d+1)t - 1 > dt$; witnessed by `Papers.arxiv_2202_05557.fourNice_cliqueNum_counterexample_K5` on $G = K_5$ at $d = 2, t = 2$), and line 732 asserts that $v$ has at most $s^3 t^{s-1}$ neighbors in $B_i$ for every $i \in I''$ (whereas 2-niceness allows up to $s - 1$ exceptional indices in $I'$ where $v$ has at least $s^3 t^{s-1}$ neighbors in some part of $C_i$).
   - **Resolution (`RamseyBound.lean`, `TemplatesBasic.lean`)**: Using the exact binomial Erdős–Szekeres bound $\binom{(d+1)t - 1 + s - 1}{s - 1} \le (dt)^s - (s - 1)$ for $d, s \ge 2$ and $t \ge 1$ (`exists_indepSet_subset_of_cliqueFree_succ_mul`), removing the at most $s - 1$ exceptional indices for $v$ from $I'$ leaves at least $(dt)^s - (s - 1)$ indices, which suffices to extract an $s$-element independent set in a $((d+1)t)$-clique-free graph. Thus `fourNice` holds under the exact threshold stated in .

4. **Template parameter notation and proof-text subscripts (`main.tex` lines 253, 523–874, `arXiv:2202.05557v2`)**:
   - In the proof of the fifth inequality of Claim (1) in  (`main.tex` line 253), the proof text writes $p_{b,c,d-1}$ where the statement (line 229) and later application (line 310) correctly use $p_{a,c,d-1}$ (`mul_levelsP_add_levelsP_le` in `Levels.lean`).
   - Section 4 defines $(w, t)$-templates and $(w, t)$-template sequences on lines 523 and 532 (and writes $(w, t)$-template sequence in  and lines 629, 637), whereas the statements of  and – write `$(w, d)$-template sequence` for the same concept (the core part count $d$ is fixed by Hypothesis A while the non-neighbor threshold uses $\lfloor w / t \rfloor$). In Lean, `Template G s d w t` and `TemplateSeq G s d w t` carry all four parameters explicitly.

5. **Boundary case $\tau_2(G) \le 1$ in the introductory citation  (`main.tex` lines 119–125, `arXiv:2202.05557v2`)**:
   In the motivational overview in Section 1,  is stated concisely as $\chi(G) \le \tau_2(G)^c$ for every $H$-free graph $G$; as the authors themselves remark immediately afterward on lines 123 and 425–426, pure monomials $x^c$ do not bound $\chi(G)$ when $\tau_2(G) \in \{0, 1\}$ (`Papers.arxiv_2202_05557.poly1_counterexample_K1` on $K_1$ and `Papers.arxiv_2202_05557.poly1_counterexample_K3` on $K_3$). Section 3 uses the non-degenerate formulation  ($t > \tau_2(G) \implies \chi(G) \le (s(s^2+s+1)t)^{120(s^2+s+1)}$), proved unconditionally for all $t \ge 1$ in `BicliqueFree.lean`.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None in `mainthm`, `kierstead`, or any core theorem of the paper; `Papers.arxiv_2202_05557.esperetForestConjecture_implies_poly_completeEquipartiteNum` takes `SimpleGraph.EsperetForestConjecture` as an explicit `Prop` hypothesis.

## Verification

Build, lint, and verify module hygiene from the repository root with:

```bash
lake build PaperLib.Combinatorics.HereditaryGraph.PolynomialChiBounded
lake exe runLinter --no-build PaperLib.Combinatorics.HereditaryGraph.PolynomialChiBounded
lake env .lake/build/bin/module-system 'Papers.arxiv_2202_05557' PaperLib.Combinatorics.HereditaryGraph.PolynomialChiBounded
```
