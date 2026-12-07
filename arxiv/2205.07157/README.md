# Formalization of `arXiv:2205.07157`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Peter Bradshaw, *Separating the Online and Offline DP-Chromatic Numbers* (`arXiv:2205.07157`, DOI: `10.37236/11548`, published in *The Electronic Journal of Combinatorics*), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Separating the Online and Offline DP-Chromatic Numbers*
- **Author(s)**: Peter Bradshaw
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2205.07157 (`arXiv:2205.07157v2`); DOI: https://doi.org/10.37236/11548; The Electronic Journal of Combinatorics
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **All paper results proved under standard Lean axioms**: Every numbered and unnumbered construction, lemma, and theorem in `DP_DPP_9-19.tex` (, , , the unlabelled Theorem $\chi_{\mathrm{DP}}(G_t) \le k - t + 1$, , and the resulting arbitrary-separation theorems $\chi_{\mathrm{P}}(G_t) - \chi_{\mathrm{DP}}(G_t) \ge t$ and $\chi_{\mathrm{DPP}}(G_t) - \chi_{\mathrm{DP}}(G_t) \ge t$) is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Cited background estimates not re-proved**: Motivating background results cited from the literature in Section 1 and Section 3 (Bernshteyn 2016 on $\chi_{\mathrm{DP}}(K_{n,n}) = \Omega(n / \log n)$ and $\chi_{\mathrm{DP}}(G) \ge (\delta/2)/\log(\delta/2)$, Duraj–Gutowski–Kozik 2016 on $\chi_{\mathrm{P}}(K_{n,n}) = \log_2 n + O(1)$ and $\chi_{\mathrm{P}}(K_{n,n}) - \chi_{\ell}(K_{n,n}) = \Omega(\log \log n)$, and Saxton–Thomason 2015 on $\chi_{\ell}(G) \ge (1 + o(1)) \log_2 \delta$) are discussed as historical context in the paper and are not needed for or formalized in the proof of the paper's separation theorems; the opposite-sign comparison $\chi_{\mathrm{P}}(G) < \chi_{\mathrm{DP}}(G)$ is illustrated concretely on $C_4$ via `cycleGraph_four_opposite_gap`.

## Module Architecture

- `PaperLib.Combinatorics.SimpleGraph.Paintability`: Reusable paper-independent theory of variable-size list choosability (`SimpleGraph.IsFuncChoosable`), online list-coloring / paintability (`SimpleGraph.IsPaintable`, `SimpleGraph.paintNumber`), equivalence with the one-token maximal-edge DP-cover game (`SimpleGraph.DPCover.unitMaximal`, `SimpleGraph.isPaintable_iff_unitMaximalDP`), the finite coloring hierarchy $\mathrm{ch}(G) \le \chi_{\mathrm{P}}(G) \le \chi_{\mathrm{DPP}}(G)$, finite-game reachability (`SimpleGraph.ListerCanForceNonChoosable`), and $\chi_{\mathrm{P}}(C_4) = 2$.
- [`Papers/arxiv_2205_07157.lean`](Papers/arxiv_2205_07157/): Root export module importing all paper components (`Papers.arxiv_2205_07157`).
- [`Papers/arxiv_2205_07157/Gadget.lean`](Papers/arxiv_2205_07157/Gadget.lean): Parameter `kVal t = 2 ^ (8 * t ^ 3)`, Lemma 2.1 (`not_isFuncChoosable_completeBipartiteGraph`), gadget graph `hGraph t` ($H_t$) and list-size map `hSizes t` ($h$), Lemma 2.2 (`not_isPaintable_hGraph`), and main graph `mainGraph t` ($G_t$).
- [`Papers/arxiv_2205_07157/OfflineUpperBound.lean`](Papers/arxiv_2205_07157/OfflineUpperBound.lean): Lemma 2.3 (`isDPColorable_hGraph`), Theorem 2.4 (`isDPColorable_mainGraph`, `dpChromaticNumber_mainGraph_le`), greedy $(\star)$/$(\bullet)$ intersection-bound coloring of $X$, and clique completion.
- [`Papers/arxiv_2205_07157/OnlineLowerBound.lean`](Papers/arxiv_2205_07157/OnlineLowerBound.lean): Theorem 2.5 (`not_isPaintable_mainGraph`, `kVal_lt_paintNumber_mainGraph`, `kVal_lt_dpPaintNumber_mainGraph`) via Lister's coordinate-by-coordinate game strategy.
- [`Papers/arxiv_2205_07157/Separation.lean`](Papers/arxiv_2205_07157/Separation.lean): Main separation corollaries (`dpChromaticNumber_add_le_paintNumber`, `dpChromaticNumber_add_le_dpPaintNumber`, `exists_graph_separating_paint_and_dpChromatic`), $t = 1$ non-vacuity witness (`nonvacuity_witness_one`), and `cycleGraph_four_opposite_gap`.
- `## Formalization Notes`: Formalization notes log (`None.`).

## Item-by-Item Mapping

| Source label (file:line) | Lean declaration(s) | Summary |
|:--- |:--- |:--- |
| Section 1 (`DP_DPP_9-19.tex:58-87`) | `SimpleGraph.IsFuncChoosable`, `SimpleGraph.IsPaintable`, `SimpleGraph.paintNumber`, `SimpleGraph.listChromaticNumber_le_paintNumber`, `SimpleGraph.paintNumber_le_dpPaintNumber`, `SimpleGraph.listChromaticNumber_le_dpChromaticNumber`, `SimpleGraph.dpChromaticNumber_le_dpPaintNumber` | Choosability, DP-colorability, paintability, DP-paintability, and both inequality chains on finite simple graphs. |
| Lemma 2.1 (`DP_DPP_9-19.tex:122-128`, ) | `bipartiteTokens`, `degree_completeBipartiteGraph_inl`, `degree_completeBipartiteGraph_inr`, `not_isFuncChoosable_completeBipartiteGraph`, `not_isFuncChoosable_completeBipartiteGraph_kVal` | $K_{t, k^t}$ is not $g$-choosable for $g(u)=t$, $g(v)=k$. |
| Gadget definition (`DP_DPP_9-19.tex:133`) | `gadgetGraph`, `gadgetSizes`, `hGraph`, `hSizes` | Construction of $H_t$ and size assignment $h : V(H_t) \to \mathbb{N}$. |
| Lemma 2.2 (`DP_DPP_9-19.tex:136-144`, ) | `not_isPaintable_gadgetGraph`, `not_isPaintable_hGraph` | $H_t$ is not $(h + t - 1)$-paintable for $1 \le t$. |
| Lemma 2.3 (`DP_DPP_9-19.tex:147-178`, ) | `blockedCliques`, `interBlocked`, `isDPColorable_hGraph` | $H_t$ is DP-$h$-colorable for $1 \le t$. |
| Graph $G_t$ (`DP_DPP_9-19.tex:183`) | `CopyTuple`, `MainVertex`, `mainGraph`, `copyEmbedding` | Construction of $G_t$ from $k^{k-2t}$ copies of $H_t$ and $k-2t$ global neighbors. |
| Theorem 2.4 (`DP_DPP_9-19.tex:185-192`) | `isDPColorable_mainGraph`, `dpChromaticNumber_mainGraph_le` | $\chi_{\mathrm{DP}}(G_t) \le k - t + 1$ for $1 \le t$. |
| Theorem 2.5 (`DP_DPP_9-19.tex:195-225`, ) | `not_isPaintable_mainGraph`, `kVal_lt_paintNumber_mainGraph`, `kVal_lt_dpPaintNumber_mainGraph` | $\chi_{\mathrm{P}}(G_t) > k$ (and $\chi_{\mathrm{DPP}}(G_t) > k$) for $1 \le t$. |
| Separation corollaries (`DP_DPP_9-19.tex:96,103-104`) | `dpChromaticNumber_add_le_paintNumber`, `dpChromaticNumber_add_le_dpPaintNumber`, `int_paintNumber_sub_dpChromaticNumber_ge`, `int_dpPaintNumber_sub_dpChromaticNumber_ge`, `exists_graph_separating_paint_and_dpChromatic`, `nonvacuity_witness_one` | Arbitrary separation $\chi_{\mathrm{P}}(G_t) - \chi_{\mathrm{DP}}(G_t) \ge t$ and $\chi_{\mathrm{DPP}}(G_t) - \chi_{\mathrm{DP}}(G_t) \ge t$ for all $t \ge 1$. |
