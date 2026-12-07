# Formalization of `arXiv:2208.06358`: Subdivisions with congruence constraints in digraphs of large chromatic number

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Subdivisions with congruence constraints in digraphs of large chromatic number*
- **Author(s)**: Raphael Steiner
- **Copyright**: Copyright © 2023 Raphael Steiner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.06358 (`arXiv:2208.06358v1`); DOI: https://doi.org/10.1002/jgt.23020; *Journal of Graph Theory* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2208_06358.lean`](Papers/arxiv_2208_06358/): Top-level re-export umbrella for the paper formalization.
- [`Papers/arxiv_2208_06358/LayeringLemmas.lean`](Papers/arxiv_2208_06358/LayeringLemmas.lean): Section 2 structural lemmas (`lemma_strong`, `lemma_half_out`, `lemma_half_in`, `cor_connect`, `lemma_cyclelength`, `lemma_outparity`, and `echromaticNumber` extensions).
- [`Papers/arxiv_2208_06358/Main.lean`](Papers/arxiv_2208_06358/Main.lean): Main theorems (`thm_main`, `thm_aboulker`, `thm_thomassen`, `cor_linear_directedCycle_mod`, arbitrary-host `echromaticNumber` / `toNat` counterparts) and joint-satisfiability witnesses (`exists_digraph_chromaticNumber_ge`, `exists_simpleGraph_chromaticNumber_ge`, `witness_directedCycle_two_in_three`, `witness_completeGraph_fin2_in_fin3`).
- `## Formalization Notes`: Source discrepancies (`None.`).

Upstream shared graph/digraph definitions and textbook facts live in `PaperLib.Combinatorics.Digraph.Basic`, `PaperLib.Combinatorics.Digraph.Acyclic`, `PaperLib.Combinatorics.Digraph.DirectedPathCycle`, `PaperLib.Combinatorics.Digraph.Metric`, `PaperLib.Combinatorics.Digraph.DichromaticExt`, and `PaperLib.Combinatorics.Digraph.Subdivision`.

## Result Correspondence

| Source (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2208_06358.*`) | Notes |
|:--- |:--- |:--- |
| Subdivision / congruence model (`line 79`) | `Digraph.IsSubdivisionModel`, `Digraph.ContainsSubdivision`, `Digraph.HasCongruenceSubdivision`, `SimpleGraph.HasCongruenceTopologicalMinor` | Canonical shared `PaperLib` carriers |
| Theorem 1 (, `lines 87–91`) | `thm_thomassen`, `thm_thomassen_toNat` | Proved via `SimpleGraph.exists_isOrientationOf` + `thm_main_echromaticNumber` (`main.tex:114`) |
| Theorem 2 (, `lines 100–102`) | `thm_aboulker`, `thm_aboulker_echromaticNumber` | Corollary of `thm_main` with modulus `2` |
| Theorem 3 (, `lines 106–110`) | `thm_main`, `thm_main_echromaticNumber` | Induction on `F.arcCount` via `cor_connect` and `lemma_outparity` |
| Linear cycle-modulo corollary (`lines 118–119`) | `cor_linear_directedCycle_mod`, `cor_linear_directedCycle_mod_echromaticNumber` | Explicit constant `C = 82` via `directedCycle 2` and two-step arc insertion |
| Lemma 4 (, `lines 127–129`) | `lemma_strong`, `lemma_strong_echromaticNumber` | Max dichromatic number over strongly connected components |
| Lemma 5 (, `lines 131–134`) | `lemma_half_out`, `lemma_half_in`, `lemma_half_echromaticNumber` | Out- and in-distance layer halving bounds |
| Corollary 6 (, `lines 138–140`) | `cor_connect` | Strongly connected `X` with `x₀ ∈ X` and internally `X`-avoiding paths to `x₀` |
| Lemma 7 (, `lines 148–150`) | `lemma_cyclelength`, `lemma_cyclelength_echromaticNumber` | Directed cycle of length `≥ k` from `k ≤ D.chromaticNumber` |
| Lemma 8 (, `lines 152–156`) | `lemma_outparity` | Induced `Y` with `(D.chromaticNumber : ℝ) / 4 - (q - 1) / 2 ≤ (D.induce Y).chromaticNumber` and `q`-interval path lengths |
