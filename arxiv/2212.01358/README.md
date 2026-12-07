# Formalization of *Regarding Equitable Colorability Defect of Hypergraphs* (`arXiv:2212.01358v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Saeed Shaebani's paper *Regarding Equitable Colorability Defect of Hypergraphs* (`arXiv:2212.01358v1`, `Regard.tex`).

## Formalization Notes

None.

Every formalizable theorem, proposition, construction, and proof in the compiled source `Regard.tex` (`arXiv:2212.01358v1`) formalizes cleanly as stated without requiring mathematical statement modifications.

## Source & Attribution

- **Title**: *Regarding Equitable Colorability Defect of Hypergraphs*
- **Author(s)**: Saeed Shaebani
- **Copyright**: Copyright © 2022 Saeed Shaebani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.01358 (`arXiv:2212.01358v1`, submitted 2022-12-02); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, intermediate construction, background theorem, and main theorem in `Regard.tex` (`arXiv:2212.01358v1`) — including Theorem 1 (the Azarpendar–Jafari equitable defect lower bound $\chi(\mathrm{KG}^r(\mathcal{F}, s)) \ge \lceil \mathrm{ecd}^r(\mathcal{F}, \lfloor s/2 \rfloor) / (r - 1) \rceil$ and its extension to all $x \le \lfloor s/2 \rfloor$), Theorem 2 and the refutation of the full-$s$ equitable defect inequality, and Theorem 3 and the refutation of every threshold $x > \lfloor s/2 \rfloor$ in the classical colorability defect inequality — is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom megatheorems or external hypotheses, building on `PaperLib.Combinatorics.Hypergraph.Kneser` and `PaperLib.Combinatorics.Hypergraph.EquitableDefect`.

## Module Inventory

| Module | Contents | Source section |
|:--- |:--- |:--- |
| [`PaperLib/Combinatorics/Hypergraph/GeneralizedKneser.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Hypergraph/GeneralizedKneser.lean) | `Set.AlmostSubset`, `Hypergraph.HasEdgeEncardGt`, `Hypergraph.genKneserHypergraph`, `Hypergraph.genColorabilityDefect`, `Hypergraph.genEquitableColorabilityDefect`, monotonicity, `s = 0` bridges, pullback and complete-`2`-uniform chromatic tools | Section 1 definitions & basic properties |
| [`Papers/arxiv_2212_01358/Background.lean`](Papers/arxiv_2212_01358/Background.lean) | Kneser upper bounds, Lovász & Alon–Frankl–Lovász theorems, Dolnikov–Kříž & Abyazi Sani–Alishahi `s = 0` lower bounds, monotonicity chains, and unconditional proof of Theorem 1 (`azarpendar_jafari_lower_bound`) and its `x ≤ ⌊s / 2⌋` consequences | Section 1 & Section 3 (pp. 1–4, 7) |
| [`Papers/arxiv_2212_01358/DisprovingFullShift.lean`](Papers/arxiv_2212_01358/DisprovingFullShift.lean) | `fullShiftHypergraph`, chromatic evaluation `χ = l`, equitable defect evaluation `ecd^2(F, s) = l + s`, `theorem_two_full_shift`, `theorem_two_strict_inequality`, `disprove_azarpendar_jafari_with_full_s` | Section 2 (Theorem 2) |
| [`Papers/arxiv_2212_01358/SharpnessAtHalf.lean`](Papers/arxiv_2212_01358/SharpnessAtHalf.lean) | `disjointEdgesHypergraph`, chromatic evaluation `χ = k`, exact `cd^2(F, l) = ecd^2(F, l) = k(2l - s + 1)` for `l ∈ {⌊s/2⌋ + 1, ..., s}`, `theorem_three_sharpness_at_half`, `disprove_cd_with_gt_half` | Section 3 (Theorem 3) |
| [`Papers/arxiv_2212_01358.lean`](Papers/arxiv_2212_01358/) | Root export module re-exporting all paper modules | All compiled sections |

## Verification Commands

```bash
lake build PaperLib.Combinatorics.Hypergraph.GeneralizedKneser
lake exe runLinter --no-build PaperLib.Combinatorics.Hypergraph.GeneralizedKneser
lake exe module-system 'Papers.arxiv_2212_01358' PaperLib.Combinatorics.Hypergraph.GeneralizedKneser
lake exe axioms --module 'Papers.arxiv_2212_01358' PaperLib.Combinatorics.Hypergraph.GeneralizedKneser
```
