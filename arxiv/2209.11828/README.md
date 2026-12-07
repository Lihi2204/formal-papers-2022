# Almost Bi-Lipschitz Embeddings and Proper Subsets of a Banach Space

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of François Netillard, *Almost bi-Lipschitz embeddings and proper subsets of a Banach space -- An extension of a theorem by M.I. Ostrovskii* (`arXiv:2209.11828v5`).

## Source & Attribution

- **Title**: *Almost bi-Lipschitz embeddings and proper subsets of a Banach space -- An extension of a theorem by M.I. Ostrovskii*
- **Author(s)**: François Netillard
- **Copyright**: Copyright © 2022 François Netillard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.11828 (`arXiv:2209.11828v5`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, preliminary lemmas, main theorem, corollaries, and the $c_0$ and $\ell_p$ ($1 \le p < \infty$) local-minimality examples in `main.tex` (`arXiv:2209.11828v5`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero custom axioms.

- **Expository background & external remark boundaries**: The historical theorems of Ostrovskii (`main.tex:259–261`) and Baudier–Lancien (`main.tex:265–269`, ) recalled in Section 1, as well as the historical equivalence remark (`main.tex:516–522`), are background context not used in the proofs of Section 3. In Examples 3.6 (`main.tex:530–532`), local minimality is proved under standard Lean axioms for $c_0$ and all $\ell_p$ ($1 \le p < \infty$), while the unproved mention of the dual Tsirelson space $T^*$ invokes Casazza–Johnson–Tzafriri's uniform block-equivalence theorem for $T^*$ (*Israel J. Math.* 47 (1984), Theorem 6; Casazza–Shura, *Tsirelson's Space*, Theorem VI.b.4).

## Formalized Results & Module Map

- [`Papers/arxiv_2209_11828.lean`](Papers/arxiv_2209_11828/): Root umbrella importing all modules of `Papers.arxiv_2209_11828`.
- [`Papers/arxiv_2209_11828/Defs.lean`](Papers/arxiv_2209_11828/Defs.lean): Definitions from Sections 1–3 (`IsCrudeFinitelyRepresentableWith`, `IsCrudeFinitelyRepresentable`, `IsFinitelyRepresentable`, `IsCrudeFinitelyRepresentableInCof`, `IsAlmostBiLipschitzGauge`, `AlmostBiLipschitzEmbeds`, `ContainsUniformlyLpWith`, `ContainsUniformlyLp`, `IsLocallyMinimal`).
- [`Papers/arxiv_2209_11828/PrelimLemmas.lean`](Papers/arxiv_2209_11828/PrelimLemmas.lean): Logarithmic dyadic gauge majorization (`lemma_L123`, Lemma 3.1), dyadic gauge thresholds (`gaugeThresh`), Mazur's finite-dimensional decomposition extraction (`lemma_L358`, Lemma 3.2), and single-block FDD projections (`fddBlockProj`, `indexedBlockProj`).
- [`Papers/arxiv_2209_11828/DyadicMap.lean`](Papers/arxiv_2209_11828/DyadicMap.lean): Compact dyadic balls (`dyadicBall`), finite nets containing `0` (`exists_origin_net`, `netProj`), local series maps (`localSeriesMap`), and global dyadic shell interpolation (`dyadicInterpMap`).
- [`Papers/arxiv_2209_11828/MainTheorem.lean`](Papers/arxiv_2209_11828/MainTheorem.lean):
  - `dyadicInterpMap_dist_upper`: Part 1 upper bound (`‖f(x) - f(y)‖ ≤ 33 ‖x - y‖ + A`).
  - `dyadicInterpMap_dist_lower`: Part 2 lower compression bound (`φ(‖x - y‖) r ‖x - y‖ ≤ ‖f(x) - f(y)‖`).
  - `theorem_P872`: Theorem 1.8 / Main Theorem, showing that every proper subset `M ⊆ X` almost bi-Lipschitz embeds into `Y` when `X` is crudely finitely representable in the finite-codimensional subspaces of `Y`.
  - `corollary_cof`: Corollary 3.3 (`main.tex:512–514`), extending almost bi-Lipschitz embeddability into every closed finite-codimensional subspace `Z ∈ cof(Y)`.
  - `example_c0_locallyMinimal`, `example_lp_locallyMinimal`, `example_l2_locallyMinimal`: Examples 3.6 (`main.tex:530–532`), local minimality of $c_0$ and $\ell_p$ ($1 \le p < \infty$).
  - `corollary_locallyMinimal`: Corollary 3.7 (`main.tex:536–540`), showing that every proper subset `M ⊆ X` almost bi-Lipschitz embeds into `Y` when `Y` is infinite-dimensional and locally minimal and `X` is finitely representable in `Y`.
- Supporting reusable library modules:
  - `PaperLib/Analysis/BanachLocalTheory/CrudeRepresentability.lean`: `NormedSpace.IsFinitelyCrudelyRepresentableWith`, `NormedSpace.IsFinitelyCrudelyRepresentableInCof`, `NormedSpace.IsLocallyMinimal`, and structural transfer theorems.
  - `PaperLib/Analysis/BanachLocalTheory/MazurFDD.lean`: Mazur's finite-codimensional perturbation lemma and FDD extraction (`NormedSpace.exists_mazur_fdd_of_isFinitelyCrudelyRepresentableInCof`).
  - `PaperLib/Analysis/BanachLocalTheory/SequenceLocalMinimality.lean`: Local minimality of $c_0(\mathbb{N}, \mathbb{K})$ and $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$) via Pełczyński block perturbations.
  - `PaperLib/Topology/MetricSpace/AlmostBiLipschitz.lean`: Almost bi-Lipschitz gauges, compression/expansion moduli, Baudier–Lancien logarithmic majorization, and additive-slack almost bi-Lipschitz embeddability (`Metric.AlmostBiLipschitzEmbedsAdd`).
