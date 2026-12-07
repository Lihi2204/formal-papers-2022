# The Group of Quasi-Isometries of the Real Line Cannot Act Effectively on the Line

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shengkui Ye and Yanxin Zhao, *"The group of quasi-isometries of the real line cannot act effectively on the line"*, `arXiv:2202.04911v2` (*Algebr. Geom. Topol.* 23 (2023), 3835–3847).

## Formalization Notes

Source: Shengkui Ye and Yanxin Zhao, *"The group of quasi-isometries of the real line cannot act effectively on the line"*, `arXiv:2202.04911v2` (published in *Algebr. Geom. Topol.* 23 (2023), 3835–3847, DOI: https://doi.org/10.2140/agt.2023.23.3835).

### 1. Inverse-Derivative Condition in Lemma 2.3

- **Source location**: `main.tex`, Section 2.1, Lemma 2.3 (lines 210–236).
- **Source statement**: Lemma 2.3 defines
  $$W(\mathbb{R}) = \left\{ f \in \mathrm{Diff}(\mathbb{R}) \;\middle|\; \sup_{x \in \mathbb{R}} \lvert f(x) - x \rvert < +\infty,\; \sup_{x \in \mathbb{R}} \lvert f'(x) \rvert < \infty \right\}$$
  as *"the group consisting of diffeomorphisms with bounded derivatives and of bounded distance from the identity"*, sets $h(x) = e^x$ for $x \ge 1$, $h(x) = -h(-x)$ for $x \le -1$, and $h(x) = e x$ for $-1 \le x \le 1$, and asserts that $h f h^{-1}$ is a quasi-isometry for every $f \in W(\mathbb{R})$.
- **Note**: Bounding $\sup_{x \in \mathbb{R}} \lvert f(x) - x \rvert$ and the forward derivative $\sup_{x \in \mathbb{R}} \lvert f'(x) \rvert$ of a diffeomorphism $f \in \mathrm{Diff}^\infty(\mathbb{R})$ does not bound the derivative of its inverse $f^{-1}$. Consequently:
  1. The subset defined solely by $\sup_x \lvert f(x) - x \rvert < \infty$ and $\sup_x \lvert f'(x) \rvert < \infty$ is not closed under group inversion $f \mapsto f^{-1}$ in $\mathrm{Diff}(\mathbb{R})$.
  2. While the upper Lipschitz estimate $\lvert (h f h^{-1})'(x) \rvert \le e^{\sup \lvert f - \mathrm{id} \rvert} \sup \lvert f' \rvert$ proved in lines 226–233 of `main.tex` yields the upper quasi-isometric bound, $h f h^{-1}$ can fail the lower quasi-isometric bound $\frac{1}{L}\lvert x - y \rvert - C \le \lvert h f h^{-1}(x) - h f h^{-1}(y) \rvert$ for every choice of constants $(L, C)$ when $(f^{-1})'$ is unbounded.
- **Formalized counterexample**: In `Papers/arxiv_2202_04911/BoundedDerivDiffeo.lean`, `wcorCounterexampleDiffeo` constructs the smooth diffeomorphism $f \in \mathrm{Diff}^\infty(\mathbb{R})$ given by
  $$f(x) = x - \frac{x^2 + 1}{x^2 + 2} \sin x.$$
  Because $\lvert f(x) - x \rvert \le 1$ for all $x \in \mathbb{R}$, $f'(x) > 0$ everywhere with $\sup_{x \in \mathbb{R}} \lvert f'(x) \rvert \le 2$, and $\lim_{x \to \pm\infty} f(x) = \pm\infty$, $f$ is a genuine $C^\infty$ self-diffeomorphism of $\mathbb{R}$ (`ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ`) satisfying both conditions written in `main.tex` line 213–214. However, at $x_n = 2\pi(n + 1)$ one has $f(x_n) = x_n$ and $f'(x_n) = \frac{1}{x_n^2 + 2}$, so $(f^{-1})'(x_n) = x_n^2 + 2 \to \infty$, and on the pair $u_n = e^{x_n}$, $v_n = e^{x_n + x_n^{-1}}$ one has $v_n - u_n \ge u_n x_n^{-1}$ while $h f h^{-1}(v_n) - h f h^{-1}(u_n) \le 6 u_n x_n^{-2}$, violating every quasi-isometric lower bound as $n \to \infty$. All four properties are proved under standard Lean axioms in `Papers.arxiv_2202_04911.wcor_counterexample`.
- **Formalized repair and downstream impact**: In `Papers/arxiv_2202_04911/BoundedDerivDiffeo.lean`, `boundedDerivDistSubgroup` defines $W^k(\mathbb{R}) \le \mathrm{Diff}^k(\mathbb{R})$ ($k \ge 1$) by requiring $\sup_x \lvert f(x) - x \rvert < \infty$, $\sup_x \lvert f'(x) \rvert < \infty$, and the symmetric inverse-derivative bound $\sup_y \lvert (f^{-1})'(y) \rvert < \infty$, making $W^k(\mathbb{R})$ a genuine subgroup of $\mathrm{Diff}^k(\mathbb{R})$ on which conjugation by `expPiecewiseHomeo` produces bi-Lipschitz homeomorphisms (`biLipschitz_conj_expPiecewiseHomeo`, `lemma_2_3`) and a group homomorphism `boundedDerivDistToQIReal` into $\mathrm{QI}(\mathbb{R})$. No downstream statement in the paper is affected: Lemma 2.3 is used only to embed $\mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$ ($k \ge 1$) in Corollary 2.4 (`corollary_2_4`), where $f(x + 1) = f(x) + 1$ implies $f^{-1}(y + 1) = f^{-1}(y) + 1$, so $(f^{-1})'$ is continuous and $1$-periodic and therefore automatically bounded on $\mathbb{R}$ (`periodicLiftDiffeoSubgroup_le_boundedDerivDistSubgroup` in `Papers/arxiv_2202_04911/DiffeomorphismSubgroups.lean`).

## Source & Attribution

- **Title**: *The group of quasi-isometries of the real line cannot act effectively on the line*
- **Author(s)**: Shengkui Ye, Yanxin Zhao
- **Copyright**: Copyright © 2022 Shengkui Ye, Yanxin Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.04911 (`arXiv:2202.04911` / `arXiv:2202.04911v2`); DOI: https://doi.org/10.2140/agt.2023.23.3835; *Algebr. Geom. Topol.* 23 (2023), 3835–3847.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, and proofs from `arXiv:2202.04911v2` are formalized inside `namespace Papers.arxiv_2202_04911` and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external megatheorems, or conditional conjecture hypotheses.

One local statement discrepancy in Lemma 2.3 (missing the symmetric uniform bound on $(f^{-1})'$ in the definition of $W(\mathbb{R})$) is documented in `## Formalization Notes`, accompanied by a smooth counterexample (`wcorCounterexampleDiffeo`, `wcor_counterexample`) and repaired subgroup definition (`boundedDerivDistSubgroup`, `lemma_2_3`). Because periodic lifts in $\mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$ ($k \ge 1$) automatically have bounded inverse derivatives by compactness and $1$-periodicity, Corollary 2.4 and all subsequent results of the paper hold as stated.

## Mathematical Overview & Module Map

The formalization exports `Papers/arxiv_2202_04911.lean` across eleven modules in `Papers/arxiv_2202_04911/`, built on shared carriers from `Mathlib` (`ℝ ≃ₜ ℝ`, `ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ`, `SemidirectProduct`, `DirectSum`) and `PaperLib` (`Metric.QuasiIsometryGroup`, `Group.IsLeftOrderable`, `Group.IsLocallyIndicable`, `Homeomorph.IsFreeAction`, `Dynamics.UniversalCoverPSL2`):

1. **`QuasiIsometryPL.lean`** — Piecewise-linear bi-Lipschitz homeomorphism representatives on $[0, \infty)$: every class in $\mathrm{QI}([0, \infty))$ is represented by an orientation-preserving bi-Lipschitz homeomorphism fixing $0$ that is affine on every unit interval $[n, n + 1]$ ($n \in \mathbb{N}$), establishing Sankaran's reduction to $\mathrm{Homeo}_+([0, \infty))$.
2. **`SemidirectStructure.lean`** — Orientation homomorphism on $\mathrm{QI}(\mathbb{R})$, orientation-preserving subgroup `orientationPreservingQI` ($\mathrm{QI}^+(\mathbb{R})$), positive/negative ray decomposition $\mathrm{QI}^+(\mathbb{R}) \cong \mathrm{QI}([0, \infty)) \times \mathrm{QI}((-\infty, 0])$, and Lemma 2.1 (`lemma_2_1`: $\mathrm{QI}(\mathbb{R}) \cong (\mathrm{QI}([0, \infty)) \times \mathrm{QI}((-\infty, 0])) \rtimes (\mathbb{Z}/2\mathbb{Z})$).
3. **`NonSimplicity.lean`** — Sublinear displacement subgroup $H \le \mathrm{QI}([0, \infty))$ (`sublinearQISubgroup`, consisting of classes with $\lim_{x \to \infty} \lvert f(x) - x \rvert / x = 0$), Theorem 2.2 (`theorem_2_2`), and Theorem 1.1 (`theorem_1_1`: non-simplicity of $\mathrm{QI}([0, \infty))$ and $\mathrm{QI}^+(\mathbb{R})$).
4. **`BoundedDerivDiffeo.lean`** — Piecewise-exponential self-homeomorphism `expPiecewiseHomeo` ($h : \mathbb{R} \simeq_t \mathbb{R}$), smooth counterexample `wcorCounterexampleDiffeo` / `wcor_counterexample` for Lemma 2.3, repaired bounded-derivative diffeomorphism subgroup $W^k(\mathbb{R})$ (`boundedDerivDistSubgroup`), Lemma 2.3 (`lemma_2_3`), and conjugation homomorphism `boundedDerivDistToQIReal`.
5. **`DiffeomorphismSubgroups.lean`** — Periodic-lift diffeomorphism subgroup $\mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$ (`periodicLiftDiffeoSubgroup`), injective embeddings `diffZToQIReal` and `diffZToQIPos` (Corollary 2.4, `corollary_2_4`), faithful embedding of the semidirect product $H \rtimes \mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$ (Lemma 2.5, `lemma_2_5`), and induced faithful embedding `psl2CoverToQIPos` of $\widetilde{\mathrm{PSL}}(2, \mathbb{R})$ into $\mathrm{QI}([0, \infty))$.
6. **`AffineSubgroup.lean`** — Positive-ray dilations $A_t$ (`posScaleQIHom`), fractional-power shifts $B_{i, s} = [x \mapsto x + s x^{1/(i+1)}]$ (`posSublinearQI`), abstract group `BigAffineGroup` ($\mathbb{R}_{>0} \ltimes \bigoplus_{i \in [1, \infty)} \mathbb{R}$), and injective homomorphism `bigAffineToQIPos` into $\mathrm{QI}([0, \infty))$ (`injective_bigAffineToQIPos`).
7. **`LeftOrderability.lean`** — Finite-subset subsemigroup characterization of left-orderability (Lemma 3.1, `lemma_3_1`) and left-orderability of $\mathrm{QI}([0, \infty))$ and $\mathrm{QI}^+(\mathbb{R})$ (Theorem 1.2, `theorem_1_2`).
8. **`LineActions.lean`** — Fixed-point Dichotomy for $\mathbb{R}_{>0} \ltimes \mathbb{R}$ acting on $\mathbb{R}$ (Lemma 4.1, `lemma_4_1`), automatic continuity of monotone additive endomorphisms of $\mathbb{R}$ (Lemma 4.5, `lemma_4_5`), Hölder's theorem for free line actions (Lemma 4.6, `lemma_4_6`), and topological conjugacy rigidity of free line actions of $\mathbb{R}_{>0} \ltimes \mathbb{R}$ (Corollary 4.7, `corollary_4_7`).
9. **`DiagonalEmbeddings.lean`** — Topologically diagonal embeddings (`IsTopologicallyDiagonalEmbedding`, Definition 4.2), Militon's diagonal structure theorem for injective actions of $\widetilde{\mathrm{PSL}}(2, \mathbb{R})$ on $\mathbb{R}$ (Lemma 4.3, `lemma_4_3`), and continuity of every action of $\widetilde{\mathrm{PSL}}(2, \mathbb{R})$ on $\mathbb{R}$ along one-parameter translation subgroups (Corollary 4.4, `corollary_4_4`).
10. **`BigAffineObstruction.lean`** — Baire-category / countable-disjoint-intervals obstruction proving that no injective action of `BigAffineGroup` on $\mathbb{R}$ restricts to a topologically diagonal embedding along `expToBigAffine` (Theorem 4.8, `theorem_4_8`).
11. **`NoEffectiveLineAction.lean`** — Full factorization of `BigAffineGroup` through $H \rtimes \mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$ and compatibility with `UniversalCoverPSL2.translate` (Lemma 2.6, `lemma_2_6`), non-local-indicability of $\mathrm{QI}([0, \infty))$, $\mathrm{QI}^+(\mathbb{R})$, and $\mathrm{QI}(\mathbb{R})$ via the lifted $(2, 3, 7)$ triangle group (Lemma 3.2, `lemma_3_2`), and non-existence of effective homeomorphism actions of $\mathrm{QI}([0, \infty))$, $\mathrm{QI}^+(\mathbb{R})$, and $\mathrm{QI}(\mathbb{R})$ on $\mathbb{R}$ (Theorem 1.3, `theorem_1_3`).

## Source-to-Lean Correspondence

| Paper Item | Source Location (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2202_04911`) |
|:--- |:--- |:--- |
| Theorem 1.1 | Lines 78–81 | `theorem_1_1` |
| Theorem 1.2 | Lines 83–86 | `theorem_1_2` |
| Theorem 1.3 | Lines 88–91, 734–750 | `theorem_1_3`, `not_injective_quasiIsometryGroup_pos_homeomorph`, `not_injective_quasiIsometryGroup_real_homeomorph` |
| Lemma 2.1 | Lines 104–134 | `lemma_2_1`, `quasiIsometryGroupRealMulEquivSemidirect`, `orientationPreservingQIMulEquivProd` |
| Theorem 2.2 | Lines 159–206 | `sublinearQISubgroup`, `theorem_2_2` |
| Lemma 2.3 | Lines 210–236 | `boundedDerivDistSubgroup`, `lemma_2_3`, `boundedDerivDistToQIReal`, `wcorCounterexampleDiffeo`, `wcor_counterexample` |
| Corollary 2.4 | Lines 242–260 | `periodicLiftDiffeoSubgroup`, `diffZToQIReal`, `diffZToQIPos`, `corollary_2_4` |
| Lemma 2.5 | Lines 262–281 | `diffZSemidirectToQIPos`, `diffZSemidirectToQIReal`, `lemma_2_5` |
| Lemma 2.6 | Lines 285–378 | `bigAffineToQIPos`, `bigAffineToDiffZSemidirect`, `lemma_2_6` |
| Lemma 3.1 | Lines 384–389 | `lemma_3_1` |
| Lemma 3.2 | Lines 449–461 | `exists_fg_subgroup_hom_real_eq_one_qiPos`, `lemma_3_2`, `not_isLocallyIndicable_orientationPreservingQI` |
| Lemma 4.1 | Lines 467–506 | `lemma_4_1`, `lemma_4_1_strong`, `lemma_4_1_generators` |
| Definition 4.2 | Lines 508–515 | `IsTopologicallyDiagonalEmbedding` |
| Lemma 4.3 | Lines 519–549 | `lemma_4_3` |
| Corollary 4.4 | Lines 560–570 | `corollary_4_4` |
| Lemma 4.5 | Lines 576–590 | `lemma_4_5` |
| Lemma 4.6 | Lines 596–605 | `lemma_4_6` |
| Corollary 4.7 | Lines 607–641 | `corollary_4_7`, `corollary_4_7_of_semiconj` |
| Theorem 4.8 | Lines 645–730 | `BigAffineGroup`, `theorem_4_8`, `theorem_4_8_generators` |
