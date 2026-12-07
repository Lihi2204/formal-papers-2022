# On the generalized Wiener bounded variation spaces with $p$-variable (`arXiv:2201.11537v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the generalized Wiener bounded variation spaces with p-variable*
- **Author(s)**: Ani Ozbetelashvili and Shalva Zviadadze
- **Source**: https://arxiv.org/abs/2201.11537
- **Source Paper License**: CC0-1.0 (https://creativecommons.org/publicdomain/zero/1.0/)
- **Copyright**: Dedicated to the public domain under CC0-1.0.
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Authors**: Ani Ozbetelashvili, Shalva Zviadadze
- **Source**: `main.tex` (`arXiv:2201.11537v1`, posted 2022-01-27)
- **License**: CC0 1.0 Universal (`http://creativecommons.org/publicdomain/zero/1.0/`, see `SOURCE_LICENSE.txt`)
- **Axioms**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Module Map

- [`Papers/arxiv_2201_11537/Defs.lean`](Papers/arxiv_2201_11537/Defs.lean): Harmonic-mean exponent formula (`main.tex:84–86`), Definition 2.1 (`V_a^b(p, f)`, `WBV_{p(\cdot)}[a, b]`, Luxemburg norm), Remark 2.1 (nontriviality for essentially unbounded exponents), Herda two-variable modular identification (`main.tex:110–111`), Theorem 2.1 (completeness / Banach space structure), and Remark 2.2 (equivalence with `essinf`/`esssup` bounds).
- [`Papers/arxiv_2201_11537/EmbeddingsAndRegularity.lean`](Papers/arxiv_2201_11537/EmbeddingsAndRegularity.lean): Theorem 2.3 (boundedness), Lemma 2.1 (integral mean-value attainment), Theorem 2.4 (`BV^{p(\cdot)} \hookrightarrow WBV_{p(\cdot)}`), Corollary 2.1 (repaired $c_0$ embedding under $1 < p_0 \le p \le M$ + log-Hölder continuity), Theorem 2.5 (strict inclusion $WBV_{p(\cdot)} \setminus BV^{p(\cdot)} \neq \emptyset$ for a bounded exponent), Theorem 2.6 (non-separability), Theorem 2.7 (monotone embedding $WBV_{p_1(\cdot)} \hookrightarrow WBV_{p_2(\cdot)}$ for $p_1 \le p_2$ a.e.), Theorem 2.8 & Corollaries 2.2–2.3 (existence of one-sided limits and discontinuities of the first kind for essentially bounded $p$), Theorem 2.9 (failure of $f(a+)$ for an essentially unbounded exponent), Theorem 2.10 & Corollary 2.4 (countability of discontinuities for essentially bounded $p$), and Theorem 2.11 (continuum discontinuity locus for an essentially unbounded exponent).
- [`Papers/arxiv_2201_11537/AdditivityAndHelly.lean`](Papers/arxiv_2201_11537/AdditivityAndHelly.lean): Theorem 2.12 (superadditivity $V_a^c(p, f) + V_c^b(p, f) \le V_a^b(p, f)$), Theorem 2.13 (failure of quasi-subadditivity when $\bar{p}_-^x(a; b) < \max\{\bar{p}_-^x(a; x), \bar{p}_-^x(x; b)\}$), exact Hardy–Littlewood maximal operator reformulation (`main.tex:455–471`), explicit step-function verification $p(t) = 10\,\chi_{[a, (a+b)/2]}(t) + 2\,\chi_{((a+b)/2, b]}(t)$ (`main.tex:472`), Lemma 2.2 & Remark 2.3 (monotonicity of $x \mapsto V_a^x(p, f)$ for all functions), and Theorem 2.14 (Helly's selection principle in $WBV_{p(\cdot)}[a, b]$).
- [`Papers/arxiv_2201_11537/Errata.lean`](Papers/arxiv_2201_11537/Errata.lean): Formal counterexamples to Theorem 2.2 (false even for $p \equiv 2$) and Corollary 2.1 (false at $p \equiv 1$ via Rademacher cotype $2$ and Szarek's Khintchine inequality), together with amended theorems (see `## Formalization Notes`).
- [`Papers/arxiv_2201_11537.lean`](Papers/arxiv_2201_11537/): Top-level umbrella module re-exporting all submodules.

## Reusable `PaperLib` Library Modules

- `PaperLib.Analysis.BoundedVariation.VariableWiener.Basic`
- `PaperLib.Analysis.BoundedVariation.VariableWiener.Norm`
- `PaperLib.Analysis.BoundedVariation.VariableWiener.Regularity`
- `PaperLib.Analysis.BoundedVariation.VariableWiener.TaggedBV`
- `PaperLib.Analysis.BoundedVariation.VariableWiener.Pathologies`
- `PaperLib.Analysis.BoundedVariation.VariableWiener.SchauderTent`
- `PaperLib.Analysis.BoundedVariation.VariableWiener.Subspaces`

## Formalization Notes

Two statements in `main.tex` (`arXiv:2201.11537v1`) do not hold as stated and have been formalized both as explicit counterexamples and as amended theorems in [`Papers/arxiv_2201_11537/Errata.lean`](Papers/arxiv_2201_11537/Errata.lean).

### 1. Theorem 2.2 (`main.tex:116–118`) — Failure of Uniform Convexity and Reflexivity

- **Original claim (`arXiv:2201.11537v1`, Theorem 2.2)**: If $p : [a, b] \to [1, \infty)$ satisfies $1 < \inf_Q \bar{p}(Q) \le \sup_Q \bar{p}(Q) < +\infty$, then $WBV_{p(\cdot)}[a, b]$ is uniformly convex and reflexive (attributed to H. Herda, *Studia Math.* 30 (1968), Theorems 6–9).
- **Why it fails**: Herda's uniform convexity and reflexivity theorems apply to sequence/discrete modular variation spaces, not to the continuous-interval Wiener variation space $WBV_{p(\cdot)}[a, b]$. Even for constant $p \equiv 2$ (where $\inf_Q \bar{p}(Q) = \sup_Q \bar{p}(Q) = 2 \in (1, \infty)$), a weighted dyadic Faber–Schauder tent expansion constructs an isomorphic copy of $c_0(\mathbb{N})$ as a closed linear subspace of $WBV_{p(\cdot)}[a, b]$ (`VariableWiener.exists_closedSubmodule_cle_c0_of_const` and `VariableWiener.exists_closedSubmodule_cle_c0`). Since $c_0(\mathbb{N})$ is non-reflexive and reflexivity passes to closed subspaces, $WBV_{p(\cdot)}[a, b]$ is neither reflexive nor uniformly convex.
- **Formalization**:
  - `Papers.arxiv_2201_11537.thm_2_2_counterexample_const_two`: disproves both reflexivity and uniform convexity at $p \equiv 2$ for every $a < b$.
  - `Papers.arxiv_2201_11537.thm_2_2_counterexample_logHolder`: disproves both reflexivity and uniform convexity whenever $1 < p_0 \le p \le M$ and $p$ is log-Hölder continuous on some nondegenerate subinterval $[c, d] \subseteq [a, b]$.

### 2. Corollary 2.1 (`main.tex:189–195`) — Failure of $c_0$ Embedding at $p \equiv 1$

- **Original claim (`arXiv:2201.11537v1`, Corollary 2.1)**: For any bounded function $p : [a, b] \to [1, \infty)$, $WBV_{p(\cdot)}[a, b]$ contains a closed subspace isomorphic to $c_0$ (citing R. Castillo, N. Merentes, and H. Rafeiro, *Mediterr. J. Math.* 11 (2014), Corollary 3.3, which actually assumes $\inf_{x \in [a, b]} p(x) > 1$).
- **Why it fails**: The bound $1 \le p(x) \le M$ permits $p \equiv 1$. At $p \equiv 1$, $WBV_1[a, b]$ coincides with the classical Jordan bounded variation space $BV_0[a, b]$, which has Rademacher cotype $2$ (with constant $\sqrt{2}$, via Szarek's optimal Khintchine inequality), whereas $c_0(\mathbb{N})$ has no finite Rademacher cotype. Consequently, $WBV_1[a, b]$ cannot contain a closed linear subspace linearly homeomorphic to $c_0(\mathbb{N})$.
- **Formalized statement**: Assuming $1 < p_0 \le p(x) \le M$ and log-Hölder continuity of $p$ on some nondegenerate subinterval $[c, d] \subseteq [a, b]$ (in particular, whenever $p = p_0 > 1$ is constant on $[c, d]$), $WBV_{p(\cdot)}[a, b]$ contains a closed linear subspace linearly homeomorphic to $c_0(\mathbb{N})$.
- **Formalization**:
  - `Papers.arxiv_2201_11537.wbv_const_one_hasCotype_two`: proves `TauCeti.HasCotype (WBVSpace a b (fun _ ↦ 1)) 2 ⟨√2, _⟩`.
  - `Papers.arxiv_2201_11537.cor_2_1_counterexample_const_one`: proves nonexistence of any closed subspace of $WBV_1[a, b]$ linearly homeomorphic to $C_0(\mathbb{N}, \mathbb{R})$.
  - `Papers.arxiv_2201_11537.cor_2_1_repaired` and `Papers.arxiv_2201_11537.wbv_contains_c0_subspace`: prove the repaired $c_0$ embedding under $1 < p_0 \le p \le M$ and log-Hölder continuity on $[c, d] \subseteq [a, b]$.
