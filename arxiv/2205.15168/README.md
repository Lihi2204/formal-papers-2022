# Generic Subrank (`arXiv:2205.15168`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Harm Derksen, Visu Makam, and Jeroen Zuiddam, *Subrank and optimal reduction of scalar multiplications to generic tensors* (arXiv source title: *Generic Subrank*, `main-arxiv.tex`, `arXiv:2205.15168`, DOI `10.1112/jlms.12963`, *Journal of the London Mathematical Society*).

## Scope & Verification

All 29 numbered theorems, propositions, lemmas, and corollaries in `main-arxiv.tex` — together with Footnotes 4, 5, and 8, the Section 1.2 asymptotic bilinear non-additivity statement, and the Section 1.2 negative remark for matrix spaces — are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems.

- **Formalization notes**: Two minor statement-level discrepancies concerning Theorem 3.9 (`main-arxiv.tex:810`, `$n_i = r < r^2$` vs. `$n_i - r \le r^2$`) and its prose summary (`main-arxiv.tex:397, 817`, "smallest" vs. "largest") are documented with a formalized counterexample and adjusted formulation in `## Formalization Notes`.
- **Unproved remarks**: Section 1.2 (lines 265–266) and Section 6 (line 1153) mention a computer verification that $\mathrm{Q}(n) = \lfloor\sqrt{3n-2}\rfloor$ for $1 \le n \le 100$ without providing the proof or determinant computation in the compiled LaTeX source; Section 6 lists open problems. Neither carries a proved theorem in the source text.

## Module Map

- `Papers/arxiv-2205.15168.lean`: top-level umbrella importing all paper modules.
- `Papers/arxiv-2205.15168/Defs.lean`: Section 1.1 bilinear-map restriction preorder, `I_r`, bilinear subrank, `diagCoord`, `coordMatAction`, and equivalence with coordinate-tensor subrank.
- `Papers/arxiv-2205.15168/DirectSum.lean`: Section 5 direct sums for `PiTensorProduct`, coordinate tensors, and bilinear maps, and `T + S ≤ T ⊕ S`.
- `Papers/arxiv-2205.15168/Multilinear.lean`: Sections 1.1–1.2 `(k - 1)`-linear map reductions, `genericSubrank3`, `genericSubrankK`, and monotonicity/positivity.
- `Papers/arxiv-2205.15168/UpperBounds.lean`: Section 2 (`Proposition 2.1`, `Lemma 2.2`, `Lemma 2.3`, `Proposition 2.4`), `Theorem 1.2` ($\mathrm{Q}(n) \le \lfloor\sqrt{3n-2}\rfloor$), and `Theorem 1.5` ($\mathrm{Q}(n_1,\ldots,n_k) \le (\sum_i n_i - (k-1))^{1/(k-1)}$).
- `Papers/arxiv-2205.15168/SubspaceDecompDefs.lean`: slot-tensored subspaces $\mathcal{X}[i]$, Grassmannian tuple Zariski topology and Footnote 5 openness equivalence, and Section 4 parameter sets `decompDimSet` ($\mathcal{C}$), `decompSet` ($\mathcal{S}$), concatenation ($\odot$), and repetition ($\odot k$).
- `Papers/arxiv-2205.15168/DifferentialPsi.lean`: Section 3.1 differential $d\psi_r$, `Lemma 3.2`, `Lemma 3.3`, `Corollary 3.4`, `Lemma 3.5`, `Lemma 3.6`, and `Corollary 3.7`.
- `Papers/arxiv-2205.15168/TopLeftSlices.lean`: Section 3.1 top-left $r \times r$ slice projections and `Proposition 3.8`.
- `Papers/arxiv-2205.15168/SpaceDecompBasic.lean`: Section 4.1 general properties (column permutation, appending $[1; 0]$, $[n; 1] \in \mathcal{S}$, equation (4)) and `Lemma 4.1` (direct sum construction).
- `Papers/arxiv-2205.15168/SpaceDecomp.lean`: `Lemma 4.2` ($[3,3,3;3,3,3] \in \mathcal{S}$), `Theorem 1.7`, `Lemma 3.10`, `Lemma 3.11` (order-3 blow-up), and the Section 1.2 negative remark for matrix spaces $K^{n,n}$.
- `Papers/arxiv-2205.15168/HigherOrderDecomp.lean`: `Lemma 4.3` ($[n; n^{n-2}]^{\odot n} \in \mathcal{S}$ for $n \ge 3$), `Theorem 1.8`, and higher-order blow-up.
- `Papers/arxiv-2205.15168/TechnicalLowerBound.lean`: `Theorem 3.1`, Footnote 8, and the general-order technical lower bound from subspace decompositions.
- `Papers/arxiv-2205.15168/TechnicalLowerBoundStrong.lean`: $W_r$ (`distinctCoordTensorSubmodule`) and `Theorem 3.9` (forward direction over infinite fields and converse in characteristic zero).
- `Papers/arxiv-2205.15168/NonAdditivity.lean`: `Theorem 5.1`, `Theorem 5.2`, bilinear-map non-additivity, and strict direct-sum non-additivity.
- `Papers/arxiv-2205.15168/SubrankBounds.lean`: `Theorem 3.12`, `Theorem 1.3`, Footnote 4 additive gap ($\le 5$, sharpened to $\le 4$), `Theorem 1.1` ($\mathrm{Q}(n) = \Theta(\sqrt{n})$), `Theorem 1.6`, `Theorem 1.4` ($\mathrm{Q}(n,\ldots,n) = \Theta(n^{1/(k-1)})$), Section 1.2 asymptotic bilinear and $k$-tensor non-additivity, and the Theorem 3.9 prose formalization note counterexample and repair.

### Supporting Reusable Library Modules

- `PaperLib/AlgebraicGeometry/Variety/DominantJacobian.lean`: Jacobian dominance criterion (generic surjectivity of the differential of a polynomial map implies Zariski-dense image, and converse in characteristic zero).
- `PaperLib/AlgebraicGeometry/Variety/FiberDimension.lean`: affine polynomial fiber-dimension bounds (Krull dimension of the image plus minimum fiber dimension is bounded by the domain dimension).

## Formalization Notes

Source: `main-arxiv.tex` (`arXiv:2205.15168`, Harm Derksen, Visu Makam, and Jeroen Zuiddam, *Subrank and optimal reduction of scalar multiplications to generic tensors* / *Generic Subrank*).

### 1. Typographical `=` for `-` in Theorem 3.9 (`main-arxiv.tex:810`)

- **Compiled statement** (`main-arxiv.tex:810`, Theorem 3.9, `arXiv:2205.15168`):
  > Let $r \leq n_1,n_2,n_3$ such that $n_i = r < r^2$ for $i = 1,2,3$. Let $\mathcal{X}_i \subseteq \mathrm{Mat}_{r,r}$ be a generic subspace of dimension $n_i - r$ for $i = 1,2,3$.
- **Note**: Writing $n_i = r < r^2$ forces $n_i - r = 0$ (so $\mathcal{X}_i = \{0\}$ for all $i$) and excludes $r = 1$, whereas the intended dimension condition for $(n_i - r)$-dimensional subspaces of $\mathrm{Mat}_{r,r}$ is $n_i - r \le r^2$ (matching Theorem 3.1 at `main-arxiv.tex:637` and the prose summary at `main-arxiv.tex:397–400, 817–820`).
- **Repair formalized**: `Papers.arxiv_2205_15168.technical_lower_bound_strong` and `Papers.arxiv_2205_15168.technical_lower_bound_strong_iff` (`Papers/arxiv-2205.15168/TechnicalLowerBoundStrong.lean`) prove both directions under the full intended hypothesis $r \le n_i$ and $n_i - r \le r^2$ for $i \in \{1, 2, 3\}$.

### 2. "Smallest" vs. "Largest" in the Prose Summary of Theorem 3.9 (`main-arxiv.tex:397, 817`)

- **Compiled statement** (`main-arxiv.tex:397–400` and `main-arxiv.tex:817–820`, `arXiv:2205.15168`):
  > In other words, if characteristic of $K$ is $0$, then Theorem 3.9 says that $\mathrm{Q}(n_1,n_2,n_3)$ is given by the smallest number $r$ such that $\mathcal{X}_1[1] + \mathcal{X}_2[2] + \mathcal{X}_3[3] + W_r = K^{r,r,r}$ for generic subspaces $\mathcal{X}_i \subseteq \mathrm{Mat}_{r,r}$ of dimension $n_i - r$.
- **Note**: By Theorem 3.9, in characteristic $0$ the generic spanning condition is equivalent to $r \le \mathrm{Q}(n_1, n_2, n_3)$ (for admissible $r$ with $r \le n_i$ and $n_i - r \le r^2$). This condition holds for small admissible values of $r$ and fails above $\mathrm{Q}(n_1, n_2, n_3)$, so $\mathrm{Q}(n_1, n_2, n_3)$ is the **largest** (maximum) such $r$, not the smallest.
- **Counterexample formalized**: `Papers.arxiv_2205_15168.not_isLeast_technical_lower_bound_strong_set_six` (`Papers/arxiv-2205.15168/SubrankBounds.lean`, proved under standard Lean axioms) shows that for $(n_1, n_2, n_3) = (6, 6, 6)$ over any characteristic-zero field $K$, $r = 2$ lies in `strongCharacterizationSet K (fun _ ↦ 6)` (since $2 \le 6$, $6 - 2 = 4 \le 2^2$, and $W_2 = K^{2,2,2}$ by `distinctCoordTensorSubmodule_two_eq_top`), while $3 \le \mathrm{Q}(6, 6, 6)$ by Theorem 3.12 with $d = 1$. Hence $\mathrm{Q}(6, 6, 6)$ is not the least element of that set.
- **Adjusted formulation formalized**: `Papers.arxiv_2205_15168.le_genericSubrank_of_mem_strongCharacterizationSet` and `Papers.arxiv_2205_15168.isGreatest_strongCharacterizationSet` (`Papers/arxiv-2205.15168/SubrankBounds.lean`) prove that every element of `strongCharacterizationSet K n` is at most $\mathrm{Q}(n_1, n_2, n_3)$, and that in characteristic $0$, whenever $n_i - \mathrm{Q}(n_1, n_2, n_3) \le \mathrm{Q}(n_1, n_2, n_3)^2$ for all $i$, $\mathrm{Q}(n_1, n_2, n_3)$ is the greatest element of `strongCharacterizationSet K n`.

## Source & Attribution

- **Title**: *Subrank and optimal reduction of scalar multiplications to generic tensors*
- **Author(s)**: Harm Derksen, Visu Makam, Jeroen Zuiddam
- **Copyright**: Copyright © 2022–2024 Harm Derksen, Visu Makam, Jeroen Zuiddam (2022 arXiv preprint; 2024 JLMS publication; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.15168 (`arXiv:2205.15168v2`); DOI: https://doi.org/10.1112/jlms.12963; Journal of the London Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
