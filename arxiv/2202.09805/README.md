# Mahler discrete residues and summability for rational functions

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Carlos E. Arreche and Yi Zhang, *Mahler discrete residues and summability for rational functions* (`arXiv:2202.09805v5`), proven under standard Lean axioms.

## Formalization Notes

1. **Section 4.4 (`sec:reduction`), well-definedness of $\bar{f}_1 \tilde{+} \bar{f}_2 := \overline{f_1 + f_2}$ on the image of $\nabla$**:
   In Section 4.4 of `arXiv:2202.09805v5`, the paper defines the Mahler reduction $\bar{f} := f + \Delta(g)$ componentwise by placing the $\theta$-component of $\bar{f}_L$ at the maximal support exponent $i p^h$ occurring in $f_\theta$, and placing the $\tau$-component of $\bar{f}_T$ at level $h(f, \tau)$, and then states:

   > Setting $\bar{f}_1 \,\tilde{+}\, \bar{f}_2 := \overline{f_1 + f_2}$ defines a $\mathbb{K}$-linear structure on $\{\bar{f} \mid f \in \mathbb{K}(x)\}$ such that $\nabla : f \mapsto \bar{f}$ is $\mathbb{K}$-linear and has the desired property that $\mathrm{ker}(\nabla) = \mathrm{im}(\Delta)$.

   Under the paper's definition of $\bar{f}$, the value $\overline{f_1 + f_2}$ depends on the chosen preimages $f_1, f_2$ rather than solely on $\bar{f}_1, \bar{f}_2$ (i.e., $\nabla(f + \Delta(u)) \ne \nabla(f)$ in general, because adding $\Delta(u)$ can increase the maximal support level $h$). For example, for $p = 2$, $f_1 = x$, and $f_2 = x^4 - x^2 = \Delta(x^2)$ in $K(x)$:
   - $\bar{f}_1 = x$ (so $\overline{\bar{f}_1} = x$) and $\bar{f}_2 = 0$ (so $\overline{0} = 0$),
   - $\overline{\bar{f}_1 + \bar{f}_2} = \overline{x + 0} = x$, whereas
   - $\overline{f_1 + f_2} = \overline{x^4 - x^2 + x} = x^4 \ne x$.

   This counterexample is formalized in `Papers.arxiv_2202_09805.mahlerReduction_not_additive` (`Papers/arxiv_2202_09805/MainTheorem.lean`). The scalar homogeneity $\overline{c \cdot f} = c \cdot \bar{f}$ (`mahlerRem_smul`) and the kernel characterization $\bar{f} = 0 \iff f \in \mathrm{im}(\Delta)$ (`isMahlerSummable_iff_mahlerRem_eq_zero`) hold unconditionally as stated. Similarly, while `laurentResidue` ($f_L \mapsto \mathrm{dres}(f_L, \infty)$, `laurentResidue_add` and `laurentResidue_smul` in `LaurentResidues.lean`) is $K$-linear (and `laurentPart` is $K$-linear), the tree discrete residue map $f \mapsto \mathrm{dres}(f, \tau, k)$ (`treeResidue`) depends on the height $h(f, \tau)$ and is $K$-homogeneous rather than additive (for instance, at $p = 3$ and $\tau = \tau(1)$, taking $f_1 = (x - 1)^{-1}$ and $f_2 = \Delta(f_1) = (x^3 - 1)^{-1} - (x - 1)^{-1}$ gives $\mathrm{dres}(f_1, \tau, 1)_1 = 1$ and $\mathrm{dres}(f_2, \tau, 1) = 0$, whereas $f_1 + f_2 = (x^3 - 1)^{-1}$ has height $1$ rather than $0$, so its residue support is disjoint from $\mathcal{C}(\tau) = \{1\}$ and $\mathrm{dres}(f_1 + f_2, \tau, 1)_1 = 0 \ne 1$). Nevertheless, the simultaneous vanishing locus of all Mahler discrete residues $(\mathrm{dres}(f, \infty), (\mathrm{dres}(f, \tau, k))_{\tau, k})$ equals the $K$-subspace $\mathrm{im}(\Delta)$ (`isMahlerSummable_iff_residues_eq_zero`).

2. **Section 4.2.2 (Remark 4.17, cyclic shift equivariance)**:
   In Remark 4.17 of `arXiv:2202.09805v5`, the equivariance under changing the cycle anchor $\tilde{\gamma} = \gamma^{p^j}$ is written as $\mathcal{D}_{\tilde{\gamma}}^{(m)} \circ \mathrm{cyc}_j = \mathcal{D}_\gamma^{(m)}$ and $\mathrm{cyc}_j \circ \mathcal{L}_{\tilde{\gamma}}^{(m)} = \mathcal{L}_\gamma^{(m)}$, omitting a $\mathrm{cyc}_j$ factor on the right-hand side. The mathematically valid conjugation identities $\mathcal{D}_{\tilde{\gamma}}^{(m)} \circ \mathrm{cyc}_j = \mathrm{cyc}_j \circ \mathcal{D}_\gamma^{(m)}$ and $\mathrm{cyc}_j \circ \mathcal{L}_\gamma^{(m)} = \mathcal{L}_{\tilde{\gamma}}^{(m)} \circ \mathrm{cyc}_j$ are proved in `cyclicDiffOp_comp_cycShift` and `cycShift_cyclicInvOp` (`Papers/arxiv_2202_09805/CyclicOperators.lean`), yielding the stated anchor-independence of `torsionResidue`.

3. **Section 4.3 (Proposition 4.18, torsion inductive identity at $n = 0$)**:
   In the proof of Proposition 4.18 (`arXiv:2202.09805v5`), the torsion inductive decomposition of $\bar{f}_\tau^{(n)} = f_\tau + \Delta(g_\tau^{(n)})$ is stated for $0 \le n \le h$, whereas at $n = 0$ one has $\bar{f}_\tau^{(0)} = f_\tau$, whose cycle-level coefficients are $d_\gamma(k, 0, 0, \ell)$ rather than $\hat{d}_\gamma(k, 0, 0, \ell) = \mathcal{L}_\gamma^{(m)}(d_\gamma)(k, 0, 0, \ell)$. The formalization proves the identity cleanly for $1 \le n \le h$ (`treeProj_add_mahlerDelta_torsionTreeCertStep` in `Papers/arxiv_2202_09805/TorsionReduction.lean`) and handles the $h = 0$ case separately (`not_isMahlerSummable_treeProj_of_torsionHeight_zero`).

## Source & Attribution

- **Title**: *Mahler discrete residues and summability for rational functions*
- **Author(s)**: Carlos E. Arreche, Yi Zhang
- **Copyright**: Copyright © 2022 Carlos E. Arreche, Yi Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.09805 (`arXiv:2202.09805v5`); DOI: https://doi.org/10.1145/3476446.3536186; Proceedings of ISSAC 2022 (2022), pp. 525-533
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

Let $K$ be an algebraically closed field of characteristic zero, $K(x)$ (`RatFunc K`) be the field of rational functions over $K$, and $p \ge 2$ be an integer. The *Mahler operator* $\sigma : K(x) \to_K K(x)$ is the $K$-algebra endomorphism sending $x \mapsto x^p$, and $\Delta := \sigma - \mathrm{id}$. A rational function $f \in K(x)$ is *Mahler summable* if $f = \Delta(g)$ for some $g \in K(x)$.

All results in `arXiv:2202.09805v5` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms:

1. **Preliminaries & Decomposition (Section 2)**: Compatible systems of $p$-power roots of unity $(\zeta_{p^n})_{n \ge 0}$, the Laurent–Tree decomposition $K(x) \simeq K[x, x^{-1}] \oplus K(x)_T$, maximal trajectories $\mathbb{Z}/\mathcal{P}$, Mahler trees $\mathcal{T}_M$, Mahler cycles $\mathcal{C}(\tau)$, cycle lengths $e(\tau)$, Mahler supports $\mathrm{supp}(f)$, singular supports $\mathrm{sing}(f, \tau)$, Mahler dispersion $\mathrm{disp}(f, \tau) \in \mathbb{N} \cup \{\infty\}$, and Mahler coefficients $V^m_k(\alpha) = \mathbb{V}^m_k \alpha^{k - pm}$.
2. **Mahler Dispersion and Summability (Section 3)**: Support inclusion $\mathrm{supp}(\Delta(g)) \subseteq \mathrm{supp}(g)$ and dispersion shift $\mathrm{disp}(\Delta(g), \tau) = \mathrm{disp}(g, \tau) + 1$ for every $\tau \in \mathrm{supp}(\Delta(g))$, implying $\mathrm{disp}(f, \tau) \ne 0$ for Mahler summable $f$.
3. **Mahler Discrete Residues & Main Theorem (Section 4)**:
   - At $\infty$: $\mathrm{dres}(f, \infty) \in \bigoplus_{\theta \in \mathbb{Z}/\mathcal{P}} K$ and complete characterization of summability of $f_L$.
   - At non-torsion trees $\tau \not\subset K^\times_t$: bouquets $\beta_h(\gamma)$, height $h(f, \tau)$, recursive coefficients $\hat{c}_\gamma(k, n, i)$, anchor independence, and summability of $f_\tau$.
   - At torsion trees $\tau \subset K^\times_t$: primitive-level root representation, cyclic difference operators $\mathcal{D}_\gamma^{(m)}$ and inverses $\mathcal{L}_\gamma^{(m)}$, recursive coefficients $\hat{d}_\gamma(k, n, i, \ell)$, cycle invariance, and summability of $f_\tau$ (including the height-zero obstruction).
   - Main Theorem (`thm:main`): $f \in K(x)$ is Mahler summable if and only if $\mathrm{dres}(f, \infty) = 0$ and $\mathrm{dres}(f, \tau, k) = 0$ for all $\tau \in \mathcal{T}_M$ and $k \in \mathbb{N}$.
   - Mahler reduction (`sec:reduction`): constructive certificate $g$ and remainder $\bar{f} = f + \Delta(g)$ satisfying $\bar{f} = 0 \iff f \in \mathrm{im}(\Delta)$ (see `## Formalization Notes` for a note on the induced addition law on remainders).
4. **Worked Examples (Section 5)**: Non-torsion summable example (`EG:summable`) and torsion non-summable example $f(x) = 1/(x^6 + 1)$ at $p = 3$ (`EG:nonsummable`).

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2202_09805.Basic` | §2 (`defn:basic`) | `CompatibleRootsOfUnity`, `canonicalRoot`, `mahlerOp`, `mahlerDelta`, `IsMahlerSummable`, `laurentToRatFunc`, `laurentMahlerOp` |
| `Papers.arxiv_2202_09805.TrajectoriesAndTrees` | §2.1 (`sec:trajectories-trees-cycles`) | `Trajectory`, `trajectoryOf`, `trajectoryProj`, `MahlerTree`, `mahlerTreeOf`, `IsTorsionTree`, `mahlerCycle`, `cycleLength`, `cyclePow` |
| `Papers.arxiv_2202_09805.Decomposition` | §2 (`eq:f-decomposition`, `lem:rational-decomposition`) | `IsTreeRatFunc`, `laurentPart`, `treePart`, `isMahlerSummable_iff_laurent_and_tree`, `poleSet`, `poleOrder`, `pfCoeff` |
| `Papers.arxiv_2202_09805.MahlerCoefficients` | §2.4 (`sec:mahler-coefficients`) | `universalMahlerCoeff`, `mahlerCoeff`, `mahlerOp_inv_sub_pow_eq`, `mahlerCoeff_self` |
| `Papers.arxiv_2202_09805.LaurentResidues` | §2.2, §3, §4.1 (`sec:laurent-residues`) | `laurentResidue`, `laurentDisp`, `laurentCert`, `laurentRem`, `isMahlerSummable_laurentToRatFunc_iff` |
| `Papers.arxiv_2202_09805.CyclicOperators` | §4.2.2 (`lem:cyclic-coefficients`, `defn:cyclic-coefficients`) | `cyclicDiffOp`, `cyclicDiffOp_bijective`, `cyclicDiffOp_no_nontrivial_fixed_point`, `cyclicInvOp`, `cycShift_cyclicInvOp` |
| `Papers.arxiv_2202_09805.SupportAndDispersion` | §2.2, §2.3, §3 (`sec:summable-dispersion`) | `singSupp`, `mahlerSupp`, `treeSubspace`, `treeProj`, `mahlerDisp`, `mahlerDisp_eq_add_one_of_mahlerDelta_eq`, `mahlerDisp_ne_zero_of_isMahlerSummable` |
| `Papers.arxiv_2202_09805.NonTorsionResidues` | §4.2, §4.2.1, §4.3 (`sec:non-torsion-residues`) | `bouquet`, `nonTorsionHeight`, `nonTorsionCoeff`, `nonTorsionHatCoeff`, `nonTorsionResidue`, `isMahlerSummable_treeProj_iff_of_not_isTorsionTree` |
| `Papers.arxiv_2202_09805.TorsionResidues` | §4.2, §4.2.2 (`sec:torsion-residues`) | `IsPrimitiveLevelIndex`, `torsionPole`, `exists_unique_torsionPole`, `torsionHeight`, `torsionCoeff`, `torsionHatCoeff`, `torsionResidue` |
| `Papers.arxiv_2202_09805.TorsionReduction` | §4.3 (`sec:proof`, torsion case) | `torsionTreeCert`, `torsionTreeRem`, `torsionTreeRem_eq_sum_torsionResidue`, `isMahlerSummable_treeProj_iff_of_isTorsionTree` |
| `Papers.arxiv_2202_09805.MainTheorem` | §1, §4.3, §4.4 (`thm:main`, `sec:reduction`) | `treeResidue`, `isMahlerSummable_iff_residues_eq_zero`, `mahlerCert`, `mahlerRem`, `isMahlerSummable_iff_mahlerRem_eq_zero`, `mahlerRem_smul`, `mahlerReduction_not_additive` |
| `Papers.arxiv_2202_09805.Examples` | §2.1, §5 (`eg:trees`, `EG:summable`, `EG:nonsummable`) | `not_isTorsionTree_two_three`, `example_summable_isMahlerSummable`, `example_nonsummable_torsionResidue_ne_zero`, `example_nonsummable_not_isMahlerSummable` |
