# Hierarchical Beam Training for Extremely Large-Scale MIMO: From Far-Field to Near-Field (`arXiv:2212.14705v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms of Yu Lu, Zijian Zhang, and Linglong Dai, *Hierarchical Beam Training for Extremely Large-Scale MIMO: From Far-Field to Near-Field* (`arXiv:2212.14705v2`, `NF-WB-TCOM-onecolumn.tex`).

## Formalization Notes

The following two statement discrepancies were identified in the compiled source `NF-WB-TCOM-onecolumn.tex` (`arXiv:2212.14705v2`) during formalization in `Papers/arxiv_2212_14705/GerchbergSaxtonConvergence.lean`.

### 1. Non-strict vs. strict inequality in Lemma 1 ( / )

- **Source location**: Section III-C, **Lemma 1** (line 443), and Appendix A, Eq. (lines 827–831) of `NF-WB-TCOM-onecolumn.tex` (`arXiv:2212.14705v2`).
- **Note**: In the prose of Lemma 1 ("not less than") and in Eq., the paper writes the strict inequality
  $$\|\hat{\bf v}_{(s)}(u,w) - \hat{\bf v}'_{(s)}(u,w)\|_2^2 > \|\hat{\bf v}_{(s+1)}(u,w) - \hat{\bf v}'_{(s)}(u,w)\|_2^2.$$
  From Eq., the difference between the two squared norms equals $2 \|\hat{\bf v}'_{(s)}(u,w)\|_2 (1 - \cos \phi)$, where $\phi$ is the angle between $\hat{\bf v}_{(s)}$ and $\hat{\bf v}'_{(s)}$. Whenever the algorithm reaches a stationary point $\hat{\bf v}_{(s+1)} = \hat{\bf v}_{(s)}$ ($\cos \phi = 1$) or $\hat{\bf v}'_{(s)} = {\bf 0}$, this difference is $0$ rather than strictly positive, so equality holds (consistent with Eq., which subsequently uses the non-strict bound $\le$).
- **Lean counterexample & repair** (`Papers/arxiv_2212_14705/GerchbergSaxtonConvergence.lean`):
  - `Papers.arxiv_2212_14705.lemma1_strict_counterexample_at_fixed_point`: exhibits unit vectors ${\bf u} = {\bf u}' = {\bf w} = [1] \in \mathbb{C}^1$ satisfying all hypotheses of Lemma 1 for which $\|{\bf u}' - {\bf w}\|_2^2 < \|{\bf u} - {\bf w}\|_2^2$ fails.
  - `Papers.arxiv_2212_14705.norm_sub_sq_sub_normalize_eq` and `Papers.arxiv_2212_14705.lemma1_unit_sphere_projection_le`: prove the exact Appendix A identity and the sharp non-strict inequality $\|{\bf u}' - {\bf w}\|_2^2 \le \|{\bf u} - {\bf w}\|_2^2$.
  - `Papers.arxiv_2212_14705.lemma1_unit_sphere_projection_lt_iff`: proves that strict decrease holds if and only if ${\bf w} \ne {\bf 0}$ and ${\bf u} \ne {\bf u}'$.

### 2. Pseudoinverse isometry identity in the overcomplete polar-domain regime

- **Source location**: Section III-C, Eqs.– (lines 455–478) of `NF-WB-TCOM-onecolumn.tex` (`arXiv:2212.14705v2`).
- **Note**: For an overcomplete polar-domain codebook ${\bf A} = [{\bf A}_1, {\bf A}_2] \in \mathbb{C}^{N \times S}$ ($S > N$) with unitary far-field submatrix ${\bf A}_1 \in \mathbb{C}^{N \times N}$, the paper writes ${\bf A}^{\dagger} = [({\bf A}^H)^{-1}, {\bf 0}_{(S-N)\times N}]$ and equates the codeword-plane error $E_{(s)}^0 = \|\hat{\bf v}_{(s+1)} - \hat{\bf v}'_{(s)}\|_2^2$ to the beam-pattern error $\|{\bf g}_{(s+1)} - {\bf g}'_{(s)}\|_2^2$ in Eq.. Because ${\bf A}^{\dagger} = ({\bf A} {\bf A}^H)^{-1} {\bf A} \in \mathbb{C}^{N \times S}$ satisfies ${\bf A}^{\dagger} {\bf A}^H \hat{\bf v}_{(s+1)} = \hat{\bf v}_{(s+1)}$ and ${\bf A}^{\dagger} {\bf g}'_{(s)} = \hat{\bf v}'_{(s)}$, we have
  $$\hat{\bf v}_{(s+1)} - \hat{\bf v}'_{(s)} = {\bf A}^{\dagger}({\bf g}_{(s+1)} - {\bf g}'_{(s)}).$$
  Since ${\bf A}^{\dagger} ({\bf A}^{\dagger})^H = ({\bf A} {\bf A}^H)^{-1} = ({\bf I}_N + {\bf A}_2 {\bf A}_2^H)^{-1}$, ${\bf A}^{\dagger}$ has singular values $(1 + \sigma_i({\bf A}_2)^2)^{-1/2} \le 1$ (with at least one singular value strictly less than $1$ whenever ${\bf A}_2 \ne {\bf 0}$) and an $(S - N)$-dimensional kernel $\ker({\bf A})$ when $S > N$. Hence ${\bf A}^{\dagger}$ is non-expansive ($\|{\bf A}^{\dagger}\|_{\mathrm{op}} \le 1$) rather than an isometry (note that $\|{\bf A}^{\dagger}\|_{\mathrm{op}}$ still equals $1$ when $0 < \operatorname{rank}({\bf A}_2) < N$, since $\sigma_N({\bf A}_2) = 0$). Consequently, $E_{(s)}^0 = \|{\bf g}_{(s+1)} - {\bf g}'_{(s)}\|_2^2$ holds in the square unitary regime (${\bf A}_2$ absent, ${\bf A}^H {\bf A} = {\bf A} {\bf A}^H = {\bf I}_N$), whereas $E_{(s)}^0 < \|{\bf g}_{(s+1)} - {\bf g}'_{(s)}\|_2^2$ and failure of $E_{(s+1)} \le E_{(s)}^0$ can occur when ${\bf A}_2 \ne {\bf 0}$ or $S > N$.
- **Lean counterexample & repair** (`Papers/arxiv_2212_14705/GerchbergSaxtonConvergence.lean`):
  - `Papers.arxiv_2212_14705.gs_overcomplete_counterexample`: constructs an explicit $N = 1, S = 2$ instance with ${\bf A} = [1, 1]$ (${\bf A}_1 = [1]$ unitary, ${\bf A}_2 = [1] \ne {\bf 0}$, ${\bf A} {\bf A}^H = [2]$ invertible), target amplitude $|{\bf g}_{\bf v}| = [1, 0]^T$, and initial phase $[1, 1]^T$, proving $E_{(1)}^0 = 1/4 < 1 = E_{(2)}$.
  - `Papers.arxiv_2212_14705.gs_codewordPlaneError_le_beamPlaneError` and `Papers.arxiv_2212_14705.gs_monotone_chain_unitary`: prove $E_{(s)}^0 \le E_{(s)}$ in full overcomplete generality (whenever ${\bf A}_1$ is unitary and ${\bf A} {\bf A}^H$ is invertible) and the full monotone chain $E_{(s+1)} \le E_{(s)}^0 \le E_{(s)}$ in the square unitary regime.

## Source & Attribution

- **Title**: *Hierarchical Beam Training for Extremely Large-Scale MIMO: From Far-Field to Near-Field*
- **Author(s)**: Yu Lu, Zijian Zhang, Linglong Dai
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2212.14705 (`arXiv:2212.14705v2`); arXiv cs.IT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem and counterexample in `Papers/arxiv_2212_14705/` is proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalized mathematical content**:
  - Section II: Downlink received signal model (`eq1`), spherical-wave near-field array response vector ${\bf b}(\theta, r)$ (`eq6`, `eq7`) with far-field planar-wave distance error bound, polar-domain codebook matrix ${\bf A}$ (`eq8`), piecewise-constant ideal beam pattern (`ideal_bp`, `coverage`), normalized beamforming gain $G({\bf v}, \theta, r)$, fully digital codeword objective `(P1)`, and hybrid digital-analog $b$-bit quantized-phase constraints `(P2)`.
  - Section III & Appendix A: Gerchberg–Saxton (GS) theoretical codeword design (`Algorithm 1`), orthogonal least-squares projection Pythagoras identity, far-field DFT submatrix energy lower bound (`proof9`, `proof8`), exact spherical projection squared-distance identity (`proof5`, `proof4`, `proof6`), sharp non-strict Lemma 1 and strict decrease characterization, monotone convergence chain $E_{(s+1)} \le E_{(s)}^0 \le E_{(s)}$ (`conc`) in the square unitary regime, and explicit counterexamples (`## Formalization Notes`).
  - Section IV: Alternating optimization practical codeword design (`Algorithm 2`), closed-form least-squares digital precoder `(P2.1)` with normal equations and global optimality, row-wise separable quantized-phase subproblems `(P2.2)`, coordinate-wise phase search, hardware-constraint preservation, monotone objective descent across outer iterations, and exhaustive ($2^{b N_{\mathrm{RF}}}$, including $2^{128}$ at $b = 4, N_{\mathrm{RF}} = 32$) versus coordinate-wise ($P_{\max} N N_{\mathrm{RF}} 2^b$) search complexity counts and comparison bounds.
  - Section V & Section VI Table I: Two-dimensional polar-domain coverage cells, child-cell containment, layer-by-layer hierarchical beam search (`Algorithm 3`) with exact target-cell tracking across $L$ layers, strict overhead reduction over exhaustive near-field search, $\mathcal{O}(\log U + \log S)$ logarithmic overhead bound, and the Table I numerical comparison (`512`, `8192`, `16`, `40`, `268`).
- **Empirical simulations**: The Monte Carlo achievable sum-rate curves and beam-pattern heatmaps in Section VI (Figs. 3–6) are numerical simulation plots rather than mathematical theorems and are not formalized.

## Module Map

- `Papers/arxiv_2212_14705.lean`: Top-level umbrella module re-exporting all submodules below.
- `Papers/arxiv_2212_14705/NearFieldModel.lean`: Near-field XL-MIMO channel model, spherical-wave array response, polar-domain codebook, ideal beam pattern, beamforming gain, and quantized-phase matrix constraints (Section II).
- `Papers/arxiv_2212_14705/GerchbergSaxtonConvergence.lean`: Gerchberg–Saxton theoretical codeword algorithm (`Algorithm 1`), Lemma 1 and Appendix A unit-sphere projection geometry, monotone error chain, and formalization notes counterexamples (Section III & Appendix A).
- `Papers/arxiv_2212_14705/PracticalCodewordAO.lean`: Alternating optimization practical hybrid codeword design (`Algorithm 2`), digital least-squares optimality, row-separable quantized phase updates, monotone descent, and search complexity bounds (Section IV).
- `Papers/arxiv_2212_14705/HierarchicalBeamTraining.lean`: Near-field 2D hierarchical beam training (`Algorithm 3`), target-tracking correctness, $\mathcal{O}(\log U + \log S)$ overhead bound, and Table I numerical comparison (Section V & Section VI Table I).
- `## Formalization Notes`: Formalization notes documenting two mathematical discrepancies in `arXiv:2212.14705v2` alongside their Lean counterexamples and amended statements.

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2212_14705'
```
