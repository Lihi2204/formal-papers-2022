# Multi-Randomized Kaczmarz for Latent Class Regression (`arXiv:2212.03962`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, Markov-chain semantics, and convergence theory of the
Multi-Randomized Kaczmarz (MRK) algorithm for latent class linear regression.

## Formalization Notes

Source examined: `AsilomarArxivVersion.tex` (`arXiv:2212.03962v1`,
submitted 2022-12-07).

The main theorem and lemma statements of `arXiv:2212.03962v1`—Theorem 1 (`thm:cond_exp_conv`),
Lemma 1 (`lem:bdd_op_norms`), and Theorem 2 (`thm:almost_sure`)—hold as stated under
the standard standing assumptions of Algorithm 1 (`d > 0`, nonzero rows `M ℓ ≠ 0`, and full-support
row sampling `D ℓ > 0`). Three proof steps in Section 3.2 contain statement discrepancies that are
verified by compiling counterexamples in `Papers/arxiv_2212_03962/Errata.lean` and replaced by
sharp amended bounds in the formal proofs.

### 1. Proof-Step Discrepancies with Compiling Counterexamples

#### 1.1 Section 3.2, Proof of Lemma 1 (`line 237`): Linear vs. Pythagorean orthocomplement bound

- **Source statement** (`AsilomarArxivVersion.tex`, lines 234–238):
  Given $v = v_1 + v_2 \in \mathrm{span}\, R$ with $v_1 \in \mathcal{S}$ and
  $v_2 \in \mathcal{S}^{\perp} \cap \mathrm{span}\, R$, $A = I - \|M_{\ell}\|^{-2} M_{\ell}^T M_{\ell}$,
  and $T$ preserving $\mathcal{S}$ and acting as the identity on $\mathcal{S}^{\perp}$, the proof
  asserts
  $$\|A T v\| \le \|A T v_1\| + \|A v_2\| \le \|v_1\| + \left(1 - \frac{|M_{\ell} v_2|}{\|M_{\ell}\|}\right).$$
- **Note**:
  Because $A$ is an orthogonal projection onto $(\mathbb{R} M_{\ell})^{\perp}$, the exact norm on
  a unit vector $v = v_2$ with $\eta = |M_{\ell} v_2| / \|M_{\ell}\| \in (0, 1)$ is
  $\|A v_2\| = \sqrt{1 - \eta^2}$, which is strictly larger than $1 - \eta$ for every
  $\eta \in (0, 1)$ (`Papers.arxiv_2212_03962.sqrt_one_sub_sq_gt_one_sub`).
- **Lean counterexample**:
  `Papers.arxiv_2212_03962.not_lemma1_line237_linear_bound` (`Errata.lean`) exhibits the full-rank
  $2 \times 2$ matrix $M = \bigl[\begin{smallmatrix} 1 & 0 \\ 1 & 1 \end{smallmatrix}\bigr]$,
  $P_0 = [0]$, $\ell = 1$, and unit vector $v = (0, 1) \in \mathcal{S}^{\perp}$, where
  $\|v_1\| + (1 - |M_1 \cdot v_2| / \|M_1\|) = 1 - 1 / \sqrt{2} < 1 / \sqrt{2} = \|A T v\|$.
- **Formalization**:
  `Papers.arxiv_2212_03962.repaired_lemma1_line237_pythagorean_bound` (`Errata.lean`) proves the
  sharp Pythagorean inequality
  $\|A T v\| \le \|v_1\| + \sqrt{1 - \eta^2}\,\|v\|$, where
  $\eta = \|w - \Pi_{\mathcal{S}} w\| / \|w\| \in (0, 1]$ for $w = M_{\ell} \notin \mathcal{S}$,
  which yields Lemma 1 (`Papers.arxiv_2212_03962.bdd_op_norms_kaczmarz_seq`) when combined with
  $\|A T v\|^2 \le \|v\|^2 - (1 - c_{r'-1}^2)\|v_1\|^2$.

#### 1.2 Section 3.2, Proof of Theorem 2 (`line 258`): Non-membership in `C` vs. basin membership

- **Source statement** (`AsilomarArxivVersion.tex`, line 258):
  Defines
  $$C = \left\{x : \forall i \in \{0, \dots, n\},\ \frac{\varepsilon}{n + 1} \le \|x^{(i)} - x_*^{(i)}\|^2 \le D^2\right\}$$
  and asserts that if the iterates do not lie in $C$, then already $e_k < \varepsilon$.
- **Note**:
  Whenever $n \ge 1$, requiring every coordinate error individually to satisfy
  $\|x^{(i)} - x_*^{(i)}\|^2 \ge \varepsilon / (n + 1)$ causes $x \notin C$ even when
  $\|x^{(0)} - x_*^{(0)}\|^2 = 0$ and $\|x^{(1)} - x_*^{(1)}\|^2 \ge \varepsilon$, so $e(x) \ge \varepsilon$.
  (In addition, line 254 bounds $\|x_k^{(i)}\| \le D$ rather than $\|x_k^{(i)} - x_*^{(i)}\| \le D$,
  which requires shifting the radius by $\max_i \|x_*^{(i)}\|$.)
- **Lean counterexample**:
  `Papers.arxiv_2212_03962.not_theorem2_line258_non_C_implies_sqError_lt` (`Errata.lean`) uses the
  concrete non-degenerate two-class system from `exists_nondegenerate_mrk_system` (`n = 1, d = 2,
  m = 6`) and constructs for every $\varepsilon > 0$ an initial state $x_0$ and a uniform
  reachable-iterate error bound $D > 0$ such that $x_0 \notin C$ while $e(x_0) \ge \varepsilon$.
- **Formalization**:
  See the combined permutation-invariant non-basin repair below (`mrkPermNonBasin`,
  `repaired_theorem2_perm_nonBasin_pos`).

#### 1.3 Section 3.2, Proof of Theorem 2 (`line 263`): Zeros of `g` at relabeled solutions inside `C`

- **Source statement** (`AsilomarArxivVersion.tex`, lines 260–264):
  Defines
  $$g(x^{(0)}, \dots, x^{(n)}) = \max_{\ell \in \{1, \dots, m\}} \min_{i \in \{0, \dots, n\}} \frac{|M_{\ell} x^{(i)} - b_{\ell}|}{\|M_{\ell}\|}$$
  and asserts that $g$ achieves a strictly positive minimum $c > 0$ on $C$ because Assumption 1
  prevents $g$ from vanishing anywhere on $C$.
- **Note**:
  Under Assumption 1 (`IsUniqueUpToRelabeling`), $g(x) = 0$ holds if and only if $x = x_* \circ \sigma$
  for some permutation $\sigma$ (`exists_perm_of_mrkMinStepNorm_eq_zero`). Whenever $n \ge 1$ and
  $\sigma$ has no fixed points (e.g. a transposition for $n = 1$), $x = x_* \circ \sigma$ belongs to
  both the coordinatewise compact set $C$ (for all sufficiently small $\varepsilon > 0$) and the naive
  total-error set $\{x : (\forall i, \|x^{(i)} - x_*^{(i)}\| \le D) \land \varepsilon \le e(x)\}$,
  yet $g(x) = 0$.
- **Lean counterexample**:
  `Papers.arxiv_2212_03962.not_theorem2_line263_minStepNorm_pos_on_C` (`Errata.lean`) instantiates
  the non-degenerate two-class system `exists_nondegenerate_mrk_system` at
  $x_0 = x_* \circ (0\; 1)$ and proves that for every $\varepsilon \in (0, 2\|x_*^{(0)} - x_*^{(1)}\|^2]$
  and uniform reachable error radius $D > 0$, $x_0$ lies in both $C$ and the total-error non-basin
  set while `mrkMinStepNorm M b x₀ = 0`.
- **Formalization**:
  Define the permutation-invariant compact non-basin set
  $$C_{\mathrm{perm}} = \left\{x : (\forall i, \|x^{(i)}\| \le D_{\mathrm{bd}}) \land \varepsilon_{\mathrm{basin}} \le \min_{\sigma} e(x_* \circ \sigma, x)\right\}$$
  (`Papers.arxiv_2212_03962.mrkPermNonBasin` in `Errata.lean`).
  `Papers.arxiv_2212_03962.repaired_theorem2_perm_nonBasin_pos` proves that any bounded state
  outside $C_{\mathrm{perm}}$ lies in the permutation basin $\min_{\sigma} e(x_* \circ \sigma, x) <
  \varepsilon_{\mathrm{basin}}$, that $C_{\mathrm{perm}}$ is compact, and that `mrkMinStepNorm`
  attains a strictly positive minimum $c_{\min} > 0$ on $C_{\mathrm{perm}}$. Combining this with
  uniform positive probability of converging from the permutation basin (`exists_mrk_perm_basin_prob`)
  completes the proof of Theorem 2 (`almostSure_mrk_convergence`).

### 2. Minor Notational and Indexing Notes

- **Theorem 1 proof (`lines 147–194`)**:
  - Line 180 prints $m_j$ in place of $m_i$ in the diagonal entry $\mathbf{A}_{ii}$.
  - Lines 180–182 and 265 write uniform row probabilities ($m_i / m$ and $1 / m$), whereas Algorithm 1
    and the Lean formalization apply to any full-support sampling distribution `D : PMF (Fin m)`.
  - Line 194 reuses $\delta$ for the initial-error bound $e_k < \delta < \varepsilon$, conflicting with
    the failure-probability parameter $\delta$ in Theorem 1.
  - Choosing $\varepsilon \le \varepsilon_{\mathrm{sep}}$ in the formalization ensures the
    misclassification probability vanishes identically ($q = 0$), yielding a direct single-parameter
    contraction proof.
- **Lemma 1 proof (`lines 217, 230–234`)**:
  - Line 217 chooses $c_1 = 0$ although Lemma 1 specifies $c_r \in (0, 1)$; any $c_1 \in (0, 1)$ (such
    as $c_1 = 1/2$) satisfies the statement.
  - Lines 230–234 write $a_n$ for $a_N$ and shift the block boundary index $a_i$ vs. $a_i - 1$ by one.
- **Theorem 2 proof (`lines 266–268`)**:
  - The step-count and lower-bound formulas write $N$ and $B$ without prior definition (denoting an
    error bound such as $(n + 1) D^2$ and the step count $A$, respectively, while $A$ also denotes
    the initial norm bound on line 254).

## Source & Attribution

- **Title**: *Multi-Randomized Kaczmarz for Latent Class Regression*
- **Authors**: Erin George, Yotam Yaniv, Deanna Needell
- **Copyright**: Copyright © 2022 the authors (retained under the source license; no explicit copyright
  line is supplied in the arXiv LaTeX source).
- **Source**: <https://arxiv.org/abs/2212.03962> (`arXiv:2212.03962v1`,
  `AsilomarArxivVersion.tex`, 2022-12-07).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: Both the original preprint and this formalization are provided
  without warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2212_03962.lean`
  and `Papers/arxiv_2212_03962/*.lean`) together with `README.md` is an
  AI-generated adaptation translating the mathematical definitions, statements, and proofs of the
  preprint into Lean 4. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Scope

- **Formalized scope**: Covers all mathematical definitions, assumptions, lemmas, and theorems in
  Sections 1–3 of `AsilomarArxivVersion.tex` (Definition 1,
  Algorithm 1, Assumption 1, Theorem 1, Lemma 1, and Theorem 2), together with concrete
  non-degenerate two-class instantiations (`exists_nondegenerate_mrk_system`,
  `almostSure_nondegenerate_witness`) and compiled proof-step counterexamples and repairs
  (`Errata.lean`, `## Formalization Notes`).
- **Sampling generality**: Although the proof calculations in Sections 3.1–3.2 of the preprint write
  uniform row probabilities (`1 / m`), our formalization proves Theorems 1 and 2 for every
  full-support row-sampling distribution `D : PMF (Fin m)` (`∀ ℓ, 0 < D ℓ`), matching Algorithm 1.
- **Unformalized sections**: Section 4 (*Experimental Results*) presents empirical simulations on
  synthetic Gaussian matrices and the Wisconsin breast cancer dataset, and Section 5 (*Conclusion
  and Future Work*) discusses future directions; neither contains formal mathematical theorems and
  neither is formalized.

## Module Organization

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2212_03962.Defs` | `MRKState`, `IsInClass`, `IsConsistentMultiSystem`, `IsUniqueUpToRelabeling`, Algorithm 1 update/PMF/Markov kernel (`mrkKernel`, `mrkPathLaw`), squared-error functionals (`mrkSqError`, `mrkPermSqError`), `mrkMinStepNorm`, `mrkReachable`, and path-space integrability. |
| `Papers.arxiv_2212_03962.Uniqueness` | Consequences of Assumption 1 (`pairwise_ne_of_isUniqueUpToRelabeling`, `span_pureClassRows_eq_top`), separation threshold (`exists_mrk_sep_threshold`), zero-residual relabeling characterization (`exists_perm_of_mrkMinStepNorm_eq_zero`), and `6 × 2` two-class witness (`exists_nondegenerate_mrk_system`). |
| `Papers.arxiv_2212_03962.ConditionalExpectation` | Local quadratic contraction (`exists_mrk_local_contraction_rate`), staying-event exponential decay (`exists_mrk_basin_staying_prob`), Theorem 1 (`condExp_mrk_convergence`, `condExp_mrk_convergence_at_step`), and permutation-basin entry probability (`exists_mrk_perm_basin_prob`). |
| `Papers.arxiv_2212_03962.AlmostSure` | Lemma 1 (`bdd_op_norms_kaczmarz_seq` via `kaczmarzSeqRestrictedOp`), filtration uniform-lower-bound criterion, Theorem 2 (`almostSure_mrk_convergence`), and end-to-end two-class witness (`almostSure_nondegenerate_witness`). |
| `Papers.arxiv_2212_03962.Errata` | Concrete counterexamples and sharp amended statements for Section 3.2 proof-step discrepancies (lines 237, 258, and 263). |
| `Papers.arxiv_2212_03962` | Root umbrella re-exporting all five modules. |

Supporting general Kaczmarz update sequence and spanning-subset contraction theory lives in
`PaperLib.NumericalAnalysis.LinearAlgebra.KaczmarzSequence`.

## Source Correspondence

| Preprint (`AsilomarArxivVersion.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 1, Definition 1 (`Class`) | `Papers.arxiv_2212_03962.IsInClass`, `IsConsistentMultiSystem` |
| Section 2, Algorithm 1 (`alg:mrk`) | `Papers.arxiv_2212_03962.mrkCoeff`, `mrkSelectMin`, `swapChoicePMF`, `mrkUpdate`, `mrkStepPMF`, `mrkKernel`, `mrkPathLaw` |
| Section 2, Assumption 1 (`asm:unique`) | `Papers.arxiv_2212_03962.IsUniqueUpToRelabeling` |
| Section 2 / 3.1, Theorem 1 (`thm:cond_exp_conv`) | `Papers.arxiv_2212_03962.condExp_mrk_convergence`, `condExp_mrk_convergence_at_step` |
| Section 3.2, Lemma 1 (`lem:bdd_op_norms`) | `Papers.arxiv_2212_03962.bdd_op_norms_kaczmarz_seq` |
| Section 2 / 3.2, Theorem 2 (`thm:almost_sure`) | `Papers.arxiv_2212_03962.almostSure_mrk_convergence` |
