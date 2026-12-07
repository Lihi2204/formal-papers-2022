# Limiting distribution of extremal eigenvalues of d-dimensional random Schrödinger operator (`arXiv:2204.13947`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kaito Kawaai, Yugo Maruyama, and Fumihiko Nakano, *"Limiting distribution of extremal eigenvalues of d-dimensional random Schrödinger operator"*, `arXiv:2204.13947` (*Reviews in Mathematical Physics* 35(2), 2023, 2250041, DOI: `10.1142/S0129055X22500416`).

## Formalization Notes

Statement discrepancies observed while formalizing Kaito Kawaai, Yugo Maruyama, and Fumihiko Nakano, *"Limiting distribution of extremal eigenvalues of d-dimensional random Schrödinger operator"* (`arXiv:2204.13947`; *Reviews in Mathematical Physics* 35(2), 2023, 2250041; `main.tex`). All Lean declarations below live in `namespace Papers.arxiv_2204_13947`.

---

### 1. Subcritical scaling constant in Theorem 3(1) and Lemma 3 for `d ≥ 2`

- **Source location**: `main.tex`, lines 638–657 (Theorem 3(1)), 2519–2556 (Lemma 3), and 2722–2751 (proof), in `arXiv:2204.13947`.
- **Note**: In the subcritical regime $\alpha p < d$, the paper evaluates the lattice-cube sum
  $$\sum_{n \in \Lambda_L} \frac{(\log \langle n \rangle^\alpha)^l}{\langle n \rangle^{\alpha p}}, \qquad \Lambda_L = \{-L, \dots, L\}^d \cap \mathbb{Z}^d,$$
  by comparing it against the spherical radial integral $\alpha^l C_{d-1} \int_1^L x^{d - 1 - \alpha p} (\log x)^l \, dx$ over the ball $|n| \le L$ rather than over the cube $[-L, L]^d$, obtaining
  $$\gamma_{p, k} = \frac{C_{d-1}}{d - \alpha p} \left(\frac{d}{d - \alpha p}\right)^k \qquad (C_{d-1} = |S^{d-1}|).$$
  While this coincides with the cube integral in dimension $d = 1$ (since $[-1, 1]$ equals the closed unit ball and $|S^0| = 2$), for every $d \ge 2$ the cube $[-1, 1]^d$ strictly contains the unit ball with positive corner measure outside it:
  $$\frac{|S^{d-1}|}{d - \alpha p} < \int_{[-1, 1]^d} |y|^{-\alpha p} \, dy.$$
  Consequently, on $\Lambda_L = \{-L, \dots, L\}^d \cap \mathbb{Z}^d$, the rescaled exceedance sum with the spherical constant $\gamma_{p, k}$ converges to a limit strictly greater than $1/x$ whenever $d \ge 2$, so Assumption 2 does not hold.
- **Counterexample and formalization**:
  - `unitSphereArea_div_lt_cubeRpowIntegral` and `subcriticalGammaSphereConst_lt_cubeConst` prove $|S^{d-1}| / (d - s) < \text{cubeRpowIntegral } d\ s$ for all $d \ge 2$ and $s < d$.
  - `not_assumption2_subcriticalGammaSphere_of_two_le`, `not_assumption2_subcriticalGammaSphere_of_eventuallyEq`, and `exists_iid_subcritical_poisson_and_not_sphere` prove that `subcriticalGammaSphere d α p k` fails `Assumption2` for every positive tail agreeing eventually with $x^p (\log x)^{-k}$ and construct an explicit i.i.d. probability space satisfying all standing hypotheses for every $d \ge 2$, $\alpha \ge 0$, $p > 0$ with $\alpha p < d$, and $k \in \mathbb{N}$.
  - `lemma3_subcritical_cube`, `theorem3_part1_cube`, `theorem3_part1_cube_of_eventuallyEq`, and `theorem3_part1_hamiltonianPointProcess_tendsto_poisson` prove the repaired cube statement with `subcriticalGammaCubeConst d α p k = cubeRpowIntegral d (α * p) * (d / (d - α * p))^k`, while `theorem3_part1_one_dim` ($d = 1$) and `lemma3_subcritical_ball` (on the Euclidean lattice ball `euclidBallBox d L`) confirm the spherical constant in those settings.

---

### 2. Critical scaling constant in Theorem 3(2) and Lemma 4 for `k ≥ 1` and `α ≠ 1`

- **Source location**: `main.tex`, lines 660–681 (Theorem 3(2)), 2925–2941 (Lemma 4), and 3006–3016 (proof), in `arXiv:2204.13947`.
- **Note**: In the critical regime $\alpha p = d$, line 3009 writes
  $$\sum_{n \in \Lambda_L} \frac{(\log \langle n \rangle^\alpha)^l}{\langle n \rangle^{\alpha p}} = \frac{C_{d-1}}{l + 1} (\log L)^{l + 1} (1 + o(1)),$$
  dropping the factor $\alpha^l$ from $(\log \langle n \rangle^\alpha)^l = \alpha^l (\log \langle n \rangle)^l$ (compare line 2731 of the subcritical proof, where $\alpha^l$ is retained). Propagating that omission into lines 674–678 and 2930–2934 gives
  $$\gamma_k = \frac{C_{d-1}}{k + 1} p^k$$
  rather than
  $$\gamma_k^{\mathrm{rep}} = \frac{C_{d-1}}{k + 1} (\alpha p)^k = \frac{C_{d-1}}{k + 1} d^k.$$
  Whenever $k \ge 1$ and $\alpha \ne 1$, the sequence with $\gamma_k$ makes $\sum_{n \in \Lambda_L} p_n^{(L)}(x)$ converge to $\alpha^k / x \ne 1 / x$, so Assumption 2 fails. (At the critical exponent $s = \alpha p = d$, the corner contribution between the cube and ball is $O((\log L)^l) = o((\log L)^{l+1})$, so $C_{d-1}$ itself requires no corner correction.)
- **Counterexample and formalization**:
  - `not_assumption2_criticalGamma_of_ne_one`, `not_assumption2_criticalGamma_of_eventuallyEq`, and `exists_iid_critical_poisson_and_not_paper_const` prove that `criticalGamma d p k` fails `Assumption2` for every positive tail agreeing eventually with $x^p (\log x)^{-k}$ and construct an explicit i.i.d. probability space satisfying all standing hypotheses for every $d \ge 1$, $k \ge 1$, $p > 0$ with $\alpha p = d$, and $\alpha \ne 1$.
  - `lemma4_critical`, `theorem3_part2`, `theorem3_part2_of_eventuallyEq`, and `theorem3_part2_hamiltonianPointProcess_tendsto_poisson` prove the amended statement with `criticalGammaRepConst d k = (unitSphereArea d / (k + 1)) * d^k`, and `theorem3_part2_paper_const` confirms agreement with `criticalGamma d p k` whenever $k = 0$ or $\alpha = 1$.

---

### 3. State space `(0, ∞)` vs. `ℝ` for the vague topology in Theorem 2

- **Source location**: `main.tex`, lines 534–540 and 560–562, in `arXiv:2204.13947`.
- **Note**: Theorem 2 defines $\nu$ on $(0, \infty)$ by $\nu([x, \infty)) = 1/x$, and lines 560–562 state *"Here we consider the vague topology on the space of point processes on $\mathbf{R}$."* Pushing $\nu$ forward from $(0, \infty)$ to $\mathbb{R}$ assigns infinite measure $\lim_{a \to 0^+} (1/a - 1) = \infty$ to the compact interval $[0, 1] \subset \mathbb{R}$, so $\nu$ is not locally finite on $\mathbb{R}$ and cannot serve as the intensity measure of a locally finite Poisson point process on $\mathbb{R}$.
- **Counterexample and formalization**:
  - `not_isLocallyFiniteMeasure_map_intensityNu_real` proves `¬ IsLocallyFiniteMeasure (intensityNu.map Subtype.val)` on `ℝ`.
  - `isLocallyFiniteMeasure_intensityNu`, `poissonPointProcessNu`, and `theorem2_hamiltonianPointProcess_tendsto_poisson` formulate the rescaled point processes and vague convergence on the locally compact second-countable space `Set.Ioi (0 : ℝ)` (`(0, ∞)`), matching `main.tex` lines 535–536 and the compactly supported intervals $(a_j, b_j) \subset (0, \infty)$ in Section 3 (lines 2025–2027).

---

### 4. Behavior of $f_{p, k}(x) = x^p (\log x)^{-k}$ near `(0, 1]` in Section 1 and Theorem 3

- **Source location**: `main.tex`, lines 353–359, 410–424, 588–602, and 624–630, in `arXiv:2204.13947`.
- **Note**: Lines 588–602 define $f_{p, k}(x) := x^p (\log x)^{-k}$ ($p > 0$, $k \in \mathbb{N} \cup \{0\}$) without restricting to large $x$ (and line 627 writes the subscript $f_{p, q}$ for $f_{p, k}$), while line 354 requires a probability distribution $\mu$ with $\mu([x, \infty)) = 1 / f(x)$ for all $x > 0$ and Assumption 1 (lines 410–424) requires $f : (0, \infty) \to (0, \infty)$ to be $C^1((0, \infty))$. On $(0, 1]$, for $k \ge 1$, $\lim_{x \to 1^+} x^p (\log x)^{-k} = +\infty$ so no continuous function on $(0, \infty)$ agrees with $f_{p, k}$ on $(1, \infty)$; for $k = 0$, $1 / f_{p, 0}(1/2) = 2^p > 1$, so no probability measure $\mu$ satisfies $\mu([x, \infty)) = 1 / f_{p, 0}(x)$ for all $x > 0$.
- **Counterexample and formalization**:
  - `not_exists_continuousOn_Ioi_eqOn_fPowerLog` ($k \ge 1$) and `not_exists_prob_hasTailInv_fPowerLog_zero` ($k = 0$) prove both obstructions on `(0, ∞)`.
  - `theorem3_part1_cube_of_eventuallyEq` and `theorem3_part2_of_eventuallyEq` prove Theorem 3(1)–(2) for **every** positive $C^1((0, \infty))$ function $f$ satisfying $f(x) = x^p (\log x)^{-k}$ for all sufficiently large $x$, and `fPowerLogTail p k` + `exists_iid_fPowerLogTail` construct a canonical smooth monotone realization on $(0, \infty)$.

## Source & Attribution

- **Title**: *Limiting distribution of extremal eigenvalues of d-dimensional random Schrödinger operator*
- **Author(s)**: Kaito Kawaai, Yugo Maruyama, and Fumihiko Nakano
- **Copyright**: Copyright © 2022 Kaito Kawaai, Yugo Maruyama, and Fumihiko Nakano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.13947 (`arXiv:2204.13947v3`); DOI: https://doi.org/10.1142/S0129055X22500416; *Reviews in Mathematical Physics*, Vol. 35, No. 2 (2023), 2250041.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- **Direct proofs of cited inputs**: Both Dolai's bounded-variance IDS convergence (established via exact discrete sine diagonalization of the finite-box free Laplacian and Hoffman–Wielandt Frobenius stability) and Bai's Hermitian rank inequality (established via subspace dimension intersection) are proved directly from `Mathlib` and `TauCeti`.
- **Point processes on `(0, ∞)` and totalization guards**: Because `intensityNu` (`ν([x, ∞)) = 1 / x`) has infinite mass near `0` on `ℝ` (`not_isLocallyFiniteMeasure_map_intensityNu_real`), `rescaledEigPointProcess` and `poissonPointProcessNu` are formulated on `LocallyFiniteMeasure (Set.Ioi (0 : ℝ))` (`(0, ∞)`). For totalized functions `f : ℝ → ℝ` representing `f : (0, ∞) → (0, ∞)`, `siteExceedProb` and `rescaledEigPointProcess` explicitly guard positivity (`0 < V(n)` and `0 < E_j(L)`) so values of `f` on `(-∞, 0]` are never read.
- **Asymptotic power-log tails and statement discrepancies**: Theorem 3(1)–(2) is proved both for arbitrary positive `C^1((0, ∞))` functions agreeing eventually with `x^p (\log x)^{-k}` (`theorem3_part1_cube_of_eventuallyEq`, `theorem3_part2_of_eventuallyEq`) and for the explicit smooth monotone realization `fPowerLogTail p k` (`exists_iid_fPowerLogTail`). Discrepant scaling constants in Theorem 3(1) (`d ≥ 2`) and Theorem 3(2) (`k ≥ 1`, `α ≠ 1`) are repaired and paired with compiling counterexamples for both `fPowerLogTail` and arbitrary eventually-agreeing tails; see `## Formalization Notes`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv-2204.13947.lean](Papers/arxiv_2204_13947/) | Public umbrella re-exporting all submodules |
| [Defs.lean](Papers/arxiv_2204_13947/Defs.lean) | Boxes, Euclidean/`ℓ^∞` brackets, Hamiltonians, Weyl bounds, spectral measures, Assumptions 1–2, point processes, `intensityNu`, and `exists_iid_of_tailInv` |
| [FreeLaplacianIDS.lean](Papers/arxiv_2204_13947/FreeLaplacianIDS.lean) | Free Laplacian IDS `freeLaplacianIDS`, support `[-2d, 2d]`, `gridAdj` sine diagonalization, Hoffman–Wielandt stability, decaying Cesàro bound |
| [IDSConvergence.lean](Papers/arxiv_2204_13947/IDSConvergence.lean) | Lebesgue absolute continuity `absolutelyContinuous_freeLaplacianIDS`, Hermitian rank inequality, potential truncation, box SLLN, and Theorem 1 (`theorem1_ids_ae_tendsto`) |
| [PotentialPointProcess.lean](Papers/arxiv_2204_13947/PotentialPointProcess.lean) | `α = 0` remark (`assumption2_zero_alpha`), Lemma 1 (`lemma1_{zero,one,two}`), `poissonPointProcessNu`, and First Lemma 2 (`potentialPointProcess_tendsto_poisson`) |
| [PoissonPointProcess.lean](Papers/arxiv_2204_13947/PoissonPointProcess.lean) | Second Lemma 2 (`hamiltonianPointProcess_tendsto_poisson_of_potential`) and Theorem 2 (`theorem2_hamiltonianPointProcess_tendsto_poisson`) |
| [PowerLogTail.lean](Papers/arxiv_2204_13947/PowerLogTail.lean) | Analytic regularity and inverse asymptotics for `fPowerLog`, smooth extension `fPowerLogTail`, `hLogPowInv`, `unitSphereArea`, `cubeRpowIntegral` |
| [LatticeSumAsymptotics.lean](Papers/arxiv_2204_13947/LatticeSumAsymptotics.lean) | Unit-cube tiling asymptotics on `box d L` and `euclidBallBox d L` |
| [PowerLogMain.lean](Papers/arxiv_2204_13947/PowerLogMain.lean) | Lemma 3, Lemma 4, Theorem 3(1)–(2), general asymptotic-tail versions, Poisson corollaries, and counterexample witnesses |
| [ExponentialSeries.lean](Papers/arxiv_2204_13947/ExponentialSeries.lean) | Exponential tail `fExp`, `expDConst`, infinite-product bounds `expProdLim_{lower,upper}_bound` |
| [ExponentialMain.lean](Papers/arxiv_2204_13947/ExponentialMain.lean) | Theorem 4(1), Lemma 5 (`lemma5_shift_reduction`), Theorem 4(2) and its boundedness consequences, and `exists_iid_fExp` |

## Source-to-Lean Map

All declarations live in `namespace Papers.arxiv_2204_13947`.

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Setup (`box`, `H_0`, `V`, `H_L`, `μ_L`, `μ_L^0`, `ν`, Assumptions 1–2) | `box`, `euclidNorm_sub_eq_one_iff`, `freeLaplacianMatrix`, `potentialMatrix`, `hamiltonianMatrix`, `empiricalSpectralMeasure`, `freeEmpiricalSpectralMeasure`, `HasTailInv`, `Assumption1`, `siteExceedProb`, `Assumption2`, `hamiltonianPointProcess`, `potentialPointProcess`, `intensityNu` |
| Free IDS `μ^0` (ac, `supp μ^0 = [-2d, 2d]`, `μ_L^0 →^w μ^0`, lines 287–305) | `freeLaplacianIDS`, `absolutelyContinuous_freeLaplacianIDS`, `support_freeLaplacianIDS_eq`, `tendsto_freeEmpiricalSpectralMeasure` |
| Theorem 1 (lines 324–341, Section 2) | `theorem1_ids_ae_tendsto` |
| `α = 0` remark on Assumption 2 (lines 506–513) | `assumption2_zero_alpha` |
| Lemma 1 (0)–(2) (lines 1104–1141) | `eventually_forall_siteExceedProb_le`, `lemma1_zero`, `lemma1_one`, `lemma1_two` |
| First Lemma 2: `ξ_L^V →^d Poisson(ν)` (lines 1253–1264) | `potentialPointProcess_tendsto_poisson` |
| Second Lemma 2: `ξ_L^V →^d Poisson(ν) ⇒ ξ_L →^d Poisson(ν)` (lines 1893–1901) | `hamiltonianPointProcess_tendsto_poisson_of_potential` |
| Theorem 2 (lines 527–557) | `theorem2_hamiltonianPointProcess_tendsto_poisson`, `not_isLocallyFiniteMeasure_map_intensityNu_real` |
| Lemma 3 & Theorem 3(1) (`α p < d`, lines 632–657, 2519–2556) | `lemma3_subcritical_cube`, `theorem3_part1_cube`, `theorem3_part1_cube_of_eventuallyEq`, `theorem3_part1_hamiltonianPointProcess_tendsto_poisson`, `theorem3_part1_one_dim`, `lemma3_subcritical_ball`, `not_assumption2_subcriticalGammaSphere_of_two_le`, `not_assumption2_subcriticalGammaSphere_of_eventuallyEq`, `exists_iid_subcritical_poisson_and_not_sphere` |
| Lemma 4 & Theorem 3(2) (`α p = d`, lines 660–687, 2913–2941) | `lemma4_critical`, `theorem3_part2`, `theorem3_part2_of_eventuallyEq`, `theorem3_part2_hamiltonianPointProcess_tendsto_poisson`, `theorem3_part2_paper_const`, `not_assumption2_criticalGamma_of_ne_one`, `not_assumption2_criticalGamma_of_eventuallyEq`, `exists_iid_critical_poisson_and_not_paper_const` |
| Theorem 4(1) (`α = 0`, `0 < δ < 1`, lines 786–792) | `assumption1_fExp`, `theorem4_part1_assumption2`, `theorem4_part1`, `theorem4_part1_hamiltonianPointProcess_tendsto_poisson` |
| Lemma 5 (lines 3182–3211) | `lemma5_shift_reduction` |
| Theorem 4(2) & remarks (`α > 0`, `0 < δ ≤ 1`, lines 794–857) | `theorem4_part2`, `tendsto_prob_forall_eigenvalues₀_hamiltonianMatrixInf_le_one`, `prob_forall_eigenvalues₀_hamiltonianMatrixInf_le_lt_one` |
