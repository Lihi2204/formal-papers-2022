# Formalization of arXiv:2202.12277 — *Solving Optimization Problems with Blackwell Approachability*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Julien Grand-Clément and Christian Kroer, *Solving optimization problems with Blackwell approachability* ([arXiv:2202.12277](https://arxiv.org/abs/2202.12277)), covering the repeated-game Folk theorems, the Conic Blackwell Algorithm (`CBA`) and Conic Blackwell Algorithm Plus (`CBA+`) with polynomial-weight saddle-point convergence rates and alternation descent, closed-form and $O(n \log n)$ conic projections onto lifted simplex, $\ell_p$-ball, and ellipsoidal confidence regions, saddle-point applications to matrix games, distributionally robust logistic regression, and Markov decision processes, and Lean counterexamples alongside amended theorems for six source statement discrepancies.

## Formalization Notes

Statement discrepancies and formalization notes identified in the source archive
(*Solving optimization problems with Blackwell approachability*, Julien Grand-Clément and Christian
Kroer, `arXiv:2202.12277`) are documented below in four parts: (1) exact source location,
(2) mathematical explanation of the counterexample, (3) compiling Lean 4 counterexample under
standard Lean axioms satisfying all remaining original hypotheses, and (4) sharp repaired
theorem(s).

---

### 1. Missing $\sqrt{2}$ Factor in CBA Polar-Distance and Average-Regret Bounds (Theorem 3.1)

1. **Source location**:
   - `text/conic-blackwell-algorithm.tex`, Theorem 3.1, lines 86–94 (average regret bound on line 93) and proof lines 132, 161–162.
2. **Counterexample explanation**:
   In the proof (line 161), the first coordinate $\langle \bm{f}_\tau, \bm{x}_\tau \rangle / \kappa$ of the lifted payoff vector $\bm{v}_\tau = (\langle \bm{f}_\tau, \bm{x}_\tau \rangle / \kappa, -\bm{f}_\tau) \in \mathbb{R} \times \mathbb{R}^n$ is omitted when bounding $\|\bm{v}_\tau\|_2 \le L$. Since $|\langle \bm{f}_\tau, \bm{x}_\tau \rangle / \kappa| \le \|\bm{f}_\tau\|_2 \|\bm{x}_\tau\|_2 / \kappa \le L$, the sharp norm bound is $\|\bm{v}_\tau\|_2 \le \sqrt{2}\,L$, yielding $d(\bm{u}_T, \mathcal{C}^\circ) \le \sqrt{2}\,L \sqrt{\sum_{t=1}^T \omega_t^2}$ and average regret $\le 2 \kappa L \sqrt{\sum_{t=1}^T \omega_t^2} / \sum_{t=1}^T \omega_t$ (factor $2$, not $\sqrt{2}$).

   On $\mathcal{X} = [-1, 1] \subseteq \mathbb{R}^1$ ($\kappa = 1$, $\mathcal{C} = \{(t, x) \mid |x| \le t\}$) with $T = 1$, $\omega_1 = 1$, $x_1 = 1 \in \mathcal{X}$, and $f_1 = 1$ ($L = 1$), we have $\bm{u}_1 = (1, -1) \in \mathcal{C}$, so $d(\bm{u}_1, \mathcal{C}^\circ) = \|\bm{u}_1\|_2 = \sqrt{2} > 1 = L\sqrt{\omega_1^2}$, and the average regret is $(1 \cdot 1 - (-1))/1 = 2 > \sqrt{2} = \sqrt{2}\kappa L \sqrt{\omega_1^2}/\omega_1$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2202_12277/Errata.lean`):
   - `Papers.arxiv_2202_12277.thm21_sqrt2_bound_counterexample`
4. **Sharp amended theorems** (`Papers/arxiv_2202_12277/Algorithm.lean`, `Papers/arxiv_2202_12277/RegretBounds.lean`):
   - `Papers.arxiv_2202_12277.norm_payoffVec_le_sqrt_two_mul` ($\|\bm{v}\|_2 \le \sqrt{2}\,L$)
   - `Papers.arxiv_2202_12277.cba_infDist_polar_le` ($d(\bm{u}_T, \mathcal{C}^\circ) \le \sqrt{2}\,L \sqrt{\sum \omega_t^2}$)
   - `Papers.arxiv_2202_12277.cba_weightedRegretMin_le` and `Papers.arxiv_2202_12277.cba_avgWeightedRegretMin_le` (factor $2 \kappa L$)

---

### 2. Missing $\sqrt{2}$ Factor in CBA+ Norm and Decoupled-Weight Average-Regret Bounds (Theorem 3.3)

1. **Source location**:
   - `text/conic-blackwell-algorithm.tex`, Theorem 3.3, lines 169–173 (line 172) and proof lines 221–225 (lines 222–223, 225).
2. **Counterexample explanation**:
   The identical omission of the first coordinate of $\bm{v}_t$ leads to the bounds $\|\bm{u}_T\|_2 \le L \sqrt{\sum_{t=1}^T \omega_t^2}$ and average regret $\le \sqrt{2}\kappa L (\theta_T / \omega_T) \sqrt{\sum_{t=1}^T \omega_t^2} / \sum_{t=1}^T \theta_t$. With the same $\mathcal{X} = [-1, 1] \subseteq \mathbb{R}^1$, $T = 1$, $\omega_1 = \theta_1 = 1$, $x_1 = 1$, $f_1 = 1$, $\bm{u}_1 = \pi_{\mathcal{C}}(1, -1) = (1, -1)$ satisfies $\|\bm{u}_1\|_2 = \sqrt{2} > 1$ and average regret $2 > \sqrt{2}$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2202_12277/Errata.lean`):
   - `Papers.arxiv_2202_12277.thm23_sqrt2_bound_counterexample`
4. **Sharp amended theorems** (`Papers/arxiv_2202_12277/RegretBounds.lean`):
   - `Papers.arxiv_2202_12277.cbap_norm_le` ($\|\bm{u}_T\|_2 \le \sqrt{2}\,L \sqrt{\sum \omega_t^2}$)
   - `Papers.arxiv_2202_12277.cbap_weightedRegretMin_le` and `Papers.arxiv_2202_12277.cbap_avgWeightedRegretMin_le` (factor $2 \kappa L$)

---

### 3. Unprojected First Iterate $\bm{u}_1$ in Algorithm 1

1. **Source location**:
   - `text/conic-blackwell-algorithm.tex`, prose line 30 ("we always have $\bm{u} \in \mathcal{C}$, which in turn guarantees that $\mathrm{CHOOSEDECISION}_{\mathrm{CBA}^+}(\bm{u}) \in \mathcal{X}$") and Algorithm 1, line 38 ($\bm{u}_1 = \omega_1(\langle \bm{f}_1, \bm{x}_1 \rangle / \kappa, -\bm{f}_1)$ without $\pi_{\mathcal{C}}$), as well as proof line 194 ("using $\bm{u}_1 = \bm{v}_1$").
2. **Counterexample explanation**:
   Without projecting the first iterate onto $\mathcal{C}$, $\bm{u}_1$ can fall outside $\mathcal{C}$ with nonzero first coordinate, causing $\bm{x}_2 = (\kappa / \tilde{u}_1)\hat{\bm{u}}_1 \notin \mathcal{X}$. On $\mathcal{X} = [-1, 1] \subseteq \mathbb{R}^1$ ($\kappa = 1$) with $x_1 = -1/2 \in \mathcal{X}$, $f_1 = 1$, $\omega_1 = 1$, the unprojected first vector $\bm{u}_1 = (-1/2, -1)$ has $\tilde{u}_1 = -1/2 \ne 0$, lies outside $\mathcal{C}$ since $|-1| = 1 > -1/2$, and maps under $\mathrm{CHOOSEDECISION}_{\mathrm{CBA}^+}$ to $(1/(-1/2))(-1) = 2 \notin [-1, 1]$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2202_12277/Errata.lean`):
   - `Papers.arxiv_2202_12277.alg1_unprojected_init_counterexample`
4. **Sharp amended definitions and theorems** (`Papers/arxiv_2202_12277/Algorithm.lean`, `Papers/arxiv_2202_12277/RegretBounds.lean`):
   - `Papers.arxiv_2202_12277.cbapAggregate` initializes $\bm{u}_0 = \pi_{\mathcal{C}}(\omega_0 \bm{v}_0) = \mathrm{updatePayoffCBAp}(\mathcal{C}, \kappa, \bm{0}, \bm{x}_0, \bm{f}_0, \omega_0)$.
   - `Papers.arxiv_2202_12277.cbapAggregate_mem`, `Papers.arxiv_2202_12277.cbapDecision_mem`, `Papers.arxiv_2202_12277.cbap_polar_coneLe_init`, and `Papers.arxiv_2202_12277.cbap_coneLe_weighted_sum` hold uniformly from the very first iterate.

---

### 4. $\ell_\infty$-Ball Residual Identity and $\kappa = 1$ Identification for $p = \infty$ (Proposition 4.4)

1. **Source location**:
   - `text/efficient-implementation.tex`, Proposition 4.4, lines 42–44.
   - `text/appendices.tex`, lines 260, 273, 276–277, 282–285.
2. **Counterexample explanation**:
   Two distinct proof discrepancies occur in the derivation of Proposition 4.4:
   - On line 276, for $\tilde{y} \le 0$ and the box-clipped projection $\hat{y}^*_i(\tilde{y}) = \min(-\tilde{y}, \max(\tilde{y}, \hat{u}_i))$, the derivation writes $\hat{\bm{y}}^*(\tilde{y}) - \hat{\bm{u}} = (\hat{\bm{u}} + \tilde{y}\bm{e})^+$, omitting absolute values on $\hat{u}_i$. At $\hat{u} = -5$ and $\tilde{y} = -1 \le 0$, $\hat{y}^*(-1) - \hat{u} = -1 - (-5) = 4$, whereas $\max(-5 + (-1), 0) = 0$ (and $4^2 = 16 \ne 0$). The componentwise residual magnitude is $\max(|\hat{u}_i| + \tilde{y}, 0)$ (for $\tilde{y} \le 0$).
   - On lines 282–285, the derivation treats the $p = \infty$ primal projection onto $\mathcal{C} = \{(\tilde{y}, \hat{\bm{y}}) \mid \|\hat{\bm{y}}\|_\infty \le \tilde{y}/\kappa\}$ as sharing the $p = 1$ polar projection formula (which has $\kappa = 1$), whereas $\kappa = \max_{\|\bm{x}\|_\infty \le 1} \|\bm{x}\|_2 = \sqrt{n} \ne 1$ for $n \ge 2$ (e.g., $\bm{x} = (1, 1) \in B_\infty(1) \subset \mathbb{R}^2$ has $\|\bm{x}\|_2 = \sqrt{2} > 1$).
3. **Compiling Lean counterexample** (`Papers/arxiv_2202_12277/Errata.lean`):
   - `Papers.arxiv_2202_12277.prop34_proof_identity_counterexample`
4. **Sharp amended definitions and theorems** (`Papers/arxiv_2202_12277/BallProjections.lean`):
   - `Papers.arxiv_2202_12277.sSup_norm_lpBall_top` ($\kappa = \sqrt{|\iota|}$ for $p = \infty$)
   - `Papers.arxiv_2202_12277.linfCone`, `Papers.arxiv_2202_12277.linfConeProjFast`, and `Papers.arxiv_2202_12277.linfConeProjFast_eq_proj` (exact $O(n \log n)$ projection onto $\{(\tilde{y}, \hat{\bm{y}}) \mid \|\hat{\bm{y}}\|_\infty \le c \tilde{y}\}$ for arbitrary $c > 0$ using sorted magnitudes $|\hat{u}_i|$)
   - `Papers.arxiv_2202_12277.l1BallConeProjFast_eq_proj` ($p = 1$, $c = 1$ via Moreau decomposition) and `Papers.arxiv_2202_12277.linfBallConeProjFast_eq_proj` ($p = \infty$, arbitrary $\kappa > 0$, including $\kappa = \sqrt{n}$)

---

### 5. Missing $\bm{x}_0^\top \bm{e} = 1$ Assumption in Ellipsoidal Confidence-Region Reparameterization (Proposition 4.6)

1. **Source location**:
   - `text/efficient-implementation.tex`, lines 52–58 (Proposition 4.6).
   - `text/appendices.tex`, lines 300–302.
2. **Counterexample explanation**:
   Proposition 4.6 assumes only that $\{ \bm{x} \in \mathbb{R}^n \mid \bm{x}^\top \bm{e} = 1 \} \cap \overline{B}_2(\bm{x}_0, \varepsilon_x) \subseteq \Delta(n)$ without explicitly requiring $\bm{x}_0^\top \bm{e} = 1$. Its proof writes $\mathcal{X} = \bm{x}_0 + \varepsilon_x \tilde{B}$ with $\tilde{B} = \{\bm{z} \in \mathbb{R}^n \mid \bm{z}^\top \bm{e} = 0, \|\bm{z}\|_2 \le 1\}$. However, in $\mathbb{R}^2$ with $\bm{x}_0 = (1, 1)$ and $\varepsilon_x = 1/\sqrt{2}$, the intersection $\{\bm{x} \mid x_1 + x_2 = 1\} \cap \overline{B}_2(\bm{x}_0, 1/\sqrt{2})$ is the singleton $\{(1/2, 1/2)\} \subseteq \Delta(2)$ (nonempty), yet $\bm{x}_0 = (1, 1) \in \bm{x}_0 + \varepsilon_x \tilde{B}$ (taking $\bm{z} = \bm{0}$) while $\bm{x}_0 \notin \Delta(2)$, so $\mathcal{X} \ne \bm{x}_0 + \varepsilon_x \tilde{B}$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2202_12277/Errata.lean`):
   - `Papers.arxiv_2202_12277.prop35_confidence_region_counterexample`
4. **Sharp amended theorems** (`Papers/arxiv_2202_12277/BallProjections.lean`):
   - `Papers.arxiv_2202_12277.confidenceRegion_eq_image_helmertMap` (adds the sharp hyperplane hypothesis `∑ j, x₀ j = 1` with `0 ≤ ε`, proving exact equality $\mathcal{X} = \{\bm{x}_0 + \varepsilon V \bm{s} \mid \|\bm{s}\|_2 \le 1\}$)
   - `Papers.arxiv_2202_12277.confidenceRegion_weightedRegretMin_eq` (exact regret reduction to $B_2^{n-1}(1)$)

---

### 6. Omitted Ball Center $\bm{x}_0$ in DRO Logistic-Loss Bound (Appendix F.3)

1. **Source location**:
   - `text/appendices.tex`, Appendix F.3, item 2, lines 394–397.
2. **Counterexample explanation**:
   For $\bm{x} \in \overline{B}_2(\bm{x}_0, \varepsilon_x)$ and $\ell_i(\bm{x}) = \log(1 + \exp(-b_i \bm{a}_i^\top \bm{x}))$, the appendix bounds $|\ell_i(\bm{x})| \le \log(1 + \exp(|b_i| \varepsilon_x \|\bm{a}_i\|_2))$, omitting the center $\bm{x}_0$ (which is nonzero in Section 5.3, where $\bm{x}_0 = (1, \dots, 1)/n$). Taking $n = 1$, $x_0 = 1$, $\varepsilon_x = 0$, $a = 10$, $b = -1$, and feasible $x = x_0 = 1$ gives $|\ell(x)| = \log(1 + e^{10}) > \log 2 = \log(1 + e^0)$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2202_12277/Errata.lean`):
   - `Papers.arxiv_2202_12277.appB3_dro_loss_bound_counterexample`
4. **Sharp amended theorems** (`Papers/arxiv_2202_12277/Applications.lean`):
   - `Papers.arxiv_2202_12277.abs_logisticLoss_le` ($|\ell_i(\bm{x})| \le \log(1 + \exp(|b_i| (\|\bm{x}_0\|_2 + \varepsilon_x) \|\bm{a}_i\|_2))$)
   - `Papers.arxiv_2202_12277.norm_droGradY_le` (general center $\bm{x}_0$)
   - `Papers.arxiv_2202_12277.norm_droGradY_le_of_zero_center` (recovers the exact paper formula when $\bm{x}_0 = \bm{0}$)

---

### 7. Minor Typographical & Source-Precision Notes (Non-Counterexample)

The following minor typographical slips in the LaTeX source do not change the mathematical meaning of the results and are handled cleanly in the formalization:

1. **Weight placement outside summation in Folk-theorem displays**:
   - `conic-blackwell-algorithm.tex:282` (Theorem 3.5), `appendices.tex:41` (Appendix B), and `appendices.tex:96` (Appendix C) typeset $\theta_{t+1}$ (resp. $\omega_t$) outside $\sum_{t=1}^T \langle \bm{g}_t, \bm{y} \rangle$. The intended weighted inner product places the weight inside the sum (`weightedRegretMax` in `FolkTheorem.lean`).
2. **Upper index typo in alternation-drift inequality**:
   - `conic-blackwell-algorithm.tex:289` (Section 3.4, alternation-drift inequality) prints $\sum_{t=1}^{t+1}$ instead of $\sum_{t=1}^T$ (formalized with `Finset.range T` in `FolkTheorem.lean` and `RegretBounds.lean`).
3. **Proof prose typo in Lemma D.1**:
   - `appendices.tex:133` writes $\bm{u}_t + \omega_{t+1}\bm{v}_{t+1} \notin \mathcal{C}$ and drops $\omega_{t+1}$ inside the inner product, whereas the surrounding lines 131 and 135 use $\mathcal{C}^\circ$ and $\omega_{t+1}$ correctly (proved cleanly in `Algorithm.lean`).
4. **Implicit nonnegativity / positivity / boundedness domain guards**:
   - Explicit positivity guards (`0 < κ`, `0 < ω t`, `0 < S_T`, `0 < T`), trajectory membership, and `BddBelow`/`BddAbove` guards (automatically discharged on compact domains) are included throughout to prevent Mathlib totalized-value degeneracies (`x / 0 = 0`, `sInf ∅ = 0`).

## Source & Attribution

- **Title**: *Solving Optimization Problems with Blackwell Approachability*
- **Author(s)**: Julien Grand-Clément, Christian Kroer
- **Copyright**: Copyright © 2024 Julien Grand-Clément, Christian Kroer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.12277 (`arXiv:2202.12277v1`, submitted 2022-02-24; later published in *Mathematics of Operations Research*, 2024, DOI: https://doi.org/10.1287/moor.2023.1376)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Root module**: `Papers/arxiv_2202_12277.lean` (`Papers.arxiv_2202_12277`)
- **Reusable `PaperLib` Infrastructure Built**: `PaperLib.Optimization.Conic.PolarDistance` (Hilbert-space distance-to-cone duality, cone preorder algebra, and perspective conic lifting of bounded closed convex sets)
- **Axioms & Completeness**: Every compiled definition, lemma, proposition, and theorem in Sections 2–5 and Appendices B–G is formalized with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Highlights & Architectural Design

1. **Conic Distance Duality & Perspective Lifting (`PaperLib.Optimization.Conic.PolarDistance`)**:
   - Proved Hilbert-space distance-to-cone duality in arbitrary complete real inner product spaces (no finite-dimensionality restriction): $d(u, K) = \|u - \pi_K(u)\| = \|\pi_{K^\circ}(u)\| = \sup_{w \in K^\circ \cap B_2(1)} \langle u, w \rangle$ (with attainment), $d(u, K^\circ) = \|\pi_K(u)\|$, cone preorder algebra (`ProperCone.ConeLe.add`, `smul`, `of_add_mem_right`), and `infDist_le_norm_of_coneLe`.
   - Built `ProperCone.liftedCone` for perspective conic lifting of bounded closed convex sets at height $\kappa > 0$ in `WithLp 2 (ℝ × E)`, with polar characterization and self-containment $-u \in \mathcal{C}^\circ$ under $\|x\| \le \kappa$.
2. **Repeated-Game Folk Theorems (`FolkTheorem.lean`)**:
   - Formalized `dualityGap`, `weightedAverage`, `weightedRegretMin`, and `weightedRegretMax` over arbitrary real inner product spaces using `TauCeti.subdifferential`, proving the uniform, general weighted, and alternating Folk theorems (both with general boundedness guards and compact automatic discharges).
3. **Conic Blackwell Algorithms (`Algorithm.lean`, `RegretBounds.lean`)**:
   - Formalized `CBA` and `CBA+` (with repaired projected initialization $\bm{u}_0 = \pi_{\mathcal{C}}(\omega_0 \bm{v}_0)$), Blackwell forcing, persistence of non-degeneracy (Lemma D.1), and strict single-step linear descent (Theorem 3.6) for both `CBA+` and `CBA` (filling in the omitted `CBA` proof via Moreau orthogonality).
   - Proved the repaired regret bounds for `CBA` (Theorem 3.1) and decoupled-weight `CBA+` (Theorem 3.3) with sharp constant $2 \kappa L$, polynomial-weight saddle-point convergence rates (Theorem 3.4, both explicit non-asymptotic and `Asymptotics.IsBigO`), and nonpositive alternation drift.
4. **Exact Conic Projections (`SimplexProjection.lean`, `BallProjections.lean`)**:
   - Proved the simplex polar cone (Lemma 4.1), reduced 1D KKT root equation, and an exact constructive `Tuple.sortDesc`-based $O(n \log n)$ projection algorithm onto both the polar cone and the lifted simplex cone via Moreau's decomposition (`simplexPolarProjFast_eq_polar_proj`, `simplexConeProjFast_eq_proj`).
   - Proved unified Hölder-conjugate $\ell_p$-ball lifted cones and polars (Lemma 4.3) for all $1 \le p \le \infty$, connected $p = 2$ to `ProperCone.secondOrderCone` (Proposition 4.5), repaired and proved exact $O(n \log n)$ projections for $p \in \{1, \infty\}$ (Proposition 4.4), constructed the Helmert orthonormal basis for the repaired ellipsoidal simplex confidence-region reduction (Proposition 4.6), and proved the fixed-$\alpha$ bisection characterization (Section 4.4).
5. **Saddle-Point Applications & Six Source Discrepancies (`Applications.lean`, `Errata.lean`)**:
   - Verified the closed-form $\ell_2$-ball proximal update, simplex-ball Lagrangian dual concavity and upper bound $\bar{\mu}$ (Appendix F.2), matrix game bilinearity, distributionally robust logistic regression convexity/concavity and repaired gradient bounds (Appendix F.3), and MDP saddle-point gradient bounds $L_v = 2$ and $L_\mu$ (Appendix G).
   - Committed compiling Lean 4 counterexamples under standard Lean axioms in `Errata.lean` alongside sharp amended theorems for all six source statement discrepancies.

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2202.12277`) | Primary Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2 (Theorem 2.1) | `FolkTheorem.lean` | `Papers.arxiv_2202_12277.folk_dualityGap_le`, `Papers.arxiv_2202_12277.folk_dualityGap_le_of_isCompact` |
| Sec. 3.1 (Algorithm 1) | `Algorithm.lean`, `Errata.lean` | `Papers.arxiv_2202_12277.chooseDecision`, `Papers.arxiv_2202_12277.updatePayoffCBAp`, `Papers.arxiv_2202_12277.cbapAggregate`, `Papers.arxiv_2202_12277.alg1_unprojected_init_counterexample` |
| Sec. 3.2 (Lemma 3.2) | `PolarDistance.lean` | `ProperCone.infDist_eq_sSup_inner_polar_inter_closedBall`, `ProperCone.infDist_polar_eq_norm_of_mem`, `ProperCone.neg_mem_polar_liftedCone_of_mem`, `ProperCone.ConeLe.add`, `ProperCone.ConeLe.of_add_mem_right`, `ProperCone.infDist_le_norm_of_coneLe` |
| Sec. 3.2 (Theorem 3.1) | `RegretBounds.lean`, `Errata.lean` | `Papers.arxiv_2202_12277.cba_infDist_polar_le`, `Papers.arxiv_2202_12277.cba_avgWeightedRegretMin_le`, `Papers.arxiv_2202_12277.thm21_sqrt2_bound_counterexample` |
| Sec. 3.2 (Theorem 3.3) | `RegretBounds.lean`, `Errata.lean` | `Papers.arxiv_2202_12277.cbap_coneLe_weighted_sum`, `Papers.arxiv_2202_12277.cbap_norm_le`, `Papers.arxiv_2202_12277.cbap_avgWeightedRegretMin_le`, `Papers.arxiv_2202_12277.thm23_sqrt2_bound_counterexample` |
| Sec. 3.3 (Theorem 3.4) | `FolkTheorem.lean`, `RegretBounds.lean` | `Papers.arxiv_2202_12277.weighted_folk_dualityGap_le_of_isCompact`, `Papers.arxiv_2202_12277.cba_poly_dualityGap_le_of_le`, `Papers.arxiv_2202_12277.cba_poly_dualityGap_isBigO`, `Papers.arxiv_2202_12277.cbap_poly_dualityGap_le_of_le`, `Papers.arxiv_2202_12277.cbap_poly_dualityGap_isBigO` |
| Sec. 3.4 (Theorem 3.5, Lemma D.1, Theorem 3.6) | `FolkTheorem.lean`, `Algorithm.lean`, `RegretBounds.lean` | `Papers.arxiv_2202_12277.alternating_folk_dualityGap_le_of_isCompact`, `Papers.arxiv_2202_12277.cba_proj_ne_zero_of_le`, `Papers.arxiv_2202_12277.cbap_ne_zero_of_le`, `Papers.arxiv_2202_12277.cbap_alternation_strict_improvement_supNorm`, `Papers.arxiv_2202_12277.cba_alternation_strict_improvement_supNorm`, `Papers.arxiv_2202_12277.cbap_alternation_drift_nonpos` |
| Sec. 4.1 (Lemma 4.1, Proposition 4.2) | `SimplexProjection.lean` | `Papers.arxiv_2202_12277.mem_polar_simplexLiftedCone_iff`, `Papers.arxiv_2202_12277.simplexPolar_proj_eq_of_root`, `Papers.arxiv_2202_12277.simplexPolarProjFast_eq_polar_proj`, `Papers.arxiv_2202_12277.simplexConeProjFast_eq_proj` |
| Sec. 4.2 (Lemma 4.3, Proposition 4.4, Proposition 4.5) | `BallProjections.lean`, `Errata.lean` | `Papers.arxiv_2202_12277.mem_lpBallLiftedCone_iff`, `Papers.arxiv_2202_12277.mem_polar_lpBallLiftedCone_iff`, `Papers.arxiv_2202_12277.l2BallCone_proj_eq`, `Papers.arxiv_2202_12277.l1BallConeProjFast_eq_proj`, `Papers.arxiv_2202_12277.linfBallConeProjFast_eq_proj`, `Papers.arxiv_2202_12277.prop34_proof_identity_counterexample` |
| Sec. 4.3 (Proposition 4.6) | `BallProjections.lean`, `Errata.lean` | `Papers.arxiv_2202_12277.orthonormal_helmertVec`, `Papers.arxiv_2202_12277.range_helmertMap_eq_sum_zero`, `Papers.arxiv_2202_12277.confidenceRegion_eq_image_helmertMap`, `Papers.arxiv_2202_12277.confidenceRegion_weightedRegretMin_eq`, `Papers.arxiv_2202_12277.prop35_confidence_region_counterexample` |
| Sec. 4.4 | `BallProjections.lean` | `Papers.arxiv_2202_12277.liftedCone_dist_sq_eq_sInf`, `Papers.arxiv_2202_12277.fixed_alpha_min_eq_proj` |
| Sec. 5 & App. F–G (Sections 5.1, 5.3, 5.4, Appendices F.2, F.3, G) | `Applications.lean`, `Errata.lean` | `Papers.arxiv_2202_12277.proxBallUpdate_isMinOn`, `Papers.arxiv_2202_12277.droDualArgmin_isMinOn`, `Papers.arxiv_2202_12277.concaveOn_droDualFun`, `Papers.arxiv_2202_12277.droDualUpperBound_spec`, `Papers.arxiv_2202_12277.norm_droGradX_le`, `Papers.arxiv_2202_12277.norm_droGradY_le`, `Papers.arxiv_2202_12277.norm_mdpGradV_le_two`, `Papers.arxiv_2202_12277.norm_mdpGradMu_le`, `Papers.arxiv_2202_12277.appB3_dro_loss_bound_counterexample` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/Optimization/Conic/PolarDistance.lean` | 590 |
| `Papers/arxiv_2202_12277.lean` | 146 |
| `Papers/arxiv_2202_12277/Algorithm.lean` | 1,004 |
| `Papers/arxiv_2202_12277/Applications.lean` | 1,127 |
| `Papers/arxiv_2202_12277/BallProjections.lean` | 1,211 |
| `Papers/arxiv_2202_12277/Errata.lean` | 440 |
| `Papers/arxiv_2202_12277/FolkTheorem.lean` | 1,156 |
| `Papers/arxiv_2202_12277/RegretBounds.lean` | 1,489 |
| `Papers/arxiv_2202_12277/SimplexProjection.lean` | 929 |
| **Total** | **8,092** |
