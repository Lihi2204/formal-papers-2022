# Formalization of `arXiv:2209.10803`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A unified study for estimation of order restricted location/scale parameters under the generalized Pitman nearness criterion* by Naresh Garg and Neeraj Misra (`arXiv:2209.10803`).

## Formalization Notes

This file records mathematical discrepancies found while formalizing Naresh Garg and Neeraj Misra, *A unified study for estimation of order restricted location/scale parameters under the generalized Pitman nearness criterion* (`arXiv:2209.10803`, `Paper4.tex`). Every item below is backed by a compiling counterexample on genuine probability measures and densities satisfying all standing assumptions of the paper in [`ErrataCounterexamples.lean`](Papers/arxiv_2209_10803/ErrataCounterexamples.lean), together with a proved sharpened statement.

---

### 1. Strict Inequality (`GPN > 1/2`) in Lemma 3.1, Lemma 4.1, and Shrinkage Theorems

- **Source location**: `Paper4.tex`, Lemma 3.1 (L151–162), Theorem 3.1.1 (L193–212), Theorem 3.2.1 (L547–549), Lemma 4.1 (L701–702), Theorem 4.1.1 (L741–761), Theorem 4.2.1 (L946–947), and their corollaries and applications.
- **Note**: Lemma 3.1 asserts that for any continuous random variable $Y$ with Lebesgue p.d.f. and median $m_Y$, and any nonnegative loss $W : \mathbb{R} \to [0, \infty)$ with $W(0) = 0$, strictly decreasing on $(-\infty, 0)$, and strictly increasing on $(0, \infty)$, one has the strict inequality $\mathrm{GPN} > 1/2$ whenever $c_1 < c_2 \le m_Y$ or $m_Y \le c_2 < c_1$. Lemma 4.1 makes the analogous scale claim on $(0, \infty)$ with $W(1) = 0$. In the proof of Lemma 3.1 (L157, L161), the strict step $P[W(Y - c_2) < W(Y - c_1)] > P[Y \ge m_Y] = 1/2$ can fail at $c_2 = m_Y$ for two independent reasons:
  1. **Discontinuity of $W$ at the minimum ($0$ or $1$)**: if $W$ jumps upward across $0$ (location) or $1$ (scale), then $W(y - c_2) > W(y - c_1)$ can hold on the entire opposite half of the support, yielding $\mathrm{GPN} = 1/2$ rather than $> 1/2$. The same mechanism makes $\mathrm{GPN}(\delta_{\psi^*}, \delta_\psi; \boldsymbol{\theta}) = 1/2$ in Theorem 3.1.1.
  2. **Flat median interval (absence of positive density on both sides of $m_Y$)**: even when $W(t) = |t|$ (or $|t - 1|$) is continuous, if $Y$ has zero density on an interval adjacent to $m_Y$, the event $\{W(Y - c_2) < W(Y - c_1)\}$ can agree almost surely with $\{Y \le m_Y\}$ (or $\{Y \ge m_Y\}$), again giving $\mathrm{GPN} = 1/2$.
- **Counterexamples** (`ErrataCounterexamples.lean`):
  - **Lemma 3.1 (discontinuous $W$)**: `W_loc_disc` ($W(t) = 10 - t$ for $t < 0$, $t$ for $t \ge 0$) with `μ_unif_sym` ($\mathrm{Uniform}(-1, 1)$) at $c_1 = -1 < c_2 = 0 = m_Y$ gives `locCondGPN = 1/2` (`isGeneralLocationLoss_W_loc_disc`, `μ_unif_sym_props`, `erratum1a_locCondGPN_eq_half`).
  - **Lemma 3.1 (gap at median)**: `μ_gap_loc` ($\mathrm{Uniform}((-2, -1) \cup (1, 2))$, median $m_Y = -1$) with $W(t) = |t|$ at $c_2 = -1 < c_1 = 1$ gives `locCondGPN = 1/2` (`μ_gap_loc_props`, `erratum1b_locCondGPN_eq_half`).
  - **Theorem 3.1.1 (discontinuous $W$)**: `f_box` (uniform density on $(-1, 1)^2$, satisfying `HasStrictMedianNeighborhood` everywhere on the conditional support) with `W_loc_disc`, $l(t) = -t/2$, $u(t) = 1$, $\psi(t) = -t/2 - 1$ gives $\mathrm{GPN} = 1/2$ at $\boldsymbol{\theta} = (0, 0)$ (`f_box_cond_props`, `erratum1c_f_box_gpn_eq_half`), giving a counterexample to `IsGenPitmanNearerEverywhere`. Moreover, with the bivariate normal density `bivariateNormalZeroPDF 1 2 (1/2)` ($\alpha = 1$), `W_loc_disc`, $l = u = 0$, and $\psi = -1$, one obtains $\mathrm{GPN} = 1/2$ for every $\boldsymbol{\theta}$, giving a counterexample to even `IsGenPitmanNearer` (`erratum1c_normal_not_isGenPitmanNearer`).
  - **Lemma 4.1 (discontinuous $W$ and gap at median)**: `W_scale_disc` on `μ_scale_unif` ($\mathrm{Uniform}(1/2, 3/2)$) at $c_1 = 1/2 < c_2 = 1 = m_Y$ (`erratum1d_scale_disc_gpn_eq_half`) and $|t - 1|$ on `μ_gap_scale` ($\mathrm{Uniform}((1/2, 1) \cup (2, 5/2))$, median $1$) at $c_2 = 1 < c_1 = 3$ (`erratum1d_gap_scale_gpn_eq_half`) both yield $\mathrm{GPN} = 1/2$.
- **Amended statements**:
  - The non-strict bound $\mathrm{GPN} \ge 1/2$ holds with no extra assumptions (`half_le_genPitmanNearness_location_const`, `half_le_genPitmanNearness_scale_const`, `location_{first,second}_shrinkage_gpn_ge_half`, `scale_{first,second}_shrinkage_gpn_ge_half`).
  - The strict bound $\mathrm{GPN} > 1/2$ holds under `HasStrictMedianNeighborhood` at the median together with `ContinuousAt W 0` (location) or `ContinuousAt W 1` (scale), or whenever $c_2 \ne m_Y$ (`half_lt_genPitmanNearness_location_const`, `half_lt_genPitmanNearness_scale_const`, `LocationTheorems.lean`, `ScaleTheorems.lean`). In all parametric examples (normal, exponential, gamma, power), `HasStrictMedianNeighborhood` is proved unconditionally from the explicit conditional densities, so only `ContinuousAt W 0` (or `ContinuousAt W 1`) is added.

---

### 2. Example 3.1.1, Case III(i): $\delta_{1,\mathrm{HP}}$ Does Not Dominate $\delta_{1,\mathrm{PDT}}$ When $\alpha > 1$

- **Source location**: `Paper4.tex`, Example 3.1.1, Case III(i) (L345–355).
- **Note**: For $\alpha > 1$, the source states that both $\delta_{1,\mathrm{RMLE}}(\mathbf{X})$ and $\delta_{1,\mathrm{HP}}(\mathbf{X}) = X_1 - (\alpha - 1)\max\{0, D\}$ are Pitman nearer to $\theta_1$ than $\delta_{1,\mathrm{PDT}}(\mathbf{X}) = \delta_{1,\mathrm{PNLEE}}(\mathbf{X}) = X_1$. While $\delta_{1,\mathrm{RMLE}}$ does dominate $X_1$ (since $u^{(1)}(t) = -(1 - \alpha)t = (\alpha - 1)t$ is negative for $t < 0$ and positive for $t > 0$, so clamping $\psi(t) = 0$ down to $u^{(1)}(t)$ acts on $t < 0$), $\delta_{1,\mathrm{HP}}$ instead shifts $\psi(t)$ *upward* to $(\alpha - 1)t$ on $t > 0$, moving in the reversed direction when $\lambda = \theta_2 - \theta_1$ is large (where $D \approx \lambda > 0$ and $m_\lambda^{(1)}(t) = (1 - \alpha)(\lambda - t)$ can be negative while $(\alpha - 1)D$ is large and positive). In fact, $\mathrm{GPN}(\delta_{1,\mathrm{HP}}, \delta_{1,\mathrm{PDT}}; (\theta_1, \theta_1 + \lambda)) \to 0$ as $\lambda \to \infty$.
- **Counterexample** (`ErrataCounterexamples.lean`): For $(\sigma_1, \sigma_2, \rho) = (1, 2, 4/5)$ (so $\alpha = 4/3 > 1$, `erratum2_bivNormAlpha_eq`), absolute error loss $W(t) = |t|$, and $\boldsymbol{\theta} = (0, 20) \in \Theta_0$, pushing forward to independent standard normals and applying Cauchy–Schwarz and Markov's inequality yields $\mathrm{GPN}(\delta_{1,\mathrm{HP}}, \delta_{1,\mathrm{PDT}}; (0, 20)) < 1/2$ (`erratum2_gpn_lt_half`), giving a counterexample to `IsGenPitmanNearer` (`erratum2_not_isGenPitmanNearer`).
- **Formalized statement**: `bivNorm_example311_caseIII_i` (`LocationNormal.lean`) proves that $\delta_{1,\mathrm{RMLE}}$ dominates $\delta_{1,\mathrm{PDT}} = \delta_{1,\mathrm{PNLEE}}$ everywhere on $\Theta_0$ for $\alpha > 1$ (and `bivNorm_example311_caseIII_ii` proves that $\delta_{1,\mathrm{HP}}^*$ dominates $\delta_{1,\mathrm{HP}}$).

---

### 3. Example 3.2.1: Boundary Coincidence at $\alpha = 0$

- **Source location**: `Paper4.tex`, Example 3.2.1 (L586–611).
- **Note**: Example 3.2.1 asserts without excluding $\alpha = 0$ that $\delta_{2,\mathrm{PNLEE}}^*(\mathbf{X}) = \delta_{2,\mathrm{RMLE}}(\mathbf{X})$ is Pitman nearer to $\theta_2$ than $\delta_{2,\mathrm{PNLEE}}(\mathbf{X}) = X_2$. When $\alpha = 0$ (i.e., $\sigma_2 = \rho \sigma_1$, which occurs whenever $0 < \rho < 1$ and $\sigma_2 = \rho \sigma_1$), the two estimators are identically equal ($\delta_{2,\mathrm{PNLEE}}^* = X_2 = \delta_{2,\mathrm{PNLEE}}$), so $\mathrm{GPN} = 1/2$ for all $\boldsymbol{\theta} \in \Theta_0$.
- **Counterexample** (`ErrataCounterexamples.lean`): For $(\sigma_1, \sigma_2, \rho) = (2, 1, 1/2)$, $\alpha = 0$, $\delta_{2,\mathrm{PNLEE}}^* = \delta_{2,\mathrm{PNLEE}}$, $\mathrm{GPN} = 1/2$ for all $W$ and $\boldsymbol{\theta}$, and `¬ IsGenPitmanNearer` (`erratum3_alpha_zero`).
- **Formalized statement**: `bivNorm_example321_pnleeStar_nearer` and `bivNorm_example321_rmle_nearer` (`LocationNormal.lean`) prove strict dominance everywhere on $\Theta_0$ under the condition $\alpha \ne 0$ (with `bivNormEst2PNLEEStar_zero` recording the $\alpha = 0$ identity).

---

### 4. Example 4.1.1(iii): Boundary Coincidence at $\nu(\alpha_1 + \alpha_2) = \alpha_1$

- **Source location**: `Paper4.tex`, Example 4.1.1(iii) (L844–847).
- **Note**: Example 4.1.1(iii) asserts for all $\alpha_1, \alpha_2 > 0$ that $\delta_{1,\mathrm{UE}}^*(\mathbf{X}) = \max\bigl\{\frac{X_1}{\nu(\alpha_1 + \alpha_2)}, \min\bigl\{\frac{X_1}{\alpha_1}, \frac{X_1 + X_2}{\nu(\alpha_1 + \alpha_2)}\bigr\}\bigr\}$ is Pitman nearer to $\theta_1$ than $\delta_{1,\mathrm{UE}}(\mathbf{X}) = X_1 / \alpha_1$. However, whenever $\nu(\alpha_1 + \alpha_2) = \alpha_1$ (which occurs along a curve with $0 < \alpha_2 < 1/3$), $\delta_{1,\mathrm{UE}}^*(\mathbf{X}) = \frac{X_1}{\alpha_1} = \delta_{1,\mathrm{UE}}(\mathbf{X})$ identically, giving $\mathrm{GPN} = 1/2$ for every $\boldsymbol{\theta} \in \Theta_0$.
- **Counterexample** (`ErrataCounterexamples.lean`): Taking $\alpha_1 = \ln 2 > 0$ and $\alpha_2 = 1 - \ln 2 > 0$ gives $\alpha_1 + \alpha_2 = 1$ and $\nu(1) = \ln 2 = \alpha_1$ (`erratum4_params`), whence $\delta_{1,\mathrm{UE}}^* = \delta_{1,\mathrm{UE}}$ on $(0, \infty)^2$, $\mathrm{GPN} = 1/2$ for all $W$ and $\boldsymbol{\theta} \in \Theta_0$, and `¬ IsGenPitmanNearer` (`erratum4_ueStar_eq_ue`).
- **Formalized statement**: `gammaEst1UEStar_nearer_ue` (`ScaleGamma.lean`) proves strict dominance everywhere on $\Theta_0$ under the sharp condition $\nu(\alpha_1 + \alpha_2) \ne \alpha_1$, with `gammaEst1UEStar_nearer_ue_of_one_third_le` establishing the sufficient condition $\alpha_2 \ge 1/3$ via Chen–Rubin's bound.

---

### 5. Boundary Quantifier and Weak-Inequality Conditions in Intermediate-Estimator Corollaries

- **Source locations**:
  - `Paper4.tex`, Example 3.1.1, Case III(iv) (L370) and Case IV(iv) (L405);
  - `Paper4.tex`, Example 3.1.2(iii)–(iv) (L452–453);
  - `Paper4.tex`, Example 3.2.2(iii) (L631);
  - `Paper4.tex`, Example 4.1.2(ii) (L887);
  - `Paper4.tex`, Example 4.2.2(ii) (L1030).
- **Note**: These seven intermediate-estimator families fall into two boundary patterns:
  1. **Weak inequality allowing equality with the baseline estimator** (`3.1.1 Case III(iv)`, `3.1.1 Case IV(iv)`, `3.1.2(iv)`): using $\le$ rather than $<$ at the baseline endpoint permits choosing $\psi_{1,0}$ identically equal to the baseline profile $\psi$, yielding $\delta_{\psi_{1,0}} = \delta_\psi$ and $\mathrm{GPN} = 1/2$ everywhere.
  2. **Closed boundary cutoff creating an impossible strict inequality at the cutoff point** (`3.1.2(iii)`, `3.2.2(iii)`, `4.1.2(ii)`, `4.2.2(ii)`): quantifying the strict/non-strict double inequality over $t \le t_0$ rather than $t < t_0$ makes the lower and upper bounds coincide at $t = t_0$, so no function $\psi_{i,0}$ satisfies the stated condition at $t_0$ (making the claim vacuously true).
- **Counterexamples** (`ErrataCounterexamples.lean`):
  - `erratum5_311_caseIII_iv`: $\psi_{1,0}(t) = 0$ ($t < 0$), $-(1 - \alpha)t$ ($t \ge 0$) satisfies the stated bounds in Example 3.1.1 Case III(iv) yet recovers $\delta_{1,\mathrm{HP}}$ identically ($\mathrm{GPN} = 1/2$).
  - `erratum5_311_caseIV_iv`: $\psi_{1,0}(t) = \max\{0, -t\}$ satisfies the stated bounds in Example 3.1.1 Case IV(iv) yet recovers $\delta_{1,\mathrm{PDT}}$ identically ($\mathrm{GPN} = 1/2$).
  - `erratum5_312_iv`: $\psi_{1,0}(t) = \max\{0, -t\}$ satisfies the stated bounds in Example 3.1.2(iv) yet recovers $\delta_{1,\mathrm{RMLE}}$ identically ($\mathrm{GPN} = 1/2$).
  - `erratum5_312_iii`, `erratum5_322_iii`, `erratum5_412_ii`, `erratum5_422_ii`: prove nonexistence (`¬ ∃ ψ, ...`) of any function satisfying the stated inequalities at the respective boundary points $t_0 = -\frac{\sigma_1^2}{\sigma_1+\sigma_2}\ln 2$, $t_0 = \frac{\sigma_2^2}{\sigma_1+\sigma_2}\ln 2$, $t_0 = 2^{\alpha_2/(\alpha_1(\alpha_1+\alpha_2))}$, and $t_0 = 2^{-\alpha_1/(\alpha_2(\alpha_1+\alpha_2))}$.
- **Amended statements**:
  - Strict inequality against the baseline profile (`<` instead of `≤`) in `bivNorm_example311_caseIII_iv`, `bivNorm_example311_caseIV_iv` (`LocationNormal.lean`), and `expEst1_intermediate_nearer_rmle` (`LocationExponential.lean`).
  - Open cutoff `t < t₀` with equality for `t ≥ t₀` in `expEst1_intermediate_nearer_pnlee`, `expEst2_intermediate_nearer_pnlee` (`LocationExponential.lean`), `powerEst1_intermediate_nearer_pnsee`, and `powerEst2_intermediate_nearer_pnsee` (`ScalePower.lean`).

## Source & Attribution

- **Title**: *A unified study for estimation of order restricted location/scale parameters under the generalized Pitman nearness criterion*
- **Author(s)**: Naresh Garg, Neeraj Misra
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2209.10803 (`arXiv:2209.10803v1`); arXiv math.ST (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All mathematical definitions, propositions, lemmas, theorems, corollaries, and parametric examples in Sections 2–4 of `Paper4.tex` are formalized inside `namespace Papers.arxiv_2209_10803` using canonical probability distributions and quantile APIs (`gaussianReal`, `expMeasure`, `gammaMeasure`, `betaMeasure`, `bivariateStdNormal`, `Measure.quantile`, and Chen–Rubin gamma-median bounds).
- **Source discrepancies**: Five statements in `arXiv:2209.10803` require sharpened hypotheses or boundary corrections; each is documented with a compiling counterexample and a proved amended statement in [Formalization Notes](#formalization-notes) and [`ErrataCounterexamples.lean`](Papers/arxiv_2209_10803/ErrataCounterexamples.lean).
- **Non-theorem empirical content**: Section 5 (`Paper4.tex` L1064–1218) presents a Monte Carlo simulation study (Tables 1–6, based on 10,000 simulated samples per configuration) with no mathematical theorems and is outside the scope of formal proof.

## Module Inventory

| Module | Contents | Source (`Paper4.tex`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2209_10803/Defs.lean) | `pitmanNearness`, `IsPitmanNearer`, `genPitmanNearness`, `IsGenPitmanNearer`, `IsGenPitmanNearest`, Chebyshev's association inequality, `orderedLocationSet`, `orderedScaleSet`, `IsGeneralLocationLoss`, `IsGeneralScaleLoss`, `HasStrictMedianNeighborhood`, monotone-ratio quantile shift | Section 2 (Defs. 2.1–2.3, Prop. 2.1), Sections 3–4 setup |
| [`LocationModel.lean`](Papers/arxiv_2209_10803/LocationModel.lean) | Lemma 3.1 (weak and sharp strict forms), unrestricted `PNLEE` optimality, `IsBivariateDensity`, `bivariateLocationMeasure`, conditional densities/laws/medians given `D = X₂ - X₁`, and `GPN` integral disintegration | Section 3 (L131–181, L531–544) |
| [`LocationTheorems.lean`](Papers/arxiv_2209_10803/LocationTheorems.lean) | Theorems 3.1.1 & 3.2.1 (`location_{first,second}_shrinkage*`), Corollaries 3.1.1–3.1.2 & 3.2.1–3.2.2, and Lemmas 3.1.1 & 3.2.1 (`locCondMedian{1,2}_{monotone,antitone}_of_{crossMul,ratio}`) | Sections 3.1–3.2 (L193–262, L546–570) |
| [`LocationNormal.lean`](Papers/arxiv_2209_10803/LocationNormal.lean) | Bivariate normal location family (`bivariateNormalZeroPDF`, `bivNormAlpha`), Example 3.1.1 Cases I–IV (`bivNorm_example311_case*`), and Example 3.2.1 (`bivNorm_example321_*`) | Examples 3.1.1 & 3.2.1 (L285–416, L586–611) |
| [`LocationExponential.lean`](Papers/arxiv_2209_10803/LocationExponential.lean) | Independent shifted exponential location family (`bivariateExpZeroPDF`, `σHarm`), Example 3.1.2 (`expEst1*`), and Example 3.2.2 (`expEst2*`) | Examples 3.1.2 & 3.2.2 (L430–454, L615–632) |
| [`ScaleModel.lean`](Papers/arxiv_2209_10803/ScaleModel.lean) | Lemma 4.1 (weak and sharp strict forms), unrestricted `PNSEE` optimality, `IsBivariatePosDensity`, `bivariateScaleMeasure`, conditional densities/laws/medians given `D = X₂ / X₁`, and `GPN` integral disintegration | Section 4 (L685–736, L932–942) |
| [`ScaleTheorems.lean`](Papers/arxiv_2209_10803/ScaleTheorems.lean) | Theorems 4.1.1 & 4.2.1 (`scale_{first,second}_shrinkage*`), Corollaries 4.1.1–4.1.2 & 4.2.1–4.2.2, and Lemmas 4.1.1 & 4.2.1 (`scaleCondMedian{1,2}_{monotone,antitone}_of_{crossMul,ratio}`) | Sections 4.1–4.2 (L741–783, L946–968) |
| [`ScaleGamma.lean`](Papers/arxiv_2209_10803/ScaleGamma.lean) | Independent gamma scale family (`bivariateGammaZeroPDF`, `gammaMedian`), Chen–Rubin bounds and strict median monotonicity, Example 4.1.1 (`gammaEst1*`), and Example 4.2.1 (`gammaEst2*`) | Examples 4.1.1 & 4.2.1 (L810–850, L988–999) |
| [`ScalePower.lean`](Papers/arxiv_2209_10803/ScalePower.lean) | Independent power-law (`Beta(αᵢ, 1)`) scale family (`bivariatePowerZeroPDF`), Example 4.1.2 (`powerEst1*`), and Example 4.2.2 (`powerEst2*`) | Examples 4.1.2 & 4.2.2 (L861–888, L1008–1030) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2209_10803/ErrataCounterexamples.lean) | Compiling counterexamples on genuine carriers under all standing assumptions of `arXiv:2209.10803` for Formalization notes 1–5 | `## Formalization Notes` |
| [`../arxiv_2209_10803.lean`](Papers/arxiv_2209_10803/) | Top-level umbrella importing all modules above | Sections 2–4 |
