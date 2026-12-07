# Asymptotic Profile of $L^{2}$-Norm of Solutions for Wave Equations with Critical Log-Damping (`arXiv:2209.10154v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This section records two statement discrepancies in the compiled source of Ruy Coimbra Charão and Ryo Ikehata, *"Asymptotic profile of $L^{2}$-norm of solutions for wave equations with critical log-damping"*, `arXiv:2209.10154v2` (2022-09-21, `main.tex`), together with compiling Lean 4 counterexamples and amended theorems.

---

### 1. Section 2, Lemma 2.2 — Two-sided exponential equivalence of the high-frequency radial integral

- **Source location**: `arXiv:2209.10154v2`, Section 2, Lemma 2.2 (`main.tex`, lines 223–225), together with the definition of $f(t) \sim g(t)$ as $t \to \infty$ in the Notation paragraph of Section 1 (lines 207–209).
- **Note**: Under the manuscript's equivalence notation $f(t) \sim g(t)$ (meaning $C_1 g(t) \le f(t) \le C_2 g(t)$ for positive constants $C_1, C_2 > 0$ and large $t$), Lemma 2.2 states that for $p \in \mathbb{R}$, $\delta > 0$, and $\mu > 0$, there exists $\alpha > 0$ such that
  $$\int_\delta^\infty (1 + r)^{-\mu t} r^p\,dr \sim e^{-\alpha t} \quad (t \gg 1).$$
  In reality, the exact large-$t$ asymptotic order of this integral is $t^{-1} (1 + \delta)^{-\mu t} = t^{-1} e^{-\mu \log(1 + \delta) t}$ (proved in `lemma2_highFreq_integral_sharp`). No pure exponential $e^{-\alpha t}$ can provide both upper and lower bounds: if $\alpha \le \mu \log(1 + \delta)$, the factor $t^{-1}$ causes the ratio to $e^{-\alpha t}$ to vanish as $t \to \infty$, violating the lower bound $C_1 e^{-\alpha t} \le \int$; if $\alpha > \mu \log(1 + \delta)$, the ratio diverges exponentially, violating the upper bound $\int \le C_2 e^{-\alpha t}$.
- **Lean counterexample**: [`Papers.arxiv_2209_10154.lemma2_twoSided_exp_counterexample`](Papers/arxiv_2209_10154/RadialIntegrals.lean) proves for the admissible parameters $p = 0$, $\delta = 1$, $\mu = 1$:
  $$\neg\,\exists \alpha > 0,\ \exists C_1 > 0,\ \exists C_2 > 0,\ \exists t_0 \in \mathbb{R},\ \forall t \ge t_0,\quad C_1 e^{-\alpha t} \le \int_1^\infty (1 + r)^{-t}\,dr \le C_2 e^{-\alpha t}.$$
- **Amended formalization**:
  - [`Papers.arxiv_2209_10154.lemma2_highFreq_integral_sharp`](Papers/arxiv_2209_10154/RadialIntegrals.lean) establishes the sharp two-sided equivalence $C_1 t^{-1} (1 + \delta)^{-\mu t} \le \int_\delta^\infty (1 + r)^{-\mu t} r^p\,dr \le C_2 t^{-1} (1 + \delta)^{-\mu t}$ for all $p \in \mathbb{R}$, $\delta > 0$, and $\mu > 0$.
  - [`Papers.arxiv_2209_10154.lemma2_highFreq_integral_upper`](Papers/arxiv_2209_10154/RadialIntegrals.lean) establishes the exponential upper bound $\int_\delta^\infty (1 + r)^{-\mu t} r^p\,dr \le C e^{-\alpha t}$ ($t \ge t_0$), which is the only direction used in Sections 2, 3, and 5 of the paper.

---

### 2. Section 3, Lemma 3.1 — Simultaneous constant orientation across parts (1)–(3)

- **Source location**: `arXiv:2209.10154v2`, Section 3.1, Lemma 3.1 (`main.tex`, lines 527–531) and the closing remark in its proof (line 580).
- **Note**: For $\mu > 2$ and $\delta > 0$ defined by $\mu \log(1 + \delta) - 2\delta = 0$, Lemma 3.1 asserts the existence of $\delta_1 \in (0, \delta]$ and a single pair of positive constants $c > 0$, $d > 0$ satisfying on $0 \le r \le \delta_1$ (reading `\log(+r)` on line 530 as `\log(1+r)`):
  1. $c \log(1 + r) \le \lambda_+ - \lambda_- = \sqrt{h(r)} \le d \log(1 + r)$,
  2. $-c r \le \lambda_+ \le -d r$,
  3. $-c \log(1 + r) \le \lambda_- \le -d \log(1 + r)$,

  and line 580 remarks that the same coefficients $c > 0$ and $d > 0$ can be chosen throughout (1)–(3). Because parts (2) and (3) apply minus signs while keeping $c$ on the left and $d$ on the right, (1) requires $c \le d$ and forces $c < \sqrt{\mu^2 - 4}$ at $r = \delta_1 > 0$ (since $\log(1 + \delta_1) < \delta_1$), whereas letting $r \to 0^+$ in (3) forces $(\mu + \sqrt{\mu^2 - 4}) / 2 \le c$, contradicting $c < \sqrt{\mu^2 - 4}$ for every $\mu > 2$ (and likewise (2) reverses $c$ and $d$ relative to (1)).
- **Lean counterexample**: [`Papers.arxiv_2209_10154.not_lemma31_same_constants`](Papers/arxiv_2209_10154/SpectralRoots.lean) proves for every $\mu > 2$ that no $\delta_1 \in (0, \delta]$, $c > 0$, and $d > 0$ can satisfy all three bounds simultaneously.
- **Amended formalization**:
  - [`Papers.arxiv_2209_10154.lemma31_root_bounds`](Papers/arxiv_2209_10154/SpectralRoots.lean) corrects the sign-reversed inequalities in (2)–(3) so that $c > 0$ uniformly denotes the lower magnitude ratio and $d > 0$ uniformly denotes the upper magnitude ratio ($-d r \le \lambda_+ \le -c r$ and $-d \log(1 + r) \le \lambda_- \le -c \log(1 + r)$).
  - [`Papers.arxiv_2209_10154.lemma31_root_bounds_split`](Papers/arxiv_2209_10154/SpectralRoots.lean) preserves the $-c_i \le \dots \le -d_i$ ordering in parts (2) and (3) using independent positive constants $(c_1, d_1)$, $(c_2, d_2)$, and $(c_3, d_3)$.

## Source & Attribution

- **Title**: *Asymptotic profile of $L^{2}$-norm of solutions for wave equations with critical log-damping*
- **Authors**: Ruy Coimbra Charão, Ryo Ikehata
- **Copyright**: Copyright © 2022 Ruy Coimbra Charão and Ryo Ikehata (retained under CC BY 4.0)
- **Source**: [`https://arxiv.org/abs/2209.10154`](https://arxiv.org/abs/2209.10154) (`arXiv:2209.10154v2`, submitted 2022-09-21; `math.AP`; compiled source `main.tex`; no DOI supplied)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) (full legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this formalization are provided without warranties (as-is) pursuant to Section 5 of CC BY 4.0 ([`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation (`README.md`) are an AI-generated formalization adapted and translated into Lean 4 from the above preprint; no endorsement by or affiliation with the original authors or copyright holders is implied.
- **Lean Entrypoint**: [`Papers.arxiv_2209_10154`](Papers/arxiv_2209_10154/) (namespace `Papers.arxiv_2209_10154`)

## Scope

This formalization covers every formalizable definition, lemma, and theorem in the compiled manuscript `arXiv:2209.10154v2` unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no axiomatized external pillars, and no open-conjecture hypotheses:

- **Function spaces & operator model**: Bessel-potential spaces $H^1(\mathbb{R}^n)$ and $H^2(\mathbb{R}^n)$ (`H^{1}`, `H^{2}` on `EuclideanSpace ℝ (Fin n)`), angular-frequency Fourier transform `angularFourier` with Plancherel identities, weighted $L^{1,1}$ space (`weightedL1Norm`) and Ikehata decomposition (`angularFourierIntegral_eq_dataMass_add`), distributional Laplacian `laplacianH2`, and the angular-frequency inner-product space `H1Ang` (`h1AngEquiv`).
- **Well-posedness & Fourier solution formula**: The logarithmic damping operator $L = \log(I + (-\Delta)^{1/2})$ on `logDampingDomain n` (`logDamping`), global `C₀`-semigroup well-posedness on $H^1 \times L^2$ via the Lumer--Phillips and bounded perturbation theorems (`waveSemigroup`, `waveSol`, `waveSolVel`, `existsUnique_waveMildSolution`, `continuousOn_waveSol`, `continuousOn_waveSolVel`, `hasDerivWithinAt_h1ToLp_waveSol`), and the explicit Fourier representation via the $2 \times 2$ ODE fundamental solution matrix (`angularFourier_h1ToLp_waveSol`, `angularFourier_waveSolVel`).
- **External citations proved in full**: Both well-posedness (cited via Lumer--Phillips) and the middle-frequency exponential decay estimate on $[\delta_1, \delta]$ (cited from `[CI-0, Proposition 2.1]`) are proved completely from first principles in [`WaveSemigroup.lean`](Papers/arxiv_2209_10154/WaveSemigroup.lean) and [`SpectralRoots.lean`](Papers/arxiv_2209_10154/SpectralRoots.lean) (`fourier_energy_exp_decay`).
- **Intended-domain joint non-vacuity**: For all $n \ge 1$ and $\mu > 0$, the explicit Schwartz Gaussian initial-data pair `(gaussianInitH1 n, gaussianInitL2 n)` is shown to satisfy $(u_0, u_1) \in (H^1 \cap L^1) \times (L^2 \cap L^{1,1})$ with nonzero velocity mass `dataMass (gaussianInitL2 n) ≠ 0` and exact $t^{1 - n/2}$ upper and lower bounds (`gaussianInit_joint_nonvacuity`).

## Section-to-Module Mapping

| Manuscript Section | Module | Key Declarations (`Papers.arxiv_2209_10154.*`) |
|:--- |:--- |:--- |
| §1 (Eqs. (1.1)–(1.2), $D(L)$, $L$, mild solutions) | [`WaveSemigroup.lean`](Papers/arxiv_2209_10154/WaveSemigroup.lean) | `logDampingDomain`, `logDamping`, `logDampingH1`, `WaveState`, `waveGenerator`, `waveSemigroup`, `waveSol`, `waveSolVel`, `existsUnique_waveMildSolution`, `hasDerivWithinAt_h1ToLp_waveSol` |
| §1–§2 (Fourier transform, $L^{1,1}$, Ikehata decomposition Eq. (2.6), Eq. (2.13), $H^1$/$H^2$, `H1Ang`) | [`AngularFourier.lean`](Papers/arxiv_2209_10154/AngularFourier.lean) | `angularFourier`, `norm_angularFourier`, `weightedL1Norm`, `dataMass`, `cosRemainder`, `sinRemainder`, `angularFourierIntegral_eq_dataMass_add`, `norm_cosRemainder_sub_I_mul_sinRemainder_le`, `h1ToLp`, `laplacianH2`, `H1Ang`, `h1AngEquiv` |
| §1, §2, §6 (Eq. (1.4) threshold $\delta$, $\lambda_\pm$, Lyapunov decay, Eq. (6.2)) | [`SpectralRoots.lean`](Papers/arxiv_2209_10154/SpectralRoots.lean) | `dampingThreshold`, `dampingThreshold_pos`, `dampingThreshold_spec`, `charRootPlus`, `charRootMinus`, `two_sub_log_sq_equiv`, `odeSol0`, `odeSol1`, `odeDeriv0`, `odeDeriv1`, `fourier_energy_exp_decay` |
| §3.1 (Amended Lemma 3.1) | [`SpectralRoots.lean`](Papers/arxiv_2209_10154/SpectralRoots.lean) | `lemma31_root_bounds`, `lemma31_root_bounds_split`, `not_lemma31_same_constants` |
| §2, §4–§6 (Polar integration, Lemma 2.1, amended Lemma 2.2) | [`RadialIntegrals.lean`](Papers/arxiv_2209_10154/RadialIntegrals.lean) | `surfaceArea`, `integral_radial_eq_surfaceArea_mul_Ioi`, `lemma1_lowFreq_integral`, `lemma2_highFreq_integral_upper`, `lemma2_highFreq_integral_sharp`, `lemma2_twoSided_exp_counterexample`, `abs_sin_div_le_one`, `half_le_sin_div_of_Ioc`, `one_sub_exp_neg_div_bounds` |
| §2–§3 (Eqs. (2.1)–(2.2), Eq. (2.5), Eq. (3.4)) | [`FourierRepresentation.lean`](Papers/arxiv_2209_10154/FourierRepresentation.lean) | `angularFourier_h1ToLp_waveSol`, `angularFourier_waveSolVel` |
| §1–§2 (Subcritical $0 < \mu < 2$ and critical $\mu = 2$ profiles: Lemma 2.3, **Theorem 1.1**, **Theorem 1.5**) | [`SubcriticalProfile.lean`](Papers/arxiv_2209_10154/SubcriticalProfile.lean) | `nuOscProfile`, `chiProfile`, `nuCritProfile`, `norm_nuOscProfile_sub_chiProfile_le`, `lemma23_subcritical_profile_error`, `integral_norm_sq_sub_chiProfile_le`, `theorem_1_1_subcritical_profile`, `integral_norm_sq_sub_nuCritProfile_le`, `theorem_1_5_critical_profile` |
| §1 & §3.1 (Supercritical $\mu > 2$ profile Eq. (1.5), Chill--Haraux Eq. (3.6)) | [`SupercriticalProfile.lean`](Papers/arxiv_2209_10154/SupercriticalProfile.lean) | `nuDiffProfile`, `chillHarauxE1`--`chillHarauxE6`, `ode_diffusive_sub_eq_chillHaraux` |
| §3 (Lemma 3.2, Eqs. (3.20) & (3.23), Lemma 3.3, **Theorem 1.3**) | [`SupercriticalProfile.lean`](Papers/arxiv_2209_10154/SupercriticalProfile.lean) | `lemma32_lowFreq_error`, `middleFreq_wave_decay`, `middleFreq_nuDiff_decay`, `lemma33_highFreq_decay`, `theorem_1_3_supercritical_profile` |
| §1 & §4 (Supercritical optimal $L^2$ bounds: **Theorem 1.4**) | [`OptimalDecay.lean`](Papers/arxiv_2209_10154/OptimalDecay.lean) | `nuDiffProfile_ball_bounds`, `theorem_1_4_supercritical_optimal` |
| §1 & §5 (Subcritical optimal $L^2$ bounds: Lemma 5.1, **Theorem 1.2**) | [`OptimalDecay.lean`](Papers/arxiv_2209_10154/OptimalDecay.lean) | `chiProfile_highFreq_decay`, `lemma51_chiProfile_lowFreq`, `theorem_1_2_subcritical_optimal` |
| §1 & §6 (Critical optimal $L^2$ bounds: **Theorem 1.6**, Remarks 1.2 & 1.4, Gaussian witness) | [`OptimalDecay.lean`](Papers/arxiv_2209_10154/OptimalDecay.lean) | `nuCritProfile_highFreq_decay`, `nuCritProfile_ball_bounds`, `theorem_1_6_critical_optimal`, `optimal_decay_all_mu`, `norm_waveSol_dim1_blowup`, `norm_waveSol_dim2_bounded_away`, `gaussianInitH1`, `gaussianInitL2`, `gaussianInit_joint_nonvacuity` |
