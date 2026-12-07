# Formalization of *The Importance Markov Chain* (`arXiv:2207.08271v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean
axioms of:

- **Title**: *The importance Markov chain*
- **Authors**: Charly Andral, Randal Douc, Hugo Marival, and Christian P. Robert
- **Venue**: *Stochastic Processes and their Applications* (2024), DOI: `10.1016/j.spa.2024.104316`
- **arXiv**: `2207.08271v3` (`https://arxiv.org/abs/2207.08271v3`)
- **Source license**: CC BY 4.0 (`NOTICE`)

## Formalization Notes

The notes below record mathematical statement discrepancies identified in
`arxiv3_main.tex` (`arXiv:2207.08271v3`), together with:
(1) exact source locations, (2) mathematical explanations, (3) compiling Lean 4 counterexamples
satisfying all remaining stated hypotheses, and (4) sharp amended theorems alongside valid
general cases.

---

### Note 1: Omitted Unbiasedness Hypothesis `(H2)` in Theorem 5

1. **Source location**: `arxiv3_main.tex`, Section 4.4, lines 677–684
   (Theorem 5), referencing `\bar\pi` defined in Section 4.2.1, lines 591–595.
2. **Mathematical explanation & counterexample**: Theorem 5 states *"Assume
   (H1) and (H_lln)"* without including the unbiasedness hypothesis
   `(H2)` (`\sum_{n=0}^\infty \tilde R(x, n) n = \varrho_\kappa(x)`, line 479).
   Because `\bar\pi` in Section 4.2.1 divides by `\kappa` rather than normalizing by
   `\int_{\mathsf{X}} \sum_{n=1}^\infty n \tilde R(x, n) \tilde\pi(\mathrm{d}x)`, omitting
   `(H2)` allows `\bar\pi(\mathsf{X} \times \mathbb{N}) \neq 1`: on `X = Bool` with
   `\tilde\pi = \mathrm{Unif}(\mathrm{Bool})`, `Q = \mathrm{swap}`, `\kappa = 1`, and
   `\tilde R(b, \cdot) = \delta_2`, both `(H1)` and `(H_lln)` hold and `P` is
   a Markov kernel, yet `\bar\pi(\mathrm{Bool} \times \mathbb{N}) = 2 \neq 1` and for the
   `\bar\pi`-integrable observable `g \equiv 1`, the Cesàro averages equal `1` identically and
   cannot converge to `\bar\pi(g) = 2`.
3. **Compiling Lean counterexample**: `Papers.arxiv_2207_08271.erratum_slln_without_unbiased_bool` in
   `Papers/arxiv-2207.08271/Witnesses.lean` (satisfying `IsProbabilityMeasure π₀`,
   `IsMarkovKernel Q`, `Q.Invariant π₀`, `Q.HasUniversalSLLN π₀`, `IsMarkovKernel R₀`,
   `IsMarkovKernel (imcKernel Q R₀)`, `IsProbabilityMeasure ξ`, `Measurable g`, and
   `Integrable g (imcInvariantMeasure π₀ R₀ 1)`).
4. **Sharp amended theorem & general cases**:
   - `Papers.arxiv_2207_08271.hasUniversalSLLN_imcKernel`,
     `Papers.arxiv_2207_08271.ae_tendsto_cesaro_imcKernel`, and
     `Papers.arxiv_2207_08271.ae_tendsto_cesaro_fst_imcKernel` in
     `Papers/arxiv-2207.08271/ExtendedChain.lean` (restoring `IsUnbiasedRepKernel R₀ ϱ`).
   - `Papers.arxiv_2207_08271.hasUniversalSLLN_imcKernel_of_lintegral_pos` in
     `Papers/arxiv-2207.08271/ExtendedChain.lean` (general `R₀`-normalized strong law without
     `IsUnbiasedRepKernel` whenever `0 < ∫⁻ x, ∫⁻ n, (n : ℝ≥0∞) ∂(R₀ x) ∂π₀ < ⊤`).

---

### Note 2: Uncentered vs. Centered Replica Second-Moment Condition in `(H_Poiss)`

1. **Source location**: `arxiv3_main.tex`, Section 4.5, lines 727–731
   (`(H_Poiss)`, specifically line 730) vs. lines 755–756 (the asymptotic variance display) and Appendix
   A.3.2, lines 1563 and 1586–1588.
2. **Mathematical explanation & counterexample**: Line 730 states the replica moment condition in
   `(H_Poiss)` as `\int_{\mathsf{X} \times \mathbb{N}} n^2 h(x)^2 \tilde\pi(\mathrm{d}x)
   \tilde R(x, \mathrm{d}n) < \infty` using the uncentered observable `h(x)^2`, whereas both the
   asymptotic variance integrand `h_0^2(x) \mathrm{Var}_x^{\tilde R}[N]` in Section 4.5 and
   the proof step `\hat\pi f^2 < \infty` for `f(x, n) = n h_0(x)` in Appendix A.3.2 (lines 1586–1588)
   require finiteness for the centered observable `h_0 = h - \pi h`. When `h(x_0) = 0` at a state
   `x_0` where `\pi h \neq 0` and `\tilde R(x_0, \cdot)` has finite mean (`IsUnbiasedRepKernel`)
   but infinite second moment, the uncentered integral vanishes on `\{x_0\} \times \mathbb{N}` while
   the centered integral diverges to `+\infty`: on `X = Bool` with
   `\pi = \tilde\pi = \mathrm{Unif}(\mathrm{Bool})`, `Q = \mathrm{const}(\tilde\pi)`, `\kappa = 1`,
   `h(\mathrm{true}) = 2`, `h(\mathrm{false}) = 0` (`\pi h = 1`, `h_0(\mathrm{false}) = -1`),
   `H(\mathrm{true}) = 1`, `H(\mathrm{false}) = -1`, `\tilde R(\mathrm{true}, \cdot) = \delta_1`,
   and `\tilde R(\mathrm{false}, \cdot) = \frac{3}{4}\delta_0 + \sum_{k=0}^\infty \frac{2}{9}\cdot
   9^{-k} \delta_{3^{k+1}}`, every literal hypothesis of `(H_Poiss)` holds (with uncentered
   integral equal to `2 < \infty`), while `\int n^2 h_0(x)^2 \,\mathrm{d}\hat\pi = \infty`.
3. **Compiling Lean counterexample**: `Papers.arxiv_2207_08271.erratum_clt_uncentered_moment_bool` in
   `Papers/arxiv-2207.08271/Witnesses.lean` (plus
   `Papers.arxiv_2207_08271.exists_not_hasImcPoissonHypothesis_bool` in
   `Papers/arxiv-2207.08271/CentralLimit/VarianceMinimization.lean`).
4. **Sharp amended theorem & general cases**:
   - `Papers.arxiv_2207_08271.HasImcPoissonHypothesis`, `Papers.arxiv_2207_08271.tendstoInDistribution_imc_range`,
     and `Papers.arxiv_2207_08271.tendstoInDistribution_imc_Icc` in
     `Papers/arxiv-2207.08271/CentralLimit.lean` (using `imcCenteredObs π h`).
   - `Papers.arxiv_2207_08271.hasImcPoissonHypothesis_of_literal` in
     `Papers/arxiv-2207.08271/CentralLimit.lean` (recovering `HasImcPoissonHypothesis` from the
     literal uncentered moment bound whenever `\int h \,\mathrm{d}\pi = 0` or
     `\int n^2 \,\mathrm{d}\hat\pi < \infty`).

---

### Note 3: Strict Variance Positivity `\sigma^2(h) > 0` vs. `\sigma^2(h) \ge 0` in Theorem 6

1. **Source location**: `arxiv3_main.tex`, Section 4.5, lines 742–748
   (Theorem 6, line 744).
2. **Mathematical explanation & counterexample**: Line 744 asserts *"Then there exists a constant
   `\sigma^2(h) > 0` such that `n^{-1/2} \sum_{i=1}^n (h(X_i) - \pi h) \Rightarrow
   \mathcal{N}(0, \sigma^2(h))`"*. Constant observables (such as `h \equiv 0` with Poisson solution
   `H \equiv 0`) satisfy every hypothesis of Theorem 6 and yield `\sigma^2(h) = 0`; the
   normalized partial sums vanish identically (`\mathcal{N}(0, 0) = \delta_0`), so weak convergence
   to `\mathcal{N}(0, v)` fails for every `v > 0`.
3. **Compiling Lean counterexample**: `Papers.arxiv_2207_08271.erratum_clt_strict_pos_var_bool` in
   `Papers/arxiv-2207.08271/Witnesses.lean` (and `Papers.arxiv_2207_08271.imcAsympVar_const_zero` in
   `Papers/arxiv-2207.08271/CentralLimit.lean`).
4. **Sharp amended theorem & general cases**: `Papers.arxiv_2207_08271.imcAsympVar_nonneg`, exact
   strict-positivity criterion `Papers.arxiv_2207_08271.imcAsympVar_pos_iff`, and
   `Papers.arxiv_2207_08271.tendstoInDistribution_imc_range` /
   `Papers.arxiv_2207_08271.tendstoInDistribution_imc_Icc` (established for all `\sigma^2(h) \ge 0`) in
   `Papers/arxiv-2207.08271/CentralLimit.lean`.

---

### Note 4: Swapped Dirac Locations in `R_{\mathrm{opt}}` below `\tilde R_{\mathrm{opt}}` (Section 4.6.1)

1. **Source location**: `arxiv3_main.tex`, Section 4.6.1, lines
   809–812 (unnumbered display on line 811 immediately below the `\tilde R_{\mathrm{opt}}` display).
2. **Mathematical explanation & counterexample**: For `\tilde R_{\mathrm{opt}}(x, \cdot) =
   (1 - \{\varrho_\kappa(x)\}) \delta_{\lfloor \varrho_\kappa(x) \rfloor} +
   \{\varrho_\kappa(x)\} \delta_{\lfloor \varrho_\kappa(x) \rfloor + 1}` (Section 4.6.1),
   line 811 writes
   `R_{\mathrm{opt}}(x, \cdot) = (1 - \{\varrho_\kappa(x)\}) \delta_{\lfloor \varrho_\kappa(x) \rfloor}
   + \{\varrho_\kappa(x)\} \delta_{(\lfloor \varrho_\kappa(x) \rfloor - 1)^+}`. By the definition
   `R(x, n) = \tilde R(x, n + 1) / \rho_{\tilde R}(x)` (Section 4.1), when `\varrho_\kappa(x) \ge 1` we have
   `\rho_{\tilde R_{\mathrm{opt}}}(x) = 1`, and shifting `\tilde R_{\mathrm{opt}}(x, \cdot)` down by
   `1` sends `\lfloor \varrho_\kappa(x) \rfloor \mapsto \lfloor \varrho_\kappa(x) \rfloor - 1` (with
   weight `1 - \{\varrho_\kappa(x)\}`) and `\lfloor \varrho_\kappa(x) \rfloor + 1 \mapsto
   \lfloor \varrho_\kappa(x) \rfloor` (with weight `\{\varrho_\kappa(x)\}`). Line 811 swaps the two
   atoms; for instance, at `\varrho_\kappa(\mathrm{true}) = 5/4`, `R_{\mathrm{opt}}` puts mass `3/4`
   at `0` and `1/4` at `1`, whereas line 811 puts `1/4` at `0` and `3/4` at `1`.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2207_08271.erratum_remRepKernel_imcOptRepKernel_swapped_bool` in
   `Papers/arxiv-2207.08271/Witnesses.lean`.
4. **Sharp amended theorem & general cases**: `Papers.arxiv_2207_08271.remRepKernel_imcOptRepKernel`,
   `Papers.arxiv_2207_08271.remRepKernel_imcOptRepKernel_of_lt_one`, and
   `Papers.arxiv_2207_08271.remRepKernel_imcOptRepKernel_of_one_le` in
   `Papers/arxiv-2207.08271/CentralLimit/VarianceMinimization.lean`.

---

### Note 5: Unnormalized Small-Set Minorization Measure `\tilde\nu` in Lemma 2

1. **Source location**: `arxiv3_main.tex`, Section 4.7, lines 838–848
   (Lemma 2) and Appendix A.4.1, line 1644.
2. **Mathematical explanation & counterexample**: Lemma 2 assumes that `C_\eta`
   is a `(1, \varepsilon \nu)`-small set for `Q` (`\eta \in (0, 1)`, `\nu` a probability measure)
   and claims there exists a **probability measure** `\tilde\nu` on `\mathsf{X} \times \mathbb{N}`
   such that `C_\eta \times \{0\}` is `(1, \varepsilon \tilde\nu)`-small for `P`. In Appendix A.4.1
   (line 1644), the proof sets `\tilde\nu(\mathrm{d}x'\,\mathrm{d}u'):= \nu(\mathrm{d}x')
   \rho_{\tilde R}(x') R(x', \mathrm{d}u')`, whose total mass is `\int \rho_{\tilde R}\,\mathrm{d}\nu
   \le 1` rather than `1`. Under the stated hypotheses of Lemma 2 alone, no
   probability measure `\tilde\nu` can minorize `P` on `C_\eta \times \{0\}` with the unscaled
   constant `\varepsilon`: on `X = Bool` with `\eta = 1/4`, `\varepsilon = 1`,
   `\nu = \mathrm{Unif}(\mathrm{Bool})`, `Q(\mathrm{true}, \cdot) = \nu`,
   `Q(\mathrm{false}, \cdot) = \delta_{\mathrm{false}}`,
   `\tilde R(\mathrm{true}, \cdot) = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1`, and
   `\tilde R(\mathrm{false}, \cdot) = \delta_0`, `C_\eta = \{\mathrm{true}\}` is `(1, 1 \cdot \nu)`-small
   for `Q` and `\nu(C_\eta \cap \{\tilde R(\cdot, 1) > 0\}) = 1/2 > 0`, yet
   `P(\mathrm{true}, 0; \mathrm{Bool} \times \mathbb{N}) = 1/3 < 1 = \varepsilon`.
3. **Compiling Lean counterexample**: `Papers.arxiv_2207_08271.erratum_smallset_unnormalized_bool` in
   `Papers/arxiv-2207.08271/Witnesses.lean`.
4. **Sharp amended theorem & general cases**:
   - Unnormalized minorization `Papers.arxiv_2207_08271.smul_imcSmallMeasure_le_imcKernel_zero` in
     `Papers/arxiv-2207.08271/GeometricErgodicity/Basic.lean`.
   - Normalized probability-measure minorization
     `Papers.arxiv_2207_08271.isSmallSetDoeblinMinorized_imcKernel_imcNormSmallMeasure` and
     `Papers.arxiv_2207_08271.isSmallSetDoeblinMinorized_and_pos_imcNormSmallMeasure` (with positive
     scaled constant `\varepsilon \int \rho_{\tilde R}\,\mathrm{d}\nu`) in
     `Papers/arxiv-2207.08271/GeometricErgodicity/Basic.lean`.

---

### Note 6: Missing Positivity Guard `T_{\tilde\pi}(x, \{0\}) = 0` in Fully Pseudo-Marginal IMC

1. **Source location**: `arxiv3_main.tex`, Section 5.2, lines
   1039–1054 (specifically lines 1039 and 1053).
2. **Mathematical explanation & counterexample**: Section 5.2 assumes only that `T_{\tilde\pi}(x, \cdot)`
   is supported on `[0, \infty)` with mean `\tilde\pi(x)` (line 1039), defines
   `\tilde\Pi(\mathrm{d}x\,\mathrm{d}u\,\mathrm{d}v) = \mu(\mathrm{d}x)\,T_{\tilde\pi}(x, \mathrm{d}u) u\,
   T_\pi(x, \mathrm{d}v)` and `\Pi(\mathrm{d}x\,\mathrm{d}u\,\mathrm{d}v) = \mu(\mathrm{d}x)\,
   T_{\tilde\pi}(x, \mathrm{d}u)\,T_\pi(x, \mathrm{d}v) v`, and asserts `\varrho_\kappa(x, u, v) =
   \kappa \frac{\mathrm{d}\Pi}{\mathrm{d}\tilde\Pi}(x, u, v) = \kappa \frac{v}{u}` (line 1053). If
   `T_{\tilde\pi}(x, \{0\}) > 0` on a set of positive `\mu`-measure where `\pi(x) > 0` (e.g., on
   `X = Bool` with `\mu = \mathrm{Unif}(\mathrm{Bool})`,
   `T_{\tilde\pi}(b, \cdot) = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_2`, and
   `T_\pi(b, \cdot) = \delta_1`), then `\tilde\Pi(\mathrm{Bool} \times \{0\} \times \mathbb{R}) = 0`
   while `\Pi(\mathrm{Bool} \times \{0\} \times \mathbb{R}) = 1/2 > 0`, violating `\Pi \ll \tilde\Pi`.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2207_08271.exists_not_absolutelyContinuous_fullPmTargetMeasure_bool` in
   `Papers/arxiv-2207.08271/PseudoMarginal.lean`.
4. **Sharp amended theorem & general cases**:
   - `Papers.arxiv_2207_08271.absolutelyContinuous_fullPmTargetMeasure`,
     `Papers.arxiv_2207_08271.imcWeight_fullPmTargetMeasure_ae_eq`, and
     `Papers.arxiv_2207_08271.map_fst_fst_imcInvariantMeasure_fullPmMeasure` in
     `Papers/arxiv-2207.08271/PseudoMarginal.lean` (under `\forall x, \forall^{\mathrm{ae}} u
     \,\partial(T_{\pi_0} x), 0 < u`).
   - `Papers.arxiv_2207_08271.invariant_imcKernel_fullPmMeasure` in
     `Papers/arxiv-2207.08271/PseudoMarginal.lean` (holding unconditionally without positivity).

---

### Proof-Only & Remark Repairs (Zero Extra Hypotheses on Main Theorems)

- **Remark 5 (`arxiv3_main.tex`, line 875)**: Writing `\tilde R'(x, 1) = \epsilon \tilde R(x, 0)`
  implicitly assumes `\tilde R(x, 1) = 0`; `Papers.arxiv_2207_08271.perturbRepMeasure` in
  `Papers/arxiv-2207.08271/GeometricErgodicity/Basic.lean` sets the atom at `1` to
  `\mu\{1\} + \epsilon \mu\{0\}`, preserving total mass `1`, first moment, and exponential moments
  unconditionally (`Papers.arxiv_2207_08271.exists_pos_perturbRepMeasure`).
- **Appendix A.4.2 (`arxiv3_main.tex`, lines 966 and 1821)**: Line 1821 asserts
  `\sup_x \int \beta_0^{n+1} R(x, \mathrm{d}n) \le D_0 < \infty` overlooking the denominator
  `\rho_{\tilde R}(x)` in `R(x, \mathrm{d}n)` as `\rho_{\tilde R}(x) \to 0`, and line 966 invokes
  `\sup_{x \in C_\eta} V(x) < \infty` whereas `(H_dft)` only bounds `V` on
  `C_{\eta_0} \subseteq C_\eta`. Keeping `\rho_{\tilde R}(x')` coupled inside the excursion
  recursion proves `Papers.arxiv_2207_08271.exists_returnExpMoment_imcKernel_le_of_le` for every
  `\eta \in (0, \eta_0]` (including `\eta = \eta_0`) with zero added hypotheses in
  `Papers/arxiv-2207.08271/GeometricErgodicity.lean`.

## Source & Attribution

- **Title**: *The importance Markov chain*
- **Author(s)**: Charly Andral, Randal Douc, Hugo Marival, Christian P. Robert
- **Copyright**: Copyright © 2024 Charly Andral, Randal Douc, Hugo Marival, Christian P. Robert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.08271v3 (`arXiv:2207.08271v3`); DOI: https://doi.org/10.1016/j.spa.2024.104316; Stochastic Processes and their Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Architecture and Module Layout

### Reusable Probability Foundations (`PaperLib/Probability/`)

| Module | Topic | Scope |
|:--- |:--- |:--- |
| `PaperLib/Probability/Moments/IntegerVariance.lean` | Integer variance & shifted-Bernoulli laws | Shifted-Bernoulli integer laws (`shiftedBernoulliNatMeasure`, `shiftedBernoulliNatKernel`) and sharp `ℕ`/`ℤ` variance minimization `\mathrm{Var}(N) \ge \{\rho\}(1 - \{\rho\})` with uniqueness characterization |
| `PaperLib/Probability/Ergodic/HarmonicSLLN.lean` | Harmonic functions & universal Markov SLLN | Equivalence between constancy of bounded harmonic functions (`Kernel.HasConstBoundedHarmonic`) and the universal Markov chain SLLN (`Kernel.HasUniversalSLLN`), plus `L²` Poisson conditional-variance identities |
| `PaperLib/Probability/CentralLimitTheorem/RandomIndexMartingale.lean` | Random-index martingale CLT | Doob-stopped random-index martingale central limit theorem (`tendstoInDistribution_inv_sqrt_mul_stopped_martingaleDiff`) |
| `PaperLib/Probability/CentralLimitTheorem/CondCharFun.lean` | Conditional characteristic-function CLT | Conditional characteristic functions, Douc–Moulines martingale-array CLT, and random-index witnesses |
| `PaperLib/Probability/MarkovChain/KendallErgodicity.lean` | Kendall return-time geometric ergodicity | Accessible `(1, \varepsilon \nu)`-small sets (`IsSmallSetDoeblinMinorized`), `returnExpMoment`, Kendall renewal recurrence, uniqueness of invariant measures, and geometric total-variation series bounds |

### Paper Formalization (`Papers/arxiv-2207.08271/`)

| Module | Paper Sections | Key Declarations (`namespace Papers.arxiv_2207_08271`) |
|:--- |:--- |:--- |
| `Papers/arxiv-2207.08271.lean` | Umbrella | Re-exports all 10 submodules |
| `Papers/arxiv-2207.08271/RejectionChain.lean` | Section 3 | `IsSubMarkovKernel`, `rejectionSubKernel`, `rejectionAugKernel`, `rejectionWeightedMeasure`, `invariant_rejectionSubKernel_rejectionWeightedMeasure`, `rejectionRatioProb`, `invariant_rejectionSubKernel_rejectionRatioProb`, `rejectionSubKernel_const_rejectionRatioProb` |
| `Papers/arxiv-2207.08271/ExtendedChain/Basic.lean` | Sections 4.1–4.2 | `imcWeight`, `IsUnbiasedRepKernel`, `repAcceptProb`, `remRepKernel`, `imcAcceptKernel`, `imcAcceptSet`, `imcKernel`, `imcInstAugKernel`, `imcInstAugMeasure`, `imcInvariantMeasure`, `invariant_imcKernel_imcInvariantMeasure`, `map_fst_imcInvariantMeasure` |
| `Papers/arxiv-2207.08271/ExtendedChain.lean` | Sections 4.3–4.4, Remark 3, App. A.1 | `eq_imcInvariantMeasure_of_invariant`, `ergodic_shift_markovChainLaw_imcKernel`, `ae_tendsto_cesaro_imcInvariantMeasure`, `hasConstBoundedHarmonic_imcKernel`, `hasUniversalSLLN_imcKernel`, `hasUniversalSLLN_imcKernel_of_lintegral_pos`, `mhIntegratedAcceptProb`, `mhAcceptedKernel`, `mhTiltedMeasure`, `mhGeomRepKernel` |
| `Papers/arxiv-2207.08271/CentralLimit/Coupling.lean` | Appendix A.3.1 | `hasUniversalSLLN_imcInstAugKernel`, `imcCumRep`, `imcLastBlockIndex`, `tendstoInMeasure_imcLastBlockIndex_div`, `imcCltInitMeasure`, `imcReplicatePath`, `map_imcReplicatePath_markovChainLaw` |
| `Papers/arxiv-2207.08271/CentralLimit.lean` | Section 4.5, App. A.3.2 | `imcCenteredObs`, `HasImcPoissonHypothesis`, `hasImcPoissonHypothesis_of_literal`, `imcInstAsympVar`, `imcPoissonLift`, `imcRepVarFunctional`, `imcAsympVar`, `imcAsympVar_nonneg`, `imcAsympVar_pos_iff`, `tendstoInDistribution_imc_range`, `tendstoInDistribution_imc_Icc` |
| `Papers/arxiv-2207.08271/CentralLimit/VarianceMinimization.lean` | Section 4.6 | `imcOptRepKernel`, `remRepKernel_imcOptRepKernel`, `remRepKernel_imcOptRepKernel_of_one_le`, `imcRepVarFunctional_imcOptRepKernel_le`, `imcAsympVar_imcOptRepKernel_le`, `imcOptKappa`, `imcAsympVar_imcOptKappa_le` |
| `Papers/arxiv-2207.08271/GeometricErgodicity/Basic.lean` | Section 4.7, App. A.4.1 | `imcSmallMeasure`, `imcNormSmallMeasure`, `isSmallSetDoeblinMinorized_and_pos_imcNormSmallMeasure`, `HasUniformExpRepMoment`, `perturbRepMeasure`, `exists_pos_perturbRepMeasure`, `IsAccessibleSet`, `isAccessibleSet_imcKernel_prod_zero` |
| `Papers/arxiv-2207.08271/GeometricErgodicity.lean` | Section 4.7, App. A.4.2 | `HasImcDrift`, `lintegral_le_b_inf_of_hasImcDrift`, `exists_returnExpMoment_imcKernel_le`, `HasImcSmallSets`, `existsUnique_invariant_tsum_tvDist_imcKernel`, `summable_and_tsum_tvDist_imcKernel`, `existsUnique_invariant_tsum_tvDist_mhGeomRepKernel` |
| `Papers/arxiv-2207.08271/PseudoMarginal.lean` | Sections 5.1–5.2, 6.1.2 | `IsUnbiasedDensityKernel`, `pmPlugInKernel`, `pmRepKernel`, `variance_natCast_pmRepKernel`, `fullPmInstMeasure`, `fullPmTargetMeasure`, `absolutelyContinuous_fullPmTargetMeasure`, `map_fst_fst_imcInvariantMeasure_fullPmMeasure`, `imcDiscreteESS`, `imcImportanceESS`, `ae_tendsto_imcDiscreteESS_atTop` |
| `Papers/arxiv-2207.08271/Witnesses.lean` | Joint `ℝ` witness & formalization notes | `exists_joint_imc_continuous_real`, `erratum_slln_without_unbiased_bool`, `erratum_clt_uncentered_moment_bool`, `erratum_clt_strict_pos_var_bool`, `erratum_remRepKernel_imcOptRepKernel_swapped_bool`, `erratum_smallset_unnormalized_bool` |

---

## Verification Summary

- **Axioms**: Standard Lean axioms (`[propext, Classical.choice, Quot.sound]`); `0` `sorry`, `0` custom axioms.
- **Intended-domain non-vacuity**: `exists_joint_imc_continuous_real` instantiates a single
  Lebesgue-absolutely-continuous model on `ℝ` (`\pi_0 = \mathrm{Unif}(0, 1]`, `\pi \ll \mathrm{Leb}`,
  `\pi \neq \pi_0`, continuous non-constant `h`, active drift on both `C_{\eta_0}` and `C_{\eta_0}^c`)
  satisfying every main theorem simultaneously with strictly positive CLT variance.
- **Formalization notes**: Six source discrepancies documented with compiling counterexamples and sharp
  amended statements in `## Formalization Notes`.
