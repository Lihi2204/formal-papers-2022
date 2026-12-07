# Posterior Probabilities: Dominance and Optimism (`arXiv:2209.11601v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Posterior Probabilities: Dominance and Optimism* by Sergiu Hart and Yosef
Rinott (`arXiv:2209.11601v1`), published in *Economics Letters* 194 (September 2020), Article
109352.

## Formalization Notes

The notes below record three zero-probability support boundary conditions encountered when
formalizing Sergiu Hart and Yosef Rinott, *"Posterior Probabilities: Dominance and Optimism"*,
`arXiv:2209.11601v1` (*Economics Letters* 194, September 2020, Article 109352). All three arise
only when a prior probability distribution on the finite state space $\Theta$ assigns zero mass to
one or more states; when priors have full support on $\Theta$, the informal statements hold
verbatim without modification. Each note is accompanied by both the repaired general theorem and a
machine-checked counterexample on `Fin 3` in [`Errata.lean`](Papers/arxiv_2209_11601/Errata.lean), proved under standard
Lean axioms without relying on division-by-zero totalization.

---

### 1. Zero-Prior State Boundary Condition in Proposition 4 (`arXiv:2209.11601v1`)

- **Source location**: `2.tex`, Proposition 4 (,
  lines 409–424), and `3.tex`, Proposition 4 and opening of the
  proof (lines 205–226, 240–243).
- **Statement boundary note**: In the proof of Proposition 4 (`3.tex`, lines 240–243), ratio
  monotonicity $a'/b' \ge a/b$ is defined by cross-multiplication $a'b \ge ab'$ ("which applies
  also when denominators equal zero"), followed by the reduction *"We assume without loss of
  generality that $\pi(\theta) > 0$ for all $\theta \in \Theta$."* When $\pi(\theta) = 0 <
  \widetilde{\pi}(\theta)$ for some state $\theta \in \Theta$, conditions `(c)` ($\widetilde{\pi}
  \ge_{\mathrm{lr}} \pi$), `(d)`, and `(e)` remain mutually equivalent (`prop4_cde_tfae`), but
  they no longer imply condition `(b)` ($\widetilde{\pi} \in \mathrm{conv}\{\pi^\Gamma: \Gamma
  \subseteq \Theta\text{ upper set}\}$) or condition `(a)` (monotonic strengthening), because
  every upper-set strengthening of $\pi$ remains absolutely continuous with respect to $\pi$
  (`IsMonotonicStrengthening.absolutelyContinuous`).
- **Formalization & counterexample**:
  - `Papers.arxiv_2209_11601.prop4_monotonicOptimism_tfae` proves the full six-way equivalence
    under `∀ θ : Θ, π.real {θ} = 0 → π'.real {θ} = 0`, and
    `Papers.arxiv_2209_11601.prop4_monotonicOptimism_tfae_of_pos` specializes this to
    full-support priors `∀ θ : Θ, 0 < π.real {θ}`.
  - `Papers.arxiv_2209_11601.counterexample_prop4_without_abs_cont` (`Errata.lean`) constructs
    $\pi = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ and $\widetilde{\pi} = \delta_2$ on `Fin 3`
    satisfying $\widetilde{\pi} \ge_{\mathrm{lr}} \pi$, while $\widetilde{\pi}$ lies outside
    $\mathrm{conv}\{\pi^\Gamma : \Gamma \text{ upper set}, \pi(\Gamma) \neq 0\}$ and fails
    `IsMonotonicStrengthening π π'`.

---

### 2. Non-Null Symmetric Difference in the Two-Set Optimism Remark (`arXiv:2209.11601v1`)

- **Source location**: `2.tex`, Subsection 2.1 opening paragraph
  (lines 369–372).
- **Statement boundary note**: Subsection 2.1 notes that by Proposition 3,
  *"already for two distinct sets $\Gamma_1$ and $\Gamma_2$, Carroll cannot be both
  $\Gamma_1$-optimistic and $\Gamma_2$-optimistic unless $\widetilde{\pi} = \pi$."* When $\pi$
  assigns zero probability to a state $\theta_0$, two set-theoretically distinct events $\Gamma_1
  \neq \Gamma_2$ that differ only on $\pi$-null states satisfy $0 < \pi(\Gamma_1) = \pi(\Gamma_2)
  < 1$ and $\pi^{\Gamma_1} = \pi^{\Gamma_2}$, so any nontrivial strengthening along $\Gamma_1$ is
  simultaneously $\Gamma_1$-optimistic and $\Gamma_2$-optimistic.
- **Formalization & counterexample**:
  - `Papers.arxiv_2209_11601.remark_two_distinct_sets_eq_prior` proves $\widetilde{\pi} = \pi$
    under $\pi(\Gamma_1 \triangle \Gamma_2) \neq 0$ (with $0 < \pi(\Gamma_i) < 1$), and
    `Papers.arxiv_2209_11601.remark_two_distinct_sets_eq_prior_of_pos` recovers the exact
    $\Gamma_1 \neq \Gamma_2$ statement when $\pi$ has full support.
  - `Papers.arxiv_2209_11601.counterexample_two_sets_without_symmDiff_pos` (`Errata.lean`)
    exhibits $\pi = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_2$, $\Gamma_1 = \{2\}$, $\Gamma_2 =
    \{1, 2\}$ ($\pi(\Gamma_1) = \pi(\Gamma_2) = 1/2$), and $\widetilde{\pi} = \delta_2 \neq \pi$
    on `Fin 3`, which is simultaneously $\Gamma_1$-optimistic and $\Gamma_2$-optimistic.

---

### 3. Off-Path Zero-Probability Signals in the Three-Agent Comparison (`arXiv:2209.11601v1`)

- **Source location**: `2.tex`, Subsection 2.1 closing paragraph
  and Footnote 10 (lines 458–471).
- **Statement boundary note**: When Carroll's prior $\widetilde{\pi}$ is a monotonic strengthening
  of Bob's prior $\widehat{\pi}$ and *"we make no assumptions relating to Alice"*, Footnote 10
  applies Proposition 4 (iii) to $R = Q_\Gamma$, noting that Alice's posterior probability
  $Q_\Gamma(s)$ is increasing in $s$. If Alice's prior $\pi_A$ assigns zero probability to a state
  assigned positive probability by Bob, an MLRP signaling structure can emit a signal $s$ with
  positive probability under $\widehat{\mathbb{P}}$ and $\widetilde{\mathbb{P}}$ for which
  $\mathbb{P}_A(s) = 0$, leaving Bayes' formula (, `2.tex`, lines 138–140)
  undefined on a positive-probability event for Bob and Carroll (and breaking monotonicity of
  $Q_\Gamma(s)$ if Alice retains her prior belief $\pi_A(\Gamma)$ at zero-probability signals).
- **Formalization & counterexample**:
  - `Papers.arxiv_2209_11601.bob_carroll_comparison_of_signal_abs_cont` proves $(Q_\Gamma,
    \widetilde{\mathbb{P}}) \ge_{\mathrm{lr}} (Q_\Gamma, \widehat{\mathbb{P}})$ whenever
    $(\sigma \circ_m \widehat{\pi}) \ll (\sigma \circ_m \pi_A)$, yielding
    `Papers.arxiv_2209_11601.bob_carroll_comparison` under $\widehat{\pi} \ll \pi_A$ and
    `Papers.arxiv_2209_11601.bob_carroll_comparison_of_pos` (requiring no assumption relating
    Bob or Carroll to Alice) whenever $\pi_A$ has full support.
  - `Papers.arxiv_2209_11601.counterexample_bob_carroll_without_abs_cont` (`Errata.lean`)
    exhibits $\pi_A = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$, uniform $\pi_B$, $\pi_C =
    \delta_2$, $\sigma = \mathrm{id}$, and $\Gamma = \{1, 2\}$ ($0 < \pi_A(\Gamma) = 1/2 < 1$) on
    `Fin 3`, verifying that signal $2$ has zero probability under $\pi_A$ and positive probability
    under $\pi_B$ and $\pi_C$, and that likelihood-ratio dominance fails under prior-fallback
    off-path beliefs.

## Source & Attribution

- **Title**: *Posterior Probabilities: Dominance and Optimism*
- **Author(s)**: Sergiu Hart, Yosef Rinott
- **Copyright**: Copyright © 2022 Sergiu Hart, Yosef Rinott (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.11601 (`arXiv:2209.11601v1`); DOI: https://doi.org/10.1016/j.econlet.2020.109352; Economic Letters 194, September 2020, Article 109352
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every proposition, corollary, example, and remark in the main paper
(`2.tex`) and its accompanying Supplementary Material
(`3.tex`) is formalized inside `namespace Papers.arxiv_2209_11601`
and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
no external megatheorems and no conditional conjecture hypotheses.

Boundary conditions arising when a prior assigns zero probability to some state in $\Theta$ (in
Proposition 4, the two-set optimism remark, and the three-agent comparison in Subsection 2.1) are
documented in `## Formalization Notes` alongside both the sharp support-guarded theorems and
full-support specializations (`∀ θ, 0 < π.real {θ}`).

## Canonical Mathematical Carriers

| Mathematical concept | Lean representation |
|:--- |:--- |
| Prior and signal distributions | `MeasureTheory.Measure Θ`, `MeasureTheory.IsProbabilityMeasure` |
| Conditional prior $\pi^\Gamma$ | `ProbabilityTheory.cond` (`π[|Γ]`) |
| Signaling structure $(S, \sigma)$ | `ProbabilityTheory.Kernel Θ S`, `ProbabilityTheory.IsMarkovKernel σ` |
| Joint and marginal laws $\mathbb{P}_{\pi, \sigma}$, $\mathbb{P}$ | `π ⊗ₘ σ`, `σ ∘ₘ π`, `ProbabilityTheory.posterior` (`σ†π`) |
| Likelihood-ratio dominance $\ge_{\mathrm{lr}}$ | `ProbabilityTheory.IsLikelihoodRatioDominated` (`LawLRDominated`) |
| First-order stochastic dominance | `ProbabilityTheory.IsStochasticallyDominated` |
| Upper sets and convex hulls | `IsUpperSet`, `convexHull ℝ` |
| Linear duality / Motzkin alternative | `Matrix.exists_mulVec_le_iff_not_exists_dual` |

## Module Structure & Source Map

- [`Defs.lean`](Papers/arxiv_2209_11601/Defs.lean): Bayesian posterior probability `posteriorProb` (with Bayes formula
  `posteriorProb_eq_bayes` and Markov posterior kernel bridge `posteriorProb_ae_eq_posterior`),
  posterior law `posteriorLaw`, uninformativeness `IsUninformativeAbout`, discrete
  likelihood-ratio orders `LawLRDominated` and `LawStrictLRDominated` (transitivity, antisymmetry,
  first-order stochastic dominance implication, conditional-expectation equivalence
  `lawLRDominated_iff_forall_integral_cond_le_of_support`, and binary random-variable equivalence
  `lawLRDominated_binary_tfae`), `HasMLRP`, and the optimism, pessimism, and strengthening notions
  `IsGammaOptimistic`, `IsGammaStrengthening`, `IsGammaPessimistic`, `IsMonotonicOptimistic`, and
  `IsMonotonicStrengthening`.
- [`Dominance.lean`](Papers/arxiv_2209_11601/Dominance.lean): Section 1:
  - Prior expectation and Bayes atom formula (`integral_posteriorLaw_signal_eq_prior`,
    `posteriorLaw_cond_apply_singleton`).
  - **Proposition 1**: `prop1_posteriorLaw_lrDominated`, strict likelihood-ratio
    dominance `prop1_posteriorLaw_strictLRDominated` / `prop1_posteriorLaw_strictLRDominated_iff`,
    first-order stochastic dominance `prop1_posteriorLaw_stochasticallyDominated`, monotone and
    strictly monotone asset-pricing comparisons `prop1_integral_le_of_monotone` /
    `prop1_integral_lt_of_strictMono`, and conditional expectation dominance
    `prop1_integral_cond_le_of_monotone`.
  - **Corollary 2**: `cor2_submartingale`, strictness
    `cor2_submartingale_strict_iff`, and second-moment / variance identities
    `mul_integral_posteriorLaw_cond_eq_integral_sq` and
    `mul_sub_integral_posteriorLaw_cond_eq_variance`.
  - Singleton parameter-estimation specialization (`prop1_posteriorLaw_singleton_lrDominated`,
    `cor2_submartingale_singleton`) and the three-state binary-signal example and dominance
    reversal (`sec1Example_table`, `sec1Example_strictLRDominated_gamma`,
    `sec1Example_strictLRDominated_reversal_singleton`,
    `sec1Example_integral_reversal_of_strictMono`).
- [`Optimism.lean`](Papers/arxiv_2209_11601/Optimism.lean): Section 2:
  - Motzkin's theorem of the alternative (`motzkin_alternative`) and the pre-signal Bayesian
    characterization of $\Gamma$-strengthening (`isGammaStrengthening_iff_exists_signal`).
  - **Proposition 3**: `prop3_isGammaOptimistic_iff_isGammaStrengthening`, plus
    sufficiency and equivalence of first-order stochastic dominance on binary signaling structures
    (`remark_a_binary_fsd_sufficient`, `isGammaOptimistic_iff_binary_fsd`).
  - $\Gamma$-pessimism equivalence with $\Gamma^c$-strengthening and pre-signal updating
    (`remark_b_isGammaPessimistic_iff`, `remark_b_isGammaPessimistic_iff_exists_signal`).
  - Impossibility of nontrivial simultaneous optimism for two events
    (`remark_two_distinct_sets_eq_prior`, `remark_two_distinct_sets_eq_prior_of_pos`) and strict
    intermediate non-vacuity (`exists_nontrivial_isGammaOptimistic`).
- [`MonotonicOptimism.lean`](Papers/arxiv_2209_11601/MonotonicOptimism.lean): Subsection 2.1:
  - **Proposition 4**: full six-way equivalence (`prop4_monotonicOptimism_tfae`
    and full-support `prop4_monotonicOptimism_tfae_of_pos`), unconditional three-way equivalence
    (`prop4_cde_tfae`), and all individual cycle implications (`isMonotonicStrengthening_lawLRDominated`,
    `lawLRDominated_mem_convexHull_upperSet_cond`,
    `mem_convexHull_upperSet_cond_isMonotonicStrengthening`, `LawLRDominated.comp_mlrp`,
    `LawLRDominated.map_monotone`, `posteriorProb_monotone_on_pos`,
    `mlrp_upperSet_posteriorLaw_lrDominated`, `isMonotonicOptimistic_lawLRDominated`).
  - Three-agent Bob–Carroll comparison (`bob_carroll_comparison_of_signal_abs_cont`,
    `bob_carroll_comparison`, `bob_carroll_comparison_of_pos`) and joint non-vacuity witness on
    `Fin 3` (`witness_prop4_and_bob_carroll_fin3`).
- [`Errata.lean`](Papers/arxiv_2209_11601/Errata.lean): Machine-checked counterexamples on `Fin 3` for the zero-measure
  boundary conditions documented in `## Formalization Notes`.
