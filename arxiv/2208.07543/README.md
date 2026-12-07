# Parameter Identifiability in Network-Based Epidemic Models (`arXiv:2208.07543`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of István Zoltán Kiss and Péter L. Simon, *On parameter identifiability in
network-based epidemic models* (`arXiv:2208.07543`, 2022-08-16), proving every mathematical model,
linearization, final-size derivation, curve reduction, Proposition 1, and strong/weak
unidentifiability theorem across Sections 2–5 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with two source discrepancies documented in
`## Formalization Notes` and witnessed by compiling counterexamples.

## Formalization Notes

Formalization notes for István Zoltán Kiss and Péter L. Simon, *On parameter identifiability in
network-based epidemic models* (`arXiv:2208.07543`, 2022-08-16), based strictly on the compiled
LaTeX source `param_unindent_cikk_arxiv.tex`.

### 1. Section 3, Eq. (2): Sign in the Compartmental SIR Final-Size Equation

- **Source location**: `param_unindent_cikk_arxiv.tex`,
  Section 3, lines 197 and 202 (Eq. (2)).
- **Note**: Starting from the implicit final epidemic size relation
  $R_\infty = N - S_0 \exp(-\tau n R_\infty / (N \gamma))$ with $S_0 = N$ and $r_\infty = R_\infty / N$,
  the text writes $\tau n r_\infty = \gamma \ln(1 - r_\infty)$ (line 197) and
  $\tau n r_\infty - \gamma \ln(1 - r_\infty) = 0$ (line 202, Eq. (2)). Dividing by $N$ gives
  $1 - r_\infty = \exp(-\tau n r_\infty / \gamma)$, so taking logarithms yields
  $\ln(1 - r_\infty) = -\tau n r_\infty / \gamma$, and therefore the exact rearrangement is
  $\tau n r_\infty + \gamma \ln(1 - r_\infty) = 0$ (equivalently $\tau n r_\infty = -\gamma \ln(1 - r_\infty)$).
- **Lean counterexample**: In `Papers/arxiv_2208_07543/Errata.lean`:
  - `erratum_compartmentalSir_asWritten_pos` proves that for all positive parameters
    $\tau, n, \gamma > 0$ and all $r_\infty \in (0, 1)$, we have
    $\tau n r_\infty - \gamma \ln(1 - r_\infty) > 0$, so the as-written equation has no positive
    epidemic solutions.
  - `erratum_compartmentalSir_concrete_witness` exhibits explicit positive epidemic parameters
    $(\tau, n, \gamma, N, R_\infty) = (\ln 2, 2, 1, 1, 1/2)$ (with positive leading eigenvalue
    $\lambda = 2 \ln 2 - 1 > 0$) satisfying both the implicit final-size equation
    `compartmentalSirFinalSizeRaw` and the repaired relation `compartmentalSirFinalSizeRel`, while
    $\tau n r_\infty - \gamma \ln(1 - r_\infty) \ne 0$.
- **Amended formalization**: `Papers/arxiv_2208_07543/CompartmentalSIR.lean` uses the repaired
  relation `compartmentalSirFinalSizeRel` ($\tau n r_\infty + \gamma \ln(1 - r_\infty) = 0$) in
  `compartmentalSirFinalSizeRel_iff`, `compartmentalSirSystem`,
  `compartmentalSirSystem_iff_unique_tau_gamma`, and `compartmentalSir_exists_positive_solution`.

### 2. Section 4, Proof of Proposition 1: Uniformity of the Intermediate Threshold $\overline{b}$

- **Source location**: `param_unindent_cikk_arxiv.tex`,
  Section 4, proof of Proposition 1, lines 323–328.
- **Formalization note**: After substituting $b = a^{1/n}$ (with $a = s_\infty$), line 323 defines
  $h_n(b) = n(1 - b)(1 - b^{n-2}) + (n - 2)(1 + b^{n-2} - 2 b^{n-1}) \ln b$ (denoted $h(b)$ in the
  text). Line 325 computes $h_n(1) = h_n'(1) = h_n''(1) = 0$ and $h_n'''(1) < 0$ for fixed $n > 2$,
  infers the existence of $\overline{b} < 1$ such that $h_n(b) > 0$ for $\overline{b} < b < 1$, and
  line 328 sets $\overline{a} = \overline{b}^2$ independently of $n$ to conclude $h_n(b) > 0$ for
  all $n > 2$ whenever $a > \overline{a}$. Because $h_n$ depends on $n$, Taylor expansion at $b = 1$
  only yields an $n$-dependent threshold $\overline{b}(n) < 1$: for every fixed $b \in (0, 1)$,
  $h_n(b)/n \to 1 - b + \ln b < 0$ as $n \to \infty$, so $h_n(b) \to -\infty$ and no single
  $\overline{b} < 1$ works uniformly for all $n > 2$. Proposition 1 itself holds unconditionally
  because along $b = a^{1/n}$, $b$ approaches $1$ at rate $O(1/n)$ as $n \to \infty$.
- **Lean counterexample**: In `Papers/arxiv_2208_07543/Errata.lean`:
  - `erratum_pairwiseH_fixed_b_eventually_neg` proves `Tendsto (fun n ↦ pairwiseH n b) atTop atBot`
    for every fixed $b \in (0, 1)$.
  - `erratum_pairwiseH_exists_neg_of_lt_one` proves that for every candidate $\overline{b} < 1$,
    there exist $b \in (\overline{b}, 1)$ and $n > 2$ such that $h_n(b) < 0$.
- **Amended proof**: `Papers/arxiv_2208_07543/PairwiseProposition.lean` proves Proposition 1
  (`pairwise_prop1`) unconditionally with the explicit threshold $\overline{a} = \exp(-1/32)$ by
  establishing `pairwiseH_rpow_pos` ($h_n(a^{1/n}) > 0$ for all $n > 2$ and
  $a \in (\exp(-1/32), 1)$) directly via uniform Taylor bounds on $\exp(-t)$ and $\exp(-(n-2)t)$.

### 3. Sections 4–5: Implicit Epidemic Domain Conditions and Initial-State Specialization

- **Source locations**: `param_unindent_cikk_arxiv.tex`, Section 4 (lines 292–303) and Section 5
  (lines 377–434).
- **Formalization note**:
  - In Section 4, nontrivial epidemics satisfy $s_\infty = S_\infty / N \in (0, 1)$ (so $s_\infty < 1$
    and $\ln s_\infty \ne 0$ in $f_2$ and $f_\infty$) and $n > 2$. Accordingly, `pairwise_prop1`
    explicitly includes `s_inf < 1`, and `tendsto_pairwiseF_two` states the right-hand limit
    $n \to 2^+$ on `(2, ∞)` (while `tendsto_pairwiseF_two_punctured` also proves the two-sided
    punctured limit $\lim_{n \to 2} f(n) = f_2$).
  - In Section 5, line 377 writes $\phi_S(0) = 1 - \varepsilon$ and Eqs. (18), (19), and (21)
    (lines 389, 395, 402) print $\psi_S(0)$ for $\phi_S(0)$, whereas the DFE linearization
    Eq. (17) (line 382), the identification with the $\kappa = 1$ pairwise formula (line 367),
    and the reduction to $q = \ln s_\infty / (s_\infty - 1) > 1$ and $f(n) = (n - 1)/(n - q)$
    (lines 424–429) take the disease-free initial limit $\phi_S(0) = 1$. In
    `Papers/arxiv_2208_07543/EBCM.lean`, `ebcmField`, `ebcmThetaEq`, `ebcmFinalSizeRel`, and
    `ebcmTauFs` preserve arbitrary `φS0`, while `ebcmSystem` and the reduction to `ebcmF`
    specialize to `φS0 = 1` on the domain $s_\infty \in (0, 1)$ and $n > q$.

## Source & Attribution

- **Title**: *On parameter identifiability in network-based epidemic models*
- **Author(s)**: István Zoltán Kiss, Péter L. Simon
- **Copyright**: Copyright © 2022 István Zoltán Kiss, Péter L. Simon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.07543 (`arXiv:2208.07543v1`); arXiv math.DS (2022),
  submitted 2022-08-16
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled TeX scope**: Formalizes all mathematical statements and analytical arguments in
  Sections 2–5 of `param_unindent_cikk_arxiv.tex` (lines 1–473),
  including Proposition 1, the ODE vector fields and disease-free Jacobians, ODE first-integral
  derivations of the implicit final-size equations, linear $(\tau, \gamma)$ identifiability, and
  strong and Lebesgue-infinite-measure weak unidentifiability.
- **Numerical figures & discussions**: Qualitative discussion in Section 6 and the numerical plots
  in Figures 1–4 (referenced in the source `.tex` with `.eps` plot filenames absent from the
  staged archive) are illustrative simulations rather than theorem statements; the mathematical
  formulas plotted in those figures are formalized directly.
- **Source discrepancies**: See `## Formalization Notes` for the Section 3 Eq. (2)
  sign correction ($\tau n r_\infty + \gamma \ln(1 - r_\infty) = 0$), the Section 4 Proposition 1
  proof-step uniformity note on $h_n(b)$, and the Sections 4–5 epidemic domain specializations.

## Module Map

| Source section | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2208_07543/Defs.lean` | Parameterized ODEs (`IsOdeSolution`), `observedTrajectory`, `IdentifiableOn`, `StronglyUnidentifiableOn`, `InfinitelyStronglyUnidentifiableOn`, `WeaklyUnidentifiableOn`, `WeaklyUnidentifiableAt`, `affineLinearSystem`, Lebesgue infinite-measure sublevel-set theorems |
| Section 3, Eqs. (1)–(2) | `Papers/arxiv_2208_07543/CompartmentalSIR.lean` | Compartmental SIR vector field, DFE Jacobian and characteristic polynomial, first-integral derivation of `compartmentalSirFinalSizeRaw`, equivalence with `compartmentalSirFinalSizeRel`, unique $(\tau, \gamma)$ identification (`compartmentalSirSystem_iff_unique_tau_gamma`), infinite strong unidentifiability of $(\tau, n)$ |
| Section 4, Eqs. (3)–(15) | `Papers/arxiv_2208_07543/PairwiseSIR.lean` | Closed pairwise SIR 4D ODE ($\kappa = (n-1)/n$), DFE Jacobian and characteristic polynomial, general ODE first-integral derivation (`pairwiseSir_firstIntegral_finalSizeGeneral`) and DFE specialization (`pairwiseSirFinalSizeGeneral_dfe`), unique $(\tau, \gamma)$ identification, reduction to `pairwiseF`, limits `pairwiseF2` and `pairwiseFInf`, and $\kappa = 1$ ODE linearization and final-size first integral |
| Section 4, Proposition 1 | `Papers/arxiv_2208_07543/PairwiseProposition.lean` | Uniform positivity `pairwiseH_rpow_pos` on $(\exp(-1/32), 1)$, strict monotonicity `pairwiseF_strictMonoOn`, image $(f_2, f_\infty)$ (`pairwiseF_range_eq_Ioo`, `pairwise_prop1`), and infinite-measure weak unidentifiability |
| Section 5, Eqs. (16)–(21) | `Papers/arxiv_2208_07543/EBCM.lean` | Edge-based compartmental model ODE (`ebcmField`), general and Poisson PGF linearization at $\theta = 1$, steady-state and final-size equivalence (`ebcmFinalSizeRel_iff`), unique $(\tau, \gamma)$ identification, reduction to $f_{\mathrm{EBCM}}(n) = (n-1)/(n-q)$, monotonicity, limit $1$, and weak unidentifiability |
| Section 3 & Section 4 formalization notes | `Papers/arxiv_2208_07543/Errata.lean` | Disproofs and concrete positive epidemic counterexample for Eq. (2) (`erratum_compartmentalSir_concrete_witness`), plus asymptotic disproof of uniform fixed-$b$ positivity in `pairwiseH` (`erratum_pairwiseH_fixed_b_eventually_neg`) |
