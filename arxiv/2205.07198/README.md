# Formalization of `arXiv:2205.07198v4`: *The combined effect in one space dimension beyond the general theory for nonlinear wave equations*

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below concern the compiled LaTeX source `MST_arXiv3.tex` (`arXiv:2205.07198v4`).

### 1. Typographical Support Condition in Proposition `prop:apriori_linear` (`MST_arXiv3.tex:1247`)

- **Compiled statement**: Line 1247 of `MST_arXiv3.tex` (Proposition `prop:apriori_linear`, Section 5) states the support condition on $U^0 \in C(\mathbb{R} \times [0, T])$ as:
  $$\mathrm{supp}\, U^0 \subset \{(x, t) \in \mathbb{R} \times [0, T] : (t - |x|)_+ \le |x| \le t + R\}.$$
- **Formalization note**: The lower inequality $(t - |x|)_+ \le |x|$ holds whenever $|x| \ge t / 2$, which admits large interior regions intersecting the Huygens cone $t - |x| > R$. In `Papers/arxiv_2205_07198/AprioriLinear.lean`, theorem `prop_apriori_linear_printed_support_counterexample` constructs, for any constant $E \in \mathbb{R}$, a time $T > 0$ and continuous function $U^0 : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ satisfying $\mathrm{tsupport}(U^0) \subset \{(x, t) \in \mathbb{R} \times [0, T] : (t - |x|)_+ \le |x| \le t + 1\}$ and $\|U^0\|_\infty \le 1$ (with $R = 1, p = 2, m = 0$), while $\|L(|U^0|^2)\|_3 > E$.
- **Intended statement & repair**: The condition is a typographical slip for the Huygens-exterior region:
  $$(t - R)_+ \le |x| \le t + R,$$
  which matches both the strong Huygens' principle in Section 5 (`MST_arXiv3.tex:1175–1183`) and the proof in Section 6 (`MST_arXiv3.tex:2007–2008, 2053`, where $|y| \ge s - R$ is used). With `InExteriorConeOn R T U0` (`HuygensNorms.lean`), all six estimates of `prop_apriori_linear` hold as stated (`AprioriLinear.lean`).

### 2. Proof-Detail Constant Adjustments in Section 8 (`MST_arXiv3.tex:2334, 2438, 2463`)

The following proof-level details in Section 8 alter only positive constants independent of $\varepsilon$ and leave all theorem statements (`thm:upper-bound_non-zero`, `thm:upper-bound_zero`) valid as written:

1. **Factor $1/2$ in $L'(|w|^p)$ (`MST_arXiv3.tex:2334`)**: Equation (2.8) defines $L'(v)(x,t) = \frac{1}{2}\int_0^t \{v(x+t-s,s) + v(x-t+s,s)\}\,ds$, whereas line 2334 omits the factor $1/2$ before $A \int_0^t |w(x-t+s,s)|^p\,ds$. Retaining $A/2$ preserves the Riccati comparison bound (`integralSol_blowup_zero_p` in `UpperBounds.lean`) with $C$ rescaled.
2. **Triangular domain inside $D_+$ (`MST_arXiv3.tex:2438, 2463`)**: For $(x, t) \in D_+ = \{x \ge 0,\, t - x \ge R\}$, points $(\alpha, \beta) \in [R, t+x] \times [R, t-x]$ with $\alpha < \beta$ correspond to $y = (\alpha - \beta)/2 < 0$, outside $D_+$. Restricting the $\alpha$-integration to $\alpha \in [\beta, t + x]$ (`duhamelOp_ge_quarter_triangle` and `cone_iteration_blowup` in `BlowUpEngines.lean`) keeps $(y, s) \in D_+$ throughout the iteration while still yielding the sharp $C \varepsilon^{-p(q-1)/(q+1)}$ blow-up bound (`integralSol_blowup_zero_combined` in `UpperBounds.lean`).

## Source & Attribution

- **Title**: *The combined effect in one space dimension beyond the general theory for nonlinear wave equations*
- **Author(s)**: Katsuaki Morisawa, Takiko Sasaki, Hiroyuki Takamura
- **Copyright**: Copyright © 2022 Katsuaki Morisawa, Takiko Sasaki, Hiroyuki Takamura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.07198 (`arXiv:2205.07198v4`, compiled source `MST_arXiv3.tex`); DOI: https://doi.org/10.3934/cpaa.2023040; *Communications on Pure and Applied Analysis* (2023).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all compiled definitions, propositions, lemmas, remarks, and theorems of `arXiv:2205.07198v4` (`MST_arXiv3.tex`) inside `namespace Papers.arxiv_2205_07198`, using only **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s or custom axioms.

For the initial value problem in one space dimension:

$$u_{tt} - u_{xx} = A |u_t|^p + B |u|^q \quad \text{in } \mathbb{R} \times (0, \infty), \qquad u(x, 0) = \varepsilon f(x), \quad u_t(x, 0) = \varepsilon g(x),$$

with $A, B > 0$, $p, q > 1$, and $(f, g) \in C^2(\mathbb{R}) \times C^1(\mathbb{R})$ supported in $[-R, R]$ ($R \ge 1$):

1. **Equivalence & Finite Speed of Propagation**: Proves `prop_system` (Proposition `prop:system`: every $C^1$ solution of the coupled d'Alembert integral system yields a classical $C^2(\mathbb{R} \times [0, T])$ PDE solution), its converse `classicalSol_to_integralSystem`, and lightcone support propagation (`classicalSol_inLightConeOn`), reusing `TauCeti.PDE.dAlembert`.
2. **Non-Zero Initial Velocity Mass (`thm_lower_bound_non_zero`, `thm_upper_bound_non_zero`)**: Establishes classical $C^2$ existence up to $T \le c \min\{\varepsilon^{-(p-1)}, \varepsilon^{-(q-1)/2}\}$ (in fact unconditionally without needing $\int g \neq 0$) and finite-time blow-up for $T \ge C \min\{\varepsilon^{-(p-1)}, \varepsilon^{-(q-1)/2}\}$ whenever $\int_{\mathbb{R}} g(x)\,dx > 0$.
3. **Zero Initial Velocity Mass (`thm_lower_bound_zero`, `thm_upper_bound_zero`)**: Under $\int_{\mathbb{R}} g(x)\,dx = 0$, leverages the 1D strong Huygens' principle (`freeWave_eq_zero_of_inHuygensRegion`) and corrected exterior-cone support (`InExteriorConeOn`) to prove classical $C^2$ existence up to $c \varepsilon^{-(p-1)}$ ($p \le (q+1)/2$), $c \varepsilon^{-p(q-1)/(q+1)}$ ($(q+1)/2 \le p \le q$), and $c \varepsilon^{-q(q-1)/(q+1)}$ ($q \le p$), together with matching finite-time blow-up bounds when $f \ge 0$ ($f \not\equiv 0$), $f' < 0$ on $(0, R)$, and $g \equiv 0$.
4. **Synthesis, LYZ Derivative Comparison & Non-Vacuity**: `LifespanSynthesis.lean` proves Remark `rem:relation`, the two-sided lifespan brackets `lifespan_non_zero_synthesis` and `lifespan_zero_synthesis`, the pure Section 2 `iteratedDeriv` vanishing criterion `lyz_vanishing_iff` and strict exponent gaps `combined_better_exponents` (without axiomatizing the external `[LYZ91, LYZ92]` general theory), and concrete joint non-vacuity witnesses (`non_zero_joint_witness_nonvacuous`, `zero_joint_witness_nonvacuous`) using the smooth compactly supported bump `canonicalBump`.

## Scope Notes

- One typographical support slip in `MST_arXiv3.tex:1247` (Proposition `prop:apriori_linear`) and two constant-rescaling proof notes in Section 8 are documented in `## Formalization Notes`, together with the Lean counterexample `prop_apriori_linear_printed_support_counterexample`.
- In Section 2, the general-theory comparison formalizes the explicit algebraic exponent inequalities and `iteratedDeriv` vanishing characterization for $u^q$ directly under standard Lean axioms rather than axiomatizing external theorems from `[LYZ91, LYZ92]`.

## Module Map

- `Papers/arxiv_2205_07198.lean`: root umbrella re-exporting all 19 paper modules.
- `Papers/arxiv_2205_07198/WaveOperators.lean`: `freeWave` (`TauCeti.PDE.dAlembert`), `freeWaveDt/Dx/Dtx/Dtt`, `duhamelOp/Dt/Dx`, lightcone support, and strong Huygens' principle.
- `Papers/arxiv_2205_07198/DuhamelCalculus.lean`: `signedPow`, Hölder/Lipschitz bounds (`rem_regularity_lt_two`, `rem_regularity_ge_two`), and Duhamel partial derivatives.
- `Papers/arxiv_2205_07198/ClassicalEquivalence.lean`: `IsClassicalWaveSol`, `IsIntegralWaveSol`, `IsC1IntegralWaveSol`, `prop_system`, and `classicalSol_to_integralSystem`.
- `Papers/arxiv_2205_07198/AprioriNonZero.lean`: `normOne`, `normTwo`, `normTwoPow`, and `prop_apriori`.
- `Papers/arxiv_2205_07198/HuygensNorms.lean`: `normThree`, `normFour`, `normSupOn`, `InExteriorConeOn`, and characteristic-strip integral bounds.
- `Papers/arxiv_2205_07198/AprioriLinear.lean`: `prop_apriori_linear` (`m = 0, 1, 2`) and `prop_apriori_linear_printed_support_counterexample`.
- `Papers/arxiv_2205_07198/AprioriZero.lean`: `prop_apriori_zero` and general trilinear/bilinear weighted estimates.
- `Papers/arxiv_2205_07198/NonZeroPicard.lean`: global Picard iteration sequence, geometric telescoping limit `geomTsumLim`, and `duhamelDx` bounds.
- `Papers/arxiv_2205_07198/LowerBoundNonZeroNorms.lean`: Section 3 time scaling and uniform `3 M ε` iterate norm bounds.
- `Papers/arxiv_2205_07198/LowerBoundNonZeroContraction.lean`: Section 3 geometric difference decay (`nonZero_diff_uw_ux`, `nonZero_diff_wx`).
- `Papers/arxiv_2205_07198/LowerBoundNonZero.lean`: proof of `thm_lower_bound_non_zero`.
- `Papers/arxiv_2205_07198/ZeroPicard.lean`: Huygens-subtracted Picard sequence `(zeroUSeq, zeroWSeq, zeroUxSeq, zeroWxSeq)` and pointwise/difference weighted bounds.
- `Papers/arxiv_2205_07198/LowerBoundZeroScaling.lean`: Section 5 scaling constants (`zeroN`, `zeroK0`) and 12 smallness bounds (`zero_scaled_smallness`).
- `Papers/arxiv_2205_07198/LowerBoundZeroIterates.lean`: uniform `3 N ε^{min(p,q)}` weighted-norm iterate bounds (`zero_iterate_bounds`).
- `Papers/arxiv_2205_07198/LowerBoundZeroContraction.lean`: Section 5 geometric contraction bounds (`zero_diff_UW_Ux`, `zero_diff_Wx`).
- `Papers/arxiv_2205_07198/LowerBoundZero.lean`: proof of `thm_lower_bound_zero`.
- `Papers/arxiv_2205_07198/BlowUpEngines.lean`: Riccati ODE blow-up (`ode_riccati_blowup`), characteristic Jacobian reduction (`duhamelOp_ge_quarter_triangle`), and cone iteration (`cone_iteration_blowup`).
- `Papers/arxiv_2205_07198/UpperBounds.lean`: proofs of `thm_upper_bound_non_zero` and `thm_upper_bound_zero`.
- `Papers/arxiv_2205_07198/LifespanSynthesis.lean`: Remark `rem:relation`, lifespan syntheses, Section 2 LYZ derivative comparison, and joint non-vacuity witnesses.
