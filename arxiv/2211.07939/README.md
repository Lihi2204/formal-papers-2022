# Formalization of `arXiv:2211.07939`

## Source & Attribution

- **Title**: *Subspace-hypercyclic conditional type operators on $L^p$-spaces*
- **Author(s)**: M. R. Azimi, Z. Naghdi
- **Copyright**: Copyright © 2022 M. R. Azimi, Z. Naghdi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.07939 (`arXiv:2211.07939`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all definitions, preliminary linear-dynamics and conditional-expectation
machinery, theorems, remarks, corollaries, propositions, and examples in
`main.tex` (`arXiv:2211.07939`), in `namespace Papers.arxiv_2211_07939`
over canonical `Mathlib` / `TauCeti` / `PaperLib` carriers (`MeasureTheory.Lp ℝ p μ`,
`MeasureTheory.lpMeas ℝ ℝ m p μ`, `MeasureTheory.condExp`, `MeasureTheory.QuasiMeasurePreserving`,
`MeasureTheory.Measure.rnDeriv`, and `Dynamics.IsHypercyclic`), with a $\sigma$-finite extension of
conditional expectation (`sigmaCondExp`) supporting $L^p$ functions and essentially bounded weights on
infinite $\sigma$-finite measure spaces.

| Source Item | Location | Lean 4 Declaration(s) |
| --- | --- | --- |
| Orbit & Subspace Linear Dynamics | `main.tex:98–116` | `orbit`, `IsSubspaceHypercyclicVector`, `IsSubspaceHypercyclic`, `IsSubspaceTransitive`, `IsSubspaceTopologicallyMixing`, `IsSubspaceWeaklyMixing` |
| Subspace-Hypercyclicity Criterion & Baire Theorems | `main.tex:123–135` | `SatisfiesSubspaceHypercyclicityCriterion`, `.isSubspaceTransitive`, `IsSubspaceTransitive.isSubspaceHypercyclic`, `.isSubspaceHypercyclic` |
| Subspace Bès–Peris Theorem | `main.tex:710–724` | `IsSubspaceWeaklyMixing.satisfiesSubspaceHypercyclicityCriterion` |
| Transformations & Radon–Nikodym Derivatives | `main.tex:159–212` | `IsPeriodicTransformation`, `IsAperiodicTransformation`, `IsFinitelyNonMixing`, `IsNormalTransformation`, `rnDerivIter`, `rnDerivOne`, `rnDerivIterSub`, `rnDerivSharpIter`, `rnDerivSharpIterSub` |
| Conditional Expectation on $\sigma$-Finite Spaces | `main.tex:213–238` | `sigmaCondExp`, `sigmaCondExpCLM`, `condExpPullback`, `iterCondWeight` |
| Weighted Composition & Conditional Operator $T_u$ | `main.tex:243–255` | `IsBoundedWeightedComp`, `weightedCompCLM`, `condWeightedCompCLM` |
| Theorem 2.1 (Periodic $\varphi$) | `main.tex:311–384` | `theorem_2_1_periodic_not_subspaceHypercyclic` |
| Remark 2.2 ($u = 1$ Orbit Bound) | `main.tex:385–398` | `remark_2_2_unweighted_periodic_orbit_bound`, `remark_2_2_unweighted_periodic_not_subspaceHypercyclic` |
| Corollary 2.3 ($\mathcal{A} = \varphi^{-1}(\Sigma)$) | `main.tex:399–407` | `corollary_2_3_finite_orbit_counterexample` (orbit display counterexample), `coeFn_condWeightedCompCLM_pow_comap`, `coeFn_condWeightedCompCLM_pow_period_comap`, `corollary_2_3_comap_periodic_not_subspaceHypercyclic` |
| Theorem 2.4 (, Necessary Conditions) | `main.tex:408–528` | `theorem_2_4_necessary` |
| Theorem 2.5 (, Sufficient Conditions) | `main.tex:530–625` | `theorem_2_5_and_corollary_2_7_counterexample` (literal counterexample), `theorem_2_5_sufficient_of_rnDerivIterSub`, `theorem_2_5_sufficient` (sharp repair) |
| Proposition 2.6 (, 4-Way TFAE) | `main.tex:626–725` | `proposition_2_6_tfae` |
| Corollary 2.7 (, Topological Mixing) | `main.tex:726–757` | `corollary_2_7_mp`, `corollary_2_7_mpr` (sharp repair), `corollary_2_7_iff` |
| Example 2.8 & Non-Vacuity Witnesses | `main.tex:761–806` | `example_2_8_not_measurable_subalgebra`, `example_2_8_not_subalgebraAeSurjective`, `example_2_8_not_finitelyNonMixing`, `example_2_8_condExp_mismatch`, `example_2_8_condExp_indicator_mismatch`, `example_2_8_not_bounded`, `example_2_8_condWeightedComp_unbounded`, `example_2_8_repaired_subspaceTopologicallyMixing`, `example_2_8_repaired_subspaceHypercyclic`, `example_2_8_repaired_subspaceWeaklyMixing`, `example_2_8_repaired_not_hypercyclic`, `nonvacuity_witness_theorems_2_4_to_2_7`, `nonvacuity_witness_periodic_theorems` |

### Local Integrability Guards for Conditional Expectations

In Mathlib, `MeasureTheory.condExp` takes the fallback value `0` on non-integrable inputs, and `sigmaCondExp` extends conditional expectation to $\sigma$-finite subalgebras $\mathcal{A}$ via disjoint finite-measure $\mathcal{A}$-measurable shells. Accordingly, `theorem_2_1_periodic_not_subspaceHypercyclic`, `theorem_2_4_necessary`, `theorem_2_5_sufficient`, `theorem_2_5_sufficient_of_rnDerivIterSub`, `proposition_2_6_tfae`, `corollary_2_7_mp`, `corollary_2_7_mpr`, and `corollary_2_7_iff` include the benign local integrability hypothesis `hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u` — while Corollary 2.3 (`coeFn_condWeightedCompCLM_pow_comap`, `coeFn_condWeightedCompCLM_pow_period_comap`, `corollary_2_3_comap_periodic_not_subspaceHypercyclic`) includes `hu_loc : IsLocallyIntegrableOnSubalgebra hφ_meas.comap_le μ u`, and Theorem 2.4, Proposition 2.6, Corollary 2.7 `(i) ⇒ (ii)`, and `corollary_2_7_iff` include `hW_loc : ∀ n : ℕ, IsLocallyIntegrableOnSubalgebra (comap_iterate_le hm hφ_meas n) μ (iterCondWeight hm μ φ u n)` for pullback conditional expectations of iterated conditional weights — so `sigmaCondExp` avoids its zero fallback branch. These guards hold automatically whenever $u \in L^\infty(\Sigma)$ (`IsLocallyIntegrableOnSubalgebra.of_memLp`), for $u = 1$ in Remark 2.2 (`IsLocallyIntegrableOnSubalgebra.const`), and in all concrete witness models in `Examples.lean`.

## Formalization Notes

1. **Missing subalgebra surjectivity hypothesis in Theorem 2.5 (, `main.tex:530–549`) and Corollary 2.7 `(ii) ⇒ (i)` (, `main.tex:726–741`) in `arXiv:2211.07939`**:
   The literal hypotheses assume only $\varphi^{-1}(\mathcal{A}) \subseteq \mathcal{A} \subseteq \Sigma_\infty$ and normality of $\varphi$ on $(X, \Sigma, \mu)$, without requiring $\varphi(\mathcal{A}) \subseteq \mathcal{A}$ (`IsSubalgebraAeSurjective`). However, the proofs define $f_k = (f \circ \varphi^{-n_k}) / (\prod_{i=0}^{n_k-1} E^{\mathcal{A}}(u) \circ \varphi^i \circ \varphi^{-n_k})$ (and $D_\varphi(f) = (f \circ \varphi^{-1}) / (E^{\mathcal{A}}(u) \circ \varphi^{-1})$) and assert $f_k \in L^p(\mathcal{A})$, which fails unless $\mathcal{A}$-measurable functions precomposed with $\varphi^{-1}$ remain $\mathcal{A}$-measurable (up to $\mu$-null sets). Indeed, `Papers.arxiv_2211_07939.theorem_2_5_and_corollary_2_7_counterexample` exhibits a concrete $\sigma$-finite measure space $(\mathbb{Z} \times \mathrm{Bool}, \mathrm{Measure.count})$ with bilateral shift $\varphi(n, b) = (n + 1, b)$ and subalgebra $\mathcal{A}$ generated by singletons for $n < 0$ and two-point fibers $\{n\} \times \mathrm{Bool}$ for $n \ge 0$: all literal hypotheses of Theorem 2.5 and Corollary 2.7 `(ii)` hold, yet $T_u$ is neither subspace-hypercyclic nor subspace-topologically mixing with respect to $L^2(\mathcal{A})$. Adding the sharp missing condition `IsSubalgebraAeSurjective m μ φ` ($\forall A \in \mathcal{A},\ \exists B \in \mathcal{A},\ A =_\mu \varphi^{-1}(B)$ — which is also automatically implied by subspace-hypercyclicity or subspace-topological mixing via `isSubalgebraAeSurjective_of_denseRange`, so Proposition 2.6 requires no extra hypothesis) yields `theorem_2_5_sufficient`, `corollary_2_7_mpr`, and `corollary_2_7_iff`.
2. **Mathematical issues in Example 2.8 (`main.tex:761–806`) in `arXiv:2211.07939`**:
   On $(\mathbb{R}, \mathrm{volume})$ with the symmetric $\sigma$-subalgebra $\mathcal{A}$ generated by intervals $(-a, a)$, translation $\varphi(x) = x + t$ ($t > 0$), and $u(x)$ defined in `main.tex:776–781` ($r > 1$), four compiled claims in Example 2.8 do not hold:
   - $\varphi^{-1}(\mathcal{A}) \nsubseteq \mathcal{A}$ and `¬ IsSubalgebraAeSurjective` (`Papers.arxiv_2211_07939.example_2_8_not_measurable_subalgebra`, `example_2_8_not_subalgebraAeSurjective`).
   - Translation $x \mapsto x + t$ ($t > 0$) is not finitely non-mixing (`Papers.arxiv_2211_07939.example_2_8_not_finitelyNonMixing`).
   - The even-part formula for $E^{\mathcal{A}}(u)(x)$ on $|x| \ge 1$ is $\frac{1}{2}(u(x) + u(-x)) = \frac{1}{2}(-|x|^3 + 2|x| + r + r^{-1})$, not the piecewise constant $r$ (for $x \ge 1$) and $1/r$ (for $x \le -1$) stated in `main.tex:783–786` (`Papers.arxiv_2211_07939.example_2_8_condExp_mismatch`, `example_2_8_condExp_indicator_mismatch`).
   - Neither $u C_\varphi$ nor $T_u$ is bounded on $L^p(\mathbb{R})$ for $1 \le p < \infty$ because $u(x) = 2x + r$ is unbounded as $x \to +\infty$ (`Papers.arxiv_2211_07939.example_2_8_not_bounded`, `example_2_8_condWeightedComp_unbounded`).
   A fully verified repair exhibiting all desired properties (subspace-topological mixing, subspace-hypercyclicity, subspace-weak mixing, and failure of ambient hypercyclicity) is provided on $(\mathbb{Z} \times \mathrm{Bool}, \mathrm{Measure.count})$ in `Papers.arxiv_2211_07939.Examples` (`example_2_8_repaired_subspaceTopologicallyMixing`, `example_2_8_repaired_subspaceHypercyclic`, `example_2_8_repaired_subspaceWeaklyMixing`, `example_2_8_repaired_not_hypercyclic`), alongside unconditional joint non-vacuity witnesses (`nonvacuity_witness_theorems_2_4_to_2_7`, `nonvacuity_witness_periodic_theorems`).
3. **Finite-orbit display in Corollary 2.3 (`main.tex:399–407`) in `arXiv:2211.07939`**:
   When $\mathcal{A} = \varphi^{-1}(\Sigma)$ and $\varphi$ is periodic ($\varphi^m = I$), Corollary 2.3 displays $\mathrm{orb}(T_u, f)$ as the $(m+1)$-element set $\{f, E^{\varphi^{-1}\Sigma}(u) f \circ \varphi, \dots, (\prod_{i=0}^{m-1} E^{\varphi^{-1}\Sigma}(u) \circ \varphi^i) f\}$. Because higher iterates $T_u^{km+r} f$ ($k \ge 1$) carry factors $(\prod_{i=0}^{m-1} E^{\varphi^{-1}\Sigma}(u) \circ \varphi^i)^k$, that finite set equality does not hold in general when $u \neq 1$. Indeed, `Papers.arxiv_2211_07939.corollary_2_3_finite_orbit_counterexample` proves that on $(\mathbb{Z} \times \mathrm{Bool}, \mathrm{Measure.count})$ with period-$2$ involution `perSwap`, pullback subalgebra $\varphi^{-1}(\Sigma)$, weight `uEx`, and $f = \mathbf{1}_{\{(0, \mathrm{false})\}}$, every hypothesis of Corollary 2.3 holds yet $\mathrm{orb}(T_{u_{\mathrm{ex}}}, f)$ is infinite and $(T_{u_{\mathrm{ex}}}^3 f) \notin \{T_{u_{\mathrm{ex}}}^j f \mid j \le 2\}$. In Lean, this display is replaced by the exact a.e. iterate and period formulas for all $n \in \mathbb{N}$ (`Papers.arxiv_2211_07939.coeFn_condWeightedCompCLM_pow_comap` and `coeFn_condWeightedCompCLM_pow_period_comap`), together with the non-subspace-hypercyclicity conclusion (`corollary_2_3_comap_periodic_not_subspaceHypercyclic`).

## Modules

- `Papers/arxiv_2211_07939.lean`: Top-level export module.
- `Papers/arxiv_2211_07939/SubspaceDynamics.lean`: Section 1 subspace linear dynamics and Bès–Peris theorem.
- `Papers/arxiv_2211_07939/SigmaCondExp.lean`: $\sigma$-finite conditional expectation and $L^p$ projection.
- `Papers/arxiv_2211_07939/Defs.lean`: Transformations, Radon–Nikodym derivatives, restricted $L^\infty$ quantities, and $T_u$.
- `Papers/arxiv_2211_07939/OperatorApi.lean`: Change-of-variables and $T_u^n$ iterate formulas.
- `Papers/arxiv_2211_07939/SubalgebraBridge.lean`: Dense-range subalgebra surjectivity and Radon–Nikodym bounds.
- `Papers/arxiv_2211_07939/PeriodicAndNecessary.lean`: Theorem 2.1, Remark 2.2, Corollary 2.3, and Theorem 2.4.
- `Papers/arxiv_2211_07939/MixingCore.lean`: Baire/completeness properties of $L^p(\mathcal{A})$ and right-inverse transitivity core.
- `Papers/arxiv_2211_07939/ChebyshevExtract.lean`: Chebyshev extraction for Theorem 2.4, Proposition 2.6, and Corollary 2.7.
- `Papers/arxiv_2211_07939/SufficientAndMixing.lean`: Theorem 2.5, Proposition 2.6, and Corollary 2.7.
- `Papers/arxiv_2211_07939/Example28Refutation.lean`: Refutations of the four issues in Example 2.8 on $(\mathbb{R}, \mathrm{volume})$.
- `Papers/arxiv_2211_07939/Counterexamples.lean`: Counterexample showing literal Theorem 2.5 and Corollary 2.7 `(ii) ⇒ (i)` fail without $\varphi(\mathcal{A}) \subseteq \mathcal{A}$.
- `Papers/arxiv_2211_07939/Examples.lean`: Repaired subspace-hypercyclic non-hypercyclic example and joint non-vacuity witnesses.
- `Papers/arxiv_2211_07939/formalization.yaml`: Formalization metadata (`v0.4`).
