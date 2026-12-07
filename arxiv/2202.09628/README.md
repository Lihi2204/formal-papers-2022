# Variational methods for some singular stochastic elliptic PDEs (`arXiv:2202.09628v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of I. Bailleul, H. Eulry, and T. Robert, *Variational methods for some singular stochastic elliptic PDEs* (`arXiv:2202.09628v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero `megatheorem` axioms.

## Source & Attribution

- **Title**: *Variational methods for some singular stochastic elliptic PDEs*
- **Author(s)**: I. Bailleul, H. Eulry, T. Robert
- **Copyright**: Copyright © 2022 I. Bailleul, H. Eulry, T. Robert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.09628 (`arXiv:2202.09628v2`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Operator framework and witnesses**: Following Section 2.1 of the paper (`main.tex:507-535`), all analytic, spectral, variational, and Choquard–Pekar results are proved unconditionally for any operator satisfying the four abstract properties (`EllipticHeatKernelOperator`, `InvertibleCompactOperator`) on a closed 2D Riemannian manifold (`IsRiemannianManifold`). Concrete unconditional realizations on the flat 2-torus `UnitAddTorus.FlatRiemannian 2` (`flatTorusEllipticOp`, `flatTorusInvertibleOp`, `exists_isRiemannianWhiteNoise_flatTorus2`) verify joint non-vacuity of the operator and spatial white noise interfaces.
- **Minor source clarifications and repairs**: Seven minor repairable discrepancies in the compiled source `arXiv:2202.09628v2` (`main.tex`) are documented below under `## Formalization Notes`, with formal counterexamples on genuine carriers in `Papers/arxiv_2202_09628/Errata.lean` and sharp repaired theorems proved across all downstream results.

## Supporting `PaperLib` Modules

- `PaperLib.Analysis.CalculusOfVariations.HalfBallLinking`: Rabinowitz's half-ball linking theorem (`CalculusOfVariations.rabinowitz_linking_of_sSup_lt_sInf`) via Brouwer degree and the ODE-free Ekeland–Cerami path-space minimax principle.
- `PaperLib.Analysis.CalculusOfVariations.BartschFountain`: Bartsch's fountain theorem (`CalculusOfVariations.bartsch_fountain`) for even $C^1$ functionals via Krasnosel'skii genus and a deformation-free Ekeland variational principle with symmetrized tent pseudogradients.
- `PaperLib.Optimization.Minimax.KyFanMinimax`: Ky Fan's minimax inequality (`Optimization.kyFan_minimax_inequality`) and Ghoussoub's self-dual minimization principle (`Optimization.ghoussoub_selfDual_minimization_of_tendsto_cobounded`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2202_09628.lean` | Root export module re-exporting all submodules. |
| `Papers/arxiv_2202_09628/Defs.lean` | `InvertibleCompactOperator`, `EllipticHeatKernelOperator`, `IsKatoClass`, `IsRiemannianWhiteNoise`, `not_finiteDimensional_lp2_riemannianVolume`, `not_finiteDimensional_energy`, `primitiveF`, `energyFunctional`, `IsWeakSolution`, `IsWeakSolutionUnshifted`, `SatisfiesAssumptionA`, `SatisfiesAssumptionARepaired`. |
| `Papers/arxiv_2202_09628/FlatTorusSobolev.lean` | Canonical flat 2-torus carrier `FlatTorus2`, $L^q$ transport `flatTorus2LpEquiv`, real Fourier Sobolev space `TorusH1`, dense embedding `torusH1ToL2`, compact embeddings `torusH1ToLq`. |
| `Papers/arxiv_2202_09628/FlatTorusWitness.lean` | Shifted heat kernel `flatTorusHeatKernel` with 2D Gaussian bounds and semigroup identity, spectral resolvent `flatTorusResolvent`, concrete witnesses `flatTorusEllipticOp`, `flatTorusInvertibleOp`, `exists_isRiemannianWhiteNoise`, and `exists_isRiemannianWhiteNoise_flatTorus2`. |
| `Papers/arxiv_2202_09628/SchauderExistence.lean` | Proposition 1 (`exists_solution_schauder`, `exists_solution_schauder_of_mul_lt_one`) and the sublinear growth variant (`exists_solution_schauder_sublinear`). |
| `Papers/arxiv_2202_09628/KatoClass.lean` | Lemma 3 (`isKatoClass_iff_heatKernelTimeSup_tendsto`), Proposition 4 (`isKatoClass_iff_resolventSupNorm_tendsto`), Proposition 5 (`kato_form_bound`), and $L^p$ inclusion (`isKatoClass_of_memLp`, `kato_form_bound_of_memLp`). |
| `Papers/arxiv_2202_09628/SpectralDecomposition.lean` | Theorem 2 (`thm_spectral_decomposition`, `thm_spectral_decomposition_general`, `SpectralDecomposition`) and Lemma 6 (`lemma_pos_spectral_gap`, `SpectralDecomposition.posSpectralGap_pos`). |
| `Papers/arxiv_2202_09628/EnergyRegularity.lean` | Lemma 7 (`hasFDerivAt_energyFunctional`, `contDiff_energyFunctional`, `fderiv_energyFunctional_apply`, `isWeakSolution_iff_forall_eq_zero`). |
| `Papers/arxiv_2202_09628/PalaisSmale.lean` | Theorem 9 (`thm_rabinowitz_linking`), Theorem 10 (`thm_bartsch_fountain`), and Proposition 11 (`potential_PS`, `potential_PS_unshifted`, `isPalaisSmale_energyFunctional_of_spectralDecomposition`). |
| `Papers/arxiv_2202_09628/ExistenceMultiplicity.lean` | Theorem 12 (`thm_link_PDE`, `thm_link_PDE_shifted`, `thm_link_PDE_relaxed_lower_bound`), Theorem 13 (`thm_fountain_PDE`, `thm_fountain_PDE_shifted`), and Corollary 14 (`cor_power_multiplicity`, `cor_power_multiplicity_seq`). |
| `Papers/arxiv_2202_09628/ChoquardPekar.lean` | Theorem 15 (`thm_ghoussoub`), Theorem 16 (`thm_choquard_pekar`), and the general nonlinearity variant (`thm_choquard_pekar_general`). |
| `Papers/arxiv_2202_09628/Errata.lean` | Formal counterexamples (`erratum_lemma7_not_differentiable_without_continuity`, `erratum_thm9_sup_norm_not_critical_value`, `erratum_assumptionA_zero_nonlinearity`, `erratum_thm13_missing_minus_sign`, `erratum_thm15_conjugate_sign`, `erratum_thm15_abs_coercivity`, `erratum_thm12_relaxed_lower_bound_factor_half`, `erratum_thm16_general_missing_sign`). |

## Paper-to-Lean Correspondence

| Paper Claim (`main.tex`) | Lean Declaration (`Papers.arxiv_2202_09628`) | Notes |
| :--- | :--- | :--- |
| Prop. 1 (, L551) | `exists_solution_schauder`, `exists_solution_schauder_of_mul_lt_one`, `exists_solution_schauder_sublinear` | Includes sublinear prose remark (L571–575). |
| Thm. 2 (, L594) | `thm_spectral_decomposition`, `thm_spectral_decomposition_general` | Proved for all Kato class potentials and specialized to $L^p$ ($p > 1$). |
| Lem. 3 (, L623) | `isKatoClass_iff_heatKernelTimeSup_tendsto` | Heat-kernel characterization of the Kato class. |
| Prop. 4 (, L673) | `isKatoClass_iff_resolventSupNorm_tendsto` | Resolvent $L^\infty$ characterization of the Kato class. |
| Prop. 5 (, L707) | `kato_form_bound`, `kato_form_bound_of_memLp` | Infinitesimal form boundedness of Kato potentials. |
| Lem. 6 (, L760) | `lemma_pos_spectral_gap`, `SpectralDecomposition.posSpectralGap_pos` | Positive spectral gap $\delta > 0$ on $\mathscr{E}_{>m}$. |
| Lem. 7 (L809) | `hasFDerivAt_energyFunctional`, `contDiff_energyFunctional`, `fderiv_energyFunctional_apply` | Repaired with joint continuity of $f$; see `## Formalization Notes` (1). |
| Defn. 8 (, L829) | `IsWeakSolution`, `IsWeakSolutionUnshifted`, `isWeakSolution_iff_forall_eq_zero` | Critical points of $\Phi$ for shifted and unshifted equations. |
| Defn. (unnumbered, L858) | `TauCeti.IsPalaisSmaleAt` | Canonical `TauCeti` Palais–Smale condition $(\mathrm{PS})_b$. |
| Thm. 9 (, L906) | `thm_rabinowitz_linking`, `thm_rabinowitz_linking_low_high` | Signed minimax level repair; see `## Formalization Notes` (2). |
| Thm. 10 (, L927) | `thm_bartsch_fountain` | Bartsch's fountain theorem on spectral subspaces. |
| Prop. 11 (, L971) | `potential_PS`, `potential_PS_unshifted` | Repaired Assumption (A) nondegeneracy; see `## Formalization Notes` (3). |
| Thm. 12 (, L1048) | `thm_link_PDE`, `thm_link_PDE_shifted`, `thm_link_PDE_relaxed_lower_bound` | Includes relaxed lower-bound remark (L1091); see `## Formalization Notes` (6). |
| Thm. 13 (, L1095) | `thm_fountain_PDE`, `thm_fountain_PDE_shifted` | Repaired sign $-H u + a u = f(\cdot, u)$; see `## Formalization Notes` (4). |
| Cor. 14 (L1135) | `cor_power_multiplicity`, `cor_power_multiplicity_seq` | Infinitely many weak solutions for $u |u|^\ell$ ($\ell \neq 0$ even). |
| Thm. 15 (, L1181) | `thm_ghoussoub` | Repaired Fenchel sign and scalar coercivity; see `## Formalization Notes` (5). |
| Thm. 16 (, L1214) | `thm_choquard_pekar`, `thm_choquard_pekar_general` | Includes general $(w \star f(u)) g(u)$ remark (L1262–1266); see `## Formalization Notes` (7). |

## Formalization Notes

Seven minor repairable discrepancies in the compiled source `main.tex` (`arXiv:2202.09628v2`) were identified during formalization. Each literal discrepancy is witnessed by a standard-Lean-axioms counterexample in `Papers/arxiv_2202_09628/Errata.lean`, and the sharp repaired statement is proved and used across all downstream results.

1. **Lemma 7 (`main.tex:794-815`, `arXiv:2202.09628v2`) — continuity hypothesis for $C^1$ regularity of $\Phi$**:
   The text before Lemma 7 assumes only $f(x, \cdot) \in L^1_{\mathrm{loc}}(\mathbb{R})$ and polynomial growth $|f(x, z)| \le C(1 + |z|^r)$, which does not guarantee Fréchet differentiability of the Nemytskii functional. `Papers.arxiv_2202_09628.erratum_lemma7_not_differentiable_without_continuity` shows that for every `EllipticHeatKernelOperator` on a nonempty closed Riemannian manifold, the step function $f(x, z) = \mathbf{1}_{z \ge 0}$ satisfies $f(x, \cdot) \in L^1_{\mathrm{loc}}$ and $|f(x, z)| \le 1 + |z|$, yet `energyFunctional op 0 f` is not Fréchet differentiable at $0$. Adding joint continuity `Continuous (Function.uncurry f)` (already assumed in Section 3.3 via $f \in C^1(\mathcal{S} \times \mathbb{R}, \mathbb{R})$) repairs Lemma 7 in `Papers.arxiv_2202_09628.hasFDerivAt_energyFunctional` and `Papers.arxiv_2202_09628.contDiff_energyFunctional`.

2. **Theorem 9 (, `main.tex:906-918`, `arXiv:2202.09628v2`) — signed minimax level in Rabinowitz's linking theorem**:
   The minimax level is printed with an absolute-value supremum norm $\inf_{\rho \in \Gamma} \|\Phi \circ \rho\|_\infty$ rather than the signed minimax level $b = \inf_{\rho \in \Gamma} \sup_{Q} (\Phi \circ \rho)$. `Papers.arxiv_2202_09628.erratum_thm9_sup_norm_not_critical_value` constructs a shifted quartic saddle functional on `EuclideanSpace ℝ (Fin 2)` satisfying all hypotheses of Theorem 9 for which $\inf_{\rho \in \Gamma} \|\Phi \circ \rho\|_\infty \ge 8$ exceeds $\sup \Phi \le -1$ and is not a critical value, whereas the signed level `CalculusOfVariations.linkingMinimaxLevel` is attained at a critical point. Theorem 9 is formalized with the signed minimax level in `Papers.arxiv_2202_09628.thm_rabinowitz_linking` and `Papers.arxiv_2202_09628.thm_rabinowitz_linking_low_high`.

3. **Assumption (A), Proposition 11, Theorems 12–13 (, , , `main.tex:954-981, 1048-1101`, `arXiv:2202.09628v2`) — nondegeneracy in Assumption (A)**:
   The literal conditions in `SatisfiesAssumptionA` (`main.tex:954-966`) do not rule out $F(x, z) = 0$ on $|z| = k$, so $f \equiv 0$ satisfies literal Assumption (A) and oddness; however, the proof of Proposition 11 (`main.tex:979`, `\eqref{EqInequalityF}`) integrates $\gamma F(x, z) \le z f(x, z)$ to obtain a strictly positive superquadratic lower bound $F(x, z) \ge c_1 |z|^\gamma - c_2$ with $c_1 > 0$. `Papers.arxiv_2202_09628.erratum_assumptionA_zero_nonlinearity` proves that on any nonempty closed Riemannian manifold, $f \equiv 0$ satisfies `SatisfiesAssumptionA` and oddness, yet fails `\eqref{EqInequalityF}`, fails $(\mathrm{PS})_0$ for a resonant constant potential, admits only the trivial weak solution $u = 0$ for $a \equiv c$, and admits no sequence of weak solutions with diverging energy. Adding the uniform nondegeneracy hypothesis $\exists c_0 > 0,\, \forall x,\, |z| = k \implies c_0 \le F(x, z)$ (`SatisfiesAssumptionARepaired`) yields `\eqref{EqInequalityF}` and repairs Proposition 11 (`potential_PS`, `potential_PS_unshifted`), Theorem 12 (`thm_link_PDE`), and Theorem 13 (`thm_fountain_PDE`).

4. **Theorem 13 (, `main.tex:1095-1101`, `arXiv:2202.09628v2`) — missing minus sign in the displayed PDE**:
   Line `main.tex:1098` displays $H u = a u + f(\cdot, u)$ (which corresponds to $-H u + a u = -f(\cdot, u)$), whereas the proof (`main.tex:1106-1131`) applies Bartsch's fountain theorem to the energy functional $\Phi$ of $-H u + a u = f(\cdot, u)$. `Papers.arxiv_2202_09628.erratum_thm13_missing_minus_sign` shows that for every `EllipticHeatKernelOperator`, the odd cubic nonlinearity $f(x, z) = z^3$ satisfies `SatisfiesAssumptionARepaired`, yet the equation $-H_c u = -u^3$ admits only the trivial weak solution $u = 0$. Theorem 13 is formalized for the intended equation $-H u + a u = f(\cdot, u)$ in `Papers.arxiv_2202_09628.thm_fountain_PDE` and `Papers.arxiv_2202_09628.thm_fountain_PDE_shifted`.

5. **Theorem 15 (, `main.tex:1181-1194`, `arXiv:2202.09628v2`) — Fenchel-conjugate sign and scalar coercivity**:
   Two minor typographical slips appear in the statement of Ghoussoub's self-dual minimization theorem: (a) the self-dual functional is written with $-\varphi^*(\Lambda u)$ instead of $+\varphi^*(-\Lambda u)$, and (b) the coercivity condition is written with a norm $\|\varphi(u) + (\Lambda u)(u)\| \to +\infty$ instead of the signed scalar divergence $\varphi(u) + (\Lambda u)(u) \to +\infty$. `Papers.arxiv_2202_09628.erratum_thm15_conjugate_sign` and `Papers.arxiv_2202_09628.erratum_thm15_abs_coercivity` witness both discrepancies on genuine Hilbert spaces (the latter via $\varphi \equiv 0$, $\Lambda u = (-1 - u^2)\,\mathrm{id}$ on $\mathbb{R}$, where $|\varphi(u) + (\Lambda u)(u)| \to +\infty$ yet $-\Lambda u \notin \partial\varphi(u)$ for all $u$). The repaired theorem is proved in `Optimization.ghoussoub_selfDual_minimization_of_tendsto_cobounded` and recalled in `Papers.arxiv_2202_09628.thm_ghoussoub`, yielding Theorem 16 (`thm_choquard_pekar`, `thm_choquard_pekar_general`).

6. **Theorem 12 relaxed lower-bound remark (`main.tex:1079, 1091`, `arXiv:2202.09628v2`) — factor of $1/2$ in the lower bound on $F$**:
   Line `main.tex:1079` bounds $\Phi(u) \le \int_{\mathcal{S}} (\frac{\mu_m}{2} u^2 - F(\cdot, u)) \le 0$ for $u \in \mathscr{E}_{\le m}$, whereas the remark on line `main.tex:1091` states that the proof extends when $F(\cdot, z) \ge \mu_m z^2$ (dropping the factor $1/2$, which is strictly weaker when $\mu_m < 0$). `Papers.arxiv_2202_09628.erratum_thm12_relaxed_lower_bound_factor_half` proves that for every `EllipticHeatKernelOperator` on a nonempty closed 2D Riemannian manifold, there exist a constant potential $a$, a spectral decomposition with $\mu_m < 0$, and a smooth nonlinearity $f$ satisfying all hypotheses of `thm_link_PDE_relaxed_lower_bound` together with $\mu_m z^2 \le F(x, z)$, yet $\Phi(u) > 0$ for an eigenfunction $u \in \mathscr{E}_{\le m}$ (refuting $\Phi|_{\mathscr{E}_{\le m}} \le 0$ at `main.tex:1079`). The sharp lower bound $\frac{\mu_m}{2} z^2 \le F(x, z)$ matching `main.tex:1079` is proved in `Papers.arxiv_2202_09628.thm_link_PDE_relaxed_lower_bound`.

7. **Theorem 16 general nonlinearity remark (`main.tex:1262-1266`, `arXiv:2202.09628v2`) — sign/coercivity hypotheses on $f$ and $g$**:
   Lines `main.tex:1262-1266` state that Theorem 16 extends to $(-H_c + a) u = (w \star f(u)) g(u)$ for uniformly continuous $f, g : \mathbb{R} \to \mathbb{R}$ satisfying $|f(z)| \lesssim 1 + |z|^p$ and $|g(z)| \lesssim 1 + |z|^{q-1}$, omitting the sign conditions ensuring coercivity of $\varphi(u) + (\Lambda u)(u)$ when $w \le 0$. `Papers.arxiv_2202_09628.erratum_thm16_general_missing_sign` proves that for every `EllipticHeatKernelOperator` on `UnitAddTorus.FlatRiemannian 2`, there exist uniformly continuous $f, g : \mathbb{R} \to \mathbb{R}$ with $|f(z)| \le 1 + |z|$ and $|g(z)| \le C_g (1 + |z|)$, $a \equiv 0 \in L^\infty$ ($a \ge 0$), and $w \equiv -1 \in L^1$ ($w \le 0$) for which $(-H_c + a) u = (w \star f(u)) g(u)$ admits no weak solution $u \in \mathscr{E}$. Adding the sign hypotheses `0 ≤ f z` and `0 ≤ g z * z` (satisfied by $f(z) = |z|^p$ and $g(z) = |z|^{q-2} z$ in Theorem 16) repairs the general existence theorem in `Papers.arxiv_2202_09628.thm_choquard_pekar_general`.
