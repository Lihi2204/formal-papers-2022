# PDM Klein-Gordon Particles in Som-Raychaudhuri Cosmic String Spacetime (`arXiv:2211.00932v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This formalization covers Omar Mustafa's paper (`arXiv:2211.00932v2`, `GodelPDM1.tex`) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): Sections 1–4 (`e1`–`e34`) and Appendix 6.1 (`Ae1`–`Ae12`, `Ae14`–`Ae15`) are formalized (with local typographical and algebraic repairs, exact smooth `L²((0, ∞))` confluent hypergeometric eigenfunctions at `|ℒ̃| = 1/2` with finite nonzero origin amplitude `R(0) ≠ 0`, and Section 4 vorticity-energy correlations), while the `β' ≠ 0` Heun–Kummer identity `(Ae13)` in Appendix 6.1 and the unconditional polynomial truncation claim `(e38)`/`(e38-1)` (omitting `A_{n+1} = 0`) in Appendix 6.2 are refuted for nonzero mass and linear-confinement coupling (`m₀ * κ ≠ 0`), and strictly dependent downstream claims are omitted.

## Source & Attribution

- **Title**: *PDM Klein-Gordon particles in Som-Raychaudhuri cosmic string spacetime with space-like dislocation and a non-uniform magnetic field: spacetime associated degeneracies, vorticity-energy, and charge-energy correlations*
- **Author(s)**: Omar Mustafa
- **Copyright**: Copyright © 2022 Omar Mustafa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.00932 (`arXiv:2211.00932v2`); DOI: https://doi.org/10.1142/S0219887823502213; *International Journal of Geometric Methods in Modern Physics*, 20 (2023) 2350221
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All discrepancies between the compiled LaTeX source (`GodelPDM1.tex`, `arXiv:2211.00932v2`) and the Lean 4 formalization below are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2211_00932`:

### Refuted Unconditional Claims

1. **`(e38)` and `(e38-1)` (`GodelPDM1.tex:635-650`, `arXiv:2211.00932v2`, Appendix 6.2) — polynomial truncation without the compatibility constraint `A_{n+1} = 0`**:
   - Substituting the ansatz `(e35)` into the radial ODE `(e29)` and terminating the power series at degree `n ≥ 0` yields the polynomial differential residual
     $$\rho P''(\rho) + (1 + 2|\tilde{\mathcal{L}}| - 2 A_1 \rho - 2\rho^2) P'(\rho) + (-A_1(1 + 2|\tilde{\mathcal{L}}|) + (\tilde{\lambda}/|\tilde{\omega}|)\rho) P(\rho) = -(n+1)(n + 1 + 2|\tilde{\mathcal{L}}|) A_{n+1} \rho^n - (2n - \tilde{\lambda}/|\tilde{\omega}|) A_n \rho^{n+1}$$
     (`Papers.arxiv_2211_00932.kgHeunPoly_ode_residual`). Consequently, a truncated degree-`n` polynomial solves `(e29)` on `(0, ∞)` if and only if **both** `A_{n+1} = 0` and `(\tilde{\lambda}/|\tilde{\omega}| - 2n) A_n = 0` hold simultaneously (`Papers.arxiv_2211_00932.kgRadialODEReal_heunPoly_eq_zero_iff`). Treating `\tilde{\lambda} = 2|\tilde{\omega}|n` as sufficient for all `n ≥ 0` in `(e38)` and `(e38-1)` (and dismissing `A_{n+1} = 0` as redundant at `GodelPDM1.tex:676`) omits the independent compatibility requirement `A_{n+1} = 0`.
   - At `n = 0`, `A_0 = 1` and `A_1 = \tilde{\kappa} / (2|\tilde{\omega}|^{3/2}) = m_0 \kappa / |\tilde{\omega}|^{3/2} ≠ 0` whenever `m_0 ≠ 0` and `κ ≠ 0`, so the `n = 0` truncated candidate never satisfies `(e29)` on `(0, ∞)` for any `\grave{\lambda}` (`Papers.arxiv_2211_00932.not_kgHeunPoly_zero_solves_e29`), gives nonzero residual at `r = 1` when `\tilde{\lambda} = 0` (`Papers.arxiv_2211_00932.kgRadialODEReal_heunPoly_zero_at_one_ne_zero`), and produces the `(e40)`/`(e41)` contradiction `|\tilde{\mathcal{L}}| = -1/2` (`Papers.arxiv_2211_00932.not_kgHeunRecurrenceE40Rep_zero_linConf`) rather than confirming `(e38)`. An explicit square-integrable `n = 1` solution where both `A_2 = 0` and `\tilde{\lambda} = 2|\tilde{\omega}|` hold is verified in `Papers.arxiv_2211_00932.exists_kgHeunPoly_one_exact_sol`, and joint parameter non-vacuity is verified in `Papers.arxiv_2211_00932.exists_heun_standing_hypotheses_witness`.

2. **`(Ae13)` (`GodelPDM1.tex:593-595`, `arXiv:2211.00932v2`, Appendix 6.1) — Heun–Kummer comparison at `\beta' ≠ 0`**:
   - Comparing the `|\tilde{\mathcal{L}}| = 1/2` Kummer solution `(Ae11)` (`GodelPDM1.tex:578-582`) with the biconfluent Heun ansatz `(e31)` (`GodelPDM1.tex:462-467`) yields `(Ae13)`: `(y + \beta'/2) \,_1F_1((3 - \gamma')/4, 3/2, (y + \beta'/2)^2) = y H_B(1, \beta', \gamma', 0, y)` (up to a constant scalar).
   - At `\gamma' = 3` (`n_r = 0`), `\,_1F_1(0, 3/2, \cdot) \equiv 1`, so as `y \to 0^+` the LHS tends to `\beta'/2 ≠ 0` whenever `\beta' ≠ 0`, whereas the RHS tends to `0 \cdot H_B(1, \beta', 3, 0, 0) = 0`. Thus the two functions are linearly independent solutions of `(Ae1)` and cannot agree up to any constant scalar `c \in \mathbb{C}` on `(0, ∞)` (`Papers.arxiv_2211_00932.not_ae13_relation_of_beta_ne_zero`, `Papers.arxiv_2211_00932.not_ae13_literal_of_beta_ne_zero`, `Papers.arxiv_2211_00932.not_ae13_relation_physical`, `Papers.arxiv_2211_00932.not_ae13_relation_physical_nonvacuous`).
   - When `\beta' = 0` (`m_0 \kappa = 0`), the classical Heun–Kummer identities `(Ae14)` and `(Ae15)` (`GodelPDM1.tex:598-603`) hold identically and are proved in `Papers.arxiv_2211_00932.heunB_zero_zero_eq_kummerM_ae14` and `Papers.arxiv_2211_00932.heunB_one_zero_eq_kummerM_ae15`.

Downstream results not formalized (depend on `(e38)`, `(e38-1)`, and `(Ae13)`): the unconditional polynomial-solution interpretation of `(e33)`/`(e38)` for arbitrary `|\tilde{\mathcal{L}}| ≠ 1/2` and `m₀ * κ ≠ 0` without the compatibility condition `A_{n+1} = 0`, and the claim in Appendix 6.1 (`GodelPDM1.tex:596, 604`) that `(Ae13)` forces biconfluent Heun polynomials at `\beta' ≠ 0` to be even polynomials of degree `2 n_r` without `A_{n+1} = 0`. Note that at `|\tilde{\mathcal{L}}| = 1/2`, the exact smooth `L²((0, ∞))` eigenfunctions `(Ae11)` with finite nonzero origin amplitude `R(0) ≠ 0` and eigenvalues `(Ae12)` = `(e33)` are valid and fully formalized for all `n_r : ℕ` in `AppendixKummer.lean` (and for `n_r = 0` in `HeunConfinement.lean`), together with the algebraic equivalence `(e33)` ↔ repaired `(e34)`, the Section 4 `(e34)` vorticity-energy correlations (`GodelPDM1.tex:504-508`), the `κ = 0` pure-oscillator specialization, and the valid `\beta' = 0` Heun–Kummer identities `(Ae14)`–`(Ae15)`.

### Local Statement Discrepancies Repaired

1. **`(e6)` + `(e7)` symmetric PDM radial ordering (`GodelPDM1.tex:127-128, 138, 146-148`)**:
   - `(e6)` writes `(1/r) \tilde{D}_r r \tilde{D}_r` with `(e7)` defining `\tilde{D}_r = \partial_r + \mathcal{F}_r` on both factors, whereas the Mustafa–Mazharimousavi PDM ordering in `(e8)` and `(e11)`–`(e12)` requires `(1/r)(\partial_r + \mathcal{F}_r) r (\partial_r - \mathcal{F}_r)`.
   - Counterexample at `g(r) = r²`, `Ψ ≡ 1`: `Papers.arxiv_2211_00932.not_kgOperatorE6_eq_kgOperatorE8Repaired` (`DalembertianBridge.lean`); repaired via `kgRadialAdjointDeriv` in `kgOperatorE8Repaired`.

2. **`(e8)` omitted `\partial_t` in the `t`–`\varphi` cross term (`GodelPDM1.tex:145`)**:
   - The second term in `(e8)` is typeset as `-(2\Omega/\alpha)(\partial_\varphi - i e A_\varphi)` without `\partial_t`, whereas `(e6)` has `\tilde{D}_t \tilde{D}_\varphi` and `(e11)`–`(e13)` require `-(2\Omega/\alpha)\partial_t(\partial_\varphi - i e A_\varphi)`.
   - Counterexample: `Papers.arxiv_2211_00932.not_kgOperatorE8Literal_eq_kgOperatorE8Repaired` (`DalembertianBridge.lean`); repaired in `kgOperatorE8Repaired` and proved equivalent to `(e11)`–`(e13)` in `kgOperatorE8Repaired_separatedAnsatz_eq_zero_iff`.

3. **`(e18)` dropped rotational cross term at `B_0 = 0` (`GodelPDM1.tex:315`)**:
   - `(e18)` writes `\tilde{\lambda} = E^2 - e B_0 \mathcal{L} - (k^2 + m_0^2)` (dropping `-2\Omega E \mathcal{L}` at `B_0 = 0`), whereas `(e19)`–`(e21.3)` use `\lambda = E^2 - 2\Omega E \mathcal{L} - (k^2 + m_0^2)`.
   - Counterexample: `Papers.arxiv_2211_00932.not_kgPdmLambdaLiteral_eq_kgSpectralLambda` (`OscillatorSpectra.lean`); repaired using `kgSpectralLambda` in `kgRadialODEReal_powerLaw`.

4. **`(e34)` algebraic specialization and omitted PDM shift (`GodelPDM1.tex:489-494`)**:
   - `(e34)` replaces `|\tilde{\mathcal{L}}| = \sqrt{\mathcal{L}^2 + \upsilon^2/16}` by `|\mathcal{L}|` (omitting `\upsilon`) and rewrites `|\tilde{\omega}| = \sqrt{(\Omega E)^2 + \kappa^2}` as `|\Omega E|\sqrt{1 + \kappa^2/(\Omega^2 E^2)}` (which evaluates to `0` at `\Omega E = 0` rather than `|\kappa|`).
   - Counterexamples: `Papers.arxiv_2211_00932.kgLinConfSpectrumLitRHS_ne_rep_upsilon_witness` and `Papers.arxiv_2211_00932.kgLinConfSpectrumLitRHS_ne_rep_omega_zero_witness` (`HeunConfinement.lean`); repaired algebraic equivalence with `(e33)` in `kgLinConfE33_iff_spectrumRep` (and agreement when `\Omega E ≠ 0, \upsilon = 0` in `kgLinConfSpectrumRepRHS_eq_lit_of_omega_ne_zero`).

5. **`(Ae3)`–`(Ae5)` typographical factor placement in the `F` and `G` differential equations (`GodelPDM1.tex:535-545`)**:
   - Substituting `(Ae2)` into `(Ae1)` yields the `(r + \tilde{A})` factor on the zero-order term of the `F` equation (omitted in literal `(Ae4)`, `GodelPDM1.tex:540`) and no `(r + \tilde{A})` factor on `\partial_r^2` in the `G` equation (present in literal `(Ae5)`, `GodelPDM1.tex:544`), whereas `(Ae6)`–`(Ae7)` (`GodelPDM1.tex:548-553`) correspond to the repaired equations.
   - Exact-solution counterexamples: `Papers.arxiv_2211_00932.kgAppOpFLiteral_ne_repaired_on_exact_sol` and `Papers.arxiv_2211_00932.kgAppOpGLiteral_ne_repaired_on_exact_sol` (`AppendixKummer.lean`); repaired exact reduction in `kgAppRadialODE_kgAppAnsatz`, `kgAppOpFRepaired_comp_eta`, and `kgAppOpGRepaired_comp_eta`.

6. **`(e39)`, `(e40)`, and `(e41)` extraneous factor `|\tilde{\omega}|` and omitted `A_1` at `n = 0` (`GodelPDM1.tex:653-672`)**:
   - `(e39)` and `(e40)` write `2|\tilde{\omega}|[j - 1 - n] A_{j-1}` and `2|\tilde{\omega}| A_{n-1}` instead of `2[j - 1 - n] A_{j-1}` and `2 A_{n-1}` when rewriting `(e36)` at `\tilde{\lambda} = 2|\tilde{\omega}| n`, and literal `(e41)` (`A_0 (1 + 2|\tilde{\mathcal{L}}|) = 2|\tilde{\omega}| A_{-1}`) drops `A_1` on the LHS while retaining `|\tilde{\omega}|` on the RHS compared with `(e40)` at `n = 0`.
   - Counterexamples: `Papers.arxiv_2211_00932.kgHeunRecurrenceE39Lit_ne_e36_witness`, `Papers.arxiv_2211_00932.kgHeunRecurrenceE40Lit_ne_e36_witness`, and `Papers.arxiv_2211_00932.kgHeunRecurrenceE40Rep_zero_ne_e41Lit_witness` (`HeunConfinement.lean`); repaired in `kgHeunRecurrenceE39Rep_iff_e36` and `kgHeunRecurrenceE40Rep_of_e39Rep` (all `n ≥ 0`), while `kgHeunRecurrenceE41_of_e40Rep` and `not_kgHeunRecurrenceE40Rep_zero_linConf` prove that setting `n = 0, A_0 = 1, A_{-1} = 0, A_1 ≠ 0` forces `|\tilde{\mathcal{L}}| = -1/2`, contradicting `0 ≤ |\tilde{\mathcal{L}}|`.

## Module Map

All declarations reside in `namespace Papers.arxiv_2211_00932` and are re-exported by `Papers/arxiv_2211_00932.lean`:

- [`SpacetimeMetric.lean`](Papers/arxiv_2211_00932/SpacetimeMetric.lean) — Section 1 (`e1`–`e4`, `e1.1`–`e1.3`): Gödel-type metric, Som-Raychaudhuri `μ̃ → 0` limit, covariant/contravariant metric tensors with space-like screw dislocation `δ`, determinant `det(g) = -α² r²`, smooth Lorentzian metric realization `srDislocationMetric` of signature `(3, 1)` on `{(t, r, φ, z) | 0 < r}`, chart volume density, 1D/3D PDM momentum operators (`pdmMomentumOp`, `pdmMomentumOp3D`), and local `ContDiffAt` PDM kinetic operator factorization.
- [`KleinGordonOperators.lean`](Papers/arxiv_2211_00932/KleinGordonOperators.lean) — Section 2 (`e5`–`e8`, `e10`–`e13`): coordinate partial derivatives, gauge/PDM/spectral parameter definitions, covariant 4D Klein-Gordon operators `kgOperatorE5`, `kgOperatorE6`, `kgOperatorE8Literal`, `kgOperatorE8Repaired`, and proof of `kgOperatorE5_eq_kgOperatorE6`.
- [`DalembertianBridge.lean`](Papers/arxiv_2211_00932/DalembertianBridge.lean) — Section 2 geometric bridge and formalization notes: exact identification of `(srDislocationMetric hα Ω δ).dalembertian` with the uncoupled divergence formula `(e5)` (`srDislocationMetric_dalembertian_eq_coord`, `kgOperatorE5_uncoupled_eq_dalembertian`), plus counterexamples separating `(e6)+(e7)` and literal `(e8)` from `kgOperatorE8Repaired`.
- [`KleinGordonSeparation.lean`](Papers/arxiv_2211_00932/KleinGordonSeparation.lean) — Section 2 (`e9`, `e11`–`e13`): cylindrical mode ansatz `kgSeparatedAnsatz` and exact 4D-to-1D radial ODE equivalence (`kgOperatorE8Repaired_separatedAnsatz_eq_zero_iff`).
- [`OscillatorSpectra.lean`](Papers/arxiv_2211_00932/OscillatorSpectra.lean) — Sections 2.1, 3.1, 3.2 (`e14`–`e28.1`): constant-mass, power-law PDM, and non-rotating exponential PDM Laguerre Sturm–Liouville eigenfunctions, `L²((0, ∞))` orthonormality, and 4D separated `kgOperatorE8Repaired` solutions, exact `(e15.2)` ↔ `(e15.4)`/`(e15.5)` equivalence, energy branches, vorticity-energy and charge-energy correlations, spacetime associated degeneracies (STAD) collapse onto `ℒ = 0` and PDM degeneracy lifting, plus the local rotational-term repair for `(e18)`.
- [`HeunConfinement.lean`](Papers/arxiv_2211_00932/HeunConfinement.lean) — Section 4 (`e29`–`e34`) and Appendix 6.2 (`e35`–`e41`): linear-confinement radial ODE, `ODE.IsBiconfluentHeunODESolOn` bridge and concrete `SpecialFunctions.biconfluentHeun` solution `kgHeunSolutionE31` (`e31`–`e32`), Section 4 `(e34)` vorticity-energy correlations, exact `L²((0, ∞))` shifted-oscillator ground state at `|ℒ̃| = 1/2` (`Ae11`–`Ae12`), three-term recurrence residual identity and bidirectional polynomial truncation equivalence, explicit `L²` `n = 1` solution, local repairs for `(e34)` and `(e39)`–`(e41)`, `(e40)`/`(e41)` `n = 0` contradiction, `κ = 0` recovery, standing-hypothesis non-vacuity witnesses, and standard-Lean-axioms disproofs of `(e38)`/`(e38-1)` at `n = 0`.
- [`AppendixKummer.lean`](Papers/arxiv_2211_00932/AppendixKummer.lean) — Appendix 6.1 (`Ae1`–`Ae15`): exact `Complex.kummerM` confluent hypergeometric solutions of `(Ae1)` and the 4D separated KG equation at `|ℒ̃| = 1/2` (including quantized eigenstates `kgOperatorE8Repaired_kgAppKummerSolE11_quantized`), local typographical repairs for `(Ae3)`–`(Ae5)`, smooth `L²((0, ∞))` eigenfunctions `(Ae11)` with finite nonzero `R(0)` at every `n_r : ℕ` matching `(Ae12)`/`(e33)` (`kgAppQuantizedLambda_eq_e33`), valid `β' = 0` Heun–Kummer relations `(Ae14)`–`(Ae15)` on `SpecialFunctions.biconfluentHeun`, and standard-Lean-axioms refutation of `(Ae13)` at `β' ≠ 0`.

## Verification

Build and check axioms and linters for the formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
```
