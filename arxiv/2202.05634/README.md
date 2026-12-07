# Formalization of `arXiv:2202.05634v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Johannes Bärlin, *Blow-up of solutions to relaxed compressible
Navier-Stokes equations in divergence form* (`arXiv:2202.05634v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Recorded discrepancies between the compiled LaTeX source `main.tex` (`arXiv:2202.05634v1`, 2022-02-11) and mathematically valid statements verified in Lean 4. Every entry below is witnessed by a compiling Lean counterexample on genuine intended-domain objects and accompanied by the corresponding repaired Lean statement.

1. **Entropy flux sign in Eq. `(1.6)` (`main.tex`, lines 122–126)**
   - **Source text**: The spatial flux in `(1.6)` writes `+ \frac{\gamma}{\gamma - 1} \rho u`, which compensates `+ \frac{\gamma}{\gamma - 1} \rho_t` rather than the `- \frac{\gamma}{\gamma - 1} \rho_t` term present in the entropy density `(1.6)`.
   - **Note**: For any `C^1` solution of `(1.3)`–`(1.5)` on an open subset `\Omega \subset (0,\infty) \times \mathbb{R}`, the printed left-hand side of `(1.6)` leaves the residual `\frac{2\gamma}{\gamma - 1}(\rho u)_x` (`System.lean`: `printedEntropyDissipation_eq`). On `\Omega = (0,\infty) \times \mathbb{R}` with `\gamma = 2`, `\tau = 1`, and the smooth explicit solution `\rho(t,x) = (t + 1)^{-1}`, `u(t,x) = x(t + 1)^{-1}`, `S(t,x) = e^{-(t+1)^2/2}\bigl(1 + \int_0^t e^{(s+1)^2/2}\,ds\bigr)` (which satisfies `IsDivFormSol` and `IsNonDivFormSol`), the printed identity evaluates to `1 \neq 0` at `(1, 0)` (`System.lean`: `exists_printedEntropyDissipation_ne_zero`).
   - **Formalized statement**: Replacing `+ \frac{\gamma}{\gamma - 1} \rho u` by `- \frac{\gamma}{\gamma - 1} \rho u` in `entropyFlux` yields exact cancellation (`System.lean`: `entropyDissipation_eq_zero`, `entropyDissipation_eq_zero_of_isDivFormSol`).

2. **Misprinted `(2,2)` entry of `A_1(U)` in Lemma 2.2 proof (`main.tex`, lines 195–199)**
   - **Source text**: In the proof of Lemma 2.2, the un-symmetrized system `A_0(U) U_t + A_1(U) U_x + B U = 0` prints
     `A_0(U) = \operatorname{diag}(1, \rho, \tau\rho)` and
     `A_1(U) = \begin{pmatrix} u & \rho & 0 \\ p'(\rho) & u & -1 \\ 0 & -1 & \tau\rho u \end{pmatrix}`
     with `(2,2)` entry `u` instead of `\rho u` (whereas the momentum row of `A_0(U)` has `\rho` on the diagonal and `(1.4)` reads `\rho u_t + \rho u u_x + p(\rho)_x = S_x`).
   - **Note**: With `u` at `(2,2)`, the momentum row of `A_0(U) U_t + A_1(U) U_x + B U` reads `\rho u_t + p'(\rho)\rho_x + u u_x - S_x`, disagreeing with `\rho u_t + \rho u u_x + p(\rho)_x = S_x` whenever `\rho \neq 1` and `u_x \neq 0` (`FiniteSpeed.lean`: `printedA1_discrepancy`). Note that at the reference state `\overline{U} = (\overline{\rho}, 0, 0)`, `u = 0`, so the linearized transport matrix `A_0(\overline{U})^{-1} A_1(\overline{U})` and wave speed `\sigma` in Lemma 2.2 are unaffected.
   - **Formalized statement**: Replacing `u` by `\rho u` at `(2,2)` repairs the momentum row of the un-symmetrized matrix form `(A_0(U), A_1(U))` for `(1.3)`–`(1.5)`. Left-multiplying row `1` (the mass equation) of the repaired `(A_0, A_1)` by `p'(\rho)/\rho = \gamma \rho^{\gamma-2}` yields the Friedrichs symmetrized matrices `symmetrizedA0`/`symmetrizedA1` in `FiniteSpeed.lean` and `relaxedA0`/`relaxedA1` in `CauchyProblem.lean`.

3. **Discontinuity of the piecewise formula `u_{L,M}` in Lemma 2.3 (`main.tex`, lines 231–248)**
   - **Source text**: Lemma 2.3 defines `u_{L,M}(x)` as `L \cos(\pi(x+M))` on `(-1, 1]` and `\frac{L}{2}\cos(\pi(x+M)) + \frac{L}{2}` on `(M-1, M]`.
   - **Note**: For every `L > 0` and `M > 2`, the printed function (`InitialVelocity.lean`: `printedBlowUpVelocity`) is discontinuous at `x = \pm 1`: both the right limit `\lim_{x \to -1^+} u_{L,M}(x)` and the value `u_{L,M}(1)` equal `-L\cos(\pi M)`, so `-L\cos(\pi M)` cannot match both the left value `-L` at `x = -1` and the right limit `+L` at `x = 1` for any `M \in \mathbb{R}`. In addition, on `(M-1, M]` the right limit at `M - 1` is `\frac{L}{2}(1 - \cos(2\pi M))` and the value at `M` is `\frac{L}{2}(1 + \cos(2\pi M))`, which match `L` and `0` only when `\cos(2\pi M) = -1` (i.e., `M \in \mathbb{Z} + \frac{1}{2}`) and fail for all other `M`, including integers such as `M = 3`. Hence the printed formula lies in neither `C^1(\mathbb{R})` nor `H^2(\mathbb{R})` (`InitialVelocity.lean`: `printedBlowUpVelocity_not_continuous`, `printedBlowUpVelocity_not_contDiff_one`, `printedBlowUpVelocity_not_mem_h2`).
   - **Formalized statement**: Setting `u_{L,M}(x) = L \sin(\pi x / 2)` on `(-1, 1]` and `\frac{L}{2}\cos(\pi(x - M + 1)) + \frac{L}{2}` on `(M-1, M]` (`blowUpVelocity` in `InitialVelocity.lean`, matching Hu–Racke 2014) makes `u_{L,M} \in H^2(\mathbb{R}) \cap C^1(\mathbb{R})` with `u_{L,M}(-x) = -u_{L,M}(x)`, `\|u_{L,M}\|_{L^2}^2 \le 2 L^2 M`, and `(L/2)(\inf \rho_0) M^2 < \int x \rho_0 u_{L,M}` (`InitialVelocity.lean`: `contDiff_one_blowUpVelocity`, `blowUpVelocity_mem_h2`, `integral_blowUpVelocity_sq_le`, `integral_mul_rho0_blowUpVelocity_gt`).

4. **Regularity hypothesis in Theorem 2.4 vs. Lemma 2.1 (`main.tex`, line 251 vs. line 159)**
   - **Source text**: Theorem 2.4 assumes `(\rho_0, S_0) \in C^1(\mathbb{R})` (together with `\rho_0 > 0`, compact support of `(\rho_0 - 1, S_0)` in `(-R, R)`, and nonnegative excess mass) and then invokes Lemma 2.1 to obtain an `H^2(\mathbb{R})` maximal solution.
   - **Note**: Compactly supported `C^1(\mathbb{R})` data need not belong to `H^2(\mathbb{R})`. Explicitly, `\rho_0(x) = 1 + \eta(x)|x|^{5/4}` (where `\eta \in C_c^\infty((-2,2))` is a smooth bump equal to `1` on `[-1,1]`) satisfies `\rho_0 \in C^1(\mathbb{R})`, `\rho_0 > 0`, `\operatorname{supp}(\rho_0 - 1) \subset (-3,3)`, and `\int (\rho_0 - 1) \ge 0`, yet `\rho_0 - 1 \notin H^2(\mathbb{R})` because `H^2(\mathbb{R})` functions have `H^1(\mathbb{R}) \hookrightarrow C^{0,1/2}(\mathbb{R})` derivatives while `(\rho_0 - 1)'(x) = \frac{5}{4}\operatorname{sgn}(x)|x|^{1/4}` near `0` is only `C^{0,1/4}` (`BlowUp.lean`: `exists_contDiff_one_not_memH2`).
   - **Formalized statement**: Assuming `(\rho_0 - 1, S_0) \in H^2(\mathbb{R})` directly (`MemH2` in `blowUp_maximal_h2_solution`, and `IsH2SolOn` in `blowUp_of_isH2SolOn`) ensures Lemma 2.1 applies; the blow-up argument itself requires only a `C^1_b` classical solution (`blowUp_of_isC1BoundedSolOn`).

5. **Pointwise vs. time-integrated `L^2` stress bound in Eq. `(2.19)` (`main.tex`, lines 348–352)**
   - **Source text**: Eq. `(2.19)` writes
     `\int_\mathbb{R} S^2(t,x)\,dx \le H_0 + \frac{\max \rho_0}{2}\|u_{L,M}\|_{L^2}^2`,
     omitting the time integral `\int_0^t \cdots \,ds` produced by integrating the dissipation term `S^2` in `(1.6)`.
   - **Note**: For `\gamma = 2, \tau = 1, R = 3, \tilde{\sigma} = \sqrt{3}, L = 60, M = 4000`, `\rho_0 \equiv 1`, and `S_0 = 4000\,\eta`, every hypothesis of Theorem 2.4 holds and Lemma 2.1 produces a finite-time maximal `H^2(\mathbb{R})` solution with `u(0) = u_{L,M}`, yet already at `t = 0` one has `H_0 = \frac{1}{2}\|S_0\|_{L^2}^2` while `\frac{1}{2}\|u_{L,M}\|_{L^2}^2 \le L^2 M = 1.44 \times 10^7 < 1.6 \times 10^7 \le \frac{1}{2}\|S_0\|_{L^2}^2`, so `H_0 + \frac{\max \rho_0}{2}\|u_{L,M}\|_{L^2}^2 < \int_\mathbb{R} S^2(0,x)\,dx` (`BlowUp.lean`: `exists_printed_S2_bound_failure`).
   - **Formalized statement**: Integrating the repaired entropy dissipation equality `(1.6)` over `[0, t] \times \mathbb{R}` gives `\int_0^t \int_\mathbb{R} S^2(s,x)\,dx\,ds \le H_0 + \frac{\max \rho_0}{2}\|u_{L,M}\|_{L^2}^2` (`BlowUpEstimate.lean`: `integral_S_sq_time_le`), which is precisely what is needed after integrating `(2.18)` in `riccati_integrated_bound`.

## Source & Attribution

- **Title**: *Blow-up of solutions to relaxed compressible Navier-Stokes equations in divergence form*
- **Author(s)**: Johannes Bärlin
- **Copyright**: Copyright © 2022 Johannes Bärlin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.05634 (`arXiv:2202.05634v1`, 2022-02-11); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, identities, and theorems of `main.tex` (`arXiv:2202.05634v1`), formalized unconditionally under standard Lean axioms using:

- `TauCeti.W1p` (`H¹(ℝ)`), `TauCeti.Wkp` (`H²(ℝ)`), and `BesselPotentialSpace` as canonical Sobolev carriers;
- `PaperLib.Analysis.Sobolev.RealLineH2` for 1D `H²(ℝ)` / `H¹(ℝ)` embedding and derivative maps;
- `PaperLib.Analysis.PseudodifferentialHyperbolic.SymmetricHyperbolic` and `PaperLib.Analysis.PseudodifferentialHyperbolic.KatoMajdaMaximal` (`TauCeti.katoMajda_quasilinear_symmetricHyperbolic`) for quasilinear symmetric hyperbolic local well-posedness and continuation criteria.

Five source printing and statement discrepancies found during formalization—a sign discrepancy in the entropy flux `(1.6)`, a missing factor `\rho` in `A_1(U)`, discontinuities in the printed `u_{L,M}` formula in Lemma 2.3, the `C^1(\mathbb{R})` vs. `H^2(\mathbb{R})` regularity mismatch between Theorem 2.4 and Lemma 2.1, and the pointwise-in-time vs. time-integrated `L²` stress bound in `(2.19)`—are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Map

| Source section / result | Source file (`main.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |:--- |
| Section 1: Eqs. `(1.1)`–`(1.9)` | Lines 94–146 | [`System.lean`](Papers/arxiv_2202_05634/System.lean) | `pressure`, `IsDivFormSol`, `IsNonDivFormSol`, `isDivFormSol_iff_isNonDivFormSol`, `pressure_advection_identity`, `kinetic_energy_identity`, `stress_dissipation_identity`, `entropyDensity`, `entropyFlux`, `entropyDissipation_eq_zero`, `exists_printedEntropyDissipation_ne_zero` |
| Section 2: Lemma 2.1 | Lines 157–174 | [`SobolevBridge.lean`](Papers/arxiv_2202_05634/SobolevBridge.lean), [`CauchyProblem.lean`](Papers/arxiv_2202_05634/CauchyProblem.lean) | `MemH2`, `MemC0H2`, `MemC1H1`, `IsH2SolOn`, `IsH2SolOn.isC1BoundedSolOn`, `relaxedA0`, `relaxedA1`, `relaxedF`, `isSmoothQuasilinearSymmetricHyperbolic_relaxed`, `cauchy_maximal_h2_solution` |
| Section 2: Lemma 2.2 | Lines 175–216 | [`FiniteSpeed.lean`](Papers/arxiv_2202_05634/FiniteSpeed.lean) | `charSpeed`, `linearizedMatrix`, `linearizedMatrix_eigenvalue_iff`, `symmetrizedA0`, `symmetrizedA1`, `IsC1BoundedSolOn`, `finite_speed_of_propagation`, `printedA1_discrepancy` |
| Section 2: Lemma 2.3 | Lines 230–248 | [`InitialVelocity.lean`](Papers/arxiv_2202_05634/InitialVelocity.lean) | `blowUpVelocity`, `contDiff_one_blowUpVelocity`, `blowUpVelocity_mem_h2`, `integral_blowUpVelocity_sq_le`, `integral_mul_rho0_blowUpVelocity_gt`, `printedBlowUpVelocity_not_continuous` |
| Section 2: Theorem 2.4 (estimates) | Lines 267–374 | [`BlowUpEstimate.lean`](Papers/arxiv_2202_05634/BlowUpEstimate.lean) | `totalExcessMass`, `weightedMomentum`, `initialRelativeEntropy`, `totalEntropy`, `totalExcessMass_eq_zero`, `integral_pressure_sub_one_nonneg`, `hasDerivAt_weightedMomentum`, `deriv_weightedMomentum_ge`, `weightedMomentum_sq_le`, `integral_S_sq_time_le`, `riccati_integrated_bound` |
| Section 2: Theorem 2.4 (main blow-up) | Lines 250–407 | [`BlowUp.lean`](Papers/arxiv_2202_05634/BlowUp.lean) | `blowUp_of_isC1BoundedSolOn`, `blowUp_of_isH2SolOn`, `blowUp_maximal_h2_solution`, `exists_blowUp_initialData_witness`, `exists_contDiff_one_not_memH2`, `exists_printed_S2_bound_failure` |
