# Modified AKNS Model, Riccati-Type Pseudo-Potential Approach, and Infinite Towers of Quasi-Conservation Laws

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **H. Blas, M. Cerna Maguiña, and L. F. dos Santos**, *Modified AKNS model, Riccati-type pseudo-potential approach and infinite towers of quasi-conservation laws*, `arXiv:2203.14745v2` (`Int. J. Mod. Phys. B36 (2022) 2250070`, DOI: `10.1142/S0217979222500709`).

## Source & Attribution

- **Title**: *Modified AKNS model, Riccati-type pseudo-potential approach and infinite towers of quasi-conservation laws*
- **Author(s)**: H. Blas, M. Cerna Maguiña, L. F. dos Santos
- **Copyright**: Copyright © 2022 H. Blas, M. Cerna Maguiña, L. F. dos Santos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.14745 (`arXiv:2203.14745v2`); DOI: https://doi.org/10.1142/S0217979222500709; Int. J. Mod. Phys. B36 (2022) 2250070
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, identities, infinite recursive towers, explicit expansion coefficients, integral flux-balance laws, linear Lax connections, non-local conservation hierarchies, and symmetry reductions across **Sections 2–4** and **Appendices A–C** of `arXiv:2203.14745v2` are formalized inside `namespace Papers.arxiv_2203_14745` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or unproved hypotheses.

- **Carriers**: Complex spacetime fields `ℝ × ℝ → ℂ` with classical Fréchet / directional partial derivatives (`partialX`, `partialT`), `ContDiff ℝ (⊤ : ℕ∞)` smoothness, `TauCeti.PDE.IsClassicalConservationSolution` conservation-law interoperability, `PowerSeries ℂ` generating series for the infinite `ζ⁻¹` hierarchies, `Matrix (Fin 2) (Fin 2) ℂ` Lax and gauge matrices, and both `intervalIntegral` and improper `MeasureTheory.integral` (`∫_{-∞}^∞ dx`, `∫ dt ∫ dx`) spatial and spacetime integrals.
- **Statement Discrepancies**: Minor sign, prefactor, missing-term, and spatial-gradient non-degeneracy discrepancies in `arXiv:2203.14745v2` are documented in [Formalization Notes](#formalization-notes), accompanied by sharp repaired theorems and smooth nowhere-vanishing counterexample solutions in `ErrataRiccati.lean` and `ErrataDualLinear.lean`.

## Section-to-Module Mapping

| Source Section (`arXiv:2203.14745v2`) | Lean Module | Mathematical Contents |
| :--- | :--- | :--- |
| Core PDE & symmetry definitions (`sec:riccati`, `sec:dual1`) | `Papers/arxiv_2203_14745/Defs.lean` | `partialX`, `partialT`, Schwarz commutativity, `TauCeti.PDE.IsClassicalConservationSolution` bridge, `IsMaknsSolution`, `IsMnlsSolution`, `IsRiccatiSystem`, `IsAuxiliaryRS`, `IsDualRiccatiSystem`, `shiftedParity`, `IsParityConjugatePair`, plane-wave non-vacuity. |
| Section 2 (`sec:riccati`: `ricc1`–`chi0`) | `Papers/arxiv_2203_14745/RiccatiMakns.lean` | Riccati compatibility `[∂ₜ, ∂ₓ] u = 0`, derivation of the MAKNS system from two Riccati branches, spectral parameter time-invariance `∂ₜ ζ = 0`, standard AKNS limit (`X = 0`), MNLS reduction (general `η : ℝ`, `c : ℂ` covering focusing and defocusing signs), parity oddness of `X`, local quasi-conservation law (`qcons`), and auxiliary ODE (`chi0`). |
| Section 2 & Appendices A–B (`expan`, `anocons`, `fsca1`, `ap:chi`) | `Papers/arxiv_2203_14745/RiccatiTower.lean` | Recursive spatial Riccati coefficients `uSeq` (with even/odd split `uSeq_even_odd`), division-free `tauSeq` and `chiSeq`, `C^∞` regularity, and formal `PowerSeries ℂ` proof of the infinite quasi-conservation tower `anocons` for all `n : ℕ`. |
| Appendices A & B (`fsca1`, `ap:chi`) | `Papers/arxiv_2203_14745/ExpansionCoefficients.lean` | Explicit closed-form field expansions `uSeq_one_eq`–`uSeq_six_eq` (`u_1, …, u_6`) and `chiSeq_one_eq`–`chiSeq_five_eq` (`χ_1, …, χ_5`). |
| Section 2 (`n = 0..5` charges & flux balance) | `Papers/arxiv_2203_14745/RiccatiCharges.lean` | Exact conservation laws for normalization (`n = 1`), momentum (`n = 2`), and energy (`n = 3`); repaired local decompositions of `χ_2`, `χ_3`, `χ_4`; anomalous charges `Q^{(4)}_a` (`n = 4`) and `Q^{(5)}_a` (`n = 5`) with `ℳ` identity and AKNS limit; interval-integral flux-balance laws; vanishing symmetric spacetime integrals `∫ dt ∫ dx = 0` for parity-odd anomalies. |
| Section 2 (`n = 1..5` improper integrals & asymptotic conservation) | `Papers/arxiv_2203_14745/RiccatiImproperCharges.lean` | Improper spatial conservation laws `∫_{-∞}^∞ dx` and Leibniz time derivatives `dQ/dt` for `N, P, H_MNLS, Q^{(4)}_a, Q^{(5)}_a` under spatial integrability and asymptotic flux limits; triviality `Q^{(4)} = 0`; surface-term reduction `-8 ∫_{-∞}^∞ χ_3 dx`; vanishing improper spacetime integrals `∫_{-∞}^∞ dt ∫_{-∞}^∞ dx = 0` (`χ_3`, `β_1`); asymptotic conservation `Q(+∞) = Q(-∞)`; decaying soliton and odd Gaussian witnesses. |
| Section 3 & Appendix C (`sec:dual1`, `app:uchid`) | `Papers/arxiv_2203_14745/DualRiccati.lean` | Rewritten system `IsChiRiccatiSystem`, shifted-parity conjugacy with `IsDualRiccatiSystem`, dual compatibility and isospectrality, `dualRiccati_qua2d` and `riccati_quasidual`, dual sequences `dualUSeq`/`dualChiSeq`, infinite towers `dual_anocons` and `quasidual_anocons`, all-order parity relations (`ubun`, `chibchin`), and Appendix C closed forms (`ū_1..ū_6`, `χ̄_1..χ̄_5`). |
| Section 3 (`nor1`–`kindual`) | `Papers/arxiv_2203_14745/DualAnomalousTowers.lean` | Novel `(ū u)^k` quasi-conservation tower (`riccati_nor1` for all `k ≥ 1`), parity oddness of `𝒜` and `𝒜^{(k)}`, `k = 1` specializations at `n = 2, 3, 4` (`makns_n4dd` with `𝒜_0 + 𝒜_X` split), repaired `k = 2` specializations at `n = 4, 5`, kinetic tower `riccati_kindual` + `makns_kindual_n2`, and `n = 2` momentum law for `i(ū ∂ₓ u - u ∂ₓ ū)`. |
| Section 4 (`linear`) | `Papers/arxiv_2203_14745/LinearSystem.lean` | Cole–Hopf transformation (`tr12`–`sxx`), `IsLinearConnection`, gauge transformations and repaired `Ω = ∂ₓ Λ` Riccati ODE, rational-integral connections `(linAx, linAt)` and `(linTildeAx, linTildeAt)` with FTC derivatives, polynomial zero-curvature equivalences (`pol1`–`dakns2`), and `2×2` diagonal Lax (`maknsMatrixM`, `maknsMatrixN`) and gauge (`maknsGaugeMatrix`) matrices. |
| Subsection 4.1 (`sec:nonlocal`) | `Papers/arxiv_2203_14745/NonlocalCharges.lean` | Brézin inductive non-local current hierarchies (`IsBrezinTower`, `IsBrezinStepTower`, `lin_sectors_brezin_conservation`), polynomial witnesses on flat connections, the six local/non-local AKNS reductions (`mnls44`–`xtrmnls`), and joint plane-wave non-vacuity. |
| Section 2 discrepancy counterexamples | `Papers/arxiv_2203_14745/ErrataRiccati.lean` | Smooth, nowhere-vanishing multi-wave solutions of `IsMaknsSolution` witnessing the six Section 2 statement discrepancies (`potder`, `chixt`, `chi3x`, `charge4a`, `chi4x`, `anomaly11`). |
| Sections 3–4 discrepancy counterexamples | `Papers/arxiv_2203_14745/ErrataDualLinear.lean` | Smooth, nowhere-vanishing bright 1-soliton and multi-wave solutions witnessing the six Section 3–4 statement discrepancies (`and1`, `nor1` at `k = 2, n = 4, 5`, `AA2`/`b_2`/`pol11`–`pol31`, `dakns21`/`dakns2`, and `Ω`/`nlcl`). |

## Formalization Notes

This document records twelve minor sign, prefactor, missing-term, and non-degeneracy discrepancies encountered while formalizing the compiled LaTeX source `main.tex` of **H. Blas, M. Cerna Maguiña, and L. F. dos Santos**, *Modified AKNS model, Riccati-type pseudo-potential approach and infinite towers of quasi-conservation laws*, `arXiv:2203.14745v2`.

Every item below cites the exact compiled location in `arXiv:2203.14745v2`, states the algebraic origin of the discrepancy, points to the repaired theorem proved under standard Lean axioms, and cites a compiling counterexample theorem in `Papers/arxiv_2203_14745/ErrataRiccati.lean` or `Papers/arxiv_2203_14745/ErrataDualLinear.lean` evaluated on globally smooth (`ContDiff ℝ (⊤ : ℕ∞)`), nowhere-vanishing solutions satisfying all standing parity and reduction assumptions of the paper.

---

### 1. Reduced Standard NLS Potential Sign (`potder`, Section 2, `main.tex:486–497`)

- **Source statement (`arXiv:2203.14745v2`, `nlspsi`–`potder`, `main.tex:486–497`)**: Under the field identification `q = i (-η)^{1/2} ψ`, `q̄ = -i (-η)^{1/2} ψ̄` (`nlspsi`, `main.tex:487`) and the integrable AKNS potential `V_NLS(q̄ q) = -(q̄ q)²`, `V_NLS^{(1)}(q̄ q) = -2 q̄ q` (`nlspot`, `main.tex:469`), equation (`potder`, `main.tex:496`) writes `V(I) = -η I²`, `V^{(1)}(I) = -2 η I`, `V^{(2)}(I) = -2 η` (`I = ψ̄ ψ`) inside `i ∂ₜ ψ + ∂ₓ² ψ - V^{(1)}(|ψ|²) ψ = 0` (`nlsd`, `main.tex:492`).
- **Discrepancy**: With `c² = -η` (`η ∈ ℝ`, `c ∈ ℂ`, `c ≠ 0` covering both focusing `η < 0` and defocusing `η > 0` regimes), the identification (`nlspsi`) gives `q̄ q = (-i c ψ̄)(i c ψ) = c² |ψ|² = -η |ψ|²`, so `V_NLS^{(1)}(q̄ q) = -2 (-η |ψ|²) = +2 η |ψ|²` rather than `-2 η |ψ|²`. Substituting into (`mnls11`) yields `i ∂ₜ ψ + ∂ₓ² ψ - (2 η |ψ|²) ψ = 0`, corresponding to `V_MNLS(I) = +η I²`, `V_MNLS^{(1)}(I) = +2 η I`, and `V_MNLS^{(2)}(I) = +2 η`.
- **Repaired statements**: `Papers.arxiv_2203_14745.isMnlsSolution_of_isMaknsSolution`, `Papers.arxiv_2203_14745.isMnlsSolution_aknsPotential_repaired`, `Papers.arxiv_2203_14745.isMnlsSolution_of_isMaknsSolution_nonzero`, and `Papers.arxiv_2203_14745.isMaknsSolution_of_isMnlsSolution` (`RiccatiMakns.lean`).
- **Smooth counterexample**: `Papers.arxiv_2203_14745.erratum_potder_sign_counterexample` (`ErrataRiccati.lean`), using `ψ(x, t) = -i exp(i(x + t))` at `η = -1`, `c = 1`.

---

### 2. Local Divergence Representation of `χ_2` (`chixt`, Section 2, `main.tex:596–597`)

- **Source statement (`arXiv:2203.14745v2`, `chixt`, `main.tex:596–597`)**: Rewrites the third-order anomaly coefficient `χ_2 = -(i/4)(2 q̄ ∂ₓ q X + q̄ q ∂ₓ X)` (`ap:chi`, `main.tex:1175`) as `-(1/8) ∂ₜ V - (1/8) ∂ₜ(q̄ q)² - (i/4) ∂ₓ[X q̄ q - X (q ∂ₓ q̄ - q̄ ∂ₓ q)]`.
- **Discrepancy**: Using the MAKNS equations (`mnls11`–`mnls22`), `-(1/8) ∂ₜ(V(q̄ q) + (q̄ q)²) = -(i/4)[((1/2) V'(q̄ q) + q̄ q) ∂ₓ(q̄ ∂ₓ q - q ∂ₓ q̄)]`. Because `X = -∂ₓ((1/2) V'(q̄ q) + q̄ q)`, integrating by parts against `(q̄ ∂ₓ q - q ∂ₓ q̄)` multiplies `(q̄ ∂ₓ q - q ∂ₓ q̄)` inside `∂ₓ[...]` by `(1/2) V'(q̄ q) + q̄ q` rather than `X`:
  `χ_2 = -(1/8) ∂ₜ(V(q̄ q) + (q̄ q)²) + (i/4) ∂ₓ[((1/2) V'(q̄ q) + q̄ q)(q̄ ∂ₓ q - q ∂ₓ q̄) - X q̄ q]`.
  This repaired local divergence still integrates to zero under suitable boundary conditions and yields the exact Hamiltonian conservation law (`energy`, `main.tex:602`).
- **Repaired statements**: `Papers.arxiv_2203_14745.chiSeq_two_eq_xt` and `Papers.arxiv_2203_14745.makns_energy_conservation` (`RiccatiCharges.lean`).
- **Smooth counterexample**: `Papers.arxiv_2203_14745.erratum_chixt_counterexample` (`ErrataRiccati.lean`), evaluated on the smooth nowhere-vanishing two-wave solution `(twoWaveQ, twoWaveQb)` for `V(ρ) = ρ` at `(π/2, 0)`.

---

### 3. Spatial Potential `χ_x^{(3)}` in the Fourth-Order Decomposition (`chi3x`, Section 2, `main.tex:619–624`)

- **Source statement (`arXiv:2203.14745v2`, `chi3xt`–`chi3x`, `main.tex:616–624`)**: Expresses `χ_3` (`chis`, `main.tex:1177`) as `∂ₓ χ_x^{(3)} + ∂ₜ χ_t^{(3)}` with `χ_x^{(3)}` defined in (`chi3x`, `main.tex:620–622`).
- **Discrepancy**: Expanding `∂ₓ χ_x^{(3)} + ∂ₜ χ_t^{(3)}` along `IsMaknsSolution` reveals two adjustments needed in `χ_x^{(3)}`: (a) the term `(3/32) i q̄ ∂ₜ(q²)` on `main.tex:621` has degree 3 rather than 4 in `(q, q̄)` and requires an additional factor of `q̄`, namely `(3/32) i q̄² ∂ₜ(q²)`; and (b) eliminating fourth spatial derivatives via `∂ₜ χ_t^{(3)}` leaves the symmetric second-derivative term `+(1/16) ∂ₓ² q ∂ₓ² q̄` inside `χ_x^{(3)}`. With both terms included (`chi3x`), `χ_3 = ∂ₓ χ_x^{(3)} + ∂ₜ χ_t^{(3)}` holds identically.
- **Repaired statement**: `Papers.arxiv_2203_14745.chiSeq_three_eq_xt` (`RiccatiCharges.lean`).
- **Smooth counterexample**: `Papers.arxiv_2203_14745.erratum_chi3xt_counterexample` (`ErrataRiccati.lean`), evaluated on `(twoWaveQ, twoWaveQb)` at `(π/2, 0)`.

---

### 4. Normalization Prefactor of `Q_a^{(4)}` Relative to `-8 ∫ dx χ_3` (`charge4a` & `qa44`–`qa441`, Section 2, `main.tex:630–637`)

- **Source statement (`arXiv:2203.14745v2`, `charge4a` & `qa44`–`qa441`, `main.tex:630–637`)**: Defines `Q_a^{(4)} = (i/2) ∫ dx [3 q̄ q (q̄ ∂ₓ q - q ∂ₓ q̄) + q̄ ∂ₓ³ q - q ∂ₓ³ q̄]` and states `(d/dt) Q_a^{(4)} = -8 ∫ dx χ_3`.
- **Discrepancy**: Differentiating the integrand with prefactor `i/2` along `IsMaknsSolution` yields `-16 χ_3` up to a total spatial derivative, twice `-8 χ_3`. Defining the density with prefactor `i/4` (`q4aDensity`) matches `(d/dt) Q_a^{(4)} = -8 ∫ dx χ_3` (`qa441`–`qa442`).
- **Repaired statements**: `Papers.arxiv_2203_14745.makns_charge4a` and `Papers.arxiv_2203_14745.makns_charge4a_flux_balance` (`RiccatiCharges.lean`), plus `Papers.arxiv_2203_14745.makns_charge4a_improper_integral` and `Papers.arxiv_2203_14745.makns_charge4a_hasDerivAt` (`RiccatiImproperCharges.lean`).
- **Smooth counterexample**: `Papers.arxiv_2203_14745.erratum_charge4a_prefactor_counterexample` (`ErrataRiccati.lean`), using a `2π`-periodic smooth nowhere-vanishing three-wave solution `(threeWaveQ, threeWaveQb)` on `[0, 2π]` at `t = π/4` where boundary fluxes cancel identically and `∫₀^{2π} χ_3 dx = -18 π ≠ 0`.

---

### 5. Cubic-Density Term in `χ_x^{(4)}` (`chi4x`, Section 2, `main.tex:655–659`)

- **Source statement (`arXiv:2203.14745v2`, `chi4xt`–`chi4x`, `main.tex:655–659`)**: Decomposes `χ_4 = ∂ₓ χ_x^{(4)} + (1/16) ∂ₜ Z(q̄ q) + β_1` (`chi4xt`) with `χ_x^{(4)}` given in (`chi4x`, `main.tex:658–659`).
- **Discrepancy**: Differentiating the printed `(16/i) χ_x^{(4)}` with respect to `x` and adding `(1/16) ∂ₜ Z(q̄ q) + β_1` leaves a residual `(5 i / 16) ∂ₓ[(q̄ q)² X]` relative to `χ_4` (`ap:chi`, `main.tex:1179`). Including `-5 (q̄ q)² (1 + (1/2) V^{(2)}(q̄ q)) ∂ₓ(q̄ q)` (equivalently `+5 (q̄ q)² X`) inside `(16/i) χ_x^{(4)}` (`chi4x`) restores exact equality in (`chi4xt`) and preserves the fifth-order quasi-conservation law (`charge5a`–`charge5a1`).
- **Repaired statements**: `Papers.arxiv_2203_14745.chiSeq_four_eq_xt` and `Papers.arxiv_2203_14745.makns_charge5a` (`RiccatiCharges.lean`).
- **Smooth counterexample**: `Papers.arxiv_2203_14745.erratum_chi4xt_counterexample` (`ErrataRiccati.lean`), evaluated on `(twoWaveQ, twoWaveQb)` at `(π/2, 0)`.

---

### 6. Imaginary Factor `i` in `β_1` via `ℳ` (`anomaly11`, Section 2, `main.tex:674–675`)

- **Source statement (`arXiv:2203.14745v2`, `anomaly11`, `main.tex:674–675`)**: Rewrites `β_1 = (i/32)(2 q̄ q / V^{(1)} + 1)(q̄ ∂ₓ⁴ q - q ∂ₓ⁴ q̄) V^{(1)}` (`anomaly1`, `main.tex:661`) via `(q̄ ∂ₓ⁴ q - q ∂ₓ⁴ q̄) V^{(1)} = ∂ₓ ℳ - i ∂ₜ(q̄ ∂ₓ⁴ q)` (`id11`, `main.tex:668`) as `(1/32)(2 q̄ q / V^{(1)} + 1)[∂ₓ ℳ - i ∂ₜ(q̄ ∂ₓ⁴ q)]`.
- **Discrepancy**: Direct substitution of (`id11`) into (`anomaly1`) preserves the prefactor `i/32` rather than `1/32`.
- **Repaired statement**: `Papers.arxiv_2203_14745.beta1_eq_anomalyM` (`RiccatiCharges.lean`).
- **Smooth counterexample**: `Papers.arxiv_2203_14745.erratum_anomaly11_prefactor_counterexample` (`ErrataRiccati.lean`), evaluated on `(twoWaveQ, twoWaveQb)` at `(π/2, 0)` where `β_1(π/2, 0) = -165/8 ≠ 0`.

---

### 7. Leading Spectral Sign in the Dual Base Anomaly `𝒜` (`and1`, Section 3, `main.tex:771–772`)

- **Source statement (`arXiv:2203.14745v2`, `nor1`–`and1`, `main.tex:768–772`)**: States `∂ₜ[(1/k)(ū u)^k] - ∂ₓ[i (ū u)^{k-1}(ū ∂ₓ u - u ∂ₓ ū)] = 𝒜^{(k)}` with leading term `+4 ζ ū u [q̄ u + q ū]` in `𝒜` (`and1`, `main.tex:771`).
- **Discrepancy**: From (`ricc1n1`–`ricc2n1`) and (`ricc1d`–`ricc2d`), `∂ₜ(ū u)` contributes `+2 ζ ū u (q̄ u + q ū)` at order `ζ¹`, while `-∂ₓ[i(ū ∂ₓ u - u ∂ₓ ū)]` contributes `-6 ζ ū u (q̄ u + q ū)`, summing to `-4 ζ ū u (q̄ u + q ū)` (`dualAnomalyBase`). Note that `-4 ζ ū u (q̄ u + q ū)` remains odd under shifted parity (`isParityOdd_dualAnomalyBase`).
- **Repaired statements**: `Papers.arxiv_2203_14745.riccati_nor1` and `Papers.arxiv_2203_14745.isParityOdd_dualAnomalyPow` (`DualAnomalousTowers.lean`).
- **Smooth counterexample**: `Papers.arxiv_2203_14745.erratum_and1_zeta_sign_counterexample` (`ErrataDualLinear.lean`), evaluated on the exact bright 1-soliton `(solitonQ, solitonQb)` with rational Riccati pseudo-potentials `(solitonU, solitonUb)` at `(log 2, 0)` and `ζ = 1`.

---

### 8. Order `k = 2, n = 4` Specialization of the `(ū u)^k` Tower (`nor1`, Section 3, `main.tex:788`)

- **Source statement (`arXiv:2203.14745v2`, `main.tex:788`)**: Writes the `k = 2, n = 4` specialization of (`nor1`) as `∂ₜ[(q̄ q)²] - ∂ₓ[i q̄ q (q̄ ∂ₓ q - q ∂ₓ q̄)] = -i q̄ q [(q̄ ∂ₓ q)² - (q ∂ₓ q̄)²]`.
- **Discrepancy**: Expanding (`nor1`) at `k = 2`, order `ζ⁻⁴` (multiplied by `16`) retains the `1/k = 1/2` factor on the time derivative, `∂ₜ[(1/2)(q̄ q)²]`, and produces right-hand side `-i [(q̄ ∂ₓ q)² - (q ∂ₓ q̄)²]` without an extra overall factor of `q̄ q`.
- **Repaired statement**: `Papers.arxiv_2203_14745.makns_nor1_k2_n4` (`DualAnomalousTowers.lean`).
- **Smooth counterexample**: `Papers.arxiv_2203_14745.erratum_nor1_k2_n4_counterexample` (`ErrataDualLinear.lean`).

---

### 9. Order `k = 2, n = 5` Specialization of the `(ū u)^k` Tower (`nor1`, Section 3, `main.tex:795–798`)

- **Source statement (`arXiv:2203.14745v2`, `main.tex:795–798`)**: Writes the `k = 2, n = 5` specialization of (`nor1`) without `1/2` on `∂ₜ[i q̄ q (q̄ ∂ₓ q - q ∂ₓ q̄)]` and with `-((q̄ ∂ₓ q)² - (q ∂ₓ q̄)²)` inside the spatial flux.
- **Discrepancy**: Expanding (`nor1`) at `k = 2`, order `ζ⁻⁵` (multiplied by `32`) retains the `1/2` factor on `∂ₜ[(1/2) i q̄ q (q̄ ∂ₓ q - q ∂ₓ q̄)]` and requires the symmetric sum `-((q̄ ∂ₓ q)² + (q ∂ₓ q̄)²)` inside the spatial flux (so that the spatial flux is parity-even and its `x`-derivative is parity-odd, matching the parity-odd anomaly).
- **Repaired statement**: `Papers.arxiv_2203_14745.makns_nor1_k2_n5` (`DualAnomalousTowers.lean`).
- **Smooth counterexample**: `Papers.arxiv_2203_14745.erratum_nor1_k2_n5_counterexample` (`ErrataDualLinear.lean`).

---

### 10. Rational-Integral Temporal Connections `A_t, Ã_t`, Coefficients `b_2, b̃_2`, and Dual Polynomial `pol11`–`pol31` (Section 4, `main.tex:911–973`)

- **Source statements (`arXiv:2203.14745v2`, `AA2`, `b_2`, `pol1`, `cA2`, `b̃_2`, `pol11`–`pol31`, `main.tex:911–973`)**:
  1. `AA2` (`main.tex:911`) and `cA2` (`main.tex:955`) include pre-integral rational terms `(b_0 + ζ b_1)/(2 i ζ² q̄ - ζ ∂ₓ q̄)` and `(b̄_0 + ζ b̄_1)/(-2 i ζ² q - ζ ∂ₓ q)` ahead of the spatial integral.
  2. `b_2` (`main.tex:918`), `b̃_2` (`main.tex:962`), `pol1` (`main.tex:929`), and `pol11` (`main.tex:968`) write prefactor `8` (`-8` in `b̃_2`, `8 i` in `pol1`/`pol11`).
  3. `pol11`–`pol31` (`main.tex:968–972`) write `V^{(1)} q + i ∂ₜ q - ∂ₓ² q` (instead of `V^{(1)} q - i ∂ₜ q - ∂ₓ² q` as in `main.tex:976`), `q̄` instead of `q` in the middle bracket of `pol21` (`main.tex:970`), and `+2 ∂ₓ(q²) ∂ₓ(...)` instead of `-2 ∂ₓ(q²) ∂ₓ(...)`.
- **Discrepancy**: Computing `∂ₜ A_x` explicitly from (`AA1`) (`linAx`) gives `(ζ / (2 ζ q̄ + i ∂ₓ q̄)²)(b_0 + b_1 ζ + b_2 ζ² + P(ζ))` where `b_2` has prefactor `4` (not `8`) and `P(ζ)` has leading `ζ²` coefficient `4 i q̄² ∂ₓ E_2`; thus `∂ₓ A_t` must equal the integrand `(ζ / (2 ζ q̄ + i ∂ₓ q̄)²)(b_0 + b_1 ζ + b_2 ζ²)` with no extra pre-integral rational term. Analogously, in the `q` sector (`cA1`–`cA2`), `b̃_2` has prefactor `-4`, `Ã_t` omits the pre-integral rational term, and the compatibility numerator is expressed in terms of `E_1 = V^{(1)} q - i ∂ₜ q - ∂ₓ² q` (`linTilde_zeroCurvature_eq_poly`).
- **Repaired statements**: `Papers.arxiv_2203_14745.linAt_zeroCurvature_of_makns`, `Papers.arxiv_2203_14745.linTildeAt_zeroCurvature_of_makns`, `Papers.arxiv_2203_14745.lin_zeroCurvature_eq_poly`, and `Papers.arxiv_2203_14745.linTilde_zeroCurvature_eq_poly` (`LinearSystem.lean`).
- **Smooth counterexample**: `Papers.arxiv_2203_14745.erratum_linAt_and_b2_and_pol_counterexample` (`ErrataDualLinear.lean`).

---

### 11. Spatial-Gradient Non-Degeneracy in `dakns21` and `dakns2` (Section 4, `main.tex:941–943, 980–982`)

- **Source statements (`arXiv:2203.14745v2`, `dakns21` & `dakns2`, `main.tex:942, 981`)**: Substitute `∂ₓ E_2 = 0` into (`pol2`–`pol3`) to obtain `a_i (-i ∂ₜ q̄ + ∂ₓ² q̄ - V^{(1)} q̄) = 0`, and analogously `ã_i (i ∂ₜ q + ∂ₓ² q - V^{(1)} q) = 0` in (`dakns2`), concluding the MAKNS equations from `a_i ≠ 0` and `ã_i ≠ 0`.
- **Discrepancy**: In (`pol2`–`pol3`) (`main.tex:931–932`), the terms surviving when `∂ₓ E_2 = 0` are `2 a_i ∂ₓ q̄ (-i ∂ₜ q̄ + ∂ₓ² q̄ - V^{(1)} q̄) = 0` (retaining a factor of `∂ₓ q̄`), and in (`pol21`–`pol31`) they retain a factor of `∂ₓ q`. Consequently, recovering the MAKNS equations from zero curvature requires non-vanishing spatial gradients `∂ₓ q̄ ≠ 0` and `∂ₓ q ≠ 0`: spatially homogeneous fields such as `q(x, t) = exp(-2 i t)`, `q̄(x, t) = exp(2 i t)` with `V' = 0` and `a_0 = a_1 = 1` have spatially and temporally constant `A_x = Ã_x = 1 + ζ` and `A_t = Ã_t = 0` (so zero curvature holds for all `ζ ≠ 0`), while failing both MAKNS equations everywhere.
- **Repaired statements**: `Papers.arxiv_2203_14745.lin_mnls22_of_three_params`, `Papers.arxiv_2203_14745.linTilde_mnls11_of_three_params`, and `Papers.arxiv_2203_14745.isMaknsSolution_of_maknsMatrix_zeroCurvature` (`LinearSystem.lean`).
- **Smooth counterexample**: `Papers.arxiv_2203_14745.erratum_dakns21_spatial_const_counterexample` (`ErrataDualLinear.lean`).

---

### 12. Gauge Riccati Coefficients for `Ω = ∂ₓ Λ` (`main.tex:1018`) and Brézin Current Index Order (`nlcl`, Subsection 4.1, `main.tex:1049`)

- **Source statements (`arXiv:2203.14745v2`, `main.tex:1018` & `nlcl`, `main.tex:1049`)**:
  1. Equation (`main.tex:1018`) writes the Riccati ODE for `Ω = ∂ₓ Λ` (`A_x = 𝒜_x + Ω`) as `∂ₓ Ω = 2 Ω² - (2 i ζ + 2 A_x - ∂ₓ q̄ / q̄) Ω + i ζ A_x + (1/2) A_x² + (1/2) q̄ q + (1/2) ∂ₓ A_x - (1/2) A_x (∂ₓ q̄ / q̄)`.
  2. Equation (`nlcl`, `main.tex:1049`) writes the Brézin current conservation law as `∂ₜ J_t^{(n)} - ∂ₓ J_x^{(n)} = 0`.
- **Discrepancy**:
  1. Substituting `𝒜_x = A_x - Ω` into `∂ₓ 𝒜_x = -2 i ζ 𝒜_x - 𝒜_x² - q̄ q + (∂ₓ q̄ / q̄) 𝒜_x` (`riccatiAx`, `main.tex:883`) gives unit coefficient on `Ω²` and unit coefficients (rather than `1/2`) on the `A_x`-dependent inhomogeneous terms: `∂ₓ Ω = Ω² - (2 i ζ + 2 A_x - ∂ₓ q̄ / q̄) Ω + 2 i ζ A_x + A_x² + q̄ q + ∂ₓ A_x - A_x (∂ₓ q̄ / q̄)`.
  2. As confirmed immediately on `main.tex:1051–1070` (`∂ₜ A_x - ∂ₓ A_t = 0` at `n = 1` and `∂ₜ[A_x χ^{(k)}] - ∂ₓ[A_t χ^{(k)}] = 0` in `j2`–`nonl2`), the Brézin current hierarchy satisfies the zero-curvature / curl conservation law `∂ₜ J_x^{(n)} - ∂ₓ J_t^{(n)} = 0` rather than `∂ₜ J_t^{(n)} - ∂ₓ J_x^{(n)} = 0`.
- **Repaired statements**: `Papers.arxiv_2203_14745.gauge_omega_riccati` (`LinearSystem.lean`) and `Papers.arxiv_2203_14745.brezinTower_conservation` (`NonlocalCharges.lean`).
- **Smooth counterexample**: `Papers.arxiv_2203_14745.erratum_gauge_omega_and_nlcl_counterexample` (`ErrataDualLinear.lean`).
