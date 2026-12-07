# Escaping barren plateaus in approximate quantum compiling (`arXiv:2210.09191`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all mathematical definitions, circuit identities, local bit-flip expansions,
truncated local cost functions, barren-plateau gradient variance theorems, Heisenberg XXX
Trotterization bounds, adaptive weighting schedules, and surrogate optimization models in
*Escaping barren plateaus in approximate quantum compiling* (`arXiv:2210.09191`). Every theorem is
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s, reusing canonical quantum-circuit, Pauli, Bell-state, density-matrix,
matrix-exponential, and probability-theory carriers from `Mathlib`, `TauCeti`, and `CslibFrontier`.

## Source & Attribution

- **Title**: *Escaping barren plateaus in approximate quantum compiling*
- **Author(s)**: Niall F. Robertson, Albert Akhriev, Jiri Vala, Sergiy Zhuk
- **Copyright**: Copyright © 2022 Niall F. Robertson, Albert Akhriev, Jiri Vala, Sergiy Zhuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.09191 (`arXiv:2210.09191v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

All declarations live in `namespace Papers.arxiv_2210_09191` and are exported through
`Papers/arxiv_2210_09191.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2210_09191.Gates` | Single-qubit rotations `R_x, R_y, R_z` (Eq. (1)), CNOT blocks & parameterized circuits `V_ct(θ)` (Figs. 1–2, Eq. (2)), bit-flip operators `X_j, X_S`, and the product-`R_x` ansatz (Eq. (15)). |
| `Papers.arxiv_2210_09191.CostFunctions` | Frobenius and Hilbert–Schmidt costs (Eqs. (3)–(7)), global/local observables `O_G, O_L` and bit-flip expansion `C_lhs^state` (Eqs. (8)–(14)), global/local HST circuits (Figs. 4–5), `C_lhs^circuit` (Eq. (30)), and gate fidelity `f(U, V)` (Eq. (35)). |
| `Papers.arxiv_2210_09191.TruncatedCost` | Truncated local costs `C_L^{(k)}(α)` and `C_L^{(1)}(α)` (Eqs. (21), (31)), product-`R_x` evaluations (Eqs. (17)–(18)), and exact optimal elimination weights `α_r^* = C(n-r, k-r) / C(n, k)` (Eqs. (22)–(26)). |
| `Papers.arxiv_2210_09191.BarrenPlateaus` | Uniform measure on `[0, 2π]^n`, exact closed-form gradient variance for `C_L^{(k)}(α^*)` for all `0 ≤ k < n`, recovering `C_G` (Eq. (19)), `C_L` (Eq. (20)), `k = 1, 2` (Eqs. (27)–(28)), and exact asymptotic scaling `Θ((3/8)^{n-k-1})` (Eq. (29)). |
| `Papers.arxiv_2210_09191.Trotter` | Schrödinger evolution (Eq. (32)), exact 3-CNOT circuit for the two-site Heisenberg gate up to `e^{-iπ/4}` (Fig. 7), Heisenberg XXX chain decomposition (Eq. (33)), first-order `O(dt²)` Trotter error and `O(t² / N)` convergence (Eq. (34)). |
| `Papers.arxiv_2210_09191.Surrogate` | Adaptive `α(k)` tightening-grip convergence (Sec. 4), smoothed weight recurrence `w^k` (Eq. (36)), surrogate equivalence `C_lhs^surr = C_L^{(1)}` and envelope fast-gradient theorem (Eq. (37), Footnote 1), max-surrogate bounds & hysteresis (Eq. (38)), and multi-qubit witnesses. |

## Equation and Claim Coverage

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2210_09191` |
| :--- | :--- |
| Fig. 1 (`main.tex:84`), Fig. 2 (`main.tex:156`) | `cnotPlaced`, `cnotPlaced_eval_ket`, `cnotBlock` |
| Eq. (1) (`main.tex:92`) | `rotX`, `rotY`, `rotZ`, `rotX_eq_exp`, `rotY_eq_exp`, `rotZ_eq_exp` |
| Eq. (2) (`main.tex:172`) | `initRotationLayer`, `paramCircuit` |
| Eq. (3) (`frobenius`, `main.tex:188`) | `normalizedFrobeniusCost`, `normalizedFrobeniusCost_eq`, `eq3_literal_counterexample` |
| Eq. (4) (`hstest`, `main.tex:194`) | `hilbertSchmidtCost`, `hilbertSchmidtCost_nonneg`, `hilbertSchmidtCost_le_one` |
| Eq. (5) (`frob_real`, `main.tex:200`) | `frobeniusCost`, `frobeniusCost_eq_half_frobeniusNorm_sq`, `frobeniusCost_eq_card_sub_re_trace`, `frobeniusCost_eq_zero_iff` |
| Eqs. (6)–(7) (`main.tex:206, 212`) | `one_sub_hilbertSchmidtCost_eq`, `one_sub_hilbertSchmidtCost_ge`, `hilbertSchmidtCost_eq_zero_of_frobeniusCost_eq_zero` |
| Eqs. (8)–(11) (`main.tex:226–240`) | `globalObservable`, `localProjAt`, `localObservable`, `expectationCost`, `expectationCost_globalObservable`, `expectationCost_localObservable` |
| Eqs. (12)–(13) (`cost_state_prep`, `locprep`, `main.tex:251, 257`) | `stateGlobalCost`, `qubitZeroProb`, `stateLocalCost`, `stateLocalCost_bounds`, `stateLocalCost_eq_zero_iff` |
| Eq. (14) (`localcost`, `main.tex:263`) | `stateBitFlipLocalCost`, `stateLocalCost_eq_bitFlipLocalCost` |
| Figs. 4–5 (`main.tex:283, 304`) | `hstGlobalCircuitProb`, `hstGlobalCircuitProb_eq_one_sub_hilbertSchmidtCost`, `hstLocalPairProb`, `hstLocalPairProb_self` |
| Eqs. (15)–(16) (`ansatz_ex`, `target_ex`, `main.tex:327, 332`) | `productRxCircuit`, `productRxUnitary`, `productRxUnitary_apply`, `ketZero` |
| Eqs. (17)–(18) (`global_cost_val`, `local_cost_val`, `main.tex:337, 341`) | `stateGlobalCost_productRx`, `stateLocalCost_productRx` |
| Eqs. (19)–(20) (`var_grad`, `main.tex:347, 353`) | `variance_partialDeriv_stateGlobalCost`, `variance_partialDeriv_stateLocalCost` |
| Eq. (21) (`cost_func_alpha`, `main.tex:359`) & line 366 | `truncatedLocalCost`, `truncatedLocalCost_zero`, `truncatedLocalCost_full`, `truncatedLocalCost_nonneg` |
| Eqs. (22)–(26) (`lin_eqns`, `main.tex:394–418`) | `optimalAlpha`, `linEqns_k2_iff`, `truncatedLocalCost_productRx_optimal`, `truncatedLocalCost1_productRx_optimal`, `eq23_literal_halfAngle_counterexample` |
| Eqs. (27)–(29) (`var_cl1`, `var_cl2`, `var_clk`, `main.tex:424–435`) | `variance_partialDeriv_truncatedLocalCost`, `variance_partialDeriv_truncatedLocalCost_one`, `variance_partialDeriv_truncatedLocalCost_two`, `tendsto_variance_partialDeriv_truncatedLocalCost_div` |
| Eq. (30) (`localcostmat`, `main.tex:443`) | `circuitLocalBitFlipCost`, `circuitLocalBitFlipCost_nonneg`, `circuitLocalBitFlipCost_le_hilbertSchmidtCost`, `circuitLocalBitFlipCost_eq_zero_iff` |
| Eq. (31) (`cost_func_alpha2`, `main.tex:464`) & Sec. 4 (`main.tex:469`) | `truncatedLocalCost1`, `truncatedLocalCost1_nonneg`, `truncatedLocalCost1_eq_zero_iff`, `mul_stateGlobalCost_le_truncatedLocalCost1`, `tendsto_stateGlobalCost_of_adaptive` |
| Fig. 7 (`trotter_circ`, `main.tex:519–582`) | `twoSiteOp`, `cnotMatrix10`, `twoSiteCircuitMatrix`, `twoSiteOp_eq_prod`, `twoSiteCircuitMatrix_eq_twoSiteOp`, `fig7_tikz_label_counterexample` |
| Eq. (32) (`schrod_eq`, `main.tex:586`) | `timeEvolution`, `timeEvolution_mem_unitaryGroup`, `hasDerivAt_timeEvolution` |
| Eq. (33) (`hxxz`, `main.tex:592–596`) | `singleQubitOp`, `xxxBond`, `xxxBond_commute_of_disjoint`, `xxxHamEven`, `xxxHamOdd`, `xxxHam`, `xxxHam_eq_add`, `eq33_plus_even_sign_counterexample` |
| Eq. (34) (`utrott`, `main.tex:598–601`) | `xxxTrotterStep`, `xxxTrotterStep_eq_timeEvolution_mul`, `norm_exp_mul_exp_sub_exp_add_le`, `xxxTrotterStep_isBigO`, `tendsto_norm_xxxTrotterStep_pow_sub`, `tendsto_xxxTrotterStep_pow` |
| Eq. (35) (`main.tex:605`) | `gateFidelity`, `gateFidelity_eq_one_sub`, `gateFidelity_bounds`, `gateFidelity_symm`, `gateFidelity_eq_one_iff` |
| Eq. (36) (`eq:weight`, `main.tex:633`) | `adaptiveWeight`, `adaptiveWeight_mem_Icc`, `tendsto_adaptiveWeight_zero` |
| Eq. (37) (`eq:fobj-sur`, `main.tex:644`) & Footnote 1 (`main.tex:654–656`) | `flipAmplitudeVec`, `compositeFlipState`, `inner_compositeFlipState_eq_inner_flipAmplitudeVec`, `surrogateObj`, `optimalSurrogateBeta`, `surrogateCost`, `surrogateCost_eq_truncatedLocalCost1`, `hasDerivAt_surrogateObj_iff`, `deriv_surrogateObj_eq_deriv_truncatedLocalCost1` |
| Eq. (38) (`eq:fobj-sur-max`, `main.tex:662`) & hysteresis (`main.tex:670`) | `maxFlipProbSq`, `maxSurrogateCost`, `maxSurrogateCost_bounds`, `maxSurrogateCost_eq_zero_iff`, `one_sub_maxSurrogateCost_ge`, `hysteresisUpdate`, `hysteresisUpdate_ge` |

## Formalization Notes

During formalization of `arXiv:2210.09191`, five minor notational discrepancies in the compiled
source LaTeX (`main.tex`) were identified and resolved with
explicit counterexamples and sharp repairs under standard Lean axioms:

1. **Normalization factor in Equation (3) (`frobenius`, `main.tex:188–190`)**:
   Equation (3) writes `(1/2) ‖V(θ) - U‖_F² = 1 - (1/2^n) Re[Tr(V† U)]`, omitting the `1 / 2^n`
   normalization factor on the left-hand side (which is restored in unnormalized form in Equation (5),
   `frob_real`, `main.tex:200–202`: `(1/2) ‖V - U‖_F² = d - Re[Tr(V† U)]`).
   `Papers.arxiv_2210_09191.eq3_literal_counterexample` witnesses this at `n = 1`, `V = -I`,
   `U = I` (where `(1/2)‖V - U‖_F² = 4` while `1 - (1/2) Re[Tr(V† U)] = 2`), and
   `Papers.arxiv_2210_09191.normalizedFrobeniusCost_eq` establishes the sharp normalized identity
   `(1 / (2 · d)) ‖V - U‖_F² = 1 - (1 / d) Re[Tr(V† U)]`.

2. **Half-angle factor and summation indexing in Equations (22)–(26) (`main.tex:394–419`)**:
   In the explicit product-`R_x` expansions of `C_L^{(1)}` and `C_L^{(2)}`, Equations (22)–(24) and
   (26) write `sin² θ_{i₁}` and `cos² θ_j` rather than `sin²(θ_{i₁}/2)` and `cos²(θ_j/2)` (in
   contrast to Equations (15), (17), (18), and the leading product of Equations (22) and (24)), and
   Equation (26) writes `∑_{i₁, i₂}` where unordered pairs `i₁ < i₂` are intended.
   `Papers.arxiv_2210_09191.eq23_literal_halfAngle_counterexample` verifies that omitting the
   half-angle factor fails at `n = 2`, `θ = (π, 0)`, while
   `Papers.arxiv_2210_09191.truncatedLocalCost_productRx_optimal` and
   `Papers.arxiv_2210_09191.truncatedLocalCost1_productRx_optimal` prove the exact repaired
   identities for all `0 ≤ k < n`.

3. **Exact `n`-dependent prefactor in Equations (27)–(29) (`var_cl1`, `var_cl2`, `var_clk`, `main.tex:424–436`)**:
   Equations (27)–(29) state proportionalities `Var[∂_l C_L^{(k)}] ∝ (3/8)^{n-k-1}`. The exact
   closed-form formula `Papers.arxiv_2210_09191.variance_partialDeriv_truncatedLocalCost` shows
   that the prefactor depends mildly on `n` for finite `n` (for example,
   `((n - 1)(2n - 1) / (24 n²)) (3/8)^{n-2}` at `k = 1`, proved in
   `Papers.arxiv_2210_09191.variance_partialDeriv_truncatedLocalCost_one`) and converges as
   `n → ∞` to the exact positive limit `(1/8)(2/3)^k`
   (`Papers.arxiv_2210_09191.tendsto_variance_partialDeriv_truncatedLocalCost_div`), confirming
   the paper's `Θ((3/8)^{n-k-1})` scaling and `(16/9)^k` asymptotic ratio over `C_G`.

4. **Gate labels in Figure 7 (`trotter_circ`, `main.tex:519–582`)**:
   The TikZ diagram in Figure 7 labels the middle gate on the top wire as `R_y(θ₁)` and repeats
   `R_y(θ₃)` twice on the bottom wire, whereas the Vatan–Williams / Smith et al. 3-CNOT
   decomposition described in the caption (`θ = π/2 - 2γ`, `φ = 2α - π/2`, `λ = π/2 - 2β`) uses
   `R_z(θ)` on the top wire and `R_y(φ)`, `R_y(λ)` on the bottom wire.
   `Papers.arxiv_2210_09191.fig7_tikz_label_counterexample` shows that using `R_y(θ)` on the top
   wire fails even up to an arbitrary global phase at `α = β = γ = 0`, and
   `Papers.arxiv_2210_09191.twoSiteCircuitMatrix_eq_twoSiteOp` proves the exact circuit identity
   `twoSiteCircuitMatrix (π/2 - 2γ) (2α - π/2) (π/2 - 2β) = e^{-iπ/4} exp(i(α XX + β YY + γ ZZ))`.

5. **Sign conventions in Section 5.2 for Equations (33)–(34) (`hxxz`, `utrott`, `main.tex:592–601`)**:
   Line 596 defines `H_2 = ∑_{ℓ even} h_{ℓ,ℓ+1}` without the leading minus sign needed for
   `H_XXX = H_1 + H_2 = -∑_ℓ h_{ℓ,ℓ+1}` (`Papers.arxiv_2210_09191.eq33_plus_even_sign_counterexample`
   exhibits the discrepancy at `m = 1`), and line 601 writes `U_{jk}(dt) = e^{-i h_{jk} dt}`
   whereas `exp(-i H_XXX dt)` with `H_XXX = -∑ h_{ℓ,ℓ+1}` requires `exp(+i h_{jk} dt)` (matching
   Figure 7 with `α = β = γ = dt`). With these consistent signs (and open-chain indexing on `2m`
   qubits), `Papers.arxiv_2210_09191.xxxHam_eq_add`,
   `Papers.arxiv_2210_09191.xxxTrotterStep_eq_timeEvolution_mul`,
   `Papers.arxiv_2210_09191.xxxTrotterStep_isBigO`, and
   `Papers.arxiv_2210_09191.tendsto_xxxTrotterStep_pow` establish the exact decomposition, `O(dt²)`
   first-order error, and `O(t² / N)` Trotter convergence.
