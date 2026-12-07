# Formalization of *Min-Max Latency Optimization for IRS-aided Cell-Free Mobile Edge Computing Systems*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Min-Max Latency Optimization for IRS-aided Cell-Free Mobile Edge Computing Systems*
- **Author(s)**: Nana Li, Wanming Hao, Fuhui Zhou, Shouyi Yang, Naofal Al-Dhahir
- **Copyright**: Copyright © 2022 Nana Li, Wanming Hao, Fuhui Zhou, Shouyi Yang, Naofal Al-Dhahir (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.04205 (`arXiv:2206.04205v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 development formalizes the mathematical models, subproblem reformulations,
propositions, optimality characterizations, and convergence theorems in `arXiv:2206.04205v1`
(`main.tex`) under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Section V of the preprint reports numerical Monte Carlo simulation evaluations (with empirically
sampled Rician/Rayleigh channels and convergence plots) and does not state mathematical theorems or
proofs beyond the theoretical analysis of Sections II–IV and Appendices A–B.

## Module Structure

- [`Papers/arxiv_2206_04205.lean`](Papers/arxiv_2206_04205/): Root module importing and exporting
  all components of the formalization.
- [`Papers/arxiv_2206_04205/SystemModel.lean`](Papers/arxiv_2206_04205/SystemModel.lean):
  - Section II-A: Multi-BS, multi-IRS, multi-WD block-fading communication model, diagonal and
    block-diagonal IRS reflection matrices (`irsDiagMatrix`, `irsBlockMatrix`), modulo-`2π` phase
    wrapping (`wrapPhaseTwoPi`), stacked effective channels (`stackedEffectiveChannel_eq_mulVec`),
    distributed-to-centralized signal detection equivalence (`detectedSignal_eq_stacked`), received
    SINR (`sinr`), and achievable Shannon offloading rate (`achievableRate`).
  - Section II-B: Local computation latency (`localLatency`), edge offloading and processing
    latency (`edgeLatency`), and overall partial-offloading latency (`overallLatency`).
  - Section II-C: Joint min-max latency problem `P0` (`IsFeasibleP0`), epigraph problem `P1`
    (`IsFeasibleP1`), and exact infimum equivalence (`p0_inf_eq_p1_inf`).
- [`Papers/arxiv_2206_04205/OffloadingSubproblem.lean`](Papers/arxiv_2206_04205/OffloadingSubproblem.lean):
  - Section III-A & Appendix A: Closed-form continuous offloading solution
    (`optimalContinuousOffloading`), V-shaped piecewise monotonicity and global continuous minimality
    (`optimalContinuousOffloading_isMinOn`), **Proposition 1** integer offloading optimality
    (`proposition1_integer_offloading_optimal`), affine feasibility reformulation `P2.2`
    (`IsFeasibleP2_2`, `p21_constraint_iff_affine`, `isConvex_feasibleP2_2`), and bisection bounds
    (`bisection_feasible_ge_opt`, `bisection_infeasible_le_opt`).
- [`Papers/arxiv_2206_04205/MudOptimization.lean`](Papers/arxiv_2206_04205/MudOptimization.lean):
  - Section III-B1: MUD subproblems `P3.1`–`P3.3` (`IsFeasibleP3_1`, `IsFeasibleP3_2`,
    `IsFeasibleP3_3`), strict bisection characterization (`p3_2_feasible_bddBelow`,
    `p3_2_feasible_of_gt_sInf`, `not_p3_2_feasible_of_lt_sInf`), quadratic SINR reformulation
    (`edgeLatency_le_iff_quad_sinr`), phase-rotation invariance
    (`exists_phase_rotated_mud_nonneg_real`), SOCP convexity (`isConvex_feasibleP3_3`), and exact
    SOCP feasibility equivalence (`isFeasibleP3_2_iff_p3_3_socp`).
- [`Papers/arxiv_2206_04205/BeamformingSdrSca.lean`](Papers/arxiv_2206_04205/BeamformingSdrSca.lean):
  - Section III-B2 & Appendix B: Quadratic-linear signal expansion
    (`receivedSignalPower_eq_quad_linear`), positive semidefiniteness
    (`quadChannelMatrix_posSemidef`), homogeneous rank-one lifting (`homog_quad_form_eq`,
    `trace_homog_lift_eq`), rank-one SDP equivalence, SDR relaxation, and SDR convexity
    (`isFeasibleP3_5_iff_p3_6`, `isFeasibleP3_5_implies_p3_7_sdr`, `isConvex_feasibleP3_7`), and
    **Proposition 2** alternating monotonicity and convergence (`proposition2_alg2_monotone`,
    `proposition2_alg2_seq_antitone`, `proposition2_alg2_seq_converges`).
- [`Papers/arxiv_2206_04205/ScaAndConvergence.lean`](Papers/arxiv_2206_04205/ScaAndConvergence.lean):
  - Section III-B2 (SCA) & Section III-C: Convex majorizer (`scaAuxFun_le_majorizer`,
    `convexOn_scaMajorizerFun`, `isConvex_feasibleP3_9_relaxed`), SCA monotonicity
    (`alg3_sca_monotone`), and Algorithm 4 outer BCD monotonicity and convergence
    (`alg4_step2_monotone`, `alg4_outer_bcd_monotone`, `alg4_objective_converges`).
- [`Papers/arxiv_2206_04205/SingleDevice.lean`](Papers/arxiv_2206_04205/SingleDevice.lean):
  - Section IV: Multi-BS single-WD specialization (`singleWdLatency_eq_overallLatency`), closed-form
    integer offloading (`singleWd_integer_offloading_optimal`), Cauchy–Schwarz MRC optimality
    (`singleWd_mrc_snr_le`, `singleWd_mrc_unit_norm_optimal`,
    `singleWd_mrc_paper_formula_optimal`), and coherent IRS phase-alignment optimality
    (`singleWdOptimalPhase_coherent_norm`, `singleWd_phase_alignment_optimal`,
    `singleWd_bcd_snr_monotone`).
- [`Papers/arxiv_2206_04205/ErrataCounterexamples.lean`](Papers/arxiv_2206_04205/ErrataCounterexamples.lean):
  - Concrete counterexamples for the compiled statement discrepancies documented in
    [Formalization Notes](#formalization-notes), plus 2-WD, 2-BS, 1-IRS intended-domain non-vacuity witnesses
    (`intendedDomain_joint_nonvacuity`, `intendedDomain_algorithms_nonvacuity`).

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2206_04205`
- `lake exe axioms --module Papers.arxiv_2206_04205`

## Formalization Notes

### Formalization Errata for `arXiv:2206.04205v1`

Reference source: Nana Li, Wanming Hao, Fuhui Zhou, Shouyi Yang, and Naofal Al-Dhahir,
*"Min-Max Latency Optimization for IRS-aided Cell-Free Mobile Edge Computing Systems"*,
`arXiv:2206.04205v1` (`https://arxiv.org/abs/2206.04205`).

The following statement discrepancies between the compiled preprint (`main.tex`)
and the mathematical arguments were identified and resolved during formalization, each paired with a
compiling counterexample on genuine system carriers in
[`Papers/arxiv_2206_04205/ErrataCounterexamples.lean`](Papers/arxiv_2206_04205/ErrataCounterexamples.lean).

1. **Missing `f_k^l` coefficient in the affine reformulation `OptL1` (`main.tex` lines 272 and 277)**
   - **Preprint statement**: When clearing the denominator of `OptD1` (`P2.1`) to form `P2.2`
     (`OptL1`), `main.tex` writes
     `(L_k c_k^2 R_k + L_k c_k f_k^e) - t^{l_1} (f_k^e + c_k R_k (f_k^e + f_k^l)) \le 0`,
     omitting `f_k^l` from the first term inside the parenthesis multiplying `t^{l_1}`.
   - **Discrepancy**: Because the denominator in `OptD1` (line 267) and in `Eq11` (line 258)
     is `f_k^e f_k^l + c_k R_k (f_k^e + f_k^l)`, `OptL1` is not equivalent to `OptD1` whenever
     `f_k^l \ne 1`.
   - **Counterexample**: [`counterexample_optL1_missing_fl`](Papers/arxiv_2206_04205/ErrataCounterexamples.lean) constructs
     positive system parameters (`L_k = 100`, `c_k = 1`, `R_k = 1`, `f_k^l = 10`, `f_k^e = 10`,
     `t = 10`) satisfying `OptD1` (`1100 / 120 \le 10`) while violating the literal `OptL1` inequality
     (`+800 > 0`).
   - **Formalized resolution**: [`IsFeasibleP2_2`](Papers/arxiv_2206_04205/OffloadingSubproblem.lean) and
     [`p21_constraint_iff_affine`](Papers/arxiv_2206_04205/OffloadingSubproblem.lean) restore the denominator `f_k^e f_k^l +
     c_k R_k (f_k^e + f_k^l)` and establish exact feasibility equivalence between `P2.1` and `P2.2`.

2. **Reversed Step 2 monotonicity inequality in Section III-C (`main.tex` line 523)**
   - **Preprint statement**: In the convergence discussion for Algorithm 4 (`main.tex` line 523), the
     text writes
     `g(\ell^{(l_4)}, f^{e(l_4)}, \mathbf{W}^{(l_4-1)}, \boldsymbol{\theta}^{(l_4-1)}) \ge g(\ell^{(l_4-1)}, f^{e(l_4-1)}, \mathbf{W}^{(l_4-1)}, \boldsymbol{\theta}^{(l_4-1)})`,
     despite the chain immediately below using `\ge` in the decreasing direction and Step 2 minimizing
     `(\ell, f^e)` via Algorithm 1.
   - **Discrepancy**: Since Step 2 minimizes the overall maximum latency over `(\ell, f^e)` from the
     previous feasible iterate `(\ell^{(l_4-1)}, f^{e(l_4-1)})`, the objective value decreases (or stays
     unchanged), satisfying `\le` rather than `\ge`.
   - **Counterexample**: [`counterexample_alg4_step2_reversed_ineq`](Papers/arxiv_2206_04205/ErrataCounterexamples.lean) exhibits
     a 2-WD, 2-BS, 1-IRS system where optimal Step 2 offloading strictly reduces the maximum latency
     from `7` to `5`.
   - **Formalized resolution**: [`alg4_step2_monotone`](Papers/arxiv_2206_04205/ScaAndConvergence.lean),
     [`alg4_outer_bcd_monotone`](Papers/arxiv_2206_04205/ScaAndConvergence.lean), and
     [`alg4_objective_converges`](Papers/arxiv_2206_04205/ScaAndConvergence.lean) prove the corrected `\le` step and the
     resulting convergence of Algorithm 4.

3. **Missing cross-term in the single-WD SNR triangle inequality `Eq37` (`main.tex` line 591)**
   - **Preprint statement**: In Section IV (`Eq37`), the preprint writes
     `p_t |\mathbf{w}^H (\mathbf{h}_d + \mathbf{G} \mathbf{\Theta} \mathbf{h}_r)|^2 / (\sigma^2 \|\mathbf{w}^H\|^2) \le p_t |\mathbf{w}^H \mathbf{h}_d|^2 / (\sigma^2 \|\mathbf{w}^H\|^2) + p_t |\mathbf{w}^H \mathbf{G} \mathbf{\Theta} \mathbf{h}_r|^2 / (\sigma^2 \|\mathbf{w}^H\|^2)`.
   - **Discrepancy**: For complex scalars `a, b`, `|a + b|^2 \le (|a| + |b|)^2 = |a|^2 + |b|^2 + 2 |a| |b|`,
     not `|a|^2 + |b|^2`; equality in the squared triangle inequality occurs when `\arg(a) = \arg(b)`.
   - **Counterexample**: [`counterexample_eq37_missing_cross_term`](Papers/arxiv_2206_04205/ErrataCounterexamples.lean) shows that
     when direct and reflected terms are constructively aligned (`\mathbf{w}^H \mathbf{h}_d = 1`,
     `\mathbf{w}^H \mathbf{G} \mathbf{\Theta} \mathbf{h}_r = 1`), the left-hand side equals `4` while the
     un-crossed right-hand side equals `2 < 4`.
   - **Formalized resolution**: [`singleWd_eq37_loose_bound`](Papers/arxiv_2206_04205/SingleDevice.lean) proves the valid
     squared triangle inequality bound, and [`singleWd_phase_alignment_optimal`](Papers/arxiv_2206_04205/SingleDevice.lean)
     proves global SNR optimality of the closed-form phase alignment rule (`main.tex` line 596).

4. **Missing `\mathrm{Re}\{\cdot\}` around the complex linear Taylor term (`main.tex` line 492)**
   - **Preprint statement**: In the definition of `\mathcal{F}_k^{\mathrm{up}}` (`main.tex` line 492),
     the first-order expansion term `-2 (\mathbf{C}_{k,k}^H \mathbf{v}^{(l-1)} + \mathbf{u}_{k,k})^H (\mathbf{v} - \mathbf{v}^{(l-1)})`
     is written without `\mathrm{Re}\{\cdot\}` even though it enters the real-valued inequality
     `\mathcal{F}_k^{\mathrm{up}} \le z` in `P3.9`.
   - **Discrepancy**: Because `\mathbf{v}` and `\mathbf{v}^{(l-1)}` are complex unit-modulus vectors,
     that inner product generally has a nonzero imaginary part.
   - **Counterexample**: [`counterexample_sca_nonreal_linear_term`](Papers/arxiv_2206_04205/ErrataCounterexamples.lean) verifies
     a nonzero imaginary part on `v_0 = [1]` and `v = [i]`.
   - **Formalized resolution**: [`scaMajorizerFun`](Papers/arxiv_2206_04205/ScaAndConvergence.lean) takes the real part
     `2 \mathrm{Re}\{\cdot\}`, enabling [`scaAuxFun_le_majorizer`](Papers/arxiv_2206_04205/ScaAndConvergence.lean) and
     [`alg3_sca_monotone`](Papers/arxiv_2206_04205/ScaAndConvergence.lean).

5. **Conjugate-transpose vs untransposed column indexing of `\mathbf{A}` in `P3.3` (`main.tex` lines 357 and 369)**
   - **Preprint statement**: Defining `A_{j,k} = \sqrt{P_t} \mathbf{w}_k^H (\mathbf{h}_{d,j} + \mathbf{G} \mathbf{\Theta} \mathbf{h}_{r,j})`,
     `main.tex` writes the second-order cone vector in `P3.3` (`OptH`, line 369) using `\mathbf{A}^H \mathbf{e}_k`.
   - **Discrepancy**: The `j`-th entry of `\mathbf{A}^H \mathbf{e}_k` is `\overline{A_{k,j}} = \sqrt{P_t} (\mathbf{h}_{d,k} + \mathbf{G} \mathbf{\Theta} \mathbf{h}_{r,k})^H \mathbf{w}_j`,
     which sums over detectors `\mathbf{w}_j` rather than over user channels `j` at detector `\mathbf{w}_k`
     (`(\mathbf{A} \mathbf{e}_k)_j = A_{j,k}`).
   - **Counterexample**: [`counterexample_socp_conjTranspose_A`](Papers/arxiv_2206_04205/ErrataCounterexamples.lean) constructs
     a 2-WD system where `\|[\mathbf{A}^H \mathbf{e}_0; \sigma]\|^2 = 3 \ne 2 = \|[\mathbf{A} \mathbf{e}_0; \sigma]\|^2`.
   - **Formalized resolution**: [`socpResidualVec`](Papers/arxiv_2206_04205/MudOptimization.lean) stacks the `k`-th column `(\mathbf{A} \mathbf{e}_k)_j = A_{j,k}` (`j \in \mathcal{K}`)
     at fixed detector `k`, yielding exact SOCP equivalence [`isFeasibleP3_2_iff_p3_3_socp`](Papers/arxiv_2206_04205/MudOptimization.lean).

6. **Missing `\sqrt{P_t}` factor in `\mathbf{u}_{k,j}` (`main.tex` line 389)**
   - **Preprint statement**: In the quadratic-linear expansion of `P_t |\mathbf{w}_k^H (\mathbf{h}_{d,j} + \mathbf{G} \mathbf{\Theta} \mathbf{h}_{r,j})|^2`
     (Eq. (21), `main.tex` lines 385–387), line 389 defines `\mathbf{u}_{k,j}` with a single `\sqrt{P_t}` factor while both
     `\mathbf{a}_{k,j}` and `d_{k,j}` already carry `\sqrt{P_t}`.
   - **Discrepancy**: Because the cross term equals `2 \mathrm{Re}\{\mathbf{v}^H (\mathbf{a}_{k,j} d_{k,j})\}`,
     `\mathbf{u}_{k,j} = \mathbf{a}_{k,j} d_{k,j}` carries `P_t = \sqrt{P_t} \cdot \sqrt{P_t}`; writing
     `\sqrt{P_t}` breaks Eq. (21) whenever `P_t \ne 1`.
   - **Counterexample**: [`counterexample_linearCrossVec_missing_sqrt_pt`](Papers/arxiv_2206_04205/ErrataCounterexamples.lean)
     evaluates `P_t = 4`, giving true signal power `16` vs `12` under the `\sqrt{P_t}` scaling.
   - **Formalized resolution**: [`linearCrossVec`](Papers/arxiv_2206_04205/BeamformingSdrSca.lean) defines `\mathbf{u}_{k,j} = d_{k,j} \mathbf{a}_{k,j}`,
     proving [`receivedSignalPower_eq_quad_linear`](Papers/arxiv_2206_04205/BeamformingSdrSca.lean).

7. **Unnormalized MRC vector norm in `OptN` (`P4.2`, `main.tex` line 587)**
   - **Preprint statement**: Problem `P4.2` (`OptN`, line 583) imposes the unit-norm constraint
     `\|\mathbf{w}\|^2 \le 1`, while line 587 writes `\mathbf{w}^* = \sqrt{P_t} (\mathbf{h}_d + \mathbf{G} \mathbf{\Theta} \mathbf{h}_r) / \sigma`.
   - **Discrepancy**: Although the Rayleigh-quotient SNR objective in `OptN` is scale-invariant on
     `\mathbf{w} \ne 0`, `\|\mathbf{w}^*\|^2 = P_t \|\mathbf{h}\|^2 / \sigma^2` exceeds `1` whenever
     `P_t \|\mathbf{h}\|^2 > \sigma^2`.
   - **Counterexample**: [`counterexample_singleWd_mrc_norm_gt_one`](Papers/arxiv_2206_04205/ErrataCounterexamples.lean) shows
     `\|\mathbf{w}^*\|^2 = 4 > 1` for `P_t = 4`, `\sigma = 1`, `\|\mathbf{h}\| = 1`.
   - **Formalized resolution**: [`singleWd_mrc_unit_norm_optimal`](Papers/arxiv_2206_04205/SingleDevice.lean) proves that the
     unit-norm MRC vector `\mathbf{h} / \|\mathbf{h}\|` is always `P4.2`-feasible and globally optimal,
     while [`singleWd_mrc_paper_formula_optimal`](Papers/arxiv_2206_04205/SingleDevice.lean) characterizes both the Rayleigh-quotient
     optimality of `\mathbf{w}^*` and the exact condition `P_t \|\mathbf{h}\|^2 / \sigma^2 \le 1` for `\|\mathbf{w}^*\|^2 \le 1`.

8. **Missing `\sqrt{P_t}` factor on the left-hand side of `eq3` / `OptH` (`P3.3`, `main.tex` lines 357 and 368)**
   - **Preprint statement**: In forming `eq3` (line 357) and `P3.3` (`OptH`, line 368) from `eq1`,
     `main.tex` includes `\sqrt{P_t}` inside the entries of `\mathbf{A}` on the right-hand side
     (line 355), but omits `\sqrt{P_t}` from the left-hand side
     `\sqrt{1 + (2^{\ell_k / (B (t - t_{c,k}))} - 1)^{-1}} \mathbf{w}_k^H (\mathbf{h}_{d,k} + \mathbf{G} \mathbf{\Theta} \mathbf{h}_{r,k})`.
   - **Discrepancy**: Without `\sqrt{P_t}` on the left-hand side, `P3.3` is not equivalent to
     `P3.2` whenever `P_t \ne 1`.
   - **Counterexample**: [`counterexample_socp_missing_sqrt_pt`](Papers/arxiv_2206_04205/ErrataCounterexamples.lean)
     constructs a 1-WD, 1-BS, 1-IRS system (`B_bw = 1`, `P_t = 4`, `\sigma = 1`, `\ell = 1`,
     `c = 1`, `f_e = 1`, `t = 3/2`, `h_d = 1`, `G = 0`, `h_r = 0`, `\theta = 0`) that is both
     `P3.2`-feasible and repaired-`P3.3`-feasible at `w = 1` (`R = \log_2 5 > 2`), yet has **no**
     unit-norm phase-aligned `w'` satisfying the literal `eq3`/`OptH` inequality without `\sqrt{P_t}`
     (since `4 r^2 + 1 > (4/3) r^2` for every `r = \mathrm{Re}(\mathbf{w}'^H \mathbf{h}) \ge 0`).
   - **Formalized resolution**: [`IsFeasibleP3_3`](Papers/arxiv_2206_04205/MudOptimization.lean) restores `\sqrt{P_t}` on
     the left-hand side and proves convexity ([`isConvex_feasibleP3_3`](Papers/arxiv_2206_04205/MudOptimization.lean)) and
     exact equivalence with `P3.2` ([`isFeasibleP3_2_iff_p3_3_socp`](Papers/arxiv_2206_04205/MudOptimization.lean)).

9. **Non-convexity of literal `P3.9` under the unit-modulus equality `|v_n|^2 = 1` (`main.tex` lines 502 and 505)**
   - **Preprint statement**: Problem `P3.9` (lines 498–504) replaces `\mathcal{F}_k` with the
     convex majorizer `\mathcal{F}_k^{\mathrm{up}}`, retains constraint `OptI2` (`|v_n|^2 = 1`,
     line 502), and states on line 505 that `P3.8` has been transformed into a convex form solvable
     by CVX.
   - **Discrepancy**: The unit circle `\{v \in \mathbb{C} : |v|^2 = 1\}` is non-convex (e.g., the
     midpoint of `1` and `-1` is `0`, with `|0|^2 = 0 \ne 1`), so the literal feasible set of
     `P3.9` is not convex.
   - **Counterexample**: [`counterexample_p3_9_nonconvex_unit_modulus`](Papers/arxiv_2206_04205/ErrataCounterexamples.lean)
     exhibits a 1-WD, 1-BS, 1-IRS (`N = 1`) system where `([1], z)` and `([-1], z)` are both
     `P3.9`-feasible while their midpoint `([0], z)` violates `|v_n|^2 = 1`.
   - **Formalized resolution**: [`convexOn_scaMajorizerFun`](Papers/arxiv_2206_04205/ScaAndConvergence.lean) proves
     convexity of the majorizer `\mathcal{F}_k^{\mathrm{up}}` itself, and
     [`isConvex_feasibleP3_9_relaxed`](Papers/arxiv_2206_04205/ScaAndConvergence.lean) proves convexity of `P3.9` under the
     disk relaxation `|v_n|^2 \le 1`.

10. **Subscript mismatch `\mathbf{h}_{r,k}^H` vs `\mathbf{h}_{r,j}^H` in `\mathbf{a}_{k,j}` (`main.tex` line 382)**
    - **Preprint statement**: Line 382 defines
      `\mathbf{a}_{k,j} = \sqrt{P_t} \mathrm{diag}(\mathbf{h}_{r,k}^H) \mathbf{G}^H \mathbf{w}_k`
      for all `k, j \in \mathcal{K}`, and uses `\mathbf{C}_{k,j} = \mathbf{a}_{k,j}\mathbf{a}_{k,j}^H`
      in Eq. (21) (`main.tex` lines 385–387) to expand
      `P_t |\mathbf{w}_k^H (\mathbf{h}_{d,j} + \mathbf{G} \mathbf{\Theta} \mathbf{h}_{r,j})|^2`.
    - **Discrepancy**: The reflected channel of user `j` enters as `\mathbf{h}_{r,j}`, matching the
      index `j` used in `\mathbf{u}_{k,j}` on line 389; substituting `\mathbf{h}_{r,k}^H` breaks
      Eq. (21) whenever `k \ne j` and `\mathbf{h}_{r,k} \ne \mathbf{h}_{r,j}`.
    - **Counterexample**: [`counterexample_steeringCrossVec_wrong_index`](Papers/arxiv_2206_04205/ErrataCounterexamples.lean)
      constructs a 2-WD, 1-BS, 1-IRS system (`P_t = 1`, `\mathbf{h}_d = 0`, `\mathbf{G} = 1`,
      `\mathbf{h}_{r,0} = 0`, `\mathbf{h}_{r,1} = 1`, `\mathbf{w}_k = 1`, `\theta = 0`) where the
      true interference power `P_t |\mathbf{w}_0^H \mathbf{h}_1|^2 = 1`, whereas replacing
      `\mathbf{a}_{0,1}` with `\mathbf{a}_{0,0}` yields `0 \ne 1`.
    - **Formalized resolution**: [`steeringCrossVec`](Papers/arxiv_2206_04205/BeamformingSdrSca.lean) uses `\mathbf{h}_{r,j}`
      for `(k, j)`, proving [`receivedSignalPower_eq_quad_linear`](Papers/arxiv_2206_04205/BeamformingSdrSca.lean).

11. **Minor notational collisions handled in the formalization**
    - `main.tex` uses `B` for both the number of base stations (`\mathcal{B} = \{1,\dots,B\}`) and
      system bandwidth in `Eq01` (line 192); the formalization distinguishes `B : \mathbb{N}` (base
      stations) and `B_bw : \mathbb{R}` (bandwidth).
    - `main.tex` line 394 writes `\ell_k c_k / f_k^e` while lines 357 and 369 abbreviate `t_{c,k}` as
      `t_c` and `\sigma` as `\sigma_k`; [`IsFeasibleP3_3`](Papers/arxiv_2206_04205/MudOptimization.lean) keeps per-WD `t_{c,k} =
      \ell_k c_k / f_k^e` and common noise variance `\sigma^2`.
