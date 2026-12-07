# Verifying $k$-Contraction without Computing $k$-Compounds (`arXiv:2209.01046`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Verifying $k$-Contraction without Computing $k$-Compounds*
- **Author(s)**: Omri Dalin, Ron Ofir, Eyal Bar Shalom, Alexander Ovseevich, Francesco Bullo, Michael Margaliot
- **Copyright**: Copyright © 2022 Omri Dalin, Ron Ofir, Eyal Bar Shalom, Alexander Ovseevich, Francesco Bullo, Michael Margaliot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.01046 (`arXiv:2209.01046v1`, submitted 2022-09-02); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of Dalin, Ofir, Bar Shalom, Ovseevich, Bullo, and Margaliot, *Verifying $k$-Contraction without Computing $k$-Compounds* (`arXiv:2209.01046`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms or hypotheses.

All declarations live strictly inside `namespace Papers.arxiv_2209_01046` and are built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Matrix.compound`, `ContinuousLinearMap.logNorm`, `Matrix.lpLogNorm`, `Matrix.toLpCLM`, `ODE.l1LinearPropagator`, `Matrix.IsHurwitzStable`, `ODE.IsLocallyAsymptoticallyStable`, `CFC.sqrt`, and Schur triangularization).

All compiled definitions, lemmas, propositions, theorems, corollaries, and examples from Sections 2–5 of `root.tex` are formalized. For Proposition `prop:hopf` (`eq:scdom_hop`) and its specialization (`eq:suff_kcon_hop`), the statement is proved verbatim for all $1 \le k < n$ via an averaging argument over complementary indices, while verified counterexamples and sharp repairs are formalized for the $k = n$ boundary case and the intermediate $\tau_{\infty,k}$ proof bound; see [Formalization Notes](#formalization-notes). The empirical phase-portrait plot (`fig:hopf`) is illustrative; the analytical properties it illustrates (boundedness of all trajectories, exact classification of all three equilibria, instability of $e^1 = 0$, local asymptotic stability of $e^2$ and $e^3$, and infinitesimal $2$-contraction) are proved formally.

## Module Map

Root import: `Papers/arxiv-2209.01046.lean` (re-exports all 10 submodules below).

| Module | Paper Coverage | Key Declarations (`Papers.arxiv_2209_01046.*`) |
| --- | --- | --- |
| `Defs.lean` | Sec. 2.1–2.2, 3, 4 (Defs. 1–4, Thm. 1) | `lexEmbEquiv`, `multCompound`, `multCompound_mul`, `addCompound`, `dualityMatrix`, `scaledLpLogNorm`, `conjExp`, `shiftedLogNorm`, `IsInfinitesimalKContracting` |
| `AdditiveCompound.lean` | Sec. 2.1 (Prop. `prop:Explicit_A_k`, Ex. `ex:A^[3]`, exp/spectral properties) | `hasDerivAt_multCompound_one_add_smul`, `prop_explicit_addCompound`, `addCompound_conj`, `multCompound_exp`, `roots_charpoly_multCompound`, `det_multCompound`, `roots_charpoly_addCompound`, `trace_addCompound`, `addCompound_two_fin3` |
| `CompoundDuality.lean` | Sec. 3.1 (Lemmas `lemm:qknqqkn`, `prop:jacobi-compound_equivalence`, Thm. `thm:dual_,ult`, Cor. `coro:n/2`, examples) | `lexEmbEquiv_compl_eq_rev`, `dualityMatrix_conj_multCompound_apply`, `multCompound_transpose_mul_duality_conj`, `jacobi_complementary_minor`, `multCompound_half_duality`, `example_dualityMatrix_2_4`, `example_multCompound_duality_3_2` |
| `LogNormBasics.lean` | Sec. 2.2 (Lemmas `lem:pnorm_U_inv`, `lem:mat_meas_dual`) & Sec. 5.2 (Lemma `lem:thetabo`) | `inducedLogNorm`, `re_root_charpoly_le_scaledLpLogNorm`, `scaledLpLogNorm_of_isSignedPermMatrix`, `lpLogNorm_eq_transpose`, `lpLogNorm_one_eq_sup'`, `lemma_smith_thetabo` |
| `AdditiveDuality.lean` | Sec. 3.2–3.4 (Thm. `thm:dual_add`, Cors. `coro:commute`, `coro:add_n/2`, Thm. `eq:e^(k)-e^(n-k)`, Prop. `prop:measure_inequality`, Cor. `coro:fulan/2`) | `addCompound_transpose_add_duality_conj`, `commute_addCompound_transpose_duality_conj`, `addCompound_half_duality`, `multCompound_exp_transpose_eq_duality_conj`, `inducedLogNorm_addCompound_eq_trace_add_scaled`, `lpLogNorm_addCompound_eq_trace_add_conj`, `lpLogNorm_two_addCompound_half` |
| `CompoundMeasures.lean` | Sec. 2.2 (Prop. `prop:k_add_meas`) & Sec. 4 (Prop. `prop:meas_ub`, Ex. `A = I_n`, Rems.) | `lpLogNorm_one_addCompound`, `lpLogNorm_two_addCompound`, `lpLogNorm_top_addCompound`, `prop_k_add_meas`, `prop_meas_ub`, `example_meas_ub_equality`, `isInfinitesimalKContracting_of_le` |
| `SubspaceLTV.lean` | Sec. 2.3 (Prop. `prop:subspace`, Ex. `eq:ltvtra`) | `ltvTransition`, `ltvTransition_addCompound`, `IsUniformlyStableLTV`, `prop_subspace`, `exists_stable_subspace_of_scaledLpLogNorm`, `exampleLTVMatrix`, `isUniformlyStableLTV_exampleLTVMatrix`, `exampleLTVMatrix_stableSubspace` |
| `CompoundFree.lean` | Sec. 4 (Thm. `thm:k_cont_no_add`, Prop. on properties of $\tau_{p,k}$) | `shiftedLogNorm_eq_scaledLpLogNorm_trace_add`, `thm_k_cont_no_add`, `isInfinitesimalKContracting_of_shiftedLogNorm_le`, `prop_shiftedLogNorm_properties`, `shiftedLogNorm_convexHull_le` |
| `ApplicationsLinear.lean` | Sec. 5.1, 5.2, 5.4 (Cors. `eq:trac_domi`, LTI eigenvalue bounds, Prop. `prop:ltv_suff`, polytopic Ex., Li–Wang, Cor. `eq:jep2`/`eq:m1n`) | `shiftedLogNorm_diagonal_lt_zero_iff`, `k_mul_min_re_eigenvalue_le_shiftedLogNorm`, `coro_lti_k_sum_eigenvalues_re_neg`, `coro_trace_dominance`, `prop_ltv_suff`, `example_uncertain_lti_polytope`, `isHurwitzStable_iff_addCompound_two_and_det`, `coro_local_asymptotic_stability` |
| `ApplicationsHopfield.lean` | Sec. 5.3 & 5.4 Hopfield examples (Prop. `prop:hopf`, Exs. `eq:4Dhopf`, `eq:suff_kcon_hop`, `eq:hop3`, `eq:jeq`) | `hopfieldField`, `hopfieldJacobian`, `hasFDerivAt_hopfieldField`, `prop_hopf`, `prop_hopf_shiftedLogNorm_repair`, `prop_hopf_top_repair`, `counterexample_prop_hopf_k_eq_n`, `counterexample_prop_hopf_proof_step`, `counterexample_suff_kcon_hop_k_eq_n`, `example_binary_hopfield_k_contracting`, `hop3_is_two_contracting`, `hop3_equilibria`, `hop3_det_jacobian`, `hop3_e1_unstable`, `hop3_e2_locally_asymptotically_stable`, `hop3_e3_locally_asymptotically_stable`, `hop3_trajectories_bounded` |

## Verification

Built and audited under Lean 4 (`v4.36.0`) via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2209_01046'
lake exe axioms --module 'Papers.arxiv_2209_01046'
```

## Formalization Notes

Source manuscript: Omri Dalin, Ron Ofir, Eyal Bar Shalom, Alexander Ovseevich, Francesco Bullo, and Michael Margaliot, *Verifying $k$-Contraction without Computing $k$-Compounds*, `arXiv:2209.01046` (submitted 2022-09-02), compiled source `root.tex`.

### 1. Proposition `prop:hopf` (`eq:scdom_hop`, `root.tex:2052-2119`) and Example (`eq:suff_kcon_hop`, `root.tex:2121-2140`)

### 1.1 Proof inequality for $\tau_{\infty,k}(J(x))$ (`root.tex:2108-2116`)

In the proof of Proposition `prop:hopf` (`root.tex:2108-2116`), the term
$-(n - k - 1)(w_{11}\phi_1'(x_1) - r_1^{-1})$ is bounded above by
$-(n - k - 1)(-|w_{11}| m_1 - r_1^{-1})$ using $0 \le m_i \le |\phi_i'(z)| \le M_i$ (`eq:fibou`).
When $1 \le k \le n - 2$ (so $n - k - 1 > 0$), upper-bounding $-(n - k - 1)\, w_{11}\phi_1'(x_1)$ requires a lower bound on $w_{11}\phi_1'(x_1)$, which can be as negative as $-M_1 |w_{11}|$ rather than $-m_1 |w_{11}|$. Consequently, the intermediate bound on $\tau_{\infty,k}(J(x))$ fails whenever $w_{11}\phi_1'(x_1) < -m_1 |w_{11}|$.

- **Formalized counterexample** (`Papers.arxiv_2209_01046.counterexample_prop_hopf_proof_step`, proved under standard Lean axioms): for $n = 3$, $k = 1$, $r = d = M = (1, 1, 1)$, $m = (0, 0, 0)$, $W = \operatorname{diag}(-1, 0, 0)$, and $\phi_i(z) = z$, the maximum column sum in $\mu_1(-J(x))$ occurs at $i = 0$ and gives $\tau_{\infty,1}(J(x)) = 0$, whereas the right-hand side of `root.tex:2111` at $i = 0$ evaluates to $-1 < 0$.
- **Sharp repair for the $\tau_{\infty,k}$ bound** (`Papers.arxiv_2209_01046.prop_hopf_shiftedLogNorm_repair`): replacing $-m_i |w_{ii}|$ with $-M_i |w_{ii}|$ in `eq:scdom_hop` for $1 \le k < n$ yields $\tau_{\infty,k}(J(x)) \le -\eta$ directly via Corollary `eq:trac_domi`.
- **Conclusion of Proposition `prop:hopf` for $1 \le k < n$** (`Papers.arxiv_2209_01046.prop_hopf`): remarkably, for every $1 \le k < n$, the stated conclusion $\mu_{\infty, D^{(k)}}(J(x)^{[k]}) \le -\eta$ of Proposition `prop:hopf` remains literally true without any additional hypotheses. Averaging `eq:scdom_hop` over all $n - k \ge 1$ indices $i \notin \alpha$ cancels the $-r_j^{-1}$ terms for $j \notin \alpha$ identically, leaves the nonnegative residual $(n - k - 1)(m_j + M_j)|w_{jj}| \ge 0$, and dominates Muldowney's row-sum formula for $\mu_{\infty, D^{(k)}}(J(x)^{[k]})$.

### 1.2 Boundary case $k = n$ in `eq:scdom_hop` (`root.tex:2064-2070`) and `eq:suff_kcon_hop` (`root.tex:2137-2140`)

When $k = n$ ($n \ge 1$), the leading coefficient in `eq:scdom_hop` is $-(n - n - 1) = +1 > 0$, so the $i$-th diagonal term enters with the negative sign $-m_i |w_{ii}|$ instead of $+M_i |w_{ii}|$. Thus `eq:scdom_hop` is strictly weaker than $\operatorname{tr}(J(x)) \le -\eta$, and Proposition `prop:hopf` fails at $k = n$; the same issue propagates to the binary-weight specialization `eq:suff_kcon_hop` ($r < k / ((n - 1)(n - k + 1))$), which evaluates to $r < n / (n - 1) > 1$ at $k = n$.

- **Formalized counterexample to `prop:hopf` at $k = n$** (`Papers.arxiv_2209_01046.counterexample_prop_hopf_k_eq_n`, proved under standard Lean axioms): for $n = 2$, $k = 2$, $r = (1, 1)$, $d = (1, 1)$, $W = \operatorname{diag}(3/2, 3/2)$, $m = (0, 0)$, $M = (1, 1)$, $\phi_i(z) = z$, and $\eta = 1/2 > 0$, all hypotheses of `prop:hopf` (including `eq:scdom_hop` for both $i \in \{1, 2\}$) hold, yet $\mu_{\infty, D^{(2)}}(J(x)^{[2]}) = \operatorname{tr}(J(x)) = 1 > -1/2$.
- **Formalized counterexample to `eq:suff_kcon_hop` at $k = n$** (`Papers.arxiv_2209_01046.counterexample_suff_kcon_hop_k_eq_n`, proved under standard Lean axioms): for $n = 2$, $k = 2$, $r = 3/2 < 2 / ((2 - 1)(2 - 2 + 1)) = 2$, all-ones binary weight matrix $W_{ij} = 1$, and $\phi_i = \tanh$, one has $\mu_\infty(J(0)^{[2]}) = \operatorname{tr}(J(0)) = 2/3 > 0$, so the network is not infinitesimally $2$-contracting for any $\eta > 0$.
- **Sharp repair at $k = n$** (`Papers.arxiv_2209_01046.prop_hopf_top_repair`): for $k = n \ge 1$, replacing $-m_i |w_{ii}|$ with $+M_i |w_{ii}|$ gives the trace condition $\sum_{j=1}^n (-r_j^{-1} + M_j |w_{jj}|) \le -\eta < 0$, which implies $\tau_{\infty,n}(J(x)) = \mu_{\infty, D^{(n)}}(J(x)^{[n]}) = \operatorname{tr}(J(x)) \le -\eta$.
