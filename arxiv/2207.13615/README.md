# Period two solution for a class of distributed delay differential equations (`arXiv:2207.13615v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yukihiko Nakata, *"Period two solution for a class of distributed delay
differential equations"* (`arXiv:2207.13615v3`, 2025-02-26; initial version 2022-07-27), built on
`Mathlib` and `TauCeti` in standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Period two solution for a class of distributed delay differential equations*
- **Author(s)**: Yukihiko Nakata (Department of Mathematical Sciences, Aoyama Gakuin University)
- **Copyright**: Copyright © 2022 Yukihiko Nakata (retained under the Creative Commons Attribution
  4.0 International license)
- **Source**: [https://arxiv.org/abs/2207.13615](https://arxiv.org/abs/2207.13615)
  (`arXiv:2207.13615v3`, 2025-02-26)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adaptation are provided without warranties
  of any kind (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization
  (`Papers/arxiv_2207_13615.lean`, `Papers/arxiv_2207_13615/*.lean`) and the accompanying
  documentation (`README.md`) are an AI-generated adapted work translating and formalizing the
  mathematical definitions, statements, and proofs from `arXiv:2207.13615v3` into Lean 4. No
  endorsement by or affiliation with the original author is implied.

## Scope

- All definitions, propositions, lemmas, theorems, remarks, examples, and appendices in
  `main.tex` (`arXiv:2207.13615v3`, Sections 1–5 and Appendices A–C)
  are formalized with zero `sorry`s in `namespace Papers.arxiv_2207_13615` and re-exported by
  [`Papers/arxiv_2207_13615.lean`](Papers/arxiv_2207_13615/).
- For minor unstated regularity, non-indeterminacy, non-constancy, and minimal-period
  hypotheses in `main.tex` (`arXiv:2207.13615v3`), the
  formalization provides explicit counterexamples under the unguarded literal statements together
  with sharp repaired theorems (see `## Formalization Notes`).

## Formalization Notes

1. **Section 2, Proposition `\label{prop:per2}` (`main.tex:211-256`, `arXiv:2207.13615v3`)**:
   - *Source statement*: Assumes only continuity `(f1)` for `f` and `(g1-3)` for `g`, invoking ODE
     uniqueness for `(\ref{eq:HP})` (`x' = -g(y)`, `y' = f(x) - f(c - x)`) in `(2) => (1)`.
   - *Counterexample & repair*: Under continuity `(f1)` alone (even with `f` odd and `g = id`),
     `(2) => (1)` does not hold: `Papers.arxiv_2207_13615.prop_per2_continuous_counterexample`
     exhibits a `C^2` asymmetric `2`-periodic solution with `x(t) + x(t - 1) = 0`. Adding local
     Lipschitz regularity (`LocallyLipschitzOn D f` and `LocallyLipschitzOn Set.univ g`) restores
     uniqueness and yields the full equivalence in `Papers.arxiv_2207_13615.prop_per2_dde_iff`
     (and `Papers.arxiv_2207_13615.prop_per2_tfae` for `g = id`), with non-vacuity witness
     `Papers.arxiv_2207_13615.prop_per2_dde_nonvacuity`. All downstream theorems in Sections 3–5
     and Appendices A–C remain intact (and Section 3 `\label{Thm:iff}` plus Appendix A hold under
     `(f1-3)`, `(g1-3)` alone without local Lipschitz regularity via potential monotonicity).

2. **Section 4, Lemma 9 and Theorem `\label{thm:SPPScond}` (`main.tex:552-570`, `arXiv:2207.13615v3`)**:
   - *Source statement*: States the asymptotic period limits as `p → 0⁺` and `p → +∞` with the
     conventions `1 / 0 = ∞` and `1 / ∞ = 0` and deduces existence of a period-`2` orbit / SSPS when
     `a * b < π² / 2 < A * B` or `A * B < π² / 2 < a * b`, without excluding the indeterminate
     product cases `{a, b} = {0, ∞}` or `{A, B} = {0, ∞}`.
   - *Counterexample & repair*:
     `Papers.arxiv_2207_13615.thm_SPPScond_indeterminate_counterexample` constructs `(f, g)`
     satisfying `(f1-3)`, `(g1-3)`, and `(H1-2)` with `a = 0`, `b = ⊤`, `A = 1000`, `B = 2000 / 3`
     (where `0 * ⊤ = 0 < π² / 2 < A * B` in `EReal`, and `periodMap f g p < 2` for all `p > 0`),
     yet no minimal period-`2` orbit or SSPS exists. Excluding the indeterminate pairs
     `¬ (a = 0 ∧ b = ⊤) ∧ ¬ (a = ⊤ ∧ b = 0)` and `¬ (A = 0 ∧ B = ⊤) ∧ ¬ (A = ⊤ ∧ B = 0)` gives the
     sharp asymptotic Lemma 9 (`Papers.arxiv_2207_13615.section4_lemma2`) and existence threshold
     (`Papers.arxiv_2207_13615.thm_SPPScond`), instantiated by
     `Papers.arxiv_2207_13615.thm_SPPScond_superlinear_witness`.

3. **Section 5.2, Theorem `\label{thm:Ex2}` (`main.tex:713-726`, `arXiv:2207.13615v3`)**:
   - *Source statement*: Characterizes period-`2` solutions satisfying `x(t) + x(t - 1) = c` for
     some `c ∈ ℝ`. However, Definition 1 (`main.tex:194-197`) defines a
     period-`2` solution solely via `x(t) = x(t + 2)`, which also admits the constant equilibrium
     `x ≡ 0` (with `c = 0`) for every `r > 0` and odd-harmonic rescalings `t ↦ x(3t)` (with minimal
     period `2 / 3`) for `r > 9 π² / 2`.
   - *Counterexample & classification*:
     `Papers.arxiv_2207_13615.thm_Ex2_trivial_const_counterexample` exhibits both `x ≡ 0` at `r = 1`
     and the `3t` rescaling at `r = 50`. Excluding constant solutions yields the threshold equivalence
     `Papers.arxiv_2207_13615.thm_Ex2_nonconst` (and
     `Papers.arxiv_2207_13615.exists_nonconst_isSol_exp_sub_one_mul_periodic_two_iff`), while
     requiring minimal positive period `2` yields full existence, explicit formula, and uniqueness up
     to time translation in `Papers.arxiv_2207_13615.thm_Ex2_repaired` (and
     `Papers.arxiv_2207_13615.exists_isSol_exp_sub_one_mul_isLeast_periodic_two_iff`), with
     non-vacuity witnesses `Papers.arxiv_2207_13615.thm_Ex2_standing_nonvacuity` and
     `Papers.arxiv_2207_13615.thm_Ex2_lipschitz_domain_nonvacuity`, and SSPS nonexistence
     verified in `Papers.arxiv_2207_13615.not_isSSPS_exp_sub_one_mul`.

4. **Appendix A, Proposition (`main.tex:818-835`, `arXiv:2207.13615v3`)**:
   - *Source statement*: States quarter-period parity and half-period shift identities for a
     period-`T` orbit while omitting the word "minimal" before "period `T`". For a non-minimal
     period (such as `T = 2 √2 π` on the linear harmonic oscillator `f(x) = x`, `g(y) = y`), item
     (2) and the first two half-period identities fail
     (`Papers.arxiv_2207_13615.appendixA_prop_nonminimal_counterexample`). Under
     minimal positive period `T`, all conclusions hold under `(f1-3)` and `(g1-3)` without local
     Lipschitz regularity in `Papers.arxiv_2207_13615.IsSepHamSol.quarter_period_symm` and
     `Papers.arxiv_2207_13615.IsHamSol.quarter_period_symm`.

5. **Minor domain and parameter conventions**:
   - In `(f2)` and `(g2)` (`main.tex:206, 322`), `x * f(x) > 0` is stated via `OddSignCond f D` for
     `x ∈ D \ {0}`, with `(-π, π)` made explicit for `(H)` in Section 5.1
     (`Papers.arxiv_2207_13615.thm_Ex1`) and extended globally to `ℝ` in
     `Papers.arxiv_2207_13615.isSSPS_sin_mul_mem_Ioo_pi`,
     `Papers.arxiv_2207_13615.thm_Ex1_univ`, and `Papers.arxiv_2207_13615.thm_Ex1_ddessps`.
   - In the Section 2 odd-harmonic proposition (`main.tex:288-294`), `n ∈ ℕ` denotes `n ≥ 1` so
     that `2n - 1 ≥ 1` and the period `2 / (2n - 1)` is positive
     (`Papers.arxiv_2207_13615.prop_odd_rescaling_of_add_sub_one_eq_const`).

## Module Structure & Source Mapping

| Module | Source correspondence (`main.tex`) | Key declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2207_13615/Defs.lean) | Eqs. `eq:DDDE`, `eq:Hameq`, `eq:HP`, `eq:req`, `(f1-3)`, `(g1-3)`, Def. 6, Appendix B defs | `IsSol`, `IsParamSol`, `IsDelayAvgSol`, `IsDelayAvgSolOn`, `IsHamSol`, `IsGeneralHamSol`, `IsSSPS`, `OddSignCond` |
| [`SeparableDefs.lean`](Papers/arxiv_2207_13615/SeparableDefs.lean) | General `(f, g)` `eq:DDDE`, `eq:Hameq`, `eq:HP`, `eq:SSPS2` | `IsDDESol`, `IsSepHamSol`, `IsGenSepHamSol`, `IsDDESSPS`, `isDDESSPS_cos_pi_witness` |
| [`JacobiIdentities.lean`](Papers/arxiv_2207_13615/JacobiIdentities.lean) | Elliptic parameter solvability for `thm:Ex1` and `thm:Ex2` (`eq:PerSSPS`, `eq:req_Ex2`) | `existsUnique_legendreK_eq`, `nakataParamFn`, `strictMonoOn_nakataParamFn`, `existsUnique_nakataParamFn_eq` |
| [`HamiltonianODE.lean`](Papers/arxiv_2207_13615/HamiltonianODE.lean) | ODE uniqueness, Eq. `eq:Ham_func`, `lem:sol_Ham`, energy/period integral, Appendix A Prop | `IsHamSol.eq_of_eq_at`, `IsSepHamSol.eq_of_eq_at_of_oddSignCond`, `hamSepEnergy_eq_const`, `IsSepHamSol.quarter_period_symm`, `IsHamSol.period_eq_two_mul_integral`, `appendixA_prop_nonminimal_counterexample` |
| [`PeriodicDDE.lean`](Papers/arxiv_2207_13615/PeriodicDDE.lean) | Section 2 (`prop:per2`, `lem:inv`, `eq:req`), Section 3 (`Thm:iff`), Appendix B equivalence | `prop_per2_tfae`, `prop_per2_dde_iff`, `lem_inv`, `prop_odd_rescaling_of_add_sub_one_eq_const`, `isSepHamSol_of_isDDESSPS`, `isDDESSPS_of_isSepHamSol`, `exists_isDDESSPS_iff_exists_isSepHamSol`, `exists_isDelayAvgSol_of_isSol`, `isSol_of_isDelayAvgSol`, `isSol_on_of_isDelayAvgSolOn` |
| [`PropPer2Counterexample.lean`](Papers/arxiv_2207_13615/PropPer2Counterexample.lean) | Section 2 (`prop:per2` continuity counterexample and Lipschitz non-vacuity) | `prop_per2_continuous_counterexample`, `prop_per2_dde_nonvacuity` |
| [`SchaafCoords.lean`](Papers/arxiv_2207_13615/SchaafCoords.lean) | Section 4 (`eq:uv`, `eq:xuyv`, Lemma 8 / `eq:xuyv0`, `eq:xuyvinf`) | `uCoord`, `vCoord`, `xOfU`, `yOfV`, `hasDerivAt_xOfU`, `hasDerivAt_yOfV`, `section4_lemma1`, `section4_lemma1_linear_witness` |
| [`PeriodMap.lean`](Papers/arxiv_2207_13615/PeriodMap.lean) | Section 4 period map `T(p)` and periodic orbit construction (`main.tex:524-547`) | `periodMap`, `periodMap_eq_four_mul_sum`, `periodMap_pos`, `continuousOn_periodMap`, `exists_isSepHamSol_periodMap`, `IsSepHamSol.period_eq_periodMap` |
| [`SPPSThreshold.lean`](Papers/arxiv_2207_13615/SPPSThreshold.lean) | Section 4 Lemma 9 and Theorem `thm:SPPScond` + `0 · ∞` counterexample | `periodLimit`, `tendsto_periodMap_nhdsGT_zero`, `tendsto_periodMap_atTop`, `section4_lemma2`, `thm_SPPScond`, `thm_SPPScond_superlinear_witness`, `thm_SPPScond_indeterminate_counterexample` |
| [`PendulumExample.lean`](Papers/arxiv_2207_13615/PendulumExample.lean) | Section 5.1 (`thm:Ex1`, `eq:Ex1`) and Appendix C.1 (`lem:pend`, `eq:Sol1`, `eq:Sol2`, `eq:Per_Ex1`) | `pendulumSSPS`, `appendixC1_pendulum_sol_formula`, `thm_Ex1`, `thm_Ex1_univ`, `thm_Ex1_ddessps`, `thm_Ex1_delayAvg`, `thm_Ex1_nonvacuity` |
| [`LogisticExample.lean`](Papers/arxiv_2207_13615/LogisticExample.lean) | Section 5.2 (`lem:Sol_wy`, `thm:Ex2`, `eq:logDDE`) and Appendix C.2 (`lem:Ex2`) | `isSol_exp_sub_one_mul_iff_logistic`, `logisticU_solves_eq_ueq2`, `logisticWY_isHamSol`, `not_isSSPS_exp_sub_one_mul`, `isSol_logisticSol`, `isSol_logisticDDE_exp_logisticSol`, `thm_Ex2_repaired`, `thm_Ex2_nonconst`, `thm_Ex2_trivial_const_counterexample` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2207_13615'
```
