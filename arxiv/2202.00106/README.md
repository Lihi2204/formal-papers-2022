# On the Strong Comparison Principle for Degenerate Elliptic Problems with Convection

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2202.00106` (`arXiv:2202.00106v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

All notes below refer to the compiled source `final_21-09-04.tex`
(lines 1–3000) of Jiří Benedikt, Petr Girg, Lukáš Kotrla, and Peter Takáč, *"On the strong
comparison principle for degenerate elliptic problems with convection"*, `arXiv:2202.00106`
(`arXiv:2202.00106v1`; DOI: `10.1016/j.jmaa.2022.126267`). Each item is paired with a compiling
Lean 4 counterexample on genuine `TauCeti.W1p` weak solutions satisfying all standing hypotheses of
the paper and a sharp amended theorem proved under standard Lean axioms.

---

### 1. Example 3.6 (`exam-SCP-Girg`, `final_21-09-04.tex:2170-2175, 2260-2300, 2326-2332`)

#### (a) Convection-term prefactor on `(-1, -1/2)` in the displayed formulas for `f` and `g`

- **Source location**: `final_21-09-04.tex`, lines 2260–2300 (`arXiv:2202.00106v1`).
- **Note**: On the subinterval `x ∈ (-1, -1/2)`, `u(x) = v(x) = -4x(x + 1)` has derivative
  `u'(x) = -4(2x + 1)`, and the constant convection velocity (lines 2253–2256) is
  `b = -(3/2)^{1-p} ((p - 2)/(p - 1))^{1-p}`. Consequently, the convection contribution `-b u'(x)`
  in `-(|u'|^{p-2} u')' - b u'` equals
  `-4 * (3/2)^{1-p} ((p - 2)/(p - 1))^{1-p} (2x + 1) = -2^{p-1} * 4 * 3^{1-p} ((p - 2)/(p - 1))^{1-p} (2x + 1)`.
  In the displayed formulas for `f(x)` (line 2266) and `g(x)` (line 2284), the factor `3^{1-p}` was
  simplified as `3^1 = 3`, producing `-12 ((p - 2)/(p - 1))^{1-p} (2x + 1)` inside the outer
  `2^{p-1}` factor instead of `-4 * 3^{1-p} ((p - 2)/(p - 1))^{1-p} (2x + 1)`. Because `3^{1-p} ≠ 3`
  for every `p > 2`, the printed functions `girgSourceFPrinted p` and `girgSourceGPrinted p` do not
  satisfy `-(|u'|^{p-2} u')' - b u' = f` or `-(|v'|^{p-2} v')' - b v' = g` on `(-1, -1/2)` for any
  `p > 2` (and moreover change sign near `x = -1/2` when `p` is large).
- **Lean counterexample**: `Papers.arxiv_2202_00106.girg_printed_source_not_weak_solution` in
  `Papers/arxiv-2202.00106/ConvectionCounterexample.lean` proves for every `p > 2` that neither
  `(girgSourceFPrinted p, girgU p)` nor `(girgSourceGPrinted p, girgV p)` satisfies
  `IsWeakSolution`.
- **Formalized statement**: Replacing `12` by `4 * 3^{1-p}` in `girgSourceF` and `girgSourceG`,
  `Papers.arxiv_2202_00106.example_3_6_girg_counterexample` proves for all `p > 2` that
  `girgSourceF p, girgSourceG p ∈ L^∞(-1, 1)` satisfy `0 ≤ girgSourceF p ≤ girgSourceG p`,
  `HypothesisH0`, `IsDirichletWeakSolution`, `P_0 = (-1, -1/2]`, and `P_1 = (-1/2, 1)`.

#### (b) Sign of the switching point `x_s = 1 - 3 / 2^{p / (p - 1)}` for `2 < p ≤ log 3 / log (3/2)`

- **Source location**: `final_21-09-04.tex`, lines 2170–2175 and 2326–2332 (`arXiv:2202.00106v1`).
- **Note**: Line 2171 writes `x_s := 1 - 3 / 2^{p/(p-1)} ∈ (-1/2, 0)` for `p > 2` (and line
  2330 partitions `(-1, 1)` via `(x_s, 0] ∪ (0, 1)`). While `x_s > -1/2` holds for all `p > 2` and
  `x_s < 0` holds at the plotted exponent `p = 4` of Figure 1, the inequality `x_s < 0` is
  equivalent to `2^{p/(p-1)} < 3`, i.e., `p > log 3 / log (3/2) ≈ 2.7095`. For `2 < p ≤ log 3 / log (3/2)`
  (for example `p = 5/2`), `x_s ≥ 0` while still satisfying `x_s < 1/4 < 1`.
- **Lean counterexample & sharp characterization**:
  `Papers.arxiv_2202_00106.girgSwitchPoint_five_halves_notMem_Ioo` (`0 < girgSwitchPoint (5 / 2)`)
  and `Papers.arxiv_2202_00106.girgSwitchPoint_neg_iff`, alongside universal bounds
  `-1/2 < girgSwitchPoint p < 1/4` (`girgSwitchPoint_bounds`) showing the piecewise construction
  of Example 3.6 itself remains valid on `[-1, 1]` for every `p > 2`.

---

### 2. Lemma 3.7 (`lem-Hopf_Max:+-1`, `final_21-09-04.tex:2390-2414`) & Theorem 3.8 (`thm-Hopf's_SCP`, `final_21-09-04.tex:2458-2476`)

- **Source location**: `final_21-09-04.tex`, lines 2390–2448 and 2458–2531 (`arXiv:2202.00106v1`).
- **Note**:
  1. In Lemma 3.7 line 2394 (repeated on line 2434), the boundary derivative signs for the
     nonnegative Dirichlet solution `v` (`v(±1) = 0`, `v ≥ 0` on `(-1, 1)`) are printed as
     `v'(-1) < 0 < v'(1)`, opposite to the geometric outward signs `v'(1) < 0 < v'(-1)` used two
     sentences later in the Hopf comparison chain `v'(1) < u'(1) ≤ 0 ≤ u'(-1) < v'(-1)` (lines 2382,
     2412, and 2470).
  2. More substantively, the proof of Lemma 3.7 (lines 2421–2434) invokes the nonlinear Hopf
     boundary point lemma of Tolksdorf (1983, Props. 3.2.1–3.2.2) and Vázquez (1984, Theorem 5) to
     conclude `v'(-1) > 0 > v'(1)` and uniform ellipticity `D(u', v')(x) ≥ const > 0` near `x = ±1`
     under Hypothesis **(M)** (`φ ≡ 0`, `b ∈ C^1([-1, 1])`, `b' ≥ 0`) and Hypothesis
     `H_{±1}` alone. In Tolksdorf/Vázquez (`b ≡ 0` or drift controlled by `|v'|^{p-1}`), the lower
     order gradient term vanishes at order `p - 1` as `v' → 0`. In equation `(3.6)` with `p > 2` and
     nonzero linear drift `-b(x) v'(x)` (`b(-1) < 0` at `-1` or `b(1) > 0` at `+1`), the linear term
     `-b(x) v'` dominates `(|v'|^{p-2} v')'` near `v' = 0` when the nonnegative source `g` vanishes
     polynomially at `±1`, allowing smooth positive solutions with `v'(±1) = 0` and
     `D(u', v')(x) → 0` as `x → ±1`.
- **Lean counterexamples**:
  - `Papers.arxiv_2202_00106.lem_3_7_printed_sign_false` in
    `Papers/arxiv-2202.00106/HopfComparison.lean` proves `0 ≤ v'(-1)` and `v'(1) ≤ 0` for every
    inhabitant of Lemma 3.7's hypotheses.
  - `Papers.arxiv_2202_00106.erratum_2_hopf_boundary_counterexample` exhibits the smooth
    `p = 4` pair `u ≡ 0`, `v(x) = (1 - x^2)^2` with `b(x) = 100 x` (`b' = 100 ≥ 0`), `f ≡ 0`, and
    `g(x) = 4 x^2 (1 - x^2) (100 + 48 (1 - x^2)(1 - 3 x^2)) > 0` on `(-1, 1) \ {0}`, satisfying
    Hypothesis **(M)**, Hypothesis `H_{±1}`, and `IsDirichletWeakSolution`, while
    `u'(±1) = v'(±1) = 0` and `secantDiffusionFunc 4 0 v` has no positive lower bound near `±1`.
- **Amended statements**:
  - **Unconditional global interior strong comparison (`thm_hopf_global_scp_interior`)**: The
    interior conclusion `0 ≤ u(x) < v(x)` for all `x ∈ (-1, 1)` of Theorem 3.8 (together with weak
    boundary derivative ordering `v'(1) ≤ u'(1) ≤ 0 ≤ u'(-1) ≤ v'(-1)`) holds **unconditionally**
    under Hypothesis **(M)** (`φ ≡ 0`) and Hypothesis `H_{±1}` via Proposition 3.5, without needing
    strict endpoint derivatives!
  - **Sharp boundary Hopf comparison (`lem_hopf_left_of_drift_nonneg`,
    `lem_hopf_right_of_drift_nonpos`, `lem_hopf_max_repaired_zero_drift`,
    `thm_hopf_global_scp_repaired_zero_drift`, `lem_hopf_max_repaired_pos_source`,
    `thm_hopf_global_scp_repaired_pos_source`)**: The strict boundary inequalities
    `v'(1) < u'(1) ≤ 0 ≤ u'(-1) < v'(-1)` and uniform boundary ellipticity of `D(u', v')` hold
    whenever either the endpoint drift sign is non-adverse (`b(-1) ≥ 0` at `-1` and `b(1) ≤ 0` at
    `+1`, which under `b' ≥ 0` reduces to `b ≡ 0` globally) or `g` has a positive essential lower
    bound `g ≥ γ > 0` a.e. near `±1`.

---

### 3. Theorem 3.9 (`thm-b_0-Hopf's_SCP`, `final_21-09-04.tex:2583-2611`)

- **Source location**: `final_21-09-04.tex`, lines 2583–2611 and proof lines 2693–2724
  (`arXiv:2202.00106v1`).
- **Note**: Theorem 3.9 assumes `"u(x_0) = v(x_0) holds at some point x_0 ∈ (-1, 1)"` and
  asserts `"Then we have also u'(x_0) = v'(x_0) = 0 together with the following two alternatives:
  Alt. 1 ... Alt. 2 ..."`. In the proof (lines 2697–2723), the authors replace the arbitrary
  coincidence point by the boundary meeting point of `P_0` and `P_1` (`x_0 ∈ P_0 ∩ \overline{P}_1`,
  satisfying `Ineq. 1` or `Ineq. 2`), where Lemma 3.1 gives `u'(x_0) = v'(x_0) = 0`. For an
  arbitrary point `x_0` in the interior of `P_0`, `u'(x_0) = v'(x_0)` and **both Alt. 1 and Alt. 2**
  still hold (because `u = v` on `(-1, a_{-1}] ⊇ (-1, x_0]` when `b_0 ≤ 0` and on
  `[a_1, 1) ⊇ [x_0, 1)` when `b_0 ≥ 0`), whereas the common derivative `u'(x_0) = v'(x_0)` need not
  vanish. In Example 3.6 itself (cited in Remark 3.10 immediately after Theorem 3.9), `u = v = -4x(x + 1)`
  on `(-1, -1/2]`, so at `x_0 = -3/4 ∈ (-1, 1)` one has `u(-3/4) = v(-3/4) = 3/4` while
  `u'(-3/4) = v'(-3/4) = 2 ≠ 0`.
- **Lean counterexample**: `Papers.arxiv_2202_00106.erratum_3_interior_coincidence_deriv_nonzero`
  (and `erratum_3_not_unqualified_zero_deriv`) in
  `Papers/arxiv-2202.00106/ConstantConvection.lean` verifies on Girg's `TauCeti.W1p` pair `(girgU p, girgV p)`
  at `x_0 = -3/4` for every `p > 2` that all hypotheses of Theorem 3.9 hold while
  `deriv (girgU p) (-3 / 4) = deriv (girgV p) (-3 / 4) = 2 ≠ 0`.
- **Amended statements**:
  - `Papers.arxiv_2202_00106.thm_constant_convection_alternatives` proves `deriv u x_0 = deriv v x_0`
    together with **Alt. 1** (`b_0 ≤ 0`) and **Alt. 2** (`b_0 ≥ 0`) **unconditionally** for every
    `x_0 ∈ (-1, 1)` satisfying `u(x_0) = v(x_0)`.
  - `Papers.arxiv_2202_00106.thm_constant_convection_scp_repaired` proves the full conclusion
    including `deriv u x_0 = deriv v x_0 = 0` at every boundary meeting point
    `x_0 ∈ P_0 ∩ \overline{P}_1` (such as `x_0 = -1/2` in Remark 3.10, formalized in
    `rem_constant_convection_girg`).

## Source & Attribution

- **Title**: *On the strong comparison principle for degenerate elliptic problems with convection*
- **Author(s)**: Jiří Benedikt, Petr Girg, Lukáš Kotrla, Peter Takáč
- **Copyright**: Copyright © 2022 Jiří Benedikt, Petr Girg, Lukáš Kotrla, Peter Takáč (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.00106 (`arXiv:2202.00106`, `arXiv:2202.00106v1`); DOI: https://doi.org/10.1016/j.jmaa.2022.126267; *Journal of Mathematical Analysis and Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, examples, remarks, lemmas, propositions, corollaries, and
theorems in the compiled preprint (`final_21-09-04.tex`) for one-dimensional degenerate quasilinear
two-point boundary value problems ($2 < p < \infty$) on $\Omega = (-1, 1)$,
$$-\bigl(|u'|^{p-2} u'\bigr)' - b(x)\,u' + \varphi(x, u) = f(x) \quad \text{in } (-1, 1),$$
under standard Lean axioms:

- **Canonical Sobolev & Lebesgue formulation**: Weak solutions and homogeneous Dirichlet problems
  are formulated directly on `TauCeti.W1p` and `TauCeti.W1p0` (`w1p0Submodule`) over open intervals
  with $L^\infty$ source terms modeled via `MeasureTheory.MemLp _ ⊤`, bridged to $C^1([-1, 1])$
  representatives with absolutely continuous $p$-Laplacian flux $|u'|^{p-2} u'$.
- **Self-contained 1D Hopf boundary point lemmas**: Both the 1D divergence-form linear Hopf lemma
  on intervals where the secant diffusion $D(u', v')$ is strictly positive and the 1D nonlinear
  $p$-Laplacian boundary point lemmas are proved directly from first principles under standard Lean
  axioms.
- **Verified statement notes & adjusted formulations (`## Formalization Notes`)**: Three minor statement discrepancies in
  `arXiv:2202.00106v1` (the $(-1, -1/2)$ convection prefactor and switching-point sign threshold in
  Example 3.6, adverse-convection boundary degeneracy in Lemma 3.7 / Theorem 3.8, and interior vs.
  boundary meeting points in Theorem 3.9) are accompanied by compiling counterexamples on genuine
  `TauCeti.W1p` weak solutions together with unconditional interior theorems and sharp repaired
  statements; see `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section | Lean module | Main formalized results |
|:--- |:--- |:--- |
| §1–§3 setup | `Papers/arxiv-2202.00106/Defs.lean` | `pLaplaceFlux`, `secantDiffusion`, `takac_secantDiffusion_le`, `IsWeakSolutionOn`, `IsWeakSolution`, `IsDirichletWeakSolution`, `HypothesisM`, `HypothesisHpm1`, `HypothesisH0`, `coincidenceSet`, `strictComparisonSet`, `dirichletEnergy` |
| §1–§3 Sobolev regularity & symmetries | `Papers/arxiv-2202.00106/Regularity.lean` | `IsWeakSolutionOn.contDiffOn`, `isWeakSolutionOn_iff_contDiffOn_flux`, `isWeakSolutionOn_of_hasDerivAt_off_countable`, `IsDirichletWeakSolution.mem_w1p0`, `IsWeakSolutionOn.mono_Icc`, `IsDirichletWeakSolution.comp_neg` |
| §1.2 (`exam-counter`, `exam-counter_mod`) | `Papers/arxiv-2202.00106/ReactionCounterexamples.lean` | `powerSolution`, `powerSource`, `counterexampleDrift`, `counterexampleDrift_strong_comparison_counterexample` (Example 1.1), `IsCounterexampleDrift.strong_comparison_counterexample` (Example 1.2) |
| §1.3 & §2 (`prop-Weak_Comp`, `cor-Int_Strong_Comp`) | `Papers/arxiv-2202.00106/WeakComparison.lean` | `hasDerivAt_dirichletEnergy`, `weak_comparison_on_interval`, `prop_weak_comparison` (Proposition 2.1), `cor_interior_strong_comparison_a`, `cor_interior_strong_comparison_b`, `cor_interior_strong_comparison_dichotomy` (Corollary 2.2) |
| §3.1 (`lem-Weak_Comp:x_0` – `prop-Interval_SCP`) | `Papers/arxiv-2202.00106/InteriorMeeting.lean` | `linear_hopf_left_endpoint`, `linear_hopf_right_endpoint`, `lem_weak_comp_at_meeting_point` (Lemma 3.1), `cor_wcp_flux_deriv_le_at_meeting_point` (Corollary 3.2), `cor_vanishing_drift_flux_deriv_eq_at_meeting_point` (Corollary 3.3), `rem_two_sided_strict_comparison` (Remark 3.4), `prop_interval_scp` (Proposition 3.5) |
| §3.2 (`exam-SCP-Girg`, Figure 1) | `Papers/arxiv-2202.00106/ConvectionCounterexample.lean` | `girgU`, `girgV`, `girgSourceF`, `girgSourceG`, `girg_printed_source_not_weak_solution`, `girgSwitchPoint_neg_iff`, `example_3_6_girg_counterexample` (Example 3.6) |
| §3.2 (`lem-Hopf_Max:+-1`, `thm-Hopf's_SCP`) | `Papers/arxiv-2202.00106/HopfComparison.lean` | `thm_hopf_global_scp_interior` (unconditional interior Theorem 3.8), `erratum_2_hopf_boundary_counterexample`, `lem_hopf_max_repaired_zero_drift`, `thm_hopf_global_scp_repaired_zero_drift`, `lem_hopf_max_repaired_pos_source`, `thm_hopf_global_scp_repaired_pos_source` (Lemma 3.7 & Theorem 3.8) |
| §3.3 (`thm-b_0-Hopf's_SCP`, `rem-b_0-Hopf's_SCP`) | `Papers/arxiv-2202.00106/ConstantConvection.lean` | `shooting_flux_diff_eq`, `thm_constant_convection_alternatives` (unconditional Alt. 1 & Alt. 2 of Theorem 3.9), `thm_constant_convection_scp_repaired` (amended Theorem 3.9), `constant_zero_drift_global_scp`, `erratum_3_interior_coincidence_deriv_nonzero`, `rem_constant_convection_girg` (Remark 3.10) |
| Umbrella | `Papers/arxiv-2202.00106.lean` | Re-exports all modules of `Papers.arxiv_2202_00106` |
