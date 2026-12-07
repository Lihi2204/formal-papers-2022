# On the Efficiency of Energy Markets with Non-Merchant Storage (`arXiv:2210.05305v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all mathematical formulations, lemmas, theorems, market-clearing properties, restored sequential clearing mechanism, and illustrative examples from *On the Efficiency of Energy Markets with Non-Merchant Storage* (`arXiv:2210.05305v2`).

## Source & Attribution

- **Title**: *On the Efficiency of Energy Markets with Non-Merchant Storage*
- **Author(s)**: Linde Frölke, Eléa Prat, Pierre Pinson, Richard M. Lusby, Jalal Kazempour
- **Copyright**: Copyright © 2022 Linde Frölke, Eléa Prat, Pierre Pinson, Richard M. Lusby, Jalal Kazempour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.05305v2 (`arXiv:2210.05305v2`); DOI: https://doi.org/10.1007/s12667-024-00660-0
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, formulation, theorem, lemma, and illustrative example in `arXiv:2210.05305v2` (`1-sn-article.tex`) is formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing linear-programming standard form and strong duality from `PaperLib.Optimization.LinearProgramming.StandardForm` and `PaperLib.Optimization.LinearProgramming.StrongDuality`. One minor proof-step overstatement in Lemma 1 (Appendix C.1) and a sign-sensitivity verification for the Section 5 Day-2 objective perturbation (already corrected in `v2`) are documented in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents & Source Correspondence (`1-sn-article.tex`) |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2210_05305/Defs.lean) | Market model `EnergyMarket`, storage & market dispatch/dual structures, `F(T)` and `C(T)` primal formulations (Sections 2.1–2.2, 4.1, and 5) |
| [DualKKT.lean](Papers/arxiv_2210_05305/DualKKT.lean) | Dual formulations `FD(T)`, `CD(T)`, KKT systems, and standalone storage profit maximization (Sections 2.3, 3.2, and Appendix B) |
| [TimeZones.lean](Papers/arxiv_2210_05305/TimeZones.lean) | Definition 1 (`IsTimeZone`, `timeZoneOf`), intertemporal congestion, dispatch support, cost recovery, market efficiency, and revenue adequacy (Sections 2.3–2.4) |
| [MarketDuality.lean](Papers/arxiv_2210_05305/MarketDuality.lean) | Weak duality, complementary slackness, KKT sufficiency, and unconditional LP strong duality / KKT equivalence for `F(T)` and `C(T)` (Section 2.3 and Appendix B) |
| [StorageDuality.lean](Papers/arxiv_2210_05305/StorageDuality.lean) | Weak duality, complementary slackness, KKT sufficiency, and LP strong duality for free and constrained storage profit maximization (Section 3.2) |
| [CostRecovery.lean](Papers/arxiv_2210_05305/CostRecovery.lean) | Participant cost recovery in `C(T)` (with `E^{init} = E^{end}` and negative-profit counterexample) and `F(T)`, full-horizon market efficiency, and suboptimality of equal endpoints (Sections 3.2–3.3) |
| [SplitHorizon.lean](Papers/arxiv_2210_05305/SplitHorizon.lean) | Split-horizon clearing, Lemma 1 (`lemma1_primal_equiv`) + optimal-set counterexample (`erratum1_split_optimal_set_ne_full_optimal_set`), Lemma 2 (`lemma2_admit_dual`), and Definition 2 (`IsWeakDual`, `isWeakDual_iff_not_isStorageDispatchSupporting`) (Sections 4.1, 4.3–4.4, and Appendix C.1) |
| [WeakDual.lean](Papers/arxiv_2210_05305/WeakDual.lean) | Theorem 1 (`theorem1_exists_weakDual`, `theorem1_not_dispatch_supporting`, `theorem1_of_optimal`), joint non-vacuity witness (`theorem1_joint_witness`), necessity counterexample (`theorem1_not_necessary`), and hypothesis-sharpness witnesses (Section 4.4) |
| [RestoredMarket.lean](Papers/arxiv_2210_05305/RestoredMarket.lean) | Section 5 restored sequential clearing, full-horizon ↔ restored KKT equivalence (`fullKKT_to_restoredKKT`, `restoredKKT_to_fullKKT`, `restoredKKT_isMarketEfficient_and_hasCostRecovery`), Day-2 sign-sensitivity check (`erratum2_buggy_day2_wrong_price_sign`), and imperfect-foresight counterexample (Section 5) |
| [Examples.lean](Papers/arxiv_2210_05305/Examples.lean) | Illustrative Example I (Section 3.1, Tables 1–2), Illustrative Example II (Section 4.2, Tables 3–4, Figure 3), and Section 5 restored clearing on Illustrative Example II |
| [../arxiv_2210_05305.lean](Papers/arxiv_2210_05305/) | Root module importing all ten leaves |

## Notes on Prose Remarks

Section 6 of `1-sn-article.tex` discusses qualitative future extensions (imperfect-foresight welfare sharing, nonlinear convex costs, and forecasting terminal storage values), and Sections 3.1 and 4.2 cite external companion code repositories, which are non-formalizable commentary outside the mathematical model and theorems proved here.

## Formalization Notes

The notes below document one proof-step refinement in Lemma 1 and a manuscript-version sign clarification for Section 5 relative to the pinned `arXiv:2210.05305v2` source (`1-sn-article.tex`), both verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Set-Equality Overstatement in the Proof of Lemma 1

- **Source location**: `1-sn-article.tex`, Section 4.3 (Lemma 1) and Appendix C.1, `arXiv:2210.05305v2`.
- **Discrepancy**: In the proof of Lemma 1, after showing that the full-horizon problem `F(T)` and the split-horizon problem (with `E^{end} = e_H^*`) attain the same optimal objective value and that every split-horizon optimum is a full-horizon optimum, the text concludes: *"As any optimum `x' ∈ F` and any optimum `x* ∈ F'`, the sets of optimal primal solutions must be equal."* When `F(T)` admits multiple primal optima having different period-`H` states `e_H`, fixing `E^{end} = e_H^*` excludes every full-horizon optimum with `x_1(H) ≠ e_H^*`, so the optimal primal solution sets need not be equal.
- **Repair**: `Papers.arxiv_2210_05305.lemma1_primal_equiv` and `Papers.arxiv_2210_05305.lemma1_split_to_full` ([SplitHorizon.lean](Papers/arxiv_2210_05305/SplitHorizon.lean)) prove the exact optimality equivalence under the endpoint-agreement condition `x.energy (H - 1) = xStar.energy (H - 1)` (together with `∀ x', IsSplitPrimalOptimal M H hHT (xStar.energy (H - 1)) x' → IsFreePrimalOptimal M x'`).
- **Verified counterexample**: `Papers.arxiv_2210_05305.erratum1_split_optimal_set_ne_full_optimal_set` ([SplitHorizon.lean](Papers/arxiv_2210_05305/SplitHorizon.lean)) constructs a two-period market (`T = 2`, `H = 1`) satisfying `IsNonnegBounds M` and `0 < M.storageCap` with two distinct full-horizon primal optima `x₁` (`e₀ = 0`) and `x₂` (`e₀ = 1`) achieving equal social welfare `7`, where `x₁` is not primal optimal (nor feasible) for the split-horizon problem with `E^{end} = x₂.energy 0 = 1`.

### 2. Sign of the Day-2 Boundary Perturbation in Section 5 (Corrected in `v2`)

- **Source location**: `1-sn-article.tex`, Section 5 (line 1027), `arXiv:2210.05305v2`.
- **Clarification**: In the pinned `v2` manuscript (`1-sn-article.tex`, line 1027), the modified Day-2 welfare-maximization objective already uses the corrected minus sign `-e_H (\rho_H'' - \underline{\nu}_H'' + \overline{\nu}_H'')` (equivalently charging the Day-2 clearing for the incoming stored energy `e_H` at marginal value `c₂ := \rho_H'' - \underline{\nu}_H'' + \overline{\nu}_H''`). Because the initial storage energy `e_H` enters the Day-2 storage balance as `-e_{H+1} + b_{H+1} + e_H = 0` with dual multiplier `\rho_{H+1}`, this minus sign yields the intended Day-2 dual constraint `-\rho_{H+1} + \rho_H'' - \underline{\nu}_H'' + \overline{\nu}_H'' = 0`. (An earlier `v1` version of the preprint instead stated adding `+e_H (\rho_H'' - \underline{\nu}_H'' + \overline{\nu}_H'')`, which would flip the dual constraint to `-\rho_{H+1} - c₂ = 0`, i.e., `\rho_{H+1} = -c₂`.)
- **Formalization**: `Papers.arxiv_2210_05305.restoredDay2Obj` ([RestoredMarket.lean](Papers/arxiv_2210_05305/RestoredMarket.lean)) matches `arXiv:2210.05305v2` by subtracting `r₂.initVar * c₂` from the Day-2 social welfare, under which `Papers.arxiv_2210_05305.fullKKT_to_restoredKKT`, `Papers.arxiv_2210_05305.restoredKKT_to_fullKKT`, and `Papers.arxiv_2210_05305.restoredKKT_isMarketEfficient_and_hasCostRecovery` recover full-horizon KKT equivalence, market efficiency, cost recovery, and revenue adequacy.
- **Sign-sensitivity verification**: `Papers.arxiv_2210_05305.erratum2_buggy_day2_wrong_price_sign` ([RestoredMarket.lean](Papers/arxiv_2210_05305/RestoredMarket.lean)) verifies on Illustrative Example II (`IsNonnegBounds M`, `c₂ = 5`) that under the opposite (`v1`) sign convention `buggyDay2Obj` (adding `+r₂.initVar * c₂`), every Day-2 KKT dual satisfies `ζ₂.rho 0 = -5 ≠ 5` (violating full-horizon KKT feasibility) and the full-horizon optimum `r₂.initVar = 1` is not primal optimal for `buggyDay2Obj`.
