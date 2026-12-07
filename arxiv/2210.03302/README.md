# A method for constructing Weierstrass elliptic function solutions and their degenerated solutions of the mKdV equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Na Sirendaoreji, *"A method for constructing Weierstrass elliptic function solutions and their degenerated solutions of the mKdV equation"* (`arXiv:2210.03302v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems. All declarations live strictly inside `namespace Papers.arxiv_2210_03302`.

## Source & Attribution

- **Title**: *A method for constructing Weierstrass elliptic function solutions and their degenerated solutions of the mKdV equation*
- **Author(s)**: Na Sirendaoreji
- **Copyright**: Copyright © 2022 Na Sirendaoreji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.03302 (`arXiv:2210.03302v1`); arXiv nlin.SI (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2210_03302.lean` — Root export umbrella (`Papers.arxiv_2210_03302`).
- `Papers/arxiv_2210_03302/WeierstrassODE.lean` — Real and complex Weierstrass ODEs, instantiation on Mathlib's `PeriodPair.weierstrassP`, the projective Riccati ODE system, and degenerate invariants.
- `Papers/arxiv_2210_03302/ProjectiveRiccati.lean` — Families 1 and 2 of Weierstrass-type projective Riccati solutions and their quadratic first integrals (–).
- `Papers/arxiv_2210_03302/ProjectiveRiccatiExtended.lean` — Families 3 and 4 of Weierstrass-type projective Riccati solutions and their quadratic first integrals (–).
- `Papers/arxiv_2210_03302/DegenerateWeierstrass.lean` — Hyperbolic and trigonometric degenerate Weierstrass conversion formulas (–) and compiling counterexample to the printed denominator in .
- `Papers/arxiv_2210_03302/MkdVEquation.lean` — mKdV PDE, exact traveling-wave ODE equivalence, truncated expansion, and the general projective Riccati polynomial reduction theorem.
- `Papers/arxiv_2210_03302/MkdVCase1.lean` — Section 3 Case (1): algebraic system, , Weierstrass solution , degenerated solutions `u₁⁽¹⁾`–`u₄⁽¹⁾`, and Fig. 1(a)–(b) non-vacuity witnesses.
- `Papers/arxiv_2210_03302/MkdVCase2.lean` — Section 3 Case (2): algebraic system, , invariants , Weierstrass solution , degenerated solutions `u₁⁽²⁾`–`u₄⁽²⁾` (including global smooth continuation and periodicity), and Fig. 2(a)–(b), 3(a)–(b) non-vacuity witnesses.
- `Papers/arxiv_2210_03302/MkdVCase3.lean` — Section 3 Case (3): repaired algebraic system and compiling counterexample to the three misprinted `β b₁` coefficients, , invariants , Weierstrass solution  (for all `q : ℝ`, including `q = -2`), degenerated solutions `u₁⁽³⁾`–`u₄⁽³⁾`, periodicity, and Fig. 2(c)–(f), 3(c)–(d) non-vacuity witnesses.
- `Papers/arxiv_2210_03302/MkdVCase4.lean` — Section 3 Case (4): algebraic system, –, invariants , Weierstrass solutions –, degenerated solitary wave solutions `u₁⁽⁴⁾`–`u₄⁽⁴⁾`, and Fig. 1(c)–(d) non-vacuity witnesses.

## Result Correspondence

| Source Reference (`SD40.tex`, `arXiv:2210.03302v1`) | Lean 4 Declaration (`Papers.arxiv_2210_03302.*`) |
|---|---|
| Weierstrass ODE  (L119–122) | `IsWeierstrassODE`, `IsComplexWeierstrassODE`, `periodPair_isComplexWeierstrassODE` |
| Projective Riccati system  (L125–131) | `IsProjectiveRiccati` |
| Family 1 & quadratic integral – (L136–143) | `riccatiSol1_F`, `riccatiSol1_G`, `riccatiSol1_isProjectiveRiccati`, `riccatiSol1_quad` |
| Family 2 & quadratic integral – (L144–150) | `riccatiSol2_F`, `riccatiSol2_G`, `riccatiSol2_isProjectiveRiccati`, `riccatiSol2_quad` |
| Family 3 & quadratic integral – (L151–158) | `riccatiSol3_F`, `riccatiSol3_G`, `riccatiSol3_isProjectiveRiccati`, `riccatiSol3_quad` |
| Family 4 & quadratic integral – (L159–166) | `riccatiSol4_F`, `riccatiSol4_G`, `riccatiSol4_isProjectiveRiccati`, `riccatiSol4_quad`, `riccatiSol4_quad_printed_counterexample` |
| Degenerate invariants  (L169–172) | `weierstrassG₂`, `weierstrassG₃` |
| Conversion formulas – (L177–190) | `degWeierstrassSech`, `degWeierstrassCsch`, `degWeierstrassSec`, `degWeierstrassCsc` and `*_isWeierstrassODE` |
| Wave transform & series ,  (L202–218) | `travelingWave`, `projectiveRiccatiExpansion`, `projectiveRiccatiExpansion_one` |
| mKdV PDE, ODE & ansatz – (L242–258) | `IsMKdVPDE`, `IsMKdVTravelingWaveODE`, `isMKdVPDE_travelingWave_iff`, `mkdvAnsatz`, `mkdvODE_poly_identity`, `mkdvODE_of_projectiveRiccati_poly` |
| Case (1) system, –, `u₁⁽¹⁾`–`u₄⁽¹⁾` (L261–307) | `mkdvCase1_params_satisfy_system`, `mkdvCase1_weierstrass_isMKdVPDE`, `mkdvCase1_u{1,2,3,4}_profile_eq_weierstrass`, `mkdvCase1_u{1,2,3,4}_isMKdVPDE` |
| Case (2) system, –, `u₁⁽²⁾`–`u₄⁽²⁾` (L308–375) | `mkdvCase2_params_satisfy_system`, `mkdvCase2_g₂_eq`, `mkdvCase2_g₃_eq`, `mkdvCase2_weierstrass_isMKdVPDE`, `mkdvCase2_u{1,2,3,4}_profile_eq_weierstrass`, `mkdvCase2_u{1,2,3,4}_isMKdVPDE`, `mkdvCase2_u{3,4}_profile_periodic` |
| Case (3) system, –, `u₁⁽³⁾`–`u₄⁽³⁾` (L376–440) | `mkdvCase3_printed_system_counterexample`, `mkdvCase3_params_satisfy_system`, `mkdvCase3_g₂_eq`, `mkdvCase3_g₃_eq`, `mkdvCase3_weierstrass_isMKdVPDE`, `mkdvCase3_u{1,2,3,4}_eq_weierstrass`, `mkdvCase3_u{1,2,3,4}_isMKdVPDE`, `mkdvCase3_u{3,4}_profile_periodic` |
| Case (4) system, –, `u₁⁽⁴⁾`–`u₄⁽⁴⁾` (L441–518) | `mkdvCase4_params_satisfy_system`, `mkdvCase4_g₂_eq`, `mkdvCase4_g₃_eq`, `mkdvCase4_weierstrass_isMKdVPDE`, `mkdvCase4_u{1,2,3,4}_eq_weierstrass{Sech,Csch}`, `mkdvCase4_u{1,2,3,4}_isMKdVPDE` |
| Parameter regimes of Figs. 1–3 (L536–582) | `mkdvCase1_fig1{a,b}_nonvacuity`, `mkdvCase4_fig1{c,d}_nonvacuity`, `mkdvCase2_fig2{a,b}_nonvacuity`, `mkdvCase3_fig2{c,d,e,f}_nonvacuity`, `mkdvCase2_fig3{a,b}_nonvacuity`, `mkdvCase3_fig3{c,d}_nonvacuity` |

Figures 1–3 (`SD40.tex:536–582`) are illustrative 3D solution-profile plots for specific numerical parameter tuples; each plotted parameter tuple is verified as a smooth, non-constant global solution of `IsMKdVPDE` on `Set.univ` by the corresponding `*_nonvacuity` theorems above.

## Formalization Notes

Two localized, repairable printed formulas in `arXiv:2210.03302v1` (`SD40.tex`) were identified and resolved with formal counterexamples and repaired theorems while verifying all downstream results:

1. **Quadratic first integral for Family 4 (, `SD40.tex:165`, `arXiv:2210.03302v1`)**:
   - The printed identity reads $G^2(\xi) = -\frac{q}{p} + \frac{2r}{p}F(\xi) - \frac{pr^2(p^2+4)}{q(p+2)^2}F^2(\xi)$, with $(p+2)^2$ in the denominator of the quadratic term.
   - `Papers.arxiv_2210_03302.riccatiSol4_quad_printed_counterexample` refutes the printed denominator on a concrete solution (`p = 2, q = 1, r = 1`, `w = degWeierstrassSec (-2)` at `ξ = 0`, where `IsWeierstrassODE` holds and all denominators are nonzero, yet the printed formula evaluates to `0 = -5/16`).
   - `Papers.arxiv_2210_03302.riccatiSol4_quad` proves the sharp repaired identity with denominator $q(p^2+2)^2$, which matches the denominator actually used by the author in Section 3 Case (4) (`SD40.tex:447–460`), so all downstream Case (4) results (– and `u₁⁽⁴⁾`–`u₄⁽⁴⁾`) hold unmodified.

2. **Three `β b₁`-coefficients in the Section 3 Case (3) algebraic system (`SD40.tex:383–396`, `arXiv:2210.03302v1`)**:
   - In the seven-equation polynomial-coefficient system obtained by substituting , , and  into , three `β b₁`-terms coming from `G'''` have misprinted numerical factors:
     - `F¹ G⁰` (`SD40.tex:384`): prints `-2 β b₁ p r q` instead of `-β b₁ p r q`;
     - `F² G⁰` (`SD40.tex:394`): prints `+6 β b₁ p r²` instead of `+3 β b₁ p r²`;
     - `F³ G⁰` (`SD40.tex:387–388`): prints `-(14 β b₁ p r³ q + 56 β b₁ p r³) / (q + 2)²` instead of `-(12 β b₁ p r³ q + 48 β b₁ p r³) / (q + 2)²`.
   - `Papers.arxiv_2210_03302.mkdvCase3_printed_system_counterexample` exhibits a concrete `IsProjectiveRiccati` solution (`α = 0, β = 1, ω = 0, p = q = r = 1, a₀ = a₁ = 0, b₁ = 1` with `degWeierstrassSec (-1)`) showing all three printed coefficients differ strictly from the exact coefficients of `mkdvODE_poly_identity`.
   - Because the parameter branch  sets `b₁ = 0`, both the exact system (`Papers.arxiv_2210_03302.mkdvCase3_params_satisfy_system`) and the printed system are satisfied by , and all downstream Case (3) solutions (– and `u₁⁽³⁾`–`u₄⁽³⁾`) remain completely valid.

3. **Minor typographical and sign-branch notes (`SD40.tex`, `arXiv:2210.03302v1`)**:
   - In  (`SD40.tex:345`), the second invariant is printed with the label `g_2` rather than `g_3`; both invariants are verified in `mkdvCase2_g₂_eq` and `mkdvCase2_g₃_eq`.
   - In Case (3) (`SD40.tex:429`), the printed formula for `u₂⁽³⁾` carries an overall minus sign relative to direct substitution of  into  (flipping `ε ↔ -ε`); similarly in Case (4) (`SD40.tex:507–515`), `u₂⁽⁴⁾` and `u₄⁽⁴⁾` correspond to `-ε` in  and , and `SD40.tex:506, 512` contain a stray closing parenthesis in `4\cosh^2\xi)+p^2`. Since the mKdV equation is odd in `u` and `ε = ±1` is a free sign parameter, all four formulas in Cases (3) and (4) are verified as exact mKdV solutions.
   - In Case (3), the intermediate projective Riccati parameter `a₁` in  divides by `q + 2`, whereas the simplified Weierstrass solution  and degenerated solutions `u₁⁽³⁾`–`u₄⁽³⁾` are smooth at `q = -2` (used in Fig. 2(c)–(f)); `mkdvCase3_weierstrass_isMKdVTravelingWaveODE` verifies  directly for all `q ∈ ℝ`, covering `q = -2` without restriction.
