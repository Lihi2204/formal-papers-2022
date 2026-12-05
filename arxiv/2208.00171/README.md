# `arxiv-2208.00171`: Klein–Gordon Particles in Gödel-Type Som–Raychaudhuri Cosmic String Spacetime

This Lean 4 formalization faithfully translates the sound definitions, Lorentzian geometry, radial Klein–Gordon reductions, PSLET perturbation theory, and illustrative exact models of Omar Mustafa (`arXiv:2208.00171v1`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), while **refuting** the literal Section 3 quantization claims `Eqs. (Heun6-1)` and `(Heun6)` (`Papers.arxiv_2208_00171.heun6_1_false`, `Papers.arxiv_2208_00171.heun6_false`) and omitting conditional wrappers for downstream claims strictly depending on them (see [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Klein-Gordon particles in G\"odel-type Som-Raychaudhuri cosmic string spacetime and the phenomenon of spacetime associated degeneracies*
- **Author(s)**: Omar Mustafa
- **Copyright**: Copyright © 2022 Omar Mustafa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.00171 (`arXiv:2208.00171v1`); DOI: https://doi.org/10.1088/1402-4896/aca72b; Phys. Scr. 98 (2023) 015302
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Refuted Key Results

Two literal Section 3 identities of `arXiv:2208.00171v1` are false under all standing and local hypotheses of Section 3 and are formally disproved in [`SomRaychaudhuriHeun.lean`](Papers/arxiv_2208_00171/SomRaychaudhuriHeun.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Proposition 37 (main.tex:549): refuted by `Papers.arxiv_2208_00171.heun6_1_false` (literal Section 3 Equation `(37)`, , `arXiv:2208.00171v1`; see [Formalization Notes](#formalization-notes)).
- Proposition 38 (main.tex:555): refuted by `Papers.arxiv_2208_00171.heun6_false` (literal Section 3 Equation `(38)`, , `arXiv:2208.00171v1`; see [Formalization Notes](#formalization-notes)).

Downstream results not formalized (depend on refuted `Eqs. (Heun6-1)`, `(Heun6)`): any general nonzero-$(a, b)$ massive Cornell energy quantization formula claiming to follow from `(Heun6-1)` and `(Heun6)`, as well as treating Eq. `(40)` as a valid eigenvalue formula for the $a = 0, \Omega = 0, b \neq 0$ KG-Coulomb problem (see [Formalization Notes](#formalization-notes)). All sound Section 5 models (`a = b = 0` quasi-free oscillator in §5.2, $\Omega = 0$ KG-Coulomb in §5.3, and $m = 0$ Cornell in §5.4) are independent of `(Heun6)` and are proved in full.

## Standing-Hypothesis Non-Vacuity & Sharp Repair

- Non-vacuity witness: `Papers.arxiv_2208_00171.section3_standing_hypotheses_nonvacuous` exhibits an explicit smooth $L^2((0,\infty))$ polynomial radial solution of `Eq. (Heun1)` satisfying all Section 3 standing and local hypotheses (`IsHeun3PolynomialSolution`, with $0 < \alpha < 1$, $\Omega \neq 0$, $m > 0$, $a \neq 0$, $b \neq 0$).
- Sharp repair & `(Heun7)` breakdown: `Papers.arxiv_2208_00171.heun3_polynomial_necessary_condition` recovers the exact $-a^2 m^2 / \tilde{\Omega}^2$ shift in $\Lambda$ and $n_r = 0$ constraint, while `heun6_collapse_at_zero_a_zero_Omega` (using the desingularized `heunOmegaTilde` frequency and the punctured $\Omega \to 0$ limit for $\alpha \neq 0$, $E \neq 0$), `heun7_coulomb_counterexample`, and `kgCoulomb_heun7_mismatch` formalize the breakdown of `(Heun7)` for KG-Coulomb. See [Formalization Notes](#formalization-notes).

---

## Module Architecture

All declarations sit inside `namespace Papers.arxiv_2208_00171` and are authored under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or open-conjecture hypotheses:

| Module | Paper Section | Key Formalized Content |
| :--- | :--- | :--- |
| [`Metrics.lean`](Papers/arxiv_2208_00171/Metrics.lean) | Section 1 (`Eqs. (1)–(5)`) | Gödel-type, Som–Raychaudhuri, and trivial Gödel metric matrices, inverses, determinants, $\tilde{\mu} \to 0$ limit, critical radius $r_c$ (`godelType_prose_lt_abs_counterexample`), and `trivialGodelMetric` (`IsLorentzianMetric`, `TimeOrientation`, `¬ IsCausalSpacetime`). |
| [`SomRaychaudhuriCausality.lean`](Papers/arxiv_2208_00171/SomRaychaudhuriCausality.lean) | Section 1 (`Eq. (Som metric)`) | Smooth Lorentzian $(3, 1)$ spacetime `srManifold := ℝ × ℝ_{>0} × AddCircle (2π) × ℝ`, `somRaychaudhuriMetric`, `somRaychaudhuriTimeOrientation`, chronological safety for $\Omega = 0$ and $r < 1/|\Omega|$, and closed future-pointing timelike curves for $\Omega \neq 0$. |
| [`TrivialGodelOscillator.lean`](Papers/arxiv_2208_00171/TrivialGodelOscillator.lean) | Sections 2.1–2.2 (`Eqs. (KG-eq)–(Energy eq)`) | KG-oscillator I & II 4D PDE plane-wave reductions, scaled Hermite (`Real.harmonicOscillatorEigenfun`) and confluent hypergeometric (`Complex.kummerM`) eigenfunctions, exact energies, $\alpha < 0$ counterexample & sharp $|\alpha|$ repair, and $\eta = 0$ collapse. |
| [`SomRaychaudhuriHeun.lean`](Papers/arxiv_2208_00171/SomRaychaudhuriHeun.lean) | Section 3 (`Eqs. (EM-KG eq)–(Heun7)`) | Gauge-covariant 4D Klein–Gordon operator `kgCovariantOp`, radial reduction to `pdmKG1Residual` / `heun1Residual`, correspondence with `ODE.IsBiconfluentHeunODESolOn`, `a = b = 0` Kummer/Laguerre solutions, refutations `heun6_1_false`/`heun6_false`, sharp repair, and `(Heun7)` Coulomb breakdown. |
| [`PSLET.lean`](Papers/arxiv_2208_00171/PSLET.lean) | Section 4 & Appendix (`Eqs. (D-dimensional Schrodinger)–(L2)`, `(alpha 1)–(e's & d's)`) | Shifted-$\ell$ change of variables, $O(t^5)$ expansion (`rpow_neg_two_sub_poly4_isBigO`), perturbation grouping, exact harmonic oscillator and 2D Coulomb solvability ($E_1 = E_2 = E_3 = 0$), and Appendix/Cornell counterexamples. |
| [`PSLETBasis.lean`](Papers/arxiv_2208_00171/PSLETBasis.lean) | Section 4 & Appendix | Scaled Hermite orthonormal basis `psletBasis`, $\mathbb{Z}$-indexed Fock kets, position ladder identities, and diagonal/vanishing $x^p$ moments. |
| [`PSLETPerturbation.lean`](Papers/arxiv_2208_00171/PSLETPerturbation.lean) | Section 4 & Appendix (`Eqs. (P8)–(P11)`, `(alpha 1)–(alpha2)`) | Explicit 4th-order Rayleigh–Schrödinger Fock-space perturbation state `psletPertState`, orthogonality, exact energy coefficients $\alpha_1, \alpha_2$, and $O(t^5)$ ODE residual proof. |
| [`IllustrativeModels.lean`](Papers/arxiv_2208_00171/IllustrativeModels.lean) | Sections 5.1–5.3 (`Eqs. (1D PSLET)–(Exact KG Coulomb energies)`) | 1D PSLET oscillator match; quasi-free SR oscillator `(HO1) ↔ (HO3)`, $L^2((0,\infty))$ Laguerre eigenstates solving 4D `kgCovariantOp`, and STAD symmetry; $\Omega = 0$ KG-Coulomb $r_0$ repair, $m\beta_2 < 0$ bound eigenstates, Hardy $m\beta_2 \ge 0$ nonexistence, and `(Heun7)` mismatch. |
| [`CornellMasslessModels.lean`](Papers/arxiv_2208_00171/CornellMasslessModels.lean) | Section 5.4 (`Eqs. (massless KG1)–(massless 9)`) | Massless Cornell reduction, $D = 2$ PSLET exactness, fixed-point branches $N_\pm(E)$, existence/uniqueness for $k_z^2 + 2\beta_1\beta_2 \ge 0$, negative-discriminant counterexamples, $L^2((0,\infty))$ Laguerre eigenstates solving 4D `kgCovariantOp`, and STAD symmetry. |
| [`../arxiv-2208.00171.lean`](Papers/arxiv_2208_00171/) | All | Root module importing and re-exporting all nine submodules. |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via scoped `lake build`, `lake exe runLinter --no-build`, and `lake exe module-system`.

## Formalization Notes

This document records the discrepancies observed between the compiled text of Omar Mustafa, *"Klein-Gordon particles in Gödel-type Som-Raychaudhuri cosmic string spacetime and the phenomenon of spacetime associated degeneracies"* (`arXiv:2208.00171v1`, `main.tex`), and the formal proofs verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Refuted Key Results: Section 3 (`Eqs. (Heun6-1)` and `(Heun6)`)

- **Compiled source location**: `main.tex:549-558` (`Eq. (Heun6-1)` and `Eq. (Heun6)` in `arXiv:2208.00171v1`), plus the downstream collapse `Eq. (Heun7)` (`main.tex:577-582`).
- **Source statement**: After writing the biconfluent Heun radial ansatz (`Eq. (Heun3)`) for the massive Cornell Lorentz scalar potential $S(r) = a r + b/r$ in Eq. `(Heun1)`, the text imposes the harmonic-oscillator truncation condition `(Heun4-1)` on Eq. `(Heun3)` to assert that a degree-$2n_r$ biconfluent Heun polynomial solution implies
  $$\Lambda = 2 |\Omega E| \sqrt{1 + \frac{a^2}{\Omega^2 E^2}}\,\bigl(2 n_r + |\mathcal{L}| + 1\bigr)$$
  (`Eq. (Heun6-1)`) and the corresponding energy equation `Eq. (Heun6)`.
- **Mathematical discrepancy**: In the transformed biconfluent Heun differential equation for `Eq. (Heun1)`, the constant term involves $\grave{\gamma} = (a^2 m^2 + \Lambda \tilde{\Omega}^2) / \tilde{\Omega}^3 = \Lambda/\tilde{\Omega} + a^2 m^2/\tilde{\Omega}^3$, rather than $\Lambda / |\Omega E|$ alone. Consequently, for $a \neq 0$ and $m \neq 0$, a nonzero polynomial solution of degree $2n_r$ shifts $\Lambda$ by $-a^2 m^2 / \tilde{\Omega}^2$ and requires an additional parameter relation for exact truncation.
- **Formal refutation & non-vacuity witness** (`Papers/arxiv_2208_00171/SomRaychaudhuriHeun.lean`):
  - `Papers.arxiv_2208_00171.section3_standing_hypotheses_nonvacuous`: exhibits an explicit non-degenerate parameter tuple ($\alpha = 1/2 \in (0, 1)$, $\Omega = 2/3 \neq 0$, $m = 25/6 > 0$, $a = 4 \neq 0$, $b = -2 \neq 0$, $\ell = 0$, $k_z = 0$, $E = 9/2 \neq 0$, $n_r = 0$, constant polynomial $P = 1$) satisfying every standing and local hypothesis `IsHeun3PolynomialSolution` (including $C^2$ smoothness, $L^2((0,\infty))$ integrability, and solving `Eq. (Heun1)` pointwise on $(0, \infty)$).
  - `Papers.arxiv_2208_00171.heun6_1_false` and `Papers.arxiv_2208_00171.heun6_false`: refute `Eq. (Heun6-1)` and `Eq. (Heun6)` under standard Lean axioms using the same genuine radial solution (where $\Lambda = 170/9$ while the claimed formula evaluates to $30$).
  - **Sharp repair**: `Papers.arxiv_2208_00171.heun3_polynomial_necessary_condition` proves for any nonzero polynomial solution $P$ that
    $$\Lambda = 2 \tilde{\Omega}\,(\deg P + |\mathcal{L}| + 1) - \frac{a^2 m^2}{\tilde{\Omega}^2},$$
    together with the $n_r = 0$ parameter constraint $(2|\mathcal{L}| + 1) a m + 2 b m \tilde{\Omega} = 0$ when $P = 1$.
  - **Related `(Heun7)` collapse**: `Papers.arxiv_2208_00171.heun6_collapse_at_zero_a_zero_Omega` verifies both the desingularized collapse of `Eq. (Heun6)` at $a = 0, \Omega = 0$ (via `heunOmegaTilde 0 E 0`, for $\alpha \neq 0$) and the punctured $(\Omega, a) \to (0, 0)$ and $\Omega \to 0$ ($\Omega \neq 0$, $E \neq 0$) limits to `Eq. (Heun7)` ($E^2 - (k_z^2 + m^2) = 0$), while `Papers.arxiv_2208_00171.heun7_coulomb_counterexample` and `Papers.arxiv_2208_00171.kgCoulomb_heun7_mismatch` confirm its failure for the 2D Klein–Gordon Coulomb problem ($a = 0, \Omega = 0, b \neq 0$), a limitation also noted qualitatively at `main.tex:583-585, 996-1000`.
- **Downstream results not formalized (depend on refuted `Heun6-1`, `Heun6`)**: any general nonzero-$(a, b)$ massive Cornell energy quantization formula claiming to follow from `Eqs. (Heun6-1)` and `(Heun6)` (as well as treating `Eq. (Heun7)` as a valid eigenvalue formula for $a = 0 = \Omega, b \neq 0$). By contrast, the sound special cases in Section 5 (`a = b = 0` in §5.2, $\Omega = 0$ Coulomb in §5.3, and $m = 0$ Cornell in §5.4) are independent of `(Heun6)` and are formalized in full.

---

### 2. Localized Statement Discrepancies (Repaired with Counterexamples)

1. **Section 1 — Chronologically Safe Region Inequality (`main.tex:123`)**:
   - *Discrepancy*: The prose condition for a chronologically safe region inside the critical radius $r_c = (1/\tilde{\mu}) \operatorname{artanh}(\tilde{\mu}/|\Omega|)$ of the Gödel-type metric `(Godel metric)` is written $\tilde{\mu} < |\Omega|$ rather than $|\tilde{\mu}| < |\Omega|$.
   - *Counterexample*: `Papers.arxiv_2208_00171.godelType_prose_lt_abs_counterexample` (`Metrics.lean`) shows at $\alpha = 1, \Omega = 1, \tilde{\mu} = -2$ that $\tilde{\mu} < |\Omega|$ holds while $g_{\varphi\varphi}(r) > 0$ for all $r > 0$.
   - *Repair*: Replaced by $|\tilde{\mu}| < |\Omega|$ in `godelType_g22_eq_zero_iff` and `godelType_g22_pos_of_abs_ge`.

2. **Section 2.1 — Sign of $\alpha$ in `Eqs. (Sec2a1)` and `(Sec2a2)` (`main.tex:294-321`)**:
   - *Discrepancy*: While Section 1 discusses cosmic string disclination parameters $\alpha > 0$, `Eqs. (Sec2a1)` and `(Sec2a2)` omit an explicit positivity hypothesis when expressing $E_\pm$ linearly in $\alpha$ instead of $|\alpha|$. When $\alpha < 0$, the literal formulas violate the eigenvalue quantization equation `(Exact KG-HO-energies 1)`.
   - *Counterexample*: `Papers.arxiv_2208_00171.trivialGodelOscIEnergy_alpha_neg_counterexample` (`TrivialGodelOscillator.lean`) exhibits $\alpha = -1, m = 1, k_z = 0, n = 0$.
   - *Repair*: `trivialGodelOscIEnergySharp` uses $|\alpha|$ for all $\alpha \neq 0$ (`trivialGodelOscIEnergySharp_quantization_iff`), while `trivialGodelOscIEnergy_quantization_iff` proves the paper's `Eqs. (Sec2a1)`–`(Sec2a2)` under $\alpha > 0$.

3. **Section 4 & Appendix — PSLET Expansion, Cornell Specialization, and Perturbation Coefficients (`main.tex:643, 666, 755-764, 1190, 1205, 1213-1219`)**:
   - *Inverse-square cubic sign* (`Eqs. (P3), (P6)`, `main.tex:643, 666`): the expansion of $(1 + x/\breve{\ell}^{1/2})^{-2}$ prints $+4 x^3 / \breve{\ell}^{3/2}$ instead of $-4 x^3 / \breve{\ell}^{3/2}$. Refuted by `rpow_neg_two_paper_counterexample`; repaired by `inv_one_add_sq_sub_poly4` and `rpow_neg_two_sub_poly4_isBigO` (`PSLET.lean`).
   - *Cornell `L2` powers & `omega1` frequency* (`Eqs. (omega1), (L2)`, `main.tex:755-764`): `(L2)` prints $\tilde{\Omega}^2 r_\circ^4 + a m r_\circ^4 - b m r_\circ^2$ instead of $\tilde{\Omega}^2 r_\circ^4 + a m r_\circ^3 - b m r_\circ$, and `(omega1)` writes $\tilde{\Omega} = \Omega E$ omitting $+a^2$ from `(Heun2)`. Refuted by `psletCornell_paper_counterexamples`; repaired by `psletCornell_L2_and_omega1` (`PSLET.lean`).
   - *Appendix $\varepsilon_{1,2}$, $\delta_{1,2,3,4,6}$, and $\alpha_2$ misprints* (`main.tex:1190, 1205, 1213-1219`):
     - The Appendix prints $\varepsilon_1 = -4\beta$, $\varepsilon_2 = 6\beta$, $\delta_1 = -2(\beta^2 - 1/4)$, $\delta_2 = 3(\beta^2 - 1/4)$, $\delta_3 = -8\beta$, $\delta_4 = 10\beta$ (missing the $+1/2$ shift in $\beta$, which shifts exact formulas by replacing $\beta$ with $\beta + 1/2$ and breaks exact solvability $E_2 = E_3 = 0$ for the harmonic oscillator and 2D Coulomb potentials). Refuted by `psletAppendixBeta_counterexample`, `psletHO_paper_appendix_counterexample`, and `psletCoulomb2D_paper_appendix_counterexample` (`PSLET.lean`).
     - $\delta_6 = 7 + r_\circ^8 V^{(6)}(r_\circ)/(120 Q)$ uses $120 Q$ instead of $6! Q = 720 Q$ (`psletDelta6Paper_counterexample`).
     - Eq. `(alpha2)` (`main.tex:1190`) prints $8(31 + 78k + 78k^2) e_1 e_2 e_4$ instead of $8(31 + 78k + 78k^2) e_1 e_3 e_4$ (`psletAlpha2Paper_counterexample`).
     - *Repair*: `PSLET.lean`, `PSLETBasis.lean`, and `PSLETPerturbation.lean` use the exact coefficients (`psletEps1..4`, `psletDelta1..6`, `psletAlpha1`, `psletAlpha2`), proving both the fourth-order Rayleigh–Schrödinger $O(t^5)$ ODE residual (`psletPert_ode_residual`) and exact higher-order vanishing $E_1 = E_2 = E_3 = 0$ for harmonic oscillator (`psletHO_exact`) and 2D Coulomb (`psletCoulomb2D_exact`) potentials.

4. **Section 5.3 — Sign of Stationary Radius $r_\circ$ in KG-Coulomb (`main.tex:980`)**:
   - *Discrepancy*: For the $\Omega = 0$ Coulomb potential $S(r) = \beta_2 / r$ ($\tilde{\beta}_2 = 2 m \beta_2$), `main.tex:980` prints $r_\circ = 2 \breve{\ell}^2 / \tilde{\beta}_2$. In the attractive bound-state regime $m \beta_2 < 0$, this expression is negative and fails the radial stationarity condition $r_\circ^3 V'(r_\circ)/(2\breve{\ell}^2) = 1$.
   - *Counterexample*: `Papers.arxiv_2208_00171.kgCoulomb_r0_paper_counterexample` (`IllustrativeModels.lean`, at $m = 1, \beta_2 = -1, \breve{\ell} = 1$).
   - *Repair*: $r_\circ = -2 \breve{\ell}^2 / \tilde{\beta}_2 > 0$, used in `kgCoulomb_pslet_exact`.

5. **Section 5.4 — Implicit $N_\pm(E)$ Dependence and Branch Radicand Condition in Massless Cornell (`main.tex:1050-1096`)**:
   - *Discrepancy*: Equations `(massless 5)`–`(massless 9)` treat $N_\pm = \sqrt{1 + \beta_1^2/(\Omega^2 E^2)}\,(2k + |\mathcal{L}| + 1) \pm \tilde{\ell}$ as constant branches and write the quadratic roots `(massless 6)` and `(massless 8)` without requiring $k_z^2 + 2\beta_1 \beta_2 \ge 0$. When $k_z^2 + 2\beta_1 \beta_2 < 0$, a genuine positive solution $E > 0$ of `(massless 2)` can miss the $+\sqrt{\cdot}$ branch in `(massless 6)` (lying instead on $|{\Omega}| N_+ - \sqrt{\cdot}$), and the radicand $\Omega^2 N_+^2 + k_z^2 + 2\beta_1 \beta_2$ can become negative.
   - *Counterexamples*: `cornellMassless_neg_discriminant_branch_counterexample` and `cornellMassless_neg_radicand_counterexample` (`CornellMasslessModels.lean`).
   - *Repair*: `CornellMasslessModels.lean` proves unconditional equivalence between `(massless 2)` and `(massless 5)`/`(massless 7)` (`cornellMassless_quant_iff_quadratic`), full branch equivalence and existence/uniqueness of $E > 0$ and $E < 0$ fixed points when $0 \le k_z^2 + 2\beta_1 \beta_2$ (`cornellMassless_pos_quant_iff_fixedPoint`, `cornellMassless_existsUnique_pos_energy`, `cornellMassless_existsUnique_neg_energy`), and 4D Klein–Gordon eigenstates even in the $k_z^2 + 2\beta_1 \beta_2 < 0$ regime (`cornellMassless_neg_discriminant_kg_eigenstate`).
