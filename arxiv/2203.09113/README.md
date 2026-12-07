# Formalization of `arXiv:2203.09113v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Weishi Liu and Hamid Mofidi, *Local Hard-Sphere Poisson-Nernst-Planck Models for Ionic Channels with Permanent Charges* (`arXiv:2203.09113v1`).

## Formalization Notes

This section records verified mathematical discrepancies found in the compiled LaTeX source `main.tex` of Weishi Liu and Hamid Mofidi, *Local Hard-Sphere Poisson-Nernst-Planck Models for Ionic Channels with Permanent Charges* (`arXiv:2203.09113v1`), under all standing and local paper hypotheses. Each entry gives a public standard-Lean-axioms counterexample refuting the literal printed statement and cites the corresponding sharp amended theorem in `Papers.arxiv_2203_09113`.

---

### 1. Proposition 3.6 (`main.tex:871` and `main.tex:897`) — Omitted $+ Q$ in the sign factors of $u_0^{a,m}$ and $u_0^{b,m}$

- **Printed statement (`arXiv:2203.09113v1`, Eq. (3.20) at `main.tex:871` and Eq. (3.21) at `main.tex:897`)**: On $[a, b]$ with permanent charge $Q$, the formulas for $u_0^{a,m}$ (on $W^s(\mathscr{Z}_2)$) and $u_0^{b,m}$ (on $W^u(\mathscr{Z}_2)$) are printed with sign factors $\operatorname{sgn}(z_1 c_{10}^a + z_2 c_{20}^a)$ and $-\operatorname{sgn}(z_1 c_{10}^b + z_2 c_{20}^b)$, omitting the $+ Q$ term.
- **Mathematical cause**: Along a $d = 0$ heteroclinic fast orbit approaching $\phi_0^*$, the sign of $u_0 = \phi'(0)$ is determined by $\phi_0^* - \phi_0^{a/b}$ (for $W^s$) and $\phi_0^{b} - \phi_0^*$ (for $W^u$). Since $\Phi \mapsto z_1 c_{10} e^{z_1(\phi_0 - \Phi)} + z_2 c_{20} e^{z_2(\phi_0 - \Phi)} + Q$ is strictly decreasing and vanishes at $\phi_0^*$, the sign of $\phi_0^* - \phi_0$ equals $\operatorname{sgn}(z_1 c_{10} + z_2 c_{20} + Q)$, not $\operatorname{sgn}(z_1 c_{10} + z_2 c_{20})$. Whenever $z_1 c_{10} + z_2 c_{20}$ and $z_1 c_{10} + z_2 c_{20} + Q$ have opposite signs, the printed sign has the wrong polarity and admits no $d = 0$ heteroclinic orbit to $\mathscr{Z}_2$.
- **Counterexamples**: `Papers.arxiv_2203_09113.propHSab_part1_u0_literal_counterexample` and `Papers.arxiv_2203_09113.propHSab_part2_u0_literal_counterexample` in `Papers/arxiv_2203_09113/BoundaryLayers.lean` (concrete witness $z_1 = 1, z_2 = -1, \lambda = 1, Q = 2, \phi_0 = 0, c_{10} = 1, c_{20} = 2$).
- **Adjusted formulations**: `Papers.arxiv_2203_09113.propHSab_part1` and `Papers.arxiv_2203_09113.propHSab_part2` in `Papers/arxiv_2203_09113/BoundaryLayers.lean`, using $\operatorname{sgn}(z_1 c_{10}^a + z_2 c_{20}^a + Q)$ and $-\operatorname{sgn}(z_1 c_{10}^b + z_2 c_{20}^b + Q)$.

---

### 2. Lemma 3.8 (Eq. (3.31), `main.tex:1131–1140`) — Omitted $O(Q^2)$ logarithmic term and doubled $Q^2 T_0 y^*$ coefficient

- **Printed statement (`arXiv:2203.09113v1`, `main.tex:1137–1138`)**: While the explicit formulas for $\phi_1(y)$ and $c_{11}(y)$ in Lemma 3.8 are exact, the displayed first-order total-flux equation Eq. (3.31) writes
  $$- \frac{2\lambda z_2 T_0 y^*}{z_1 - z_2} Q^2$$
  and omits the $O(Q^2)$ logarithmic term $\frac{2\lambda Q^2}{z_1 (z_1 - z_2)} (\ln \sigma(y^*) - \ln \sigma^{a,m})$.
- **Mathematical cause**: Solving the Appendix identity for $\phi_1(y)$ (`main.tex:1645–1650`) for $T_1 S_1(y^*)$ multiplies the line $- \frac{2\lambda Q}{z_1 z_2} (\ln \sigma(y) - \ln \sigma^{a,m} - z_1 z_2 T_0 y) - \lambda T_0 y Q$ by $\frac{z_2 Q}{z_1 - z_2}$, which contributes $+\frac{2\lambda Q^2}{z_1(z_1 - z_2)} (\ln \sigma(y^*) - \ln \sigma^{a,m}) - \frac{\lambda z_2 T_0 y^*}{z_1 - z_2} Q^2$. Note that Section 3.4 (`main.tex:1335–1337`) truncates this relation to $O(Q^2)$ and Section 4 expands only to first order in $Q$, so downstream Section 4 results are unaffected by the $O(Q^2)$ discrepancy.
- **Counterexample**: `Papers.arxiv_2203_09113.lemma_2slow1st_eq70J1_literal_counterexample` in `Papers/arxiv_2203_09113/MiddleSlowFirst.lean`.
- **Adjusted formulations**: `Papers.arxiv_2203_09113.midT1_equation_repaired` and `Papers.arxiv_2203_09113.lemma_2slow1st_existsUnique` in `Papers/arxiv_2203_09113/MiddleSlowFirst.lean`.

---

### 3. Proposition 3.9(i) (`main.tex:1188`) — Extraneous minus sign in $u_0^{b,r}$

- **Printed statement (`arXiv:2203.09113v1`, `main.tex:1188`)**: On the stable manifold $W^s(\mathscr{Z}_3)$ at $x = b^+$ ($Q = 0$), the formula for $u_0^{b,r}$ is printed with a leading minus sign: $- \operatorname{sgn}(z_1 c_{10}^b + z_2 c_{20}^b) \sqrt{\cdots}$.
- **Mathematical cause**: As on the stable manifold $W^s(\mathscr{Z}_1)$ at $x = 0$ in Proposition 3.2(i) (`main.tex:513`), forward-time ($\xi \to +\infty$) trajectories on $W^s(\mathscr{Z}_3)$ have $u_0^{b,r} = +\operatorname{sgn}(z_1 c_{10}^b + z_2 c_{20}^b) \sqrt{\cdots}$ (with a plus sign, opposite to the unstable-manifold sign for $u_0^r$ in part (ii)).
- **Counterexample**: `Papers.arxiv_2203_09113.propHSb1_part1_u0_literal_counterexample` in `Papers/arxiv_2203_09113/BoundaryLayers.lean` (concrete witness $z_1 = 1, z_2 = -1, \lambda = 1, \phi_0^b = 0, c_{10}^b = 2, c_{20}^b = 1$).
- **Formalization**: `Papers.arxiv_2203_09113.propHSb1_part1` in `Papers/arxiv_2203_09113/BoundaryLayers.lean`.

---

### 4. Lemma 3.10 (`main.tex:1245`) — Extraneous factor $z_1(z_1 - z_2)$ in $\phi_0(x)$

- **Printed statement (`arXiv:2203.09113v1`, `main.tex:1245`)**: The zeroth-order slow potential on $[b, 1]$ is printed as
  $$\phi_0(x) = \phi_0^{b,r} - \frac{z_1(z_1 - z_2)(\phi_0^{b,r} - \phi_0^r)}{\ln c_{10}^{b,r} - \ln c_{10}^r}(\ln c_{10}^{b,r} - \ln c_{10}(x)).$$
- **Mathematical cause**: Evaluating the printed expression at $x = 1$ gives $\phi_0^{b,r} - z_1(z_1 - z_2)(\phi_0^{b,r} - \phi_0^r)$, which fails the right boundary condition $\phi_0(1) = \phi_0^r$ whenever $z_1(z_1 - z_2) \neq 1$ and $\phi_0^{b,r} \neq \phi_0^r$ (compare the correct coefficient without $z_1(z_1 - z_2)$ in Lemma 3.3, Eq. (3.12), `main.tex:669`).
- **Counterexample**: `Papers.arxiv_2203_09113.lemma_3zeroth_literal_counterexample` in `Papers/arxiv_2203_09113/OuterSlowLayers.lean`.
- **Formalization**: `Papers.arxiv_2203_09113.lemma_3zeroth_existsUnique` in `Papers/arxiv_2203_09113/OuterSlowLayers.lean`.

---

### 5. Theorem 4.1 (`main.tex:1475–1482`) — Four printed inaccuracies in the qualitative sign claims for $J_{11}$

Theorem 4.1 summarizes the affine formula $J_{11}(V, Q) = (M_{00} + M_{01}(V) Q) / H(a)$ from Section 4 (`main.tex:1404–1462`) under symmetric valences $z_2 = -z_1$. Four literal printed claims fail under the standing assumptions ($z_1 > 0$, $\lambda > 0$, $H(a) > 0$, $0 < \alpha < \beta < 1$, $l, r > 0$, $l \neq r$):

1. **Omitted $1 / H(a)$ factor at $Q = 0$ (`main.tex:1475`)**: The theorem prints $J_{11} = J_{11,0} = M_{00}$ instead of $J_{11,0} = M_{00} / H(a)$ from the zero-current expansion in Section 4 (`main.tex:1404`), which fails whenever $H(a) \neq 1$ (and $l \neq r$).
   - **Counterexample**: `Papers.arxiv_2203_09113.thm41_literal_Q0_missing_Ha_counterexample` in `Papers/arxiv_2203_09113/ZeroCurrentEffects.lean`.
2. **Sign reversal for $Q < 0$ (`main.tex:1475`)**: The theorem claims $\partial J_{11} / \partial V < 0$ for "non-zero small permanent charges $Q$". Because $\partial J_{11} / \partial V = (Q / H(a)) \, \partial M_{01} / \partial V$, whenever $\partial M_{01} / \partial V < 0$ every $Q < 0$ (however small) yields $\partial J_{11} / \partial V > 0$.
   - **Counterexample**: `Papers.arxiv_2203_09113.thm41_literal_negQ_sign_counterexample` in `Papers/arxiv_2203_09113/ZeroCurrentEffects.lean`.
3. **Non-global negativity of $\partial M_{01} / \partial V$ even for $Q > 0$ (`main.tex:1475`)**: While $\partial M_{01} / \partial V \to -2 \alpha (\lambda + 1) l (\beta - \alpha)(1 - (\beta - \alpha)) / z_1 < 0$ as $r \to l$ (`M01Slope_tendsto_near_equal_conc`, `M01Slope_neg_near_equal_conc`), the slope $\partial M_{01} / \partial V$ is not negative over all valid parameters: at $z_1 = 1$, $\lambda = 1$, $l = 1$, $r = e^6$, $\alpha = 1/100$, $\beta = 1/50$, $H(a) = 1/100$, one has $\partial M_{01} / \partial V > 0$ and hence $\partial J_{11} / \partial V > 0$ for every $Q > 0$.
   - **Counterexample**: `Papers.arxiv_2203_09113.thm41_literal_dM01_dV_pos_counterexample` in `Papers/arxiv_2203_09113/ZeroCurrentEffects.lean`.
4. **Sign of the critical potential $V^c$ (`main.tex:1477–1480`)**: Even when $Q > 0$ and $\partial M_{01} / \partial V < 0$, the unique root $V^c = -M_{01}(0) / (\partial M_{01}/\partial V)$ satisfies $V^c < 0 \iff M_{01}(0) < 0$, and is not always negative: at $\lambda = 1$ one has $M_{01}(0) = 0$ and $V^c = 0$, while at $z_1 = 1$, $\lambda = 1/2$, $l = e$, $r = 1$, $\alpha = 1/4$, $\beta = 3/4$ one has $V^c > 0$. In both regimes no $V^c < 0$ separates $\partial J_{11} / \partial Q > 0$ from $\partial J_{11} / \partial Q < 0$.
   - **Counterexample**: `Papers.arxiv_2203_09113.thm41_literal_Vc_nonneg_counterexample` in `Papers/arxiv_2203_09113/ZeroCurrentEffects.lean`.
- **Adjusted formulation and non-vacuity**: `Papers.arxiv_2203_09113.theorem_4_1_repaired`, `Papers.arxiv_2203_09113.M01Slope_tendsto_near_equal_conc`, `Papers.arxiv_2203_09113.M01Slope_neg_near_equal_conc`, and `Papers.arxiv_2203_09113.theorem_4_1_nonvacuity` (joint witness with $Q > 0$, $\partial M_{01}/\partial V < 0$, and $V^c < 0$ at $z_1 = 1, \lambda = 2, H(a) = 1/4, \alpha = 1/4, \beta = 3/4, l = e, r = 1, Q = 1$) in `Papers/arxiv_2203_09113/ZeroCurrentEffects.lean`.

## Source & Attribution

- **Title**: *Local Hard-Sphere Poisson-Nernst-Planck Models for Ionic Channels with Permanent Charges*
- **Author(s)**: Weishi Liu, Hamid Mofidi
- **Copyright**: Copyright © 2022 Weishi Liu, Hamid Mofidi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.09113 (`arXiv:2203.09113v1`); arXiv math-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, algebraic derivation, lemma, proposition, remark, theorem, and appendix proof in `main.tex` (`arXiv:2203.09113v1`) is formalized in `namespace Papers.arxiv_2203_09113` and exported via `Papers/arxiv_2203_09113.lean`.
- All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms.
- Five source discrepancies in the printed preprint (`arXiv:2203.09113v1`) were identified during formalization (sign typos in Propositions 3.6 and 3.9(i), omitted/miscalculated $O(Q^2)$ terms in Lemma 3.8, Eq. (3.31), an extraneous numerator factor in Lemma 3.10 at `main.tex:1245`, and four printed inaccuracies in Theorem 4.1). For each discrepancy, both a concrete counterexample refuting the literal printed statement and a sharp amended theorem are proved under standard Lean axioms; see `## Formalization Notes` for full details.
- Section 5 (*Conclusion and discussion*) consists of qualitative discussion and open directions for higher-order $Q$-expansions and reversal potentials rather than numbered theorems; the zero-current flux relations summarized there are already established in `ZeroCurrentMatching.lean` and `ZeroCurrentEffects.lean`.

## Module Map

| Module | Source Coverage (`main.tex`) | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2203_09113/Defs.lean` | Section 2, Eqs. (2.2), (2.6)–(2.7), (2.9)–(2.14); Section 3.2, Eqs. (3.18)–(3.19) | `muHS`, `hasDerivAt_muHS_c1`, `hasDerivAt_muHS_c2`, `f1Gen`–`g2Gen`, `f1`–`g2`, `pnp_system_equiv_fg`, `z1_f1_add_z2_f2_pos`, `permCharge`, `slowManifold`, `boundarySet`, `limitingFastField`, `psi1Full`, `psi2Full`, `energyFull`, `H10`–`H60`, `H11`–`H51` |
| `Papers/arxiv_2203_09113/FastSystem.lean` | Section 2, Lemma 2.1; Section 3.1, Lemma 3.1; Section 3.2, Lemma 3.5 | `limitingFastJacobian`, `charpoly_limitingFastJacobian`, `lemma_0nh_normalHyperbolicity`, `limitingFast_firstIntegrals_constOn`, `fastZeroOrder_firstIntegrals`, `fastZeroOrder_firstIntegrals_complete`, `fastFirstOrder_firstIntegrals`, `fastFirstOrder_firstIntegrals_complete`, `fastZeroOrder_Q0_firstIntegrals_complete`, `fastFirstOrder_Q0_firstIntegrals_complete` |
| `Papers/arxiv_2203_09113/BoundaryLayerExpansion.lean` | Section 3 unified equilibrium, energy positivity, and full-$d$ IFT $o(d)$ expansions | `fastEquilFunc`, `existsUnique_fastEquilPhi0`, `fastEquilPhi0Q0`, `fastEnergyRadicand_pos`, `fastPhi1`, `fastZ1C11`, `fastC11`, `fastC21`, `fastU0`, `fastU1`, `fastLayer_ift_expansion` |
| `Papers/arxiv_2203_09113/BoundaryLayerOrbits.lean` | Section 3 heteroclinic fast orbits on $W^s(\mathscr{Z})$ / $W^u(\mathscr{Z})$ and transversality with $B_k$ | `isFastOrbitToSlow`, `fastOrbitToSlow_matching`, `exists_fastOrbitToSlow`, `boundarySet_eq_affine_and_finrank`, `fastManifold_transverse_boundary`, `fastLayer_master` |
| `Papers/arxiv_2203_09113/BoundaryLayers.lean` | Section 3.1, Proposition 3.2; Section 3.2, Proposition 3.6; Section 3.3, Proposition 3.9 | `fastOrbitToSlow_d0_u0_eq`, `IsFastLayerMatch`, `propHS0a_part1`, `propHS0a_part2`, `propHSab_part1`, `propHSab_part2`, `propHSb1_part1`, `propHSb1_part2`, `propHSab_part1_u0_literal_counterexample`, `propHSab_part2_u0_literal_counterexample`, `propHSb1_part1_u0_literal_counterexample` |
| `Papers/arxiv_2203_09113/OuterSlowLayers.lean` | Section 3.1, Eqs. (3.10)–(3.11), (3.15), Lemmas 3.3 and 3.4; Section 3.3, Lemmas 3.10 and 3.11 | `IsOuterSlowZeroSol`, `IsOuterSlowFirstSol`, `outerSlow_four_integrals_zero_a`, `lemma_lem22_existsUnique`, `lemma_1slow1st_existsUnique`, `lemma_3zeroth_existsUnique`, `lemma_3zeroth_literal_counterexample`, `lemma_3slow1st_existsUnique` |
| `Papers/arxiv_2203_09113/MiddleSlowZeroth.lean` | Section 3.2, Eq. (3.25), Remark 3.1, Lemma 3.7, Eqs. (3.28)–(3.30), Remark 3.2 | `remark_midC11_deriv_eq`, `IsMidSlowZeroRescaledSol`, `IsMidSlowZeroSol`, `lemma_LemM0th_existsUnique`, `isMidSlowZero_of_rescaled`, `midIntZ0`, `midSz`, `midS1`–`midS5`, `integral_Z0_eq`, `integral_Sz_eq`, `integral_S1_eq`–`integral_S5_eq` |
| `Papers/arxiv_2203_09113/MiddleSlowFirst.lean` | Section 3.2, Lemma 3.8 (Eq. (3.31)) and Appendix (incl. Remark at line 1625) | `IsMidSlowFirstRescaledSol`, `IsMidSlowFirstSol`, `midC11`, `midPhi1`, `midC11_eq_variation_of_constants`, `midC11_eq_MB2`, `midPhi1_eq_2sB27`, `midT1_equation_repaired`, `lemma_2slow1st_eq70J1_literal_counterexample`, `lemma_2slow1st_existsUnique` |
| `Papers/arxiv_2203_09113/ZeroCurrentMatching.lean` | Section 3.4 matching conditions; Section 4 zero-current matching and expansion formulas (`main.tex:1404–1462`) | `matching_u1_a`, `matching_u1_b`, `zeroCurrent_relations`, `matching_zeroI_outer_fluxes`, `matching_zeroI_midC11`, `matching_zeroI_midPhi1`, `Q0_totalFlux_identities`, `Q0_current_identity`, `M00`, `M20`, `M01`, `zeroCurrentJ11`, `M01_eq_affine`, `hasDerivAt_zeroCurrentJ11_V`, `hasDerivAt_zeroCurrentJ11_Q`, `M01Intercept_eq_one_sub_lam_mul`, `M01Slope_eq_simplified` |
| `Papers/arxiv_2203_09113/ZeroCurrentEffects.lean` | Section 4, Theorem 4.1 (`main.tex:1475–1482`) | `criticalPotential`, `theorem_4_1_repaired`, `M01Slope_tendsto_near_equal_conc`, `M01Slope_neg_near_equal_conc`, `theorem_4_1_nonvacuity`, `thm41_literal_Q0_missing_Ha_counterexample`, `thm41_literal_negQ_sign_counterexample`, `thm41_literal_dM01_dV_pos_counterexample`, `thm41_literal_Vc_nonneg_counterexample` |
| `Papers/arxiv_2203_09113.lean` | Top-level export | Re-exports all ten modules above. |
