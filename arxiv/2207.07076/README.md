# Formalization of Bai–Costea–Zeng (`arXiv:2207.07076`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Existence results for variational-hemivariational inequality systems with nonlinear couplings* by Yunru Bai, Nicușor Costea, and Shengda Zeng (`arXiv:2207.07076v3`, `CNSNS_Revised.tex`).

## Formalization Notes

This note records minor mathematical discrepancies and clarified conventions observed in the v3 manuscript `CNSNS_Revised.tex` (`arXiv:2207.07076v3`) during formalization in `Papers/arxiv_2207_07076/`.

### 1. Domain Restriction in Mosco's Equilibrium Alternative (Theorem 1.1, Section 1)

In the printed statement of Theorem 1.1, $\mathcal{K} \subseteq E$ is a nonempty compact convex subset, $\varphi : E \to (-\infty, \infty]$ is proper, convex, and lower semicontinuous with $D(\varphi) \cap \mathcal{K} \neq \emptyset$, and the first branch of the alternative quantifies over all $y \in E$:
$$g(x_0, y) + \varphi(y) - \varphi(x_0) \ge a \quad \text{for all } y \in E$$
(alongside minor variable-label typos "for each $y \in E$" in item (b), "for each $x \in E$" in item (c), and $h(x_0, x_0) < a$ in the second branch).

When $D(\varphi) \not\subseteq \mathcal{K}$, global quantification over all $y \in E$ does not hold in general. Specifically, on $E = \mathbb{R}$, $\mathcal{K} = [0, 1]$, $\varphi \equiv 0$, $g(x, y) = h(x, y) = y - x$, and $a = 0$, every convexity, semicontinuity, and nonemptiness hypothesis is satisfied and $h(y, y) = 0$ for all $y \in \mathbb{R}$, yet for every $x_0 \in [0, 1]$ choosing $y = -1 \in E \setminus \mathcal{K}$ yields $g(x_0, -1) + \varphi(-1) - \varphi(x_0) = -1 - x_0 < 0$. This counterexample is formalized in `Papers.arxiv_2207_07076.not_mosco_alternative_unrestricted_global`.

Restricting the first branch to $y \in \mathcal{K}$ and the second branch to $y_0 \in D(\varphi) \cap \mathcal{K}$ yields the valid alternative formalized in `Papers.arxiv_2207_07076.mosco_alternative_repaired`. When $D(\varphi) \subseteq \mathcal{K}$ (as in Section 2, where $\varphi(u, \sigma) = \phi(u) + I_K(u) + I_\Lambda(\sigma)$ takes the value $+\infty$ outside $\mathcal{K} = K \times \Lambda$), global quantification over all $y \in E$ holds and is formalized in `Papers.arxiv_2207_07076.mosco_alternative_global_of_dom_subset`.

### 2. Direction Variable in the Partial Clarke Subdifferential Display (Section 1, after Definition 1.7)

In the display defining the partial Clarke subdifferential $\partial_C^k h(x_1, \dots, x_n)$ immediately following Definition 1.7, the duality pairing is written $\langle \xi_k, x_k \rangle \le h^0_{,k}(x_1, \dots, x_k, \dots, x_n; y_k)$ for all $y_k \in E_k$, pairing $\xi_k \in E_k^*$ with the base point $x_k$ instead of the direction variable $y_k$. Matching Definition 1.7, `Papers.arxiv_2207_07076.partialClarkeSubdiff` uses the directional pairing $\langle \xi_k, y_k \rangle$.

### 3. Non-Compact Identity Operator $\gamma_2$ in the Proof of Weak Contact Solvability (Theorem 3.1, Section 3)

In the proof of Theorem 3.1, the text sets $Y := \mathcal{H} = L^2(\Omega; \mathcal{S}^m)$, $Z_2 := L^2(\Omega; \mathcal{S}^m)$, $\gamma_2 : Y \to Z_2$ to be the embedding (identity) operator, and $L \equiv 0$, and then invokes Theorem 2.1, which requires $\gamma_2$ to be a compact linear operator under `(H_0)(iii)`.

For any dimension $m \ge 1$ and any nonempty open domain $\Omega \subseteq \mathbb{R}^m$, the Hilbert space $L^2(\Omega; \mathcal{S}^m)$ is infinite-dimensional, so its identity operator is not compact. This is formalized in `Papers.arxiv_2207_07076.not_isCompactOperator_id_l2OmegaSymm`. Because $L \equiv 0$ and $H \equiv 1$ in the contact application, choosing $Z_2 := \mathbb{R}$ and $\gamma_2 := 0 : Y \to \mathbb{R}$ keeps $L(\gamma_2(\sigma)) = 0$ identical while making $\gamma_2$ a compact linear operator so that Theorem 2.1 applies directly in `Papers.arxiv_2207_07076.exists_weakContactSolution`.

### 4. Inequality Direction in Recovering the Variational Formulation from the Bipotential Formulation (Section 3)

In the remark following the bipotential formulation of Problem `(P)` in Section 3, the text notes that a weak solution $(u, \sigma)$ of the bipotential formulation automatically fulfills the variational formulation of `(P)` and the auxiliary tangential-friction inequality as
$$B(v, \sigma) - B(u, \sigma) \ge (\sigma, \varepsilon(v - u))_{\mathcal{H}}, \quad \forall v \in \mathcal{K}_0,$$
and $0 = j_{,2}^0(x, u_\tau; 0) \le j_{,2}^0(x, u_\tau; u_\tau) + j_{,2}^0(x, u_\tau; -u_\tau)$.

While the auxiliary tangential-friction inequality follows unconditionally from the second inequality of the bipotential formulation and subadditivity of $j_{,2}^0(x, u_\tau; \cdot)$ (`Papers.arxiv_2207_07076.bipVarForm5_of_isWeakContactSolution`), combining the bipotential bound $B(v, \sigma) \ge (\sigma, \varepsilon(v))_{\mathcal{H}}$ with $B(u, \sigma) = (\sigma, \varepsilon(u))_{\mathcal{H}}$ yields $B(v, \sigma) - B(u, \sigma) \ge (\sigma, \varepsilon(v - u))_{\mathcal{H}}$ (`Papers.arxiv_2207_07076.sub_contactCouplingB_ge_inner_of_eq_inner`), which is the *lower* bound on $B(v, \sigma) - B(u, \sigma)$, whereas bounding the first inequality of the bipotential formulation above by the variational formulation requires the reverse upper bound $B(v, \sigma) - B(u, \sigma) \le (\sigma, \varepsilon(v - u))_{\mathcal{H}}$ (equivalently $B(v, \sigma) \le (\sigma, \varepsilon(v))_{\mathcal{H}}$). Under $B(v, \sigma) \le (\sigma, \varepsilon(v))_{\mathcal{H}}$ for all $v \in \mathcal{K}_0$, the variational formulation is recovered in `Papers.arxiv_2207_07076.isVarFor1Solution_of_isWeakContactSolution_of_le_inner`.

### 5. Clarified Geometric Assumptions and Domain Typo in Section 3 (Theorem 3.1 and Hypothesis $(\mathcal{H}_3)$)

In Section 3, the formalization of Theorem 3.1 (`Papers.arxiv_2207_07076.exists_weakContactSolution`) holds for any spatial dimension $m \ge 1$ (generalizing $m \ge 2$) and makes explicit two standard geometric assumptions required for Korn's inequality on the clamped boundary: connectedness of the bounded Lipschitz domain (`IsConnected Ω`, corresponding to the manuscript's "bounded domain") and positive surface measure of the clamped boundary part (`0 < euclideanSurfaceMeasure Ω Γ₁`). Additionally, in hypothesis $(\mathcal{H}_3)$ (`Papers.arxiv_2207_07076.CondH3`), the friction superpotential $j(x, \cdot)$ acts on the tangential displacement $\mathbf{u}_\tau \in \mathbb{R}^m$; the formalization corrects the minor printed domain typo in $(\mathcal{H}_3)$ from $\mathbb{R}$ to $\mathbb{R}^m$.

## Source & Attribution

- **Title**: *Existence results for variational-hemivariational inequality systems with nonlinear couplings*
- **Author(s)**: Yunru Bai, Nicușor Costea, Shengda Zeng
- **Copyright**: Copyright © 2022 Yunru Bai, Nicușor Costea, Shengda Zeng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.07076 (`arXiv:2207.07076v3`); DOI: https://doi.org/10.1016/j.cnsns.2024.108026; *Communications in Nonlinear Science*, Volume 134, 2024, 108026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source manuscript. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, propositions, lemmas, and theorems in Sections 1–3 of `CNSNS_Revised.tex` (`arXiv:2207.07076v3`) are formalized inside `namespace Papers.arxiv_2207_07076` and verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero custom axioms.

## Module Structure

- `Papers/arxiv_2207_07076.lean`: top-level module importing all formalization components.
- `Papers/arxiv_2207_07076/Preliminaries.lean` (Section 1): coupled variational-hemivariational and quasi-hemivariational inequality system (1.1) (`IsCoupledVHVISolution`), multifunction operations, $\beta$-relaxed dissipative and monotone operators, hemicontinuity, Gâteaux differentiability (`gateaux_convex_tfae`, Proposition 1.1), convex subdifferentials, Fenchel conjugacy (Proposition 1.2), bipotentials, partial Clarke generalized derivatives and subdifferentials (Propositions 1.3–1.4), and Mosco's equilibrium alternative (Theorem 1.1: `mosco_alternative_repaired`, `mosco_alternative_global_of_dom_subset`, and the counterexample `not_mosco_alternative_unrestricted_global`).
- `Papers/arxiv_2207_07076/Existence.lean` (Section 2): structural hypotheses `(H_0)`, `(H_B)`, `(H_F^1)`–`(H_F^3)`, `(H_G^1)`–`(H_G^3)`, `(H_0')`, and coercivity `(C)`; existence on bounded closed convex sets (`exists_coupledVHVI_bounded_case1` for Lemma 2.1 and `exists_coupledVHVI_bounded` covering all cases of Lemma 2.2); and existence on unbounded closed convex sets in reflexive Banach spaces (`exists_coupledVHVI` for Theorem 2.1).
- `Papers/arxiv_2207_07076/ContactFormulation.lean` (Section 3): Hilbert space identifications for vector and symmetric-tensor $L^2$ spaces (`piLp2EquivLpEuclid`, `symmStrainToL2SymmL`), symmetric-tensor Green formula (3.1) (`green_formula_h1Symm`), compact partial boundary and tangential traces (`contactTraceL`, `normalTraceL`, `tangentialTraceL`), and closed convexity of the admissible displacement cone `admissibleDispSet` ($\mathcal{K}_0$) and admissible stress set `contactAdmissibleStressSet` ($\Theta(w)$).
- `Papers/arxiv_2207_07076/ContactMechanics.lean` (Section 3): boundary partitions (`IsContactBoundaryPartition`), hypotheses $(\mathcal{H}_1)$–$(\mathcal{H}_3)$ (`CondH1`, `CondH2`, `CondH3`), separable constitutive bipotential `contactBipotential` and coercive coupling functional `contactCouplingB`, classical contact problem `(P)` (`IsClassicalContactSolution`, equations (3.2)–(3.7)), variational formulation (`IsVarFor1Solution`), bipotential formulation (`IsWeakContactSolution`), derivation of the variational formulation from `(P)` (`isVarFor1Solution_of_isClassicalContactSolution`), and variational-bipotential implications (`mem_contactAdmissibleStressSet_and_isWeakContactSolution_of_isVarFor1Solution`, `sub_contactCouplingB_ge_inner_of_eq_inner`, `bipVarForm5_of_isWeakContactSolution`, `isVarFor1Solution_of_isWeakContactSolution_of_le_inner`).
- `Papers/arxiv_2207_07076/ContactExistence.lean` (Section 3): Aubin–Clarke boundary friction estimate (`aubin_clarke_contact_estimate`), verification of `(H_0')` and `(C)`, nonemptiness of `contactAdmissibleStressSet` via Korn's first clamped inequality and geometric Hahn–Banach separation (`nonempty_contactAdmissibleStressSet`), weak solvability of the contact mechanics problem (`exists_weakContactSolution` for Theorem 3.1), and non-compactness of the identity operator on $L^2(\Omega; \mathcal{S}^m)$ (`not_isCompactOperator_id_l2OmegaSymm`).

## Notes on Formalization

Minor statement discrepancies and clarified conventions identified during formalization (domain restriction in Mosco's equilibrium alternative, direction pairing in the partial Clarke subdifferential display, replacing the non-compact identity operator $\gamma_2$ on $L^2(\Omega; \mathcal{S}^m)$ with $\gamma_2 = 0 : Y \to \mathbb{R}$ when $L \equiv 0$, the inequality direction in recovering the variational formulation from the bipotential formulation, explicit Section 3 connectedness and positive clamping-measure assumptions, and the $\mathbb{R} \to \mathbb{R}^m$ domain typo fix in $(\mathcal{H}_3)$) are documented in `## Formalization Notes`.
