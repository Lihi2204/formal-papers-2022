# Formalization of `arXiv:2206.05525`: *Periodic Multivariate Formal Power Series*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free, **standard Lean axioms** Lean 4 (`v4.36.0`, `module` system) formalization of Xue Zhang, *Periodic multivariate formal power series* (`main.tex`, `arXiv:2206.05525v2`).

## Source & Attribution

- **Title**: *Periodic multivariate formal power series*
- **Author(s)**: Xue Zhang
- **Copyright**: Copyright © 2022 Xue Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.05525 (`arXiv:2206.05525`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** The two Section 6 open problems (`main.tex:537–542`, `arXiv:2206.05525v2`) are defined strictly as standard Lean axioms `Prop` predicates (`Papers.arxiv_2206_05525.TwoPeriodicQuadSeriesDivergenceConjecture`, `Papers.arxiv_2206_05525.ComplexPeriodicZeroRadiusConjectureFor`, `Papers.arxiv_2206_05525.ComplexPeriodicZeroRadiusConjecture`) over `Complex.monomialConvDomain`, with conditional implications (`Papers.arxiv_2206_05525.twoPeriodicQuadSeriesDivergenceConjecture_iff_hasZeroConvRadius`, `Papers.arxiv_2206_05525.twoPeriodicQuadDivergence_of_zeroRadiusConjecture`) proved under standard Lean axioms and a joint non-vacuity witness (`Papers.arxiv_2206_05525.twoPeriodicQuadAuto_one_satisfies_conjecture_hyps`).

## Architecture & Module Map

### Upstream `PaperLib` Prerequisites

| Module | Role |
| :--- | :--- |
| `PaperLib/RingTheory/MvPowerSeries/CoordAuto.lean` | Bundled group `MvPowerSeries.CoordAuto σ R`, `jacobianHom`, `linearSection`, `substAlgEquiv`, `baseChangeHom`, total-degree truncation calculus (`truncTotalFamily`, `homogCompFamily`), cutoff identities, and sharpness witnesses |
| `PaperLib/RingTheory/MvPowerSeries/JetGroup.lean` | Congruence filtration `congruenceSubgroup σ R k`, finite-order `JetGroup σ R k`, `jetProj`, `relCongruenceKernel`, `jetGroupOneEquivGL`, polynomial truncation realization & Krull dimension, `coordAutoEquivCompletedGroup`, commutator filtration, abelian quotients `G_{k,m}` (`1 ≤ m < k ≤ 2m`), and `(k, m) = (3, 1)` non-abelian sharpness |
| `PaperLib/LinearAlgebra/Diagonalizable/Basic.lean` | Canonical `Matrix.IsDiagonalizable` API and eigenspace characterization |
| `PaperLib/Analysis/SeveralComplexVariables/MonomialSeries/Abel.lean` | `Complex.monomialConvDomain` for Section 6 |

### Paper Modules (`Papers/arxiv_2206_05525/`)

| Module | Sections Covered | Key Declarations (in `Papers.arxiv_2206_05525`) |
| :--- | :--- | :--- |
| `LinearDiag.lean` | Section 1 / 5.1 prereqs | `isDiagonalizable_of_pow_eq_one`, `isDiagonalizable_of_pow_eq_one_complex`, `substCompIter`, `conj_isDiag_of_pow_eq_one` |
| `OrderRigidity.lean` | Section 1 (, `Remark`), Section 5 (, `Remark`) | `orderOf_eq_orderOf_jacobianHom_of_isAddTorsionFree`, `exists_orderOf_ne_orderOf_jacobianHom_zmod`, `not_two_lt_orderOf_int_of_card_eq_one`, `erratum_sl_int_exists_orderOf_eq_three`, `erratum_two_periodic_deg_three_coeff_odd` |
| `InversionRecurrence.lean` | Sections 2–3 | `homogOneLinearEquivMatrix`, `jetPoly_dim_eq_sum`, `coordAuto_completedGroup_compat`, `periodStep_inv`, `coeff_inv_quadInvAuto_deg_one_to_six`, `univCompPoly`/`univInvPoly`, `homogCompFamily_succ_inv`, `eq_inv_of_recurrence`, `homogCompFamily_substComp_cutoff`, `truncTotalFamily_succ_mul`, `homogCompFamily_succ_mul_comm_of_mem_congruenceSubgroup` |
| `AbelianJetGroups.lean` | Section 4 | `isMulCommutative_relCongruenceKernel_of_lt`, `truncTotalFamily_pow_of_mem_congruenceSubgroup_pred`, `OmegaGroup`, `jetGroupOneFinOneEquivUnits`, `relCongruenceKernelFinOneEvenEquiv`, `relCongruenceKernelFinOneMidEquiv`, `relCongruenceKernelFinOneOddEquiv`, `isMulCommutative_jetGroup_finOne_iff`, `isMulCommutative_jetGroup_finOne_zmod2_iff`, `truncTotalFamily_two_mul_ne_add` |
| `PeriodicConjugacy.lean` | Section 1 (`Theorem`, , `Corollary`), Section 5.1 | `homogCompFamily_succ_substCompIter`, `exists_conj_linearSection_of_isDiagonalizable`, `exists_implicit_functional_eq_of_isDiagonalizable`, `exists_conj_linearSection_complex`, `homogCompFamily_add_pow_eq_zero_of_le`, `orderOf_eq_iff_homogCompFamily_mul_succ`, `not_orderOf_eq_of_isEmpty` |
| `ScalarPolyEngine.lean` | Sections 3, 5.2, 6 infra | `coeff1`, `seriesOfSeq`, `coordAutoOfSeq`, `iterFun`, `orderOf_eq_iff_coeff1_mul_succ`, verified 9-variable sparse polynomial evaluator `evalSeries9`, `periodicScalarSeq`, `existsUnique_periodic_scalar` |
| `PeriodicPolyTables.lean` | Section 5.2 tables | Verified `iterFun` tables for `p = 2` (`a_3..a_{11}`), `p = 3` (`a_4, a_7, a_{10}`), and `p = 4` (`a_5, a_9`) |
| `PeriodicExamples.lean` | Sections 1 (`G_∞(H)`), 3, 5.2 examples | `subgroupOfLinear`, `cutoff_not_minimal_finOne_zmod2`, `not_hasSubst_const_one`, `lemfaneq53_sharpness_dualNumber`, `periodic_two_coeff_eq`, `periodic_three_coeff_{four,seven,ten}_eq`, `erratum_p3_coeff_{seven,ten}_false`, `periodic_four_coeff_{five,nine}_eq` |
| `OpenConjecture.lean` | Section 6 open problem | `twoPeriodicQuadAuto`, `coeff1_twoPeriodicQuadAuto_odd`, `twoPeriodicQuadCoeff_one_to_six`, `HasZeroConvRadius`, `TwoPeriodicQuadSeriesDivergenceConjecture`, `ComplexPeriodicZeroRadiusConjecture`, `twoPeriodicQuadDivergence_of_zeroRadiusConjecture`, `not_hasZeroConvRadius_conjugate_neg_x_sharpness` |

## Formalization Notes

Every numbered definition, lemma, proposition, theorem, corollary, and open problem of `main.tex` (`arXiv:2206.05525v2`) is formalized under standard Lean axioms in `namespace Papers.arxiv_2206_05525`. Four local discrepancies in remarks, edge-case classifications, and displayed example formulas in `main.tex` are accompanied by compiling standard-Lean-axioms counterexamples and sharp repaired theorems:

1. **Section 1 `Remark` on $G_\infty(n, \mathbb{Z})$ (`main.tex:98–100`, `arXiv:2206.05525v2`)**:
   - *Order bound $m \le 2$*: The remark states that reducing to $\mathrm{SL}_n(\mathbb{Z})$ rules out $m$-periodic series in $G_\infty(n, \mathbb{Z})$ for $m > 2$. This holds for $n = 1$ (`Papers.arxiv_2206_05525.not_two_lt_orderOf_int_of_card_eq_one`), whereas for every $n \ge 2$, $\mathrm{SL}_n(\mathbb{Z})$ embeds into `CoordAuto σ ℤ` via linear section with order-$3$ elements (`Papers.arxiv_2206_05525.erratum_sl_int_exists_orderOf_eq_three`).
   - *Parity of $((\varphi_{\le 2k})^2)_{2k+1}$*: Nonlinear $2$-periodic series in $G_\infty(n, \mathbb{Z})$ exist for every $n \ge 1$ (`Papers.arxiv_2206_05525.exists_orderOf_eq_two_ne_linearSection_int`), though the stated reason—that all coefficients in $((\varphi_{\le 2k})^2)_{2k+1}$ are even whenever the degree-$\le 2k$ $2$-periodic constraint holds—fails for $n = 2, k = 1$ (`Papers.arxiv_2206_05525.erratum_two_periodic_deg_three_coeff_odd`), where $\varphi(x, y) = (-x + xy, -y + x^2)$ satisfies $(\varphi^2)_{\le 2} = (x, y)$ with Jacobian $-I_2$ while $((\varphi_{\le 2})^2)_3$ has $x^3$-coefficient $-1$. The sharp field-level recurrence is proved in `Papers.arxiv_2206_05525.pow_eq_one_iff_homogCompFamily_mul_succ` and `Papers.arxiv_2206_05525.periodic_two_coeff_eq`.

2. **Section 3 Cutoff Minimality `(\ref{smestskj31})` (`main.tex:190–193`, `arXiv:2206.05525v2`)**:
   - While $r(k, j) = \max(j - k + 1, 0)$ is always a valid degree cutoff (`Papers.arxiv_2206_05525.homogCompFamily_substComp_cutoff`) and is minimal whenever $2 \le |\sigma|$ (`Papers.arxiv_2206_05525.cutoff_sharpness_min_of_two_le_card`) or $(k : R) \neq 0 \lor k = j$ (`Papers.arxiv_2206_05525.cutoff_sharpness_min`), universality of minimality fails in one variable over $\mathbb{F}_2$ (`k = 2, j = 3`), where $(x^2 \circ \psi)_3 = 2 a_1 a_2 x^3 = 0$ for every constant-free $\psi$ (`Papers.arxiv_2206_05525.cutoff_not_minimal_finOne_zmod2`).

3. **Section 4 Group $\Omega_\lambda(K)$, 1D Abelian Subgroup Classification, and Line-311 Congruence (`main.tex:293–294, 298–306, 311`, `arXiv:2206.05525v2`)**:
   - *Characteristic $2$ in $\Omega_\lambda(K)$ (`line 294`)*: The isomorphism $(K^2, +) \xrightarrow{\sim} \Omega_\lambda(K)$, $(x, y) \mapsto (x, y + \frac{1}{2}\lambda x^2)$, holds when $\mathrm{char}\,K \neq 2$ (`Papers.arxiv_2206_05525.OmegaGroup.equivProdAdd`, alongside `Papers.arxiv_2206_05525.OmegaGroup.equivProdAddOfZero` for $\lambda = 0$), whereas $\Omega_1(\mathbb{F}_2) \not\cong (\mathbb{F}_2^2, +)$ because $(1, 0)^2 = (0, 1) \neq (0, 0)$ (`Papers.arxiv_2206_05525.not_isMulEquiv_omegaGroup_zmod2_one`).
   - *1D Abelian Subgroups (`lines 298–306`)*: The four isomorphisms for $G_{1,0}, G_{2k,m}, G_{2k+1,k}, G_{2k+1,m}$ hold over every field $K$ (`Papers.arxiv_2206_05525.jetGroupOneFinOneEquivUnits`, `relCongruenceKernelFinOneEvenEquiv`, `relCongruenceKernelFinOneMidEquiv`, `relCongruenceKernelFinOneOddEquiv`), and the classification of all abelian $G_{i,j}(1, K)$ holds whenever $K^\times \neq \{1\}$ (`Papers.arxiv_2206_05525.isMulCommutative_jetGroup_finOne_iff`, `Papers.arxiv_2206_05525.isMulCommutative_relCongruenceKernel_finOne_iff`). Over $K = \mathbb{F}_2$, $\mathrm{GL}_1(\mathbb{F}_2) = \{1\}$ makes $G_2(1, \mathbb{F}_2)$ and $G_3(1, \mathbb{F}_2)$ abelian as well (`Papers.arxiv_2206_05525.isMulCommutative_jetGroup_finOne_zmod2_two`, `isMulCommutative_jetGroup_finOne_zmod2_three`, `isMulCommutative_jetGroup_finOne_zmod2_iff`), alongside the trivial boundary kernels $G_{0,0}$ and $G_{1,1}$ (`Papers.arxiv_2206_05525.relCongruenceKernel_self`; $G_{k,k}$ for $k \ge 2$ is already covered by items (ii) and (iv)).
   - *Line-311 Congruence (`line 311`)*: The displayed congruence $\varphi\phi \equiv \phi\varphi \equiv \varphi + \phi \pmod{x^{2k+1}}$ in $G_{2k, k}(1, K)$ omits the linear term $-x$ (`Papers.arxiv_2206_05525.truncTotalFamily_two_mul_ne_add`); the exact congruence $(\varphi\phi)_{\le 2k} = (\phi\varphi)_{\le 2k} = X + (\varphi_{\le 2k} - X) + (\phi_{\le 2k} - X)$ is proved in `Papers.arxiv_2206_05525.truncTotalFamily_two_mul_comm_of_mem_congruenceSubgroup`.

4. **Section 5.2 `p = 3` Recurrence Formulas for $a_7$ and $a_{10}$ (`main.tex:505–514`, `arXiv:2206.05525v2`)**:
   - The displayed formulas in `main.tex` contain typographical coefficient/monomial misprints in $a_7$ (printing $(3\omega - 1)a_3^3$ instead of $-(1 + 4\omega)a_3^3$ and $-\frac{79+74\omega}{9} a_2^3 a_3^2$ instead of $-\frac{79+41\omega}{9} a_2^2 a_3^2$) and in $a_{10}$ (splitting/misprinting the $a_2^5 a_3^2$, $a_2^3 a_3^3$, and $a_2 a_3^4$ terms). Both printed formulas are disproved in $\mathbb{Q}[\omega]$ (`Papers.arxiv_2206_05525.erratum_p3_coeff_seven_false`, `Papers.arxiv_2206_05525.erratum_p3_coeff_ten_false`), and the exact verified formulas are proved in `Papers.arxiv_2206_05525.periodic_three_coeff_seven_eq` and `Papers.arxiv_2206_05525.periodic_three_coeff_ten_eq` (and specialized to $\mathbb{Q}[\omega]$ and $\mathbb{C}$).
