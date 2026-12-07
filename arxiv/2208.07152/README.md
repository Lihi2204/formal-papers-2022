# Some Remarks on Characterization of t-Normed Integrals on Compacta

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Taras Radul, *"Some remarks on characterization of t-normed integrals on
compacta"* ([arXiv:2208.07152](https://arxiv.org/abs/2208.07152), 2022-08-15). All declarations
live strictly inside `namespace Papers.arxiv_2208_07152`.

## Formalization Notes

The following statement and proof-step discrepancies were identified while formalizing the compiled
LaTeX source of Taras Radul, *"Some remarks on characterization of t-normed integrals on compacta"*
(`arXiv:2208.07152`, `2022-08-15`, `main.tex` prior to `\end{document}`).

### 1. Section 3 Example: Value of $\varphi_1(2)$ (line 200)

- **Source location**: `main.tex`, Section 3, line 200 (`arXiv:2208.07152`, `2022-08-15`).
- **Note**: The preprint defines $\varphi_1, \varphi_2 \in C(\{1, 2, 3\}, [0, 1])$ by
  $\varphi_1(1) = 0$, $\varphi_1(2) = 1/3$, $\varphi_1(3) = 2/3$ and
  $\varphi_2(1) = 1/3$, $\varphi_2(2) = 1/3$, $\varphi_2(3) = 1$, sets $\varphi_3 = \varphi_1 \vee \varphi_2$,
  and states $\varphi_3(2) = 1/2$. With $\varphi_1(2) = 1/3$ and $\varphi_2(2) = 1/3$, however,
  $(\varphi_1 \vee \varphi_2)(2) = \max(1/3, 1/3) = 1/3 \ne 1/2$ and in fact
  $\varphi_1 \vee \varphi_2 = \varphi_2$. Consequently, the functional $\mu$ defined on
  $H = H_1 \cup H_2 \cup H_3$ by $\mu(d \vee (c \cdot \varphi_i)) = d \vee (c \cdot m_i)$ with
  $m_2 = 1/3$ and $m_3 = 1/2$ cannot be well-defined if $\varphi_3 = \varphi_1 \vee \varphi_2$.
- **Lean counterexample**: `Papers.arxiv_2208_07152.exPhi1Literal_sup_exPhi2`,
  `Papers.arxiv_2208_07152.exPhi1Literal_sup_exPhi2_one_ne_half`, and
  `Papers.arxiv_2208_07152.section3_literal_phi1_two_eq_one_third_ill_defined` in
  `Papers/arxiv-2208.07152/Section3Example.lean` (proved under standard Lean axioms).
- **Formalization**: Setting $\varphi_1(2) = 1/2$ (matching the expressions
  $\psi_1(2) = d_1 \vee (c_1/2)$ already used on lines 208 and 216 of the preprint) makes
  $\varphi_1 = (0, 1/2, 2/3)$ and $\varphi_2 = (1/3, 1/3, 1)$ comonotone with
  $\varphi_3 = \varphi_1 \vee \varphi_2 = (1/3, 1/2, 1)$, under which $\mu$ is well-defined,
  monotone, $\vee$-homogeneous, and $\cdot$-homogeneous on $H$, and extends to
  $\mu_1 \in \mathcal{T}_1^\cdot(\{1,2,3\}) \setminus \mathcal{T}^\cdot(\{1,2,3\})$
  (`Papers.arxiv_2208_07152.exists_inClassT1_not_inClassT_product_fin3` and
  `Papers.arxiv_2208_07152.exists_inClassT1_not_tNormIntegral_product_fin3`).

### 2. Section 4, Theorem 4 Proof: Definition of $\xi$ (line 304)

- **Source location**: `main.tex`, Section 4, proof of Theorem 4, line 304 (`arXiv:2208.07152`, `2022-08-15`).
- **Note**: In the proof step choosing an open neighborhood $W$ of $\varphi_m$, the preprint
  writes $\xi = \min\{\eta \in [0, 1] \mid \eta \ast m \le m\}$ and deduces $\xi \ast m = m$ and
  $m \ast \lambda < m$ for $\lambda < \xi$. Because every t-norm satisfies $\eta \ast m \le m$ for
  all $\eta \in [0, 1]$, the set $\{\eta \in [0, 1] \mid \eta \ast m \le m\}$ equals all of $[0, 1]$,
  so its minimum is $0$, giving $\xi \ast m = 0 \ne m$ whenever $m > 0$.
- **Lean counterexample**: `Papers.arxiv_2208_07152.erratum_line304_min_le_counterexample` in
  `Papers/arxiv-2208.07152/Characterization.lean` (for $m = 1$ and the product t-norm, proved under
  standard Lean axioms).
- **Formalization**: Defining $\xi = \inf\{\eta \in [0, 1] \mid \eta \ast m = m\}$ yields $\xi \ast m = m$ by
  continuity of $\ast$ and $m \ast \lambda < m$ for every $\lambda < \xi$, completing the proof
  (`Papers.arxiv_2208_07152.inClassB_iff_existsUnique_tNormIntegral`).

### Additional Proof Details

- **Empty space convention**: On an empty space $X = \emptyset$, no normalized capacity $\nu(X) = 1$,
  $\nu(\emptyset) = 0$ exists and $0_X = 1_X$ makes the functional axioms inconsistent as well, so the
  characterization equivalences hold unconditionally (`False ↔ False`) without requiring a separate
  `Nonempty X` hypothesis in their statements.
- **Routine proof clarifications**: In the proof of Lemma 2 (line 269), $\kappa(\xi)\varphi(x)$
  is read as $\kappa(\varphi(x))\varphi(x)$ (and formalized cleanly via a continuous monotone ramp).
  In the proof of Theorem 4, $U = \varphi^{-1}((\zeta, 1])$ is used in place of
  $\psi^{-1}((\zeta, 1])$ (line 294) so that $K \subseteq U \implies \psi \in \Upsilon_K$, the
  $t = 1$ and $t = 0$ boundary cases are handled explicitly (lines 299 and 301), and the covering
  functions are chosen as monotone functions of $\varphi$ so pairwise comonotonicity and comparability
  with $\varphi$ hold without assuming global monotonicity of $I$ a priori. In the recursive definition
  of Theorem 5 (line 323), $\psi(x_j) =$ denotes $\psi_{i+1}(x_j) =$.

## Source & Attribution

- **Title**: Some remarks on characterization of t-normed integrals on compacta
- **Author**: Taras Radul
- **Copyright**: Copyright © 2022 Taras Radul (retained by the author under the license below)
- **Source**: [arXiv:2208.07152v2](https://arxiv.org/abs/2208.07152) (`arXiv:2208.07152`, 2022-08-15)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  ([Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The adapted work is provided as-is without warranties of any kind,
  as set forth in Section 5 of CC BY 4.0.
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2208.07152/` and
  `Papers/arxiv-2208.07152.lean`, together with this `README.md`, are an
  AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-Endorsement**: Neither the original author nor arXiv endorses or is affiliated with this
  adapted formalization.

## Scope

- **Compiled source scope**: Covers the entire compiled LaTeX body of
  `main.tex` prior to `\end{document}` (Section 2 through
  Section 5), with zero `sorry`s. Draft notes appearing after `\end{document}` are excluded.
- **Formalization notes and repairs**: Two discrepancies in the compiled preprint (the Section 3 generator value
  $\varphi_1(2) = 1/3$ vs. $1/2$, and the Section 4 threshold condition $\eta \ast m \le m$ vs.
  $\eta \ast m = m$) are documented with Lean counterexamples and repaired in the corresponding
  theorems; see [Formalization Notes](#formalization-notes).
- **Open problem**: The general monotonicity question in Section 5 is formalized as the
  universe-polymorphic proposition
  `Papers.arxiv_2208_07152.ComonotonicallyMaxitiveImpliesMonotone`, paired with proved
  finite-space and class-$\mathcal{B}$ special cases.

## Module & Section Mapping

All declarations below are inside `namespace Papers.arxiv_2208_07152`.

| Paper Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2–3: Def. 1 (USC capacities), Def. 2 ($(\vee, \cdot)$-subspaces), t-normed/Sugeno integrals, comonotonicity, classes $\mathcal{T}^\ast, \mathcal{T}_1^\ast, \mathcal{B}$, $\Upsilon_A$, $\chi_A$ | `Defs.lean` | `USCCapacity`, `tNormIntegral`, `sugenoIntegral`, `FunComonotone`, `Comonotone`, `tNormConstMul`, `constInf`, `constMul`, `levelSet`, `charFun`, `IsNormed`, `IsComonotoneMaxitive`, `IsTHomogeneous`, `IsInfHomogeneous`, `IsMulHomogeneous`, `IsJoinHomogeneous`, `InClassT`, `InClassT1`, `InClassB`, `Upsilon`, `SupMulSubspace` |
| Sec. 2 & Sec. 4: t-norm distributivity, Dirac/possibility capacities, attainment of $\max$, sufficiency of `tNormIntegral`, Lemma 2 | `Basic.lean` | `tNorm_sup_right`, `tNorm_sup_left`, `diracUSCCapacity`, `possibilityUSCCapacity`, `exists_tNormIntegral_eq`, `tNormIntegral_inClassT`, `tNormIntegral_inClassT1`, `tNormIntegral_inClassB`, `exists_comonotone_of_lt_lt_one`, `exists_comonotone_mem_Upsilon_levelSet` |
| Sec. 2: Lemma 1, Theorem 1 (Sugeno characterization) | `Sugeno.lean` | `monotone_of_isJoinHomogeneous_isInfHomogeneous`, `monotone_of_isJoinHomogeneous_isInfHomogeneous_real`, `sugenoCapacity`, `sugenoIntegral_unique`, `sugenoIntegral_characterization`, `inClassT_godel_iff` |
| Sec. 3: `SupMulSubspace.adjoin`, Theorem 2 (idempotent Hahn–Banach) | `HahnBanach.lean` | `SupMulSubspace.adjoin`, `exists_extension_supMulSubspace`, `exists_inClassT1_extension_supMulSubspace` |
| Sec. 3: $\mathrm{Fin}\,3$ counterexample separating $\mathcal{T}_1^\cdot$ from $\mathcal{T}^\cdot$, literal preprint witness | `Section3Example.lean` | `exPhi1`, `exPhi2`, `exPhi3`, `exSubspace`, `exFunc`, `exists_inClassT1_not_isComonotoneMaxitive_product_fin3`, `exists_inClassT1_not_inClassT_product_fin3`, `exists_inClassT1_not_tNormIntegral_product_fin3`, `section3_literal_phi1_two_eq_one_third_ill_defined` |
| Sec. 4: Theorem 4 (compactum characterization), line-304 threshold witness | `Characterization.lean` | `tNormIntegral_unique`, `inClassB_iff_existsUnique_tNormIntegral`, `inClassB_monotone`, `inClassB_iff_inClassT`, `inClassT_iff_existsUnique_tNormIntegral`, `erratum_line304_min_le_counterexample` |
| Sec. 4–5: Theorem 3, Grabisch Thm. 4.58, Theorem 5, Section 5 Problem | `Finite.lean` | `tNormIntegral_finite_characterization`, `tNormIntegral_fin_characterization`, `sugenoIntegral_finite_characterization`, `monotone_of_comonotoneMaxitive_fin`, `monotone_of_comonotoneMaxitive_fun_finite`, `monotone_of_isComonotoneMaxitive_finite`, `ComonotonicallyMaxitiveImpliesMonotone`, `comonotoneMaxitive_monotone_of_finite`, `comonotoneMaxitive_monotone_of_inClassB` |
