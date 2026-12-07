# Towards the Generalized Riemann Hypothesis Using Only Zeros of the Riemann Zeta Function

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of William D. Banks, *Towards the Generalized Riemann Hypothesis using only
zeros of the Riemann zeta function* (`arXiv:2205.04576`).

## Source & Attribution

- **Title**: *Towards the Generalized Riemann Hypothesis using only zeros of the Riemann zeta function*
- **Author(s)**: William D. Banks
- **Copyright**: Copyright © 2023 William D. Banks (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.04576 (`arXiv:2205.04576`); DOI: https://doi.org/10.1007/s40993-023-00426-0; Research in Number Theory (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Axiom Dependencies (RH / GRH)

Every public declaration in `Papers/arxiv_2205_04576/Unconditional.lean` depends on the canonical
`PaperLib` `RH` (`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`) and/or `Dirichlet GRH`
(`PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero`) megatheorem pillars formally proved
in Lean 4 by Levent Alpöge (November 20, 2026, https://alpo.ge/remark.pdf), and retains an explicit
zero-conjecture-axiom conditional companion proved under standard Lean axioms:

- `Papers.arxiv_2205_04576.exists_norm_zetaZero_sum_add_moebius_le` (companion:
  `Papers.arxiv_2205_04576.exists_norm_zetaZero_sum_add_moebius_le_of_GQRH` under standard Lean
  axioms) — depends on `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` +
  `PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero`; formalizes the binder-free
  `RH`-pillar and `Dirichlet GRH`-pillar headline form of Theorem 1.2
  (`RH_versus_GRH_v02-uncommented.tex:201`–`206` and `:879`–`896`), where the source states:
  `"Assume RH. If ${\rm GRH}[\frac{9}{10}]$ is true, then"` and
  `"Assume RH and ${\rm GRH}[\frac{9}{10}]$."`.
- `Papers.arxiv_2205_04576.exists_norm_vonMangoldt_twist_add_zetaZero_sum_le'` (companion:
  `Papers.arxiv_2205_04576.exists_norm_vonMangoldt_twist_add_zetaZero_sum_le` under standard Lean
  axioms) — depends on `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`; formalizes the binder-free
  `RH`-pillar headline form of Theorem 4.1 (`RH_versus_GRH_v02-uncommented.tex:636`–`645`), where
  the source states: `"Assume RH. Let $\xi\in\R^+$, $\euB\in C_c^\infty(\R^+)$, and $X>X_\euB$."`.
- `Papers.arxiv_2205_04576.exists_norm_vonMangoldt_testFunction_sub_main_le` (companion:
  `Papers.arxiv_2205_04576.exists_norm_vonMangoldt_testFunction_sub_main_le_of_RH` under standard
  Lean axioms) — depends on `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`; formalizes the
  binder-free `RH`-pillar headline form of the unweighted smoothed von Mangoldt asymptotic derived
  from equation (4.1) (`RH_versus_GRH_v02-uncommented.tex:657`) under Theorem 4.1
  (`RH_versus_GRH_v02-uncommented.tex:637`–`638` and `:216`), where the source states:
  `"Using the explicit formula and assuming RH, we show that a sum of the form"` and
  `"Assume RH. Let $\xi\in\R^+$, $\euB\in C_c^\infty(\R^+)$, and $X>X_\euB$."`.
- `Papers.arxiv_2205_04576.not_literal_eq_superbound` (companion:
  `Papers.arxiv_2205_04576.not_literal_eq_superbound_of_RH` under standard Lean axioms) — depends
  on `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`; formalizes the binder-free `RH`-pillar headline
  form of the refutation of literal equation (1.3) (`RH_versus_GRH_v02-uncommented.tex:181`) in
  Theorems 1.1 and 1.2 (`RH_versus_GRH_v02-uncommented.tex:179`, `:202`), where the source states:
  `"Assume RH. Suppose that for every function $\euB\in C_c^\infty(\R^+)$"`.
- `Papers.arxiv_2205_04576.exists_norm_vonMangoldt_fourierChar_sub_moebius_le'` (companion:
  `Papers.arxiv_2205_04576.exists_norm_vonMangoldt_fourierChar_sub_moebius_le` under standard Lean
  axioms) — depends on `PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero`; formalizes
  the binder-free `Dirichlet GRH`-pillar headline form of Lemma 5.2
  (`RH_versus_GRH_v02-uncommented.tex:790`–`799`) for arbitrary $\beta_0 \ge 1 / 2$, where the
  source states: `"If ${\rm GRH}[\beta_0,\chi]$ holds for all nonprincipal characters $\chi\bmod q$, then"`.
- `Papers.arxiv_2205_04576.exists_norm_vonMangoldt_fourierChar_sub_moebius_le_half` (companion:
  `Papers.arxiv_2205_04576.exists_norm_vonMangoldt_fourierChar_sub_moebius_le` under standard Lean
  axioms) — depends on `PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero`; formalizes
  the binder-free `Dirichlet GRH`-pillar headline form of Lemma 5.2
  (`RH_versus_GRH_v02-uncommented.tex:790`–`799`) at the optimal exponent $\beta_0 = 1 / 2$, where
  the source states: `"If ${\rm GRH}[\beta_0,\chi]$ holds for all nonprincipal characters $\chi\bmod q$, then"`.
- `Papers.arxiv_2205_04576.exists_testFunction_bound` (companion:
  `Papers.arxiv_2205_04576.exists_testFunction_bound_of_quasiRiemannHypothesis` under standard
  Lean axioms) — depends on `PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero`;
  formalizes the binder-free `Dirichlet GRH`-pillar headline form of Lemma 5.1 forward direction
  `(i) ⇒ (ii)` (`RH_versus_GRH_v02-uncommented.tex:757`–`767`) for arbitrary $\beta_0 \ge 1 / 2$,
  where the source states: `"Hypothesis ${\rm GRH}[\beta_0,\chi]$ is true;"` (`:761`) and
  `"Note that ${\rm GRH}[\beta_0]$ is true if and only if ${\rm GRH}[\beta_0,\chi]$ holds for all characters~$\chi$."`
  (`:752`–`753`).
- `Papers.arxiv_2205_04576.exists_testFunction_bound_half` (companion:
  `Papers.arxiv_2205_04576.exists_testFunction_bound_of_quasiRiemannHypothesis` under standard
  Lean axioms) — depends on `PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero`;
  formalizes the binder-free `Dirichlet GRH`-pillar headline form of Lemma 5.1 forward direction
  `(i) ⇒ (ii)` (`RH_versus_GRH_v02-uncommented.tex:757`–`767`) at the optimal exponent
  $\beta_0 = 1 / 2$, where the source states: `"Hypothesis ${\rm GRH}[\beta_0,\chi]$ is true;"`
  (`:761`) and
  `"Note that ${\rm GRH}[\beta_0]$ is true if and only if ${\rm GRH}[\beta_0,\chi]$ holds for all characters~$\chi$."`
  (`:752`–`753`).

## Formalization Notes

All theorem, lemma, equation, and line references below refer to the compiled LaTeX source
`RH_versus_GRH_v02-uncommented.tex` (`arXiv:2205.04576v2`,
corresponding to the published version in *Research in Number Theory*, 2023, DOI
`10.1007/s40993-023-00426-0`). Each minor statement discrepancy is accompanied by a compiling
standard-Lean-axioms counterexample and a repaired formalization with all downstream results
proved.

1. **Missing $\xi^{-1/2}$ factor and $\xi$-rescaling in equation (1.3)
   (`RH_versus_GRH_v02-uncommented.tex:181`–`186`)**: As cited in Theorems 1.1 and 1.2
   (`:178`–`206`), equation (1.3) omits the prefactor $\xi^{-1/2}$ and the factor $\xi$ in the
   denominator of $\mathcal{B}(\gamma / (2\pi \xi X))$ that appear in equation (2.2)
   (`:222`–`225`), Theorem 4.1 (`:640`–`643`), and the proof of Theorem 1.2 (`:884`–`887`). Under
   standard Lean axioms, `Papers.arxiv_2205_04576.not_literal_eq_superbound_of_RH`
   (`MainTheorems.lean`) disproves the literal printed bound under `RiemannHypothesis` at $q = 2$,
   $m = 1$ ($\xi = 1/2$), $\mathcal{B} = \mathrm{bumpIoi}$, and $\varepsilon = 1/20$ (since there
   are no nonprincipal characters modulo $2$, comparing the literal zero sum at $X$ with the
   repaired zero sum at $2X$ isolates a nonzero linear discrepancy
   $(2 - \sqrt{2})\,X \int_0^\infty \mathcal{B}(u)\,du$). The repaired theorems
   `Papers.arxiv_2205_04576.generalizedQuasiRiemannHypothesis_nine_tenths_of_zetaZero_bound`,
   `Papers.arxiv_2205_04576.exists_norm_zetaZero_sum_add_moebius_le_of_GQRH`, and
   `Papers.arxiv_2205_04576.generalizedQuasiRiemannHypothesis_nine_tenths_iff_zetaZero_bound`
   restore $\xi^{-1/2 - i\gamma}$ and $\mathcal{B}(\gamma / (2\pi \xi X))$, matching equation (2.2)
   and Theorem 4.1.
2. **Missing factor $1 / 2$ in the integration-by-parts identity of Lemma 3.3
   (`RH_versus_GRH_v02-uncommented.tex:411`–`414`)**: The displayed equality writes
   $\int_{|u| > \lambda} e^{-i u^2}\,du = \frac{e^{-i\lambda^2}}{i\lambda} + i \int_{|u| > \lambda} e^{-i u^2} u^{-2}\,du$,
   omitting the factor $1 / 2$ on the second term arising from
   $d(e^{-i u^2}) = -2 i u\,e^{-i u^2}\,du$ (the final bound $\ll \lambda^{-1}$ is unaffected).
   Under standard Lean axioms, `Papers.arxiv_2205_04576.not_literal_lem_funnyexpint`
   (`FresnelTail.lean`) disproves the literal equality at $\lambda = 2$, while
   `Papers.arxiv_2205_04576.fresnelNegTailTwo_eq` and
   `Papers.arxiv_2205_04576.norm_fresnelNegTailTwo_le` prove the exact identity with coefficient
   $i / 2$ and the explicit bound $\le 2 / \lambda$.
3. **Extra $\chi(-1)$ factor in the primitive Gauss-sum inversion (5.3)–(5.4)
   (`RH_versus_GRH_v02-uncommented.tex:838`–`855`)**:
   Equation (5.3) writes
   $\chi(n) = \frac{\chi(-1)\,\tau(\chi)}{q} \sum_{m \bmod q} \overline{\chi}(m)\,\mathbf{e}(-nm/q)$,
   whereas the two factors of $\chi(-1)$ from $\tau(\chi)\,\tau(\overline{\chi}) = \chi(-1)\,q$ and
   $\chi(-n) = \chi(-1)\,\chi(n)$ cancel, leaving prefactor $\tau(\chi) / q$ (the norm bound in
   Theorem 1.1 is unaffected). Under standard Lean axioms,
   `Papers.arxiv_2205_04576.not_literal_eq_chi_basic` (`MainTheorems.lean`) disproves the printed
   formula at the odd primitive character modulo $3$ and $n = 1$, while
   `Papers.arxiv_2205_04576.primitive_dirichletCharacter_eq_gaussSum_div_mul_sum_fourierChar`
   (`CharacterSumsAux.lean`) proves the exact identity with prefactor $\tau(\chi) / q$.
4. **Proof-step sharpenings (statements unaffected)**:
   - In Theorem 4.1 (`RH_versus_GRH_v02-uncommented.tex:701`–`704`),
     summing the $O_{\xi, \mathcal{B}}(X^{-1/10})$ error of Lemma 3.4 over
     $\asymp_{\xi, \mathcal{B}} X \log X$ zeros yields $O_{\xi, \mathcal{B}}(X^{9/10} \log X)$;
     taking $\Delta = X^{-3/8}$ with odd-term cancellation and explicit boundary terms at
     $u = \gamma_\star \pm \Delta$ (`StationaryPhase.lean`,
     `exists_norm_oscIntegral_sub_main_le_rpow_neg_one_eighth`) sharpens the single-zero bound to
     $O_{\xi, \mathcal{B}}(X^{-1/8})$, giving $O_{\xi, \mathcal{B}}(X^{7/8} \log X) \le O_{\xi, \mathcal{B}}(X^{9/10})$
     so Theorem 4.1 holds verbatim.
   - In Lemma 5.1 (`RH_versus_GRH_v02-uncommented.tex:784`), the intermediate
     real-nonnegative inequality for $\chi(n)$ does not apply verbatim to complex characters;
     `CharacterSums.lean` proves `(ii) ⇒ (i)` of
     `quasiRiemannHypothesis_iff_forall_testFunction_bound` directly for all complex nonprincipal
     characters via Mellin inversion, analytic continuation to $\mathrm{Re}(s) > \beta_0$, and
     order-of-vanishing comparison.

## Section-to-Module Mapping

| Source section / result | Lean module | Main declarations |
| :--- | :--- | :--- |
| Section 1 (`C_c^\infty(\mathbb{R}^+)`) & Section 3 (`X_B`) | `Papers/arxiv_2205_04576/Defs.lean` | `cutoffX`, `ten_le_cutoffX`, `one_notMem_smul_tsupport_of_cutoffX_lt`, `bumpIoi`, `testFunctionMulCpow` |
| Section 1 (`N(T)`, `S(T)`, eq. (1.1)) | `Papers/arxiv_2205_04576/ZetaZeroCount.lean` | `zetaOrdinateMult`, `zetaZeroCountMid`, `zetaArgS`, `zetaArgS_eq_midpoint`, `exists_int_zetaArgS_jump`, `exists_abs_zetaZeroCountMid_sub_main_add_zetaArgS_le` |
| Section 1 (eq. (1.2)) & Section 4 phase approximation | `Papers/arxiv_2205_04576/ZetaZeroPhase.lean` | `zetaZeroPhase`, `tendsto_conj_fourierChar_zetaArgS_nhdsNE`, `zetaZeroPhase_eq_fourierChar_riemannSiegelTheta`, `exists_norm_fourierChar_main_sub_zetaZeroPhase_le`, `summable_abs_zetaZeroVal_im_rpow`, `exists_card_zetaZeroIdx_im_mem_Icc_le` |
| Section 4 (eq. (4.1)) & unweighted RH asymptotic | `Papers/arxiv_2205_04576/ExplicitFormulaAux.lean`, `Papers/arxiv_2205_04576/ExplicitFormula.lean` | `testFunctionRescale`, `testFunctionTwist`, `smooth_explicit_formula`, `smooth_explicit_formula_twist`, `exists_norm_vonMangoldt_testFunction_sub_main_le_of_RH` |
| Section 3 (Lemma 3.1 & Lemma 3.2) | `Papers/arxiv_2205_04576/IntegralBounds.lean` | `exists_norm_integral_one_sub_inv_cube_sub_le`, `opL`, `opD`, `opDL`, `opLDL`, `exists_norm_opDL_le`, `exists_norm_opLDL_le` |
| Section 3 (Lemma 3.3, repaired + disproof) | `Papers/arxiv_2205_04576/FresnelTail.lean` | `fresnelNegTailTwo`, `tendsto_integral_exp_neg_I_sq_abs_gt`, `fresnelNegTailTwo_eq`, `norm_fresnelNegTailTwo_le`, `not_literal_lem_funnyexpint`, `norm_integral_exp_neg_I_mul_sq_Icc_sub_full_le` |
| Section 3 (Lemma 3.4 + $O(X^{-1/8})$ strengthening) | `Papers/arxiv_2205_04576/StationaryPhase.lean` | `aStar`, `bStar`, `gammaStar`, `oscIntegral`, `exists_norm_oscIntegral_le_of_notMem_Icc`, `exists_norm_oscIntegral_sub_main_le_rpow_neg_one_eighth`, `exists_norm_oscIntegral_sub_main_le` |
| Section 4 (Theorem 4.1) | `Papers/arxiv_2205_04576/VonMangoldtTwist.lean` | `exists_norm_vonMangoldt_twist_add_zetaZero_sum_le` |
| Section 5 (Lemma 5.1, Lemma 5.2, Gauss-sum inversion) | `Papers/arxiv_2205_04576/CharacterSumsAux.lean`, `Papers/arxiv_2205_04576/CharacterSums.lean` | `sum_conj_dirichletCharacter_coprime_eq_zero`, `primitive_dirichletCharacter_eq_gaussSum_div_mul_sum_fourierChar`, `quasiRiemannHypothesis_iff_forall_testFunction_bound`, `quasiRiemannHypothesis_iff_forall_testFunction_bound_cutoffX`, `exists_norm_vonMangoldt_fourierChar_sub_moebius_le` |
| Section 1 & Section 5 (Theorems 1.1 & 1.2, disproofs, non-vacuity) | `Papers/arxiv_2205_04576/MainTheorems.lean` | `generalizedQuasiRiemannHypothesis_nine_tenths_of_zetaZero_bound`, `exists_norm_zetaZero_sum_add_moebius_le_of_GQRH`, `generalizedQuasiRiemannHypothesis_nine_tenths_iff_zetaZero_bound`, `not_literal_eq_superbound_of_RH`, `not_literal_eq_chi_basic`, `nonvacuity_bumpIoi_primitive_mod_three` |
| Binder-free `RH`-pillar & `Dirichlet GRH`-pillar headline forms | `Papers/arxiv_2205_04576/Unconditional.lean` | `exists_norm_zetaZero_sum_add_moebius_le`, `exists_norm_vonMangoldt_twist_add_zetaZero_sum_le'`, `exists_norm_vonMangoldt_testFunction_sub_main_le`, `not_literal_eq_superbound`, `exists_norm_vonMangoldt_fourierChar_sub_moebius_le'`, `exists_norm_vonMangoldt_fourierChar_sub_moebius_le_half`, `exists_testFunction_bound`, `exists_testFunction_bound_half` |
