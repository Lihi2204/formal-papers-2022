# `arXiv:2208.08347v3` — Periodic Integer Continued Fractions of $\sqrt{m}$ and Pell Equations

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Yoshinori Kanamura and Hyuga Yoshizaki, *Some periodic integer continued fraction expansions of $\sqrt{m}$ and application to the Pell equations* (`arXiv:2208.08347v3`).

All declarations live strictly inside `namespace Papers.arxiv_2208_08347` and are exported through [`Papers/arxiv-2208.08347.lean`](Papers/arxiv_2208_08347/).

## Scope

- Every compiled definition, construction, lemma, proposition, theorem, corollary, and appendix calculation in Sections 1–5 and Appendix A of `arXiv:2208.08347v3` is formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry`.
- **Conditional theorem**: Proposition 5.5 (`RE_n = A_n` for all $n \ge 1$) is conditional on Weber's class number conjecture (Conjecture 5.4, $h_n = 1$ for all $n \ge 1$), formalized by passing the canonical predicate `NumberField.TwoPowerCyclotomic.WeberClassNumberConjecture` as an explicit hypothesis binder (`fundsolofXn`), together with the pointwise version (`relUnits_eq_horieGalSubgroup_of_weberAt`) and the unconditional base case $n = 1$ (`relUnits_zero_eq_horieGalSubgroup`).
- **Formalization notes**: Where a compiled statement in `arXiv:2208.08347v3` fails for specific boundary or sign parameters under the paper's standing assumptions, the sharp repaired theorem is proved alongside explicit compiling counterexample witnesses; see [Formalization Notes](#formalization-notes).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `NumberField.TwoPowerCyclotomic.WeberClassNumberConjecture` (and pointwise `NumberField.TwoPowerCyclotomic.WeberClassNumberConjectureAt`), passed as explicit `Prop` hypothesis binders to `Papers.arxiv_2208_08347.fundsolofXn` and `Papers.arxiv_2208_08347.relUnits_eq_horieGalSubgroup_of_weberAt`.

## Module Map

| Module | Paper Section(s) | Main Formalized Results |
| :--- | :--- | :--- |
| [`PCFVariety.lean`](Papers/arxiv_2208_08347/PCFVariety.lean) | §2.2, Appendix A | `pcfMatrixE`, `InPCFVariety`, `InPCFVarietyNonDeg`, `HasMinimalPeriod`, `polyM1`/`polyM2`/`polyM2Prime`/`polyM3`, `inPCFVariety_of_picfConvergesTo_sqrt` (Prop. 2.5), `pcfConvergesTo_of_inPCFVariety`, `picfConvergesTo_sqrt_of_inPCFVariety` |
| [`PellFundamental.lean`](Papers/arxiv_2208_08347/PellFundamental.lean) | §2.1 | `zsqrtdUnitsMulEquiv` ($(\mathbb{Z}[\sqrt{m}])^\times \simeq \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}$), `IsFundamentalSignedPell`, `isFundamentalSignedPell_sqrt_rpcf` & `isFundamentalSignedPell_of_rpcf_sqrt` (Prop. 2.3) |
| [`IntegerPoints.lean`](Papers/arxiv_2208_08347/IntegerPoints.lean) | §3.1–§3.3 | `exists_inPCFVarietyNonDeg_one_one_iff` (Prop. 3.1), `pcfVarietyNonDeg_one_one_eq` (Prop. 3.2), `exists_inPCFVarietyNonDeg_one_two_iff_dvd` (Prop. 3.3), `exists_dvd_eq_iff_polyM2_or_polyM2Prime` (Remark 3.4), `pcfVarietyNonDeg_one_two_eq` (Cor. 3.5), `exists_inPCFVarietyNonDeg_one_three_iff` (Prop. 3.6), `pcfVarietyNonDeg_one_three_eq` (Cor. 3.7) |
| [`PICFClassification.lean`](Papers/arxiv_2208_08347/PICFClassification.lean) | §1, §4.1–§4.2, Appendix A | `exists_picf_one_one_iff`, `exists_picf_one_two_iff`, `exists_picf_one_two_minPeriod_iff`, `exists_picf_one_three_iff`, `exists_picf_one_three_minPeriod_iff` (Thm. 1.2); `picfConvergesTo_type11`, `picfConvergesTo_type12_1`, `picfConvergesTo_type12_2`, `picfConvergesTo_type13`, `picfConvergesTo_newPICF1_Q`, `picfConvergesTo_newPICF1_R`, `picfConvergesTo_newPICF2_O`, `picfConvergesTo_newPICF2_L`, `picfConvergesTo_sqrt_two_O`, `picfConvergesTo_sqrt_two_L`, and completeness theorems `picf_one_{one,two,two_minPeriod,three}_eq_of_convergesTo_sqrt` (Thm. 1.3); explicit Appendix A matrix and cyclic-denominator checks |
| [`PellApplications.lean`](Papers/arxiv_2208_08347/PellApplications.lean) | §1, §4.3 | `rpcf_polyM2_ge_two`, `rpcf_polyM2_ge_two_neg_one`, `rpcf_polyM2_one`, `rpcf_polyM2Prime_ge_three`, `rpcf_polyM2Prime_two`, `rpcf_polyM2Prime_one`, `rpcf_polyM3_neg_pos` (Lemma 4.1); `not_fundamental_conv1_polyM2_iff`, `fundamental_conv0_polyM2_of_t_neg_one`, `fundamental_conv1_polyM2Prime_iff`, `fundamental_conv2_polyM3_{P,Q,R,O,L}` (Thm. 1.5); `isFundamentalSignedPell_polyM1`, `isFundamentalSignedPell_polyM2_iff`, `isFundamentalSignedPell_polyM2Prime_iff`, `isFundamentalSignedPell_polyM3_iff` (Cor. 1.6) |
| [`Z2Extension.lean`](Papers/arxiv_2208_08347/Z2Extension.lean) | §5.1 | Coherent tower embeddings `twoPowTowerEmb`, `z2Gen` ($X_n$), Galois involution `z2Tau` ($\tau_n$), relative norm `relNorm`/`relNormInt`, Horie unit `horieUnit` ($\eta_n$), `yoshizaki_theorem_3_4` (Thm. 5.2, citing Yoshizaki Thm. 3.4), `inPCFVariety_z2PCF`, `pcfofXn_exact`, `pcfofXn`, `pcfofXn_id` (Thm. 5.3), `pcfofXn_one_three`, `pcfofXn_one_three_id` (Eq. (5.4)) |
| [`GeneralizedPell.lean`](Papers/arxiv_2208_08347/GeneralizedPell.lean) | §5.2 | `pellSolsZ2` ($W_n$), `relUnits` ($RE_n$), `pellSolsZ2EquivRelUnits` ($W_n \simeq RE_n$), `relUnitsMulEquiv` ($RE_n \simeq \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}^{2^{n-1}}$), `horieGalSubgroup` ($A_n$), `z2PCF_conv_two`, `horieGalSubgroup_eq_conv_two`, `relUnits_inf_cyclotomic_eq` ($RE_n \cap C_n = A_n$), `relIndex_relUnits_dvd_classNumber`, `fundsolofXn` (Prop. 5.5), `relUnits_zero_eq_horieGalSubgroup` |

## Source & Attribution

- **Title**: *Some periodic integer continued fraction expansions of $\sqrt{m}$ and application to the Pell equations*
- **Author(s)**: Yoshinori Kanamura, Hyuga Yoshizaki
- **Copyright**: Copyright © 2022 Yoshinori Kanamura, Hyuga Yoshizaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.08347 (`arXiv:2208.08347v3`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records compiled mathematical discrepancies identified in Yoshinori Kanamura and Hyuga Yoshizaki, *Some periodic integer continued fraction expansions of $\sqrt{m}$ and application to the Pell equations* (`arXiv:2208.08347v3`, `contifrac_third_draft_ver2.tex`), together with Lean 4 counterexample witnesses and the sharp repaired statements formalized in `Papers/arxiv_2208_08347/`.

---

### 1. Sign and Square in the Defining Equation of $V(\alpha)_{N,l}$ (Section 2.2, Definition 2.4)

- **Compiled location**: Section 2.2, Definition 2.4 (Definition of PCF variety; `contifrac_third_draft_ver2.tex`, line 440).
- **Printed statement**: For $\alpha \in K$, the second defining equation of $V(\alpha)_{N,l}$ is printed as
  $$E((y_1,\dots,y_N,x_1,\dots,x_l))_{12} = -\alpha E((y_1,\dots,y_N,x_1,\dots,x_l))_{21}.$$
- **Issue**: For a quadratic irrational $\alpha = \sqrt{d}$ satisfying $x^2 - d = 0$, the fixed-point equation $E_{21}\alpha^2 + (E_{22} - E_{11})\alpha - E_{12} = 0$ yields $E_{22} - E_{11} = 0$ and $E_{12} = d E_{21} = +\alpha^2 E_{21}$ (not $-\alpha E_{21}$). In Section 3 (lines 507, 539, 587) and Section 5.1 (line 919), the paper immediately applies $E_{12} = m E_{21}$ and $E_{12} = X_n^2 E_{21}$.
- **Counterexample witness**: `Papers.arxiv_2208_08347.not_neg_pcfVariety_sqrt_two` in [`PCFVariety.lean`](Papers/arxiv_2208_08347/PCFVariety.lean): for $\sqrt{2} = [1, \overline{2}]$, $E([1], [2])_{12} = 2 = 2 \cdot E([1], [2])_{21} \neq -2 \cdot E([1], [2])_{21}$.
- **Repaired formulation**: `InPCFVariety d pre per` in [`PCFVariety.lean`](Papers/arxiv_2208_08347/PCFVariety.lean) defines $V(\sqrt{d})$ by $E_{22} - E_{11} = 0$ and $E_{12} = d E_{21}$.

---

### 2. Missing Parameter and Minimal-Period Restrictions in Theorem 1.2 (Section 1)

- **Compiled location**: Section 1, Theorem 1.2 (`contifrac_third_draft_ver2.tex`, lines 223–226).
- **Printed statement**: For positive (square-free) $m$ and $l \in \{1, 2, 3\}$, $\sqrt{m}$ has a $(1, l)$-type PICF expansion if and only if $m = m_l(s, t)$ or $m'_l(s, t)$ for some $s, t \in \mathbb{Z}$.
- **Issues**:
  1. **Zero parameters**: Allowing $s = 0$ or $t = 0$ admits $m = 13 = m_2(0, 13)$, which is positive and square-free, yet $V(\sqrt{13})_{1,2}(\mathbb{Z})_{\mathrm{nd}}$ is empty and $\sqrt{13}$ has no $(1, 2)$-type PICF expansion.
  2. **Minimal-period convention for $l = 2$**: Section 1 (line 188) defines the period $l$ to be the *smallest* positive integer satisfying the periodic condition. Under this minimal-period convention, the positive square-free integer $m = 5 = m_2(2, 1)$ has no $(1, 2)$-type PICF of minimal period $2$, because the only non-degenerate integer points $\pm(2, 4, 4) \in V(\sqrt{5})_{1,2}(\mathbb{Z})_{\mathrm{nd}}$ satisfy $a_1 = a_2$ (minimal period $1$).
- **Counterexample witnesses**: `counterexample_iffcondition_zero_param` ($m = 13$) and `counterexample_iffcondition_minperiod_two` ($m = 5$) in [`IntegerPoints.lean`](Papers/arxiv_2208_08347/IntegerPoints.lean).
- **Repaired statements**: `exists_picf_one_one_iff` ($t \ne 0$), `exists_picf_one_two_iff` ($s, t \ne 0$, period dividing $2$), `exists_picf_one_two_minPeriod_iff` ($s, t \ne 0$ with $t \ne 1$ in the $m_2$ branch, minimal period $2$), and `exists_picf_one_three_iff` / `exists_picf_one_three_minPeriod_iff` ($(s, t) \ne (0, 0)$) in [`PICFClassification.lean`](Papers/arxiv_2208_08347/PICFClassification.lean).

---

### 3. Omitted $t = 0$ Points and Wrong Sign in $m_3(\pm 1, t)$ in Corollary 3.7 and Theorem 1.3 (Sections 1, 3.3, 4.2, 4.3)

- **Compiled locations**: Section 1, Theorem 1.3, Equation (1.7) (line 242); Section 3.3, proof of Proposition 3.6 (line 684) and Corollary 3.7 (lines 690–697); Section 4.2 (lines 737–738); Section 4.3 (line 810).
- **Issues**:
  1. **Omitted $t = 0$ points in Corollary 3.7**: The first set on line 693 restricts to $s, t \ne 0$, which omits the non-degenerate integer points $\pm(s, 2s, 2s, 2s) \in V(\sqrt{s^2+1})_{1,3}(\mathbb{Z})_{\mathrm{nd}}$ coming from $t = 0, s \ne 0$ (which have period $1 \mid 3$).
  2. **Sign error in $m_3(\pm 1, t)$**: Both the third set of Corollary 3.7 (line 695) and Equation (1.7) of Theorem 1.3 (line 242) state $m = m_3(\pm 1, t)$, asserting $25t^2 + 14t + 2 = m_3(\pm 1, t)$. In fact $m_3(1, t) = 25t^2 + 14t + 2$, whereas $m_3(-1, t) = 25t^2 - 14t + 2 \neq m_3(1, t)$ whenever $t \ne 0$. At $t = 1$, $m_3(-1, 1) = 13$ is positive and square-free, yet $[2 + 5\cdot 1, \overline{-2, 3, 3 + 10\cdot 1}]$ and $[1 + 5\cdot 1, \overline{3, -2, 3 + 10\cdot 1}]$ do not lie on $V(\sqrt{13})_{1,3}$ and converge to $\sqrt{41} = \sqrt{m_3(1, 1)} \neq \sqrt{13}$.
- **Counterexample witnesses**: `counterexample_13effective_t_zero` ($m = 2$, $(1, 2, 2, 2)$) and `counterexample_13effective_neg_one` ($m = 13$, $t = 1$) in [`IntegerPoints.lean`](Papers/arxiv_2208_08347/IntegerPoints.lean); `counterexample_newPICFexpansion2_neg_one` ($m = 13$, $t = 1$) in [`PICFClassification.lean`](Papers/arxiv_2208_08347/PICFClassification.lean).
- **Repaired statements**: `inPCFVarietyNonDeg_one_three_iff_param`, `pcfVarietyNonDeg_one_three_eq`, and `inPCFVarietyNonDeg_one_three_minPeriod_iff_param` in [`IntegerPoints.lean`](Papers/arxiv_2208_08347/IntegerPoints.lean); `picfConvergesTo_newPICF2_O`, `picfConvergesTo_newPICF2_L`, and `picf_one_three_eq_of_convergesTo_sqrt` in [`PICFClassification.lean`](Papers/arxiv_2208_08347/PICFClassification.lean), restricting the third family strictly to $m = m_3(1, t)$ and separating the non-degenerate ($s \ne 0, t \in \mathbb{Z}$) and minimal-period-3 ($s \ne 0, t \ne 0$) characterizations.

---

### 4. Missing Non-Fundamental Exceptions in Theorem 1.5 and Corollary 1.6 (Sections 1 and 4.3)

- **Compiled locations**: Section 1, Theorem 1.5 (lines 282–289) and Corollary 1.6 (lines 295–317); Section 4.3, proof of Theorem 1.5 (lines 776–824).
- **Issues**:
  1. **Family $m_2(s, t) = s^2 t^2 + t$**: Theorem 1.5(1) asserts that the $1$st convergent $(x_2(s, t), y_2(s, t)) = (2s^2 t + 1, 2s)$ fails to be fundamental if and only if $|s| \ge 2$ and $t = -1$, and Corollary 1.6(1) asserts it is fundamental whenever $s, t \ne 0$, $m_2(s, t) > 0$, and $t \ne -1$. Both fail whenever $t = 1$ (where $m_2(s, 1) = s^2 + 1$ has fundamental solution $(|s|, 1)$ while $2|s| > 1$) and whenever $(|s|, t) = (1, -2)$ (where $m_2(\pm 1, -2) = 2$ has fundamental solution $(1, 1)$ while $(x_2, y_2) = (-3, \pm 2)$).
  2. **Family $m'_2(s, t) = s^2 t^2 + 2t$**: Theorem 1.5(2) and Corollary 1.6(2) assert that the $1$st convergent $(x'_2(s, t), y'_2(s, t)) = (s^2 t + 1, s)$ is always fundamental for $s, t \ne 0$ with $m'_2(s, t) > 0$. This fails at $(|s|, t) = (2, -1)$, where $m'_2(\pm 2, -1) = 2$ is positive and square-free with fundamental solution $(1, 1)$ while $(x'_2, y'_2) = (-3, \pm 2)$.
  3. **Family $m_3(s, t)$ at $t = 0$**: Corollary 1.6 (line 316) states that $(x_3(s, t), y_3(s, t)) = (16ts^4 + 4s^3 + 8ts^2 + 3s + t, 4s^2 + 1)$ is fundamental for every integer pair $(s, t)$ except $(\pm 1, 0)$ and $(0, 0)$. In fact it fails for *every* $(s, 0)$ with $s \ne 0$, since $m_3(s, 0) = s^2 + 1$ has fundamental solution $(|s|, 1)$ while $y_3(s, 0) = 4s^2 + 1 > 1$.
- **Counterexample witnesses** (all at positive square-free discriminants):
  - `counterexample_maintheorem2_polyM2_t_one` ($(s, t) = (1, 1)$, $m_2 = 2$, $(3, 2)$ non-fundamental),
  - `counterexample_maintheorem2_polyM2_one_neg_two` ($(s, t) = (1, -2)$, $m_2 = 2$, $(-3, 2)$ non-fundamental),
  - `counterexample_maintheorem2_polyM2Prime_two_neg_one` ($(s, t) = (2, -1)$, $m'_2 = 2$, $(-3, 2)$ non-fundamental),
  - `counterexample_maintheorem2_polyM3_two_zero` ($(s, t) = (2, 0)$, $m_3 = 5$, $(38, 17)$ non-fundamental), and `not_isFundamentalSignedPell_polyM3_t_zero` (all $s \ne 0, t = 0$),
  all in [`PellApplications.lean`](Papers/arxiv_2208_08347/PellApplications.lean).
- **Repaired statements**: Sharp necessary-and-sufficient characterizations `isFundamentalSignedPell_polyM2_iff` and `not_fundamental_conv1_polyM2_iff` (fails iff $t = 1 \lor (|s| \ge 2 \land t = -1) \lor (|s| = 1 \land t = -2)$), `isFundamentalSignedPell_polyM2Prime_iff` and `fundamental_conv1_polyM2Prime_iff` (holds iff $\neg(|s| = 2 \land t = -1)$), and `isFundamentalSignedPell_polyM3_iff` (for $(s, t) \ne (0, 0)$, holds iff $t \ne 0$) in [`PellApplications.lean`](Papers/arxiv_2208_08347/PellApplications.lean).
