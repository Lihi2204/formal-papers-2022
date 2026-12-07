# Formalization of `arXiv:2209.10275`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Daisuke Takeuchi and
Shun Watanabe, *Tight Exponential Strong Converse for Source Coding Problem With Encoded Side
Information*, proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Discrepancies identified in the compiled source `main.tex`
(`arXiv:2209.10275`, IEEE Transactions on Information Theory, DOI `10.1109/tit.2025.3529612`)
during formalization:

1. **Lemma 8 (`main.tex:584–593`) — `sup` vs. `max` attainment**:
   - **Compiled source statement (Eq. (20), `main.tex:587`)**: States
     $$\hat F_{\mathrm{t}}(R_1 \mid P_X) = \max_{\theta \le 0} \frac{-s(\theta) + \theta R_1}{1 - \theta},$$
     where $s(\theta) = \log_2 \sum_x P_X(x)^{1 - \theta}$, with no restriction $R_1 > 0$ (the
     paper explicitly allows $R_1 \in [0, 1]$, e.g. `main.tex:382`).
   - **Note**: When $P_X$ is non-uniform on its support and
     $R_1 \le \log_2 |\{x \in \mathcal{X} : P_X(x) = \max_{x'} P_X(x')\}|$, the limiting value
     $-\log_2(\max_x P_X(x)) - R_1$ is approached as $\theta \to -\infty$ and is strictly greater
     than $\frac{-s(\theta) + \theta R_1}{1 - \theta}$ for every finite $\theta \le 0$, so the
     maximum over $\theta \le 0$ is not attained.
   - **Lean counterexample**: `Papers.arxiv_2209_10275.lemma8_max_not_attained_counterexample`
     (`Papers/arxiv_2209_10275/SingleUserTightness.lean`) constructs the full-support non-uniform
     binary source `biasedBoolPMF` with $P(\mathrm{true}) = 3/4$, $P(\mathrm{false}) = 1/4$ and
     rate $R_1 = 0$ (satisfying all standing and local hypotheses $0 \le R_1 < H(X)$), proves
     `singleUserTightExp 0 biasedBoolPMF = -Real.logb 2 (3 / 4)`, and proves that
     `(-tiltedCumulant biasedBoolPMF θ + θ * 0) / (1 - θ) < singleUserTightExp 0 biasedBoolPMF`
     for every $\theta \le 0$.
   - **Formalized statement**: `Papers.arxiv_2209_10275.singleUserTightExp_eq_sup_tilted`
     (`Papers/arxiv_2209_10275/SingleUserTightness.lean`) replaces $\max_{\theta \le 0}$ with
     `sSup` over $\theta \le 0$.

## Source & Attribution

- **Title**: *Tight Exponential Strong Converse for Source Coding Problem With Encoded Side Information*
- **Author(s)**: Daisuke Takeuchi, Shun Watanabe
- **Copyright**: Copyright © 2025 Daisuke Takeuchi, Shun Watanabe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.10275 (`arXiv:2209.10275v3`); DOI: https://doi.org/10.1109/tit.2025.3529612; IEEE Transactions on Information Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Coverage & Faithfulness Table

All 11 numbered formalizable items in the compiled source `main.tex`
(plus the supporting identities and reusable type-theory/Carathéodory components in
`PaperLib`) are formalized faithfully:

| # | Source Item | Location | Informal Statement | Lean 4 Declaration | Status | Formalization notes / Notes |
|---|---|---|---|---|---|---|
| 1 | Theorem 1 | `main.tex:266–282` | $\mathcal{R}_{\mathrm{WAK}} = \mathcal{R}$ (Wyner–Ahlswede–Körner achievable region) | `wakAchievableRegion_subset_wakSingleLetterRegion`, `wakSingleLetterRegion_subset_wakAchievableRegion`, `wakAchievableRegion_eq_wakSingleLetterRegion` | Exact | `AchievableCore.lean`, `AchievableRegion.lean`; explicit `0 < M₁ n, 0 < M₂ n` & `IsBoundedUnder` |
| 2 | Theorem 2 | `main.tex:305–311` | $\lim_{n\to\infty} G^{(n)}(R_1, R_2 \mid P_{X^n Y^n}) = G(R_1, R_2 \mid P_{XY}) = F(R_1, R_2 \mid P_{XY})$ | `wakStrongConverseExp_le_wakExponentN`, `tendsto_wakExponentN_wakStrongConverseExp`, `wakExponent_eq_wakStrongConverseExp` | Exact | `Converse.lean`, `Direct.lean`; `wakExponent` uses `Filter.limUnder Filter.atTop` backed by `Filter.Tendsto`, explicit `0 ≤ R₁, 0 ≤ R₂` |
| 3 | Corollary 3 | `main.tex:413–418` | $G(R_1, R_2 \mid P_{XY}) = F_{\mathrm{NE}}(R_1 \mid P_{XY})$ for $R_2 \ge \log_2 \|\mathcal{Y}\|$ | `tendsto_wakExponentN_wakNonEncodedExp`, `wakExponent_eq_wakNonEncodedExp` | Exact | `NonEncodedConverse.lean`; explicit `0 ≤ R₁`, proves `Filter.Tendsto` and both true directions (`main.tex:422–458` swaps `≤`/`≥` proof labels) |
| 4 | Proposition 4 | `main.tex:466–485` | $P_{\mathrm{c}}(\Phi_n \mid P_{X^n Y^n}) \le 5 \cdot 2^{-n F_{\mathrm{o}}(R_1, R_2 \mid P_{XY})}$ (and $F_{\mathrm{o}} \le F$) | `oohamaExp_le_wakStrongConverseExp`, `wakCorrectProb_le_five_mul_oohamaBound` | Exact | `OohamaBound.lean`; $\mathcal{U} = \mathrm{Fin}\,|\mathcal{Y}|$ zero-probability padding |
| 5 | Corollary 5 | `main.tex:502–514` | $F_{\mathrm{o}}(R_1, R_2 \mid P_{XY}) = \hat{F}_{\mathrm{o}}(R_1 \mid P_X)$ when $\|\mathcal{Y}\| = 1$ | `oohamaExp_eq_singleUserOohamaExp` | Exact | `OohamaBound.lean`; `[Subsingleton Y]`, explicit standing `0 ≤ R₂` |
| 6 | Corollary 6 | `main.tex:517–528` | $F(R_1, R_2 \mid P_{XY}) = \hat{F}_{\mathrm{t}}(R_1 \mid P_X)$ when $\|\mathcal{Y}\| = 1$ | `wakStrongConverseExp_eq_singleUserTightExp` | Exact | `OohamaBound.lean`; `[Subsingleton Y]`, explicit standing `0 ≤ R₁, 0 ≤ R₂` |
| 7 | Proposition 7 | `main.tex:574–579` | $\hat{F}_{\mathrm{o}}(R_1 \mid P_X) < \hat{F}_{\mathrm{t}}(R_1 \mid P_X)$ for $R_1 < H(X)$ | `singleUserOohamaExp_lt_singleUserTightExp`, `oohamaExp_lt_wakStrongConverseExp` | Exact | `SingleUserTightness.lean`, `OohamaBound.lean` |
| 8 | Lemma 8 | `main.tex:584–593` | $\hat{F}_{\mathrm{t}}(R_1 \mid P_X) = \sup_{\theta \le 0} \frac{-s(\theta) + \theta R_1}{1 - \theta}$ | `singleUserTightExp_eq_sup_tilted`, `lemma8_max_not_attained_counterexample` | Repaired | `SingleUserTightness.lean`; replaces unattained `max` with `sSup` (`## Formalization Notes` #1) |
| 9 | Lemma 9 | `main.tex:662–671` | Type covering codebook for joint empirical type $P_{\bar{U}\bar{Y}}$ | `InformationTheory.exists_typeCoveringCodebook` | Exact | Proved in `PaperLib/InformationTheory/Coding/MethodOfTypes.lean` |
| 10 | Lemma 10 | `main.tex:998–1008` | $\Delta \le \Pr(\log_2(1 / P_{X^n\|S_n}(X^n\|S_n)) < \tau) + \frac{1}{2}\sqrt{2^{-\tau + n R_1}}$ | `pa_leftover_hash_bound` | Exact | `PrivacyAmplification.lean`; explicit `1 ≤ M₁ ≤ 2^(n R₁)`, reads intended $\log_2$, $s$, and $P_{X^n|S_n}$ in `main.tex:1001,1005` |
| 11 | Theorem 11 | `main.tex:1055–1062` | $\Delta \le 2^{-n F(R_1 + \delta, R_2 \mid P_{XY})} + \frac{1}{2}\sqrt{2^{-n \delta}}$ and $F > 0 \iff (R_1', R_2) \notin \mathcal{R}_{\mathrm{WAK}}$ | `pa_exponential_security_bound`, `wakStrongConverseExp_pos_iff_not_mem_wakAchievableRegion` | Generalizes | `PrivacyAmplification.lean`; explicit `1 ≤ n, Mᵢ ≤ 2^(n Rᵢ)` (entailing `0 ≤ Rᵢ`), holds for all `δ : ℝ` (`main.tex:1056` typo $\sigma$ for $\delta$) and positivity equivalence holds for all `0 ≤ R₁` and `R₂ : ℝ` |

## Additional Reusable Components

- `PaperLib/InformationTheory/Coding/SupportLemma.lean`: Carathéodory support lemma for finite-alphabet PMFs (`InformationTheory.exists_joint_pmf_support_representation`, `[CK11, Lemma 15.4]`).
- `PaperLib/InformationTheory/Coding/MethodOfTypes.lean`: empirical types, type classes, conditional type classes, cardinality and product-probability bounds, and Lemma 9 type covering (`InformationTheory.exists_typeCoveringCodebook`).
- `Papers/arxiv_2209_10275/Defs.lean`: includes divergence decomposition Eq. (5) (`main.tex:318–321`, `klDiv_joint_condMarg_eq_add_condMutualInfo`).

## Architecture & Module Map

- `Papers/arxiv_2209_10275.lean` — root umbrella exporting all 13 paper modules under `Papers.arxiv_2209_10275`.
- `Papers/arxiv_2209_10275/Defs.lean` — base-2 entropy, mutual information, KL divergence, WAK codes, achievable regions, and strong converse exponents.
- `Papers/arxiv_2209_10275/SingleLetterConverse.lean` — change-of-measure KL identity (Eq. (42), `main.tex:831–832`) and Tyagi–Watanabe single-letterization.
- `Papers/arxiv_2209_10275/Converse.lean` — support-lemma cardinality reduction ($|\mathcal{U}| \le |\mathcal{X}||\mathcal{Y}| + 2$) and non-asymptotic / $\liminf$ Theorem 2 converse.
- `Papers/arxiv_2209_10275/DirectCore.lean`, `Direct.lean` — non-asymptotic type-covering/random-binning direct bound and Theorem 2 convergence / equality.
- `Papers/arxiv_2209_10275/NonEncodedConverse.lean` — Corollary 3 ($R_2 \ge \log_2 |\mathcal{Y}|$).
- `Papers/arxiv_2209_10275/SingleUserTightness.lean` — Lemma 8 and Proposition 7 (single-user strict separation).
- `Papers/arxiv_2209_10275/OohamaCore.lean`, `OohamaBound.lean` — Proposition 4 and Corollaries 5–6 (Oohama's bound and single-user specialization).
- `Papers/arxiv_2209_10275/PrivacyAmplification.lean` — Lemma 10, Theorem 11, and positivity equivalence $F > 0 \iff (R_1, R_2) \notin \mathcal{R}_{\mathrm{WAK}}$.
- `Papers/arxiv_2209_10275/AchievableCore.lean`, `AchievableHelpers.lean`, `AchievableRegion.lean` — Theorem 1 converse and direct achievability proofs.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2209_10275'`
- `lake exe axioms --module 'Papers.arxiv_2209_10275'`
