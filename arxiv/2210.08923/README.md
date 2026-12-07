# RPoA: Redefined Proof of Activity (`arXiv:2210.08923v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the **Redefined Proof of Activity (RPoA)** consensus protocol introduced in *RPoA: Redefined Proof of Activity* (`arXiv:2210.08923v3`).

## Formalization Notes

All references below are to the compiled text of `main.tex` in `arXiv:2210.08923v3`.

### 1. Expected Activity Upper Bound (Section III.C, Theorem 1, and Appendix 1, Equations (11)–(12))

- **Source location**: Section III.C, Theorem 1 (`main.tex`, lines 214–216), and Appendix 1, Proof of Theorem 1 (`main.tex`, lines 283–295, Equations (11)–(12)).
- **Note**:
  1. **User count $n_u$ versus miner count $n_m$**: Theorem 1 states that the per-user maximum activity bound $\Xi_u$ is directly dependent upon the number of blocks $n_b$ and *inversely dependent upon the number of miners $n_m$*. However, Appendix 1 defines $\nu = n_b / n_u$ and derives $E(\zeta_u(t)) = c' \frac{n_b}{n_u}$ and $E(\Xi_u) = \alpha \chi c' \frac{n_b}{n_u}$, which is inversely proportional to the **number of users $n_u$** and independent of the **number of miners $n_m$** whenever $n_m$ varies independently of $n_u$.
  2. **Dependence on activity parameters $(\alpha, \chi)$**: Theorem 1 states that $\Xi_u$ is *independent of the parameters used in the calculation of $\psi_u$*. By Definitions 1–4, $\psi_u$ depends on five positive parameters $(\alpha, T, r, \chi, L)$. While $E(\Xi_u) = \alpha \chi c' \frac{n_b}{n_u}$ is independent of the time-decay parameters $(T, r)$ and worth-scale parameter $L$, it depends linearly on the activity scaling parameters $\alpha$ and $\chi$ (as noted in Appendix 1, where $\alpha$ and $\chi$ are held fixed as predefined network constants).
  3. **Unit base-activity offset in $\psi_u$**: By Definition 4 (Equation (4)), $\psi_u = 1 + \sum_{i \in S_u} \xi(p_i, w_i)$ has a base activity of $1$, so for $\zeta_u$ service transactions the tight upper bound on $\psi_u$ is $1 + \zeta_u \alpha \chi$ (with expectation $1 + \alpha \chi c' \frac{n_b}{n_u}$), whereas Equation (12) omits the $+1$ base offset and tracks only the excess activity bound $\zeta_u \alpha \chi$.
- **Lean counterexamples**:
  - `Papers.arxiv_2210_08923.theorem1_miner_count_counterexample` (`MiningSystem.lean`) constructs a Gaussian probability space where the expected excess activity bound equals $1/2$ regardless of the miner count $n_m > 0$, giving a counterexample to inverse proportionality to $n_m$ across distinct positive miner counts $n_{m,1} \ne n_{m,2}$.
  - `Papers.arxiv_2210_08923.theorem1_alpha_chi_dependence_counterexample` (`MiningSystem.lean`) exhibits a Gaussian probability space where changing $\alpha$ from $1$ to $2$ (with $\chi = 1$, $c' = 1$, $n_b = 4$, $n_u = 2$) changes the expected excess activity bound from $2$ to $4$.
  - `Papers.arxiv_2210_08923.theorem1_base_activity_offset_counterexample` (`MiningSystem.lean`) shows that for an empty service-transaction history $S_u = \emptyset$, `userActivity` evaluates to $1 \ne 0 \cdot (\alpha \chi)$.
- **Amended formalization**:
  - `Papers.arxiv_2210_08923.integral_excessActivityBound` and `Papers.arxiv_2210_08923.integral_totalActivityBound` (`MiningSystem.lean`) prove on arbitrary probability spaces with Gaussian transaction counts $\zeta_u \sim \mathcal{N}(c' \frac{n_b}{n_u}, v)$ that $\mathbb{E}[\zeta_u \alpha \chi] = (\alpha \chi c') \frac{n_b}{n_u}$ and $\mathbb{E}[1 + \zeta_u \alpha \chi] = 1 + (\alpha \chi c') \frac{n_b}{n_u}$, together with strict monotonicity in $n_b$ (`integral_excessActivityBound_strictMono_blocks`), strict antitonicity in $n_u > 0$ (`integral_excessActivityBound_strictAnti_users`), and the expectation bound `integral_userActivity_le_bound` for general integrable transaction histories.

### 2. Denominator Weight Symbol in User Power (Section IV, Definition 8, Equation (7))

- **Source location**: Section IV, Definition 8, Equation (7) (`main.tex`, lines 224–229).
- **Note**: Equation (7) defines the power of user $u \in U$ at time $t$ as
  $$\Pi(u, t) = \frac{g(u) \cdot \psi(u)}{\sum_{u' \in U} g(u') \cdot w(u')},$$
  writing $w(u')$ in the denominator whereas $w$ was introduced in Section III.B solely as the worth of a single service transaction rather than a user-indexed function, and the immediately following text treats $\sum_{u \in U} \Pi(u, t)$ as normalized total network power (with $> 50\%$ representing a majority coalition). When $w(u') \ne \psi(u')$, the sum $\sum_{u \in U} \Pi(u, t)$ need not equal $1$.
- **Lean counterexample**:
  - `Papers.arxiv_2210_08923.userPowerRaw_sum_ne_one_counterexample` (`SecurityAndFees.lean`) constructs a two-user network with strictly positive hashing powers $g = (1, 1)$, valid RPoA user activities $\psi = (3/2, 3/2)$ computed via `userActivity`, and denominator weights $w = (1, 1)$, where the literal Equation (7) sum equals $3/2 \ne 1$.
- **Amended formalization**:
  - `Papers.arxiv_2210_08923.userPower` (`SecurityAndFees.lean`) sets $w = \psi$ in the denominator, proving that normalized user powers sum to $1$ (`sum_userPower_eq_one`) and that a coalition $A \subseteq U$ holds strictly over half of total network power if and only if its activity-weighted hashing power strictly exceeds that of $U \setminus A$ (`coalition_majority_power_iff`).

## Source & Attribution

- **Title**: *RPoA: Redefined Proof of Activity*
- **Author(s)**: Sina Kamali, Shayan Shabihi, Mohammad Taha Fakharian, Alireza Arbabi, Pouriya Tajmehrabi, Mohammad Saadati, Behnam Bahrak
- **Copyright**: Copyright © 2022 Sina Kamali, Shayan Shabihi, Mohammad Taha Fakharian, Alireza Arbabi, Pouriya Tajmehrabi, Mohammad Saadati, Behnam Bahrak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.08923 (`arXiv:2210.08923v3`); arXiv cs.CR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, analytic properties, probability calculations, security bounds, fee mechanisms, and discrepancy counterexamples in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s, with no external megatheorems or unproved hypotheses.

- **Covered source material (`arXiv:2210.08923v3`)**:
  - **Activity Subsystem (Section III.B, Figure 1, Definitions 1–4, Equations (1)–(4))**: elapsed-time decay factor `timeFactor`, saturating worth factor `worthFactor`, single service-transaction activity `txActivity`, and cumulative user activity `userActivity`, including monotonicity, strict concavity/convexity on $[0, \infty)$, asymptotic limits as $p \to \infty$ and $w \to \infty$, and tight upper bounds in terms of $\alpha \cdot \chi$.
  - **Mining Subsystem & Expected Activity Bound (Section III.C, Appendix 1, Definitions 5–7, Theorem 1, Equations (5)–(6) and (11)–(12))**: $\beta$-bit hash puzzle acceptance `satisfiesMining`, acceptance threshold `miningThreshold`, exact uniform hash-space acceptance counts and linear probability bounds (`miningAcceptProb_bounds`), dynamic difficulty factor `difficultyFactor`, and expected activity bounds under Gaussian per-user transaction counts (`integral_excessActivityBound`, `integral_totalActivityBound`, `integral_userActivity_le_bound`).
  - **Security & Upload Fees (Sections IV–V, Definitions 8–11, Equations (7)–(10))**: activity-normalized user power `userPower`, $> 50\%$ coalition majority characterization (`coalition_majority_power_iff`), equal-activity reduction to Proof-of-Work power shares, Sybil-resistant entrance fee `entranceFee` and multi-identity cost penalty (`entranceFee_sybil_penalty`), base service fee `baseServiceFee`, and net payable upload fee `uploadFee`.
- **Statement discrepancies and repairs**: Two discrepancies between the prose statements and derivations in `arXiv:2210.08923v3` (regarding parameter and miner-count dependence plus the base-activity offset in Theorem 1 / Appendix 1, and the denominator weight symbol in Equation (7)) are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Overview

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2210_08923/ActivitySystem.lean`](Papers/arxiv_2210_08923/ActivitySystem.lean) | Section III.B, Figure 1 (Defs. 1–4, Eqs. (1)–(4)) | `timeFactor`, `worthFactor`, `txActivity`, `userActivity`, `convexOn_timeFactor`, `strictConcaveOn_worthFactor`, `tendsto_txActivity_zero_atTop`, `userActivity_le_bound` |
| [`Papers/arxiv_2210_08923/MiningSystem.lean`](Papers/arxiv_2210_08923/MiningSystem.lean) | Section III.C, Appendix 1 (Defs. 5–7, Thm. 1, Eqs. (5)–(6), (11)–(12)) | `miningThreshold`, `satisfiesMining`, `miningAcceptCount`, `miningAcceptProb_bounds`, `difficultyFactor`, `integral_excessActivityBound`, `integral_totalActivityBound`, `integral_userActivity_le_bound` |
| [`Papers/arxiv_2210_08923/SecurityAndFees.lean`](Papers/arxiv_2210_08923/SecurityAndFees.lean) | Sections IV–V (Defs. 8–11, Eqs. (7)–(10)) | `userPowerRaw`, `userPower`, `sum_userPower_eq_one`, `coalition_majority_power_iff`, `entranceFee`, `entranceFee_sybil_penalty`, `baseServiceFee`, `uploadFee` |
| [`Papers/arxiv_2210_08923.lean`](Papers/arxiv_2210_08923/Umbrella.lean) | Umbrella & joint network witness | Re-exports all modules; `rpoa_intended_domain_witness` |
