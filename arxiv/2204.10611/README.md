# Bridging Sapling: Private Cross-Chain Transfers (`arXiv:2204.10611`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Aleixo Sanchez, Alistair Stewart, and Fatemeh Shirazi,
*Bridging Sapling: Private Cross-Chain Transfers* (`arXiv:2204.10611`). All definitions,
protocol models, lemmas, theorems, counterexamples, and non-vacuity witnesses are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`namespace Papers.arxiv_2204_10611`.

## Source & Attribution

- **Title**: *Bridging Sapling: Private Cross-Chain Transfers*
- **Author(s)**: Aleixo Sanchez, Alistair Stewart, Fatemeh Shirazi
- **Copyright**: Copyright © 2022 Aleixo Sanchez, Alistair Stewart, Fatemeh Shirazi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.10611 (`arXiv:2204.10611v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Structure

The formalization covers both the Zclaim protocol specification in Section 3 (collateralization
and fee relations, plus deterministic labeled transition systems for the Issue and Redeem
sub-protocols) and the full probabilistic privacy analysis of the splitting protocol in
Section 5 (Lemmas 5.1, 5.2, 5.3, and Theorem 5.4).

### Modules

- [`Papers/arxiv_2204_10611/Protocol.lean`](Papers/arxiv_2204_10611/Protocol.lean): collateralization inequality
  `eq:collateral_issue` (`CollateralBounds`), Issue backing and Redeem implicit-fee lemmas,
  and deterministic `Cslib.LTS` models for Algorithm 1 (`issueLTS`) and Algorithm 2
  (`redeemLTS`) with complete execution traces and safety invariants.
- [`Papers/arxiv_2204_10611/BinaryRandomSplit.lean`](Papers/arxiv_2204_10611/BinaryRandomSplit.lean): uniform discrete
  distribution `uniformUpTo` on `{0, …, M}` built on `Cslib.Probability.PMF.uniformOfFinset`,
  exact binary reconstruction and popcount bounds, Lemma 5.1 (`binary_random_split`), and the
  dyadic top-bit average bound (`avg_top_bit_prob_ge_quarter`).
- [`Papers/arxiv_2204_10611/SplittingProtocol.lean`](Papers/arxiv_2204_10611/SplittingProtocol.lean): scale-independent
  prior `priorPMF`, concrete `k = 2^r`-vault piece assignment `splitPieces` with piece-count
  (`≤ k`), value-range, and sum-conservation (`e * ⌊t / e⌋`) theorems, randomly chosen vault
  observation channel `vaultPiecePMF`, conditional expectation `condExpX`, and Lemma 5.2
  (`conditional_ubs`).
- [`Papers/arxiv_2204_10611/MarginalBounds.lean`](Papers/arxiv_2204_10611/MarginalBounds.lean): dyadic-shell law of
  total expectation (`marginalExpX_eq_avg_shells`) and all four marginal lower bounds of
  Lemma 5.3 (`marginal_lbs`).
- [`Papers/arxiv_2204_10611/InferenceBounds.lean`](Papers/arxiv_2204_10611/InferenceBounds.lean): marginal vault piece
  distribution `marginalPiecePMF`, Bayesian posterior `posteriorT` via
  `Cslib.Probability.PMF.posteriorDist`, exact Bayes-rule ratio identity
  (`posteriorT_toReal_pieceValue`), all three regimes of Theorem 5.4
  (`inference_security_theorem`), and the concrete `k = 16, h = 12` non-vacuity witness
  (`inference_security_nonvacuity`).

### Upstream Declarations Reused

- `Mathlib.Probability.ProbabilityMassFunction.*`: `PMF`, `PMF.bind`, `PMF.map`, `PMF.support`.
- `Cslib.Probability.PMF`: `uniformOfFinset`, `uniformOfFintype`, `posteriorDist`,
  `posteriorDist_apply`, `bind_pair_apply`, `mem_support_uniformOfFinset_iff`.
- `Cslib.Foundations.Semantics.LTS.Basic`: `Cslib.LTS`, `Cslib.LTS.MTr`,
  `Cslib.LTS.Deterministic`, `Cslib.LTS.IsTerminal`.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2204_10611`) |
| :--- | :--- |
| Eq. (3.1) `eq:collateral_issue` (`main.tex:596-655`) | `CollateralBounds`, `CollateralBounds.issue_backed`, `redeem_implicit_fee`, `collateralBounds_nonvacuity` |
| Section 3.5 & Algorithm 1 `alg:issue` (`main.tex:672-760`) | `issueLTS`, `issueLTS_deterministic`, `issueLTS_isTerminal_iff`, `issue_algorithm_traces`, `issue_success_requires_setup_and_mint` |
| Section 3.5 & Algorithm 2 `alg:redeem` (`main.tex:702-782`) | `redeemLTS`, `redeemLTS_deterministic`, `redeemLTS_isTerminal_iff`, `redeem_algorithm_traces`, `redeem_success_requires_burn_and_confirm` |
| Section 5.1 scale-independent prior (`main.tex:871`) | `priorPMF`, `priorPMF_apply_of_mem`, `mem_support_priorPMF_iff`, `sum_priorPMF_dyadic_shell` |
| Section 5.2 splitting protocol (`main.tex:873-898`) | `maxExp`, `splitFixed`, `splitWindow`, `splitShift`, `splitBound`, `splitPieces`, `splitNonzeroPieces_length_le`, `splitPieces_val_mem`, `splitPieces_sum` |
| Section 5.3 vault piece probabilities (`main.tex:901`) | `pieceValue`, `pieceCount`, `vaultPiecePMF`, `condExpX`, `vaultPiecePMF_toReal_eq_condExpX_div` |
| Lemma 5.1 `lem:binary-random-split` (`main.tex:903-910`) | `binary_random_split_lower_bit`, `binary_random_split_top_bit`, `binary_random_split_expected_ones`, `binary_random_split` |
| Lemma 5.2 `lem:conditional-ubs` (`main.tex:916-923`) | `conditional_ub_nonmax`, `conditional_ub_max_small`, `conditional_ub_max`, `conditional_ub_zero`, `conditional_ubs` |
| Lemma 5.3 `lem:marginal-lbs` (`main.tex:927-935`) | `marginal_lb_small`, `marginal_lb_mid`, `marginal_lb_max`, `marginal_lb_zero`, `marginal_lbs` |
| Section 5.4 & Theorem 5.4 (`main.tex:941-957`) | `marginalPiecePMF`, `posteriorT`, `posteriorT_toReal_pieceValue`, `posterior_bound_pow_two`, `posterior_bound_zero`, `posterior_bound_max_large`, `inference_security_theorem`, `inference_security_nonvacuity` |
| Section 5.5 baseline conditioning identity (`main.tex:961`) | `prior_cond_ge_pow` |

## Formalization Notes

During formalization of `arXiv:2204.10611`, several indexing and boundary slips in Section 5
of `main.tex` were identified, verified via compiling
counterexamples under standard Lean axioms, and repaired so that every downstream bound in
Section 5 holds cleanly:

1. **Prior exponent upper endpoint (Section 5.1, `main.tex:871`)**:
   The text states that the total amount lies in `[1, 2^h - 1]` and samples `T = 2^N + A` with
   `N` uniform on `[0, h]`. When `N = h`, `2^h + A ≥ 2^h` falls outside `[1, 2^h - 1]`
   (`Papers.arxiv_2204_10611.prior_endpoint_h_exceeds_range`). Sampling `N` uniformly from
   `[0, h - 1]` (`priorPMF`) gives exact support `[1, 2^h - 1]` and the `1/h` dyadic-shell
   normalization used throughout Section 5.
2. **Splitting-protocol regime boundary and random-choice range (Section 5.2, `main.tex:877,881,887,890`)**:
   - The two regime headers specify `[1, 2^m - 1]` (`main.tex:877`) and `[2^{m+1}, 2^h - 1]`
     (`main.tex:887`), omitting `[2^m, 2^{m+1} - 1]`. Extending Case 1 to `[1, 2^{m+1} - 1]`
     (matching `main.tex:941,948`) covers `[1, 2^h - 1]` with `≤ k` pieces of sizes in
     `{0, 1, …, 2^m}`.
   - Case 1 (`main.tex:881`) writes `i ∈ [0, e ⌊v_tot / e⌋]` before splitting into `e i` and
     `e(⌊v_tot / e⌋ - i)` (`main.tex:883`); choosing `i ∈ [0, ⌊v_tot / e⌋]` avoids negative
     remainders when `e > 1` and matches Case 2 (`main.tex:893`).
   - In Case 2 (`main.tex:890`), `e = 2^{m - c}` is an integer across all `d ≥ 1` provided
     `m ≥ k/2 - 1`, i.e. `h ≥ 2^{r-1} + r - 2` when `k = 2^r ≥ 8` (explicitly carried as the
     parameter condition `3 ≤ r → 2^(r - 1) + r - 2 ≤ h`).
3. **Bit-index boundary in Lemma 5.1 (`lem:binary-random-split`, `main.tex:906-908`)**:
   Under 0-indexed bits (`Y_j` = coefficient of `2^j`), the stated inclusive range `0 ≤ j ≤ c`
   in part (i) fails at the top bit `j = c`: for `c = 2, a = 0` (`i ~ Unif({0, 1, 2, 3, 4})`),
   `Pr[Y_2 = 1] = 1/5 < 1/4`, formalized in
   `Papers.arxiv_2204_10611.binary_random_split_top_bit_counterexample`. The sharp
   0-indexed formulation matching part (iii)'s upper bound `(3c + 2)/4 = c * (3/4) + 1/2` is
   `1/4 ≤ Pr[Y_j = 1] ≤ 3/4` for `0 ≤ j < c` and `Pr[Y_c = 1] ≤ 1/2` (`binary_random_split`),
   equivalently `1 ≤ j ≤ c` and `j = c + 1` in 1-indexed bit numbering.
4. **Index and exponent slips in Lemma 5.2 (`lem:conditional-ubs`, `main.tex:919-920`)**:
   Part (ii) writes `E[X_m | T = v_tot] ≤ ⌊t / 2m⌋`, whereas `X_{m+1}` counts pieces of size
   `2^m` (`main.tex:901`) and Theorem 5.4 (`main.tex:949`) uses `⌊t / 2^m⌋`. Literally for
   `X_m`, with `k = 8` (`r = 3`), `h = 5` (`m = 3`), and `t = 4`, `E[X_3 | T = 4] = 2/5 > 0 =
   ⌊4 / 2^3⌋ = ⌊4 / (2 * 3)⌋`, formalized in
   `Papers.arxiv_2204_10611.conditional_ubs_xm_counterexample`. We prove the repaired bound
   `E[X_{m+1} | T = t] ≤ ⌊t / 2^m⌋` (`conditional_ub_max`) and also establish part (i)'s
   `E[X_j | T = t] ≤ 3/2` across the full range `1 ≤ j ≤ m` (and `j = m + 1` when
   `t < 2^{m+1}`, `conditional_ub_nonmax`), supplying the exact bound needed in Theorem 5.4.
5. **Piece-size exponent slip in Theorem 5.4 (`main.tex:941,943`) and Section 5.5 (`main.tex:961`)**:
   Theorem 5.4's first inequality writes `V = 2^{j+1}` instead of `V = 2^{j-1}` (the piece size
   counted by `X_j` per `main.tex:901`). Literally with `V = 2^{j+1}`, taking `k = 8` (`r = 3`),
   `h = 5` (`m = 3`), `j = 2` (`1 ≤ j < m + 1`), and `t = 31` yields `V = 2^3 = 2^m` with
   `Pr[T = 31 | V = 2^{2+1}] > 5 * Pr[T = 31] = Pr[T = 31] * 3h / min(k/2, max(m + 1 - j, log₂ k))`,
   formalized in `Papers.arxiv_2204_10611.inference_bound_two_pow_j_add_one_counterexample`.
   With the intended `V = 2^{j-1}`, all three bounds of Theorem 5.4 hold for every valid `(r, h)`
   (`inference_security_theorem`). Similarly, Section 5.5's baseline prior scaling factor
   `h / (h - j)` (`main.tex:961`) holds for `T ≥ 2^j` (`prior_cond_ge_pow`).
