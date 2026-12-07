# Quantile Averaged Block Kaczmarz (`arXiv:2206.12554`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Lu Cheng,
Benjamin Jarman, Deanna Needell, and Elizaveta Rebrova, *On block accelerations of quantile
randomized Kaczmarz for corrupted systems of linear equations* (`arXiv:2206.12554`, DOI
`https://doi.org/10.1088/1361-6420/aca78a`, *Inverse Problems*, 2022), staged from
`arxiv_new.tex`.

Each discrepancy below is accompanied by a Lean 4 counterexample satisfying the remaining
standing hypotheses of the printed statement, together with the amended theorem proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Unrestrained Block Sampling in Theorem 1.3 (`arxiv_new.tex:432–439`)

- **Compiled source**: Preceding Theorem 1.3 (`arxiv_new.tex:432`), the prose specializes
  AveragedRBK to uniform weights and fixed block size $|\tau|$, writing *"without restraint on
  other aspects of $\mathcal{D}$"*. Theorem 1.3 (`arxiv_new.tex:434–439`) states contraction at
  rate $1 - |\tau| \sigma_{\min}^2 / (m \sigma_{\mathcal{D}, \max}^2)$.
- **Note**: Fixed block size alone does not yield linear convergence without uniform
  row-inclusion marginals $\mathbb{P}(i \in \tau) = |\tau| / m$ (as assumed via uniform block
  sampling in Necoara 2019). If $\mathcal{D}$ concentrates on a subset of rows spanning a proper
  subspace, iterates orthogonal to that subspace make zero progress.
- **Counterexample**: `Papers.arxiv_2206_12554.not_necoara_averaged_rbk_unrestrained_dist`
  (`Papers/arxiv_2206_12554/BackgroundAndEstimates.lean:244`) exhibits `A = 1` on `Fin 2 × Fin 2`
  (full rank, unit-norm rows), consistent right-hand side `b = 0`, constant block size `1` under
  `D = PMF.pure {0}`, and `x₀ = ![0, 1]`, violating the bound at `k = 1`.
- **Amended theorems**: `necoara_averaged_rbk_convergence` (explicitly assuming uniform marginals
  `∀ i : m, D.toMeasure.real {τ | i ∈ τ} = s / Fintype.card m`) and
  `necoara_averaged_rbk_uniformRowFinset_convergence` (for uniform `s`-subsets `uniformRowFinsetPMF`).

### 2. Dimension Factor in Theorem 1.4 (`arxiv_new.tex:447–452`)

- **Compiled source**: Theorem 1.4 (`arxiv_new.tex:450`) prints the noisy randomized Kaczmarz
  error horizon as
  $$\mathbb{E}\left(\|x_k - x^\star\|^2\right) \le \left(1 - \frac{\sigma_{\min}^2}{\|A\|_F^2}\right)^k \|x_0 - x^\star\|^2 + \frac{n}{\sigma_{\min}^2} \|r\|_\infty^2.$$
- **Note**: The noise vector $r$ lies in $\mathbb{R}^m$, so $\|r\|_2^2 \le m \|r\|_\infty^2$,
  yielding row count $m$ rather than column count $n$ in the $\ell^\infty$ noise horizon
  (for overdetermined systems $m > n$, $n / \sigma_{\min}^2$ understates the bound).
- **Counterexample**: `Papers.arxiv_2206_12554.not_needell_noisy_rk_col_dim_horizon`
  (`Papers/arxiv_2206_12554/BackgroundAndEstimates.lean:294`) constructs a `6 × 2` full-rank
  unit-row matrix (`balancedTwoColMatrix 3`, $\sigma_{\min}^2 = 3$), `b = 0`, `x_star = x₀ = 0`,
  and unit noise `r = 1`, where the one-step expected squared error equals `1 > 2 / 3 = (2 / 3) * 1`.
- **Amended theorems**: `needell_noisy_rk_l2_convergence` (horizon `‖r‖₂^2 / σ_min(A)^2`) and
  `needell_noisy_rk_convergence` (horizon `(|m| / σ_min(A)^2) * ‖r‖_\infty^2`).

### 3. Unit-Row Normalization and Cardinality Scaling in Theorem 1.7 (`arxiv_new.tex:492–505`)

- **Compiled source**: Theorem 1.7 (`arxiv_new.tex:492–505`) states Steinerberger's QuantileRK
  contraction $(1 - c_{A, \beta, q})^k$ without stating row normalization $\norm{a_i} = 1$ and
  for general real parameters $\beta < q < 1 - \beta$.
- **Note**:
  1. Without unit-norm rows, `steinerbergerRate A β q` scales quadratically with `A`, whereas
     Kaczmarz row projections are scale-invariant, allowing `steinerbergerRate A β q > 1`.
  2. Even with unit-norm rows, when $q m \notin \mathbb{N}$, accepted blocks of size $\lceil q m \rceil$
     give contraction factor $1 - (q m / \lceil q m \rceil) c_{A, \beta, q}$ rather than
     $1 - c_{A, \beta, q}$, and rejection sampling from $[m]$ gives factor $1 - q c_{A, \beta, q}$.
- **Counterexamples**:
  - `Papers.arxiv_2206_12554.not_steinerberger_without_unit_rows`
    (`Papers/arxiv_2206_12554/BackgroundAndEstimates.lean:668`) on `Fin 2 × Fin 1` with `A = 10`,
    `β = 0`, and `q = 1 / 2` (`q m = 1 ∈ ℕ`).
  - `Papers.arxiv_2206_12554.not_steinerberger_noninteger_qm`
    (`Papers/arxiv_2206_12554/BackgroundAndEstimates.lean:691`) on `Fin 2 × Fin 1` with unit-norm
    rows `A = 1`, `β = 0`, and `q = 1 / 10` (`q m = 1 / 5 ∉ ℕ`).
- **Amended theorems**: `steinerberger_quantileRK_block_general_convergence` (general `q ∈ (β, 1 - β)`),
  `steinerberger_quantileRK_block_convergence` (exact rate under `Nat.ceil (q * |m|) = q * |m|`),
  and `steinerberger_quantileRK_reject_convergence` (rejection-sampling QuantileRK with rate `q * c`).

### 4. Strict `< Q_q(x)` Block Selection in Pseudocode vs. Tie-Breaking (Algorithms 1, 2, 3, `arxiv_new.tex:583`, `952`, `1038`)

- **Compiled source**: Algorithms 1, 2, and 3 (`arxiv_new.tex:583`, `952`, `1038`) define the
  accepted row set using strict inequality $\tau = \{i \in [m] : |a_i^\top x_{k-1} - b_i| < Q_q(x_{k-1})\}$,
  whereas the convergence proof (Section 3.2, `arxiv_new.tex:680–682`) uses
  $|b_i - a_i^\top x_k| \le Q_q(x_k)$ and cardinality $|\tau| = q m$.
- **Note**: When residuals tie at $Q_q(x_{k-1})$, strict `< Q_q(x_{k-1})` can yield
  $\tau = \emptyset$ and leave the iterates unchanged, even under full rank, unit-norm rows, and
  $\beta = 0$.
- **Counterexample**: `Papers.arxiv_2206_12554.not_quantileABKStrictIter_convergence`
  (`Papers/arxiv_2206_12554/DeterministicConvergence.lean:778`) exhibits a `4 × 2` full-rank
  unit-row matrix (`axisBlockMatrix 2`), `b = 0`, `β = 0`, `q = 3 / 4`, and `x₀ = ![1, 1]`, where
  every residual equals `1 = Q_q(x₀)` and `quantileABKStrictIter` stalls at `x₀` for all `k ≥ 1`.
- **Amended formalization**: `IsQuantileBlock` and `quantileBlock` formalize the tie-broken
  `≤ Q_q(x)` selection of size `⌈q |m|⌉` matching the proof, under which `quantileABK_main_convergence_proof`,
  `quantileABK_main_convergence_stmt`, and `quantileABK_clamped_convergence` hold.

### 5. Coefficient `c_2` and Step-Size Guard in Theorem 1.8 & Corollary 1.9 (`arxiv_new.tex:513–544`, `699`, `737–756`)

- **Compiled source**:
  1. Theorem 1.8 (`arxiv_new.tex:525`) writes the third term of $c_2$ with denominator $q^2 m(1 - q - \beta)$,
     whereas the derivation in Eq. (8) (`arxiv_new.tex:726`, `741`) and Corollary 1.9
     (`arxiv_new.tex:775`) yields $q^2 m^2(1 - q - \beta)$.
  2. Corollary 1.9 (`arxiv_new.tex:538`) states the optimal step size in Eq. (2),
     $\alpha_{\mathrm{opt}} = q m (1 - \varepsilon) / (\sigma_{\max}^2 - \varepsilon(2 - \varepsilon)\sigma_{q-\beta,\min}^2)$,
     under the assumptions of Theorem 1.8, and the proof (`arxiv_new.tex:699`) notes the positivity
     requirement $2\alpha / |\tau| - \alpha^2 \sigma_{\max}^2 / |\tau|^2 \ge 0$ (more precisely,
     $\frac{\alpha}{|\tau|}(\sigma_{\max}^2 + \sigma_{q-\beta,\min}^2) \le 2$ for the PSD Loewner step on Term 1).
- **Note**:
  1. For $m \ge 1$, the printed `c_{2, stmt}` upper-bounds `c_{2, proof}` (`quantileABKC2Proof_le_quantileABKC2Stmt`),
     so both `1 - c_1^2 / (4 c_2)` rates are valid whenever the step-size bound holds.
  2. When $2 \sigma_{q-\beta,\min}^2 > \sigma_{\max}^2$ (which can occur for nearly balanced systems
     satisfying all hypotheses of Theorem 1.8 and Corollary 1.9), the unconstrained formula Eq. (2)
     violates $(\alpha_{\mathrm{opt}} / |\tau|)(\sigma_{\max}^2 + \sigma_{q-\beta,\min}^2) \le 2$
     and overshoots on a single step.
- **Counterexample**: `Papers.arxiv_2206_12554.not_quantileABK_unclamped_optAlpha_convergence`
  (`Papers/arxiv_2206_12554/DeterministicConvergence.lean:819`) constructs a `140 × 2` full-rank
  unit-row system (`axisBlockMatrix 70`, `β = 1 / 140`, `q = 137 / 140`, `σ_{q-β, min}^2 = 66`,
  `‖A‖^2 = 70`) satisfying every printed hypothesis of Corollary 1.9, yet `‖x 1 - x_star‖^2 > ‖x₀ - x_star‖^2`
  for every `IsQuantileABKSeq` using the unconstrained Eq. (2).
- **Amended theorems**: `quantileABKIter_main_convergence_of_two_mul_le` (under `2 * σ_{q-β, min}^2 ≤ ‖A‖^2`),
  `quantileABK_main_convergence_proof`, `quantileABK_epsilon_convergence` (under the explicit step guard),
  and `quantileABK_clamped_convergence` (clamping `α / ⌈q |m|⌉` at `2 / (‖A‖^2 + σ_{q-β, min}^2)`).

### 6. Subgaussian-Type Model and High-Probability Spectral Bounds (Definition 1.5, Proposition 3.6, Theorem 3.8, `arxiv_new.tex:465–474`, `798–826`)

- **Compiled source**:
  1. Definition 1.5 (`arxiv_new.tex:465–474`) requires unit-norm rows,
     mean-zero isotropic rows $\sqrt{n} a_i$, $\psi_2$-norm $\le K$, and entrywise density bounded
     by $D\sqrt{n}$, without explicitly stating row independence or uniform 1D directional density
     bounds $\langle a_i, x \rangle$ on the sphere.
  2. Proposition 3.6 (`arxiv_new.tex:798–807`) requires
     $m/n > C_1 \delta^{-1} \log(D K / \delta)$ and prints lower probability bound
     $1 - 3 \exp(C_2 \delta m)$ (with $+C_2 \delta m$ instead of $-C_2 \delta m$; Corollary 3.7 at
     `arxiv_new.tex:814` prints the negative exponent $-C_2 (q - \beta) m$).
  3. Theorem 3.8 (`arxiv_new.tex:821–826`) states $\sigma_{\max}^2 \le (1 + C K^2)(m/n)$
     with probability at least $1 - 2\exp(-c m)$ without explicitly writing $n \le m$.
- **Discrepancies and counterexamples**:
  1. **Row independence**: Repeating a single random vector across all `m` rows satisfies
     `IsSubgaussianTypeLiteral` (`not_subgaussian_opNorm_of_literal_without_indep` at
     `SubgaussianSpectrum.lean:522`, `not_haddock_prop_of_literal_without_indep` at
     `SubgaussianSpectrum.lean:901`) while failing Proposition 3.6 for arbitrarily large `m` and
     failing Theorem 3.8 at `n = 3, K = 3` for any `C < 2 / 9`.
  2. **Exponent sign and logarithm floor in Proposition 3.6**: With `D K / δ < e`, `log(D K / δ)`
     can be negative (on `uniformSphereRandomMatrix3 1` with `n = 3, K = 3, D = 1 / (2 √3), δ = 1`,
     `m/n = 1/3` trivially exceeds any positive multiple of `log(√3 / 2) < 0` while all submatrices
     are rank `≤ 1 < 3`: `not_haddock_prop_unguarded_neg_log`, `SubgaussianSpectrum.lean:934`).
     And in Proposition 3.6, `1 - 3 exp(+C_2 δ m) < 0` makes the printed probability bound trivial
     until `+` is corrected to `-`.
  3. **Aspect ratio `n ≤ m` in Theorem 3.8**: Unit-norm rows force `‖A‖^2 ≥ 1`, so
     `(1 + C K^2)(m/n) ≥ 1` requires `n / m ≤ 1 + C K^2` (and `n ≤ m` is a sufficient aspect-ratio
     hypothesis used in `subgaussian_opNorm_sq_le_prob`). Fixing `n = 3, K = 3`,
     `not_subgaussian_opNorm_without_tallness` (`SubgaussianSpectrum.lean:489`, at `m = 1, n = 3`)
     and `not_subgaussian_opNorm_of_literal_without_indep` (`SubgaussianSpectrum.lean:522`) refute
     Theorem 3.8 for `C < 2 / 9`.
- **Amended formalization**: `IsSubgaussianType` (`SpectralModel.lean:247`) includes mutual row
  independence and uniform 1D unit-direction density bounds (verified on `uniformSphereRandomMatrix3`
  in `isSubgaussianType_uniformSphereRandomMatrix3` and `isSubgaussianType_uniformSphereRandomMatrix3_sharp`);
  `subgaussian_opNorm_sq_le_prob` assumes `n ≤ m`; and `subgaussian_restrictedMinSingularValue_ge_prob`
  uses `1 - 3 * exp(-haddockPropC2 * δ * m)` and `max 1 (Real.log (D * K / δ))` (matching the
  printed formula whenever `e ≤ D * K / δ` in `subgaussian_restrictedMinSingularValue_ge_prob_of_exp_le`).

### 7. Subgaussian Threshold Eq. (3), Theorem 1.6 Exponent and Corruption Bound, and Line `568` Scaling (`arxiv_new.tex:481–483`, `551`, `565`, `568`)

- **Compiled source**:
  1. Theorem 1.10 (`arxiv_new.tex:551`, Eq. (3)) defines
     $\varepsilon := \beta / (C_3 (1 - q + \beta)(q - \beta)^6)$ and requires $0 \le \varepsilon < 1$,
     stating at lines `559–565` that $c_{\varepsilon,q,\beta}$ depends on $(\varepsilon, q, \beta)$
     and $c_q, C_q$ depend only on $q$.
  2. Theorem 1.6 (`arxiv_new.tex:481–483`) writes
     $\mathbb{E}(\|x_k - x^\star\|^2) \le (1 - C_q/n) \|x_0 - x^\star\|^2$ without the exponent
     `^k`, and states convergence whenever $\beta \le \min(c_1 q^2, 1 - q)$ and $m \ge C n$.
  3. The concrete example (`arxiv_new.tex:568`) evaluates $C_{0.8486} \ge 0.0287$ over $80$
     iterations as decreasing the initial distance $10$ times.
- **Discrepancies and counterexamples**:
  1. Substituting Corollary 1.9 with Proposition 3.6 and Theorem 3.8 gives
     $\varepsilon^2 = \beta / (C_3 (1 - q - \beta)(q - \beta)^6)$ (with subtraction `1 - q - β` and
     a square root on the RHS, plus dependence of $C_3$, $C_q$, and $c_q$ on `(β, K, D)`). Using the
     printed formula `subgaussianPrintedEps` allows `0 ≤ ε_printed < 1` while the Corollary 1.9
     condition fails (`not_printed_subgaussianEps_cor_subst`, `SubgaussianQuantileRK.lean:704`,
     both for all `K, D, q` at small `β` and for `C_3 ≥ 1` at `q = 99/100, β = 1/100 - 1/100000`).
  2. Omitting the exponent `^k` in Theorem 1.6 (`arxiv_new.tex:481`) fails at `k = 0` whenever
     `x₀ ≠ x_star` and `C_q > 0` (`not_qrkconv_without_pow_k`, `SubgaussianQuantileRK.lean:820`).
  3. Printed threshold $\beta \le \min(c_1 q^2, 1 - q)$ and $m \ge C n$ in Theorem 1.6
     (`arxiv_new.tex:483`):
     - On isotropic Gaussian/spherical rows in high dimension $n \gtrsim \log(1/q)$, Haddock,
       Needell, Rebrova, and Swartworth (*SIAM J. Matrix Anal. Appl.*, 2022, Theorem 1) itself
       requires the sharper factor $\beta \le \min(c_1 q^2 / \sqrt{\log(1/q)}, 1 - q)$ (missing
       $1 / \sqrt{\log(1/q)}$ in `arxiv_new.tex:483`) as well as a $q$-dependent aspect-ratio
       threshold $m \ge C_q n$.
     - Moreover, under Definition 1.5 (`IsSubgaussianType`) alone—which
       only upper-bounds 1D directional densities by $D \sqrt{n}$ and allows mass $q - \beta/20$ to
       concentrate near $0$ while remaining mass sits at $|u_0| \ge 0.36$—the quadratic threshold
       $\beta \le \min(c_1 q^2, 1 - q)$ (in fact any $\beta \gg q^3$) already fails in dimension
       $n = 3$. `Papers.arxiv_2206_12554.not_qrkconv_of_quad_beta_subgaussianType`
       (`SubgaussianQuantileRKCounterexample.lean:1028`) constructs for every `c₁, C, η > 0`
       a weighted spherical product distribution `weightedSphereProductMeasure3 m q β` (`n = 3`,
       `K = 3`, `D = 4`) satisfying `IsSubgaussianType`, with $\beta \le \min(c_1 q^2, 1 - q)$
       and $m \ge 3 C$, together with fixed oblivious `(b, x_star, x₀)` (`corruptionRate ≤ β`)
       such that with probability $\ge 1 - \eta$, both `quantileRKBlockIterPMF` and
       `quantileRKRejectIterPMF` strictly exceed `(1 - C_q / 3) * ‖x₀ - x_star‖^2` at `k = 1`
       for every `C_q > 0`.
  4. Numerically, `(1 - 0.0287)^80 ≈ 0.0974 < 1 / 10` (`one_sub_rate_pow_80_lt_one_tenth`), which
     gives a $10\times$ reduction in **squared** Euclidean error $\|x_{80} - x^\star\|^2$, while
     exceeding $(1 / 10)^2$ (`one_hundredth_lt_one_sub_rate_pow_80`), so the unsquared distance
     drops by roughly $3.2\times$.
- **Amended and scoped theorems**: `subgaussianEps_sq`, `quantileABK_subgaussian_convergence`,
  `quantileABK_informal_subgaussian_convergence`, `subgaussian_quantileRK_block_convergence`,
  `subgaussian_quantileRK_reject_convergence`, and—for Theorem 1.6 in the scoped polynomial regime
  $\beta \le c_{K,D} q^6 (1 - q)$ derived from Theorem 1.7 + Proposition 3.6 + Theorem 3.8—both
  `subgaussian_quantileRK_convergence_of_poly_beta` and its strictly $\beta$-independent
  aspect-ratio/rate corollary `subgaussian_quantileRK_convergence_of_poly_beta_uniform`.

## Source & Attribution

- **Title**: *On block accelerations of quantile randomized Kaczmarz for corrupted systems of linear equations*
- **Author(s)**: Lu Cheng, Benjamin Jarman, Deanna Needell, Elizaveta Rebrova
- **Copyright**: Copyright © 2022 Lu Cheng, Benjamin Jarman, Deanna Needell, Elizaveta Rebrova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.12554 (`arXiv:2206.12554v3`); DOI: https://doi.org/10.1088/1361-6420/aca78a; *Inverse Problems*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory contains a Lean 4 formalization of `arxiv_new.tex`
(`arXiv:2206.12554`, *Inverse Problems*, 2022). All definitions, algorithms, lemmas,
propositions, theorems, corollaries, remarks, counterexamples, and the Section 4.3 projective vs.
averaged block separation are formalized and proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

- **Non-theorem experimental scope**: Empirical simulation figures and CPU timing plots in
  Section 4 are experimental plots rather than mathematical theorems;
  the pseudocode for subsampled QuantileABK (`SampledQABK`, Algorithm 2) is formalized
  (`sampledQABKStepPMF`, `sampledQABKStrictStepPMF`, `sampledQABKIterPMF`) with its theoretical
  convergence explicitly left to future work in Section 4.2, while the concrete numerical rate
  calculation (`arxiv_new.tex:568`) and the Section 4.3 `QuantilePBK` vs. `QuantileABK`
  separation are formally proved.
- **Discrepancies and repairs**: Compiled statement discrepancies, Lean 4 counterexamples, and
  amended statements are documented in `## Formalization Notes`. In particular, the cited
  Theorem 1.6 (Haddock et al., 2021) is formalized in the scoped
  polynomial corruption regime $\beta \le c_{K,D} q^6 (1 - q)$ obtained by combining
  Steinerberger's Theorem 1.7 with Proposition 3.6 and Theorem 3.8 (including a strictly
  $\beta$-independent aspect-ratio and rate corollary
  `subgaussian_quantileRK_convergence_of_poly_beta_uniform`), while
  `not_qrkconv_of_quad_beta_subgaussianType` refutes the printed $\beta \le \min(c_1 q^2, 1 - q)$
  bound on general `IsSubgaussianType` matrices (see `## Formalization Notes` §7, which also notes
  the missing $1 / \sqrt{\log(1/q)}$ factor in `arxiv_new.tex:483` for high-dimensional
  Gaussian/spherical models).

## Module Structure

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2206_12554.lean](Papers/arxiv_2206_12554/) | Top-level module re-exporting all eight paper modules |
| [Defs.lean](Papers/arxiv_2206_12554/Defs.lean) | Sparse corruption sets/rate, finite-sample quantiles, quantile blocks, and `QuantileABK`, `QuantileRK`, `SampledQABK`, `QuantilePBK` iterations |
| [SpectralModel.lean](Papers/arxiv_2206_12554/SpectralModel.lean) | Restricted minimum singular value `restrictedMinSingularValueSq`, `IsSubgaussianType` / `IsSubgaussianTypeLiteral`, rate/step constants, and Lemmas 3.1–3.3 |
| [BackgroundAndEstimates.lean](Papers/arxiv_2206_12554/BackgroundAndEstimates.lean) | Theorems 1.2–1.4 (`Strohmer–Vershynin`, `Necoara`, `Needell`), Theorem 1.7 (`Steinerberger`), and sharpness counterexamples |
| [DeterministicConvergence.lean](Papers/arxiv_2206_12554/DeterministicConvergence.lean) | Deterministic `QuantileABK` convergence (Theorem 1.8, Corollary 1.9, Remark 3.4, Remark 3.5 / `arxiv_new.tex:790–792`), step-size stability, and Section 4.3 `QuantilePBK` vs. `QuantileABK` separation |
| [SubgaussianSpectrum.lean](Papers/arxiv_2206_12554/SubgaussianSpectrum.lean) | Uniform-sphere matrix realizations `uniformSphereRandomMatrix3`, Theorem 3.8 (`‖A‖^2`), Proposition 3.6 & Corollary 3.7 (`σ_{δ, min}`), and sharpness counterexamples |
| [SubgaussianConvergence.lean](Papers/arxiv_2206_12554/SubgaussianConvergence.lean) | Subgaussian `QuantileABK` convergence (Theorems 1.10 and 1.1) and the numerical rate check at line `568` |
| [SubgaussianQuantileRK.lean](Papers/arxiv_2206_12554/SubgaussianQuantileRK.lean) | Subgaussian `QuantileRK` convergence in the scoped `O(q^6 (1 - q))` regime (Theorem 1.6), factor-of-`n` speedup comparison (`847–848`), formalization note counterexamples, and joint sphere-matrix witness |
| [SubgaussianQuantileRKCounterexample.lean](Papers/arxiv_2206_12554/SubgaussianQuantileRKCounterexample.lean) | Weighted-sphere `IsSubgaussianType` counterexample refuting the printed `β ≤ min(c_1 q^2, 1 - q)` and `m ≥ C n` statement of Theorem 1.6 (`arxiv_new.tex:483`) |

Reusable finite-support Markov contraction, row-submatrix singular-value monotonicity,
row-coherence estimates, and consistent/noisy/averaged-block Kaczmarz foundations live in
[RowSubmatrixGram.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/RowSubmatrixGram.lean)
and
[RandomizedKaczmarz.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/RandomizedKaczmarz.lean).

## Source Correspondence

| Source Reference (`arxiv_new.tex`) | Lean Declaration(s) in `Papers.arxiv_2206_12554` |
|:--- |:--- |
| Sec. 1.1 | `corruptedRows`, `uncorruptedRows`, `corruptionRate`, `absResidual`, `residualQuantile`, `IsQuantileBlock`, `quantileBlock` |
| Thm 1.1 | `quantileABK_informal_subgaussian_convergence` |
| Thm 1.2 | `strohmer_vershynin_rk_convergence` |
| Thm 1.3 | `necoara_averaged_rbk_convergence`, `necoara_averaged_rbk_uniformRowFinset_convergence`, `not_necoara_averaged_rbk_unrestrained_dist` |
| Thm 1.4 (Needell noisy RK) | `needell_noisy_rk_l2_convergence`, `needell_noisy_rk_convergence`, `not_needell_noisy_rk_col_dim_horizon` |
| Def 1.5 | `IsSubgaussianTypeLiteral`, `IsSubgaussianType`, `IsSubgaussianType.one_div_six_le_D`, `IsSubgaussianType.one_le_K`, `isSubgaussianType_uniformSphereRandomMatrix3` |
| Thm 1.6 | `subgaussian_quantileRK_block_convergence`, `subgaussian_quantileRK_reject_convergence`, `subgaussian_quantileRK_convergence_of_poly_beta`, `subgaussian_quantileRK_convergence_of_poly_beta_uniform`, `not_qrkconv_without_pow_k`, `not_qrkconv_of_quad_beta_subgaussianType` (scoped `O(q^6 (1 - q))` regime; printed `β ≤ min(c_1 q^2, 1 - q)` refuted) |
| Eq. (1) & Thm 1.7 | `restrictedMinSingularValueSq`, `steinerbergerRate`, `steinerberger_quantileRK_block_general_convergence`, `steinerberger_quantileRK_block_convergence`, `steinerberger_quantileRK_reject_convergence`, `not_steinerberger_without_unit_rows`, `not_steinerberger_noninteger_qm`, `steinerberger_quantileRK_corrupted_witness` |
| Thm 1.8, Eq. (7), Eq. (8) | `quantileABKC1`, `quantileABKC2Stmt`, `quantileABKC2Proof`, `quantileABK_main_convergence_proof`, `quantileABK_main_convergence_stmt`, `quantileABKIter_main_convergence_of_two_mul_le`, `not_quantileABK_unclamped_optAlpha_convergence` |
| Cor 1.9, Eq. (2) | `quantileABK_epsilon_convergence`, `quantileABK_epsilon_convergence_of_ceil_step`, `quantileABK_clamped_convergence` |
| Thm 1.10, Eq. (3), Eq. (4) | `subgaussianC3`, `subgaussianEps`, `subgaussianStepCoeff`, `subgaussianOptAlpha`, `subgaussianABKExactRate`, `subgaussianABKRate`, `quantileABK_subgaussian_convergence`, `quantileABK_subgaussian_exact_ceil_convergence`, `not_printed_subgaussianEps_cor_subst` |
| Line `568` numerical check | `one_sub_rate_pow_80_lt_one_tenth`, `one_hundredth_lt_one_sub_rate_pow_80` |
| Alg 1 | `strictQuantileBlock`, `quantileABKStrictIter`, `quantileBlock`, `quantileABKIter`, `IsQuantileABKSeq`, `not_quantileABKStrictIter_convergence` |
| Lems 3.1–3.3 | `residualQuantile_le`, `sum_abs_inner_rowLp_le_sigma_max`, `norm_sum_rowLp_sq_le_sigma_max_sq` |
| Rem 3.4 & Rem 3.5 (`790–792`) | `quantileABK_suboptimal_step_rate`, `quantileABK_suboptimal_step_convergence`, `one_le_card_div_opNorm_sq_of_hasUnitNormRows` |
| Prop 3.6 & Cor 3.7 | `subgaussian_restrictedMinSingularValue_ge_prob`, `subgaussian_restrictedMinSingularValueSq_ge_prob`, `subgaussian_restrictedMinSingularValueSq_sub_ge_prob`, `not_haddock_prop_of_literal_without_indep`, `not_haddock_prop_unguarded_neg_log` |
| Thm 3.8 | `subgaussian_opNorm_sq_le_prob`, `not_subgaussian_opNorm_without_tallness`, `not_subgaussian_opNorm_of_literal_without_indep` |
| Rem 3.9 (`847–848`) & Joint Witness | `quantileABK_vs_quantileRK_subgaussian_rate_comparison`, `subgaussian_convergence_joint_witness` |
| Alg 2 | `sampledQABKStepPMF`, `sampledQABKStrictStepPMF`, `sampledQABKIterPMF` |
| Sec 4.3, Alg 3 | `projectiveBlockStep`, `quantilePBKStep`, `quantilePBKIter`, `IsQuantilePBKSeq`, `inner_projectiveBlockStep_eq_of_consistent`, `quantilePBK_fails_while_quantileABK_converges` |

## Building & Checking

```bash
lake build
lake exe axioms --module Papers.arxiv_2206_12554
```
