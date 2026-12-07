# Randomized K-FACs: Speeding up K-FAC with Randomized Numerical Linear Algebra

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the matrix-algebraic identities, exponential moving average (EMA)
Kronecker-factor spectral decay bound, and Woodbury low-rank inversion formulas from Constantin
Octavian Puiu, *Randomized K-FACs: Speeding up K-FAC with Randomized Numerical Linear Algebra*
(`arXiv:2206.15397v3`). All formalized theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Strict versus non-strict eigenvalue threshold in Proposition 3.1

- **Source location**: `Randomized_KFACS_arxiv_v3.tex`
  (`arXiv:2206.15397v3`), Section 3, Proposition 3.1 (statement vs. final sentence of proof).
- **Note**: The statement of Proposition 3.1 asserts that at most $\min(r_\epsilon n_M, d_M)$
  eigenvalues of $\bar{\mathcal{M}}_k$ are strictly *above* $\epsilon \lambda_M$
  ($\lambda_i > \epsilon \lambda_M$), whereas the motivating sentence in Section 3 and the final
  sentence of its proof write that at most $n_M r_\epsilon$ eigenvalues satisfy the non-strict
  inequality $\lambda_i \geq \epsilon \lambda_M$. When $\log(\alpha \epsilon) / \log(\rho)$ is a
  positive integer, so that $r_\epsilon = \lceil \log(\alpha \epsilon) / \log(\rho) \rceil$
  satisfies $\rho^{r_\epsilon} = \alpha \epsilon$, the tail bound
  $\lambda_{\max}(\bar{\mathcal{M}}_{\text{old}}) \leq \sigma_M^2 \rho^{r_\epsilon} = \alpha \epsilon \sigma_M^2 \leq \epsilon \lambda_M$
  permits eigenvalues at indices $i \geq r_\epsilon n_M$ to equal $\epsilon \lambda_M$ exactly,
  exceeding the count $\min(r_\epsilon n_M, d_M)$ under the non-strict inequality $\geq$.
- **Lean counterexample and sharp statement**:
  - `Papers.arxiv_2206_15397.exists_nontrivial_ema_decay_witness` (in
    `Papers/arxiv_2206_15397/SpectralDecayExamples.lean`) constructs a concrete non-degenerate
    sequence of matrices $M_i \in \mathbb{R}^{3 \times 1}$ ($d_M = 3$, $n_M = 1$) with parameters
    $\rho = \alpha = \epsilon = 1/2$ and $\sigma_M = 2$, yielding
    $\bar{\mathcal{M}}_0 = \operatorname{diag}(1, 2, 1)$, $\lambda_M = 2 = \alpha \sigma_M^2$, and
    $r_\epsilon = 2$. All $3 > \min(2, 3) = 2$ eigenvalues satisfy
    $\lambda_i \geq \epsilon \lambda_M = 1$, while only $1 \leq \min(2, 3)$ eigenvalue satisfies the
    strict inequality $\lambda_i > \epsilon \lambda_M = 1$.
  - `Papers.arxiv_2206_15397.proposition_3_1_eigenvalue_decay_bound` (in
    `Papers/arxiv_2206_15397/ExponentialAverageSpectrum.lean`) proves both the index-wise bound
    $\lambda_j(\bar{\mathcal{M}}_k) \leq \epsilon \lambda_M$ for all $j \geq r_\epsilon n_M$ and the
    sharp strict cardinality bound
    $|\{j \mid \lambda_j(\bar{\mathcal{M}}_k) > \epsilon \lambda_M\}| \leq \min(r_\epsilon n_M, d_M)$.

## Source & Attribution

- **Title**: *Randomized K-FACs: Speeding up K-FAC with Randomized Numerical Linear Algebra*
- **Author(s)**: Constantin Octavian Puiu
- **Copyright**: Copyright © 2022 Constantin Octavian Puiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.15397 (`arXiv:2206.15397v3`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all rigorous mathematical definitions, matrix identities, and spectral
theorems in the compiled source (`Randomized_KFACS_arxiv_v3.tex`,
`arXiv:2206.15397v3`):

- **Section 2.1 & Algorithm 1 (K-FAC Matrix Algebra & Damped Inversion)**: Single-layer Kronecker
  blocks `(A * Aᵀ) ⊗ₖ (G * Gᵀ)` and multi-layer block-diagonal K-FAC Fisher matrix
  `kfacFisherMatrix` (Eq. (4)), symmetry and positive semidefiniteness, the Kronecker vectorization
  identity `(Bᵀ ⊗ₖ A) *ᵥ vec(X) = vec(A * X * B)` and its symmetric inverse corollary, damped
  eigendecomposition inversion `U * diagonal (fun i ↦ (d i + γ)⁻¹) * Uᵀ`, and the finite-horizon
  EMA recurrence `ℳ̄_k = ρ • ℳ̄_{k-1} + (1 - ρ) • (M_k * M_kᵀ)` initialized at `ℳ̄_{-1} = 1`.
- **Sections 2.2–2.3 & Algorithms 2–3 (RSVD & SREVD Projections)**: Rank-`r` Randomized SVD
  (`RSVD`, Algorithm 2) and Symmetric Randomized EVD (`SREVD`, Algorithm 3) projection operators,
  decompositions of approximation error into projection error (`X - Q Qᵀ X` vs two-sided
  `X - Q Qᵀ X Q Qᵀ`) and truncation error, column-orthonormality preservation, and vanishing of
  row-space projection error for symmetric matrices.
- **Section 3 & Proposition 3.1 (EMA Eigenspectrum Decay)**: The infinite-horizon EMA matrix
  series `ℳ̄_k = (1 - ρ) • ∑' m : ℕ, ρ ^ m • (M (k - m) * (M (k - m))ᵀ)` (Eq. (6)), entrywise and
  matrix summability under uniform singular-value bounds, positive semidefiniteness, stationarity
  under the EMA recurrence, the decomposition `ℳ̄_k = ℳ̄_old(r) + ℳ̄_new(r)`, the tail bound
  `λ_max(ℳ̄_old(r)) ≤ σ_M^2 * ρ^r` (Eq. (9)), the rank bound `rank(ℳ̄_new(r)) ≤ r * n_M`, and
  **Proposition 3.1** (Eq. (7)) proving that for `r_ε = ⌈log(α * ε) / log(ρ)⌉`, at most
  `min(r_ε * n_M, d_M)` eigenvalues of `ℳ̄_k` strictly exceed `ε * λ_M`.
- **Sections 4.1–4.3 (Woodbury Low-Rank Inversion, RS-KFAC, SRE-KFAC & Cutoff Counts)**: The
  Woodbury identity `(γ • 1 + U * D * Vᵀ)⁻¹ = γ⁻¹ • (1 - U * (γ • D⁻¹ + Vᵀ * U)⁻¹ * Vᵀ)` (Eq. (13)),
  the exact algebraic equivalence of `RS-KFAC` (Algorithm 4) and `SRE-KFAC` (Algorithm 5) when
  `V = U`, consistency with damped eigendecomposition inversion (including end-to-end range capture
  via `SREVD`), and the explicit retained-mode counts `29184` (for `ρ = 0.95` in K-FAC) and `2304`
  (for `ρ = 0.5` in KLD-WRM).

Informal heuristic complexity remarks (Section 4.4) and empirical deep-learning benchmarks on
CIFAR-10 / VGG16 (Section 5) are outside the scope of this formalization.

## Module Organization

- `Papers/arxiv_2206_15397.lean`: Top-level umbrella re-exporting all modules in
  `namespace Papers.arxiv_2206_15397`.
- `Papers/arxiv_2206_15397/KfacAlgebra.lean`: K-FAC Kronecker blocks, multi-layer block-diagonal
  Fisher approximation, Kronecker vectorization and inverse formulas, damped eigendecomposition
  inversion (Algorithm 1), Woodbury low-rank inversion (Eq. (13)), and `RS-KFAC` / `SRE-KFAC`
  inverse operators (Algorithms 4 and 5).
- `Papers/arxiv_2206_15397/RandomizedLowRank.lean`: Randomized SVD (`RSVD`, Algorithm 2) and
  Symmetric Randomized EVD (`SREVD`, Algorithm 3) projections, error decompositions, and
  end-to-end exact recovery with `SRE-KFAC`.
- `Papers/arxiv_2206_15397/ExponentialAverageSpectrum.lean`: Finite-horizon and infinite-horizon
  EMA Kronecker factors, tail/recent decomposition, Weyl eigenvalue perturbation argument, and
  Proposition 3.1 (`proposition_3_1_eigenvalue_decay_bound`).
- `Papers/arxiv_2206_15397/SpectralDecayExamples.lean`: Numerical cutoff instantiations (`29184`
  and `2304` modes) and a non-degenerate `3 × 3` intended-domain witness illustrating the strict
  versus non-strict threshold boundary in Proposition 3.1.
- `## Formalization Notes`: Note on the strict versus non-strict threshold inequality
  in the proof of Proposition 3.1.
