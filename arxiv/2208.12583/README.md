# `arxiv-2208.12583` — On the Computation of the SVD of Fourier Submatrices

`sorry`-free Lean 4 (`v4.36.0`) formalization of Simon Dirckx, Daan Huybrechs, and Robbe
Ongenae, *On the computation of the SVD of Fourier submatrices*
(`fouriersub.tex`, `arXiv:2208.12583v1`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Reusable Library Prerequisite (`PaperLib`)

General spectral-simplicity and commuting-eigenvector theory for unreduced upper Hessenberg and
real symmetric tridiagonal matrices is formalized in `PaperLib`:

- `PaperLib/Analysis/Matrix/UnreducedTridiagonal.lean`
  - Forward elimination and `dim E_μ ≤ 1` for unreduced upper Hessenberg and `symTridiag` matrices
  - Strict ordering (`StrictAnti eigenvalues₀`, `StrictMono eigenvaluesInc`) and injectivity of
    eigenvalues
  - Simultaneous eigenvector inheritance and simultaneous orthogonal diagonalization
    (`Uᵀ S U = diagonal l`) for commuting matrices

## Paper Modules (`Papers.arxiv_2208_12583`)

Exported through the umbrella module `Papers/arxiv_2208_12583.lean` (with all declarations inside
`namespace Papers.arxiv_2208_12583`):

| Module | Source sections | Key formalized results |
|:--- |:--- |:--- |
| `FourierSubmatrix.lean` | Sec. 1, Sec. 1.1 (Eq. (1), Footnote 1), Sec. 2.6 (Eq. (14)) | Twiddle factor `ω`, DFT matrix & inversion, diagonal shifts `D_n^α`, leading/wrapped submatrices `A, B`, `A = R_p F E_q`, Vandermonde rank `min p q`, `0 < σ_k` (`k < min p q`), `σ_k ≤ √N` |
| `ProlateTridiag.lean` | Sec. 2.3 | Grünbaum's tridiagonal matrix `J(p, q)`, unreducedness (`b_k < 0`) for `q ≤ N` & `N ≠ 0`, simple strictly ordered spectrum, commuting eigenvector inheritance |
| `PeriodicProlate.lean` | Sec. 2.2 (Eqs. (3)–(6), Footnotes 1–2) | Centered window `C`, periodic prolate / Dirichlet kernel matrix `S(p, q)`, `Cᴴ C = S(p, q)` & `C Cᴴ = S(q, p)`, `λ_k(S) = σ_k^2`, eigenvector transfer, repaired `q = N` orthogonal projection `(N : ℝ)⁻¹ • S(p, N)` & exact range, **Note 1** disproofs |
| `CommutingTridiagonal.lean` | Sec. 2.3 | Unconditional intertwining `C J(p, q)_ℂ = J(q, p)_ℂ C`, Grünbaum's commutation relations `[J(p, q), S(p, q)] = 0` and `[J(q, p), S(q, p)] = 0`, simultaneous diagonalization, `(4, 3, 3)` non-converse witness |
| `ProlateSingularVectors.lean` | Sec. 2.4 (Eqs. (7)–(11)), Sec. 2.5 (Eqs. (12)–(13)) | Shifted singular vectors `v_k = D_q^{-(p-1)/2} ṽ_k` & `u_k = D_p^{(q-1)/2} ũ_k`, eigenvector chains to `Aᴴ A` & `A Aᴴ`, matched P-DPSS eigenbasis, `σ̂_k = u_k^* A v_k`, repaired phase normalization `(σ̂_k / |σ̂_k|) • u_k`, **Formalization notes 2 & 3** disproofs |
| `FourierSubmatrixSVD.lean` | Sec. 1.2 (Eq. (2)), Sec. 2.6 (Eq. (15)), Remark 1 | FFT matvec `A v_k = σ_k u_k`, `J(q, p)`/`S(q, p)` eigenvector recovery, Parseval energy `∑ σ_k^2 = p q`, constructive reduced SVD, full unitary SVD completion (`U ∈ U(p)`, `V ∈ U(q)`) for `A` and shifted `B` |
| `ProlateConditioning.lean` | Sec. 3.2 | Square `IsUnit A`, `PosDef S(p, p)`, `κ₂(A) = σ₀ / σ_{p-1} = √(λ_max(S)/λ_min(S))`, `κ₂(S) = κ₂(A)^2`, shift & `κ₂(F_N) = 1` invariance, `J(p, p)` extreme-eigenvector characterization, `(3, 2, 2)` witness `κ₂ = √3` |
| `HadamardDFT.lean` | Sec. 3.3 (Eq. (16)) | Hadamard DFT linking `F_N = G ⊙ H` and `G = F_N ⊙ conj(H)`, plateau ratio `N / (N + 1) < 1`, Schur/Frobenius approximation bounds, rank-`r` Hadamard matvec decomposition |
| `ProlateLocalization.lean` | Sec. 3.1, Sec. 3.4 | Column-wise DFT orthogonality/Parseval identities for `F_p U` & `F_q V`, passband energy localization (`σ_r^2` in passband, `N - σ_r^2` out-of-band), Parseval plateau cardinality bound, concrete joint SVD witnesses for `(3, 2, 2)`, `(3, 1, 2)`, `(3, 2, 1)` |

*(Note: Qualitative and empirical observations in the source—such as Remark 2 on logarithmic
plunge-region scaling and numerical floating-point experiments for `N = 128, 256, 512, 2000`—are
not formalized as theorems; all mathematical identities, inequalities, factorizations, and sharp
counterexamples in the source are formalized.)*

## Formalization Notes

The notes below record mathematical discrepancies identified in
`fouriersub.tex` (*On the computation of the SVD of Fourier
submatrices*, S. Dirckx, D. Huybrechs, R. Ongenae), together with exact source locations,
counterexamples, compiling Lean disproofs under all remaining original hypotheses, and sharp
amended theorems in `Papers.arxiv_2208_12583`.

---

### Note 1: Missing `1/N` Normalization and Missing `Even p` Hypothesis for `S(p, N)` Orthogonal Projection

- **Source location**: `fouriersub.tex`, Section 2.2 (*The periodic prolate matrix*),
  line 143:
  > *In the special case where $q=N$, one can verify that $S(p,N)$ is an orthogonal projection onto
  > $\text{span}\{(\omega^{-(j-1)((k-1)/2)})_{j=1}^{N}\mid k\in \{2,4,\ldots,p\}\cup\{2N-p+2,2N-p+4,\ldots,2N\}\}$.*
- **Mathematical discrepancies & counterexamples**:
  1. **Missing `1/N` scaling**: Since `S(p, N) * S(p, N) = N • S(p, N)` and
     `trace S(p, N) = N * p`, the nonzero eigenvalues of `S(p, N)` equal `N` rather than `1`.
     Thus `S(p, N)` fails idempotence (`S(p, N)^2 ≠ S(p, N)`) for every `N ≥ 2` and `1 ≤ p ≤ N`
     (in particular at `(N, p) = (2, 1)`, where `S(1, 2)^2 = 2 • S(1, 2) ≠ S(1, 2)`).
  2. **Missing `Even p` parity restriction on the spanning index set**: The formula
     `{2, 4, ..., p} ∪ {2N - p + 2, 2N - p + 4, ..., 2N}` matches the true range of `S(p, N)` when
     `Even p`, but fails for odd `p`:
     - At `(N, p) = (3, 1)`, `{2, 4, ..., 1}` and `{7, 9, ..., 6}` are both empty, giving a span
       of dimension `0`, whereas `rank S(1, 3) = 1`.
     - At `(N, p) = (4, 3)`, `{2, 4, ..., 3} ∪ {7, 9, ..., 8} = {2, 7}` has at most `2` generators
       (dimension `≤ 2 < 3 = rank S(3, 4)`), and its `k = 2` vector `j ↦ exp(-2πi j / 8)` does
       not lie in `range S(3, 4)` (its dot product with `w = (1, -1, 1, -1) ∈ ker S(3, 4)^T` is
       nonzero).
- **Compiling Lean disproofs** (`Papers/arxiv_2208_12583/PeriodicProlate.lean`):
  - `Papers.arxiv_2208_12583.not_isStarProjection_periodicProlateMatrix` (general disproof for all `2 ≤ N`, `1 ≤ p ≤ N`)
  - `Papers.arxiv_2208_12583.erratum_periodicProlateMatrix_not_isStarProjection_two_one` (`(N, p) = (2, 1)`)
  - `Papers.arxiv_2208_12583.erratum_periodicProlateMatrix_range_odd_one` (`(N, p) = (3, 1)`)
  - `Papers.arxiv_2208_12583.erratum_periodicProlateMatrix_range_odd_three` (`(N, p) = (4, 3)`)
- **Sharp amended theorems** (`Papers/arxiv_2208_12583/PeriodicProlate.lean`):
  - `Papers.arxiv_2208_12583.sq_periodicProlateMatrix_right_full`,
    `Papers.arxiv_2208_12583.isStarProjection_inv_smul_periodicProlateMatrix`, and
    `Papers.arxiv_2208_12583.isStarProjection_inv_smul_map_periodicProlateMatrix`: `(N : ℝ)⁻¹ • S(p, N)` is an
    orthogonal projection (`IsStarProjection`) of rank `p` for all `N ≠ 0` and `p ≤ N`.
  - `Papers.arxiv_2208_12583.range_mulVecLin_map_periodicProlateMatrix_right_full`: for all `N ≠ 0` and `p ≤ N`,
    `range S(p, N)_ℂ = span ℂ {j ↦ exp(2πi j (m - (p - 1)/2) / N) | m : Fin p}`.
  - `Papers.arxiv_2208_12583.range_mulVecLin_map_periodicProlateMatrix_right_full_even`: under the sharp parity
    hypothesis `Even p`, the source index formula `{2, 4, ..., p} ∪ {2N - p + 2, ..., 2N}` holds.

---

### Note 2: Conjugate-Phase Sign Discrepancy in Singular-Vector Normalization Eq. (13)

- **Source location**: `fouriersub.tex`, Section 2.5, Eq. (13) (line 236):
  > $\hat{\sigma}_k = u_k^* A v_k$, $\sigma_k = |\hat{\sigma}_k|$, and
  > $u_k \to \frac{|\hat{\sigma}_k|}{\hat{\sigma}_k} u_k$.
- **Mathematical discrepancy & counterexample**:
  Because $\hat{\sigma}_k = u_k^* A v_k$ is conjugate-linear (`star`-semilinear) in the left vector
  $u_k$, multiplying $u_k$ by $c = |\hat{\sigma}_k| / \hat{\sigma}_k$ produces
  $$(c u_k)^* A v_k = \overline{c}\,\hat{\sigma}_k = \frac{|\hat{\sigma}_k|}{\overline{\hat{\sigma}_k}} \hat{\sigma}_k = \frac{\hat{\sigma}_k^2}{|\hat{\sigma}_k|},$$
  which doubles the phase error instead of cancelling it and fails to equal the real positive
  singular value $|\hat{\sigma}_k|$ whenever $\operatorname{Im}(\hat{\sigma}_k) \ne 0$. Similarly,
  $A v_k = \sigma_k u_k$ fails for the updated left vector. At `(N, p, q) = (3, 2, 2)` with the
  leading `S(2, 2)` unit eigenvector `ṽ₀ = ũ₀ = (√2)⁻¹ • ![1, 1]`, we have
  `σ̂₀ = 3/2 + (√3/2) i` (`‖σ̂₀‖ = √3`, `σ̂₀.im ≠ 0`), so the source update `u_src = (|σ̂₀|/σ̂₀) • u₀`
  yields `u_src^* A v₀ = √3/2 + (3/2) i ≠ √3` and `A v₀ ≠ √3 u_src`.
- **Compiling Lean disproofs** (`Papers/arxiv_2208_12583/ProlateSingularVectors.lean`):
  - `Papers.arxiv_2208_12583.prolateSigmaProj_source_normalization_eq`
  - `Papers.arxiv_2208_12583.prolateSigmaProj_source_normalization_eq_norm_iff_im_eq_zero`
  - `Papers.arxiv_2208_12583.prolateSigmaProj_source_normalization_ne_of_im_ne_zero`
  - `Papers.arxiv_2208_12583.erratum_normalization_three_two_two_disproof` (`(N, p, q) = (3, 2, 2)`)
- **Sharp amended theorem** (`Papers/arxiv_2208_12583/ProlateSingularVectors.lean`):
  - `Papers.arxiv_2208_12583.prolateSigmaProj_matched_and_repaired_normalization`: updating `u_k ↦ (σ̂_k / |σ̂_k|) • u_k`
    (or equivalently updating the right singular vector `v_k ↦ (|σ̂_k| / σ̂_k) • v_k`) cancels the
    phase and guarantees `u'^* A v = √l`, `A v = √l • u'`, and `A^* u' = √l • v`.

---

### Note 3: Independent Decreasing-Eigenvalue Ordering Mismatch in Section 2.5

- **Source location**: `fouriersub.tex`, Section 2.5, Eqs. (12)–(13) (lines 228–237):
  > $\hat{\sigma}_k = u_k^* A v_k, \qquad 1 \le k \le \min(p,q)$
  > *where we have ordered the eigenvectors $v_k, u_k$ by decreasing corresponding eigenvalues.*
- **Mathematical discrepancy & counterexamples**:
  Independently ordering `v_k` and `u_k` by decreasing eigenvalues fails to yield matched singular
  pairs with `|u_k^* A v_k| = σ_k` under *either* reading of "corresponding eigenvalues":
  1. **Decreasing `J`-eigenvalues**:
     - At `(N, p, q) = (3, 1, 2)`, the largest eigenvalue of `J(1, 2)` is `1` (whose eigenvector
       `ṽ₀ = (√2)⁻¹ ![1, -1]` lies in `ker S(1, 2)` with `S`-eigenvalue `0`), while `J(2, 1)` has
       `ũ₀ = ![1]` with `S`-eigenvalue `2`; hence `u₀^* A v₀ = 0 ≠ √2 = σ₀`.
     - Even for square `(N, p, q) = (3, 2, 2)`, ordering by decreasing `J(2, 2)` eigenvalues
       (`1/2 > -1`) assigns `(1, √3)` in strictly increasing order rather than `(σ₀, σ₁) = (√3, 1)`.
  2. **Decreasing `S`-eigenvalues**:
     - When `S(p, q)` has repeated eigenvalues, independent decreasing `S`-ordering can pair
       orthogonal `J`-eigenspaces. At `(N, p, q) = (4, 3, 3)`, `S(3, 3)` has maximum eigenvalue
       `4` with multiplicity `2`, spanned by orthogonal `J(3, 3)` eigenvectors
       `w₁ = (√2)⁻¹ ![1, 0, -1]` (`μ = 0`) and `w₂ = (√6)⁻¹ ![1, 2, 1]` (`μ = -√2`). Pairing
       `w₁` on the right with `w₂` on the left at `k = 0` yields `u₀^* A v₀ = 0 ≠ 2 = σ₀`.
- **Compiling Lean disproofs** (`Papers/arxiv_2208_12583/ProlateSingularVectors.lean`):
  - `Papers.arxiv_2208_12583.erratum_ordering_J_three_one_two_disproof`
  - `Papers.arxiv_2208_12583.erratum_ordering_J_three_two_two_reversed`
  - `Papers.arxiv_2208_12583.erratum_ordering_S_four_three_three_disproof`
- **Sharp amended theorems** (`Papers/arxiv_2208_12583/ProlateSingularVectors.lean`,
  `Papers/arxiv_2208_12583/FourierSubmatrixSVD.lean`):
  - `Papers.arxiv_2208_12583.exists_matched_prolateLeftSingularVec_of_pos`,
    `Papers.arxiv_2208_12583.exists_ordered_prolateSingularVec_eigenbasis`,
    `Papers.arxiv_2208_12583.prolateSigmaProj_matched_and_repaired_normalization`,
    `Papers.arxiv_2208_12583.exists_fft_prolateSingularVec_basis`, and
    `Papers.arxiv_2208_12583.exists_reduced_prolate_svd`:
    ordering `ṽ_r` (`0 ≤ r < min p q`) by decreasing positive `S(p, q)` eigenvalues `σ_r^2 > 0`
    and pairing each `ṽ_r` with the unit `J(q, p)` eigenvector `ũ_r` having the **same** simple
    `J`-eigenvalue `μ_r` (or directly setting `u_r = σ_r⁻¹ A v_r` via Eq. (15)) recovers exact
    matching `|u_r^* A v_r| = σ_r` and the full/reduced SVD `A = U Σ V^*`.

## Source & Attribution

- **Title**: *On the Computation of the SVD of Fourier Submatrices*
- **Author(s)**: S. Dirckx, D. Huybrechs, R. Ongenae
- **Copyright**: Copyright © 2022–2023 S. Dirckx, D. Huybrechs, R. Ongenae (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.12583v1 (`arXiv:2208.12583v1`, submitted 2022-08-26); published version DOI: https://doi.org/10.1007/s10915-023-02171-z (*Journal of Scientific Computing*, 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
