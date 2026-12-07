# Norm and Numerical Radius Inequalities for Operator Matrices (`arXiv:2206.12966`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Fuad Kittaneh, Hamid Reza Moradi, and Mohammad Sababheh, *"Norm and numerical radius inequalities for operator matrices"* (`arXiv:2206.12966`), covering every definition, lemma, theorem, corollary, remark, sharpness example, and cited prerequisite across Sections 1–3 of `main.tex`.

## Formalization Notes

The notes below record the statement discrepancies encountered when formalizing `main.tex` (*"Norm and numerical radius inequalities for operator matrices"*, `arXiv:2206.12966`, submitted `2022-06-26`), together with the repaired Lean statements and machine-checked counterexamples.

### 1. Real vs. Complex Scope of Lemma 1.3 (Section 1, lines 85–92)

- **Source statement** (`main.tex`, lines 85–92, citing Johnson–Spitkovsky–Gottlieb, Theorem 1): states that for a $2 \times 2$ matrix $X = \begin{bmatrix} a & b \\ c & d \end{bmatrix}$ with $a, b, c, d \in \mathbb{R}$,
  $$\omega(X) = \frac{|a + d| + \sqrt{(a - d)^2 + (b + c)^2}}{2}.$$
- **Note**: While the formula holds unrestrictedly on the real Hilbert space $\mathbb{R}^2$, the paper's standing setting (line 52) is a **complex** Hilbert space $\mathcal{H}$. Viewing the same real-entry matrix $X$ as an operator on $\mathbb{C}^2$ can increase the numerical radius when $b c < 0$ (by Johnson–Spitkovsky–Gottlieb, Theorem 1, the formula holds over $\mathbb{C}^2$ if and only if $|a + d|\sqrt{(a - d)^2 + (b + c)^2} + (a - d)^2 + 4 b c \ge 0$, which fails for instance when $a = d = 0$ and $b c < 0$ because imaginary-component vectors $x = \frac{1}{\sqrt{2}}(1, \mathrm{i})$ detect skew-symmetric contributions $(b - c) \mathrm{i}$). In particular, $0 \le b c$ is a sufficient condition for the formula to hold over $\mathbb{C}^2$.
- **Formalization & counterexample** (`Preliminaries.lean`):
  - Real `EuclideanSpace ℝ (Fin 2)` case: `numericalRadius_toEuclideanCLM_finTwo_real`.
  - Complex `EuclideanSpace ℂ (Fin 2)` case under $0 \le b c$: `numericalRadius_toEuclideanCLM_finTwo_complex_of_nonneg_mul`.
  - Complex counterexample when $b c < 0$: `exists_counterexample_lemma_01` exhibits $a = 0, b = 1, c = -1, d = 0$ on `EuclideanSpace ℂ (Fin 2)`, where the formula evaluates to `0` while $\omega(X) = 1$.
- **Impact on the paper**: Downstream in the paper, Lemma 1.3 is applied only at line 444 to matrices $\begin{bmatrix} \|A_{11}\| & \|A_{12}\| \\ \|A_{12}^*\| & \|A_{22}\| \end{bmatrix}$ whose off-diagonal entries are equal and nonnegative, so $b c = \|A_{12}\|^2 \ge 0$ holds there.

### 2. Adjoint Ordering in Lemma 1.4 (Section 1, lines 96–102)

- **Source statement** (`main.tex`, lines 96–102, citing Kittaneh, Lemma 1): states for $A, B \ge O$ that
  $$\begin{bmatrix} A & C \\ C^* & B \end{bmatrix} \ge O \iff |\langle C x, y \rangle|^2 \le \langle A x, x \rangle \langle B y, y \rangle \quad \forall x, y \in \mathcal{H}.$$
- **Note**: Evaluating $\left\langle \begin{bmatrix} A & C \\ C^* & B \end{bmatrix} \begin{bmatrix} x \\ \lambda y \end{bmatrix}, \begin{bmatrix} x \\ \lambda y \end{bmatrix} \right\rangle$ produces the cross term $\langle C(\lambda y), x \rangle + \langle C^* x, \lambda y \rangle = 2 \mathrm{Re}(\lambda \langle C y, x \rangle)$, whose modulus is $|\langle C y, x \rangle| = |\langle x, C y \rangle| = |\langle C^* x, y \rangle|$ rather than $|\langle C x, y \rangle|$. Without replacing $\langle C x, y \rangle$ by $\langle x, C y \rangle$ (equivalently $\langle C^* x, y \rangle$), neither implication holds in general.
- **Formalization & counterexamples** (`Preliminaries.lean`):
  - Repaired equivalence: `blockOp_nonneg_iff_norm_inner_sq_le_right`, proved for all complex Hilbert spaces using `PaperLib`'s `blockOp_nonneg_iff_norm_inner_sq_le`.
  - Counterexamples to both directions of the literal statement on `EuclideanSpace ℂ (Fin 2)`: `exists_counterexample_lemma_011` uses the rank-one projections $P_0, P_1$ onto the standard basis vectors $e_0, e_1$ and the shift $C = |e_0\rangle\langle e_1|$, showing $(A, B, C) = (P_0, P_1, C)$ gives a positive block operator violating $|\langle C e_1, e_0 \rangle|^2 \le \langle P_0 e_1, e_1 \rangle \langle P_1 e_0, e_0 \rangle$ (`1 ≤ 0`), whereas $(A, B, C) = (P_1, P_0, C)$ satisfies the inequality everywhere yet fails block positivity.
- **Impact on the paper**: Section 2 invokes Lemma 1.4 at line 272 solely on the diagonal $y = x$, where $|\langle C^* x, x \rangle| = |\langle C x, x \rangle|$.

### 3. Off-Diagonal Adjoint Swap in Theorem 3.2 and Generalized `(f, g)` Form (Section 3, lines 456–465, 518, 552–556)

- **Source statement** (`main.tex`, lines 456–465): states that for $T_1, T_2, T_3, T_4 \in \mathcal{B}(\mathcal{H})$ and $0 \le t \le 1$,
  $$\left\|\begin{bmatrix} T_1 & T_2 \\ T_3 & T_4 \end{bmatrix}\right\| \le \frac{1}{2}\max\left(\||T_1|^{2t}+|T_3|^{2t}\|, \||T_4|^{2t}+|T_2|^{2t}\|\right) + \frac{1}{2}\max\left(\||T_1^*|^{2(1-t)}+|T_3^*|^{2(1-t)}\|, \||T_4^*|^{2(1-t)}+|T_2^*|^{2(1-t)}\|\right),$$
  and lines 552–556 state the same pairing for $f(|T_i|^2)$ and $g(|T_i^*|^2)$.
- **Note**: For $M = \begin{bmatrix} O & T_2 \\ T_3 & O \end{bmatrix}$, we have $M^* = \begin{bmatrix} O & T_3^* \\ T_2^* & O \end{bmatrix}$, so $|M^*|^2 = M M^* = \begin{bmatrix} |T_2^*|^2 & O \\ O & |T_3^*|^2 \end{bmatrix}$ rather than $\begin{bmatrix} |T_3^*|^2 & O \\ O & |T_2^*|^2 \end{bmatrix}$ as written in Eq. (3.2) (line 518). Consequently, the second maximum must pair $|T_1^*|$ with $|T_2^*|$ and $|T_4^*|$ with $|T_3^*|$ (matching the row structure used in Theorem 3.3 at line 600). Additionally, line 552 omits the codomain and nonnegativity qualification on $f, g$ written explicitly in Theorem 3.3 (though continuity on $[0, \infty)$ and $f(x)g(x)=x$ already force $f, g$ to have constant sign, and the bound remains invariant under $(f, g) \mapsto (-f, -g)$).
- **Formalization & counterexample** (`Section3Weighted.lean`):
  - Repaired generalized `(f, g)` theorem: `norm_blockOp_le_half_max_cfc_modulus_sq`.
  - Amended Theorem 3.2: `norm_blockOp_le_half_max_rpow_modulus`.
  - Counterexample to the literal Theorem 3.2: `exists_counterexample_theorem_1` takes $T_1 = T_2 = 1$, $T_3 = T_4 = 0$ on $\mathbb{C}$ and $t = 1/2$, for which the literal RHS evaluates to $1$ while the block operator norm is $\sqrt{2}$.

### 4. Inherited Off-Diagonal Adjoint Swap in Remark 3.1 (Section 3, lines 558–567)

- **Source statement** (`main.tex`, lines 558–567): applying Theorem 3.2 to $T_3 \mapsto T_2^*$ and $T_4 \mapsto T_3$ writes the second maximum as
  $$\frac{1}{2}\max\left(\||T_1^*|^{2(1-t)} + |T_2|^{2(1-t)}\|, \||T_2^*|^{2(1-t)} + |T_3^*|^{2(1-t)}\|\right).$$
- **Note**: Inheriting the $T_2^* \leftrightarrow T_3^*$ swap from Theorem 3.2, the second maximum pairs $|T_1^*|$ with $|T_2|$ and $|T_2^*|$ with $|T_3^*|$ instead of pairing $|T_1^*|$ with $|T_2^*|$ and $|T_3^*|$ with $|T_2|$.
- **Formalization & counterexample** (`Section3Weighted.lean`):
  - Repaired Remark 3.1: `norm_blockOp_adjoint_offDiag_le`.
  - Counterexample to the literal Remark 3.1: `exists_counterexample_remark_1` takes $T_1 = |e_0\rangle\langle e_0|$, $T_2 = |e_0\rangle\langle e_1|$, $T_3 = 0$ on `EuclideanSpace ℂ (Fin 2)` at $t = 1/2$, where the literal RHS evaluates to $3/2$ while $\left\|\begin{bmatrix} T_1 & T_2 \\ T_2^* & 0 \end{bmatrix}\right\| \ge \sqrt{5/2} > 3/2$. (Remark 3.2 sets $T_3 = T_2$ and $T_4 = T_1$, where both pairings coincide, so Remark 3.2 holds as stated.)

## Source & Attribution

- **Title**: *Norm and numerical radius inequalities for operator matrices*
- **Author(s)**: Fuad Kittaneh, Hamid Reza Moradi, Mohammad Sababheh
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2206.12966 (`arXiv:2206.12966v1`, submitted `2022-06-26`); arXiv math.FA (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem and counterexample in `Papers.arxiv_2206_12966` is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`s.
- **Canonical representations**: Operators act on complex Hilbert spaces `H` (`[NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]`) as `H →L[ℂ] H`, with `2 × 2` block operator matrices modeled via `blockOp` on `WithLp 2 (H × H)`, Cartesian parts via `ℜ T` and `ℑ T`, numerical radius via `ContinuousLinearMap.numericalRadius`, accretive operators via `IsAccretive`, operator moduli via `ContinuousLinearMap.modulus`, functional calculus powers via `cfc` / `CFC.rpow`, and Kato's mixed Cauchy–Schwarz inequality via `norm_inner_le_sqrt_re_inner_cfc_modulus`.
- **Statement discrepancies**: Four statement discrepancies in `main.tex` (Lemmas 1.3 and 1.4, Theorem 3.2 together with its generalized `(f, g)` version, and Remark 3.1) are documented with formal counterexamples and amended theorems; see `## Formalization Notes`.

## Module Overview

- [`Papers/arxiv-2206.12966.lean`](Papers/arxiv_2206_12966/): Top-level export re-importing the four paper modules.
- [`Preliminaries.lean`](Papers/arxiv_2206_12966/Preliminaries.lean) (Section 1):
  - Eq. (1.1) equality cases: `numericalRadius_eq_half_opNorm_of_sq_eq_zero` (`T ^ 2 = 0 → w(T) = ‖T‖ / 2`) and `numericalRadius_eq_opNorm_of_isStarNormal` (`IsStarNormal T → w(T) = ‖T‖`).
  - Cartesian part bounds Eq. (1.2): `norm_realPart_le_numericalRadius`, `norm_imaginaryPart_le_numericalRadius`.
  - Accretive & accretive-dissipative operators: `isAccretive_iff_realPart_nonneg`, `IsAccretiveDissipative`, `isAccretiveDissipative_iff_re_im_inner_nonneg`, and non-self-adjoint block witness `exists_isAccretiveDissipative_blockOp`.
  - Block Cartesian decomposition Eq. (1.3): `blockEntry11_realPart`–`blockOp_realPart_add_I_imaginaryPart`.
  - Pinching & block numerical radius bounds (Lemmas 1.2 and 1.1): `numericalRadius_blockOp_diag_le`, `numericalRadius_blockOp_offDiag_le`, `numericalRadius_blockOp_diag_eq_max`, `numericalRadius_blockOp_antiDiag_eq`, `numericalRadius_blockOp_skewAntiDiag_eq`, `max_le_numericalRadius_blockOp`, `numericalRadius_blockOp_le`.
  - `2 × 2` numerical radius formula (Lemma 1.3): `numericalRadius_toEuclideanCLM_finTwo_real`, `numericalRadius_toEuclideanCLM_finTwo_complex_of_nonneg_mul`, and complex counterexample `exists_counterexample_lemma_01`.
  - `2 × 2` block positivity & scaling (Lemmas 1.4 and 1.5): `blockOp_nonneg_iff_norm_inner_sq_le_right`, counterexamples `exists_counterexample_lemma_011`, and `nonneg_blockOp_scale`.
- [`Section2.lean`](Papers/arxiv_2206_12966/Section2.lean) (Section 2):
  - Lemma 2.1: `norm_blockEntry12_realPart_le_numericalRadius`, `norm_blockEntry12_imaginaryPart_le_numericalRadius`.
  - Theorem 2.1 & sharpness: `half_norm_sq_add_adjoint_sq_le_numericalRadius_sq`, `exists_sharpness_half_norm_sq_add_adjoint_sq`.
  - Tao's inequality Eq. (2.2): `norm_offDiag_le_half_norm_blockOp_of_nonneg`.
  - Theorem 2.2 & sharpness: `norm_sq_add_adjoint_sq_le_numericalRadius_sq_of_isAccretiveDissipative`, `exists_sharpness_accretiveDissipative_norm_sq_add_adjoint_sq`.
  - Bourin–Lee inequality Eq. (2.3): `norm_blockOp_le_norm_add_norm_of_nonneg`.
  - Upper bounds Eqs. (2.4) & (2.5) on `w(T₁₂)` & sharpness (Theorem 2.3): `numericalRadius_blockEntry12_le_half_norm_sum`, `numericalRadius_blockEntry12_le_sqrt_norm_mul`, `exists_sharpness_numericalRadius_blockEntry12`.
  - Lower bound on `w(T)` & sharpness (Theorem 2.4): `max_block_norm_le_numericalRadius`, `exists_sharpness_max_block_norm_le_numericalRadius`.
  - Accretive-dissipative corollary (Corollary 2.1): `two_mul_max_norm_offDiag_le_numericalRadius_of_isAccretiveDissipative`.
- [`Section3Spectral.lean`](Papers/arxiv_2206_12966/Section3Spectral.lean) (Section 3, spectral and Mirman bounds):
  - Hiroshima's inequality: `norm_blockOp_le_norm_add_of_nonneg_of_isSelfAdjoint`.
  - Shebrawi's spectral radius inequality Eq. (3.1): `spectralRadius_toEuclideanCLM_eq`, `spectralRadius_blockOp_le`, `spectralRadius_blockOp_le_matrix`, `toReal_spectralRadius_blockOp_le`.
  - Cartesian spectral norm bound (Theorem 3.1): `norm_blockOp_le_cartesian_spectral_bound`.
  - Mirman's inequality: `norm_sq_le_norm_realPart_sq_add_norm_imaginaryPart_sq`.
  - Accretive-dissipative block norm bound (Theorem 3.4): `norm_blockOp_le_sqrt_sum_sq_of_isAccretiveDissipative`.
- [`Section3Weighted.lean`](Papers/arxiv_2206_12966/Section3Weighted.lean) (Section 3, weighted functional-calculus bounds):
  - Repaired generalized `(f, g)` bound & Theorem 3.2: `norm_blockOp_le_half_max_cfc_modulus_sq`, `norm_blockOp_le_half_max_rpow_modulus`, and counterexample `exists_counterexample_theorem_1`.
  - Repaired Remark 3.1 & counterexample: `norm_blockOp_adjoint_offDiag_le`, `exists_counterexample_remark_1`.
  - Remark 3.2, El-Haddad–Kittaneh (Theorem 6), normal case & Bhatia counterexample: `norm_blockOp_symm_offDiag`, `max_norm_add_sub_le_half_sum_rpow_modulus`, `max_norm_add_sub_le_half_sum_modulus`, `norm_add_le_norm_modulus_add_of_isStarNormal`, `exists_counterexample_norm_add_le_norm_modulus_add`.
  - Theorem 3.3 (`(f, g)` and `t ∈ [0, 1]` forms): `norm_blockOp_le_half_sum_cfc_modulus`, `norm_blockOp_le_half_sum_rpow_modulus`.

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2206_12966'
```
