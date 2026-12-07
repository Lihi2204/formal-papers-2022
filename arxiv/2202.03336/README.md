# Inverse Nodal Problems for Sturm–Liouville Equation with Nonlocal Boundary Conditions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **A. Sinan Ozkan and İbrahim Adalar**, *"Inverse nodal problems for
Sturm-Liouville equation with nonlocal boundary conditions"*, `arXiv:2202.03336v1` (*Journal of
Mathematical Analysis and Applications*, DOI: `10.1016/j.jmaa.2022.126904`).

All definitions, intermediate lemmas, spectral and nodal asymptotic expansions, uniqueness
theorems, reconstruction formulas, worked examples, and counterexamples to source statement
discrepancies are proved **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms, zero `megatheorem` dependencies, and zero unproved
conjecture hypotheses.

## Formalization Notes

This document records mathematical statement and proof discrepancies encountered while formalizing
A. Sinan Ozkan and İbrahim Adalar, *"Inverse nodal problems for Sturm-Liouville equation with
nonlocal boundary conditions"*, `arXiv:2202.03336v1` (`main.tex`,
DOI: `https://doi.org/10.1016/j.jmaa.2022.126904`). Every item below is accompanied by a
compiling counterexample in `Papers/arxiv_2202_03336/ErrataCounterexamples.lean` on genuine
`C¹([0, 1])` Sturm–Liouville operators satisfying all standing and local assumptions of the paper,
together with the corresponding amended theorem in `Papers/arxiv_2202_03336/`.

---

### 1. Lemma 2 (`main.tex:403–437`, Equation (13)): Case (ii) Sign and Case (iii) Normalization

* **Source location**: Section 2, Lemma 2 (`main.tex:417` and `main.tex:425`, Equation (13)).
* **Statement in `arXiv:2202.03336`**:
  - By Equation (12) (`main.tex:397–400`), `φ(x, λ_n) = U(S(·, λ_n)) C(x, λ_n) - U(C(·, λ_n)) S(x, λ_n)`.
  - In Case (ii) (`h = ∞, H ∈ ℝ`, `main.tex:417`), where Equation (12) gives `φ(x, λ_n) = -S(x, λ_n)`
    (i.e. `φ(0, λ_n) = 0` and `φ'(0, λ_n) = -1`), the lemma states
    `φ(x, λ_n) = sin(k_n x) / k_n - (cos(k x) / k_n^2) Q(x) + O(1 / k_n^3)` as `k_n → ∞`.
  - In Case (iii) (`h ∈ ℝ, H = ∞`, `main.tex:425`), where Equation (12) gives
    `φ(0, λ_n) = U(S(·, λ_n)) = 1 - γ_0 S(ξ_0, λ_n)` and
    `φ'(0, λ_n) = -U(C(·, λ_n)) = -h + γ_0 C(ξ_0, λ_n)`, the lemma states
    `φ(x, λ_n) = sin(k_n(1 - x)) / k_n + (cos(k_n(1 - x)) / k_n^2) Q(x) + O(1 / k_n^3)` in
    Section 2 (before the mean-zero normalization `∫_0^1 q(x) dx = 0` is introduced at
    `main.tex:444–445`).
* **Analysis**:
  - In Case (ii), `φ(x, λ_n) = -S(x, λ_n)` reverses the sign of the standard sine fundamental
    solution: `-φ(x, λ_n) = sin(k_n x) / k_n - Q(x) cos(k_n x) / k_n^2 + O(1 / k_n^3)`. For
    `q = 0, H = 0, γ_0 = γ_1 = 1, ξ_0 = ξ_1 = 1/2`, evaluating at `x = 1` (where
    `|sin(k_n)| ≥ 1/2` since `k_n = (n + 1/2)π + O(1/n)`) yields
    `2 |sin(k_n)| / k_n = Ω(1 / n)`, contradicting any `O(1 / n^3)` bound on
    `φ(x, λ_n) - (sin(k_n x) / k_n - Q(x) cos(k_n x) / k_n^2)`.
  - In Case (iii), for `q = 0, h = 0, γ_0 = γ_1 = 1, ξ_0 = ξ_1 = 1/2`, evaluating at `x = 0` gives
    `φ(0, λ_n) = 1 - sin(k_n / 2) / k_n = 1 + O(1 / n)`, whereas
    `sin(k_n) / k_n + O(1 / n^3) → 0` as `n → ∞`. Moreover, even for the Dirichlet-at-`1`
    normalized reflected sine solution `S_{q_rev}(1 - x, λ_n)`, the `cos(k_n(1 - x)) / k_n^2`
    coefficient is `Q(x) - Q(1)` rather than `Q(x)` whenever `Q(1) = (1/2) ∫_0^1 q(t) dt ≠ 0`
    (witnessed on `q ≡ 1` at `x = 1/2` along even `n = 2m`).
* **Counterexamples**:
  - `Papers.arxiv_2202_03336.erratum_lemma2_caseTwo_sign` (`ErrataCounterexamples.lean`)
  - `Papers.arxiv_2202_03336.erratum_lemma2_caseThree_normalization`
    (`ErrataCounterexamples.lean`)
  - `Papers.arxiv_2202_03336.erratum_lemma2_caseThree_Q_const` (`ErrataCounterexamples.lean`)
* **Amended statements**:
  - `Papers.arxiv_2202_03336.lemma2_caseTwo_neg` (`EigenfnAsymp.lean`)
  - `Papers.arxiv_2202_03336.lemma2_caseThree` and
    `Papers.arxiv_2202_03336.lemma2_caseThree_reflected` (`EigenfnAsymp.lean`)

---

### 2. Section 3 (`main.tex:441–443`) and Equations (15), Example 1, Example 3 (`main.tex:586, 737, 910`): Nodal Zero Count and Grid Offset

* **Source location**: Section 3 opening (`main.tex:441–443`), Equation (15) (`main.tex:586`),
  Example 1 (`main.tex:737`), and Example 3 (`main.tex:910`).
* **Statement in `arXiv:2202.03336`**:
  - `main.tex:441–443` states that for sufficiently large `n` (indexed from `n ≥ 0` in Lemma 1,
    `main.tex:236`), the eigenfunction `φ(x, λ_n)` has exactly `n - 1` simple zeros in `(0, 1)`.
  - Equation (15) (`main.tex:586`) and Example 1 (`main.tex:737`) form the rescaled limit
    `lim_{m → ∞} m^2 π^2 (x_m^j - j / m) = f(x)`, and Example 3 (`main.tex:910`) writes
    `lim_{m → ∞} (m + 1/2)^2 π^2 (x_m^j - j / m) = ψ(x)`.
* **Analysis**:
  - In Case (i), `k_n = n π + O(1/n)` and `φ(x, λ_n) = cos(k_n x) + O(1/n)`, which has `n` zeros
    near `(j + 1/2) / n` (`j = 0, …, n - 1`) in `(0, 1)`. In Cases (ii) and (iii),
    `k_n = (n + 1/2) π + O(1/n)` with `φ(x, λ_n)` proportional to `sin(k_n x) + O(1/n)` and
    `sin(k_n(1 - x)) + O(1/n)`, which likewise have `n` simple interior zeros in `(0, 1)` (near
    `(j + 1) / (n + 1/2)` and `(j + 1/2) / (n + 1/2)` for `j = 0, …, n - 1`; note that in Case
    (ii), `main.tex:465, 774, 823` write `j / (n + 1/2)` using 1-based indexing `j = 1, …, n`).
  - Replacing `(j + 1/2) / m` by `j / m` in Equation (15) / Example 1 adds `(1/2) m π^2 → +∞`, and
    replacing `(j + 1/2) / (m + 1/2)` by `j / m` in Example 3 adds
    `((m + 1/2)^2 π^2 / (2 m + 1)) (1 - j / m) → +∞` for every limit point `x ∈ [0, 1)`.
* **Counterexamples**:
  - `Papers.arxiv_2202_03336.erratum_nodalCount_caseOne`,
    `Papers.arxiv_2202_03336.erratum_nodalCount_caseTwo`,
    `Papers.arxiv_2202_03336.erratum_nodalCount_caseThree` (`ErrataCounterexamples.lean`)
  - `Papers.arxiv_2202_03336.erratum_eq15_j_div_m_diverges` and
    `Papers.arxiv_2202_03336.erratum_ex3_j_div_m_diverges` (`ErrataCounterexamples.lean`)
* **Amended statements**:
  - `Papers.arxiv_2202_03336.lemma3_caseOne`, `Papers.arxiv_2202_03336.lemma3_caseTwo`,
    `Papers.arxiv_2202_03336.lemma3_caseThree`, and
    `Papers.arxiv_2202_03336.eventually_isNodalZeroSeq` (`Lemma3.lean`)
  - `Papers.arxiv_2202_03336.tendsto_caseOne_eq15_even`,
    `Papers.arxiv_2202_03336.example1` (`CaseOne.lean`), and
    `Papers.arxiv_2202_03336.tendsto_caseThree_even`,
    `Papers.arxiv_2202_03336.example3` (`CaseTwoThree.lean`)

---

### 3. Theorems 1, 2, and 3 (`main.tex:545, 565, 784, 865`): Congruence-Class Nodal Density

* **Source location**: Standing nodal hypothesis (`main.tex:545`), Theorem 1 (`main.tex:564–570`),
  Theorem 2 (`main.tex:783–793`), and Theorem 3 (`main.tex:864–878`).
* **Statement in `arXiv:2202.03336`**:
  Each uniqueness theorem assumes only that `X_0 = X̃_0` for an arbitrary subset `X_0 ⊂ X` of
  nodal points that is dense in `(0, 1)`, and concludes uniqueness of `(q, h, H, γ_0, γ_1)` in
  Case (i), `(q, H, γ_1)` in Case (ii), and `(q, h, γ_0)` in Case (iii) for known rational
  `ξ_0, ξ_1 ∈ (0, 1) ∩ ℚ`.
* **Analysis**:
  Let `M = 2 r_0 r_1` in Case (i) (`ξ_0 = p_0 / r_0`, `ξ_1 = p_1 / r_1`), `M = 2 r_1` in Case
  (ii), and `M = 2 r_0` in Case (iii). The union `X_0` of all interior nodal zeros with eigenvalue
  indices `n ≡ 0 (mod M)` is already dense in `[0, 1]`. Yet for `q = 0` and any shifted boundary
  parameters preserving `γ_0 - h` and `γ_1 - H` in Case (i) (e.g., `(h, H, γ_0, γ_1) = (1, 1, 1, 1)`
  vs `(2, 2, 2, 2)` at `ξ_0 = ξ_1 = 1/2`), `γ_1 sin(π ξ_1 / 2) - H` in Case (ii) (e.g.,
  `(H, γ_1) = (1, 2)` vs `(2, 4)` at `ξ_1 = 1/3`), or `γ_0 cos(π ξ_0 / 2) - h` in Case (iii)
  (e.g., `(h, γ_0) = (1, 2)` vs `(2, 4)` at `ξ_0 = 2/3`), every sufficiently large `n ≡ 0 (mod M)`
  has identical eigenvalue `λ_n` and identical interior nodal zeros along `X_0`. Requiring nodal
  density along both `n ≡ 0 (mod M)` and `n ≡ 1 (mod M)` (`IsDenseNodalMod`, satisfied by the full
  nodal set via `isDenseNodalMod_univ`) restores full uniqueness of both the mean-zero potential
  and the boundary parameters. (Without the normalization `∫_0^1 q(x) dx = 0`, nodal zeros
  determine `meanZeroPot q(x) = q(x) - ∫_0^1 q(t) dt`, formalized in `theorem1_shift`,
  `theorem2_shift`, and `theorem3_shift`; additionally, `main.tex:868` contains a minor
  typographical tilde `\widetilde{γ}_0` for `γ_0`, formalized as `γ₀` in
  `theorem3_reconstruction`.)
* **Counterexamples**:
  - `Papers.arxiv_2202_03336.erratum_theorem1_dense_mod_zero` (`ErrataCounterexamples.lean`)
  - `Papers.arxiv_2202_03336.erratum_theorem2_dense_mod_zero` (`ErrataCounterexamples.lean`)
  - `Papers.arxiv_2202_03336.erratum_theorem3_dense_mod_zero` (`ErrataCounterexamples.lean`)
* **Amended statements**:
  - `Papers.arxiv_2202_03336.theorem1_shift` and `Papers.arxiv_2202_03336.theorem1`
    (`CaseOne.lean`)
  - `Papers.arxiv_2202_03336.theorem2_shift` and `Papers.arxiv_2202_03336.theorem2`
    (`CaseTwoThree.lean`)
  - `Papers.arxiv_2202_03336.theorem3_shift` and `Papers.arxiv_2202_03336.theorem3`
    (`CaseTwoThree.lean`)

---

### 4. Proof of Theorem 1 (`main.tex:643, 680`): Vanishing Trigonometric Factors in Steps 2–3

* **Source location**: Proof of Theorem 1, Step 2 (`main.tex:643`) and Step 3 (`main.tex:680`).
* **Statement in `arXiv:2202.03336`**:
  - Step 2 evaluates the Wronskian limit Equation (16) at `x = ξ_0` to obtain
    `(h̃ - h) cos^2(n π ξ_0) + (γ_0 - γ̃_0) cos(n π ξ_0) = o(1)` and divides by `cos(n π ξ_0)`.
  - Step 3 evaluates Equation (16) at `x = ξ_1`, divides by `γ_1`, and factors out `sin(n π ξ_1)`
    to obtain `sin(n π ξ_1) [(-1)^n ((H - h)/γ_1 - (H̃ - h)/γ̃_1) + γ_0 (1/γ_1 - 1/γ̃_1) cos(n π (1 - ξ_0))] = o(1)`
    along the congruence subsequence `m = 2 r_0 r_1 k` from Step 1.
* **Analysis**:
  - At `ξ_0 = 1/2`, `cos(n π ξ_0) = 0` for every odd `n`, so the Step 2 relation vanishes
    identically along odd indices regardless of `(h, h̃, γ_0, γ̃_0)`.
  - Along `m = 2 r_0 r_1 k`, `sin(m π ξ_1) = sin(2 r_0 p_1 k π) = 0` identically; moreover, at
    `ξ_0 = ξ_1 = 1/2`, for `(h, H, γ_0, γ_1) = (1, 2, 3, 1)` and `(h, H̃, γ_0, γ̃_1) = (1, 3, 3, 2)`
    (which satisfy the Step 1 relation `γ_1 - H = -1 = γ̃_1 - H̃`), the Step 3 expression vanishes
    identically for **every** `n ∈ ℕ`.
* **Counterexamples**:
  - `Papers.arxiv_2202_03336.erratum_step2_cos_sq_vanishes` (`ErrataCounterexamples.lean`)
  - `Papers.arxiv_2202_03336.erratum_step3_vanishes_identically` (`ErrataCounterexamples.lean`)
* **Amended proof**:
  - `Papers.arxiv_2202_03336.eq16_boundary_relation_at_zero` and
    `Papers.arxiv_2202_03336.caseOne_boundary_params_eq_of_eq16` (`CaseOne.lean`) evaluate
    Equation (16) at `a = 0` along `m ≡ 0, 1 (mod 2 r_0 r_1)` (where `1 - cos(π ξ_0) > 0`) to
    recover `γ_0 = γ̃_0` and `h = h̃` without division by zero, and `theorem1_shift` combines the
    even and odd Equation (15) limits at `x = 1` (where `1 + cos(π ξ_1) > 0`) to recover
    `γ_1 = γ̃_1` and `H = H̃` without requiring `γ_0 ≠ 0` or `γ_1 ≠ 0`.

## Source & Attribution

- **Title**: *Inverse nodal problems for Sturm-Liouville equation with nonlocal boundary conditions*
- **Author(s)**: A. Sinan Ozkan, İbrahim Adalar
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2202.03336v1 (`arXiv:2202.03336v1`); DOI: https://doi.org/10.1016/j.jmaa.2022.126904; *Journal of Mathematical Analysis and Applications*
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

The paper investigates inverse nodal problems for the Sturm–Liouville equation

$$-y''(x) + q(x) y(x) = \lambda y(x), \qquad x \in (0, 1), \qquad q \in C^1([0, 1]),$$

subject to Bitsadze–Samarskii nonlocal boundary conditions parameterized by
$h, H \in \mathbb{R} \cup \{\infty\}$ (not both $\infty$), $\gamma_0, \gamma_1 \in \mathbb{R}$,
and interior points $\xi_0, \xi_1 \in (0, 1)$:

1. **Case (i) ($h, H \in \mathbb{R}$)**:
   $y'(0) + h y(0) - \gamma_0 y(\xi_0) = 0$ and $y'(1) + H y(1) - \gamma_1 y(\xi_1) = 0$.
2. **Case (ii) ($h = \infty, H \in \mathbb{R}$)**:
   $y(0) = 0$ and $y'(1) + H y(1) - \gamma_1 y(\xi_1) = 0$.
3. **Case (iii) ($h \in \mathbb{R}, H = \infty$)**:
   $y'(0) + h y(0) - \gamma_0 y(\xi_0) = 0$ and $y(1) = 0$.

### Main Formalized Results (`namespace Papers.arxiv_2202_03336`)

- **Spectral Asymptotics (Lemma 1, `Spectral.lean`)**: `lemma1_caseOne`, `lemma1_caseTwo`,
  `lemma1_caseThree`, and unified `lemma1` establish via Rouché's theorem on circles and
  rectangles that the modulus-ordered zeros `λ_n = eigenvalSeq ... n` of the entire characteristic
  function `charFun` are eventually real and simple, with square-root frequencies `k_n` satisfying
  $k_n = n\pi + \kappa_n / (n\pi) + O(n^{-2})$ in Case (i) and
  $k_n = (n + 1/2)\pi + \kappa_n / ((n + 1/2)\pi) + O(n^{-2})$ in Cases (ii) and (iii).
- **Eigenfunction Asymptotics (Lemma 2, `EigenfnAsymp.lean`)**: `lemma2_caseOne`,
  `lemma2_caseOne_factored`, `lemma2_caseTwo_neg`, `lemma2_caseThree`, and
  `lemma2_caseThree_reflected` prove uniform two-term asymptotic expansions on $[0, 1]$ for
  $\varphi(x, \lambda_n)$ and $\varphi'(x, \lambda_n)$.
- **Nodal Zero Counts and Asymptotics (Lemma 3, `Lemma3.lean`)**: `lemma3_caseOne`,
  `lemma3_caseTwo`, `lemma3_caseThree`, and `eventually_isNodalZeroSeq` prove that for all
  sufficiently large $n$, $\varphi(\cdot, \lambda_n)$ has exact count $n$ simple interior zeros
  `nodalZeroSeq ... n : Fin n → ℝ` in $(0, 1)$ satisfying uniform $O(n^{-3})$ asymptotic
  expansions.
- **Wronskian Identity & Congruence-Class Nodal Density (`Nodal.lean`)**:
  `wronskian_sub_eq_mul_integral`, `tendsto_eigenfn_wronskian_zero_of_common_zeros` (Equation (16)),
  `IsDenseNodalMod`, and `isDenseNodalMod_univ` establish the Green/Wronskian limit between common
  nodal zeros and verify that the full nodal set is dense in $[0, 1]$ along every arithmetic
  progression $n \equiv r \pmod M$.
- **Case (i) Uniqueness, Reconstruction & Example 1 (`CaseOne.lean`)**: `tendsto_caseOne_eq15_even`,
  `tendsto_caseOne_eq15_odd`, `theorem1_shift`, `theorem1`, `corollary1_reconstruction`,
  `ex1_nodal_asymp`, `example1`, and `example1_theorem1_nonvacuous`.
- **Cases (ii) & (iii) Uniqueness, Reconstruction & Examples 2–3 (`CaseTwoThree.lean`)**:
  `tendsto_caseTwo_even`, `tendsto_caseTwo_odd`, `theorem2_shift`, `theorem2`,
  `theorem2_reconstruction`, `ex2_nodal_asymp`, `example2`, `example2_theorem2_nonvacuous`,
  `tendsto_caseThree_even`, `tendsto_caseThree_odd`, `theorem3_shift`, `theorem3`,
  `theorem3_reconstruction`, `ex3_nodal_asymp`, `example3`, and `example3_theorem3_nonvacuous`.
- **Source Discrepancy Counterexamples (`ErrataCounterexamples.lean`)**: Compiling witnesses on
  smooth potentials refuting literal un-repaired source statements; see [Formalization Notes](#formalization-notes).

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2202_03336.lean` | Top-level umbrella module re-exporting the formalization |
| `Papers/arxiv_2202_03336/Defs.lean` | Sturm–Liouville equation, nonlocal boundary conditions, `charFun`, `eigenvalSeq`, `eigenfn`, `nodalZeroSeq` |
| `Papers/arxiv_2202_03336/CauchyFrom.lean` | Interior-point Cauchy solution `S(x, ξ, λ)` Volterra integral equation and asymptotic bounds |
| `Papers/arxiv_2202_03336/SpectralAsymp.lean` | Characteristic function asymptotics, Rouché zero-counting on balls/rectangles, real simple roots |
| `Papers/arxiv_2202_03336/Spectral.lean` | Lemma 1: reality, simplicity, and $O(n^{-2})$ frequency asymptotics across Cases (i)–(iii) |
| `Papers/arxiv_2202_03336/EigenfnAsymp.lean` | Lemma 2 (Equation (13)): uniform eigenfunction and derivative asymptotics |
| `Papers/arxiv_2202_03336/MeanZeroShift.lean` | Mean-zero potential shift `meanZeroPot` and nodal invariance |
| `Papers/arxiv_2202_03336/Lemma3.lean` | Lemma 3: exact interior nodal count $n$ and uniform $O(n^{-3})$ nodal zero asymptotics |
| `Papers/arxiv_2202_03336/Nodal.lean` | Wronskian integration by parts, Equation (16), and congruence-class nodal density `IsDenseNodalMod` |
| `Papers/arxiv_2202_03336/CaseOne.lean` | Equation (15), Theorem 1, Corollary 1 reconstruction, Example 1, and joint non-vacuity |
| `Papers/arxiv_2202_03336/CaseTwoThree.lean` | Theorems 2 and 3, reconstruction formulas, Examples 2 and 3, and joint non-vacuity |
| `Papers/arxiv_2202_03336/ErrataCounterexamples.lean` | Compiling counterexamples for all statement discrepancies documented in `## Formalization Notes` |

### Reusable Background Modules (`PaperLib/Analysis/ODE/SturmAsymptotics/`)

General paper-independent Sturm–Liouville fundamental solutions, Volterra asymptotic estimates,
Rouché rectangle zero-counting for entire functions, and trigonometric root/nodal inversion live
in:

- `PaperLib/Analysis/ODE/SturmAsymptotics/FundSol.lean`
- `PaperLib/Analysis/ODE/SturmAsymptotics/FundSolAsymp.lean`
- `PaperLib/Analysis/ODE/SturmAsymptotics/SpectralCount.lean`
- `PaperLib/Analysis/ODE/SturmAsymptotics/Asymptotics.lean`
