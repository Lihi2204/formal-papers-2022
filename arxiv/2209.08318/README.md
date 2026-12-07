# Hausdorff Dimension of Sets with Restricted, Slowly Growing Partial Quotients in Semi-Regular Continued Fractions

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuto Nakajima and Hiroki Takahasi, *Hausdorff dimension of sets with restricted, slowly growing partial quotients in semi-regular continued fractions* (`arXiv:2209.08318v3`, submitted 2022-09-17, revised 2024-07-16; compiled source `nakajimatakahasi-revise.tex`).

## Formalization Notes

All references below are to the compiled LaTeX source `nakajimatakahasi-revise.tex` (`arXiv:2209.08318v3`, revised 2024-07-16).

### 1. Admissibility of the Minimal Partial Quotient When `1 ∈ B` and `σ_n = -1`

- **Compiled locations**:
  - Main Theorem (Section 1.1, `nakajimatakahasi-revise.tex:265-270`) and Proof of the Main Theorem (Section 3.3, `nakajimatakahasi-revise.tex:1082-1086`).
  - Proposition 3.1 (`nakajimatakahasi-revise.tex:833-838`) and its proof (`nakajimatakahasi-revise.tex:848-858, 941-942`).
- **Nature of discrepancy**:
  In both the Main Theorem and Proposition 3.1, $B$ is an arbitrary infinite subset of $\mathbb{N}_{\ge 1}$, $\sigma \in \{-1, 1\}^{\mathbb{N}}$, and $f : \mathbb{N} \to [\min B, \infty)$ satisfies $\lim_{n \to \infty} f(n) = \infty$. In the proof of Proposition 3.1 (lines 851–857 and 941–942), the authors define $B_1 = \{\min B\}$ and $I^{(n)} = B_1$ for $1 \le n \le t_1$, asserting that the constructed non-autonomous CIFS $\Phi$ satisfies $\Lambda(\Phi) \subset G_\sigma(B, f)$ with $a_{\sigma, n}(\Pi(\omega)) = \min B \le f(n)$ for $1 \le n \le t_1$.
  However, admissibility of an SRCF partial quotient in Equation (3) (`nakajimatakahasi-revise.tex:204`) requires $\sigma_n + a_{\sigma, n}(x) \ge 1$, so whenever $\sigma_n = -1$ every admissible digit must satisfy $a_{\sigma, n}(x) \ge 2$ ($\varphi_{-1, 1}$ is excluded in Section 2.1, line 446). Whenever $1 \in B$ (so $\min B = 1$), $\sigma_n = -1$ for some coordinate $n$, and $f(n) < 2$, any $x \in G_\sigma(B, f)$ would need $a_{\sigma, n}(x) \in B$ and $a_{\sigma, n}(x) \le f(n) < 2$, forcing $a_{\sigma, n}(x) = 1$, which contradicts $\sigma_n + a_{\sigma, n}(x) \ge 1$. Hence $G_\sigma(B, f) = \emptyset$ and $\dim_{\mathrm{H}} G_\sigma(B, f) = 0 < \tau(B)/2$ whenever $\tau(B) > 0$.
  Moreover, replacing $\min B \le f(n)$ merely by $2 \le f(n)$ is still insufficient if $1 \in B$, $2 \notin B$, $\sigma_n = -1$, and $f(n)$ lies between $2$ and the next element of $B$ (for example $B = \{1\} \cup \mathbb{N}_{\ge 10}$, $\sigma \equiv -1$, $f(n) = n + 1$ in 1-based indexing).
- **Lean counterexamples**:
  - `Papers.arxiv_2209_08318.counterexample_lower_prop` (`LowerBound.lean`): takes $B = \mathbb{N}_{\ge 1}$, $\sigma \equiv -1$, and $f(n) = n + 1$ (0-based, so $f(0) = 1 = \min B$), proving all standing hypotheses of Proposition 3.1 hold while `srcfSlowGrowthSet σ B f = ∅` and `dimH (srcfSlowGrowthSet σ B f) < ENNReal.ofReal (exponentOfConvergence B / 2)`.
  - `Papers.arxiv_2209_08318.counterexample_lower_prop_gap` (`LowerBound.lean`): takes $B = \{1\} \cup \mathbb{N}_{\ge 10}$, $\sigma \equiv -1$, and $f(n) = n + 2$, showing $2 \le f(n)$ still yields `srcfSlowGrowthSet σ B f = ∅` while $\tau(B) = 1$.
  - `Papers.arxiv_2209_08318.counterexample_mainTheorem` (`MainResults.lean`): shows that in the Main Theorem, $\dim_{\mathrm{H}} E_\sigma(B) = \tau(B)/2 = 1/2$ holds for $B = \mathbb{N}_{\ge 1}$, $\sigma \equiv -1$, $f(n) = n + 1$, whereas $\dim_{\mathrm{H}} G_\sigma(B, f) = 0 \neq \dim_{\mathrm{H}} E_\sigma(B)$.
- **Repairs formalized**:
  - The sharp amended hypothesis for Proposition 3.1 (`dimH_srcfSlowGrowthSet_ge`) and the Main Theorem (`mainTheorem_srcf_repaired`) is pointwise admissibility below $f$:
    $$\forall n \in \mathbb{N},\quad \exists k \in B,\quad \mathrm{IsAdmissibleStep}\,(\sigma_n)\,k \;\land\; k \le f(n).$$
  - The un-amended hypothesis $\min B \le f(n)$ already implies this condition in the two regimes formalized separately: $B \subseteq \mathbb{N}_{\ge 2}$ (`mainTheorem_srcf_of_two_le`) and the regular continued fraction $\sigma \equiv 1$ (`mainTheorem_rcf`).
  - The formula $\dim_{\mathrm{H}} E_\sigma(B) = \tau(B)/2$ (`dimH_srcfRestrictedSet_eq`) and the SRCF extension of Good's theorem (`dimH_srcfDivergent_eq_half`) require no admissibility adjustment on $f$ and hold unconditionally.

## Source & Attribution

- **Title**: *Hausdorff dimension of sets with restricted, slowly growing partial quotients in semi-regular continued fractions*
- **Author(s)**: Yuto Nakajima, Hiroki Takahasi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2209.08318 (`arXiv:2209.08318v3`); arXiv math.DS (submitted 2022-09-17, revised 2024-07-16)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope & Statement Repair Note**:
  - The Hausdorff dimension formula $\dim_{\mathrm{H}} E_\sigma(B) = \tau(B)/2$ (`dimH_srcfRestrictedSet_eq`) and the SRCF extension of Good's theorem (`dimH_srcfDivergent_eq_half`, Corollary 1.1) hold unconditionally for all sign sequences $\sigma \in \{-1, 1\}^{\mathbb{N}}$ and infinite subsets $B \subseteq \mathbb{N}_{\ge 1}$.
  - For the slowly growing subset $G_\sigma(B, f)$, the paper's stated hypothesis $f(n) \ge \min B$ can force $G_\sigma(B, f) = \emptyset$ when $1 \in B$, $\sigma_n = -1$, and $f(n) < 2$ (or more generally when no $\sigma_n$-admissible digit in $B$ lies below $f(n)$); see `## Formalization Notes` and the compiling counterexamples `counterexample_lower_prop`, `counterexample_lower_prop_gap`, and `counterexample_mainTheorem`.
  - Proposition 3.1 (`dimH_srcfSlowGrowthSet_ge`) and the Main Theorem (`mainTheorem_srcf_repaired`) are therefore formalized under the sharp amended hypothesis $\forall n,\, \exists k \in B,\, \mathrm{IsAdmissibleStep}\,(\sigma_n)\,k \land k \le f(n)$, while also establishing the un-repaired Main Theorem in the two regimes where $\min B \le f(n)$ suffices automatically: $B \subseteq \mathbb{N}_{\ge 2}$ (`mainTheorem_srcf_of_two_le`) and regular continued fractions $\sigma \equiv 1$ (`mainTheorem_rcf`).

## Module Map

### Supporting Library Modules (`PaperLib.Dynamics.ConformalIFS.NonAutonomous`)
- `PaperLib.Dynamics.ConformalIFS.NonAutonomous.Basic`: segment words `SegWord`, word maps `segWordMap`, `IsNonAutonomousCIFS`, convex-seed cone constructor, uniform bi-Lipschitz distortion, symbolic coding map, and bounded overlap.
- `PaperLib.Dynamics.ConformalIFS.NonAutonomous.Pressure`: partition sums `ncifsPartition`, lower topological pressure `ncifsLowerPressure`, monotonicity dichotomy, Bowen dimension `ncifsBowenDim`, and subexponential growth `IsSubexponentiallyBounded`.
- `PaperLib.Dynamics.ConformalIFS.NonAutonomous.Bowen`: unconditional upper bound, subexponential lower bound, and Bowen's formula `dimH_limitSet_eq_ncifsBowenDim` (Theorem 2.2; Rempe-Gillen–Urbański 2016, Theorem 1.1).

### Paper Modules (`Papers.arxiv_2209_08318`)
- [`SemiRegularCF.lean`](Papers/arxiv_2209_08318/SemiRegularCF.lean): SRCF inverse branches, admissibility, continuants, Cassini identity, fundamental intervals, convergence and uniqueness (Lemma 2.1), partial quotients `srcfDigit`, sets `E_σ(B)` and `G_σ(B, f)`, and exponent of convergence `τ(B)`.
- [`Distortion.lean`](Papers/arxiv_2209_08318/Distortion.lean): explicit $C^2$ conformal extensions `srcfExtBranch` on $(-1/5, 5/4)$ (Lemma 2.3) and bounded distortion for digits $\ge 3$ (Lemma 2.4).
- [`UpperBound.lean`](Papers/arxiv_2209_08318/UpperBound.lean): Hirst-type covering bound (Proposition 3.4) proving $\dim_{\mathrm{H}} E_\sigma(B) \le \tau(B)/2$.
- [`LowerBoundNCIFS.lean`](Papers/arxiv_2209_08318/LowerBoundNCIFS.lean): block decomposition `{b_m}`, cumulative cutoffs `{u_m}`, non-autonomous CIFS verification, Lemma 3.2, and Lemma 3.3.
- [`LowerBound.lean`](Papers/arxiv_2209_08318/LowerBound.lean): lower topological pressure estimate (`ncifsLowerPressure_srcfLower_nonneg`), repaired Proposition 3.1 (`dimH_srcfSlowGrowthSet_ge`), and compiling counterexamples (`counterexample_lower_prop`, `counterexample_lower_prop_gap`).
- [`MainResults.lean`](Papers/arxiv_2209_08318/MainResults.lean): `dimH_srcfRestrictedSet_eq`, `mainTheorem_srcf_repaired`, `mainTheorem_srcf_of_two_le`, `mainTheorem_rcf`, SRCF Good's theorem (`dimH_srcfDivergent_eq_half`, Corollary 1.1), `counterexample_mainTheorem`, and non-vacuity check `nonvacuity_alternating_srcf`.
- [`../arxiv_2209_08318.lean`](Papers/arxiv_2209_08318/): root export module.
