# Regularity of the Semigroup of Regular Probability Measures on Compact Hausdorff Topological Groups

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. N. N. Namboodiri, *Regularity Of The Semi-group Of Regular Probability Measures On Compact Hausdorff Topological Groups*, `arXiv:2204.09478v3` (2022-04-20).

## Formalization Notes

The notes below record five minor statement discrepancies and typographical slips observed in the compiled LaTeX source `Regularity.tex` of M. N. N. Namboodiri, *Regularity Of The Semi-group Of Regular Probability Measures On Compact Hausdorff Topological Groups*, `arXiv:2204.09478v3` (2022-04-20). Each item pairs a compiling counterexample to the literal formulation (instantiated on genuine compact Hausdorff group and probability-measure carriers satisfying all standing assumptions) with the corresponding amended statement proved under standard Lean axioms.

---

### 1. Remark 3.7 (`Regularity.tex:264–275`): Reflexive Semigroup Inverse Formula

- **Compiled source (`arXiv:2204.09478v3`, `Regularity.tex:265–272`)**: States that in a general semigroup $\Omega$, if $\omega \in \Omega$ has a generalized inverse — written in line 265 as $\omega g \omega = g$ for some $g \in \Omega$ — then $\omega^\dagger = \omega g \omega$ satisfies both $\omega \star \omega^\dagger \star \omega = \omega$ and $\omega^\dagger \star \omega \star \omega^\dagger = \omega^\dagger$.
- **Note**: Even under the intended inner-inverse hypothesis $\omega g \omega = \omega$, the candidate $\omega^\dagger = \omega g \omega$ reduces to $\omega$ itself (which satisfies $\omega^3 = \omega$ only for tripotent elements), whereas the standard reflexive semigroup inverse is $\omega^\dagger = g \omega g$ (for which $\omega(g\omega g)\omega = (\omega g \omega)g\omega = \omega g \omega = \omega$ and $(g\omega g)\omega(g\omega g) = g(\omega g\omega)g\omega g = g(\omega g\omega)g = g\omega g$).
- **Lean counterexamples & amended theorem ([`Regularity.lean`](Papers/arxiv_2204_09478/Regularity.lean))**:
  - `Papers.arxiv_2204_09478.rem37_literal_counterexample_prob` and `rem37_literal_counterexample_matrix`: exhibit $\omega, g$ in `RegularProbabilityMeasure (Multiplicative (ZMod 3))` (and in `Matrix (Fin 2) (Fin 2) ℝ`) satisfying the literal hypothesis $\omega * g * \omega = g$ while $\omega^\dagger = \omega * g * \omega$ fails `IsSemigroupInverse ω (ω * g * ω)`.
  - `Papers.arxiv_2204_09478.rem37_formula_counterexample_prob` and `rem37_formula_counterexample_matrix`: exhibit $\omega, g$ in `RegularProbabilityMeasure (Multiplicative (ZMod 3))` (with $\omega = \delta_a$ for $a \neq 1$ of order $3$ and $g = \delta_{a^{-1}}$) and in `Matrix (Fin 2) (Fin 2) ℝ` satisfying the inner-inverse relation `IsInnerInverse ω g` ($\omega * g * \omega = \omega$) while $\omega * g * \omega$ is not a semigroup inverse of $\omega$.
  - `Papers.arxiv_2204_09478.rem37_repaired`: proves in any `Semigroup Ω` that `IsInnerInverse ω g → IsSemigroupInverse ω (g * ω * g)`.

---

### 2. Example 3.8 (`Regularity.tex:276–284`) & Remark 3.9 (`Regularity.tex:479`): Finite Subgroup Closure and Normalization

- **Compiled source (`arXiv:2204.09478v3`, `Regularity.tex:280–284` and `479`)**:
  1. Example 3.8 states that on a compact group $G$ of exponent $2$ ($g^2 = e$ for all $g \in G$), for an arbitrary finite subset $\{g_1, \dots, g_n\} \subset G$, the uniform average $\mu = (\delta_e + \delta_{g_1} + \dots + \delta_{g_n})/(n+1)$ is regular; its proof (`Regularity.tex:344`) implicitly uses that left multiplication $g_j g_k \mapsto g_{S_j(k)}$ permutes $\{g_0 = e, g_1, \dots, g_n\}$, i.e. that $\{e, g_1, \dots, g_n\}$ is closed under multiplication (a finite subgroup of $G$).
  2. Remark 3.9 (`Regularity.tex:479`) writes the uniform averages over $(k+1)$ elements as $\frac{1}{k}\sum_{j=0}^k \delta_{g_j}$ instead of $\frac{1}{k+1}\sum_{j=0}^k \delta_{g_j}$.
- **Note**:
  1. When $\{e, g_1, \dots, g_n\}$ is not a subgroup (for instance, a $3$-element subset $\{e, g_1, g_2\}$ of the Klein four-group $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$, or when $g_1 = e$ repeats the identity in $\mathbb{Z}/2\mathbb{Z}$), $\mu$ fails to be regular in $P(G)$: its support has cardinality $3$, so $\mu \star \mu^\dagger$ cannot be an idempotent Haar measure supported on a subgroup fixing $\mathrm{supp}(\mu)$ under multiplication.
  2. Summing $k+1$ weights equal to $1/k$ yields total mass $(k+1)/k \neq 1$.
- **Lean counterexamples & amended theorems ([`Regularity.lean`](Papers/arxiv_2204_09478/Regularity.lean))**:
  - `Papers.arxiv_2204_09478.ex38_literal_counterexample_kleinFour`: on $G = \mathrm{Multiplicative}(\mathrm{ZMod}\ 2 \times \mathrm{ZMod}\ 2)$ (compact Hausdorff group satisfying $g^2 = 1$ for all $g$), the $3$-point uniform measure $\mu = (\delta_1 + \delta_{g_1} + \delta_{g_2})/3$ over distinct nontrivial $g_1 \neq g_2$ satisfies `¬ IsVonNeumannRegularElem μ`.
  - `Papers.arxiv_2204_09478.ex38_literal_counterexample_zmod2`: on $G = \mathrm{Multiplicative}(\mathrm{ZMod}\ 2)$ with $g_1 = 1, g_2 = a \neq 1$, the measure $(\delta_1 + \delta_{g_1} + \delta_{g_2})/3 = \frac{2}{3}\delta_1 + \frac{1}{3}\delta_a$ satisfies `¬ IsVonNeumannRegularElem μ`.
  - `Papers.arxiv_2204_09478.rem39_literal_mass_ne_one`: verifies $\sum_{j=0}^k (1/k) \neq 1$ for $k \ge 1$.
  - `Papers.arxiv_2204_09478.uniformSubgroupMeasure_isVonNeumannRegularElem` and `uniformSubgroupMeasure_isVonNeumannRegularElem_convDiracSubmonoid`: prove that for any finite subgroup $H \le G$, the normalized uniform measure $\frac{1}{|H|}\sum_{h \in H} \delta_h$ is idempotent and von Neumann regular in both $P(G)$ and $\mathrm{Conv}\{\delta_g : g \in G\}$.

---

### 3. Remark 3.10 (`Regularity.tex:538–541`) & Example 3.11 (`Regularity.tex:658`): Row Diagonal Dominance Threshold

- **Compiled source (`arXiv:2204.09478v3`, `Regularity.tex:538–541` and `658`)**: States that since each diagonal entry of the $(n+1) \times (n+1)$ Cayley matrix $A_{j,k} = \alpha_{S_j(k)}$ equals $\alpha_0$ and $\sum_{k=0}^n \alpha_k = 1$ with $\alpha_k > 0$, strict diagonal dominance of $A$ reduces to $\alpha_0 > \frac{n}{n+1}$ (and specializes this to $\alpha_0 > \frac{4}{5}$ for $n = 3$ in Example 3.11, where $\frac{n}{n+1}$ would be $\frac{3}{4}$).
- **Clarification**: Because every row of $A$ is a permutation of $(\alpha_0, \alpha_1, \dots, \alpha_n)$ with diagonal entry $\alpha_0$, the off-diagonal row sum is $\sum_{k=1}^n \alpha_k = 1 - \alpha_0$. Thus strict row diagonal dominance $\alpha_0 > \sum_{k \neq j} A_{j,k}$ is equivalent to $\alpha_0 > 1 - \alpha_0$, i.e. $\alpha_0 > \frac{1}{2}$ for every $n \ge 1$. Since $\frac{n}{n+1} \ge \frac{1}{2}$ for all $n \ge 1$ (with equality at $n = 1$) and $\frac{4}{5} > \frac{1}{2}$, the preprint's sufficient non-regularity bounds $\alpha_0 > \frac{n}{n+1}$ and $\alpha_0 > \frac{4}{5}$ remain valid corollaries of the sharp $\alpha_0 > \frac{1}{2}$ criterion.
- **Lean theorems ([`Regularity.lean`](Papers/arxiv_2204_09478/Regularity.lean))**:
  - `Papers.arxiv_2204_09478.isStrictlyRowDiagDominant_obstructionMatrix_iff`: proves `A.IsStrictlyRowDiagDominant ↔ 1 / 2 < α 0`.
  - `Papers.arxiv_2204_09478.not_isVonNeumannRegularElem_of_one_half_lt`, `not_isVonNeumannRegularElem_of_n_div_succ_lt`, and `not_isVonNeumannRegularElem_finFour_of_four_fifths_lt`: prove both the sharp $\alpha_0 > 1/2$ obstruction and the preprint's $\alpha_0 > n/(n+1)$ and $\alpha_0 > 4/5$ corollaries.

---

### 4. Theorem 5.2 (`Regularity.tex:736–743`): Normalization at the Trivial Representation and Central Approximate Identity

- **Compiled source (`arXiv:2204.09478v3`, `Regularity.tex:736–743`)**: States that for a compatible mapping $\gamma : \widehat{G} \to \mathbf{M}(G)$ on a compact Lie group $G$, $\gamma = \hat{\mu}$ for some $\mu \in P(G)$ if and only if $\gamma$ is Lo–Ng positive, written in eq. (5.4) as $h_n(g) = \sum_{\pi \in S_n} z_\pi^{(n)} d_\pi \mathrm{tr}(\pi(g)\gamma(\pi)) \ge 0$ for all $g \in G$, where $\#(S_m), \#(S_n) < \infty$ and $\pi_0 \in S_n$ for all $n$.
- **Note**: Two hypotheses from Theorem 4.3.2 of Applebaum (*Probability on Compact Lie Groups*, Springer, 2014) were omitted in transcription:
  1. **Normalization $\gamma(\pi_0) = I_1$**: Lo–Ng positivity is a convex cone condition preserved under nonnegative scaling (in particular $\gamma = 0$ is Lo–Ng positive), whereas every probability measure $\mu \in P(G)$ has total mass $1$ and therefore satisfies $\hat{\mu}(\pi_0) = 1$.
  2. **Approximate-identity specification of $(S_n, z^{(n)})$**: In eq. (5.4), the finite sets $S_n$ and coefficients $z_\pi^{(n)}$ cannot be arbitrary sequences containing $\pi_0$ (for example, $S_n = \{\pi_0\}$ with $z_{\pi_0}^{(n)} = 1$ makes $h_n(g) = 1 \ge 0$ for every $\gamma$ satisfying $\gamma(\pi_0) = 1$, even when $\gamma(\pi)$ has norm $> 1$ at nontrivial representations $\pi$); rather, the kernels $K_n(g) = \sum_{\pi \in S_n} z_\pi^{(n)} d_\pi \chi_\pi(g)$ must form a central trigonometric approximate identity in $C(G)$.
- **Lean counterexamples & amended theorems ([`LoNgCriterion.lean`](Papers/arxiv_2204_09478/LoNgCriterion.lean) & [`ApproxIdentity.lean`](Papers/arxiv_2204_09478/ApproxIdentity.lean))**:
  - `Papers.arxiv_2204_09478.isLoNgPositive_zero` and `not_exists_fourierTransform_eq_zero`: prove that $\gamma = 0$ is Lo–Ng positive on every compact Hausdorff group $G$, yet $\hat{\mu} \neq 0$ for every $\mu \in P(G)$.
  - `Papers.arxiv_2204_09478.exists_non_measure_pos_seq_of_nontrivial`: on every nontrivial compact Hausdorff group $G$, constructs $(S_n, z^{(n)})$ with $\pi_0 \in S_n$ and $\gamma \in \Delta(G)$ with $\gamma(\pi_0) = 1$ such that $h_n(g) \ge 0$ for all $n, g$, yet $\gamma \neq \hat{\mu}$ for all $\mu \in P(G)$.
  - `Papers.arxiv_2204_09478.exists_fourierTransform_eq_iff_isLoNgPositive` and `existsUnique_fourierTransform_eq_of_isLoNgPositive`: prove on every compact Hausdorff topological group $G$ that `IsLoNgPositive γ ∧ γ (trivialIrrepClass G) = 1 ↔ ∃! μ : RegularProbabilityMeasure G, fourierTransform μ = γ`.
  - `Papers.arxiv_2204_09478.exists_isCentralTrigApproxId`, `secondCountableTopology_of_isCentralTrigApproxId`, `existsUnique_fourierTransform_eq_of_forall_nonneg_trigApproxId`, `exists_seq_loNg_criterion`, and `exists_seq_loNg_criterion_unique`: construct a monotone exhaustive central trigonometric approximate identity containing $\pi_0$ on every second-countable compact Hausdorff group (including all compact Lie and metrizable compact groups), prove second-countability is necessary for `IsCentralTrigApproxId`, and prove the repaired self-contained sequential characterization eq. (5.4) (instantiated concretely on `Circle` and `Equiv.Perm (Fin 3)`).

---

### 5. Remark 5.3[1] (`Regularity.tex:750–759`): Typographically Merged Equation in the Bochner Comparison

- **Compiled source (`arXiv:2204.09478v3`, `Regularity.tex:754`)**: Writes the unnumbered display
  $$\hat{\mu}(\chi) = \int_G \overline{\chi(g)}\,\mu(dg)\,F(x_i - x_j) \ge 0 \textrm{ if and only if } F(\hat{e}) = 1,\, F \textrm{ is continuous at } \hat{e}.$$
- **Note**: Two separate formulas — the definition of the abelian Fourier–Stieltjes transform $\hat{\mu}(\chi) = \int_G \overline{\chi(g)}\,\mu(dg)$ and the Hermitian positive-definiteness condition $\sum_{i,j} \overline{c_i} c_j F(\chi_j \chi_i^{-1}) \ge 0$ — were fused without punctuation into a single product inequality, while omitting the coefficients $c_i \in \mathbb{C}$ in the positive-definiteness sum. Literally, even for $G = \mathbb{Z}/2\mathbb{Z}$, $F \equiv 1$ (continuous, positive definite, $F(\hat{e}) = 1$), $\mu = \delta_a$ ($a \neq e$), and the sign character $\chi$, the product $(\int_G \overline{\chi(g)}\,\mu(dg)) \cdot F(\hat{e})$ equals $-1 < 0$.
- **Lean counterexample & amended theorems ([`BochnerConnection.lean`](Papers/arxiv_2204_09478/BochnerConnection.lean))**:
  - `Papers.arxiv_2204_09478.not_literal_eq_five_five`: exhibits $F, \mu, \chi$ on $G = \mathrm{Multiplicative}(\mathrm{ZMod}\ 2)$ with $F(1) = 1$, `Continuous F`, and `IsCompactAbelianBochnerPositive F` for which `(∫ g, star (χ g : ℂ) ∂μ.toMeasure * F (1 / 1)).re < 0`.
  - `Papers.arxiv_2204_09478.isCompactAbelianBochnerPositive_iff_existsUnique_regularProbability_conj`, `isCompactAbelianBochnerPositive_iff_existsUnique_regularProbability`, and `bochner_euclidean_bridge`: derive the compact abelian Bochner theorem on `PontryaginDual G` directly from the repaired Lo–Ng criterion (Theorem 5.2) in both conjugate-character and unconjugated conventions, and connect to `TauCeti.bochner_probabilityMeasure`.

## Source & Attribution

- **Title**: *Regularity Of The Semi-group Of Regular Probability Measures On Compact Hausdorff Topological Groups*
- **Author(s)**: M. N. N. Namboodiri
- **Copyright**: Copyright © 2022 M. N. N. Namboodiri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.09478 (`arXiv:2204.09478v3`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every definition, proposition, theorem, example, remark, and statement repair in `Papers/arxiv_2204_09478/` (and in the reusable prerequisite modules under `PaperLib/MeasureTheory/Group/CompactConvolution/`) is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external literature axioms (`megatheorem`s) and zero unproven conjecture hypotheses. Where the preprint restricts Section 5 to compact Lie groups to invoke the Lo–Ng criterion, this formalization proves the repaired Lo–Ng criterion in full generality for arbitrary compact Hausdorff topological groups (and its sequential central approximate-identity variant `exists_seq_loNg_criterion` / `exists_seq_loNg_criterion_unique` on every second-countable compact Hausdorff group, including all compact Lie groups and all metrizable compact Hausdorff groups, together with necessity of second-countability in `secondCountableTopology_of_isCentralTrigApproxId`).

Five minor statement discrepancies in the compiled source `Regularity.tex` (`arXiv:2204.09478v3`) are documented in `## Formalization Notes`, each paired with both a machine-checked counterexample to the literal text and a proved amended theorem.

## Mathematical Overview & Module Map

Let $G$ be a compact Hausdorff topological group equipped with its Borel $\sigma$-algebra, and let $P(G)$ (`MeasureTheory.RegularProbabilityMeasure G`) denote the convolution monoid of regular Borel probability measures on $G$. All paper declarations live inside `namespace Papers.arxiv_2204_09478` and are exported by [`Papers/arxiv_2204_09478.lean`](Papers/arxiv_2204_09478/).

### 1. Reusable Compact Group Convolution Prerequisites (`PaperLib/MeasureTheory/Group/CompactConvolution/`)

- **`Basic.lean`**: `MeasureTheory.RegularProbabilityMeasure G`, closed/compact support API, Dirac point masses (`dirac`), finite convex combinations of Dirac masses (`finsetSum`), and normalized Haar probability measure (`haarProb`).
- **`Convolution.lean`**: Riesz–Markov–Kakutani convolution monoid `instMonoid` on `RegularProbabilityMeasure G` without any second-countability restriction, Fubini-type integral identities (`integral_mul`, `integral_mul_swap`, `integral_mul_complex`), Borel set evaluation formulas (`mul_apply`, `mul_apply_swap`), and compatibility with `Measure.mconv` when `G` is second-countable (`toMeasure_mul_eq_mconv`).
- **`WendelKawadaIto.lean`**: Wendel's support theorem `(μ * ν).support = μ.support * ν.support` (`support_mul`), Wendel's characterization of invertible measures `IsUnit μ ↔ ∃ x, μ = dirac x` (`isUnit_iff_exists_eq_dirac`), compact subsemigroups of topological groups are subgroups (`isSubgroup_of_isCompact_mul_self`), and the Kawada–Ito characterization of idempotent regular probability measures as normalized Haar measures on closed subgroups (`eq_map_haarProbMeasure_of_isIdempotentElem`).

### 2. Algebraic Non-Regularity & Elementary Regular Elements ([`Regularity.lean`](Papers/arxiv_2204_09478/Regularity.lean) & [`WeakStarConvex.lean`](Papers/arxiv_2204_09478/WeakStarConvex.lean), Sections 1–3)

- **Preliminaries (Section 2)**: real-valued Borel convolution formula `mul_apply_real` (`Regularity.tex:162–165`) and algebraic regularity of $M_N(\mathbb{C})$ via Moore–Penrose pseudoinverses `isRegular_matrix_complex` (`Regularity.tex:166–170`).
- **Main Non-Regularity Theorem (Theorem 3.3, `Regularity.tex:185–250`)**: `not_isRegular_regularProbabilityMeasure` and `isRegular_regularProbabilityMeasure_iff_subsingleton` prove that `Semigroup.IsRegular (RegularProbabilityMeasure G)` holds if and only if `Subsingleton G`, splitting into the case $\exists a \in G,\, a^2 \neq 1$ (where $(\delta_1 + \delta_a)/2$ is non-regular) and the exponent-$2$ case $\forall a \in G,\, a^2 = 1$ (where $\alpha_0 \delta_1 + \alpha_1 \delta_a$ with $\alpha_0 \neq 1/2$ is non-regular).
- **Two-Point Mixtures, $|G| = 2$, and Extreme Points (Proposition 3.4 & Remarks 3.5–3.6, `Regularity.tex:251–263`)**:
  - `isVonNeumannRegularElem_halfDiracOneAdd_iff`: $(\delta_1 + \delta_g)/2$ is von Neumann regular in $P(G)$ iff $g^2 = 1$.
  - `isVonNeumannRegularElem_iff_of_card_eq_two`: when $|G| = 2$ with $G = \{1, a\}$, the regular elements of $P(G)$ are precisely $\{\delta_1, \delta_a, (\delta_1 + \delta_a)/2\}$.
  - `convDiracSubmonoid`, `isVonNeumannRegularElem_convDiracSubmonoid_iff`, `IsExtremePoint`, and `isExtremePoint_iff_exists_eq_dirac` (`Regularity.lean`): the finitely-supported Dirac convex-hull submonoid $\mathrm{Conv}\{\delta_g : g \in G\}$ and characterization of extreme points of $P(G)$ as Dirac point masses.
  - **Weak$^*$ compactness, group characterization & Krein–Milman ([`WeakStarConvex.lean`](Papers/arxiv_2204_09478/WeakStarConvex.lean))**: `toWeakDual` (`toWeakDual_injective`), `weakStarProbSet`, `mem_weakStarProbSet_iff` (via Riesz–Markov–Kakutani), `convex_weakStarProbSet`, `isClosed_weakStarProbSet`, `isCompact_weakStarProbSet` (Banach–Alaoglu), `mem_extremePoints_weakStarProbSet_iff` (bridging to Mathlib's `Set.extremePoints ℝ`), `extremePoints_weakStarProbSet_eq`, `image_toWeakDual_convDiracSubmonoid`, `closure_convexHull_weakStarDiracSet_eq` (`closure (convexHull ℝ (weakStarDiracSet G)) = weakStarProbSet G` via `closure_convexHull_extremePoints`), and `forall_isUnit_iff_subsingleton` (Wendel's criterion that $P(G)$ is a group iff `Subsingleton G`, `Regularity.tex:151`).
- **Elementary Abelian $2$-Subgroups & Obstruction Matrices (Example 3.8, Remarks 3.9–3.10, Example 3.11, `Regularity.tex:276–662`)**:
  - `uniformSubgroupMeasure_isVonNeumannRegularElem`: uniform averages over finite subgroups $H \le G$ are idempotent and regular.
  - `support_eq_of_isSemigroupInverse_of_pow_two_eq_one` and `not_isVonNeumannRegularElem_of_isUnit_obstructionMatrix`: on any finite subgroup $H = \{g_0 = 1, g_1, \dots, g_n\}$ of exponent $2$, invertibility of the $(n+1)\times(n+1)$ Cayley obstruction matrix $A_{j,k} = \alpha_{S_j(k)}$ (`obstructionMatrix`) prevents $\sum_{k=0}^n \alpha_k \delta_{g_k}$ (with all $\alpha_k > 0$) from having a generalized inverse in $P(G)$.
  - `isStrictlyRowDiagDominant_obstructionMatrix_iff`, `not_isVonNeumannRegularElem_of_one_half_lt`, and `not_isVonNeumannRegularElem_of_n_div_succ_lt`: strict row diagonal dominance of $A$ is equivalent to the sharp bound $\alpha_0 > 1/2$, implying the preprint's sufficient bounds $\alpha_0 > n/(n+1)$ and $\alpha_0 > 4/5$ (for $n = 3$).
  - `card_ne_three_of_forall_sq_eq_one`, `finFour_mul_table`, `obstructionMatrix_finFour_eq`, `not_isVonNeumannRegularElem_finFour_of_four_fifths_lt`, and `example311_kleinFour_witness`: complete Klein four-group ($|G| = 4$) multiplication table, doubly stochastic $4 \times 4$ obstruction matrix, and concrete witness on `Multiplicative (ZMod 2 × ZMod 2)`.

### 3. Noncommutative Fourier Transform & Regular Semigroup Embeddings ([`FourierSemigroup.lean`](Papers/arxiv_2204_09478/FourierSemigroup.lean), Section 4)

- **Unitary Dual & Fourier–Stieltjes Transform (`Regularity.tex:668–684`)**: represented on `TauCeti.IrrepClass ℂ G`, with `trivialIrrepClass G`, `dim_model_eq_one_of_comm`, operator-valued transform `fourierOp μ m`, matrix-valued transform `fourierTransform μ : DeltaSemigroup G`, anti-multiplicativity `fourierTransform (μ * ν) = fourierTransform ν * fourierTransform μ` (`fourierTransform_mul`), and injectivity `fourierTransform_injective` via Peter–Weyl density of `TauCeti.representativeSubmodule ℂ G`.
- **Ambient Regular Semigroups (Theorem 4.1, `Regularity.tex:685–716`)**: `DeltaSemigroup G`, `IrrepMatrixUnion G`, `SMapSemigroup G`, `compatibleSubsemigroup G`, and `compatibleEquivDeltaSemigroup G`, with algebraic regularity `isRegular_deltaSemigroup` and `isRegular_sMapSemigroup` proved via pointwise Moore–Penrose pseudoinverses (`Matrix.pinv`), alongside non-regularity `not_isRegular_fourierTransformSubsemigroup` of the embedded image $\widehat{P(G)}$ when $G$ is nontrivial.

### 4. Lo–Ng Positivity & the Repaired Lo–Ng Criterion ([`LoNgCriterion.lean`](Papers/arxiv_2204_09478/LoNgCriterion.lean) & [`ApproxIdentity.lean`](Papers/arxiv_2204_09478/ApproxIdentity.lean), Section 5)

- **Lo–Ng Positivity (Definition 5.1, `Regularity.tex:725–735`)**: `IsLoNgPositive γ` on `DeltaSemigroup G` and necessity `isLoNgPositive_fourierTransform`.
- **Repaired Lo–Ng Criterion (Theorem 5.2, `Regularity.tex:736–743`)**:
  - `exists_fourierTransform_eq_iff_isLoNgPositive` and `existsUnique_fourierTransform_eq_of_isLoNgPositive` (`LoNgCriterion.lean`): for every compact Hausdorff topological group $G$ and $\gamma \in \Delta(G)$, $\gamma = \hat{\mu}$ for a (unique) $\mu \in P(G)$ if and only if $\gamma$ is Lo–Ng positive and $\gamma(\pi_0) = 1$, proved via Schur orthogonality, Peter–Weyl density, positive extension to $C(G, \mathbb{R})$, and the Riesz–Markov–Kakutani representation theorem.
  - `IsCentralTrigApproxId` and `existsUnique_fourierTransform_eq_of_forall_nonneg_trigApproxId` (`LoNgCriterion.lean`), completed in [`ApproxIdentity.lean`](Papers/arxiv_2204_09478/ApproxIdentity.lean) by `exists_isCentralTrigApproxId` (constructing monotone exhaustive central trigonometric approximate identities containing $\pi_0$ under `[SecondCountableTopology G]`, covering all compact Lie and metrizable compact groups), `secondCountableTopology_of_isCentralTrigApproxId` (proving second-countability is necessary for `IsCentralTrigApproxId`), `fourierTransform_seq_nonneg_of_isCentralTrigApproxId`, `exists_fourierTransform_eq_of_forall_nonneg_trigApproxId`, `exists_seq_loNg_criterion`, `exists_seq_loNg_criterion_unique`, and concrete witnesses `exists_isCentralTrigApproxId_circle`, `exists_seq_loNg_criterion_circle`, `exists_isCentralTrigApproxId_permFinThree`, and `exists_seq_loNg_criterion_permFinThree`.
- **Moore–Penrose & Inner-Inverse Regularity Criterion (Remark 5.3[2], `Regularity.tex:760`)**: `isVonNeumannRegularElem_of_isLoNgPositive_pinv` and `isVonNeumannRegularElem_of_isLoNgPositive_of_isInnerInverse` show that if $\pi \mapsto (\hat{\mu}(\pi))^\dagger$ (or any normalized inner inverse of $\hat{\mu}$) is Lo–Ng positive, then $\mu$ is von Neumann regular in $P(G)$ (automatically handling normalization at $\pi_0$ via $1^\dagger = 1$).

### 5. Connection to Bochner's Theorem ([`BochnerConnection.lean`](Papers/arxiv_2204_09478/BochnerConnection.lean), Remark 5.3[1])

- **Compact Abelian Bochner Theorem from Theorem 5.2 (`Regularity.tex:750–759`)**: `IsCompactAbelianBochnerPositive F`, `abelianCharacterDeltaSemigroup F`, `isLoNgPositive_abelianCharacterDeltaSemigroup`, `isCompactAbelianBochnerPositive_iff_existsUnique_regularProbability_conj`, and `isCompactAbelianBochnerPositive_iff_existsUnique_regularProbability` derive the compact abelian Bochner theorem on `PontryaginDual G` directly from the repaired Lo–Ng criterion via the GNS unitary representation, commutative C\*-algebra Gelfand duality, and compact-discrete Pontryagin duality, together with `bochner_euclidean_bridge` (`TauCeti.bochner_probabilityMeasure`) and `not_literal_eq_five_five`.

### 6. The Idempotent-Generated Subsemigroup $\Omega(G)$ ([`IdempotentGenerated.lean`](Papers/arxiv_2204_09478/IdempotentGenerated.lean), Section 6)

- **Structure of $\Omega(G)$ (`Regularity.tex:763–774`)**: `idempotentGeneratedSubsemigroup G` ($\Omega(G) = \langle \{e \in P(G) : e^2 = e\}\rangle$), `one_mem_support_of_mem_idempotentGeneratedSubsemigroup` ($1 \in \mathrm{supp}(\mu)$ for all $\mu \in \Omega(G)$), and `dirac_mem_idempotentGeneratedSubsemigroup_iff` ($\delta_x \in \Omega(G) \iff x = 1$).
- **Questions 6[1]–6[3] (`IsOmegaRegularQuestion`, `IsOmegaMaximalRegularQuestion`, `RegularElementsCharacterization`)**:
  - **Question 6[1] (Abelian case)**: `mul_comm_iff_comm` (convolution on $P(G)$ is commutative iff $G$ is abelian, `Regularity.tex:151`) and `isOmegaRegularQuestion_of_comm` (every element of $\Omega(G)$ is idempotent — and hence $\Omega(G)$ is a regular subsemigroup — whenever $G$ is commutative).
  - **Question 6[2] (Resolved negatively for all nontrivial $G$)**: `not_isOmegaMaximalRegularQuestion` constructs the strictly larger coset subsemigroup `cosetIdempotentGeneratedSubsemigroup G` ($\{\omega * \delta_x : \omega \in \Omega(G),\, x \in G\}$) and proves that whenever $\Omega(G)$ is regular and $G$ is nontrivial, this coset subsemigroup is also regular and strictly contains $\Omega(G)$ (since $\delta_x \notin \Omega(G)$ for $x \neq 1$).
  - **Question 6[3] (Complete abelian characterization)**: `mem_regularSet_iff_exists_isIdempotentElem_mul_dirac_of_comm` and `regularElementsCharacterization_of_comm` prove via the Kawada–Ito theorem that on every compact Hausdorff abelian group $G$, $\mu \in P(G)$ is von Neumann regular if and only if $\mu = e * \delta_x$ is a translate of the normalized Haar measure $e$ of a closed subgroup of $G$.
