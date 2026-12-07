# Equidistribution of High-Rank Polynomials with Variables Restricted to Subsets of $\mathbb{F}_p$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of W. T. Gowers and Thomas Karam, *Equidistribution of high-rank polynomials
with variables restricted to subsets of $\mathbb{F}_p$* (`arXiv:2209.04932v1`, 2022), organized
under `Papers/arxiv_2209_04932/` in the namespace `Papers.arxiv_2209_04932`.

## Formalization Notes

The notes below record minor repairable discrepancies and standing assumptions identified while
formalizing W. T. Gowers and Thomas Karam, *Equidistribution of high-rank polynomials with
variables restricted to subsets of $\mathbb{F}_p$* (`arXiv:2209.04932v1`, `main.tex`). Items 1–5
below are each accompanied by a `sorry`-free disproof theorem proved solely under standard Lean
axioms in `Papers/arxiv_2209_04932/Errata.lean` or
`Papers/arxiv_2209_04932/ErrataPolynomial.lean`, together with the amended formulation used to
prove all downstream results of the paper. Item 6 records standing paper hypotheses made explicit
in Lean theorem signatures, and Items 7–8 record two local repairs in Section 4 (Lemma 4.2 and
Proposition 4.6).

### 1. Degree Constraint in Restricted Polynomial Rank (`main.tex:124–137`, `main.tex:152`)

- **Source statement**: Definition 1.3 (rank of a polynomial, `main.tex:133–136`) defines
  the unrestricted-degree restricted rank $\mathrm{rk}_S P = \min\{\mathrm{rk}\,P': P'|_{S^n} =
  P|_{S^n}\}$ without requiring $\deg P' \le \deg P$, and Theorem 1.4 (main theorem,
  `main.tex:152`) states the chain $\mathrm{rk}_{d, S} P \le \mathrm{rk}_S P \le H_{p, d, S}(\varepsilon)$
  for $\deg P = d < p$.
- **Counterexamples**: Without $\deg P' \le \deg P$ (recorded as `polyRankOnRaw`), over
  $\mathbb{F}_3$ on $S = \{0, 1\}$, multiplying a quadratic polynomial $P$ by $(X_0 + 1)^2$
  preserves all values on $S^n$ while expressing $P' = (X_0 + 1) \cdot ((X_0 + 1) P)$ as a single
  product of degree-$< 4$ polynomials, collapsing $\mathrm{rk}_S^{\mathrm{raw}} P$ to $1$ while
  $\mathrm{rk}_{2, S} P$ grows with the number of disjoint variable pairs:
  - `Papers.arxiv_2209_04932.errata_polyRankOnRaw_lt_polyRankDegOn_six` ($p = 3$, $d = 2$,
    $S = \{0, 1\}$, $n = 6$, $P = X_0 X_1 + X_2 X_3 + X_4 X_5$): `polyRankOnRaw S P = 1` whereas
    `polyRankDegOn 2 S P = 2`.
  - `Papers.arxiv_2209_04932.errata_polyRankOnRaw_lt_polyRankDegOn_ten` ($p = 3$, $d = 2$,
    $S = \{0, 1\}$, $n = 10$, $P = \sum_{r=0}^4 X_{2r} X_{2r+1}$): `polyRankOnRaw S P = 1` whereas
    `3 ≤ polyRankDegOn 2 S P`, giving a counterexample to even a $+1$ additive slack.
- **Formalization**: `Papers.arxiv_2209_04932.polyRankOn` restricts the minimum to polynomials $P'$
  agreeing with $P$ on $S^n$ with $\deg P' \le \deg P$ (`Defs.lean`).

### 2. Constant-Polynomial Boundary Case in $\mathrm{rk}_{d, S} P \le \mathrm{rk}_S P$ (`main.tex:152`)

- **Source statement**: Theorem 1.4 (main theorem, `main.tex:152`) states
  $\mathrm{rk}_{d, S} P \le \mathrm{rk}_S P$ for every degree-$d$ polynomial $P$ ($1 \le d < p$).
- **Counterexample**: Even with $\deg P' \le \deg P$ (`polyRankOn`), when $d \ge 2$ and $P$ agrees
  on $S^n$ with a nonzero constant $c \ne 0$ (for example $P(X_0) = X_0^2 - X_0 + 1 \equiv 1$ on
  $S = \{0, 1\} \subseteq \mathbb{F}_p$ for any prime $p \ge 3$), choosing $P' = 1$ of degree $0$
  gives $\mathrm{rk}_S P = \mathrm{rk}_0(1) = 0$, whereas $\mathrm{rk}_{2, S} P = 1$ because an
  empty sum of degree-$< 2$ products is identically $0 \ne 1$. Verified in
  `Papers.arxiv_2209_04932.errata_const_polyRankOn_lt_polyRankDegOn`.
- **Formalization**: `Papers.arxiv_2209_04932.polyRankDegOn_le_polyRankOn_add_one` proves
  $\mathrm{rk}_{d, S} P \le \mathrm{rk}_S P + 1$ in general, and
  `Papers.arxiv_2209_04932.polyRankDegOn_le_polyRankOn_of_not_const` proves
  $\mathrm{rk}_{d, S} P \le \mathrm{rk}_S P$ whenever $P$ does not agree on $S^n$ with a nonzero
  constant. Accordingly, `Papers.arxiv_2209_04932.main_theorem` bounds both `polyRankOn S P` and
  `polyRankDegOn d S P` by `polyEquidistBound d S ε`, and
  `Papers.arxiv_2209_04932.main_theorem_not_const` gives the chain inequality in the
  non-constant case.

### 3. Omitted Square Root in Root-of-Unity and Linear-Form Bounds (`main.tex:238–240`, `264`, `732–734`)

- **Source statements**:
  - Lemma 2.1 (average of roots of unity, `main.tex:238–240`) states
    $|\mathbb{E}_{x \sim D}\omega_p^x| \le 1 - c\pi^2/p^2$ for $p \ge 3$, $0 < c \le 1/2$, and
    $\max_x D(x) \le 1 - c$ (the proof at `main.tex:256–257` establishes this bound for the squared
    modulus $|\beta + (1 - \beta)\omega_p|^2$).
  - Proposition 2.2 (equidistribution of high-support linear forms, `main.tex:264`)
    propagates this to $|\mathrm{bias}_{t, D}(l)| \le (1 - c\pi^2/p^2)^{\mathrm{rk}_1(l)}$.
  - Proposition 4.4 (equidistribution of multi-alphabet linear forms, `main.tex:732–734`)
    analogously states $(1 - \pi^2/(C_0 p^2))^{\mathrm{rk}_1(l_1)}$.
- **Counterexamples**: For every prime $p \ge 3$, $c = 1/2$ ($C_0 = 2$), and $D =
  \mathrm{Unif}(\{0, 1\})$, $|\mathbb{E}_{x \sim D}\omega_p^x| = \cos(\pi/p) > 1 - \pi^2/(2p^2)$:
  - `Papers.arxiv_2209_04932.errata_average_roots_of_unity_counterexample`
  - `Papers.arxiv_2209_04932.errata_linearForm_equidistribution_counterexample`
  - `Papers.arxiv_2209_04932.errata_multiAlphabet_linearForm_counterexample`
- **Formalization**: Since $1 - 4c(1-c)\sin^2(\pi/p) \le 1 - c\pi^2/p^2$ and also
  $\le \exp(-2c\pi^2/p^2)$, taking the square root yields both $\sqrt{1 - c\pi^2/p^2} \le 1 -
  c\pi^2/(2p^2)$ (`norm_expect_charOf_le_sqrt`, `norm_expect_charOf_le_one_sub_half`) and
  $\exp(-c\pi^2/p^2)$ (`norm_expect_charOf_le_exp`), propagating cleanly to
  `norm_biasPMF_linearForm_le_exp`, `norm_biasPMF_linearForm_le`, and
  `norm_biasUniform_multiAlphabet_linearForm_le` while keeping the downstream bilinear and
  multilinear constants intact.

### 4. Degree-Drop Subadditivity of $\mathrm{rk}_S$ at $|S| = 2$ (`main.tex:430`, `641–642`)

- **Source statements**: In the $|S| = 2$ quadratic proof (`main.tex:430`), the authors write
  $\mathrm{rk}_S P \le \mathrm{rk}_S(P + d) + 1$ for a diagonal quadratic $d$; in the $|S| = 2$
  polynomial proof (`main.tex:641–642`), the authors write $\mathrm{rk}_S(R + R_0) \le 1$ because
  $R + R_0$ coincides on $S^n$ with a polynomial of degree at most $d - 1$.
- **Counterexamples**: At $p = 3$, $S = \{0, 1\}$, and $P = R = X_0^2 + X_1^2$, we have
  $\mathrm{rk}_S P = 2$:
  - Taking $d = -(X_0^2 + X_1^2)$ gives $P + d = 0$, so $\mathrm{rk}_S(P + d) = 0$ and
    $\mathrm{rk}_S P = 2 \not\le 0 + 1$
    (`Papers.arxiv_2209_04932.errata_diag_subadditivity_rk_S_counterexample`).
  - Taking $R_0 = 0$, $R + R_0$ agrees on $\{0, 1\}^2$ with the linear form $X_0 + X_1$ (giving
    $\mathrm{rk}_{2, S}(R + R_0) \le 1$, whereas $\mathrm{rk}_1(X_0 + X_1) = 2$), and in fact
    $\mathrm{rk}_S(R + R_0) = 2 > 1$ (`Papers.arxiv_2209_04932.errata_remainder_rk_S_gt_one`).
- **Formalization**: `Papers.arxiv_2209_04932.polyRankOn_quad_le_of_biasSet_ge` (`Quadratic.lean`)
  and `Papers.arxiv_2209_04932.polyRankOn_le_of_biasSet_ge_card_two` (`MultilinearSizeTwo.lean`)
  bound degree-$d$ rank on the combined approximant directly when $P$ does not agree on $S^n$ with
  any polynomial of degree $< d$, and apply the degree-induction hypothesis otherwise.

### 5. Missing $d < p$ Hypothesis in Section 3.3 (`main.tex:609`, `639`)

- **Source statements**: Lemma 3.9 (unique symmetric multilinear form, `main.tex:609`) and
  Proposition 3.11 (main theorem for alphabets of size 2, `main.tex:639`) state only
  $p \ge 3$ and $d \ge 2$, omitting the standing assumption $d < p$ of Theorem 1.4 (`main.tex:152`;
  cf. Section 7, `main.tex:985`, which notes that $d < p$ is used so $d! \ne 0$ when assigning a
  symmetric $d$-linear form).
- **Counterexample**: At $p = d = 3$ and $Q(X_0, X_1, X_2) = X_0 X_1 X_2$ over $\mathbb{F}_3$, any
  symmetric $3$-linear form $m : (\mathbb{F}_3^3)^3 \to \mathbb{F}_3$ satisfies a polarization
  identity whose right-hand side is $6\,m(e_0, e_1, e_2) = 0$ in characteristic $3$, whereas the
  corresponding alternating sum of $Q$ equals $1 \ne 0$. Hence no symmetric $3$-linear form
  satisfies $Q(y) = m(y, y, y)$ for all $y \in \mathbb{F}_3^3$. Verified in
  `Papers.arxiv_2209_04932.errata_unique_symmetric_multilinear_missing_deg_lt_p`.
- **Formalization**: `Papers.arxiv_2209_04932.exists_unique_symm_multilinear_of_squareFreeHomog`
  assumes `[NeZero (d.factorial : F)]` and
  `Papers.arxiv_2209_04932.polyRankOn_le_of_biasSet_ge_card_two` includes `hdp : d < p`.

### 6. Explicit Standing Hypotheses

- **Non-trivial character parameter $t \ne 0$ (`main.tex:116–120`, `278–280`, `194`, `539`)**:
  Definition 1.2 defines $\mathrm{bias}_{t, D}$ for $t \in \mathbb{F}_p^*$, while Proposition 2.3
  writes "for every $t \in \mathbb{F}_p$" (and Propositions 1.8 and 3.5 leave $t \ne 0$ implicit).
  The Lean statements `norm_biasBilin_le`, `norm_biasMultilinearPMF_two_le`,
  `partitionRank_le_multilinearBound_of_bias_ge`, and `partitionRank_le_of_biasMultilinearSet_ge`
  state `ht : t ≠ 0` explicitly.
- **Order and characteristic bounds $2 \le D < p$ in Section 5 (`main.tex:813–819`)**:
  Constructing the profile-symmetric multilinear form $m_s$ by averaging over the profile stabilizer
  requires $|\mathrm{Stab}(s)|$ invertible in $\mathbb{F}_p$ (ensured by $D < p$ since
  $|\mathrm{Stab}(s)| \mid D!$), and Lemma 5.2 uses tensor essential partition rank, which is
  defined for order $D \ge 2$. `partEssentialRank_le_essentialPartitionRank` states `2 ≤ D` and
  `(hstab : (profileStabCard s : F) ≠ 0)` explicitly (discharged from `D < p` via
  `profileStabCard_cast_ne_zero` in `PolyParts.lean`).

### 7. Prime Guard $p \ge 3$ in Multi-Dimensional Mixing (`main.tex:695–697`)

- **Source statement**: Lemma 4.2 (mixing of distributions on $\mathbb{F}_p^k$, `main.tex:695–697`)
  states "Let $p$ be a prime" without explicitly requiring $p \ge 3$, although its proof
  (`main.tex:700–704`) invokes Lemma 2.1's $p \ge 3$ Fourier-decay bound $\exp(-c\pi^2/p^2)$ (and
  both the preceding paragraph at `main.tex:687` and Proposition 4.3 at `main.tex:713` assume
  $p \ge 3$). At $p = 2$, $k = 1$, and $D(0) = 1 - c$, $D(1) = c$ for small $c > 0$, the nontrivial
  Fourier coefficient $1 - 2c$ decays more slowly than $\exp(-c\pi^2/4)$, so the threshold
  $M \ge 2 k p^2 \log p / (c\pi^2)$ does not suffice at $p = 2$.
- **Formalization**: `Papers.arxiv_2209_04932.norm_pmfNsmul_sub_inv_pi_le`
  (`MultiAlphabetMixing.lean`) adds the explicit hypothesis `hp : 3 ≤ p` (matching Lemma 3.3 and
  Proposition 4.3) and takes an integer convolution count `M : ℕ` satisfying
  `2 * (k : ℝ) * (p : ℝ) ^ 2 * Real.log p / (c * Real.pi ^ 2) ≤ M`.

### 8. Missing $d = 2$ Branch in the Multi-Alphabet Rank Threshold (`main.tex:783`, `787–792`)

- **Source statement**: Prior to Proposition 4.6 (equidistribution of multi-alphabet multilinear
  forms, `main.tex:787–792`), `main.tex:783` defines the recursive rank threshold
  $B_{d, p, k, C_0}(\varepsilon)$ uniformly for all $d \ge 2$ via $A_{d, \mathbb{F}_p}$ and
  $\log_p (\varepsilon/2)^{-1}$, omitting the distinct $d = 2$ $\log_{p/2}$ formula required by
  Proposition 4.5 (`main.tex:756`). In addition, applying the contrapositive of Proposition 4.5 at
  a real threshold $l = B_{d-1, p, k, C_0}(\varepsilon/2)$ during the induction step
  (`main.tex:794–796`) uses strict inequality.
- **Formalization**: `Papers.arxiv_2209_04932.multiAlphabetBound` (`MultiAlphabet.lean`) adds the
  explicit $d = 2$ branch
  $\max\bigl(0,\, 2(p-1)\log_{p/2}(p)\, M\, B_{1,p,k,C_0}(\varepsilon/2) + (p-1) M \log_{p/2}((\varepsilon/2)^{-1})\bigr)$
  with integer mixing count $M = \lceil 2 k C_0 p^2 \log p / \pi^2 \rceil$
  (`multiAlphabetMixingSteps`), and uses `TensorRank.janzerMilicevicBound` for $d \ge 3$.
  `Papers.arxiv_2209_04932.norm_biasUniform_multiAlphabet_le` (and its `partitionRank` form
  `norm_biasUniform_multiAlphabet_le_of_partitionRank`) assume `hp : 3 ≤ p` (ensuring $p/2 > 1$)
  and strict inequality `multiAlphabetBound d p k C₀ ε < (multiLinearFormRank (m ι₀) : ℝ)` (with
  `norm_biasUniform_multiAlphabet_le_of_add_one_le` providing a `+ 1 ≤` corollary).

## Source & Attribution

- **Title**: *Equidistribution of high-rank polynomials with variables restricted to subsets of $\mathbb{F}_p$*
- **Author(s)**: W. T. Gowers, Thomas Karam
- **Copyright**: Copyright © 2022 W. T. Gowers, Thomas Karam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.04932 (`arXiv:2209.04932v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, propositions, corollaries, and theorems across Sections 1–6 of
`main.tex` are formalized in Lean 4, including the tensor-rank results of Sections 2, 3.1, 4.1
(`MultiAlphabetMixing`), 5.1 (`PolyParts`), and 6 (`Surjectivity`), together with the decoupling,
subset-reduction, and counterexample modules (`Errata`, `ErrataPolynomial`). Section 7
(`main.tex:983–1008`) consists exclusively of open conjectures and open structural questions for
future work ($d \ge p$, logarithmic rank bounds, and polynomial range questions) and introduces no
theorems or proofs.

Minor repairable discrepancies in the source preprint are documented with verified counterexamples
and adjusted formulations in `## Formalization Notes`.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2209_04932/Defs.lean` | Additive characters, finite `PMF` algebra/density, restricted & distributional biases, polynomial rank (`polyRankDeg`, `polyRank`, `polyRankDegOn`, `polyRankOn`, `polyRankOnRaw`), weighted box norms |
| `Papers/arxiv_2209_04932/LinearBilinear.lean` | Root-of-unity expectation bounds, linear-form equidistribution, and bilinear-form equidistribution (§2.1–§2.2) |
| `Papers/arxiv_2209_04932/Decoupling.lean` | One-coordinate box-norm decoupling, discrete Fourier reduction to linear combinations, and $d$-coordinate function decoupling (§2.3, §3.3) |
| `Papers/arxiv_2209_04932/QuadraticForm.lean` | Quadratic/linear/constant homogeneous parts, polarization, `diagQuad`, and $\mathrm{erk}(q) \le \mathrm{erk}(b)$ (§2.3) |
| `Papers/arxiv_2209_04932/QuadraticDecoupling.lean` | Disjoint bipartition rank bound ($\ge \mathrm{erk}(q)/3$) and box-norm quadratic bias decay (§2.3) |
| `Papers/arxiv_2209_04932/Quadratic.lean` | Restricted-alphabet equidistribution for quadratic polynomials with $|S| \ge 2$ (§2.3) |
| `Papers/arxiv_2209_04932/SumsetDensity.lean` | Max-convolution on integer boxes, $\{0,1\}$-convolution splitting, Fourier mixing, and dense sumsets on $\mathbb{F}_p$ (§3.1) |
| `Papers/arxiv_2209_04932/MultilinearEquidistribution.lean` | Distributional and restricted-alphabet equidistribution of $d$-linear forms (§3.2 & Proposition 1.8) |
| `Papers/arxiv_2209_04932/SubsetReduction.lean` | Restricted-alphabet exponent reduction and $|S|=2$ degree-drop lemma (§3.3 & Lemma 5.3) |
| `Papers/arxiv_2209_04932/PolyDecoupling.lean` | Partition restriction $P_{\{X_1,\dots,X_d\}}$ and polynomial decoupling inequalities (§3.3 & §5) |
| `Papers/arxiv_2209_04932/MultilinearSizeTwo.lean` | Square-free part, symmetric multilinear representation, and $|S|=2$ polynomial equidistribution (§3.3) |
| `Papers/arxiv_2209_04932/MultiAlphabetMixing.lean` | Multi-dimensional $\{0,1\}^k$ splitting, Fourier mixing, affine avoidance, multi-alphabet linear forms, and single-variable polynomials (§4) |
| `Papers/arxiv_2209_04932/MultiAlphabet.lean` | Inverse-rank bilinear averaging, multi-alphabet projection-rank bounds, and multi-alphabet multilinear equidistribution (§4) |
| `Papers/arxiv_2209_04932/PolyParts.lean` | Exponent profiles, profile parts $P_s$, underlying symmetric tensor/multilinear form $m_s$, and $\mathrm{erk}\,P_s \le \mathrm{epr}\,m_s$ (§5) |
| `Papers/arxiv_2209_04932/MainTheorem.lean` | Power-difference multi-alphabet independence, Case 2 decoupled contradiction, Theorem 1.4 (`main_theorem`), witness (`main_theorem_witness`), and deduction of Green–Tao Theorem 1.1 (`green_tao_equidistribution`, `green_tao_poly_sum_mul`) (§5 & §1) |
| `Papers/arxiv_2209_04932/Surjectivity.lean` | Surjectivity of high-tensor-rank multilinear forms on $S_1^{X_1} \times \dots \times S_d^{X_d}$ with $|S_i| \ge 2$ (§6) |
| `Papers/arxiv_2209_04932/Errata.lean` | Verified standard-Lean-axioms counterexamples for restricted rank definitions and linear/root-of-unity bounds |
| `Papers/arxiv_2209_04932/ErrataPolynomial.lean` | Verified standard-Lean-axioms counterexamples for $|S|=2$ subadditivity and $d < p$ necessity |

Supporting reusable tensor-rank modules in `PaperLib/Combinatorics/Additive/`:
- `TensorPartitionRank.lean`: order-$d$ slice rank, partition rank, tensor rank, essential partition rank, and disjoint partition rank.
- `TensorAnalyticRank.lean`: additive-character tensor bias and base-$|F|$ analytic rank.
- `AnalyticPartitionRank.lean`: Janzer–Milićević analytic-vs-partition rank theorem (proved under standard Lean axioms via `TensorBiasExtension.lean` and `TensorSubspaceCover.lean`) and order-$2$/$3$ witnesses.
- `HighRankSubtensors.lean`: Karam's disjoint-partition-rank and slice-to-tensor-rank pillars and sharpness witnesses.

## TeX-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Theorem 1.1 (Green–Tao equidistribution, lines 91, 99) | `Papers.arxiv_2209_04932.green_tao_equidistribution`, `Papers.arxiv_2209_04932.green_tao_poly_sum_mul` |
| Definition 1.2 (Bias of a function, lines 116–120) | `Papers.arxiv_2209_04932.charOf`, `Papers.arxiv_2209_04932.biasCharSet`, `Papers.arxiv_2209_04932.biasSet`, `Papers.arxiv_2209_04932.biasPMF`, `Papers.arxiv_2209_04932.biasMultilinearSet`, `Papers.arxiv_2209_04932.biasMultilinearPMF` |
| Definition 1.3 (Rank of a polynomial, lines 124–137) | `Papers.arxiv_2209_04932.HasPolyRankDegLe`, `Papers.arxiv_2209_04932.polyRankDeg`, `Papers.arxiv_2209_04932.polyRank`, `Papers.arxiv_2209_04932.polyRankDegOn`, `Papers.arxiv_2209_04932.polyRankOn`, `Papers.arxiv_2209_04932.polyRankOnRaw` |
| Theorem 1.4 (Main theorem, line 152) | `Papers.arxiv_2209_04932.main_theorem`, `Papers.arxiv_2209_04932.main_theorem_not_const`, `Papers.arxiv_2209_04932.main_theorem_witness` |
| Definition 1.5 (Analytic rank, lines 164–167) | `TensorRank.piTensorBias`, `TensorRank.piAnalyticRank` |
| Definition 1.6 (Partition rank, lines 175–178) | `PaperLib.Function.IsPartitionRankOne`, `PaperLib.Function.partitionRank` |
| Theorem 1.7 (Bounded analytic rank implies bounded partition rank, line 182) | `TensorRank.janzer_milicevic_partitionRank_le_of_analyticRank`, `TensorRank.partitionRank_le_janzerMilicevicBound` |
| Proposition 1.8 (Bounded analytic rank implies bounded partition rank for restricted alphabets, lines 194–195) | `Papers.arxiv_2209_04932.restrictedAnalyticPartitionBound`, `Papers.arxiv_2209_04932.partitionRank_le_of_biasMultilinearSet_ge` |
| Definition 1.9 (Essential and disjoint partition rank, lines 215–220) | `TensorRank.IsDiagSupported`, `TensorRank.essentialPartitionRank`, `TensorRank.disjointPartitionRank` |
| Theorem 1.10 (Disjoint rank minors theorem, line 224) | `TensorRank.karam_disjointPartitionRank_of_essentialPartitionRank`, `Papers.arxiv_2209_04932.disjoint_rank_minors_theorem` |
| Lemma 2.1 (Average of roots of unity, lines 238–240) | `Papers.arxiv_2209_04932.norm_expect_charOf_le_exp`, `Papers.arxiv_2209_04932.norm_expect_charOf_le_sqrt`, `Papers.arxiv_2209_04932.norm_expect_charOf_le_one_sub_half`, `Papers.arxiv_2209_04932.norm_expect_charOf_le_of_two` |
| Proposition 2.2 (Equidistribution of high-support linear forms, line 264) | `Papers.arxiv_2209_04932.linearFormRank`, `Papers.arxiv_2209_04932.norm_biasPMF_linearForm_le_exp`, `Papers.arxiv_2209_04932.norm_biasPMF_linearForm_le`, `Papers.arxiv_2209_04932.norm_biasPMF_linearForm_le_of_two` |
| Proposition 2.3 (Equidistribution of high-rank bilinear forms, lines 278–280) | `Papers.arxiv_2209_04932.bilinRank`, `Papers.arxiv_2209_04932.norm_biasBilin_le`, `Papers.arxiv_2209_04932.norm_biasMultilinearPMF_two_le` |
| Corollary 2.4 (Flipped bilinear case, lines 300–301) | `Papers.arxiv_2209_04932.bilinRankBound`, `Papers.arxiv_2209_04932.bilinRank_le_of_bias_ge`, `Papers.arxiv_2209_04932.multilinearRankTwo_le_of_bias_ge` |
| Definition 2.5 (Weighted box norm, lines 317–319) | `Papers.arxiv_2209_04932.boxNormFourth`, `Papers.arxiv_2209_04932.boxNorm` |
| Lemma 2.6 (Decoupling for one coordinate, lines 323–324) | `Papers.arxiv_2209_04932.norm_expect_pow_four_le_boxNormFourth`, `Papers.arxiv_2209_04932.norm_expect_le_boxNorm` |
| Proposition 2.7 (Disjoint rank for matrices, line 340) | `TensorRank.essentialPartitionRank_two_le_three_mul_disjointPartitionRank`, `Papers.arxiv_2209_04932.exists_bipartition_bilinRank_ge` |
| Definition 2.8 (Essential rank of a quadratic form, line 348) | `Papers.arxiv_2209_04932.diagQuad`, `Papers.arxiv_2209_04932.quadEssentialRank`, `Papers.arxiv_2209_04932.bilinEssentialRank` |
| Lemma 2.9 (Essential rank of a quadratic form vs. associated bilinear form, line 350) | `Papers.arxiv_2209_04932.quadEssentialRank_le_bilinEssentialRank` |
| Lemma 2.10 (Reduction to one function, lines 360–365) | `Papers.arxiv_2209_04932.norm_biasPMF_add_comp_le`, `Papers.arxiv_2209_04932.exists_linearComb_biasPMF_ge`, `Papers.arxiv_2209_04932.exists_linearComb_biasSet_ge` |
| Proposition 2.11 (Quadratic equidistribution, lines 382–386) | `Papers.arxiv_2209_04932.norm_biasSet_quad_le`, `Papers.arxiv_2209_04932.polyRankDeg_two_le_of_biasSet_ge`, `Papers.arxiv_2209_04932.polyRankOn_quad_le_of_biasSet_ge` |
| Proposition 3.1 (Density of sums of two sets, line 459) | `Papers.arxiv_2209_04932.maxConv_expect_ge_mul`, `Papers.arxiv_2209_04932.sumset_density_box_ge_mul`, `Papers.arxiv_2209_04932.uniform_density_iterSumset_bits_ge` |
| Lemma 3.2 (Writing a distribution as a convolution with $\{0,1\}$ on $\mathbb{F}_p$, line 496) | `Papers.arxiv_2209_04932.exists_pmfAdd_zeroOne_eq` |
| Lemma 3.3 (Mixing of distributions in $\mathbb{F}_p$, lines 507–509) | `Papers.arxiv_2209_04932.norm_pmfNsmul_sub_inv_le` |
| Proposition 3.4 (Dense sumsets for distributions on $\mathbb{F}_p$, line 521) | `Papers.arxiv_2209_04932.dense_sumset_of_pmfPow` |
| Proposition 3.5 (Equidistribution of multilinear forms for distributions, line 539) | `Papers.arxiv_2209_04932.multilinearBound`, `Papers.arxiv_2209_04932.partitionRank_le_multilinearBound_of_bias_ge` |
| Proposition 3.6 (Decoupling for an arbitrary function, lines 568–570) | `Papers.arxiv_2209_04932.signCount`, `Papers.arxiv_2209_04932.norm_expect_charOf_pow_le_decouple` |
| Proposition 3.7 (Decoupling inequality for polynomials, line 577) | `Papers.arxiv_2209_04932.polyRestrictPartition`, `Papers.arxiv_2209_04932.norm_biasPMF_eval_pow_le_pmfSub`, `Papers.arxiv_2209_04932.norm_biasSet_eval_pow_le_decouple` |
| Lemma 3.8 (Remainder with rank at most 1 for sets of size 2, line 600) | `Papers.arxiv_2209_04932.exists_agreesOn_totalDegree_le_pred_of_card_two`, `Papers.arxiv_2209_04932.polyRankDegOn_le_one_of_card_two` |
| Lemma 3.9 (Unique symmetric multilinear form, line 609) | `Papers.arxiv_2209_04932.symmMultilinearOfSquareFree`, `Papers.arxiv_2209_04932.exists_unique_symm_multilinear_of_squareFreeHomog` |
| Lemma 3.10 (Essential rank of the polynomial vs. symmetric multilinear form, line 627) | `Papers.arxiv_2209_04932.polyEssentialRank_le_essentialPartitionRank` |
| Proposition 3.11 (Main theorem for alphabets of size 2, line 639) | `Papers.arxiv_2209_04932.sizeTwoPolyRankBound`, `Papers.arxiv_2209_04932.polyRankOn_le_of_biasSet_ge_card_two` |
| Lemma 4.1 (Writing a distribution as a convolution with $\{0,1\}^k$, line 678) | `Papers.arxiv_2209_04932.exists_pmfAdd_zeroOne_pi_eq` |
| Lemma 4.2 (Mixing of distributions on $\mathbb{F}_p^k$, lines 695–697) | `Papers.arxiv_2209_04932.norm_pmfNsmul_sub_inv_pi_le` |
| Proposition 4.3 (Dense sumsets for distributions on $\mathbb{F}_p^k$, line 713) | `Papers.arxiv_2209_04932.dense_sumset_of_pmfPow_pi`, `Papers.arxiv_2209_04932.affine_avoidance_of_pi_nonspan` |
| Proposition 4.4 (Equidistribution of multi-alphabet linear forms, lines 732–734) | `Papers.arxiv_2209_04932.norm_biasUniform_multiAlphabet_linearForm_le`, `Papers.arxiv_2209_04932.norm_biasUniform_multiAlphabet_linearForm_le_allPrimes` |
| Remark (Low bias for polynomials without products of two variables, lines 748–750) | `Papers.arxiv_2209_04932.norm_biasSet_singleVar_sum_le`, `Papers.arxiv_2209_04932.norm_biasSet_singleVar_polyRank_le` |
| Proposition 4.5 (Multi-alphabet projections with high rank, lines 754–758) | `Papers.arxiv_2209_04932.multiAlphabet_projection_rank_bound` |
| Proposition 4.6 (Equidistribution of multi-alphabet multilinear forms, lines 787–792) | `Papers.arxiv_2209_04932.multiAlphabetBound`, `Papers.arxiv_2209_04932.norm_biasUniform_multiAlphabet_le`, `Papers.arxiv_2209_04932.norm_biasUniform_multiAlphabet_le_of_partitionRank` |
| Definition 5.1 (Essential rank of a profile part, lines 805–806) | `Papers.arxiv_2209_04932.IsDiagProfilePoly`, `Papers.arxiv_2209_04932.partEssentialRank` |
| Lemma 5.2 (Essential rank at most essential partition rank, line 819) | `Papers.arxiv_2209_04932.partEssentialRank_le_essentialPartitionRank`, `Papers.arxiv_2209_04932.exists_diag_and_factors_of_essentialPartitionRank_le` |
| Lemma 5.3 (Replacing by a polynomial with monomials involving few pairwise distinct variables, line 838) | `Papers.arxiv_2209_04932.exists_agreesOn_degree_and_vars_le` |
| Definition 6.1 (Tensor rank, lines 938–940) | `TensorRank.IsTensorRankOne`, `TensorRank.tensorRank` |
| Proposition 6.2 (Equivalence of tensor and partition rank, line 944) | `TensorRank.karam_tensorRank_le_of_slice_partitionRank`, `Papers.arxiv_2209_04932.tensorRank_le_of_slice_partitionRank` |
| Proposition 6.3 (Surjectivity of a multilinear form with high tensor rank, line 949) | `Papers.arxiv_2209_04932.surjectivityRankThreshold`, `Papers.arxiv_2209_04932.surjectivity_of_tensorRank_ge` |

## Implementation & Proof Notes

- **Section 5 induction structure (`MainTheorem.lean`, `PolyParts.lean`)**: In Section 5
  (`main.tex:846–933`), we branch directly on the essential partition rank
  `TensorRank.essentialPartitionRank (profileTensor s P₁)` of each exponent-profile part ($2 \le D \le d$).
  In Case 1, `exists_diag_and_factors_of_essentialPartitionRank_le` decomposes $P_s = V_s + \sum_i Q_{s,i} R_{s,i}$
  with $V_s, Q_{s,i}, R_{s,i}$ directly involving at most $D - 1$ distinct variables per monomial.
  In Case 2, `tupleTensor X P ι` indexes decoupled multilinear forms directly by ordered exponent
  tuples $\iota \in [k]^D$ with $k = \min(d - 1, |S| - 1)$ after exponent reduction via Lemma 5.3,
  guaranteeing linear independence of `powerDiffAlphabet` on $S \times S$ even when $|S| \le d - 1$.
- **Proposition 6.2 slice-order wording (`Surjectivity.lean`)**: `main.tex:944` writes "order
  $(d - |I|)$ partition rank at most $l$" for the slice $T_y : \prod_{i \in I} [n_i] \to \mathbb{F}$
  determined by $y \in \prod_{i \notin I} [n_i]$; this slice has order $|I|$ ($2 \le |I| \le d - 1$),
  matching `TensorRank.subTensorSlice T I y`.
