# Formalization of *Proof of two conjectures on Askey-Wilson polynomials* (`arXiv:2202.02637`)

- **Authors:** K. Castillo, D. Mbouna
- **Title:** *Proof of two conjectures on Askey-Wilson polynomials*
- **Source:** `arXiv:2202.02637` (v1, `main.tex`, published in
  *Proceedings of the American Mathematical Society*, 2023, DOI `10.1090/proc/16250`, CC0 1.0)
- **Root module:** `Papers.arxiv_2202_02637` (`Papers/arxiv_2202_02637.lean`)

## Scope and Mathematical Summary

This formalization verifies all main results of Castillo and Mbouna (`arXiv:2202.02637`) over an
arbitrary field `K` of characteristic zero with parameter `r : K` satisfying `r ≠ 0` and
`(r ^ 2) ^ m ≠ 1` for all `m ≥ 1` (`q = r ^ 2` not a root of unity):

- **Theorem 1.1** (Ismail's Theorem 20.1.3): characterization of Askey–Wilson polynomial
  families via the second-order Askey–Wilson divided-difference equation
  `f * D_q^2 y + g * S_q (D_q y) + h * y = λ_n * y`, with explicit formulas for `f, g, h, λ_n`
  in terms of elementary symmetric polynomials `σ₁, σ₂, σ₃, σ₄` (`theorem_T_ismail_characterization`,
  `theorem_T_ismail_family`, `theorem_T_coefficients_ofRoots`).
- **Conjecture 1.1** (Ismail Conjecture 24.7.10) and **Conjecture 1.2**
  (Ismail Conjecture 24.7.11): if `(p_n)` and `(D_q^k p_{n+k})` (`k ≥ 1`) are orthogonal
  polynomial sequences, then `(p_n)` is an Askey–Wilson polynomial family (or a special/limiting
  case thereof) (`conjecture_C1_castillo_mbouna`, `conjecture_C2_castillo_mbouna`).
- **Theorem 1.2** (and its strengthened form across all derivative orders `j ≥ 0`):
  under the same hypotheses, `(D_q^{k-1} p_{n+k-1})` — and indeed every shifted derivative
  sequence `(D_q^j p_{n+j})_{n ≥ 0}` — is an Askey–Wilson polynomial family
  (`theorem_L_castillo_mbouna`, `theorem_L_all_shifts`).
- **Structure relation (3)**: the forward implication from the polynomial structure
  relation `π * D_q^k p_{n+k} = ∑_{j=0}^{2k} c_{n,j} p_{n+j}` (`c_{n,0} ≠ 0`) to orthogonality of
  `(D_q^k p_{n+k})` and the Askey–Wilson property of `(p_n)` and `(D_q^{k-1} p_{n+k-1})`, including
  the `k = 2, m = 2` Kenfack Nangho–Jordaan case (`isOrthogonalFamily_awDeriv_of_structureRelation`,
  `structureRelation_implies_isAskeyWilsonFamily`, `structureRelation_k2_m2_KJ19`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.Operator` | Askey–Wilson operators `awDeriv` ($\mathcal{D}_q$), `awAvg` ($\mathcal{S}_q$), grid `awCoord`, product/Leibniz rules, degree/leading-coefficient formulas |
| `PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.Polynomial` | Askey–Wilson quintic parameters `AWQuintic`, basis `awBasis`, polynomials `awPoly` / `monicAWPoly`, second-order operator `awDiffOp`, parameter shift `AWQuintic.shift`, intertwining identities |
| `PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.Characterization` | Cubic Askey–Wilson relation, unique monic eigenpolynomials `awEigenPoly`, and explicit three-term recurrence `(awRecB, awRecC)` |
| `PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.IsmailTheorem` | `IsAskeyWilsonFamily`, shift invariance, algebraic-closure classification, Ismail's second-order characterization, and subfamily/sharpness witnesses |
| `Papers.arxiv_2202_02637.EliminationIdentities` | Exact polynomial identities for Section 2 elimination |
| `Papers.arxiv_2202_02637.Elimination` | Section 2 elimination (`exists_secondOrder_eq_of_threeTerm`) and coupled-recurrence coprimeness (`isCoprime_awDeriv_awAvg_monicAWDerivSeq`) |
| `Papers.arxiv_2202_02637.Main` | Theorem 1.1, backward rigidity & resonance elimination (`awFamily_of_threeTerm_pair`), Conjectures 1.1–1.2, Theorem 1.2, and structure relation (3) |
| `Papers.arxiv_2202_02637.Witnesses` | Algebraic Favard construction, positive-definite witnesses over `ℚ` (continuous `q`-Hermite and 4-parameter Askey–Wilson), and counterexamples for the source notes |
| `Papers.arxiv_2202_02637` | Root re-export module |

## Formalization Notes

1. **Single-OPS vanishing step in the proof of Theorem 1.2 (`main.tex:217–221`, `arXiv:2202.02637`):**
   To rule out a common zero of $\mathcal{D}_q P_n^{[k]}$ and $\mathcal{S}_q P_n^{[k]}$, the proof
   notes that if both vanish at $x(s_1)$, then $P_n^{[k]}(x(s_1 + 1/2)) = P_n^{[k]}(x(s_1 - 1/2)) = 0$,
   and infers a contradiction from orthogonality of $(P_n^{[k]})$ alone. However, a single
   positive-definite orthogonal polynomial sequence can have a polynomial vanishing simultaneously at
   $x(s_1 + 1/2)$ and $x(s_1 - 1/2)$, so $\mathcal{D}_q P_n$ and $\mathcal{S}_q P_n$ need not be
   coprime from the single-OPS hypothesis alone. A formal counterexample over `ℚ` at $r = 1/2$ is
   given by `Papers.arxiv_2202_02637.coprimeness_single_ops_counterexample`
   (`Papers/arxiv_2202_02637/Witnesses.lean`), using the positive-definite monic OPS
   `P = monicThreeTerm singleOpsCounterexampleB singleOpsCounterexampleC` with
   $P_2(x) = (x - \mathrm{awCoord}(1/2))(x - \mathrm{awCoord}(1/8))$. The proof's conclusion still
   holds unconditionally under the full hypotheses of Theorem 1.2: in
   `Papers.arxiv_2202_02637.isCoprime_awDeriv_awAvg_monicAWDerivSeq`
   (`Papers/arxiv_2202_02637/Elimination.lean`), coprimeness of $\mathcal{D}_q P_{n-1}^{[k]}$ and
   $\mathcal{S}_q P_{n-1}^{[k]}$ for $n \ge 3$ is proved directly from the coupled three-term
   recurrences for $(P_n)$ and $(P_n^{[k]})$ without using the standalone single-OPS claim.
2. **Converse of structure relation (3) for odd $k$ (`main.tex:150–154`, `arXiv:2202.02637`):**
   The discussion following Theorem 1.2 states that $(p_n)_{n\ge 0}$ is an orthogonal
   polynomial sequence satisfying
   $\pi(x)\,\mathcal{D}_q^k p_n(x) = \sum_{j=-m}^m c_{n,j}\,p_{n+j}(x)$ ($c_{n,-m} \ne 0$)
   *"if and only if"* $(p_n)$ and $(\mathcal{D}_q^k p_{n+k})$ are orthogonal polynomial sequences.
   The forward direction (with $m = k$) holds as stated and is formalized in
   `isOrthogonalFamily_awDeriv_of_structureRelation`,
   `structureRelation_implies_isAskeyWilsonFamily`, and `structureRelation_k2_m2_KJ19`
   (`Papers/arxiv_2202_02637/Main.lean`), using the equivalent shifted non-negative indexing
   $\pi(x)\,\mathcal{D}_q^k p_{n+k}(x) = \sum_{j=0}^{2k} c_{n,j}\,p_{n+j}(x)$ ($c_{n,0} \ne 0$).
   However, the converse fails for odd $k$ (such as $k = 1, m = 1$): the lowering operator between
   $(p_n)$ and $(\mathcal{D}_q p_{n+1})$ involves $\mathcal{S}_q$ as well as polynomial
   multiplication for non-symmetric families. A formal counterexample over `ℚ` at $r = 1/2$ is
   given by `Papers.arxiv_2202_02637.structureRelation_converse_odd_counterexample`
   (`Papers/arxiv_2202_02637/Witnesses.lean`) for the continuous big $q$-Hermite family
   `AWQuintic.ofRoots 1 (-1) 0 0 0`, where both $(P_n)$ and $(\mathcal{D}_q P_{n+1})$ are
   positive-definite OPS while the $3 \times 3$ linear system for $\pi$ forces $\pi = 0$.
3. **Indexing and scope notes (`main.tex:115, 120, 147`):**
   In Conjecture 1.1 (`main.tex:115`), $(\mathcal{D}_q p_n)_{n \ge 0}$ is printed for
   $(\mathcal{D}_q p_{n+1})_{n \ge 0}$ (cf. the $k = 1$ case of Conjecture 1.2 and the source comment
   at `main.tex:116`), formalized with `awDeriv r (p (n + 1))`. The formalization covers the
   non-limiting $\mathcal{D}_q$ (`q = r^2` not a root of unity) case proved in Section 2
   (`main.tex:155–257`), with `IsAskeyWilsonFamily` encompassing the full homogeneous five-parameter
   quintic `AWQuintic` including special and $q^{-1}$-limiting subfamilies.
4. **Section 2 $\widetilde{D}_n(x)$ coefficient and cleared-denominator elimination (`main.tex:206, 227, 240`):**
   Line `206` of `main.tex` prints the linear $x$-coefficient of $\gamma_{n+2}\widetilde{D}_n(x)$ as
   $\delta_k \gamma_n / \gamma_{n+1}$, whereas the exact coefficient produced by (6)–(7)
   is $\delta_n \gamma_k / \gamma_{n+1}$ (formalized in `elimDTilde`); likewise (12) and
   (13) (`elim_eq_six`, `elim_eq_seven`) are formulated polynomially without assuming
   $F_n \ne 0$ or dividing by $D_n(x)$ upfront.
5. **Explicit regularity hypotheses in Theorem 1.1 (`main.tex:133–143`):**
   In `theorem_T_ismail_characterization` and `theorem_T_ismail_family`
   (`Papers/arxiv_2202_02637/Main.lean`), the formalization makes explicit the standard implicit
   non-degeneracy hypothesis (`f ≠ 0 ∨ g ≠ 0`) and distinct-eigenvalue hypothesis
   (`Function.Injective lam`) required for Ismail's Theorem 20.1.3 (without which trivial
   coefficients `f = g = h = 0, λ_n = 0` or resonant eigenvalues admit non-Askey–Wilson polynomial
   solutions). It also allows a constant zero-order term `h = C h₀`, generalizing `h = 0` by a
   uniform eigenvalue shift, and verifies the exact $\sigma_1, \dots, \sigma_4$ formulas in
   `theorem_T_coefficients_ofRoots`.

## Source & Attribution

- **Source paper:** K. Castillo and D. Mbouna, *Proof of two conjectures on Askey-Wilson
  polynomials*, `arXiv:2202.02637` (v1, https://arxiv.org/abs/2202.02637; note that `main.tex`
  uses `\date{\today}`), published in *Proceedings of the American Mathematical Society* (2023),
  DOI https://doi.org/10.1090/proc/16250.
- **Source license:** CC0 1.0 Universal (`https://creativecommons.org/publicdomain/zero/1.0/`,
  legal code `https://creativecommons.org/publicdomain/zero/1.0/legalcode`).
- **Formalization license:** Apache-2.0 (applies to the Lean 4 formalization code in this
  repository).
- **Adaptation notice:** This Lean 4 formalization is an independent machine-checked adaptation
  of the mathematical results and proofs in `main.tex` (with the
  source-text notes documented under `## Formalization Notes`), provided as-is without warranties
  (CC0 1.0 Section 4(b)) and without endorsement by the original authors.
