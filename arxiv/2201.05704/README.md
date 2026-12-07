# Formalization of "Erdős' minimum overlap problem" (`arXiv:2201.05704v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records statement discrepancies found while formalizing Ethan Patrick White,
*"Erdős' minimum overlap problem"* (`arXiv:2201.05704v1`, compiled body of
`minimum_overlap_7.tex` through `\end{document}` at line 1238). Each item below is accompanied
by a compiling standard-Lean-axioms counterexample and a repaired formalization in
`Papers.arxiv_2201_05704`.

### 1. Discrete middle-interval upper bound for odd $n$ (`minimum_overlap_7.tex:82`)

- **Compiled statement (`arXiv:2201.05704v1`, Section 1, line 82)**: Taking $A = [n/2, 3n/2]$ is
  stated to give $M(n) \le n/2$.
- **Note**: For odd $n$, $[n/2, 3n/2]$ is not a subset of $n$ integers without integer
  rounding, and for $n = 1$ every balanced partition of $\{1, 2\}$ satisfies $M(1) = 1 > 1/2$. The
  middle-interval construction $\{ \lfloor n/2 \rfloor + 1, \dots, \lfloor n/2 \rfloor + n \}$
  gives the exact integer bound $M(n) \le \lfloor (n + 1) / 2 \rfloor$ for all $n \in \mathbb{N}$,
  matching $M(n) \le n / 2$ when $n$ is even.
- **Counterexample and formalization**:
  - `Papers.arxiv_2201_05704.erdosMinOverlap_one` and
    `Papers.arxiv_2201_05704.not_erdos_min_overlap_le_half_one` ($M(1) = 1 > 1/2$).
  - `Papers.arxiv_2201_05704.erdos_min_overlap_le_half_nat`,
    `Papers.arxiv_2201_05704.erdos_min_overlap_le_half`, and
    `Papers.arxiv_2201_05704.erdos_min_overlap_le_half_of_even` in
    `Papers/arxiv_2201_05704/Discrete.lean`.

### 2. Second-moment interval bounds when $h_1 < 0$ (Lemma 7, `minimum_overlap_7.tex:297-301`)

- **Compiled statement (`arXiv:2201.05704v1`, Section 3.2, Lemma 7, lines 297–301)**: For any
  $h_1 \le h_2$ with $h_1 \le E(M) \le h_2$, the printed statement asserts
  $2/3 + h_1^2 / 2 \le L^3 \sum_{j=1}^N j^2 (w_j + v_j)$ and
  $L^3 \sum_{j=1}^N (j - 1)^2 (w_j + v_j) \le 2/3 + h_2^2 / 2$.
- **Note**: The proof squares $h_1 \le E(M) \le h_2$, which preserves order only when
  $0 \le h_1$ (the regime used in Section 5). When $h_1 < 0$, both printed inequalities can fail:
  for $f \equiv 1/2$ (`constHalfDensity`), $E(M) = 0 \in [-1, 0]$ satisfies $h_1 = -1, h_2 = 0$,
  yet at $N = 20$ the left-hand sum is at most $16/15 < 7/6 = 2/3 + (-1)^2/2$ (and at $N = 1$,
  $h_1 = -4, h_2 = 0$, $4 < 26/3$); conversely, for `reflectDensity leftHalfIndicator` ($E(M) = -1$)
  on $[-1, 0]$ at $N = 4$, the right-hand sum is at least $3/4 > 2/3 = 2/3 + 0^2/2$. (Lines
  311 and 313 in the printed proof also contain minor typographical slips: $M(x) - M(-x)$ inside
  the $x^2$ integrand instead of $M(x) + M(-x)$, and reversed $\le$ signs in the summary display.)
- **Counterexample and formalization**:
  - `Papers.arxiv_2201_05704.not_literal_momboundslem_lower`,
    `Papers.arxiv_2201_05704.not_literal_momboundslem_lower_unit_box`, and
    `Papers.arxiv_2201_05704.not_literal_momboundslem_upper` refute the printed inequalities when
    $h_1 < 0$.
  - `Papers.arxiv_2201_05704.second_moment_interval_bounds_of_nonneg` proves the printed bounds
    under $0 \le h_1$, and `Papers.arxiv_2201_05704.second_moment_interval_bounds_general`
    proves the sharp bounds valid for all $h_1 \le E(M) \le h_2$ in
    `Papers/arxiv_2201_05704/Intervals.lean`.

### 3. Full convex program constraints & Proposition 9 (`minimum_overlap_7.tex:416-451`)

- **Compiled statement (`arXiv:2201.05704v1`, Section 5, lines 401–451)**:
  1. Equations (5.6)–(5.7) (lines 416–417) print the right-hand side
     $-(8 / (m \pi)) \sin(m \pi / 2) b_m$.
  2. Equations (5.8)–(5.9) (lines 418–419) print $m$ in place of $2m - 1$
     inside the right-hand bounds for $|\epsilon_{2m-1}|$ and $|\delta_{2m-1}|$.
  3. Proposition 9 (lines 434–441) quantifies over arbitrary positive integers $N, T, R$ without
     assuming $R \le T$.
- **Note**:
  1. By Eq. (3.6) of Lemma 3, $B_m = -(4 / (m \pi)) \sin(m \pi / 2) b_m$ (factor $4$, not $8$).
  2. In Lemma 4, the tail bounds hold for the odd mode index $2m - 1$ provided $1 \le 2m - 1 < 2T$,
     i.e., $1 \le m \le R \le T$. When $R > T$, $4 - (2m - 1)^2 / T^2$ or $4 - m^2 / T^2$ can be
     negative, making the constraint set empty even at $m = 3, T = 1$.
  3. Even when $1 \le R \le T$, the literal factor $8 / (m \pi)$ makes the natural admissible
     assignment fail Eq. (5.7) for `leftHalfIndicator` at $(N, T, R) = (4, 1, 1), m = 1$.
  (Minor display typos also appear in Section 3.1 lines 138, 193, 217 and Section 5 line 466:
  $\hat{g}(k)$ writes $f(x)$, line 193 prints $\sin(k\pi/2)$ for $\sin(m\pi/2)$, line 217 prints
  $f(-k)$ for $\hat{f}(-k)$, and line 466 omits $M(x)$ in $\int_{-2}^2 \cos(\pi x) M(x)\,dx$.)
- **Counterexample and formalization**:
  - `Papers.arxiv_2201_05704.not_literal_convexprop_of_T_lt_R` and
    `Papers.arxiv_2201_05704.not_literal_convexprop_witness_of_R_le_T` refute the literal
    feasibility claim in both regimes (`T < R` yields an empty feasible set; `1 ≤ R ≤ T` makes
    the canonical admissible assignment fail Eq. (5.7)) in
    `Papers/arxiv_2201_05704/ConvexProgram.lean`.
  - `Papers.arxiv_2201_05704.IsFullConvexFeasible` and
    `Papers.arxiv_2201_05704.isFullConvexFeasible_of_admissible` /
    `Papers.arxiv_2201_05704.fullConvexOpt_le_overlapSupNorm` establish the amended Proposition 9
    under $0 < N$ and $1 \le R \le T$.

### 4. Appendix I SOCP tables (Tables 4–5, `minimum_overlap_7.tex:788-895`)

- **Compiled statement (`arXiv:2201.05704v1`, Appendix I, Tables 4–5, lines 788–895)**:
  - Table 4: `a_m^*` omits the constant term $1 / (2 m^2)$ (absorbed instead
    into `b_coscone[m, 1]` and `d_coscone[m]`), indexes $\epsilon_m, \delta_m$ instead of
    $\epsilon_{(m+1)/2}, \delta_{(m+1)/2}$ for odd $m$, and misprints `Fsin_LB` as `Fsin_UB`.
  - Table 5:
    - `A_coscone[m, 1] X` and `c^T_coscone[m] X` replace $(1/4)\mathrm{Fcos}_{\mathrm{LB}}[m]$
      by $\mathrm{Fcos}_{\mathrm{LB}}[m]/2$, while `b_coscone[m, 1]` and `d_coscone[m]` double
      the $2 \sin^2(\pi m / 2) / (m \pi)^2$ shift to twice its consistent value
      $\sin^2(\pi m / 2) / (m \pi)^2$.
    - `c^T_mean X` writes $X_{j-1}$ instead of $X_{N+j}$.
    - `c^T_{sin-lower}` and `c^T_{sin-upper}` retain $8 / (m \pi)$ and both print `Fsin_LB`
      on the second term.
    - `d_ep` and `d_del` write $m$ instead of $2m - 1$ (and mislabel the variable name column as
      `d_ckbnd`/`d_dkbnd`, just as `d_c1bnd`/`d_d1bnd` do in lines 878 and 882).
    - `c_cosup^T X` (`minimum_overlap_7.tex:892`) is printed as `Fcos_UB[2]` (without the factor
      $N$), while `d_cosup` (`minimum_overlap_7.tex:894`) is printed as
      $(N / 2)(p_2^2 + \max\{q_1^2, q_2^2\})$ instead of $(1 / 2)(p_2^2 + \max\{q_1^2, q_2^2\})$.
- **Note**: Literal Table 5 `coscone` is strictly weaker at $m = 2$ than Eq. (5.5)
  already on box-, unit-mass-, moment-, and Parseval-feasible points (e.g., at $N = 4, T = 1,
  R = 1$), and pairing unscaled `c_cosup` with `d_cosup = (N/2)(p_2^2 + \max\{q_1^2, q_2^2\})`
  makes the SOCP fail to encode Eq. (5.13) whenever $N$ is large enough that
  `lipschitzCosUpper N j 2 < 0` on a unit-mass allocation (e.g., at $N = 8, T = 1, R = 1$).
  Scaling `d_cosup` to $(1/2)(p_2^2 + \max\{q_1^2, q_2^2\})$ gives the unscaled primal/dual
  formulation (`DualSOCP.lean`, `DualSOCPTable8.lean`), while scaling both `c_cosup` and `d_cosup`
  by $N$ gives the consistently $N$-scaled Table 5 formulation used in Appendix II.3
  (`IsDualSOCPFeasibleScaled` / `dualSOCPObjScaled`, equivalently `scaleCosupDual`, in
  `DualSOCPReuse.lean`).
- **Counterexample and formalization**:
  - `Papers.arxiv_2201_05704.not_literal_table5_coscone` ($N = 4$) and
    `Papers.arxiv_2201_05704.not_literal_table5_d_cosup` ($N = 8$) in
    `Papers/arxiv_2201_05704/DualSOCP.lean`.
  - `Papers.arxiv_2201_05704.isFullConvexFeasible_iff_paperSOCPPrimalFeasible` proves exact
    equivalence between the repaired Appendix I SOCP and `IsFullConvexFeasible` for all $0 < N$
    and $1 \le R \le T$.

### 5. Appendix II.1 Table 8 multiplier signs (`minimum_overlap_7.tex:1084-1123`)

- **Compiled statement (`arXiv:2201.05704v1`, Appendix II.1, Table 8, lines 1084–1123)**:
  Table 8 writes `cy_wbnd_1` in the `cy_vbnd_1` formula, `y_ckbnd_1[k]` in the second sum of
  `cy_cd`, $m=1$ in the `cy_cd` first sum, `cy_sum[i, j]` on the right-hand side of `cy_sum`,
  and defines the eliminated dual multipliers (`lines 1109, 1117–1123`) as:
  `ye_obnd = 1 - subtotal[0]`, `ye_ckbnd_2[j] = -subtotal[2N + j]`,
  `ye_dkbnd_2[j] = -subtotal[2N + T + j]`, `ye_ep_2[j] = -subtotal[2N + 2T + j]`, and
  `ye_del_2[j] = -subtotal[2N + 2T + R + j]`.
- **Note**: In the elimination identity $y_e[e] = (-\Phi_e - \mathrm{subtotal}[e]) / c_e[e]$,
  $\Phi_0 = 1$ and $c_{\mathrm{obnd}}[0] = -1$, so `ye_obnd = subtotal[0] - 1` (not
  `1 - subtotal[0]`); likewise for `ckbnd`, `dkbnd`, `ep`, and `del`, $\Phi_e = 0$ and
  $c_e[e] = -1$, so all four multipliers equal `+subtotal[...]` (not `-subtotal[...]`).
- **Counterexample and formalization**:
  - `Papers.arxiv_2201_05704.not_literal_table8_yeObnd` and
    `Papers.arxiv_2201_05704.not_literal_table8_yeCkbnd2_dkbnd2_ep2_del2` in
    `Papers/arxiv_2201_05704/DualSOCPReuse.lean` evaluate the literal expressions on the feasible
    witness `dualWitnessStrict` (`0 < N`, `isDualSOCPFeasible_dualWitnessStrict`,
    `dualWitnessStrict_elim_values`) and show every one is strictly negative while the repaired
    expressions are strictly positive.
  - `Papers.arxiv_2201_05704.dualSOCPYeObnd`, `dualSOCPYeCkbnd2`, `dualSOCPYeDkbnd2`,
    `dualSOCPYeEp2`, `dualSOCPYeDel2`, and `dualSOCPObj_le_omega_of_feasible` in
    `Papers/arxiv_2201_05704/DualSOCPTable8.lean`.

### 6. Appendix II.2 floating-point dot-product bound (`minimum_overlap_7.tex:1180`)

- **Compiled statement (`arXiv:2201.05704v1`, Appendix II.2, line 1180)**:
  $\big| S - \mathrm{fl}(S) \big| \le \frac{(n - 1)u}{1 - (n - 1)u} \sum_{k=1}^n |\mathrm{fl}(x_i y_i)|
   \le \frac{(n - 1)u(1 + u)}{1 - (n - 1)u} \sum_{k=1}^n |x_i y_i|$.
- **Note**: Both printed right-hand sides use $n - 1$ instead of $n$, omitting the initial
  multiplication rounding error $\sum_{i=1}^n |x_i y_i - \mathrm{fl}(x_i y_i)| \le u \sum_{i=1}^n |x_i y_i|$
  when comparing exact $S = \sum x_i y_i$ against $\mathrm{fl}(\sum \mathrm{fl}(x_i y_i))$. At $n = 1$ with
  $u = 2^{-53}$, $(n - 1) = 0$ makes both literal bounds $0 < u$; at $n = 2$ with
  $x = y = (1, 1)$ and $\delta = \eta = (u, u)$, the actual error is $4u + 2u^2$, strictly
  exceeding $2u(1 + u)/(1 - u)$. Adding the multiplication rounding term recovers the standard
  Higham bound $\frac{n u}{1 - n u} \sum |x_i y_i|$, which still satisfies the $< 10^{-13}$ margin
  needed in the final dual constraint verification for $n = 14000, u = 2^{-53}, |z_i| \le 0.0005$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2201_05704.not_literal_FLerr_one` and
    `Papers.arxiv_2201_05704.not_literal_FLerr_two`.
  - `Papers.arxiv_2201_05704.abs_dot_sub_flDot_two_term_higham`,
    `Papers.arxiv_2201_05704.abs_dot_sub_flDot_higham`, and
    `Papers.arxiv_2201_05704.findualcon_ieee754_abs_dot_sub_flDot_lt` in
    `Papers/arxiv_2201_05704/SOCPDuality.lean`.

### 7. Appendix II.3 Solution Reuse Lemma and ellipse inequality (Lemma 10 & Figure 2, `minimum_overlap_7.tex:1195-1231`)

- **Compiled statement (`arXiv:2201.05704v1`, Appendix II.3, Lemma 10, lines 1195–1231)**:
  1. The Lemma 10 objective-shift formula (lines 1196–1197) prints the shift
     $\frac{N}{4}(2(h_1' - h_1)\bar{y}_{\mathrm{mean}} + (h_2^2 - (h_2')^2)\bar{y}_{\mathrm{mome}} + 2(p_2^2 - (p_2')^2)\bar{y}_{\mathrm{cosup}}) + (p_1' - p_1)\bar{y}_{\mathrm{c1bnd}}[1] + (p_2 - p_2')\bar{y}_{\mathrm{c1bnd}}[2]$
     (inheriting the factor $N$ from Table 5's `d_cosup`, plus a missing closing parenthesis
     before $\bar{y}_{\mathrm{cosup}}$).
  2. The Figure 2 ellipse inequality (lines 1215–1217) prints `+(0.385 - p) * 0.35962` on line 1216.
- **Note**:
  1. **Table 5 `cosup` scaling and the Lemma 10 objective-shift formula**: Table 5 (`minimum_overlap_7.tex:892, 894`)
     prints `c_cosup^T X = Fcos_UB[2]` (missing the factor $N$) alongside
     `d_cosup = (N/2)(p_2^2 + \max\{q_1^2, q_2^2\})` (with $N$), whereas Appendix II.3
     (Lemma 10) uses the consistently $N$-scaled Table 5 formulation (`N * c_cosup`
     and `(N/2) * (p_2^2 + max q_1^2 q_2^2)`). In the unscaled Appendix I/II.1 dual
     (`DualSOCPTable8.lean`, using `(1/2)(p_2^2 + max q_1^2 q_2^2)`), the true shift coefficient
     of $(p_2^2 - (p_2')^2)\bar{y}_{\mathrm{cosup}}$ is $1/2$ rather than $N/2$
     (`dualSOCPObj_sub_eq`); at $(N, T, R) = (4, 1, 1)$, `not_literal_changeinobj` gives a
     dual-feasible point `P` (`P.yCosup = 1`, `dualSOCPObj = -5/4` at $p_2 = 1$) shifting by $1/2$
     to $-3/4$ at $p_2' = 0$, whereas the literal Lemma 10 shift formula adds $(N/2)(1^2 - 0^2) = 2$
     to predict $-5/4 + 2 = 3/4 > 1/2 \ge \mathrm{opt}(0)$. Formalizing the consistently
     $N$-scaled Table 5 dual directly as `IsDualSOCPFeasibleScaled` / `dualSOCPObjScaled` (and
     equivalently via `scaleCosupDual`, where `P.yCosup = 25000 * 0.000038011 = 0.950275` in the
     unscaled `DualSOCPTable8` dual, `overlapSupNorm_ge_of_oneEllipse_unscaled`) validates
     the Lemma 10 shift formula verbatim (`dualSOCPObjScaled_sub_eq`) and yields
     `overlapSupNorm_ge_of_dualReuseScaled`, backed by the unconditional joint non-vacuity witness
     `dualReuseScaled_nonvacuity_constHalfDensity` at `(4, 1, 1)`.
  2. **Figure 2 ellipse inequality sign and `(25000, 7000, 10)` specialization**: In the Figure 2
     ellipse inequality (line 1216), `(p_1' - p_1) y_c1bnd[0] = (p - 0.385) * 0.35962` has sign
     `+(p - 0.385)` rather than `+(0.385 - p)`. With `+(0.385 - p)`, the inequality defines a band
     around $p \le 0.385$ extending down to $p < 0$, incompatible with Figure 2 (`oneellipse.png`,
     $p \in [0.3685, 0.3885]$), as witnessed by `not_literal_geineq`. Repaired
     `oneEllipseCondition` is jointly inhabited by the explicit admissible density
     `oneEllipseDensity` (`exists_admissible_oneEllipseCondition`, giving `meanOverlap = 0.015`,
     `cosCoeff1 · 1 = 0.385`, and `sinCoeff1 · 1 = -9 / (400 * Real.pi) ∈ [-0.02, 0.02]`).
     Note also that `MainBound.lean` proves `theorem_one_minOverlapConstant`
     (`0.379005 ≤ minOverlapConstant`) unconditionally without any solver hypotheses, while
     Appendix II.3's `(25000, 7000, 10)` specialization (`overlapSupNorm_ge_of_oneEllipse` and
     `overlapSupNorm_ge_of_oneEllipse_unscaled`) is backed by
     `exists_admissible_oneEllipseCondition`, `dualReuseScaled_nonvacuity_constHalfDensity` at
     `(4, 1, 1)`, and numerical solver verification (`0.379639 ≥ 0.37905` for the 5 fixed
     rounded parameters).
- **Counterexample and formalization**:
  - `Papers.arxiv_2201_05704.not_literal_changeinobj` and
    `Papers.arxiv_2201_05704.not_literal_geineq`.
  - `Papers.arxiv_2201_05704.scaleCosupDual`,
    `Papers.arxiv_2201_05704.IsDualSOCPFeasibleScaled`,
    `Papers.arxiv_2201_05704.dualSOCPObjScaled`,
    `Papers.arxiv_2201_05704.dualSOCPOptScaled`,
    `Papers.arxiv_2201_05704.isDualSOCPFeasibleScaled_iff`,
    `Papers.arxiv_2201_05704.dualSOCPObjScaled_eq_dualSOCPObj_scaleCosupDual`,
    `Papers.arxiv_2201_05704.dualSOCPObjScaled_le_overlapSupNorm`,
    `Papers.arxiv_2201_05704.dualSOCPObj_sub_eq`,
    `Papers.arxiv_2201_05704.dualSOCPObjScaled_sub_eq`,
    `Papers.arxiv_2201_05704.overlapSupNorm_ge_of_dualReuse`,
    `Papers.arxiv_2201_05704.overlapSupNorm_ge_of_dualReuseScaled`,
    `Papers.arxiv_2201_05704.dualReuseScaled_nonvacuity_constHalfDensity`,
    `Papers.arxiv_2201_05704.oneEllipseCondition`,
    `Papers.arxiv_2201_05704.oneEllipseDensity`,
    `Papers.arxiv_2201_05704.exists_admissible_oneEllipseCondition`,
    `Papers.arxiv_2201_05704.overlapSupNorm_ge_of_oneEllipse`, and
    `Papers.arxiv_2201_05704.overlapSupNorm_ge_of_oneEllipse_unscaled` in
    `Papers/arxiv_2201_05704/DualSOCPReuse.lean`.

## Source & Attribution

- **Title**: *Erdős' minimum overlap problem*
- **Author(s)**: Ethan Patrick White
- **Copyright**: Copyright © 2022 Ethan Patrick White (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.05704 (`arXiv:2201.05704v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

This directory formalizes Ethan Patrick White, *"Erdős' minimum overlap problem"*
(`arXiv:2201.05704v1`, compiled source `minimum_overlap_7.tex`
through `\end{document}` at line 1238) in Lean 4 under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open
conjecture axioms.

Every compiled mathematical definition, lemma, proposition, theorem, and structural program in
the paper is formalized and proved inside `namespace Papers.arxiv_2201_05704`:

- **Continuous & discrete formulations (Sections 1–2)**: Discrete balanced-partition overlap
  `erdosMinOverlap` (`M(n)`), Erdős' averaging lower bound `n / 4 < M(n)`, middle-interval upper
  bound `M(n) ≤ (n + 1) / 2` (`M(n) ≤ n / 2` for even `n`), continuous overlap `overlapFunction`,
  essential supremum `overlapSupNorm`, minimum overlap constant `minOverlapConstant` (taken via
  Eq. (1.1) as in `minimum_overlap_7.tex:90`, where Swinnerton-Dyer/Haugland's limit
  equivalence with discrete `M(n)/n` is cited for context), reflection and complementation
  symmetries, unit-mass law `∫_{-2}^2 M = 1`, `1 / 4 ≤ μ`, second-moment identity, variance bound
  `≤ 2 / 3`, and Moser–Murdeshwar bound `1 / √8 ≤ μ`.
- **Fourier & small-interval analysis (Section 3)**: Complex and sine-cosine Fourier bridges via
  Mathlib's `fourierCoeffOn` and `TauCeti.Analysis.Fourier.FourierCoeffOn`, Parseval bound on
  `[-1, 1]`, `|c_k|, |d_k| ≤ 2 / π`, `A_{2m} ≤ 0`, Cauchy–Schwarz series tail estimates,
  Lipschitz trigonometric interval bounds, and first/second-moment small-interval inequalities.
- **Simplified LP, Section 4 even bound, and Theorem 1 (Sections 4–5)**: Section 4 Proposition 8
  and an unconditional `9 / 25` (`0.36`) lower bound for even overlap functions; an unconditional
  kernel-checked proof of the Section 4 even bound `3 / 8 ≤ ‖M‖_∞` (`0.375 ≤ ‖M‖_∞`); the
  Section 5 full convex program, amended Proposition 9, WLOG symmetry reduction onto
  `[0, 2] × [0, 1] × [-1, 1]`, Table 2 (`18` boxes) and Table 3 (`7` initial ellipse centers)
  records; and an **unconditional, self-contained proof of Theorem 1**
  (`Papers.arxiv_2201_05704.theorem_one_minOverlapConstant`: `0.379005 ≤ minOverlapConstant`)
  over a 15-box covering of `[0, 1] × [0, 0.64] × [-0.64, 0.64]` using verified trigonometric
  tables (`TrigTable.lean`), Rolle's-theorem secant-interpolation Fourier integral bounds
  (`TrigVerify.lean`), and kernel-checked `decide` certificates (`MainCerts.lean`,
  `MainBound.lean`). Note that the raw CPLEX dual variable vectors referenced in Sections 4–5
  are omitted from the paper source (`minimum_overlap_7.tex:649`, *"available upon request to the
  author"*), so the unconditional numeric bounds in `MainBound.lean` use independently computed
  and kernel-verified rational/integer certificates rather than unstated solver logs. Section 6
  discusses numerical expectations (e.g. whether optimal `f*` is even) without formal theorem
  claims.
- **Appendix I & II SOCP duality, IEEE-754 bounds, and solution reuse (Appendices I–II)**:
  Second-order cone duality built on `ProperCone.secondOrderCone` (`PaperLib.Optimization.Conic.SecondOrderCone`)
  and exact primal equivalence between the Appendix I SOCP and `IsFullConvexFeasible`
  (`DualSOCP.lean`); Appendix II.1 Tables 7–8 equality-eliminated dual SOCP (`DualSOCPPoint`,
  `dualSOCPObj`, `IsDualSOCPFeasible`, `dualSOCPOpt`, weak duality
  `dualSOCPObj_le_overlapSupNorm` / `dualSOCPOpt_le_overlapSupNorm`, and `*_def` lemmas in
  `DualSOCPTable8.lean`); Higham IEEE-754 floating-point dot-product error bounds built on
  `FloatingPoint.flDot` (`PaperLib.NumericalAnalysis.FloatingPoint.Basic`) verifying the
  `< 10^{-13}` margin at `n = 14000, u = 2^{-53}` (`SOCPDuality.lean`); and `DualSOCPReuse.lean`
  containing non-vacuity witnesses (`dualWitnessQuarter`, `dualWitnessStrict`), the Table 5
  `N`-scaled `cosup` dual interface (`scaleCosupDual`, `*Scaled`, `IsDualSOCPFeasibleScaled`,
  `dualSOCPOptScaled`, exact `0 < N` equivalences `isDualSOCPFeasibleScaled_iff` and
  `dualSOCPObjScaled_eq_dualSOCPObj_scaleCosupDual`, weak duality
  `dualSOCPObjScaled_le_overlapSupNorm`), Lemma 10 shift and reuse bounds
  (`dualSOCPObj_sub_eq`, `dualSOCPObjScaled_sub_eq` matching the Lemma 10 objective-shift formula
  verbatim, `overlapSupNorm_ge_of_dualReuse`, `overlapSupNorm_ge_of_dualReuseScaled`), the joint
  non-vacuity witness `dualReuseScaled_nonvacuity_constHalfDensity` at `(4, 1, 1)`, Figure 2
  ellipse condition `oneEllipseCondition` with explicit admissible
  witness `oneEllipseDensity` / `exists_admissible_oneEllipseCondition`, Appendix II.3
  `(25000, 7000, 10)` bounds `overlapSupNorm_ge_of_oneEllipse` and
  `overlapSupNorm_ge_of_oneEllipse_unscaled`, and the four counterexamples
  (`not_literal_table8_yeObnd`, `not_literal_table8_yeCkbnd2_dkbnd2_ep2_del2`,
  `not_literal_changeinobj`, `not_literal_geineq`).
- **Source discrepancies**: Every minor formula or sign discrepancy found in the
  compiled TeX has a compiling standard-Lean-axioms counterexample and a repaired formalization;
  see [Formalization Notes](#formalization-notes).

## Conditional Hypotheses

- **Conjecture axioms**: `None.`

## Module Map

| Module | Contents |
|:--- |:--- |
| [../arxiv_2201_05704.lean](Papers/arxiv_2201_05704/) | Root umbrella re-exporting all 14 modules |
| [Discrete.lean](Papers/arxiv_2201_05704/Discrete.lean) | Discrete `M(n)`, averaging lower bound `n/4 < M(n)`, middle-interval upper bound |
| [Defs.lean](Papers/arxiv_2201_05704/Defs.lean) | Continuous densities, overlap `M`, `‖M‖_∞`, `μ`, symmetries, real Fourier coeffs |
| [Moments.lean](Papers/arxiv_2201_05704/Moments.lean) | Concrete density witnesses, moments, variance `≤ 2/3`, Moser–Murdeshwar `1/√8 ≤ μ` |
| [Fourier.lean](Papers/arxiv_2201_05704/Fourier.lean) | Exponential/trig Fourier series relations, Parseval, `A_{2m} ≤ 0`, tail bounds |
| [Intervals.lean](Papers/arxiv_2201_05704/Intervals.lean) | Small-interval averages, trig arrays, moment bounds (+ formalization notes), simplified LP |
| [ConvexProgram.lean](Papers/arxiv_2201_05704/ConvexProgram.lean) | Section 4 Prop 8 & `0.36` even bound, Section 5 convex program & Prop 9, Table 2 |
| [SOCPDuality.lean](Papers/arxiv_2201_05704/SOCPDuality.lean) | General SOCP weak duality, equality elimination, Higham IEEE-754 bounds (+ formalization notes) |
| [TrigTable.lean](Papers/arxiv_2201_05704/TrigTable.lean) | Verified Taylor polynomial and octant-reduced `10^{-7}` sine/cosine bounds |
| [TrigVerify.lean](Papers/arxiv_2201_05704/TrigVerify.lean) | Rolle's-theorem chord error and binary-tree trapezoid integral certificates |
| [MainCerts.lean](Papers/arxiv_2201_05704/MainCerts.lean) | Kernel-checked certificates for Section 4 (`3/8`) and Theorem 1 (`0.379005`) |
| [MainBound.lean](Papers/arxiv_2201_05704/MainBound.lean) | Unconditional proofs of `0.375 ≤ ‖M‖_∞`, Theorem 1 (`0.379005 ≤ μ`), Table 3 |
| [DualSOCP.lean](Papers/arxiv_2201_05704/DualSOCP.lean) | Appendix I primal SOCP equivalence and Table 5 counterexamples |
| [DualSOCPTable8.lean](Papers/arxiv_2201_05704/DualSOCPTable8.lean) | Appendix II.1 Tables 7–8 equality-eliminated dual SOCP, `IsDualSOCPFeasible`, `dualSOCPOpt`, weak duality |
| [DualSOCPReuse.lean](Papers/arxiv_2201_05704/DualSOCPReuse.lean) | Non-vacuity witnesses, Table 5 `N`-scaled `cosup` dual (`*Scaled`), Lemma 10 reuse, Figure 2 `oneEllipseDensity` & `(25000, 7000, 10)` bounds, Appendix II counterexamples |
