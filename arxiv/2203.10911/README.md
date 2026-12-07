# Higher Order Evolution Inequalities with Nonlinear Convolution Terms (`arXiv:2203.10911v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Roberta Filippucci and Marius Ghergu, *"Higher order evolution
inequalities with nonlinear convolution terms"* (`arXiv:2203.10911v1`, *Nonlinear Analysis*, 2022),
comprising all formalizable compiled definitions, propositions, lemmas, theorems, corollaries, and
remarks of `Hyperbolic_inequalities.tex` (Sections 1–4, through the end of the paper).

## Formalization Notes

Notes comparing the Lean 4 formalization against the compiled LaTeX source
`Hyperbolic_inequalities.tex` (lines 1–1020) of R. Filippucci and M. Ghergu, *Higher order evolution
inequalities with nonlinear convolution terms* (`arXiv:2203.10911v1`).

### Substantive Statement Discrepancies

#### 1. Critical initial-data decay proposition (Proposition 2.3, Section 2, lines 625–670)

The compiled statement and proof of Proposition 2.3 (lines 625–670) exhibit five mathematical
discrepancies relative to the hypotheses needed for the nonlinear capacity argument:

1. **Omitted exponent condition $p + q > 2$**: Proposition 2.3 omits $p + q > 2$, which is
   required both for the Hölder exponent $\varsigma = (p + q) / (p + q - 2) > 1$ in the capacity
   estimates of Proposition 2.1 and the subsequent Hölder bounds, and for Young's inequality with
   dual exponents $p + q$ and $(p + q) / (p + q - 1)$ on line 658. Without $p + q > 2$, the printed
   statement does not hold: taking $N = 1$, $m = 1$, $k = 2$, $p = q = 1 / 2$ ($p + q = 1$),
   $K(r) = (1 + r)^{-2}$, $\beta = 3$, $\kappa = 2$, and $u(x, t) = \cosh(2t)$ ($u_0 \equiv 1$,
   $u_1 \equiv 0$) satisfies every hypothesis stated in lines 625–636 — including Condition `(A)`,
   $\kappa \ge 2m$, the weak (and classical) PDE inequality,
   $\int u_1 \varrho(\|x\| / R)^2\, dx = 0 = O(R^{-3})$, and
   $\limsup_{R \to \infty} K(R) R^{\min\{3, 3\}} = \infty > 0$ — while $u > 0$ everywhere on
   $\mathbb{R} \times (0, \infty)$.
   - **Formal counterexample**: `Papers.arxiv_2203_10911.erratum_prop_lo_counterexample`
     (`Papers/arxiv-2203.10911/MainTheorem.lean`).
   - **Formalized statement**: `Papers.arxiv_2203_10911.repaired_prop_lo`
     (`Papers/arxiv-2203.10911/MainTheorem.lean`).
2. **Cutoff power $\kappa$**: Line 629 assumes $\kappa \ge 2m$, whereas applying the capacity
   bounds of Proposition 2.1 for both $\partial_t^k \varphi$ and $(-\Delta)^m \varphi$ with
   $\varsigma = (p + q)/(p + q - 2)$ requires $\kappa \ge \max\{2m, k\} \frac{p + q}{p + q - 2}$.
3. **Radial argument of $\varrho$**: The initial-data decay hypothesis (line 631) writes
   $\varrho^\kappa(x / R)$ for $x \in \mathbb{R}^N$; the test-function evaluation at $t = 0$ is
   radial, $\varrho^\kappa(|x| / R)$.
4. **Parabolic/hyperbolic scaling exponent $\gamma$**: Line 648 writes $\gamma = 2k / m$ in place
   of $\gamma = 2m / k$ (matching line 570 and the exponent of $R$ in the weighted $J^2$
   inequality and the `limsup` hypothesis).
5. **Passage to the limit on line 669**: Letting $R \to \infty$ directly in
   $\int_0^{2R^\gamma} J^2(t)\, dt \le C / (R^\beta K(4R)) + C / (R^\sigma K(4R))^{(p+q)/(p+q-1)}$
   yields $\int_0^\infty J^2 = 0$ immediately when the $\limsup$ hypothesis is $+\infty$. When the
   $\limsup$ is finite, `repaired_prop_lo` closes the argument by combining the resulting uniform
   $L^2$ bound with dyadic tail-vanishing (`tendsto_localizedMass_tail_zero_of_bdd`) and Lemma 2.2 on
   $\int_{\mathbb{R}^{N+1}_+} (K * |u|^p)|u|^q \varphi_R\, dx\,dt$.

#### 2. Capacity exponent for time derivatives in Proposition 2.1 (Section 2, lines 449–458)

Line 450 of the compiled paper states the time-derivative capacity estimate of Proposition 2.1 for
every order $i \ge 1$ under the assumption $\kappa \ge 2m\varsigma$. Whenever $i > 2m$, this
condition does not suffice to keep $\varphi^{1 - \varsigma} |\partial_t^i \varphi|^\varsigma$
integrable on $\operatorname{supp}\varphi \cap \mathbb{R}^{N+1}_+$. Taking $N = 1$, $m = 1$,
$i = 5 > 2m$, $\varsigma = 2$, $\kappa = 4 = 2m\varsigma$, $\gamma = 1$, $R = 1$, and a smooth
standard cutoff $\varrho \in C^\infty_c(\mathbb{R})$ ($0 \le \varrho \le 1$, $\varrho = 1$ on
$(-1, 1)$, $\operatorname{supp}\varrho \subseteq [-2, 2]$) equal to $(s - 3/2)^2$ on
$(7/5, 8/5)$ yields $\varphi(x, t) = (t - 3/2)^8$ on $B_{1/2}(0) \times (3/2, 8/5)$, so
$\varphi^{1 - \varsigma} |\partial_t^5 \varphi|^\varsigma = 6720^2 (t - 3/2)^{-2}$, which fails to be
integrable on $\operatorname{supp}\varphi \cap \mathbb{R}^{N+1}_+$ and on $\mathbb{R} \times (0, \infty)$.
- **Formal counterexample**: `Papers.arxiv_2203_10911.erratum_prop1_test_counterexample`
  (`Papers/arxiv-2203.10911/TestFunctionBounds.lean`).
- **Formalized statement**: `Papers.arxiv_2203_10911.integrableOn_rpow_mul_iteratedDeriv` and
  `Papers.arxiv_2203_10911.exists_integral_rpow_mul_iteratedDeriv_le`
  (`Papers/arxiv-2203.10911/TestFunctionBounds.lean`), assuming $\kappa \ge i\varsigma$ (yielding
  $\kappa \ge \max\{2m, k\}\varsigma$ when applied at $i = k$ in Theorem 1.1 and Theorem 1.4).

### Typographical and Notation Notes

- **Line 139 (scalar weak formulation)**: prints $C^\infty_c(\mathbb{R}^{N+1}_+)$ for the scalar
  test-function space, whereas the boundary integrals at $t = 0$ in the scalar weak formulation,
  the cutoff construction (lines 438–444), and the system formulation (line 347) use test functions
  in $C^\infty_c(\mathbb{R}^N \times \mathbb{R})$.
- **Line 151 (local $L^p$ bound)**: writes the spatial integral over $B_R$ with $t$ implicit;
  condition (i) yields $(K * |u|^p)(x, t) < \infty$ and $u(\cdot, t) \in L^p_{\mathrm{loc}}(\mathbb{R}^N)$
  for almost every $t > 0$ (`radialConv_ge_mul_setIntegral_ball`, `IsWeakEvolutionSol.locallyIntegrableOn_rpow`).
- **Lines 263, 277, 284, 286, 296, 302 (Corollary 1.2, Corollary 1.3)**:
  - Line 263 references the general problem in place of the parabolic problem (Corollary 1.2), and
    line 286 references the general problem in place of the hyperbolic problem (Corollary 1.3) while
    writing $u \in C^2(\mathbb{R}^{N+1}_+)$ (the constructive witness in Theorem 1.1(i) is $C^\infty$).
  - Line 277 (the hyperbolic problem in Corollary 1.3) prints $|x|^\alpha$ instead of $|x|^{-\alpha}$;
    line 284 retains an unused parameter $m \ge 1$ despite fixing $m = 1$ in the hyperbolic problem;
    lines 296 and 302 print $\partial_t u(x, \cdot)$ for $\partial_t u(x, 0)$ in the initial-data
    condition and for $\partial_t u(x, t) > 0$ ($t \ge 0$) in Corollary 1.3(iii).
- **Lines 321 and 419 (constant-potential problem and proof of Theorem 1.1(i))**: print $-\Delta^m u$
  instead of $(-\Delta)^m u$; line 321 also omits the time variable $t$ in $u(y)$.
- **Line 345 (System weak solution, condition (i))**: omits absolute values in
  $(L * u^n) u^s, (K * v^p) v^q \in L^1_{\mathrm{loc}}(\mathbb{R}^{N+1}_+)$, whereas the weak
  system formulation uses $(K * |v|^p)|v|^q$ and $(L * |u|^n)|u|^s$.
- **Line 427 (Proof of Theorem 1.1(i))**: prints $u_{k-1}(x) = (-1)^{k-1} M^k v(x)$ instead of
  $(-1)^{k-1} M^{k-1} v(x)^{-\gamma/2}$ (both are strictly negative since $k$ is even and $M, v > 0$).
- **Lines 432–436 (cutoff test function)**: describes $\varrho = 1$ on $(0, 1)$ and
  $\operatorname{supp}\varrho \subseteq [0, 2]$ with $\kappa \ge 1$; smoothness of $\varrho(|x|/R)$
  and $\varrho(t/R^\gamma)$ near $0$ uses $\varrho = 1$ on $(-1, 1)$ and
  $\operatorname{supp}\varrho \subseteq [-2, 2]$.
- **Lines 600–601 (tail-vanishing limits)**: print time integration bounds $R_j^m$ and $2R_j^m$
  instead of $R_j^\gamma$ and $2R_j^\gamma$ (cf. lines 926–927).
- **Line 683 (Proof of Corollary 1.3(iii))**: prints $u(x, t) = w^{-\beta/2}(x, y)$ instead of
  $w^{-\beta/2}(x, t)$.
- **Lines 711–724 (Lemma 3.1)**: Lemma 3.1 states the piecewise exterior decay estimate for
  $\sigma < N$ and $\sigma > N$ (omitting $\sigma = N$, which carries a logarithmic factor and is
  explicitly excluded in line 681 via $\beta p \neq N$).
- **Lines 810, 816, 817 (Proof of Corollary 1.3(iii))**: lines 810 and 816 write
  $\mathbb{R} \setminus B_1$ instead of $\mathbb{R}^N \setminus B_1$, and line 817 writes
  $1/(p + q) - 1$ for $(p + q - 1)^{-1}$.
- **Lines 831–833, 893, 915–920, 949 (Proof of Theorem 1.4)**:
  - Lines 831 and 833 (weak system inequalities) omit absolute values around $u$ and $v$ on the
    right-hand side, and line 833 has a stray $dxdt$ inside the parentheses.
  - Line 893 (second component capacity bound) prints $\int_0^{2R^m}$ instead of $\int_0^{2R^\gamma}$.
  - Lines 915–920 and 949 write $K(R_j)$ and $L(R_j)$ in place of $K(4R_j)$ and $L(4R_j)$ from the
    coupled system bounds at scale $4R_j$; moreover, on line 949, combining the tail bounds with the
    coupled system bounds leaves $(\int_0^{2R_j^\gamma} J^2(t)\, dt)^1$ on the left and
    $L(4R_j)^{1/(n+s)}$ in the denominator rather than exponent $1 - 1/((n+s)(p+q))$ and
    $L(R_j)^{2/(n+s)}$.

## Source & Attribution

- **Title**: *Higher order evolution inequalities with nonlinear convolution terms*
- **Author(s)**: Roberta Filippucci, Marius Ghergu
- **Copyright**: Copyright © 2022 Roberta Filippucci, Marius Ghergu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.10911v1 (`arXiv:2203.10911v1`); DOI: https://doi.org/10.1016/j.na.2022.112881; Nonlinear Analysis
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace & Carriers**: All paper declarations live inside `namespace Papers.arxiv_2203_10911`
  and are stated directly on canonical Euclidean space-time carriers
  (`EuclideanSpace ℝ (Fin N) × ℝ` with product Lebesgue measure `volume`, Mathlib smooth
  compactly supported test functions `𝓓(⊤, ℝ)`, `iteratedDeriv`, and
  `InnerProductSpace.iteratedLaplacian`).
- **Source-scope notes**:
  - Proposition 2.1 (Section 2, line 450) assumes only `κ ≥ 2mς` for all `i ≥ 1`;
    `Papers.arxiv_2203_10911.TestFunctionBounds` ships a concrete counterexample
    (`erratum_prop1_test_counterexample`) showing integrability fails when `i > 2m` and proves the
    time-derivative capacity bound under `κ ≥ iς`.
  - Proposition 2.3 (Section 2, critical initial-data decay) omits `p + q > 2` and sets `κ ≥ 2m`
    in the compiled preprint; `Papers.arxiv_2203_10911.MainTheorem` ships both a concrete
    counterexample (`erratum_prop_lo_counterexample`) showing the omitted `p + q > 2` condition is
    necessary and the amended theorem (`repaired_prop_lo`) with `p + q > 2` and
    `κ ≥ max{2m, k}(p + q)/(p + q - 2)`. See `## Formalization Notes`.
  - Lemma 3.1 (Section 3, exterior Riesz-kernel convolution decay) is proved for the paper's
    regimes `σ < N` and `σ > N` (excluding the logarithmic critical case `σ = N`, which the proof
    of Corollary 1.3(iii) explicitly avoids via `βp ≠ N`).

## Module Structure & Source Mapping

### Supporting Reusable Library Modules

- `PaperLib.Analysis.Harmonic.PolyharmonicRadial`: closed-form formula, positivity, lower
  bounds, and 3D sharpness witnesses for `(-Δ)^m ((1 + ‖x‖^2)^{-b})`.
- `PaperLib.Analysis.Harmonic.RieszKernelDecay`: global integrability, uniform unit-ball upper
  bound, uniform exterior decay (`σ < N` and `σ > N`) for
  `‖x - y‖^{-α} (lam + ‖y‖^2)^{-σ/2}`, and real-line sharpness witnesses under standard Lean
  axioms.

### Paper Modules (`Papers/arxiv-2203.10911/`)

| Module | Source reference (`Hyperbolic_inequalities.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| `Defs.lean` | §1 Condition `(A)`, radial convolution, local `L^p` bound, weak evolution inequality | `IsRadialDecreasingPotential`, `radialConv`, `radialConv_ge_mul_setIntegral_ball`, `IsWeakEvolutionSol`, `zero_init_of_ae_nonneg`, `isWeakEvolutionSol_of_classical`, witnesses |
| `SystemDefs.lean` | §1 Coupled evolution system and weak formulation | `IsWeakEvolutionSystemSol`, `.symm`, `isWeakEvolutionSystemSol_diag_iff`, `isWeakEvolutionSystemSol_zero` |
| `TestFunctionBounds.lean` | §2 Space-time cutoff test function, support bounds, Proposition 2.1 | `IsStandardRadialCutoff`, `scaledSpaceTimeTest`, `exists_integral_rpow_mul_iteratedDeriv_le`, `exists_integral_rpow_mul_iteratedLaplacian_le`, `erratum_prop1_test_counterexample` |
| `CapacityBounds.lean` | §2 Lemma 2.2, localized mass `J(t)`, Hölder capacity bounds; §4 system capacity bounds | `localizedMass`, `lemma_lk_general`, `lemma_lk`, `exists_integral_abs_mul_iteratedDeriv_le`, `exists_integral_abs_mul_iteratedLaplacian_le`, `exists_integral_rhs_le_localizedMass` |
| `TailVanishing.lean` | §2 `L^2` tail-vanishing and zero extraction; §4 system tail-vanishing | `tendsto_localizedMass_tail_zero_of_bdd`, `ae_eq_zero_of_tendsto_localizedMass_zero` |
| `StationaryAndRadial.lean` | §1–§3 Theorem 1.1(i), Corollary 1.2(ii), Lemma 3.1, Corollary 1.3(iii) | `thmain1_existence_even`, `lemma_inte`, `cor1_existence`, `cor2_existence_pos_dt` |
| `MainTheorem.lean` | §1–§2 Theorem 1.1(ii) & Theorem 1.1, Proposition 2.3 | `exists_dyadic_seq_of_limsup_pos`, `thmain1_nonexistence`, `thmain1`, `exists_thmain1_nonexistence_joint_witness`, `erratum_prop_lo_counterexample`, `repaired_prop_lo` |
| `Systems.lean` | §1 & §4 Theorem 1.4 (both `limsup` branches and initial-data conditions) | `thmainsystem_nonexistence_fst`, `thmainsystem_nonexistence`, `thmainsystem_nonexistence_witness` |
| `Corollaries.lean` | §1 Critical-exponent remark, Corollary 1.2, Corollary 1.3, constant-potential (`K ≡ 1`) specializations | `nonneg_exponent_of_limsup_pos`, `cor1_nonexistence`, `cor1`, `cor2_existence_neg_dt`, `cor2_nonexistence`, `cor2`, `cor1_const_one_*`, `cor2_const_one_*`, joint witnesses |
| `../arxiv-2203.10911.lean` | Paper root import module | Re-exports all 9 paper submodules |
