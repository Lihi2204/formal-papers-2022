# Using the Dafermos Entropy Rate Criterion in Numerical Schemes (`arXiv:2202.13999v1`)

Lean 4 formalization of Simon-Christian Klein, *Using the Dafermos Entropy Rate Criterion in Numerical Schemes* (`arXiv:2202.13999v1`, BIT Numerical Mathematics).

## Scope & Verification

- **Axioms**: Every theorem and lemma is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero custom axioms.
- **Mathematical coverage**: Formalizes all definitions, lemmas, propositions, theorems, corollaries, and analytical examples in the source archive (`arxivpaper.tex`, `pintro.tex`, `ediss.tex`, `gtscheme.tex`, `NT.tex`, `pconcl.tex`), including:
  - Total entropy $E_u(t)$, weak solutions, the Dafermos entropy rate criterion, smooth periodic entropy conservation, and strict entropy decay under shock dissipation (Sections 1–2).
  - Hybrid convex-combination GT fluxes $f^{GT}_\alpha = \alpha f^D + (1 - \alpha) f^{EC}$, consistency, local Lipschitz continuity (Lemma 1), and the cell-subdivision semidiscrete cell entropy inequality for spatially varying $\alpha_{k\pm 1/2} \in [0, 1]$ (Theorem 1).
  - High-order $2p$-point LMR-GT fluxes (Definition 2), counterexamples to non-uniform-$\alpha$ telescoping and negative-weight cell entropy dissipation in Corollary 1, and sharp repaired semidiscrete cell entropy inequalities (`lmrgtFlux_semidiscrete_entropy_le_nonneg_weights`, `lmrInnerGTScheme_semidiscrete_entropy_le`).
  - Asymptotic entropy-inequality predictors, index-slope limiting ($\lfloor 1 / M \rfloor$ transition width), Perlin's quintic smoothstep $H_{\mathrm{sm}} \in C^2 \setminus C^3$ (Lemma 2), Minkowski set and function products (Definitions 3–4, Lemma 3), continuum and discrete sup-mollification (Definitions 5–7, Lemmas 4–8), and the Godunov, Lax–Friedrichs, and ENO2 Lax–Friedrichs entropy-inequality predictors (Examples 1–3, Lemma 9).
  - Inviscid Burgers and 1D compressible Euler test models, the Harten/Ismail–Roe physical entropy pair, unconditional entropy conservation of the Ismail–Roe (2009) two-point flux, coupled semidiscrete GT / LMR-GT entropy stability, shock plateau activation, and Euler contact-discontinuity entropy invariance (Section 3 Remark 3 and Section 4).
  - *Empirical simulations*: Floating-point time-stepping runs and plot figures in Sections 2 and 4 are numerical experiments rather than mathematical theorems; their governing PDEs, initial data, parameters, exact Riemann fluxes, and entropy-conservation properties are formalized analytically.

## Module Map

- [`Papers/arxiv_2202_13999.lean`](Papers/arxiv_2202_13999/): Public root module re-exporting the formalization.
- [`Papers/arxiv_2202_13999/DafermosAndHybridFlux.lean`](Papers/arxiv_2202_13999/DafermosAndHybridFlux.lean): Sections 1–2 (Dafermos criterion and entropy balance) and Section 3 lines 7–205 (Definition 1, Lemma 1, Theorem 1, Definition 2, Corollary 1, and adjusted formulations).
- [`Papers/arxiv_2202_13999/SupMollification.lean`](Papers/arxiv_2202_13999/SupMollification.lean): Section 3 lines 227–463 (quintic smoothstep, cut-hat kernels, Minkowski operations, continuum and discrete sup-mollification, slope-limiting and plateau inequalities).
- [`Papers/arxiv_2202_13999/EntropyPredictors.lean`](Papers/arxiv_2202_13999/EntropyPredictors.lean): Section 3 lines 210–225 and 419–584 (asymptotic entropy-inequality predictors, index-slope limiting, and Godunov, Lax–Friedrichs, and ENO2 Lax–Friedrichs predictors).
- [`Papers/arxiv_2202_13999/BurgersAndEulerModels.lean`](Papers/arxiv_2202_13999/BurgersAndEulerModels.lean): Section 4 (`NT.tex`, Burgers and 1D compressible Euler models, Ismail–Roe flux entropy conservation, Shu–Osher and smooth-wave initial data).
- [`Papers/arxiv_2202_13999/CoupledScheme.lean`](Papers/arxiv_2202_13999/CoupledScheme.lean): Coupled semidiscrete GT and high-order LMR-GT schemes, smooth-region periodic entropy conservation, shock plateau activation, and Euler contact-discontinuity entropy invariance.
- [`PaperLib/NumericalAnalysis/FiniteVolume/TadmorEntropyFlux.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/FiniteVolume/TadmorEntropyFlux.lean): Reusable finite-volume library module for attained scalar Godunov Riemann interface states and entropy fluxes, staggered cell entropy inequalities, Tadmor's system numerical entropy flux, and LeFloch–Mercier–Rohde $2p$-point combinations.

## Formalization Notes

The following discrepancies in the compiled TeX of Simon-Christian Klein, *Using the Dafermos Entropy Rate Criterion in Numerical Schemes* (`arXiv:2202.13999v1`), were identified during formalization and resolved with compiling counterexamples and sharp amended theorems:

1. **Corollary 1 (`gtscheme.tex`, lines 172–205) — Non-uniform $\alpha_{k\pm 1/2}$ telescoping failure**:
   - *Statement in source*: The unnumbered display equations in `gtscheme.tex`, lines 176–177, rewrite the conservative flux difference
     $$\frac{f^{LMRGT}_{\alpha_{k-1/2}}(u_{k-p}, \dots, u_{k+p-1}) - f^{LMRGT}_{\alpha_{k+1/2}}(u_{k-p+1}, \dots, u_{k+p})}{\Delta x}$$
     as $-\sum_{r=1}^p c_p^r \frac{f^{GT}_{\alpha_{k+1/2}}(u_k, u_{k+r}) - f^{GT}_{\alpha_{k-1/2}}(u_{k-r}, u_k)}{\Delta x}$.
   - *Discrepancy*: While exact when $\alpha_{k-1/2} = \alpha_{k+1/2}$ (`Papers.arxiv_2202_13999.lmrgtFlux_const_alpha_telescoping`), for $p \ge 2$ and $\alpha_{k-1/2} \neq \alpha_{k+1/2}$ interior wide-stencil evaluations $f^{GT}_{\alpha_{k-1/2}}(u_{k-1}, u_{k+1})$ and $f^{GT}_{\alpha_{k+1/2}}(u_{k-1}, u_{k+1})$ carry distinct convex-combination weights and do not cancel. For $p = 2$, the difference leaves a non-zero residual $c_2^2 (\alpha_{k-1/2} - \alpha_{k+1/2}) (f^D(u_{k-1}, u_{k+1}) - f^{EC}(u_{k-1}, u_{k+1}))$ (`Papers.arxiv_2202_13999.lmrgtFlux_nonuniform_alpha_telescoping_counterexample`).
   - *Repair*: Applying `gtFlux` only to the nearest-neighbor term ($r = 1$) and the entropy-conservative flux $f^{EC}$ to wider stencils ($r \ge 2$) yields exact telescoping for arbitrary varying $\alpha_{k\pm 1/2} \in [0, 1]$ (`Papers.arxiv_2202_13999.lmrInnerGTFlux_sub_pred_eq`).

2. **Corollary 1 (`gtscheme.tex`, lines 180–203) — Negative high-order LMR weights $c_p^r < 0$ reverse the cell entropy inequality**:
   - *Statement in source*: Lines 199–200 multiply the semidiscrete cell entropy inequality of Theorem 1 by $c_p^r$ for each $r = 1, \dots, p$ without assuming $c_p^r \ge 0$.
   - *Discrepancy*: For every order $2p \ge 4$ ($p \ge 2$), the accuracy moment conditions force at least one weight $c_p^r < 0$ (`NumericalAnalysis.FiniteVolume.exists_neg_of_isLMROrderCoeffs`, e.g., $c_2^2 = -1/6$), reversing the inequality. On Burgers' equation ($f(u) = u^2/2$, $U(u) = u^2/2$, $F(u) = u^3/3$) with $p = 2$, $c = (4/3, -1/6)$, constant $\alpha \equiv 1$, and stencil $(u_{-1}, u_0, u_1, u_2, u_3) = (2, 1, 1, 1, 0)$, the cell entropy production at $k = 1$ exceeds the entropy flux difference by $+5/36 > 0$ (`Papers.arxiv_2202_13999.lmrgtFlux_negative_weight_entropy_counterexample`).
   - *Repair*: The inequality holds when all weights satisfy $c_p^r \ge 0$ with constant $\alpha \in [0, 1]$ (`Papers.arxiv_2202_13999.lmrgtFlux_semidiscrete_entropy_le_nonneg_weights`), or for arbitrary $p \ge 1$ and variable $\alpha_{k\pm 1/2} \in [0, 1]$ under `lmrInnerGTFlux` with $c_p^1 \ge 0$ (`Papers.arxiv_2202_13999.lmrInnerGTScheme_semidiscrete_entropy_le`).

3. **Definition 3 (`gtscheme.tex`, lines 210–215) — Swapped `0` and `1` target values in the asymptotic predictor limit**:
   - *Statement in source*: Lines 213–214 specify $\lim_{h \to 0} \alpha(u_{i-p+1}, \dots, u_{i+p}) = 0$ when $\partial_t(U \circ u) + \partial_x(F \circ u) < 0$ and $1$ when $\partial_t(U \circ u) + \partial_x(F \circ u) = 0$.
   - *Discrepancy*: This assignment is inverted relative to Definition 1 (`gtscheme.tex`, line 10: $f^{GT}_\alpha = \alpha f^G + (1 - \alpha) f^T$, where $\alpha = 1$ selects the dissipative flux and $\alpha = 0$ selects the entropy-conservative flux) and Examples 1–3 (`gtscheme.tex`, lines 444–481, where shocks map to $1$ and smooth regions map to $0$). Both the literal statement (`Papers.arxiv_2202_13999.IsPaperLiteralEntropyInequalityPredictor`) and the convention-aligned definition (`Papers.arxiv_2202_13999.IsEntropyInequalityPredictor`) are formalized together with their incompatibility (`Papers.arxiv_2202_13999.not_isPaperLiteral_of_isEntropyInequalityPredictor`).

4. **Lemma 8 (`gtscheme.tex`, lines 376–392) — Missing nonnegativity hypothesis $f(x_0) \ge 0$ in the plateau condition inequality**:
   - *Statement in source*: Line 387 multiplies $g(x - y) > c$ by $f(x_0)$ to conclude $(f \circledast g)(x) \ge c f(x_0)$ without requiring $f(x_0) \ge 0$.
   - *Discrepancy*: When $f(x_0) < 0$, multiplication reverses the inequality (`Papers.arxiv_2202_13999.plateau_condition_neg_counterexample`). Adding $0 \le f(x_0)$ restores $(f \circledast g)(x) \ge c f(x_0)$ (`Papers.arxiv_2202_13999.le_supMollify_of_plateau`).

5. **Definition 7 (`gtscheme.tex`, lines 394–415) — Discrete sup-mollification on $[0, 1]$ and affine pullback on $[a, b]$**:
   - *Statement in source*: Line 405 equates $(Z f \circledast Z g)|_{[i/n, (i+1)/n]}$ with $\max_{j \in \{0, \dots, n-1\}} \tilde f_j \tilde g_{i-j}$, and line 413 defines sup-mollification on $[a, b]$ via $(Z(f \circ \varphi) \circledast Z(g \circ \varphi)) \circ \varphi^{-1}$.
   - *Discrepancy*: On open subcells $(i/n, (i+1)/n)$, $(Z f \circledast Z g)(x)$ equals $\max(\max_j \tilde f_j \tilde g_{i-j}, \max_j \tilde f_j \tilde g_{i-j-1})$ because points in $(i/n, (i+1)/n)$ decompose as sums from both $(j/n, (j+1)/n) + ((i-j)/n, (i-j+1)/n)$ and $(j/n, (j+1)/n) + ((i-j-1)/n, (i-j)/n)$ (`Papers.arxiv_2202_13999.supMollify_zeroExtendStep_eq_twoShiftMax`), and on closed subcells the zero extension outside $[0, 1]$ clamps negative products up to $0$ (`Papers.arxiv_2202_13999.continuum_vs_paperDiscreteSupMollify_nonneg_counterexample`, `Papers.arxiv_2202_13999.continuum_vs_paperDiscreteSupMollify_closed_const_counterexample`). On $[a, b]$, pulling back both factors by $\varphi^{-1}(y) = a + y(b - a)$ shifts arguments by $a$ (`Papers.arxiv_2202_13999.supMollify_comp_intervalCoordInv`), whereas rescaling the kernel $g$ linearly by $b - a$ achieves exact affine equivariance (`Papers.arxiv_2202_13999.supMollify_comp_intervalCoordInv_kernel`).

6. **Example 1 (`gtscheme.tex`, lines 421–423) — Reversed numerical entropy flux difference sign in Godunov entropy production**:
   - *Statement in source*: Line 422 writes $s^n_k = \frac{F(u^n_{k+1}, u^n_k) - F(u^n_k, u^n_{k-1})}{\Delta x} + \frac{U(u^{n+1}_k) - U(u^n_k)}{\Delta t} \le 0$.
   - *Discrepancy*: Reversing the interface arguments of $F$ flips the spatial flux sign: on a right-moving Burgers shock $(u_{k-1}, u_k, u_{k+1}) = (0, 0, 2)$ with $\Delta t / \Delta x = 1/2$, the printed expression evaluates to $+8/(3 \Delta x) > 0$ (`Papers.arxiv_2202_13999.godunovPaperSwappedProduction_pos_counterexample`). Using the standard interface orientation $\frac{F^G(u^n_k, u^n_{k+1}) - F^G(u^n_{k-1}, u^n_k)}{\Delta x} + \frac{U(u^{n+1}_k) - U(u^n_k)}{\Delta t} \le 0$ restores nonpositivity (`Papers.arxiv_2202_13999.godunovEntropyProduction_nonpos`).

7. **Example 3 (`gtscheme.tex`, lines 532 and 539) — Sign of the Lax–Friedrichs numerical entropy flux difference**:
   - *Statement in source*: Lines 532 and 539 write $s_{k+1/2} = U\bigl(\frac{v_l + v_r}{2} + \lambda \frac{f(v_l) - f(v_r)}{2}\bigr) - \frac{U(v_l) + U(v_r)}{2} + \lambda \frac{F(v_l) - F(v_r)}{2}$.
   - *Discrepancy*: Because $F_{\mathrm{LxF}}(v_l, v_r) = \frac{F(v_l) + F(v_r)}{2} + \frac{U(v_l) - U(v_r)}{2\lambda}$, the staggered Lax–Friedrichs cell entropy inequality requires $+\lambda \frac{F(v_r) - F(v_l)}{2}$. On Burgers' equation ($v_L = 2, v_R = 0, \lambda = 1/2$), the printed sign evaluates to $+19/24 > 0$ (`Papers.arxiv_2202_13999.eno2PaperDissipation_pos_counterexample`), whereas $+\lambda \frac{F(v_r) - F(v_l)}{2}$ is nonpositive under CFL (`Papers.arxiv_2202_13999.repairedEno2LaxFriedrichsDissipation_nonpos`).

## Source & Attribution

- **Title**: *Using the Dafermos Entropy Rate Criterion in Numerical Schemes*
- **Author(s)**: Simon-Christian Klein
- **Copyright**: Copyright © 2022 Simon-Christian Klein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.13999 (`arXiv:2202.13999v1`); DOI: https://doi.org/10.1007/s10543-022-00927-x; BIT Numerical Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
