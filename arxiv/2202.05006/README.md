# Ultimate Speed Limits to the Growth of Operator Complexity (`arXiv:2202.05006v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Niklas Hörnedal, Nicoletta Carabba, Apollonas S. Matsoukas-Roubeas, and Adolfo del Campo, *"Ultimate Speed Limits to the Growth of Operator Complexity"*, `arXiv:2202.05006v2` (published in *Communications Physics* **5**, 207 (2022), DOI `10.1038/s42005-022-00985-1`).

## Formalization Notes

This document records mathematical and typographical discrepancies identified in the compiled LaTeX source `KCbound.tex` (`arXiv:2202.05006v2`; published as *Commun. Phys.* **5**, 207 (2022), DOI `10.1038/s42005-022-00985-1`) during formalization in Lean 4. Every discrepancy below is minor and repairable: each has a formally verified counterexample on the paper's true carriers, a sharp mathematical repair, and complete downstream proofs in `Papers/arxiv_2202_05006/`.

1. **Asymptotic slope of Lanczos coefficients (`KCbound.tex:376`, `arXiv:2202.05006v2`)**
   - **Source text**: States that for $\alpha > 1$ and large $n$, $b_n = \sqrt{\frac{1}{4}\alpha n(n-1) + \frac{1}{2}\gamma n}$ captures linear growth $b_n = \sqrt{\alpha}\, n$.
   - **Clarification & repair**: Since $\sqrt{\frac{1}{4}\alpha n(n-1) + \frac{1}{2}\gamma n} / n \to \frac{\sqrt{\alpha}}{2}$ as $n \to \infty$, the asymptotic slope is $\frac{\sqrt{\alpha}}{2}$ rather than $\sqrt{\alpha}$ (a factor of $1/2$).
   - **Lean verification**: `Papers.arxiv_2202_05006.erratum_asymptotic_slope_L376`.

2. **Fourth-order Taylor coefficient of $K(t)$ and deviation time $\tau_{\mathrm{d}}$ (`KCbound.tex:385, 388`, Eq. `\eqref{tbreak}`, `arXiv:2202.05006v2`)**
   - **Source text**: Gives $K(t) = b_1^2 t^2 + \frac{1}{6} b_1^2(2b_2^2 - b_1^2) t^4 + O(t^6)$ (`KCbound.tex:385`) and $\tau_{\mathrm{d}} = \sqrt{\frac{\frac{2}{3} b_1^2(2b_2^2 - b_1^2)}{\frac{1}{20} b_1^2(b_1^2 + b_2^2) - \frac{1}{5} b_2^2(b_1^2 + b_2^2 + b_3^2) + \frac{1}{2} b_2^2 b_3^2}}$ (`KCbound.tex:388`).
   - **Clarification & repair**:
     - Direct Taylor expansion of $K(t) = \langle \mathcal{O}_0 | e^{-it\mathcal{L}} \mathcal{K} e^{it\mathcal{L}} | \mathcal{O}_0 \rangle$ gives $K^{(4)}(0) = 4 b_1^2(b_2^2 - 2b_1^2)$, so the $t^4$ coefficient of $K(t)$ is $\frac{1}{6} b_1^2(b_2^2 - 2b_1^2)$ (and the $t^3$ coefficient of $\partial_t K(t)$ is $\frac{2}{3} b_1^2(b_2^2 - 2b_1^2)$). On the two-level $\mathrm{SU}(2)$ model ($D = 2, b_1 = 1, b_2 = 0$, where $K(t) = \sin^2 t$), $[t^4]K = -1/3 \neq -1/6$; on the Heisenberg–Weyl model ($b_n = \sqrt{n}$, where $K(t) = t^2$), $[t^4]K = 0 \neq 1/2$.
     - Similarly, $K^{(6)}(0) = b_1^2(32 b_1^4 + 4 b_1^2 b_2^2 - 28 b_2^4 + 12 b_2^2 b_3^2)$, so the $t^5$ coefficient of $\partial_t K(t)$ is $\frac{b_1^2}{30}(8 b_1^4 + b_1^2 b_2^2 - 7 b_2^4 + 3 b_2^2 b_3^2)$ (missing an overall $b_1^2$ factor and having different numerical coefficients in Eq. `\eqref{tbreak}`; on Heisenberg–Weyl $b_n = \sqrt{n}$, Eq. `\eqref{tbreak}`'s denominator evaluates to $3/4 \neq 0$ even though $K(t) = t^2$ has zero $t^5$ derivative).
     - Equating the magnitudes of the repaired $t^3$ and $t^5$ coefficients of $\partial_t K(t)$ gives `repairedDeviationTime`.
   - **Lean verification**: `Papers.arxiv_2202_05006.iteratedDeriv_four_krylovComplexityFin`, `Papers.arxiv_2202_05006.iteratedDeriv_six_krylovComplexityFin`, `Papers.arxiv_2202_05006.repairedDeviationTime`, and `Papers.arxiv_2202_05006.erratum_t4_coeff_and_tbreak_L385_L388`.

3. **Differential of Krylov complexity on the unit sphere (`KCbound.tex:487`, `arXiv:2202.05006v2`)**
   - **Source text**: Writes $dK(\dot{\mathcal{A}}) = (\dot{\mathcal{A}} | \mathcal{A}) + (\mathcal{A} | \dot{\mathcal{A}})$, omitting the complexity operator $\mathcal{K}$.
   - **Clarification & repair**: Since $K(\mathcal{A}) = (\mathcal{A} | \mathcal{K}\mathcal{A})$ and $\mathcal{K}$ is self-adjoint, the differential is $dK_{\mathcal{A}}(\dot{\mathcal{A}}) = (\dot{\mathcal{A}} | \mathcal{K}\mathcal{A}) + (\mathcal{A} | \mathcal{K}\dot{\mathcal{A}}) = 2\,\mathrm{Re}(\mathcal{K}\mathcal{A} | \dot{\mathcal{A}})$, which yields the paper's gradient $\nabla K(\mathcal{A}) = 2(\mathcal{K} - \langle\mathcal{K}\rangle)\mathcal{A}$. The printed formula without $\mathcal{K}$ vanishes identically on the tangent space $T_{\mathcal{A}} S$.
   - **Lean verification**: `Papers.arxiv_2202_05006.complexityDiffFin`, `Papers.arxiv_2202_05006.complexityGradFin_unique`, and `Papers.arxiv_2202_05006.erratum_diff_missing_K_L487`.

4. **Sign of $\tilde{\mathcal{K}} = [\mathcal{L}, \mathcal{B}]$ and Heisenberg–Weyl commutator (`KCbound.tex:506, 531`, Eqs. `\eqref{Ktilde}`, `arXiv:2202.05006v2`)**
   - **Source text**: Writes $\tilde{\mathcal{K}} = 2[\mathcal{L}_+, \mathcal{L}_-] = 2\sum_{n=0}^{D-1}(b_{n+1}^2 - b_n^2)|\mathcal{O}_n)(\mathcal{O}_n|$ (`KCbound.tex:506`) and $[\mathcal{L}_+, \mathcal{L}_-] = \gamma \mathbb{1}$ when $\alpha = 0$ (`KCbound.tex:531`).
   - **Clarification & repair**: Since $\mathcal{L} = \mathcal{L}_+ + \mathcal{L}_-$ and $\mathcal{B} = \mathcal{L}_+ - \mathcal{L}_-$, we have $\tilde{\mathcal{K}} = [\mathcal{L}, \mathcal{B}] = 2[\mathcal{L}_-, \mathcal{L}_+] = -2[\mathcal{L}_+, \mathcal{L}_-] = 2\sum_{n=0}^{D-1}(b_{n+1}^2 - b_n^2)|\mathcal{O}_n)(\mathcal{O}_n|$. Consequently, when $\alpha = 0$ and $\tilde{\mathcal{K}} = \gamma \mathbb{1}$, we have $[\mathcal{L}_+, \mathcal{L}_-] = -\frac{\gamma}{2}\mathbb{1}$ (matching $[a, a^\dagger] = 1$ with $\gamma = 2\nu^2$ for $\mathcal{L}_+ = \nu a^\dagger, \mathcal{L}_- = \nu a$).
   - **Lean verification**: `Papers.arxiv_2202_05006.tildeKFin_eq_two_comm_lowering_raising`, `Papers.arxiv_2202_05006.tildeKFin_eq_neg_two_comm_raising_lowering`, `Papers.arxiv_2202_05006.commutatorOp_raising_lowering_of_alpha_zero`, `Papers.arxiv_2202_05006.commutatorOp_raising_lowering_inf_of_alpha_zero`, `Papers.arxiv_2202_05006.commutatorOp_raising_lowering_core_of_alpha_zero`, and `Papers.arxiv_2202_05006.erratum_Ktilde_sign_L506_and_HW_scalar_L531`.

5. **Additive constant convention in closure relation (`KCbound.tex:521, 523`, Eq. `\eqref{closure-condition}`, `arXiv:2202.05006v2`)**
   - **Source text**: Writes $2(b_{n+1}^2 - b_n^2) = \alpha n + 2\gamma$ (`KCbound.tex:521`) with $2b_1^2 = \alpha + 2\gamma$ (`KCbound.tex:523`), and simultaneously $\tilde{\mathcal{K}} = \alpha \mathcal{K} + \gamma \mathbb{1}$ (`KCbound.tex:529`).
   - **Clarification & repair**: Because $\tilde{\mathcal{K}}|\mathcal{O}_n) = 2(b_{n+1}^2 - b_n^2)|\mathcal{O}_n)$ and $(\alpha\mathcal{K} + \gamma\mathbb{1})|\mathcal{O}_n) = (\alpha n + \gamma)|\mathcal{O}_n)$ for all $n \ge 0$ (with $b_0 = 0$), consistency with $\tilde{\mathcal{K}} = \alpha\mathcal{K} + \gamma\mathbb{1}$ (and with `KCbound.tex:885`) requires $2(b_{n+1}^2 - b_n^2) = \alpha n + \gamma$ for all $n \ge 0$, so $2b_1^2 = \gamma$.
   - **Lean verification**: `Papers.arxiv_2202_05006.isComplexityAlgebraClosedFin_iff_isQuadraticLanczos`, `Papers.arxiv_2202_05006.isComplexityAlgebraClosedInf_iff_isQuadraticLanczos`, and `Papers.arxiv_2202_05006.erratum_closure_const_L521_L523`.

6. **Scaling parameter sign for $\alpha < 0$ (`KCbound.tex:541`, `arXiv:2202.05006v2`)**
   - **Source text**: Chooses real $\nu > 0$ such that $2\nu^2 = \alpha$ for both $\alpha < 0$ and $\alpha > 0$.
   - **Clarification & repair**: When $\alpha < 0$, $2\nu^2 = \alpha$ has no real solution; the positive real scaling is $2\nu^2 = |\alpha|$, i.e., $\nu = \sqrt{|\alpha|/2}$, which yields $[J_0, J_\pm] = \pm J_\pm$ for $\alpha < 0$ and $\mp J_\pm$ for $\alpha > 0$.
   - **Lean verification**: `Papers.arxiv_2202_05006.isSl2Triple_fin_of_neg`, `Papers.arxiv_2202_05006.isSl2Triple_of_complexity_pos`, and `Papers.arxiv_2202_05006.erratum_nu_sq_sign_L541`.

7. **Sign of $(\mathbb{L}^3)_{n+1,n}$ (`KCbound.tex:815`, `arXiv:2202.05006v2`)**
   - **Source text**: With $f(n) = (b_{n+2}^2 - b_{n+1}^2) - (b_{n+1}^2 - b_n^2)$, writes $(\mathbb{L}^3)_{n+1,n} = -(\mathbb{L}^3)_{n,n+1} = -2 b_{n+1} f(n)$.
   - **Clarification & repair**: Direct computation of $\mathbb{L}^3(\mathcal{K}) = [\mathcal{L}, -\tilde{\mathcal{K}}] = -[\mathcal{L}, \tilde{\mathcal{K}}]$ using Eq. `\eqref{commLK}` gives $(\mathbb{L}^3)_{n+1,n} = +2 b_{n+1} f(n)$ and $(\mathbb{L}^3)_{n,n+1} = -2 b_{n+1} f(n)$. (Note that $L(0, m) = 2 b_{m+1} b_{m+2} g(m)$ at `KCbound.tex:822` already uses the corrected sign.)
   - **Lean verification**: `Papers.arxiv_2202_05006.adKFin_three_inner`, `Papers.arxiv_2202_05006.adKFin_three_inner_super`, and `Papers.arxiv_2202_05006.erratum_L3_sign_L815`.

8. **Index range in Lemma for $L(n, m)$ (`KCbound.tex:824`, Lemma, `arXiv:2202.05006v2`)**
   - **Source text**: States the Lemma for $0 \le n \le D - 3$ and $0 \le m \le D - 1$ independently.
   - **Clarification & repair**: Since $L(n, m) = (\mathbb{L}^{n+4})_{n+m+2, m}$, the row index $n + m + 2$ must be strictly less than $D$, i.e., $n + m \le D - 3$ ($n + m + 3 \le D$). For example, at $D = 4, n = 1, m = 2$, $n \le D - 3$ and $m \le D - 1$ hold while $n + m + 2 = 5 \ge D$.
   - **Lean verification**: `Papers.arxiv_2202_05006.adKFin_eq_LRec` and `Papers.arxiv_2202_05006.erratum_lemma_index_bound_L824`.

9. **Nondegeneracy $b_j > 0$ in Proposition 2 and necessity (`KCbound.tex:863, 871`, `prop2`, `prop nec`, `arXiv:2202.05006v2`)**
   - **Source text**: States $L(n, 0) = 0 \ \forall\, 0 \le n \le D - 3 \Leftrightarrow g(n) = 0 \ \forall\, 0 \le n \le D - 3$ without explicitly stating $b_j > 0$ for $1 \le j < D$.
   - **Clarification & repair**: In Corollary 1, $L(n, 0)$ carries the prefactor $\prod_{j=1}^{2+n} b_j$; if an early Lanczos coefficient $b_j = 0$ ($1 \le j < D$) vanishes (so the Krylov space truncates early), $L(n, 0) = 0$ can hold while $g(0) \neq 0$. Under strict Lanczos nondegeneracy $b_j > 0$ for $1 \le j < D$ (`IsStrictLanczosSeq`), the equivalence holds cleanly.
   - **Lean verification**: `Papers.arxiv_2202_05006.LRec_zero_iff_gSeq_zero` and `Papers.arxiv_2202_05006.erratum_prop2_zero_bn_L863`.

10. **Lower index bound $n \ge 1$ in Lemma 2 (`KCbound.tex:896`, `lemma 2`, `arXiv:2202.05006v2`)**
    - **Source text**: States $\mathbb{L}^{2n} = (-1)^n \frac{1}{\alpha}(\sqrt{\alpha})^{2n}(\alpha\mathcal{K} + \gamma)$ without restricting $n \ge 1$.
    - **Clarification & repair**: At $n = 0$, $\mathbb{L}^0(\mathcal{K}) = \mathcal{K}$, whereas the formula gives $\mathcal{K} + \frac{\gamma}{\alpha}\mathbb{1} \neq \mathcal{K}$ whenever $\gamma \neq 0$. The identity holds for all $n \ge 1$.
    - **Lean verification**: `Papers.arxiv_2202_05006.lemma_2_even`, `Papers.arxiv_2202_05006.lemma_2_even_inf`, and `Papers.arxiv_2202_05006.erratum_lemma2_n_eq_zero_L896`.

11. **Missing $i$ and $t$ factors in back-evolved deviation equations (`KCbound.tex:921, 928`, `arXiv:2202.05006v2`)**
    - **Source text**: Writes $e^{-it\mathcal{L}}(\mathcal{K} - K)e^{it\mathcal{L}}|\mathcal{O}) = \frac{b_1}{\sqrt{\alpha}}\sinh\sqrt{\alpha}t\,|\mathcal{O}_1)$ at `KCbound.tex:921` (omitting $i$, which is present at line 916) and $= i b_1 |\mathcal{O}_1)$ at `KCbound.tex:928` (omitting $t$).
    - **Clarification & repair**: Retaining $i$ in Eq. (921) gives $i\frac{b_1}{\sqrt{\alpha}}\sinh(\sqrt{\alpha}t)\,|\mathcal{O}_1)$ (and $i\frac{b_1}{\sqrt{-\alpha}}\sin(\sqrt{-\alpha}t)\,|\mathcal{O}_1)$ for $\alpha < 0$), and retaining $t$ in Eq. (928) gives $i b_1 t\,|\mathcal{O}_1)$. In both cases the vector remains proportional to $|\mathcal{O}_1)$, so sufficiency for saturation holds untouched.
    - **Lean verification**: `Papers.arxiv_2202_05006.backEvolved_closed_fin`, `Papers.arxiv_2202_05006.deviation_eq_closedKernelScalar_inf`, and `Papers.arxiv_2202_05006.erratum_eq921_eq928_L921_L928`.

## Source & Attribution

- **Title**: *Ultimate Speed Limits to the Growth of Operator Complexity*
- **Author(s)**: Niklas Hörnedal, Nicoletta Carabba, Apollonas S. Matsoukas-Roubeas, Adolfo del Campo
- **Copyright**: Copyright © 2022 Niklas Hörnedal, Nicoletta Carabba, Apollonas S. Matsoukas-Roubeas, Adolfo del Campo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.05006 (`arXiv:2202.05006v2`); DOI: https://doi.org/10.1038/s42005-022-00985-1; Commun. Phys. 5, 207 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (including the [Formalization Notes](#formalization-notes) documented above) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Coverage

Every formalizable definition, construction, equation, lemma, proposition, theorem, and remark in the compiled LaTeX source (`KCbound.tex`, lines 1–944) is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), covering both finite-dimensional ($D < \infty$) and infinite-dimensional ($D = \infty$, via unbounded `LinearPMap` operators on $\ell^2(\mathbb{N}, \mathbb{C})$ and the dense invariant core `krylovCoreInf`) Krylov spaces.

1. **Krylov Dynamics, Lanczos Recursion & Thermal Inner Products** (`KrylovDefs.lean`, `KrylovInfDefs.lean`, `GenericAndErrata.lean`):
   - Finite-dimensional Krylov space `KrylovSpaceFin D := EuclideanSpace ℂ (Fin D)` and infinite-dimensional Krylov space `KrylovSpaceInf := lp (fun _ : ℕ ↦ ℂ) 2`.
   - Raising/lowering operators $\mathcal{L}_\pm$, tridiagonal Liouvillian $\mathcal{L} = \mathcal{L}_+ + \mathcal{L}_-$, conjugate operator $\mathcal{B} = \mathcal{L}_+ - \mathcal{L}_-$, complexity operator $\mathcal{K}$, and commutator $\tilde{\mathcal{K}} = [\mathcal{L}, \mathcal{B}]$, modeled as unbounded `LinearPMap`s in $D = \infty$.
   - Unitary evolution `evolveFin`, real amplitudes $\varphi_n(t)$, the amplitude ODE $\partial_t \varphi_n(t) = b_n \varphi_{n-1}(t) - b_{n+1} \varphi_{n+1}(t)$, and Krylov complexity $K(t) = \sum_n n |\varphi_n(t)|^2 = \langle \mathcal{O}(t) | \mathcal{K} \mathcal{O}(t) \rangle$.
   - Thermal Gibbs inner product $\langle A | B \rangle_\beta = \langle e^{\beta H/2} A^\dagger e^{-\beta H/2} B \rangle_\beta$ (`gibbsInner`), its Hilbert–Schmidt limit at $\beta = 0$, self-adjointness of $[H, \cdot]$, and vanishing of $\langle A | [H, A] \rangle_\beta$ for Hermitian $A$.

2. **Dispersion Bound & Mandelstam–Tamm Inequality** (`DispersionBound.lean`):
   - Domain-guarded Robertson–Schrödinger and Heisenberg uncertainty relations (`LinearPMap.robertson_schrodinger_uncertainty`, `LinearPMap.heisenberg_uncertainty`, and `LinearPMap.opStd` from `PaperLib.Analysis.UnboundedOperator.RobertsonSchrodinger`) and finite-dimensional counterparts (`robertson_schrodinger_krylov_fin`, `dispersion_uncertainty_fin`).
   - Exact expectation value $\langle \mathcal{L} \rangle_t = 0$ and dispersion $\Delta \mathcal{L} = b_1$.
   - Methods §1 identities: `commKL_fin` / `commKL_inf`, `anticommKL_fin` / `anticommKL_inf`, `complexityOpFin_liouvillianFin_eq_sum`, `inner_complexity_liouvillian_fin_eq` / `_inf_eq`, vanishing anticommutator $\langle \{\mathcal{K}, \mathcal{L}\} \rangle_t = 0$, and complexity rate $\langle [\mathcal{K}, \mathcal{L}] \rangle_t = -i \partial_t K(t)$.
   - Main dispersion bound $|\partial_t K(t)| \le 2 b_1 \Delta \mathcal{K}$ (`dispersion_bound_fin`, `dispersion_bound_inf`, `dispersion_bound_inf_of_hasDerivAt`) and Mandelstam–Tamm form $\tau_K b_1 \ge 1/2$ (`mandelstam_tamm_fin`, `mandelstam_tamm_inf`).

3. **Geometric Interpretation on the Krylov Unit Sphere** (`Geometry.lean`):
   - Euclidean metric $g(A, B) = \mathrm{Re}\langle A | B \rangle$ on the $2D$-dimensional real Krylov space, unit sphere $S$, and tangent space $T_A S$.
   - Repaired differential $dK_A(\dot{A}) = \langle \dot{A} | \mathcal{K} A \rangle + \langle A | \mathcal{K} \dot{A} \rangle$, unique Riemannian gradient $\nabla K(A) = 2(\mathcal{K} - K(A))A \in T_A S$ (`complexityGradFin_unique`), $\|\nabla K(t)\| = 2\Delta\mathcal{K}$, $\|\partial_t \mathcal{O}(t)\| = b_1$, and $\partial_t K(t) = g(\nabla K(t), \partial_t \mathcal{O}(t))$.
   - Saturation iff $\partial_t \mathcal{O}(t)$ and $\nabla K(t)$ are collinear (`dispersion_bound_saturated_iff_collinear`), automatic saturation at $t = 0$ (`dispersion_bound_saturated_at_zero`), proper inclusion of the unitary orbit $\{U^\dagger \mathcal{O} U\}$ inside $S$ (`exists_mem_unitSphere_not_mem_unitaryOrbit_fin_two`), and tangency of $\nabla K(\mathcal{O}(t))$ to the unitary orbit at $t = 0$ and whenever the bound is saturated (`map_complexityGradFin_mem_unitaryOrbitTangentSpace_of_saturated`).

4. **Complexity Algebra Closure & Exact Complexity ODE** (`ComplexityAlgebra.lean`, `ComplexityAlgebraInf.lean`):
   - Commutator identities $[\mathcal{L}, \tilde{\mathcal{K}}]$ and $[\mathcal{B}, \tilde{\mathcal{K}}]$ via second differences $f(n) = (b_{n+2}^2 - b_{n+1}^2) - (b_{n+1}^2 - b_n^2)$.
   - Closure characterization in both finite and infinite dimension: Lie closure of $\{\mathcal{L}, \mathcal{B}, \tilde{\mathcal{K}}\}$ (on `KrylovSpaceFin D` and on the dense invariant core `krylovCoreInf` via `commutator_tildeKCoreInf_mem_span_iff`) $\iff \tilde{\mathcal{K}} = \alpha\mathcal{K} + \gamma\mathbb{1}$ (`IsComplexityAlgebraClosedFin`, `IsComplexityAlgebraClosedInf`) $\iff 2(b_{n+1}^2 - b_n^2) = \alpha n + \gamma \iff b_n = \sqrt{\frac{1}{4}\alpha n(n-1) + \frac{1}{2}\gamma n}$ (`isComplexityAlgebraClosedFin_iff_isQuadraticLanczos`, `isComplexityAlgebraClosedInf_iff_isQuadraticLanczos`, `b_eq_sqrt_of_isQuadraticLanczos`).
   - Parameter constraints $\gamma > 0$, $\alpha = -\frac{2\gamma}{D-1} < 0$ for finite $D \ge 2$, and $\alpha \ge 0$ for $D = \infty$.
   - Reduction to $\mathfrak{su}(2)$ ($\alpha < 0$, `suTwoHomFin`), $\mathfrak{sl}(2, \mathbb{R})$ ($\alpha > 0$, `isSl2Triple_of_complexity_pos`, `slTwoRealHomOfClosed`, `slTwoRealHomOfClosedInf`, with nontrivial SYK witness `sykLanczos_one_one_core_witness`), and the Heisenberg–Weyl Lie algebra ($\alpha = 0$, `heisenbergHomOfClosedZero`, `heisenbergHomOfClosedZeroInf`), including the unbounded `LinearPMap` commutator $[\mathcal{L}_+, \mathcal{L}_-] = -\frac{\gamma}{2}\mathbb{1}$ (`commutatorOp_raising_lowering_inf_of_alpha_zero`) and nontrivial $\gamma > 0$ witness `hwLanczos_isComplexityAlgebraClosedInf_and_commutator` / `hwLanczos_one_core_witness`.
   - Second-order ODE $\partial_t^2 K(t) = \alpha K(t) + \gamma$ with $K(0) = \partial_t K(0) = 0$ and unique solutions $(D - 1)\sin^2(\omega t)$ ($\alpha < 0$), $\frac{2\gamma}{\alpha}\sinh^2(\frac{\sqrt{\alpha}}{2}t)$ ($\alpha > 0$), and $\frac{\gamma}{2} t^2$ ($\alpha = 0$).

5. **Equivalence Between Saturation and Closure (Supplementary Note 2)** (`Equivalence.lean`, `EquivalenceInf.lean`, `ModelsInf.lean`):
   - Finite-dimensional iterated Liouvillian commutators $\mathbb{L}^n(\mathcal{K}) = \mathrm{ad}_{\mathcal{L}}^n(\mathcal{K})$, band vanishing outside $|k| \le n + 1$ for $\mathbb{L}^{n+3}$ (`adKFin_band_zero`), and binomial expansion of $L(n, m) = (\mathbb{L}^{n+4})_{n+m+2, m}$ (`LRec_formula`, `LRec_zero_cor`), together with core counterparts `adKCoreInf` on `krylovCoreInf`.
   - Necessity in both finite and infinite dimensions: `prop1_fin` and `prop1_inf` / `prop1_inf_of_hasDerivAt` (saturation $\implies L(n, 0) = 0$), `LRec_zero_iff_gSeq_zero`, `prop_nec_fin`, and `prop_nec_inf` / `prop_nec_inf_of_hasDerivAt` (derived directly from dispersion-bound saturation on `KrylovSpaceInf`, alongside `isQuadraticLanczos_of_LRec_zero_inf`).
   - Lemma 2 & forward deviation: `lemma_2_even`, `lemma_2_odd`, `lemma_2_alpha_zero` (finite $D$) and `lemma_2_even_inf`, `lemma_2_odd_inf`, `lemma_2_alpha_zero_inf` (with nontrivial $\gamma = 2 > 0$ witness `lemma_2_alpha_zero_hwLanczos_one_witness`), `backEvolved_closed_fin`, `deviation_eq_closedKernelScalar_inf`, and Carleman-type trajectory uniqueness `isKrylovTrajectoryInf_unique` under linear Lanczos growth.
   - Sufficiency, TFAE equivalence, and Remarks 1–2: `prop_suff_fin`, `prop_suff_inf`, `prop_suff_inf_with_norm`, `prop_suff_inf_forall`, three-way TFAE `equivalence_theorem_fin` and infinite-dimensional TFAE theorems `equivalence_theorem_inf`, `equivalence_theorem_inf_with_span` (4-way including two-bracket Lie-span closure on `krylovCoreInf`), `equivalence_theorem_inf_of_trajectory`, and Remarks 1–2 (`remark1_complexity_of_saturated_fin`, `remark1_complexity_of_saturated_inf`, `remark2_bounds_of_isQuadraticLanczos`).

6. **Explicit Models (Supplementary Note 1)** (`ModelsFin.lean`, `ModelsInf.lean`):
   - Finite-dimensional $\mathrm{SU}(2)$ spin-$j$ model ($2j \in \mathbb{N}_+$, $D = 2j + 1$, $b_n = \nu\sqrt{n(2j + 1 - n)}$, $K(t) = 2j\sin^2(\nu t)$, $\Delta\mathcal{K}(t) = \sqrt{j/2}|\sin(2\nu t)|$), plus explicit single-qubit ($d = 2$) matrix realizations for $\mathcal{O}_0 = (\sigma_1 + \sigma_3)/\sqrt{2}$ ($D = 3, j = 1$) and $\mathcal{O}_0 = \sigma_1$ ($D = 2, j = 1/2$), and general $D = 3$ closure iff $b_1 = b_2$.
   - Infinite-dimensional Heisenberg–Weyl model in $\ell^2(\mathbb{N}, \mathbb{C})$ ($b_n = \nu\sqrt{n}$, $K(t) = (\Delta\mathcal{K})^2 = \nu^2 t^2$), demonstrating exact saturation without linear Lanczos growth.
   - Infinite-dimensional SYK / $\mathrm{SL}(2, \mathbb{R})$ family in $\ell^2(\mathbb{N}, \mathbb{C})$ ($b_n = \nu\sqrt{n(n - 1 + \eta)}$ for $\eta > 0$, $K(t) = \eta\sinh^2(\nu t)$, exact saturation, and $\nu = \eta = 1 \implies b_n = n$).

7. **Generic Systems & Formalization Notes** (`GenericAndErrata.lean`):
   - Taylor derivatives of $K(t)$ through 6th order at $t = 0$, universal saturation of the dispersion bound through 3rd order in $t$ (`dispersion_gap_vanishes_through_order_five`), $b_3$ obstruction (`exists_b_no_quadratic_match_through_three`), and repaired deviation time `repairedDeviationTime`. (Empirical $\mathrm{GOE}(32)$ random-matrix Monte Carlo plots in Fig. 2 illustrate the analytical deviation time $\tau_{\mathrm{d}}$.)
   - Explicit counterexample and repair theorems for all 11 minor discrepancies documented in `## Formalization Notes`.

## Module Structure

- `Papers/arxiv_2202_05006.lean` — Public umbrella re-exporting all modules below.
- `Papers/arxiv_2202_05006/KrylovDefs.lean` — Finite-dimensional Krylov space, ladder/Liouvillian operators, amplitudes, and complexity.
- `Papers/arxiv_2202_05006/KrylovInfDefs.lean` — Infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{C})$ Krylov space, unbounded `LinearPMap` operators, and trajectories.
- `Papers/arxiv_2202_05006/DispersionBound.lean` — Domain-guarded uncertainty relations, Methods §1 identities, dispersion bound, and Mandelstam–Tamm bound.
- `Papers/arxiv_2202_05006/Geometry.lean` — Unit-sphere Riemannian gradient, Cauchy–Schwarz saturation, and unitary-orbit tangency (Methods §2).
- `Papers/arxiv_2202_05006/ComplexityAlgebra.lean` — Finite-dimensional complexity algebra closure, $\mathfrak{su}(2)$/$\mathfrak{sl}(2,\mathbb{R})$/$\mathrm{HW}$ homomorphisms, and complexity ODE (Methods §3).
- `Papers/arxiv_2202_05006/ComplexityAlgebraInf.lean` — Infinite-dimensional complexity algebra closure, unbounded `[L_+, L_-] = -(γ/2) I` commutator at `α = 0`, dense invariant core `krylovCoreInf`, and $\mathfrak{sl}(2, \mathbb{R})$/$\mathrm{HW}$ core homomorphisms (Methods §3, $D = \infty$).
- `Papers/arxiv_2202_05006/Equivalence.lean` — Finite-dimensional necessity, sufficiency, TFAE equivalence, and remarks (Supplementary Note 2).
- `Papers/arxiv_2202_05006/EquivalenceInf.lean` — Infinite-dimensional Lemma 2 (`adKCoreInf`), Carleman trajectory uniqueness, forward deviation, necessity (`prop_nec_inf`, `prop1_inf`), TFAE equivalence, and Remark 1 (Supplementary Note 2, $D = \infty$).
- `Papers/arxiv_2202_05006/ModelsFin.lean` — Spin-$j$ $\mathrm{SU}(2)$ model and explicit single-qubit ($d = 2$) realizations (Supplementary Note 1).
- `Papers/arxiv_2202_05006/ModelsInf.lean` — Heisenberg–Weyl and SYK / $\mathrm{SL}(2, \mathbb{R})$ models in $\ell^2(\mathbb{N}, \mathbb{C})$ and infinite-dimensional sufficiency (Supplementary Note 1).
- `Papers/arxiv_2202_05006/GenericAndErrata.lean` — Gibbs thermal inner product, 6th-order Taylor expansion, third-order saturation, deviation time $\tau_{\mathrm{d}}$, and formalization notes counterexamples.
