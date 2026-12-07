# $\mu$-Hankel Operators on Compact Abelian Groups (`arXiv:2208.06215v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. R. Mirotin, *$\mu$-Hankel Operators on Compact Abelian Groups*, `arXiv:2208.06215v1` (`main.tex`, lines 1–858).

## Source & Attribution

- **Title**: *$\mu$-Hankel Operators on Compact Abelian Groups*
- **Author(s)**: A. R. Mirotin
- **Copyright**: Copyright © 2022 A. R. Mirotin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.06215 (`arXiv:2208.06215`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled definitions, remarks, lemmas, corollaries, theorems, and integral-operator examples (Examples 1–3) in `main.tex` up to `\end{document}` (`arXiv:2208.06215v1`; the `%`-commented sub-claim `(ii)` at `main.tex:203-207` is not part of the compiled document and is excluded). Five source statement discrepancies are documented alongside compiling counterexamples and repaired theorems in [Formalization Notes](#formalization-notes).
- **Namespace**: All paper-specific declarations live inside `namespace Papers.arxiv_2208_06215`.

## Supporting Shared Modules (`PaperLib`)

Reusable, paper-independent background and carriers are placed in `PaperLib/`:

- `PaperLib.Analysis.Fourier.CompactAbelianHardy`: Hardy spaces $H^2(G)$ and $H^2_-(G)$ on compact Abelian groups with linearly ordered duals, orthonormal character bases, shifts, translations, $H^\infty(G)$, and Helson–Lowdenslager bounded outer factorization.
- `PaperLib.Analysis.Fourier.CompactAbelianHankel`: Hankel operators `hankelOp G φ`, kernel characterization $\ker(H_\varphi) = H^\infty(G)$, the Nehari–Wang theorem ($\|H_\varphi\| = \mathrm{dist}_{L^\infty}(\varphi, H^\infty(G))$), and the Yan–Chen–Guo / Mirotin compactness criterion (`HasLeastPosChar G`).
- `PaperLib.Analysis.Fourier.HilbertInequality`: discrete unweighted and weighted $\ell^2$ Schur's tests, Hilbert's matrix inequality with sharp constant $\pi$, and boundedness of Hankel operators from $O((n + 1)^{-1})$ coefficient decay.
- `PaperLib.Analysis.Complex.HardySpace.CarlesonEmbedding`: disk Carleson $H^2$ embedding lifted to `TauCeti.HardySpace`, Cauchy–Schwarz bilinear `ComplexMeasure` bounds, and conjugation involution variants.

## Paper Module Map (`Papers/arxiv_2208_06215/`)

- [`../arxiv_2208_06215.lean`](Papers/arxiv_2208_06215/): Root umbrella module re-exporting all paper modules.
- [`Defs.lean`](Papers/arxiv_2208_06215/Defs.lean): Section 2 generalized semicharacters (`IsSemiCharacter`), trigonometric span `hardyTrigSpan`, $(\mu;\nu)$-/`\mu`-/`\nu`-Hankel predicates (`IsMuNuHankel`, `IsMuHankel`, `IsNuHankel`), density uniqueness, reduction `isMuNuHankel_iff_isMuHankel_div`, rank-one identities, and Definition 2 (`def2_literal_counterexample`, `def2RepairedHankel`).
- [`CircleBridge.lean`](Papers/arxiv_2208_06215/CircleBridge.lean): Scoped standard integer order on `PontryaginDual Circle`, isometric bridge between `Circle` and `UnitAddCircle` (`circleL2Equiv`, `circleHardyEquiv`, `circleNegHardyEquiv`), flip operator `circleFlip`, and disk/anti-disk extensions (`circleDiskFunction`, `circleAntiDiskFunction`).
- [`Boundedness.lean`](Papers/arxiv_2208_06215/Boundedness.lean): Section 3.1 Remark 1 (`memLp_two_of_isMuHankelOnSpan`, `countable_support_of_isMuHankelOnSpan`), `thm01` (`thm01_iff`, `thm01_extend`, `thm01_unique`, `thm01`), and Theorem 1 (`IsMuHankelEq`, `thm1`).
- [`Unimodular.lean`](Papers/arxiv_2208_06215/Unimodular.lean): Section 3.2 Pontryagin evaluation (`exists_eval_eq_of_compact`, `exists_char_eq_of_isSemiCharacter_norm_one`), Theorem 2 (`thm2_repaired`, `thm2_necessity`, `thm2_sufficiency`, `thm2_norm_eq`, `thm2_literal_counterexample`, `thm2_circle_witness`), and Corollary 1 (`cor1`).
- [`NonUnimodularSubcritical.lean`](Papers/arxiv_2208_06215/NonUnimodularSubcritical.lean): Section 3.3 subcritical case (`lem1`, `lemeq1`, `thm3_necessity`, `thm3_sufficiency`, `thm3_sufficiency_of_hasSum`), nuclearity in `TauCeti.nuclearOperators`, and norm bound $\|A\| \le \|\varphi_0\| / (1 - |q|)$.
- [`NonUnimodularSupercritical.lean`](Papers/arxiv_2208_06215/NonUnimodularSupercritical.lean): Section 3.3 supercritical case (`lemeq2`, `thm4_necessity`, `thm4_sufficiency`, `thm4_sufficiency_of_hasSum`), range inclusion in $H^2(\overline{\chi_1})$, support of $a$ in $X_+^i \setminus \{\chi_0\}$, nuclearity, and norm bound $\|A\| \le |q| \|\psi_1\| / (|q| - 1)$.
- [`ExampleOne.lean`](Papers/arxiv_2208_06215/ExampleOne.lean): Section 3.5 Example 1 (`|q| < 1`) disk moments `diskMoment`, integral operator `example1OpA`, norm bound and nuclearity, flipped operator `example1JA` and trace formula `operatorTrace_example1JA`, repaired adjoint `example1AdjointB + example1AdjointC = example1OpA.adjoint` (`example1AdjointB_add_example1AdjointC_eq_adjoint`), Hilbert–Schmidt property, and literal counterexamples (`example1_phin_literal_counterexample`, `example1_adjoint_literal_counterexample`).
- [`ExampleTwo.lean`](Papers/arxiv_2208_06215/ExampleTwo.lean): Section 3.5 Example 2 (`|q| = 1`) factorization `example2_op_factorization`, Szegő vectors `szegoVec`, bounded Hankel existence `exists_circleGamma_of_fourier_bound`, and almost-everywhere Cauchy integral representations (`example2_gamma_integral_rep_ae`, `example2_hankel_integral_rep_ae`, `example2_op_integral_rep_ae`).
- [`ExampleTwoApplications.lean`](Papers/arxiv_2208_06215/ExampleTwoApplications.lean): Widom's theorem on `(-1, 1)` (`example2_widom_iff`, `example2_widom_tfae`), Carleson sufficiency (`example2_carleson_sufficiency`), and Dirac non-vacuity witnesses (`example2_nonvacuity_dirac_carleson`, `example2_nonvacuity_dirac_widom`).
- [`NuHankel.lean`](Papers/arxiv_2208_06215/NuHankel.lean): Section 4 dual Hankel equation (`IsNuHankelEq`, `thm_eq_nu`), Remark 2 $(\mu;\nu)$-Hankel and $\nu$-Hankel corollaries (`remark2_muNu_subcritical`, `remark2_muNu_supercritical`, `remark2_nu_supercritical`, `remark2_nu_subcritical`), and Theorem `Bdd:nu` (`thmBddNu_literal_counterexample`, `thmBddNu_repaired`).
- [`ExampleThree.lean`](Papers/arxiv_2208_06215/ExampleThree.lean): Example 3 (`|q| > 1`) closed-disk moments `closedDiskMoment`, span operators `example3OpBSpan` and `example3JBSpan`, boundedness iff $\gamma \in \ell^2$ (`example3OpB_extend_iff`, `example3JB_extend_iff`), norm bounds (`norm_example3OpB_le`, `norm_example3JB_le`), nuclearity, trace formula `operatorTrace_example3JB`, and Dirac non-vacuity witness (`example3_nonvacuity_witness`).

## Formalization Notes

This document records five literal statement discrepancies encountered in the compiled text of A. R. Mirotin, *$\mu$-Hankel Operators on Compact Abelian Groups* (`arXiv:2208.06215v1`, `main.tex`), together with Lean 4 counterexamples constructed on canonical Hardy spaces under the paper's standing assumptions and the corresponding repaired statements.

### 1. Definition 2 (`def2`, `main.tex:146-152`): `P_+` instead of `P_-`

- **Compiled source**: `Definition 2` defines $H_\varphi : H^2(G) \to H^2_-(G)$ by $H_\varphi f = P_+(\varphi f)$.
- **Discrepancy**: $P_+$ is the orthogonal projection onto $H^2(G) = (H^2_-(G))^\perp$, whereas $H^2_-(G)$ is its orthogonal complement. Projecting $P_+(\varphi f)$ onto $H^2_-(G)$ vanishes identically for every $\varphi \in L^\infty(G)$ (`projMinus_def2LiteralHankel_eq_zero`), rather than yielding a Hankel operator into $H^2_-(G)$.
- **Counterexample (`Defs.lean`)**: `def2_literal_counterexample` constructs the standard integer dual order on `Circle` with $\varphi(z) = z^{-1}$ (`charToLinfty (PontryaginDual.zpowHom (-1))`) and $f = 1 \in H^2(\mathbb{T})$, showing `projMinus Circle (def2LiteralHankel Circle φ f) = 0` while `projMinus Circle (Lp.multiplicationOperator φ f.1) ≠ 0`.
- **Repaired form**: `def2RepairedHankel` (`Defs.lean`) and `CompactAbelianHardy.hankelOp` (`PaperLib/Analysis/Fourier/CompactAbelianHankel.lean`) define $H_\varphi f = P_-(\varphi f)$, matching the Fourier matrix entries and Hankel equation used throughout the paper.

### 2. Theorem 2 (`thm2`, `main.tex:260-264`): Missing Character-Compatibility Condition

- **Compiled source**: `Theorem 2` asserts that when $|\mu(\chi)| = 1$ for all $\chi \in X_+$, an operator $A : H^2(G) \to H^2_-(G)$ is bounded and $\mu$-Hankel if and only if $A = H_\varphi U$ for some translation $U f(x) = f(g x)$ ($g \in G$) and some $\varphi \in L^\infty(G)$.
- **Discrepancy**: While necessity holds and yields $g \in G$ satisfying $\chi(g) = \mu(\chi)$ on $X_+$, the literal "if" direction omits the compatibility condition $\chi(g) = \mu(\chi)$ for $\chi \in X_+$. Without it, $S_\chi U = \chi(g)^{-1} U S_\chi$ need not match $\mu(\chi)^{-1} U S_\chi$ (needed at `main.tex:285`).
- **Counterexample (`Unimodular.lean`)**: `thm2_literal_counterexample` takes $G = \mathbb{T}$ (`Circle`), $\mu \equiv 1$, $g = -1$, and $\varphi(z) = z^{-2}$, showing that $A = H_\varphi \circ T_{-1}$ is not $\mu$-Hankel for any symbol $a$ (its $(1, \chi_0)$ and $(0, \chi_1)$ entries equal $1$ and $-1$, contradicting $\mu$-Hankel consistency).
- **Repaired form**: `thm2_sufficiency` and `thm2_repaired` (`Unimodular.lean`) add the hypothesis $\forall \chi \in \widehat{G}_+,\, \chi(g) = \mu(\chi)$.

### 3. Example 1 (`main.tex:565-568`): Formula for $\varphi_n(z)$

- **Compiled source**: `main.tex:567` writes
  $$\varphi_n(z) = \sum_{n=0}^\infty \gamma_{n+j-1}\overline{z}^j = \int_{\mathbb{D}} \frac{\zeta^{n-1}}{1 - \overline{z}\zeta}\,d\sigma(\zeta).$$
- **Discrepancy**: With $X_- = \{\overline{\chi_j} : j \ge 1\}$ (`main.tex:526`) and $\langle \varphi_n, \overline{\chi_j} \rangle = \gamma_{n+j-1}$ (`main.tex:565`), the index variable of the sum is $j \ge 1$ (shifting to $m = j - 1 \ge 0$, i.e., $\sum_{m=0}^\infty \gamma_{n+m}\overline{z}^{m+1}$), and summing the geometric series yields the integrand $\frac{\zeta^n \overline{z}}{1 - \overline{z}\zeta}$ rather than $\frac{\zeta^{n-1}}{1 - \overline{z}\zeta}$ (which also avoids $\zeta^{-1}$ at $n = 0$).
- **Counterexample (`ExampleOne.lean`)**: `example1_phin_literal_counterexample` takes $q = 1/2$, $\sigma = \delta_{1/2}$, $n = 1$, and $z = 1$, where the literal integral $\int_{\mathbb{D}} \frac{\zeta^{n-1}}{1 - \overline{z}\zeta}\,d\sigma(\zeta)$ evaluates to $2$, whereas both the Fourier series and the repaired integral $\int_{\mathbb{D}} \frac{\zeta^n \overline{z}}{1 - \overline{z}\zeta}\,d\sigma(\zeta)$ evaluate to $1$.
- **Repaired form**: `circleAntiDiskFunction_example1Phi`, `hasSum_example1Phi_boundary`, and `coeFn_example1Phi` (`ExampleOne.lean`) establish the exact disk and boundary representations with kernel $\zeta^n \overline{z} / (1 - \overline{z}\zeta)$.

### 4. Example 1 (`main.tex:589-595, 622-634`): Rank-One Adjoint Term $C$

- **Compiled source**: `main.tex:589-595` writes $\mathbf{A}^* = B + C$ with
  $$Cg(z) = \left(\int_{\mathbb{D}} \frac{g(q\zeta)}{\overline{q\zeta}}\,d\overline{\sigma}(\zeta)\right)\chi_0(z),$$
  and `main.tex:627` evaluates $\langle \chi_0, C\overline{\chi_j} \rangle = q^{j-1}\gamma_{j-1}$ ($j \ge 1$).
- **Discrepancy**: Comparing with `main.tex:556` at $k = 0$ gives $\langle \mathbf{A}\chi_0, \overline{\chi_j} \rangle = q^0 \gamma_{j-1} = \gamma_{j-1}$, whereas $\langle \chi_0, (B+C)\overline{\chi_j} \rangle = q^{j-1}\gamma_{j-1}$, which differs from $\gamma_{j-1}$ whenever $j \ge 2$, $|q| < 1$, and $\gamma_{j-1} \ne 0$. Evaluating $g(\zeta)/\overline{\zeta} = (Jg)(\overline{\zeta})$ instead of $g(q\zeta)/\overline{q\zeta}$ removes the spurious factor $q^{j-1}$.
- **Counterexample (`ExampleOne.lean`)**: `example1_adjoint_literal_counterexample` takes $q = 1/2$ and $\sigma = \delta_{1/2}$ and compares against `example1AdjointCLiteral`, showing that the `(0, 1)` matrix entry of `example1AdjointB + example1AdjointCLiteral` (pairing $\chi_0$ with $\overline{\chi_2}$) is $1/4$ while that of `example1OpA.adjoint` is $1/2$.
- **Repaired form**: `example1AdjointC` integrates `(circleHardyEquiv (circleFlip g)).diskFunction (star ζ)` against `conjComplexMeasure σ`, and `example1AdjointB_add_example1AdjointC_eq_adjoint` proves `example1AdjointB + example1AdjointC = ContinuousLinearMap.adjoint example1OpA` together with its Hilbert–Schmidt property (`isHilbertSchmidt_example1Adjoint`).

### 5. Theorem `Bdd:nu` (`main.tex:694-700`): Missing Nonvanishing Hypothesis $\nu(\chi_1) \ne 0$ (and Symbol Domain)

- **Compiled source**: `Theorem Bdd:nu` assumes only that $X$ has a least positive element $\chi_1$ and $\nu \in \ell^2(X_+)$, and states that a $\nu$-Hankel operator $B_{\nu,a}$ extends to a bounded operator $H^2(G) \to H^2_-(G)$ if and only if $a \in \ell^2(X_+)$, with bound $\|B_{\nu,a}\| \le \|\nu\|_{\ell^2(X_+\setminus\{\chi_0\})}\|a\|_{\ell^2(X_+\setminus\{\chi_0\})}$.
- **Discrepancy**: The necessity proof (`main.tex:707-709`) divides by $\nu(\chi_1)$ to deduce $a \in \ell^2(X_+ \setminus \{\chi_0\})$ from $\langle B_{\nu,a}^* \overline{\chi_1}, \chi \rangle = \overline{\nu(\chi_1) a(\chi\chi_1)}$. When $\nu(\chi_1) = 0$, the necessity direction fails even for $B = 0$. Note also that the symbol $a$ is defined on $X_+ \setminus \{\chi_0\}$ (`def3`, `main.tex:159`), matching the domain $X_+ \setminus \{\chi_0\}$ appearing in the proof and norm bound rather than $X_+$.
- **Counterexample (`NuHankel.lean`)**: `thmBddNu_literal_counterexample` sets $G = \mathbb{T}$ (`Circle`), $\nu(\chi) = \mathbf{1}_{\chi = 1}$, $a \equiv 1$, and $B = 0$, proving `IsSemiCharacter ν`, `Memℓp ν 2`, `IsNuHankel ν a B`, $\nu(\chi_1) = 0$, and $\neg\,\mathrm{Mem}\ell^2(a)$.
- **Repaired form**: `thmBddNu_iff`, `thmBddNu_extend`, `thmBddNu_unique`, and `thmBddNu_repaired` (`NuHankel.lean`) add `ν (posCharOfLeast hχ₁) ≠ 0` and prove the equivalence $a \in \ell^2(\widehat{G}_+ \setminus \{1\})$ together with the norm estimate $\|B\| \le \|\nu\|_{\ell^2(\widehat{G}_+ \setminus \{1\})} \|a\|_{\ell^2(\widehat{G}_+ \setminus \{1\})}$.
