# Formalization of `arXiv:2210.04336v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Product-type operators between minimal Möbius invariant spaces and Zygmund type spaces** by Mostafa Hassanlou, Ebrahim Abbasi, Mehdi Kanani Arpatapeh, and Sepideh Nasresfahani (`arXiv:2210.04336v1`).

All definitions, intermediate lemmas, boundedness characterizations, essential-norm estimates, compactness characterizations, specializations, counterexamples and sharp repairs for two minor source discrepancies (see [Formalization Notes](#formalization-notes)), and joint non-vacuity witnesses are formalized unconditionally under standard Lean axioms in `namespace Papers.arxiv_2210_04336`.

## Source & Attribution

- **Title**: *Product-type operators between minimal M\"{o}bius invariant spaces and Zygmund type spaces*
- **Author(s)**: Mostafa Hassanlou, Ebrahim Abbasi, Mehdi Kanani Arpatapeh, Sepideh Nasresfahani
- **Copyright**: Copyright © 2022 Mostafa Hassanlou, Ebrahim Abbasi, Mehdi Kanani Arpatapeh, Sepideh Nasresfahani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.04336 (`arXiv:2210.04336v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Built directly on shared Banach-space and operator-theory carriers:
  - `Complex.DiskBergmanSpace 1`, `Complex.DiskDirichletSpace 1`, and `Complex.DiskBlochSpace` duality (`PaperLib.Analysis.Complex.DiskSpace.*`) for the minimal Möbius-invariant space $B_1$ (`MinimalMoebiusSpace`) with norm $\|f\|_{B_1} = |f(0)| + |f'(0)| + \int_{\mathbb{D}} |f''(z)|\,dA(z)$.
  - `Complex.DiskGrowthSpace α` (`PaperLib.Analysis.Complex.WeightedBanach.Basic`) for the Zygmund-type space $\mathcal{Z}_\alpha$ (`ZygmundSpace α`) with norm $\|f\|_{\mathcal{Z}_\alpha} = |f(0)| + |f'(0)| + \sup_{z \in \mathbb{D}} (1 - |z|^2)^\alpha |f''(z)|$.
  - `Complex.diskMoebius` (`PaperLib.Analysis.Complex.WeightedBanach.MoebiusKernels`) for the atomic Möbius representation predicate `MinimalMoebiusSpace.HasMoebiusAtomicRep`, the atomic infimum norm `MinimalMoebiusSpace.moebiusAtomicNorm`, and the Banach-space equivalence `AtomicMoebiusSpace ≃L[ℂ] MinimalMoebiusSpace` (`MoebiusAtomic.lean`, proving the norm equivalence in Eq. (2) at `main.tex:109-117` along with operator transfer for boundedness, essential norm, and compactness).
  - `ContinuousLinearMap.essentialNorm` (`PaperLib.Analysis.Fredholm.CalkinAlgebra`) for $\|T\|_e = \inf \{ \|T - K\| : K \text{ compact} \}$.
- **Discrepancies & Repairs**: Two localized discrepancies in `arXiv:2210.04336v1` (Lemma 2.3's 3-term formula and Theorem 3.3's omitted weight $(1 - |z|^2)^\alpha$ on the first $\limsup$) are documented in [Formalization Notes](#formalization-notes) with formalized counterexamples and sharp repairs; all downstream results hold unconditionally.

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2210_04336/Defs.lean) | Section 1 (`main.tex:86-117`) | `MinimalMoebiusSpace`, `MinimalMoebiusSpace.HasMoebiusAtomicRep`, `MinimalMoebiusSpace.moebiusAtomicNorm`, `ZygmundSpace`, `SatisfiesZygmundBound`, `zygmundSeminorm`, `zygmundNorm` |
| [`Operators.lean`](Papers/arxiv_2210_04336/Operators.lean) | Sections 1–2 (`main.tex:118-134, 194-210`) | `genStevicSharmaFun`, `stevicSharmaFun`, `IsBoundedGenStevicSharma`, `genStevicSharmaCLM`, `indexSetQ`, `coeffI`, `coeffM2`, `coeffM1`, `deriv_genStevicSharmaFun_zero`, `iteratedDeriv_two_genStevicSharmaFun_eq_sum_indexSetQ` |
| [`MoebiusAtomicCore.lean`](Papers/arxiv_2210_04336/MoebiusAtomicCore.lean) | Section 1 (`main.tex:109-117`) | `MinimalMoebiusSpace.diskMoebiusAtom`, `MinimalMoebiusSpace.norm_diskMoebiusAtom_le`, `MinimalMoebiusSpace.finAtomicCost`, `MinimalMoebiusSpace.finAtomicEval`, `MinimalMoebiusSpace.bergmanKernelB1`, `MinimalMoebiusSpace.bergmanKernelB1Ext` |
| [`MoebiusAtomicApprox.lean`](Papers/arxiv_2210_04336/MoebiusAtomicApprox.lean) | Section 1 (`main.tex:109-117`) | `MinimalMoebiusSpace.exists_approx_bergmanKernelB1`, `MinimalMoebiusSpace.sub_taylor_one_eq_bochner_integral` |
| [`MoebiusAtomic.lean`](Papers/arxiv_2210_04336/MoebiusAtomic.lean) | Section 1 (`main.tex:109-117`) | `MinimalMoebiusSpace.hasMoebiusAtomicRep_iff_mem_minimalMoebiusSpace`, `MinimalMoebiusSpace.norm_equiv_moebiusAtomicNorm`, `MinimalMoebiusSpace.moebiusAtomicNorm_equiv_norm`, `AtomicMoebiusSpace`, `AtomicMoebiusSpace.toMinimalMoebiusSpace`, `isBoundedGenStevicSharma_atomic_iff`, `essentialNorm_genStevicSharmaAtomicCLM_equiv`, `isCompactOperator_genStevicSharmaAtomicCLM_iff` |
| [`TestFunctions.lean`](Papers/arxiv_2210_04336/TestFunctions.lean) | Section 2 (`main.tex:156-190`) | `lemma_2_1`, `lemma_2_2`, `lemma_2_3_three_term_counterexample`, `lemma_2_3_block_first`, `lemma_2_3_block_second`, `lemma_2_3`, `lemma_2_4` |
| [`Boundedness.lean`](Papers/arxiv_2210_04336/Boundedness.lean) | Section 2 (`main.tex:211-314`) | `theorem_2_5_Icc`, `theorem_2_6`, `theorem_2_7`, `section2_boundedness_nonvacuous` |
| [`BoundednessLiteral.lean`](Papers/arxiv_2210_04336/BoundednessLiteral.lean) | Section 2 (`main.tex:211-223`) | `theorem_2_5` (exact literal `j ∈ Q` formulation via Gamma-moment invertibility) |
| [`RadialDilation.lean`](Papers/arxiv_2210_04336/RadialDilation.lean) | Section 3 (`main.tex:351-378`) | `MinimalMoebiusSpace.radDil`, `MinimalMoebiusSpace.norm_radDil_le`, `MinimalMoebiusSpace.isCompactOperator_radDil`, `MinimalMoebiusSpace.norm_iteratedDeriv_sub_radDil_le` |
| [`EssentialNormEngine.lean`](Papers/arxiv_2210_04336/EssentialNormEngine.lean) | Section 3 (`main.tex:318-410`) | `diskLimsup`, `phiLimsup`, `boundaryLimsupE`, `boundaryLimsupCoeff`, `boundaryLimsupF`, lower/upper essential-norm engines |
| [`EssentialNorm.lean`](Papers/arxiv_2210_04336/EssentialNorm.lean) | Section 3 (`main.tex:320-445`) | `theorem_3_1`, `theorem_3_2`, `theorem_3_3`, `theorem_3_3_unweighted_counterexample`, `theorem_3_3_unweighted_not_equiv`, `corollary_3_4`, `corollary_3_4_m2`, `corollary_3_4_m1`, `remark_3_5_weightedComposition`, `remark_3_5_genWeightedComposition`, `section3_compact_nonvacuous`, `section3_noncompact_nonvacuous` |

## Theorem Correspondence

| Paper Result (`main.tex`) | Lean Declaration | Notes |
| --- | --- | --- |
| Eq. (2) / $B_1$ Norm Equivalence (L109–117) | `Papers.arxiv_2210_04336.MinimalMoebiusSpace.norm_equiv_moebiusAtomicNorm`, `Papers.arxiv_2210_04336.AtomicMoebiusSpace.toMinimalMoebiusSpace` | Two-sided equivalence between the atomic Möbius infimum norm and Eq. (2)'s integral norm, plus operator transfer |
| Lemma 2.1 (L162–165) | `Papers.arxiv_2210_04336.lemma_2_1` | Proved via Bergman–Bloch duality and Cauchy estimates |
| Lemma 2.2 (L167–173) | `Papers.arxiv_2210_04336.lemma_2_2` | Uniform $B_1$-norm bound and compact uniform convergence to $0$ |
| Lemma 2.3 (L175–184) | `Papers.arxiv_2210_04336.lemma_2_3` | 6-term repair (`lemma_2_3_three_term_counterexample` refutes 3-term claim; `lemma_2_3_block_first`/`second` prove block-local 3-term versions) |
| Lemma 2.4 (L185–189) | `Papers.arxiv_2210_04336.lemma_2_4` | Interpolation test functions for $m \in \{1, 2\}$ (and all $m \in \mathbb{N}$) |
| Theorem 2.5 (L211–223) | `Papers.arxiv_2210_04336.theorem_2_5` & `theorem_2_5_Icc` | Both exact literal `j ∈ Q` form and `j ∈ {1, ..., 6}` variant proved for all $\alpha \in \mathbb{R}$ |
| Theorem 2.6 (L282–297) | `Papers.arxiv_2210_04336.theorem_2_6` | Boundedness for $m = 2$, proved for all $\alpha \in \mathbb{R}$ |
| Theorem 2.7 (L299–314) | `Papers.arxiv_2210_04336.theorem_2_7` | Boundedness for $m = 1$, proved for all $\alpha \in \mathbb{R}$ |
| Theorem 3.1 (L320–325) | `Papers.arxiv_2210_04336.theorem_3_1` | Essential norm equivalence for $m > 2$ with universal constants depending only on $m$ |
| Theorem 3.2 (L413–420) | `Papers.arxiv_2210_04336.theorem_3_2` | Essential norm equivalence for $m = 2$ with universal constants |
| Theorem 3.3 (L421–428) | `Papers.arxiv_2210_04336.theorem_3_3` | Sharp repair restoring $(1 - |z|^2)^\alpha$; unweighted literal form refuted by `theorem_3_3_unweighted_counterexample` |
| Corollary 3.4 (L430–442) | `Papers.arxiv_2210_04336.corollary_3_4`, `corollary_3_4_m2`, `corollary_3_4_m1` | Compactness characterizations for $m > 2$, $m = 2$, and $m = 1$ |
| Remark 3.5 (L443–445) | `Papers.arxiv_2210_04336.remark_3_5_weightedComposition`, `remark_3_5_genWeightedComposition` | Specializations to $v = 0$ ($u C_\varphi$) and $u = 0$ ($D^m_{\varphi,v}$) |

## Formalization Notes

This file records verified mathematical discrepancies in the compiled LaTeX source of Mostafa
Hassanlou, Ebrahim Abbasi, Mehdi Kanani Arpatapeh, and Sepideh Nasresfahani, *"Product-type
operators between minimal Möbius invariant spaces and Zygmund type spaces"*
(`arXiv:2210.04336v1`, `main.tex`), together with the corresponding
counterexamples and sharp repairs proved under standard Lean axioms in
`Papers/arxiv_2210_04336/`.

### 1. Lemma 2.3 (`main.tex:175-184`, `arXiv:2210.04336v1`)

- **Compiled statement**: For $m \in \mathbb{N} \setminus \{1, 2\}$, $0 \ne a \in \mathbb{D}$,
  and $i, k \in \mathfrak{Q} = \{0, 1, 2, m, m + 1, m + 2\}$, the lemma states that there exists
  $g_{i,a} \in B_1$ with
  $$g_{i,a}^{(k)}(a) = \frac{\delta_{i,k}\overline{a}^k}{(1 - |a|^2)^k}$$
  given for $i \in \{0, 1, 2\}$ by a 3-term linear combination
  $g_{i,a}(z) = \sum_{j=1}^3 c_j^i f_{j,a}(z)$ and for $i \in \{m, m + 1, m + 2\}$ by
  $g_{i,a}(z) = \sum_{j=m+1}^{m+3} c_j^i f_{j,a}(z)$, where $c_j^i$ is independent of $a$.
- **Discrepancy**: Three free coefficients cannot simultaneously satisfy all six Kronecker-delta
  derivative conditions across $k \in \mathfrak{Q}$. Specifically, for $i = 0$ and any $m > 2$
  and $0 \ne a \in \mathbb{D}$, the three equations $k \in \{0, 1, 2\}$ uniquely force
  $(c_1, c_2, c_3) = (3, -3, 1)$, for which the $m$-th derivative at $a$ equals
  $$g^{(m)}(a) = m!\,\frac{(m - 1)(m - 2)}{2}\,\frac{\overline{a}^m}{(1 - |a|^2)^m} \ne 0.$$
  (The two 3-term formulas do satisfy the Kronecker-delta condition within their own 3-element
  blocks $\{0, 1, 2\}$ and $\{m, m + 1, m + 2\}$ separately.)
- **Formalized counterexample & non-vacuity**:
  - `Papers.arxiv_2210_04336.lemma_2_3_three_term_counterexample` (`TestFunctions.lean`): proves
    that for every $m > 2$ and every $a \in \mathbb{D} \setminus \{0\}$, no 3-term combination
    $c_1 f_{1,a} + c_2 f_{2,a} + c_3 f_{3,a}$ satisfies the claimed derivative identity for all
    $k \in \mathfrak{Q}$.
  - `Papers.arxiv_2210_04336.lemma_2_3_three_term_counterexample_nonvacuous`
    (`TestFunctions.lean`): instantiates the counterexample at $m = 3$, $a = 1/2$.
  - `Papers.arxiv_2210_04336.lemma_2_3_block_first` and
    `Papers.arxiv_2210_04336.lemma_2_3_block_second` (`TestFunctions.lean`): confirm the two
    3-term formulas hold block-locally on $\{0, 1, 2\}$ and $\{m, m + 1, m + 2\}$ respectively.
- **Sharp repair**: Taking a 6-term linear combination
  $g_{i,a}(z) = \sum_{j=1}^6 c_j^i f_{j,a}(z)$ (matching the authors' own proof of Theorem 3.1
  at `main.tex:389`) yields a non-singular $6 \times 6$ generalized Pochhammer/Vandermonde system
  and satisfies all six Kronecker-delta derivative identities across $k \in \mathfrak{Q}$ with
  coefficients $c_j^i$ independent of $a$ and uniform $B_1$-norm bound
  (`Papers.arxiv_2210_04336.lemma_2_3`). All downstream results (Theorems 2.5 and 3.1 and
  Corollary 3.4) hold unconditionally — including the exact literal `j ∈ Q` form of Theorem 2.5
  (`Papers.arxiv_2210_04336.theorem_2_5`).

### 2. Theorem 3.3 (`main.tex:421-428`, `arXiv:2210.04336v1`)

- **Compiled statement**: For $\alpha > 0$, $u, v, \varphi \in H(\mathbb{D})$ with
  $\varphi : \mathbb{D} \to \mathbb{D}$ and bounded $T_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$,
  the display at `main.tex:425-426` writes
  $$\limsup_{|\varphi(z)| \to 1} \left(|u''(z)| +
      \frac{|(2u'\varphi' + u\varphi'' + v'')(z)|}{1 - |\varphi(z)|^2}\right)
    + \limsup_{|\varphi(z)| \to 1} (1 - |z|^2)^\alpha \left(
      \frac{|(u\varphi'^2 + 2v'\varphi' + v\varphi'')(z)|}{(1 - |\varphi(z)|^2)^2} +
      \frac{|(v\varphi'^2)(z)|}{(1 - |\varphi(z)|^2)^3}\right),$$
  omitting the Zygmund weight $(1 - |z|^2)^\alpha$ from the first $\limsup$ term (compare
  Theorem 2.7 at `main.tex:310` and Theorem 3.2 at `main.tex:417`, both of which include
  $(1 - |z|^2)^\alpha$).
- **Discrepancy**: Without $(1 - |z|^2)^\alpha$ on the first $\limsup$, the equivalence fails.
  Taking $\alpha = 4 > 0$, $u(z) = z^2$, $v(z) = -\frac{2}{3} z^3$, and $\varphi(z) = z$:
  $M_{1,0}(z) = 2$, $M_{1,1}(z) = 0$, $M_{1,2}(z) = -3z^2$, and $M_{1,3}(z) = -\frac{2}{3} z^3$,
  so every weighted term $(1 - |z|^2)^4 |M_{1,k}(z)| / (1 - |z|^2)^k \le 3(1 - |z|^2) \to 0$ as
  $|z| \to 1^-$. Hence $T_{u,v,\varphi} : B_1 \to \mathcal{Z}_4$ is bounded and compact
  ($\|T_{u,v,\varphi}\|_e = 0$), whereas the unweighted first $\limsup$ equals $2$ and the second
  equals $0$, giving right-hand side $2 > 0$.
- **Formalized counterexample**:
  - `Papers.arxiv_2210_04336.theorem_3_3_unweighted_counterexample` (`EssentialNorm.lean`):
    constructs the concrete witness $\alpha = 4$, $u(z) = z^2$, $v(z) = -\frac{2}{3} z^3$,
    $\varphi(z) = z$ with $\|T_{u,v,\varphi}\|_e = 0$ and literal unweighted right-hand side
    equal to $2$.
  - `Papers.arxiv_2210_04336.theorem_3_3_unweighted_not_equiv` (`EssentialNorm.lean`): proves
    that no positive constant $C > 0$ bounds the unweighted right-hand side by
    $C \|T_{u,v,\varphi}\|_e$ across all bounded operators $T_{u,v,\varphi} : B_1 \to
    \mathcal{Z}_\alpha$ with $\alpha > 0$.
- **Sharp repair**: Restoring the missing factor $(1 - |z|^2)^\alpha$ inside the first $\limsup$
  yields the exact essential-norm equivalence with universal positive constants
  (`Papers.arxiv_2210_04336.theorem_3_3`), together with the corresponding compactness
  characterization (`Papers.arxiv_2210_04336.corollary_3_4_m1`).
