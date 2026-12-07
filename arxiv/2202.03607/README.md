# On Quantum States Over Time (`arXiv:2202.03607v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On quantum states over time*
- **Author(s)**: James Fullwood, Arthur J. Parzygnat
- **Copyright**: Copyright © 2022 James Fullwood, Arthur J. Parzygnat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.03607 (`arXiv:2202.03607v3`); DOI: https://doi.org/10.1098/rspa.2022.0104; Proc. R. Soc. A. 478: 20220104 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` ([Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of **all** compiled
definitions, lemmas, propositions, theorems, examples, and mathematical remarks/figures in
`arXiv:2202.03607v3` (*On quantum states over time*, by James Fullwood and Arthur J. Parzygnat).
Every declaration lives inside `namespace Papers.arxiv_2202_03607`, connects to canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers, and depends strictly on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or `megatheorem`s.

Fullwood and Parzygnat address the problem of extending the classical joint distribution of a
Markov process $(F, \omega)$ on finite sample spaces to quantum channels and states on
finite-dimensional unital complex $C^*$-algebras, bypassing the Horsman–Heunen–Pusey–Barrett–Spekkens
no-go theorem by formulating states over time on the natural domain
$\mathrm{Hom}(\mathcal{B}, \mathcal{A}) \times \mathrm{Hom}(\mathcal{A}, \mathbb{C})$ rather than
as a binary operation on $(\mathcal{A} \otimes \mathcal{B}) \times (\mathcal{A} \otimes \mathcal{B})$
and by defining the classical limit via conditional expectations onto commutative
$C^*$-subalgebras. Their symmetric Jordan prescription
$$F \star \omega := \frac{1}{2}\bigl(\omega \circ \mathrm{bloom}_F + \omega \circ \overline{\mathrm{bloom}}_F\bigr)$$
satisfies all five axioms of a states over time function (Hermiticity/unitality, bi-convexity,
classical limit, marginals, and multi-step compositionality/associativity) and generalizes to an
arbitrary finite-dimensional $C^*$-algebra codomain $\mathcal{Z}$ (`channelsOverTimeStar`, Theorem 4.7).

## Module Map & Source Correspondence

| Module | Source Coverage (`mainv3.tex`) | Key Lean Declarations |
| :--- | :--- | :--- |
| `FiniteDimCStar.lean` | Notation 2.1 (lines 590–599) | `MultiMatrix`, `MultiMatrixFin`, `FiniteDimCStarAlg`, `algTrace`, `shriekMap`, `mulMap`, `includeLeftMap`, `includeRightMap`, `shriekTensorMap` |
| `Positivity.lean` | Notation 2.1 (lines 590–700) | `IsPositive`, `isPositive_matrix_iff`, `IsPositiveMap`, `IsSelfAdjointMap`, `IsUnitalMap`, `IsTracePreservingMap`, `IsState`, `eq_of_forall_algTrace_mul_right_eq` |
| `TensorCStar.lean` | Notation 2.1 & Remark 2.4 | `multiMatrixTensorStarAlgEquiv`, `instFiniteDimCStarAlgTensor`, `algTrace_tmul` |
| `HSAdjoint.lean` | Notation 2.1, Lemma 4.5 | `trace_unique_matrix`, `multiMatrixTrace_unique`, `hsAdjoint`, `hsAdjoint_mulMap_multiMatrix_component`, `functionalDensity`, `functionalDensityEquiv` |
| `ChannelState.lean` | Def 2.2, Rmk 2.3 & Fn 1, Rmk 2.4, Ex 2.5, Eq (2.6), Lemmas 3.4 & 3.5 | `bloom`, `swappedBloom`, `cupMap`, `capMap`, `zigzag_left`, `zigzag_right`, `channelState`, `channelDensity`, `channelStateEquiv`, `channelDensityEquiv`, `functionalDensity_comp_bloom`, `functionalDensity_comp_swappedBloom`, `channelDensity_matrix_of_isSelfAdjointMap` |
| `ClassicalModelDefs.lean` | Def 2.7, Footnotes 3 & 6, Prop 3.2, Rmk 3.3 | `FiniteDimCStarAlg.ofCStarAlgebra`, `isPositive_iff_nonneg_of_cstarAlgebra`, `isState_matrix_iff_isDensityMatrix`, `IsCommutativeStarSubalgebra`, `IsConditionalExpectation`, `IsConditionalExpectation.toCStarConditionalExpectation`, `ClassicalModel`, `IsEffectivelyClassical`, `ClassicalModel.comp`, `IsEffectivelyClassical.comp`, `counterexample_classicalModel_comp_reversed`, `comp_swappedBloom_eq_comp_bloom_of_isEffectivelyClassical` |
| `ClassicalModel.lean` | Prop 2.8, Footnote 4, Rmk 3.1, Prop 4.3, Rmk 4.4, Lemma 4.6 | `isEffectivelyClassical_iff_exists_diagonal`, `isEffectivelyClassical_iff_exists_diagonal_rho_channelDensity`, `isStochastic_channelCoeff_of_isPositiveMap_isUnitalMap`, `comp_bloom_eq_comp_swappedBloom_iff_commute_channelDensity`, `channelDensity_comp_bloom`, `channelDensity_comp_swappedBloom` |
| `StatesOverTime.lean` | Def 2.9, Rmks 2.11, 2.12, 2.14, 2.19, Lemmas 3.6 & 3.7, Thm 2.13 | `IsStatesOverTimeFn`, `complexBilinearExtend_unique`, `assocDiagram_comm_iff`, `statesOverTimeStar`, `statesOverTimeStar_isStatesOverTimeFn`, `schrodingerChoi`, `schrodingerStar`, `schrodingerStar_assoc`, `exists_not_jordanProd_assoc_matrix` |
| `ChannelsOverTime.lean` | Eq (4.1), Notation 4.2, Thm 4.7 | `channelsOverTimeStar`, `IsChannelsOverTimeFn`, `channelsOverTimeStar_isChannelsOverTimeFn`, `exists_isChannelsOverTimeFn`, `not_isPositiveMap_channelsOverTimeStar_id_matrix2` |
| `Examples.lean` | Ex 2.15, Rmk 2.16 & Fig 1 (`PAN.png`), Rmk 2.17, Eq (2.18) & Fig 2 (`LStangentFPex1.png`, `LStangentFPex2.png`) | `eprMap`, `not_exists_completelyPositiveMap_eprMap`, `eprDensityMatrix4_eq`, `eprDensityMatrix4_isDensityMatrix`, `statesOverTimeStar_noisyIdChannel_noisyQubitState`, `noisyDensityMatrix4_eq`, `noisyMinEigenvalue`, `isState_noisy_iff_nonneg_noisyMinEigenvalue`, `leiferSpekkensState`, `hasDerivAt_probLS_at_half`, `fig2a_probFP_pos`, `fig2b_probFP_zero_neg`, `fig2b_probLS_nonneg` |

## Canonical Carrier Interoperability

* **Mathlib $C^*$-algebras, spectral order & CP maps**: `FiniteDimCStarAlg.ofCStarAlgebra`
  equips every `[CStarAlgebra A] [FiniteDimensional ℂ A]` with `FiniteDimCStarAlg` via
  `StarAlgebra.exists_starAlgEquiv_pi_matrix_complex`, and `isPositive_iff_nonneg_of_cstarAlgebra`,
  `isPositiveMap_of_positiveLinearMap`, and `isPositiveMap_of_completelyPositiveMap` identify the
  paper's positivity notions with `0 ≤ a`, `A₁ →ₚ[ℂ] A₂`, and `A₁ →CP A₂`.
* **Choi's theorem & non-complete-positivity**: `not_exists_completelyPositiveMap_eprMap` proves
  non-complete-positivity of Example 2.15's spin-flipped transpose map on `CStarMatrix (Fin 2) (Fin 2) ℂ`
  via `CStarMatrix.not_exists_completelyPositiveMap_transposeLinearMap` from
  `PaperLib.Analysis.OperatorSpace.Choi`.
* **Conditional expectations & density matrices**: `IsConditionalExpectation` bridges directly to
  `TauCeti.CStarConditionalExpectation` (`toCStarConditionalExpectation`,
  `isConditionalExpectation_of_cstarConditionalExpectation`) and
  `StarSubalgebra.IsConditionalExpectation` (`starSubalgebra_isConditionalExpectation`), while
  matrix states connect directly to `Matrix.IsDensityMatrix` (`isState_matrix_iff_isDensityMatrix`)
  and continuous-functional-calculus matrix square roots `CFC.sqrt` (`leiferSpekkensDensity`).

## Formalization Notes

Formalized version: **`arXiv:2202.03607v3`** (staged arXiv v1 tarball whose main TeX file is
named `mainv3.tex` by the authors; James Fullwood and
Arthur J. Parzygnat, *On quantum states over time*, DOI `10.1098/rspa.2022.0104`).

All compiled statements in `arXiv:2202.03607v3` are formalized; three minor typographical slips in
`mainv3.tex` (lines 1054, 1062, and 1249) are repaired and accompanied by compiling formal
counterexamples to the literal statements:

---

### 1. Remark 2.16 (`mainv3.tex`, line 1054) — Second Term in Noisy State-Over-Time Expansion

* **Compiled source (`arXiv:2202.03607v3`, `mainv3.tex:1054`)**: For
  $\omega \mapsto (1 - \epsilon)\omega + \frac{\epsilon}{2}\mathrm{tr}$ and
  $F \mapsto (1 - \delta)F + \frac{\delta}{2}(\mathrm{!}_{\mathbb{M}_2(\mathbb{C})} \circ \mathrm{tr})$
  with $F = \mathrm{id}_{\mathbb{M}_2(\mathbb{C})}$, the bilinear expansion is printed as
  $$F \star \omega \mapsto (1-\delta)(1-\epsilon)(F \star \omega) + (1-\delta)\epsilon(\omega \circ \mathrm{bloom}_F) + \frac{\delta(1-\epsilon)}{2}(\omega \otimes \mathrm{tr}) + \frac{\delta\epsilon}{4}(\mathrm{tr} \otimes \mathrm{tr}).$$
* **Issue**: Expanding $((1-\delta)F) \star (\frac{\epsilon}{2}\mathrm{tr})$ by bilinearity and
  cyclicity of trace gives
  $$(1-\delta)\Bigl(F \star \Bigl(\frac{\epsilon}{2}\mathrm{tr}\Bigr)\Bigr) = (1-\delta)\epsilon\Bigl(\Bigl(\frac{1}{2}\mathrm{tr}\Bigr) \circ \mathrm{bloom}_F\Bigr),$$
  not $(1-\delta)\epsilon(\omega \circ \mathrm{bloom}_F)$. Indeed, the paper's immediately following
  $4 \times 4$ density matrix (`mainv3.tex:1058`) has off-diagonal $(1,2)$ and $(2,1)$ entries equal
  to $\frac{1-\delta}{2}$ (independent of $p$ and $\epsilon$), which arises from
  $(1-\delta)(1-\epsilon)\cdot\frac{1}{2} + (1-\delta)\epsilon\cdot\frac{1}{2} = \frac{1-\delta}{2}$.
* **Lean verification (`Papers/arxiv_2202_03607/Examples.lean`)**:
  * Corrected identity: `statesOverTimeStar_noisyIdChannel_noisyQubitState` and
    `noisyDensityMatrix4_eq`.
  * Formal counterexample to literal line 1054: `counterexample_noisy_expansion_typo` evaluates at
    $(p, \epsilon, \delta) = (1, 1, 0)$ on $E_{11} \otimes E_{11}$, where the true noisy state over
    time equals $1/2$ while the literal printed formula gives $0$.

---

### 2. Remark 2.16 (`mainv3.tex`, line 1062) — Missing $-\epsilon^2$ in Eigenvalue Formula

* **Compiled source (`arXiv:2202.03607v3`, `mainv3.tex:1062`)**: The smallest eigenvalue of the
  $4 \times 4$ density matrix at line 1058 is printed as
  $$\lambda(p, \delta, \epsilon) := \frac{1}{4}\left(\delta - \sqrt{4 - 8\delta + \delta^2\bigl(5 - 4p(1-\epsilon)^2 + 4p^2(1-\epsilon)^2 - 2(1-\epsilon)\epsilon\bigr)}\right).$$
* **Issue**: Let $a = (1-\epsilon)p + \frac{\epsilon}{2}$ and
  $b = (1-\epsilon)(1-p) + \frac{\epsilon}{2}$. Since $a + b = 1$, the central $2 \times 2$ block
  $\begin{bmatrix}\frac{\delta}{2}a & \frac{1-\delta}{2} \\ \frac{1-\delta}{2} & \frac{\delta}{2}b\end{bmatrix}$
  has trace $\frac{\delta}{2}$ and determinant $\frac{\delta^2}{4}ab - \frac{(1-\delta)^2}{4}$, so
  $16\bigl((\frac{\delta}{2})^2 - 4\det\bigr) = 4 - 8\delta + \delta^2(5 - 4ab)$. Expanding
  $$5 - 4ab = 5 - 4p(1-p)(1-\epsilon)^2 - 2\epsilon(1-\epsilon) - \epsilon^2$$
  shows that the $-\epsilon^2$ term from $-4(\epsilon/2)^2$ was omitted inside the parentheses.
* **Lean verification (`Papers/arxiv_2202_03607/Examples.lean`)**:
  * Corrected characteristic polynomial, discriminant, root, and positivity threshold:
    `charpoly_noisyDensityMatrix4`, `noisyDiscriminant_eq`, `noisyMinEigenvalue`,
    `isRoot_charpoly_noisyMinEigenvalue`, and `isState_noisy_iff_nonneg_noisyMinEigenvalue`.
  * Formal counterexample to literal line 1062: `counterexample_noisy_eigenvalue_typo` shows that at
    $(p, \delta, \epsilon) = (0, 3/4, 1)$ (where the $4 \times 4$ matrix at line 1058 has true
    smallest eigenvalue $1/16 > 0$ and defines a genuine state), the literal formula evaluates to
    $(3 - \sqrt{13})/16 < 0$ and is not a root of the characteristic polynomial.

---

### 3. Proposition 3.2 (`mainv3.tex`, line 1249) — Reversed Composition Order in Statement

* **Compiled source (`arXiv:2202.03607v3`, `mainv3.tex:1249` vs. `1261–1263`)**: Given maps
  $G : \mathcal{C} \to \mathcal{B}$ and $F : \mathcal{B} \to \mathcal{A}$ with classical models
  $(F_{\mathrm{cl}}, E_{\mathcal{A}}, E_{\mathcal{B}})$ of $(F, \omega)$ and
  $(G_{\mathrm{cl}}, E'_{\mathcal{B}}, E_{\mathcal{C}})$ of $(G, \omega \circ F)$, the statement
  of Proposition 3.2 prints the composite pair as
  $(\mathcal{C} \xrightarrow{G \circ F} \mathcal{A}, \mathcal{A} \xrightarrow{\omega} \mathbb{C})$
  with classical model
  $(F_{\mathrm{cl}} \circ G_{\mathrm{cl}}, E_{\mathcal{A}}, E_{\mathcal{C}})$, whereas its own
  proof at lines 1261–1263 computes the well-typed composite
  $F \circ G : \mathcal{C} \to \mathcal{A}$:
  $$j_{\mathcal{A}} \circ (F_{\mathrm{cl}} \circ G_{\mathrm{cl}}) \circ E_{\mathcal{C}} = j_{\mathcal{A}} \circ F_{\mathrm{cl}} \circ E_{\mathcal{B}} \circ j_{\mathcal{B}} \circ G_{\mathrm{cl}} \circ E_{\mathcal{C}} = F \circ G.$$
* **Issue**: For distinct algebras, $G \circ F$ is ill-typed; even in the well-typed endomorphism
  case $\mathcal{A} = \mathcal{B} = \mathcal{C} = \mathbb{M}_2(\mathbb{C})$ with a faithful state
  $\omega = \frac{1}{2}\mathrm{tr}$ and positive unital classical channels $F, G$ sharing the same
  diagonal commutative $C^*$-subalgebra and conditional expectation $E$,
  $j_{\mathcal{A}} \circ (F_{\mathrm{cl}} \circ G_{\mathrm{cl}}) \circ E = F \circ G \neq G \circ F$,
  so $(F_{\mathrm{cl}} \circ G_{\mathrm{cl}}, E, E)$ is not a classical model of
  $(G \circ F, \omega)$.
* **Lean verification (`Papers/arxiv_2202_03607/ClassicalModelDefs.lean`)**:
  * Repaired composition theorem: `ClassicalModel.comp` and `IsEffectivelyClassical.comp`
    formalize the well-typed composite `F ∘ₗ G : C →ₗ[ℂ] A`.
  * Formal counterexample to literal reversed order: `counterexample_classicalModel_comp_reversed`
    exhibits positive unital maps $F(M) = \mathrm{diag}(M_{00}, M_{00})$ and
    $G(M) = \mathrm{diag}(M_{11}, M_{00})$ on $\mathbb{M}_2(\mathbb{C})$ with faithful state
    $\omega = \frac{1}{2}\mathrm{tr}$ and diagonal classical models $M_1, M_2$ where
    $j_{\mathcal{A}} \circ (F_{\mathrm{cl}} \circ G_{\mathrm{cl}}) \circ E = F \circ G \neq G \circ F$
    (evaluating to $0 \neq 1$ at the $(0,0)$-entry on $E_{00}$).
