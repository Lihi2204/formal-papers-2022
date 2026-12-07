# The Cohomology of Left-Symmetric Conformal Algebra and Its Applications

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jun Zhao and Bo Hou, *The cohomology of left-symmetric conformal algebra and its applications* (`arXiv:2210.00466v2`).

**Scope & Axioms**: All definitions, constructions, lemmas, propositions, theorems, and corollaries in Sections 2–6 of the compiled preprint (`main.tex`) are formalized with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without external axiom assumptions or unproved hypotheses. Two statements in the preprint (Proposition 3.14 in degrees $n = 1, 2$ and non-degeneracy in Lemma 6.5) require the underlying $K[\partial]$-module $A$ to be free (torsion-free); we formalize the sharp `[Module.Free K[X] A]` versions alongside explicit counterexamples with $K[\partial]$-torsion, as well as the $(A[\lambda])[[t]]$ formal-product codomain and minor notational clarifications detailed in `## Formalization Notes`.

## Formalization Notes

The items below record (1–2) mathematical statements in Jun Zhao and Bo Hou, *The cohomology of left-symmetric conformal algebra and its applications* (`arXiv:2210.00466v2`, `main.tex`) that require freeness over the translation polynomial ring $K[\partial]$ (with sharp repaired theorems and explicit counterexamples satisfying all standing assumptions under standard Lean axioms), together with (3–4) formal power series codomain and benign notational clarifications relative to the literal `.tex` text.

---

### 1. Section 3.2, Proposition 3.14 (`main.tex:438-447`)

- **Compiled source claim**: For every (finitely generated) left-symmetric conformal algebra $A$ and conformal $A$-module $M$, the cochain map $\Phi$ induces a cohomology isomorphism
  $$H^{n-1}_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M)) \simeq H^n(A, M)$$
  for all $n \ge 1$.
- **Exact validity & amended statements**:
  - In degrees $n = m + 3 \ge 3$, the isomorphism holds unconditionally for any finitely generated $K[\partial]$-module $A$ (`Papers.arxiv_2210_00466.lieCohomologyEquivLeftSymmCohomology` in `Papers/arxiv_2210_00466/LeftSymmCohomologyIso.lean`).
  - In degrees $n = 1$ and $n = 2$ (using the Bakalov–Kac–Voronov degree-$0$ cochain space $C^0_{\mathrm{Lie}}(R, N) = N / \partial N$ with coboundary $d_0$), the isomorphism holds whenever $A$ is free over $K[\partial]$ (`lieCohomologyZeroEquivLeftSymmCohomologyOne` and `lieCohomologyOneEquivLeftSymmCohomologyTwo`), and is inhabited non-vacuously on `RankOneLeftSymm ℚ` (`rankOneLeftSymm_cohomology_iso`).
- **Discrepancy with $K[\partial]$-torsion & counterexamples**: When $A$ has $K[\partial]$-torsion, the zero-parameter map $\mathrm{zeroEval} : \mathrm{CHom}(A, M) \to \mathrm{Hom}_{K[\partial]}(A, M)$ need not be surjective, breaking both $n = 1$ and $n = 2$:
  - **Degree $n = 1$** (`Papers.arxiv_2210_00466.not_prop314_deg1_torsion` in `Papers/arxiv_2210_00466/Prop314Counterexamples.lean`): Taking $A = M = \mathrm{TrivialPartial}\,\mathbb{Q}$ ($\partial = 0$, finitely generated over $\mathbb{Q}[\partial]$ via `finite_trivialPartial`) with zero product (`trivialZeroAlg`) and zero module actions (`trivialZeroMod`), one has $\mathrm{CHom}(A, M) = 0$ (`conformalDual_trivialPartial_subsingleton`), so $H^0_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M)) = 0$ (`Subsingleton`), whereas $H^1(A, M) \cong \mathrm{Hom}_{\mathbb{Q}[\partial]}(A, M) \cong \mathbb{Q}$ is `Nontrivial`. Hence no $\mathbb{Q}$-linear isomorphism exists.
  - **Degree $n = 2$** (`Papers.arxiv_2210_00466.not_prop314_deg2_torsion` in `Papers/arxiv_2210_00466/Prop314Counterexamples.lean`): Taking the finitely generated $\mathbb{Q}[\partial]$-module `Deg2CounterAlg` $= \mathrm{RankOneLeftSymm}\,\mathbb{Q} \times \mathrm{TrivialPartial}\,\mathbb{Q}$ (`finite_deg2CounterAlg`) with left-symmetric conformal product
    $$(p, u)_\lambda (q, v) = (\mathrm{rankOneLprod}\,\mathbb{Q}\,0\,p\,q,\; p(-\lambda)q(\lambda)\lambda^2)$$
    (`deg2CounterAlg`) and trivial module $M = \mathrm{TrivialPartial}\,\mathbb{Q}$ (`trivialZeroMod`), every $2$-cocycle in $C^2(A, M)$ is a coboundary so $H^2(A, M) = 0$ (`Subsingleton`), whereas the projection $g_{\mathrm{ex}} = \mathrm{snd} : A \to \mathrm{TrivialPartial}\,\mathbb{Q}$ produces a nonzero cohomology class in $H^1_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M))$ (`Nontrivial`) because every coboundary $d_0([h])$ vanishes on the $\lambda^2$-term of $(1,0)_\lambda(1,0)$. Hence no $\mathbb{Q}$-linear isomorphism exists.

---

### 2. Section 6, Lemma 6.5 (`main.tex:714-738`)

- **Compiled source claim**: For any (finitely generated) left-symmetric conformal algebra $A$ and invariant $2$-cocycle $\omega \in C^2(A, A^{*c}_L)$, the canonical symmetric conformal bilinear form
  $$B_\lambda(a + f, b + g) = f_\lambda(b) + g_{-\lambda}(a)$$
  on $A \oplus A^{*c}$ is always non-degenerate, so $T^*_\omega A$ is a quadratic left-symmetric conformal algebra if and only if $\omega$ is invariant.
- **Exact validity & amended statement**: Symmetry (`tStarCanonicalForm_isSymmetric`, `tStarExtensionCanonicalForm_isSymmetric`) and the invariance equivalence (`tStarCanonicalForm_isInvariant_iff`, `tStarExtensionCanonicalForm_isInvariant_iff`) hold for every finitely generated $A$, and non-degeneracy and the quadratic characterization hold whenever $A$ is finitely generated and free over $K[\partial]$ (`tStarCanonicalForm_isNonDegenerate`, `tStarExtensionCanonicalForm_isNonDegenerate`, `tStarExtension_isQuadratic`, and the biconditional `tStarExtension_isQuadratic_iff` in `Papers/arxiv_2210_00466/TStarExtension.lean`, inhabited non-vacuously on `RankOneLeftSymm ℚ` by `rankOneLeftSymm_tStarExtension_isQuadratic`).
- **Discrepancy with $K[\partial]$-torsion & counterexample**: In the proof (`main.tex:722`), the deduction that $g_{-\lambda}(a) = 0$ for all $g \in A^{*c}$ implies $a = 0$ fails when $A$ has $K[\partial]$-torsion. In `Papers.arxiv_2210_00466.not_tStarCanonicalForm_isNonDegenerate_trivialPartial` (`Papers/arxiv_2210_00466/TStarExtension.lean`), taking the finitely generated $\mathbb{Q}[\partial]$-module $A = \mathrm{TrivialPartial}\,\mathbb{Q}$ ($\partial = 0$) gives $A^{*c} = 0$ (`conformalDual_trivialPartial_subsingleton`), so $B = 0$ and the nonzero element $(1, 0) \in A \oplus A^{*c}$ lies in the kernel of the polarity map `toDualHom (tStarCanonicalForm ℚ (TrivialPartial ℚ))`.

---

### 3. Section 5, Definitions 5.1–5.2 (`main.tex:587-635`) — Formal power series codomain & notation

- **Notation for $A[[t]]$**: Throughout Section 5 (`main.tex:587-664`), the preprint writes $A[t]$ for the space of formal power series in $t$ with coefficients in $A$ (Definitions 5.1, 5.2, and 5.4); the formalization models this space as `FormalDeformSpace K A` ($A[[t]]$ in `Papers/arxiv_2210_00466/FormalPowerSeries.lean`).
- **Codomain $(A[\lambda])[[t]]$ vs. $(A[[t]])[\lambda]$**: A formal $1$-parameter deformation $\theta_t = \sum_{i \ge 0} \theta_i t^i$ maps pairs of power series $x, y \in A[[t]]$ into $(A[\lambda])[[t]]$ (`formalSeriesBilin`, `formalAssocCross`, `formalJacobiCross` in `Papers/arxiv_2210_00466/FormalPowerSeries.lean`) rather than $(A[[t]])[\lambda]$. As mechanized in `Papers.arxiv_2210_00466.exists_unbounded_lambda_degree_formalSeries` (`Papers/arxiv_2210_00466/FormalDeformations.lean`), whenever $A$ has a nonzero product $a_\lambda b \ne 0$, taking $x(t) = \sum_{n \ge 0} (\partial^n a) t^n \in A[[t]]$ and $y(t) = b$ yields $(\partial^n a)_\lambda b = (-\lambda)^n (a_\lambda b)$, whose $\lambda$-degree grows unboundedly with $n$. Coefficientwise in $t^n$, `IsFormalDeformation` (`isFormalDeformation_iff` in `Papers/arxiv_2210_00466/FormalDeformationEquiv.lean`) matches Eq. (16) (`main.tex:599-601`) verbatim, and `isFormalDeformation_iff_formalSpace` establishes equivalence with the $(A[\lambda])[[t]]$ associator identity.

---

### 4. Generalizations & minor source clarifications

- **Commutative base ring & `Invertible (2 : K)`**: While `main.tex:171` works over $\mathbb{C}$, the formalization holds over any commutative ring $K$ (`[CommRing K]`), with `[Invertible (2 : K)]` assumed in Theorem 6.6 (`main.tex:745-753`) for $\beta_\lambda(a, b) = \frac{1}{2}(\theta(a)_\lambda b + \theta(b)_{-\lambda} a)$ (`inducedConformalBilin`, `inducedConformalBilin_isInvariant_of_coboundary`, `tStarExtension_isometricallyEquiv_iff` in `Papers/arxiv_2210_00466/TStarExtensionEquiv.lean`). The invariant pairing statement without dividing by $2$ (`symmPairingOfMap_isInvariant_of_coboundary`) requires no characteristic hypothesis.
- **Linear deformation ambient space (Definitions 4.1 & 4.8, `main.tex:457-461, 545-549`)**: Although Definition 4.1 literally says "defines a new left-symmetric conformal algebra structure on $A$", the parameter $t$ acts over the polynomial ring $K[t]$ on $A[t]$ (`DeformSpace K A`, `deformedLeftSymmAlg` in `Papers/arxiv_2210_00466/LinearDeformations.lean`, and `lieDeformedAlg` in `Papers/arxiv_2210_00466/NijenhuisOperators.lean`), matching Eqs. (7)–(8) (`main.tex:463-469`).
- **Isometry equation (Definition 6.2, `main.tex:688`)**: The source text has a typographical $\varphi$ on the left side of "$\varphi(B_\lambda(a, b)) = B'_\lambda(\varphi(a), \varphi(b))$"; since conformal bilinear forms take values in $K[\lambda]$ rather than $A$, the intended condition is $B'_\lambda(\varphi(a), \varphi(b)) = B_\lambda(a, b)$, matching Theorem 6.6(ii) (`main.tex:786-790`) and formalized as `AreIsometricQuadraticAlgs` (`Papers/arxiv_2210_00466/TStarExtension.lean`).
- **Cochain & sign notation (`main.tex:546, 628, 659, 755-766`)**: Definition 4.8 writes $C^2(R, R)$ for $C^2_{\mathrm{Lie}}(R, R)$ (`IsLieLinearDeformation`); Definition 5.4 and the proof of Theorem 5.6 write $\phi_i, \eta \in \mathrm{CHom}(A, A)$ whereas Eq. (17), $\phi_0 = \mathrm{id}_A$, and Theorem 5.5 use $K[\partial]$-linear $1$-cochains $\phi_i, \eta \in C^1(A, A) = \mathrm{Hom}_{K[\partial]}(A, A)$ (`A →ₗ[K[X]] A` in `IsFormalDeformationHom` and `isTrivialFormalDeformation_of_subsingleton_cohomology`); and the proof of Theorem 6.6 writes $a - \Phi(a)$ (`main.tex:755, 757`) alongside $\Phi(a + f) = a + \theta(a) + f$ (`main.tex:761, 766`), where $\theta(a) = \Phi(a) - a$ matches Eq. (20) (`main.tex:749`, formalized in `tStarExtension_equiv_iff`).

## Source & Attribution

- **Title**: *The cohomology of left-symmetric conformal algebra and its applications*
- **Author(s)**: Jun Zhao, Bo Hou
- **Copyright**: Copyright © 2022 Jun Zhao, Bo Hou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.00466 (`arXiv:2210.00466v2`); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2210_00466/ConformalPoly.lean` | Spectral polynomial calculus over $K[\partial]$-modules, `TrivialPartial`, `shiftMul`, `substNegShift`, `polyEndHom`, `polySubst`, `evalOnePolyAt`, `evalPolyAt`, `evalMapAt` |
| `Papers/arxiv_2210_00466/Basic.lean` | `ConformalLinearMap`, `Cend`, `ConformalDual`, `trivPolyEquiv`, `doubleDualEquiv`, nested spectral evaluation lemmas |
| `Papers/arxiv_2210_00466/ConformalAlgebra.lean` | Lie conformal algebras & modules (Defs 2.1–2.2), left-symmetric conformal algebras (Def 3.1), sub-adjacent Lie conformal algebra $g(A)$ (Prop 3.4), homomorphisms (Def 3.5) |
| `Papers/arxiv_2210_00466/Modules.lean` | Two-variable polynomial extraction, rank-one algebra `RankOneLeftSymm` (Ex 3.2), current algebra `CurrentLeftSymm` over Mathlib `LeftPreLieAlgebra` (Ex 3.3) |
| `Papers/arxiv_2210_00466/ConformalModules.lean` | Conformal modules `(M, l, r)` (Def 3.6), rank-one and current module examples (Exs 3.7–3.8) |
| `Papers/arxiv_2210_00466/CoadjointModules.lean` | Adjoint module, coadjoint module $(A^{*c}, L^*_A - R^*_A, -R^*_A)$ & $A^{*c}_L$ (Prop 3.9), semidirect product $A \ltimes_{l,r} M$ (Prop 3.10) |
| `Papers/arxiv_2210_00466/ChomSubAdjModule.lean` | $g(A)$-module structure on $\mathrm{CHom}(A, M)$ (Lemma 3.11) |
| `Papers/arxiv_2210_00466/LieCohomology.lean` | Lie conformal $n$-cochains $C^n_{\mathrm{Lie}}(R, M)$ (Def 2.3 / Sec 2) and permutation/face/bracket substitution algebra |
| `Papers/arxiv_2210_00466/LieCohomologyComplex.lean` | Degree-$0$ cochains $C^0_{\mathrm{Lie}}(R, M) = M/\partial M$, coboundaries $d_0, d_n$, cohomology $H^*_{\mathrm{Lie}}(R, M)$, derivations |
| `Papers/arxiv_2210_00466/LieCohomologySq.lean` | Complex property $d^2 = 0$ Part 1 ($d_1 \circ d_0 = 0$, face-face and face-bracket cancellations for Lemma 2.4) |
| `Papers/arxiv_2210_00466/LieCohomologySqPart2.lean` | Complex property $d^2 = 0$ Part 2 (bracket-bracket cancellation and full `lieCoboundary_comp_lieCoboundary`, Lemma 2.4) |
| `Papers/arxiv_2210_00466/LinearDeformations.lean` | Conformal $2$-cochains $C^2(A, M)$, $2$-cocycles, $H^2(A, A)$, $A[t]$ linear deformation space `DeformSpace` (Def 4.1) |
| `Papers/arxiv_2210_00466/NijenhuisOperators.lean` | Linear deformation equivalence & Thm 4.3 (Def 4.2, Thm 4.3), Nijenhuis operators (Def 4.4, Thm 4.5, Cor 4.6), Lie linear deformations & sub-adjacent Nijenhuis transfer (Defs 4.7–4.8, Props 4.9–4.10) |
| `Papers/arxiv_2210_00466/FormalPowerSeries.lean` | Formal power series space $A[[t]]$ (`FormalDeformSpace`), Cauchy $K[[t]][\partial]$-action, formal endomorphism composition/inversion, formal associator & Jacobi series |
| `Papers/arxiv_2210_00466/FormalDeformationEquiv.lean` | Formal $1$-parameter deformations (Defs 5.1–5.2), sub-adjacent Lie deformation (Prop 5.3), equivalence (Def 5.4), and second cohomology class invariance (Thm 5.5) |
| `Papers/arxiv_2210_00466/FormalDeformations.lean` | All-orders formal deformation rigidity when $H^2(A, A) = 0$ (Thm 5.6), non-rigidity/rigidity sharpness examples, unbounded $\lambda$-degree analysis |
| `Papers/arxiv_2210_00466/TStarExtension.lean` | Conformal bilinear forms & quadratic algebras (Defs 6.1–6.2), coadjoint & $T^*$-extensions (Props 6.3–6.4), canonical form, `[Module.Free K[X] A]` non-degeneracy, biconditional quadratic criterion, & torsion counterexample (Lemma 6.5) |
| `Papers/arxiv_2210_00466/TStarExtensionEquiv.lean` | Equivalence and isometric equivalence of $T^*$-extensions (Thm 6.6) |
| `Papers/arxiv_2210_00466/Cohomology.lean` | Left-symmetric $n$-cochains $C^n(A, M)$, coordinate splitting, natural cochain map $\Phi$ |
| `Papers/arxiv_2210_00466/LeftSymmCohomology.lean` | Injectivity of $\Phi$ and isomorphism $\Phi : C^{m+1}_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M)) \simeq C^{m+2}(A, M)$ for finitely generated $A$ |
| `Papers/arxiv_2210_00466/LeftSymmComplex.lean` | Left-symmetric conformal coboundary $\delta$ and commutative diagram $\delta \circ \Phi = \Phi \circ d$ (Lemma 3.12) |
| `Papers/arxiv_2210_00466/LeftSymmCohomologyIso.lean` | Proof of $\delta^2 = 0$ (Thm 3.13), $H^*(A, M)$, and cohomology isomorphisms $H^{n-1}_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M)) \simeq H^n(A, M)$ for $n \ge 3$ and free $n = 1, 2$ (Prop 3.14) |
| `Papers/arxiv_2210_00466/Prop314Counterexamples.lean` | Degree-$1$ and degree-$2$ $K[\partial]$-torsion counterexamples showing Proposition 3.14 fails in degrees $n = 1, 2$ without torsion-freeness |

## Paper-to-Lean Result Table

| Paper Result (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Def 2.1 (Lie conformal algebra) | `LieConformalAlgebra` |
| Def 2.2 (Lie conformal module) | `LieConformalModule`, `LieConformalAlgebra.adjointModule` |
| Def 2.3 (Conformal linear maps, cochains) | `ConformalLinearMap`, `Cend`, `LieConformalCochain`, `LieConformalZeroCochain` |
| Lemma 2.4 (`d^2 = 0`) | `lieCoboundary_comp_lieCoboundaryZero`, `lieCoboundary_comp_lieCoboundary` |
| Def 3.1 (Left-symmetric conformal algebra) | `LeftSymmetricConformalAlgebra` |
| Ex 3.2 (Rank-one algebra) | `RankOneLeftSymm`, `rankOneLprod`, `rankOneLeftSymmAlg` |
| Ex 3.3 (Current algebra `Cur A`) | `CurrentLeftSymm`, `currentLprod`, `CurrentLeftSymm.instLeftSymmetricConformalAlgebra` |
| Prop 3.4 (Sub-adjacent Lie conformal alg.) | `SubAdjacentLie`, `subAdjBracket`, `SubAdjacentLie.instLieConformalAlgebra` |
| Def 3.5 (Homomorphism) | `LeftSymmetricConformalHom`, `LeftSymmetricConformalEquiv` |
| Def 3.6 (Conformal module `(M, l, r)`) | `LeftSymmetricConformalModule`, `IsLeftSymmModuleMaps`, `leftSymmetricConformalModule_iff_maps` |
| Ex 3.7 (Rank-one module) | `rankOneMod` |
| Ex 3.8 (Current module) | `LeftPreLieAlgebra.IsLeftPreLieModule`, `CurrentLeftSymm.leftSymmetricConformalModule`, `CurrentLeftSymm.adjointLeftSymmetricConformalModule` |
| Prop 3.9 (Adjoint & coadjoint modules) | `LeftSymmetricConformalAlgebra.adjointModule`, `coadjointModule`, `coadjointLeftModule` |
| Prop 3.10 (Semidirect product) | `semidirectLeftSymmAlg`, `semidirectLeftSymmAlg_iff` |
| Lemma 3.11 (`CHom(A, M)` over `g(A)`) | `chomSubAdjLsmul`, `ConformalLinearMap.instSubAdjLieConformalModule` |
| Sec 3.2 Cochains & map `Φ` | `LeftSymmCochain`, `cochainPhi`, `cochainPhi_injective`, `cochainPhiEquiv` |
| Lemma 3.12 (`δ ∘ Φ = Φ ∘ d`) | `leftSymmCoboundary`, `leftSymmCoboundaryFun_cochainPhi`, `leftSymmCoboundary_cochainPhi` |
| Thm 3.13 (`δ^2 = 0`) | `leftSymmCoboundary_comp_zero`, `leftSymmCoboundary_comp_leftSymmCoboundary`, `leftSymmCoboundary_comp_succ` |
| Prop 3.14 ($H^{n-1}_{\mathrm{Lie}} \simeq H^n$) | `lieCohomologyEquivLeftSymmCohomology` ($n \ge 3$); `lieCohomologyZeroEquivLeftSymmCohomologyOne`, `lieCohomologyOneEquivLeftSymmCohomologyTwo` (free $A$, $n = 1, 2$); `rankOneLeftSymm_cohomology_iso`; counterexamples `not_prop314_deg1_torsion`, `not_prop314_deg2_torsion` |
| Def 4.1 (Linear deformation) | `IsLinearDeformation`, `deformedLeftSymmAlg`, `isLinearDeformation_iff` |
| Def 4.2 & Thm 4.3 (Equivalence & $H^2$) | `AreEquivalentLinearDeformations`, `IsTrivialLinearDeformation`, `areEquivalentLinearDeformations_iff`, `equivalent_linearDeformations_sub_eq_coboundary`, `equivalent_linearDeformations_cohomologyClass_eq` |
| Def 4.4, Thm 4.5, Cor 4.6 (Nijenhuis op.) | `IsNijenhuisOperator`, `isTrivialLinearDeformation_iff_nijenhuis`, `isLinearDeformation_of_nijenhuis`, `isTrivialLinearDeformation_of_nijenhuis`, `nijenhuisDeformedAlg`, `nijenhuisHom` |
| Defs 4.7–4.8, Props 4.9–4.10 (Lie transfer) | `IsLieNijenhuisOperator`, `IsLieLinearDeformation`, `lieDeformedAlg`, `IsLinearDeformation.toSubAdjacentLie`, `IsNijenhuisOperator.toSubAdjacentLie` |
| Defs 5.1–5.2 (Formal deformations) | `IsFormalDeformation`, `isFormalDeformation_iff`, `isFormalDeformation_iff_formalSpace`, `IsLieFormalDeformation`, `isLieFormalDeformation_iff_formalSpace`, `exists_unbounded_lambda_degree_formalSeries` |
| Prop 5.3 (Sub-adjacent formal deform.) | `IsFormalDeformation.toSubAdjacentLie` |
| Def 5.4 & Thm 5.5 (Formal equiv. & $H^2$) | `IsFormalDeformationHom`, `AreEquivalentFormalDeformations`, `isTwoCocycle_one_of_isFormalDeformation`, `equivalent_formalDeformations_sub_one_eq_coboundary`, `equivalent_formalDeformations_cohomologyClass_eq` |
| Thm 5.6 (Formal rigidity for $H^2 = 0$) | `isTrivialFormalDeformation_of_subsingleton_cohomology`, `exists_nontrivial_formalDeformation_nonrigid`, `isTrivialFormalDeformation_trivialPartial` |
| Defs 6.1–6.2 (Forms & quadratic alg.) | `ConformalBilinearForm`, `IsSymmetric`, `IsInvariant`, `IsNonDegenerate`, `IsQuadraticLeftSymmAlg`, `AreIsometricQuadraticAlgs` |
| Props 6.3–6.4 (Coadjoint / $T^*$-extensions) | `IsLeftSymmModuleTwoCocycle`, `coadjointExtensionLprod_isLeftSymmAlg_iff`, `tStarExtensionLprod_isLeftSymmAlg_iff`, `TStarExtension` |
| Lemma 6.5 (Canonical form on $T^*_\omega A$) | `tStarCanonicalForm`, `tStarExtensionCanonicalForm`, `tStarExtensionCanonicalForm_isSymmetric`, `tStarExtensionCanonicalForm_isInvariant_iff`, `tStarExtensionCanonicalForm_isNonDegenerate`, `tStarExtension_isQuadratic`, `tStarExtension_isQuadratic_iff`, `rankOneLeftSymm_tStarExtension_isQuadratic`, counterexample `not_tStarCanonicalForm_isNonDegenerate_trivialPartial` |
| Thm 6.6 ($T^*$-extension equivalence) | `AreEquivalentTStarExtensions`, `AreIsometricallyEquivalentTStarExtensions`, `inducedConformalBilin`, `tStarExtension_equiv_iff`, `tStarExtension_isometricallyEquiv_iff` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system \
  Papers.arxiv_2210_00466.Prop314Counterexamples \
  Papers.arxiv_2210_00466.NijenhuisOperators \
  Papers.arxiv_2210_00466.FormalDeformations \
  Papers.arxiv_2210_00466.TStarExtensionEquiv \
  Papers.arxiv_2210_00466.LieCohomologySqPart2
lake exe axioms \
  --module Papers.arxiv_2210_00466.Prop314Counterexamples \
  --module Papers.arxiv_2210_00466.NijenhuisOperators \
  --module Papers.arxiv_2210_00466.FormalDeformations \
  --module Papers.arxiv_2210_00466.TStarExtensionEquiv \
  --module Papers.arxiv_2210_00466.LieCohomologySqPart2
```
