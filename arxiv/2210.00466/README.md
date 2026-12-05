# The Cohomology of Left-Symmetric Conformal Algebra and Its Applications

Formalization in Lean 4 of Jun Zhao and Bo Hou, *The cohomology of left-symmetric conformal algebra and its applications* (`arXiv:2210.00466v1`).

**Scope & Axioms**: All definitions, constructions, lemmas, propositions, theorems, and corollaries in Sections 2–6 of the compiled preprint (`main.tex`) are formalized with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without external axiom assumptions or unproved hypotheses. Two statements in the preprint (Proposition 3.14 in degrees $n = 1, 2$ and non-degeneracy in Lemma 6.5) require the underlying $K[\partial]$-module $A$ to be free (torsion-free); we formalize the sharp `[Module.Free K[X] A]` versions alongside explicit counterexamples with $K[\partial]$-torsion (see `## Formalization Notes`).

## Formalization Notes

The items below record mathematical statements in Jun Zhao and Bo Hou, *The cohomology of left-symmetric conformal algebra and its applications* (`arXiv:2210.00466v1`, `main.tex`) that do not hold under the paper's stated generality (finitely generated $\mathbb{C}[\partial]$-modules) unless $A$ is additionally assumed free (torsion-free) over the translation polynomial ring $K[\partial]$. Both repaired positive theorems and explicit counterexamples satisfying all standing assumptions are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Section 3.2, Proposition 3.14 (`main.tex:438-447`)

- **Compiled source claim**: For every (finitely generated) left-symmetric conformal algebra $A$ and conformal $A$-module $M$, the cochain map $\Phi$ induces a cohomology isomorphism
  $$H^{n-1}_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M)) \simeq H^n(A, M)$$
  for all $n \ge 1$.
- **Exact validity & amended statements**:
  - In degrees $n = m + 3 \ge 3$, the isomorphism holds unconditionally for any finitely generated $K[\partial]$-module $A$ (`Papers.arxiv_2210_00466.lieCohomologyEquivLeftSymmCohomology` in `Papers/arxiv-2210.00466/LeftSymmCohomologyIso.lean`).
  - In degrees $n = 1$ and $n = 2$ (using the Bakalov–Kac–Voronov degree-$0$ cochain space $C^0_{\mathrm{Lie}}(R, N) = N / \partial N$ with coboundary $d_0$), the isomorphism holds whenever $A$ is free over $K[\partial]$ (`lieCohomologyZeroEquivLeftSymmCohomologyOne` and `lieCohomologyOneEquivLeftSymmCohomologyTwo`), and is inhabited non-vacuously on `RankOneLeftSymm ℚ` (`rankOneLeftSymm_cohomology_iso`).
- **Discrepancy with $K[\partial]$-torsion & counterexamples**: When $A$ has $K[\partial]$-torsion, the zero-parameter map $\mathrm{zeroEval} : \mathrm{CHom}(A, M) \to \mathrm{Hom}_{K[\partial]}(A, M)$ need not be surjective, breaking both $n = 1$ and $n = 2$:
  - **Degree $n = 1$** (`Papers.arxiv_2210_00466.not_prop314_deg1_torsion` in `Papers/arxiv-2210.00466/Prop314Counterexamples.lean`): Taking $A = M = \mathrm{TrivialPartial}\,\mathbb{Q}$ ($\partial = 0$, finitely generated over $\mathbb{Q}[\partial]$ via `finite_trivialPartial`) with zero product (`trivialZeroAlg`) and zero module actions (`trivialZeroMod`), one has $\mathrm{CHom}(A, M) = 0$ (`conformalDual_trivialPartial_subsingleton`), so $H^0_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M)) = 0$ (`Subsingleton`), whereas $H^1(A, M) \cong \mathrm{Hom}_{\mathbb{Q}[\partial]}(A, M) \cong \mathbb{Q}$ is `Nontrivial`. Hence no $\mathbb{Q}$-linear isomorphism exists.
  - **Degree $n = 2$** (`Papers.arxiv_2210_00466.not_prop314_deg2_torsion` in `Papers/arxiv-2210.00466/Prop314Counterexamples.lean`): Taking the finitely generated $\mathbb{Q}[\partial]$-module `Deg2CounterAlg` $= \mathrm{RankOneLeftSymm}\,\mathbb{Q} \times \mathrm{TrivialPartial}\,\mathbb{Q}$ (`finite_deg2CounterAlg`) with left-symmetric conformal product
    $$(p, u)_\lambda (q, v) = (\mathrm{rankOneLprod}\,\mathbb{Q}\,0\,p\,q,\; p(-\lambda)q(\lambda)\lambda^2)$$
    (`deg2CounterAlg`) and trivial module $M = \mathrm{TrivialPartial}\,\mathbb{Q}$ (`trivialZeroMod`), every $2$-cocycle in $C^2(A, M)$ is a coboundary so $H^2(A, M) = 0$ (`Subsingleton`), whereas the projection $g_{\mathrm{ex}} = \mathrm{snd} : A \to \mathrm{TrivialPartial}\,\mathbb{Q}$ produces a nonzero cohomology class in $H^1_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M))$ (`Nontrivial`) because every coboundary $d_0([h])$ vanishes on the $\lambda^2$-term of $(1,0)_\lambda(1,0)$. Hence no $\mathbb{Q}$-linear isomorphism exists.

---

### 2. Section 6, Lemma 6.5 (`main.tex:717-738`)

- **Compiled source claim**: For any (finitely generated) left-symmetric conformal algebra $A$ and invariant $2$-cocycle $\omega \in C^2(A, A^{*c}_L)$, the canonical symmetric conformal bilinear form
  $$B_\lambda(a + f, b + g) = f_\lambda(b) + g_{-\lambda}(a)$$
  on $A \oplus A^{*c}$ is always non-degenerate, so $T^*_\omega A$ is a quadratic left-symmetric conformal algebra if and only if $\omega$ is invariant.
- **Exact validity & amended statement**: Symmetry (`tStarCanonicalForm_isSymmetric`) and the invariance equivalence (`tStarCanonicalForm_isInvariant_iff`) hold for every finitely generated $A$, and non-degeneracy holds whenever $A$ is finitely generated and free over $K[\partial]$ (`tStarCanonicalForm_isNonDegenerate` and `tStarExtension_isQuadratic` in `Papers/arxiv-2210.00466/TStarExtension.lean`, inhabited non-vacuously on `RankOneLeftSymm ℚ` by `rankOneLeftSymm_tStarExtension_isQuadratic`).
- **Discrepancy with $K[\partial]$-torsion & counterexample**: In the proof (`main.tex:722`), the deduction that $g_{-\lambda}(a) = 0$ for all $g \in A^{*c}$ implies $a = 0$ fails when $A$ has $K[\partial]$-torsion. In `Papers.arxiv_2210_00466.not_tStarCanonicalForm_isNonDegenerate_trivialPartial` (`Papers/arxiv-2210.00466/TStarExtension.lean`), taking the finitely generated $\mathbb{Q}[\partial]$-module $A = \mathrm{TrivialPartial}\,\mathbb{Q}$ ($\partial = 0$) gives $A^{*c} = 0$ (`conformalDual_trivialPartial_subsingleton`), so $B = 0$ and the nonzero element $(1, 0) \in A \oplus A^{*c}$ lies in the kernel of the polarity map `toDualHom (tStarCanonicalForm ℚ (TrivialPartial ℚ))`.

## Source & Attribution

- **Title**: *The cohomology of left-symmetric conformal algebra and its applications*
- **Author(s)**: Jun Zhao, Bo Hou
- **Copyright**: Copyright © 2022 Jun Zhao, Bo Hou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.00466 (`arXiv:2210.00466v1`); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2210.00466.lean` | Umbrella `public import` re-exporting all 23 modules |
| `Papers/arxiv-2210.00466/ConformalPoly.lean` | Spectral polynomial calculus over $K[\partial]$-modules, `TrivialPartial`, `shiftMul`, `substNegShift`, `polyEndHom`, `polySubst`, `evalOnePolyAt`, `evalPolyAt`, `evalMapAt` |
| `Papers/arxiv-2210.00466/Basic.lean` | `ConformalLinearMap`, `Cend`, `ConformalDual`, `trivPolyEquiv`, `doubleDualEquiv`, nested spectral evaluation lemmas |
| `Papers/arxiv-2210.00466/ConformalAlgebra.lean` | Lie conformal algebras & modules (Defs 2.1–2.2), left-symmetric conformal algebras (Def 3.1), sub-adjacent Lie conformal algebra $g(A)$ (Prop 3.4), homomorphisms (Def 3.5) |
| `Papers/arxiv-2210.00466/Modules.lean` | Two-variable polynomial extraction, rank-one algebra `RankOneLeftSymm` (Ex 3.2), current algebra `CurrentLeftSymm` over Mathlib `LeftPreLieAlgebra` (Ex 3.3) |
| `Papers/arxiv-2210.00466/ConformalModules.lean` | Conformal modules `(M, l, r)` (Def 3.6), rank-one and current module examples (Exs 3.7–3.8) |
| `Papers/arxiv-2210.00466/CoadjointModules.lean` | Adjoint module, coadjoint module $(A^{*c}, L^*_A - R^*_A, -R^*_A)$ & $A^{*c}_L$ (Prop 3.9), semidirect product $A \ltimes_{l,r} M$ (Prop 3.10) |
| `Papers/arxiv-2210.00466/ChomSubAdjModule.lean` | $g(A)$-module structure on $\mathrm{CHom}(A, M)$ (Lemma 3.11) |
| `Papers/arxiv-2210.00466/LieCohomology.lean` | Lie conformal $n$-cochains $C^n_{\mathrm{Lie}}(R, M)$ (Def 2.3 / Sec 2) and permutation/face/bracket substitution algebra |
| `Papers/arxiv-2210.00466/LieCohomologyComplex.lean` | Degree-$0$ cochains $C^0_{\mathrm{Lie}}(R, M) = M/\partial M$, coboundaries $d_0, d_n$, cohomology $H^*_{\mathrm{Lie}}(R, M)$, derivations |
| `Papers/arxiv-2210.00466/LieCohomologySq.lean` | Complex property $d^2 = 0$ Part 1 ($d_1 \circ d_0 = 0$, face-face and face-bracket cancellations for Lemma 2.4) |
| `Papers/arxiv-2210.00466/LieCohomologySqPart2.lean` | Complex property $d^2 = 0$ Part 2 (bracket-bracket cancellation and full `lieCoboundary_comp_lieCoboundary`, Lemma 2.4) |
| `Papers/arxiv-2210.00466/LinearDeformations.lean` | Conformal $2$-cochains $C^2(A, M)$, $2$-cocycles, $H^2(A, A)$, $A[t]$ linear deformation space `DeformSpace` (Def 4.1) |
| `Papers/arxiv-2210.00466/NijenhuisOperators.lean` | Linear deformation equivalence & Thm 4.3 (Def 4.2, Thm 4.3), Nijenhuis operators (Def 4.4, Thm 4.5, Cor 4.6), Lie linear deformations & sub-adjacent Nijenhuis transfer (Defs 4.7–4.8, Props 4.9–4.10) |
| `Papers/arxiv-2210.00466/FormalPowerSeries.lean` | Formal power series space $A[[t]]$ (`FormalDeformSpace`), Cauchy $K[[t]][\partial]$-action, formal endomorphism composition/inversion, formal associator & Jacobi series |
| `Papers/arxiv-2210.00466/FormalDeformationEquiv.lean` | Formal $1$-parameter deformations (Defs 5.1–5.2), sub-adjacent Lie deformation (Prop 5.3), equivalence (Def 5.4), and second cohomology class invariance (Thm 5.5) |
| `Papers/arxiv-2210.00466/FormalDeformations.lean` | All-orders formal deformation rigidity when $H^2(A, A) = 0$ (Thm 5.6), non-rigidity/rigidity sharpness examples, unbounded $\lambda$-degree analysis |
| `Papers/arxiv-2210.00466/TStarExtension.lean` | Conformal bilinear forms & quadratic algebras (Defs 6.1–6.2), coadjoint & $T^*$-extensions (Props 6.3–6.4), canonical form, `[Module.Free K[X] A]` non-degeneracy & torsion counterexample (Lemma 6.5) |
| `Papers/arxiv-2210.00466/TStarExtensionEquiv.lean` | Equivalence and isometric equivalence of $T^*$-extensions (Thm 6.6) |
| `Papers/arxiv-2210.00466/Cohomology.lean` | Left-symmetric $n$-cochains $C^n(A, M)$, coordinate splitting, natural cochain map $\Phi$ |
| `Papers/arxiv-2210.00466/LeftSymmCohomology.lean` | Injectivity of $\Phi$ and isomorphism $\Phi : C^{m+1}_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M)) \simeq C^{m+2}(A, M)$ for finitely generated $A$ |
| `Papers/arxiv-2210.00466/LeftSymmComplex.lean` | Left-symmetric conformal coboundary $\delta$ and commutative diagram $\delta \circ \Phi = \Phi \circ d$ (Lemma 3.12) |
| `Papers/arxiv-2210.00466/LeftSymmCohomologyIso.lean` | Proof of $\delta^2 = 0$ (Thm 3.13), $H^*(A, M)$, and cohomology isomorphisms $H^{n-1}_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M)) \simeq H^n(A, M)$ for $n \ge 3$ and free $n = 1, 2$ (Prop 3.14) |
| `Papers/arxiv-2210.00466/Prop314Counterexamples.lean` | Degree-$1$ and degree-$2$ $K[\partial]$-torsion counterexamples showing Proposition 3.14 fails in degrees $n = 1, 2$ without torsion-freeness |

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
| Ex 3.8 (Current module) | `LeftPreLieModule`, `CurrentLeftSymm.instLeftSymmetricConformalModule` |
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
| Defs 5.1–5.2 (Formal deformations) | `IsFormalDeformation`, `isFormalDeformation_iff`, `IsLieFormalDeformation` |
| Prop 5.3 (Sub-adjacent formal deform.) | `IsFormalDeformation.toSubAdjacentLie` |
| Def 5.4 & Thm 5.5 (Formal equiv. & $H^2$) | `IsFormalDeformationHom`, `AreEquivalentFormalDeformations`, `isTwoCocycle_one_of_isFormalDeformation`, `equivalent_formalDeformations_sub_one_eq_coboundary`, `equivalent_formalDeformations_cohomologyClass_eq` |
| Thm 5.6 (Formal rigidity for $H^2 = 0$) | `isTrivialFormalDeformation_of_subsingleton_cohomology`, `exists_nontrivial_formalDeformation_nonrigid`, `isTrivialFormalDeformation_trivialPartial` |
| Defs 6.1–6.2 (Forms & quadratic alg.) | `ConformalBilinearForm`, `IsSymmetric`, `IsInvariant`, `IsNonDegenerate`, `IsQuadraticLeftSymmAlg`, `AreIsometricQuadraticAlgs` |
| Props 6.3–6.4 (Coadjoint / $T^*$-extensions) | `IsLeftSymmModuleTwoCocycle`, `coadjointExtensionLprod_isLeftSymmAlg_iff`, `tStarExtensionLprod_isLeftSymmAlg_iff`, `TStarExtension` |
| Lemma 6.5 (Canonical form on $T^*_\omega A$) | `tStarCanonicalForm`, `tStarCanonicalForm_isSymmetric`, `tStarCanonicalForm_isInvariant_iff`, `tStarCanonicalForm_isNonDegenerate`, `tStarExtension_isQuadratic`, `rankOneLeftSymm_tStarExtension_isQuadratic`, counterexample `not_tStarCanonicalForm_isNonDegenerate_trivialPartial` |
| Thm 6.6 ($T^*$-extension equivalence) | `AreEquivalentTStarExtensions`, `AreIsometricallyEquivalentTStarExtensions`, `inducedConformalBilin`, `tStarExtension_equiv_iff`, `tStarExtension_isometricallyEquiv_iff` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2210_00466'
lake exe axioms --module 'Papers.arxiv_2210_00466'
```
