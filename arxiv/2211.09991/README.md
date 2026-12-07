# Cohomology and Deformation Theory of Modified Rota–Baxter Leibniz Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yizheng Li and Dingguo Wang, *"Cohomology and Deformation theory of Modified Rota-Baxter Leibniz algebras"* (`arXiv:2211.09991v1`, submitted 2022-11-17).

## Scope

- **Base scalars**: Definitions, cochain-complex constructions, deformation theory, rigidity, and the section/cocycle correspondences for abelian extensions are formalized over an arbitrary commutative ring `R`, specializing to `[IsDomain R] [CharZero R]` (with `[Module.IsTorsionFree R L]` for Lemma 2.4, generalizing the paper's standing assumption of a field $\mathbf{k}$ of characteristic $0$) for the bidirectional Rota–Baxter correspondence and Example 2.2 (Section 2), and to `[Field R]` for the abelian-extension classification bijection `abelianExtensionEquivHMLeib2` (Section 5).
- **Chain map $\Phi^n$ adjustment**: In Section 3.2, the displayed formula for the chain map $\Phi^n : C^n_{\mathrm{Leib}}(\mathfrak{g}, V) \to C^n_{\mathrm{MO}}(\mathfrak{g}, V)$ contains a misprint in the even-$r$ summands (applying $K_V$ outside $f$ with coefficient $-(-\lambda)^{r/2+1}$ instead of omitting $K_V$ with coefficient $(-\lambda)^{r/2}$). We formalize the amended formula `phiMap` (`phiTerm`), prove $\partial^n \circ \Phi^n = \Phi^{n+1} \circ \delta^n$ in every degree (`phiMap_comm_coboundary`), and include a compiling counterexample (`paperDisplayedPhi2_fails_chainMap_on_cyclicLeibniz`) on a 2-dimensional non-Lie left Leibniz algebra (see the Formalization Notes below).

## Module Overview

| Paper Section | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Overview | `Papers/arxiv_2211_09991.lean` | Umbrella module re-exporting all submodules below. |
| Section 2 | `Papers/arxiv_2211_09991/ModifiedLeibniz.lean` | Modified Rota–Baxter operators of weight $\lambda$ (`IsModifiedRotaBaxterOp`, Def. 2.1), morphisms and isomorphisms (`ModifiedRotaBaxterHom`, `ModifiedRotaBaxterEquiv`, Def. 2.3), correspondence with Rota–Baxter Leibniz operators via $2T + \lambda \mathrm{id}$ (`isModifiedRotaBaxterOp_two_mul_add_smul_id_iff`, Lemma 2.4), representations and regular/Rota–Baxter correspondences (`ModifiedRotaBaxterRep`, `RotaBaxterRep`, Defs. 2.5–2.6, Prop. 2.8), semidirect products (`semidirectOp`, `semidirect_isModifiedRotaBaxterOp`, Prop. 2.9), and twisted Leibniz algebras and representations (`TwistedLeibniz`, `ModifiedRotaBaxterRep.twisted`, Def. 2.7, Prop. 2.10, Thm. 2.11). |
| Section 2 (Ex. 2.2) | `Papers/arxiv_2211_09991/Examples.lean` | Matrix modified Rota–Baxter operators of weight $\lambda$ on the 3-dimensional Leibniz algebra of Example 2.2 (`Ex22Leibniz`, `isModifiedRotaBaxterOp_case1`, `isModifiedRotaBaxterOp_case2`) and a non-Lie `CyclicLeibniz` witness (`cyclicFstProj`, `isModifiedRotaBaxterOp_cyclicFstProj`). |
| Sections 1 & 3.1 | `Papers/arxiv_2211_09991/CochainComplex.lean` | Loday–Pirashvili cochain complex `C^•_Leib(L, V)` (`LeibnizCochain`, `leibnizCoboundary`, `leibnizCoboundary_comp_self`), low-degree equivalences to `d0`/`d1`, and the modified Rota–Baxter operator cochain complex `C^•_MO(L, V)` and cohomology `H^•_MO(L, V)` (`OpCochain`, `opCoboundary`, `opCoboundary_comp_self`, `OpCohomology`, Def. 3.1). |
| Section 3.2 | `Papers/arxiv_2211_09991/Cohomology.lean` | Chain map $\Phi^\bullet : C^\bullet_{\mathrm{Leib}}(L, V) \to C^\bullet_{\mathrm{MO}}(L, V)$ (`phiMap`, `phiMap_comm_coboundary`, Prop. 3.2), mapping cone complex `C^•_MLeib(L, V)` and cohomology `H^•_MLeib(L, V)` (`MLeibCochain`, `mLeibCoboundary`, `MLeibCohomology`, Def. 3.3), short exact sequence of complexes and induced long exact sequence in cohomology (`coneIn`, `coneProj`, `cohomologyConnecting`), plus the counterexample `paperDisplayedPhi2_fails_chainMap_on_cyclicLeibniz`. |
| Sections 4.1–4.2 | `Papers/arxiv_2211_09991/Deformations.lean` | Formal one-parameter deformations over `PowerSeries R` (`FormalDeformation`, Def. 4.1), infinitesimal 2-cocycle property (`infinitesimal_mem_mLeibCocycle`, Prop. 4.2), formal equivalences and triviality (`FormalIso`, `AreEquivalentDeformations`, `IsRigid`, Defs. 4.3–4.4, 4.6), and invariance of the infinitesimal cohomology class (`AreEquivalentDeformations.infinitesimalClass_eq`, Thm. 4.5). |
| Section 4.3 | `Papers/arxiv_2211_09991/Obstructions.lean` | Order-$n$ deformation extensions (`extendAt`) and the obstruction 2-cochain `(Obs_μ, Obs_K)` (`obstructionCochain`) proved to be a 2-cocycle in `C^2_MLeib(L)` (`obstructionCochain_mem_mLeibCocycle`). |
| Section 4.3 | `Papers/arxiv_2211_09991/Rigidity.lean` | Cohomological rigidity theorem: `Subsingleton (HMLeib2 hK (ModifiedRotaBaxterRep.regular R L hK)) → IsRigid hK` (`isRigid_of_subsingleton_HMLeib2`, Thm. 4.7). |
| Section 5 | `Papers/arxiv_2211_09991/AbelianExtensions.lean` | Abelian modified Rota–Baxter Leibniz algebras and abelian extensions (`AbelianLeibniz`, `AbelianExtension`, `AbelianExtensionIso`, Defs. 5.1–5.2), induced representations and 2-cocycles from linear sections (`sectionRep`, `sectionCocycle`, `sectionCocycle_mem_mLeibCocycle`, Props. 5.3–5.6), cocycle-twisted extensions (`cocycleAbelianExtension`, Props. 5.7–5.8), and the classification bijection `abelianExtensionEquivHMLeib2 : AbelianExtensionClass rep ≃ HMLeib2 hK rep`. |

## Formalization Notes

### 1. Even-$r$ Summands in the Chain Map $\Phi^n : C^n_{\mathrm{Leib}}(\mathfrak{g}, V) \to C^n_{\mathrm{MO}}(\mathfrak{g}, V)$ (Section 3.2)

- **Source location**: Section 3.2 and Proposition 3.2 of `arXiv:2211.09991v1` (submitted 2022-11-17).
- **Note**: For $n \ge 1$ and $f \in C^n_{\mathrm{Leib}}(\mathfrak{g}, V)$, the displayed formula for $\Phi^n(f)(x_1, \dots, x_n)$ sums over subsets $\{i_1 < \dots < i_r\} \subseteq \{1, \dots, n\}$ ($1 \le r \le n$) where $K$ is omitted from the $r$ arguments $x_{i_1}, \dots, x_{i_r}$ and applied to all remaining $n - r$ arguments. For even $r$, the source writes
  $$-(-\lambda)^{\frac{r}{2}+1} K_V \circ f(K(x_1), \dots, x_{i_1}, \dots, x_{i_r}, \dots, K(x_n)),$$
  which both applies $K_V$ outside $f$ and multiplies by $-(-\lambda)^{r/2 + 1}$. With this even-$r$ term, $\Phi^\bullet$ does not commute with the differentials ($\partial^n \circ \Phi^n \neq \Phi^{n+1} \circ \delta^n$), so Proposition 3.2 does not hold as displayed.
- **Lean counterexample**: Let $\mathfrak{g} = \mathbb{Q}^2$ be the 2-dimensional non-Lie left Leibniz algebra over $\mathbb{Q}$ (`CyclicLeibniz ℚ` in `PaperLib.Algebra.NonAssociative.Leibniz.Cohomology`) with bracket $[(a_1, a_2), (b_1, b_2)] = (0, a_1 b_1)$, equipped with the modified Rota–Baxter operator $K(a_1, a_2) = (a_1, 0)$ of weight $\lambda = 1$ (`cyclicFstProj` and `isModifiedRotaBaxterOp_cyclicFstProj` in `Papers/arxiv_2211_09991/Examples.lean`) and its regular representation $V = \mathfrak{g}$. For the 1-cochain $f = \mathrm{id}_{\mathfrak{g}} \in C^1_{\mathrm{Leib}}(\mathfrak{g}, \mathfrak{g})$ and $x = y = (1, 0) \in \mathfrak{g}$:
  - $(\partial^1(\Phi^1 f))(x, x) = (0, 0)$,
  - the literal displayed expression (`paperDisplayedPhi2` in `Papers/arxiv_2211_09991/Cohomology.lean`) evaluates to $(0, 1) \neq (0, 0)$.

  This counterexample is formalized and proved in `Papers.arxiv_2211_09991.paperDisplayedPhi2_fails_chainMap_on_cyclicLeibniz` (`Papers/arxiv_2211_09991/Cohomology.lean`).
- **Sharp amended statement**: For a subset $S \subseteq \{1, \dots, n\}$ of cardinality $r = |S|$ (representing the positions where $K$ is not applied to $x_i$), the summand should be
  $$\begin{cases}
  (-\lambda)^{r/2} \, f(y_1, \dots, y_n) & \text{if } r \text{ is even}, \\
  -(-\lambda)^{(r-1)/2} \, K_V(f(y_1, \dots, y_n)) & \text{if } r \text{ is odd},
  \end{cases}$$
  where $y_i = x_i$ if $i \in S$ and $y_i = K(x_i)$ if $i \notin S$ (formalized as `phiTerm` and `phiMap` in `Papers/arxiv_2211_09991/Cohomology.lean`). In particular, for $n = 2$ this yields
  $$\Phi^2(f)(x_1, x_2) = f(K(x_1), K(x_2)) - K_V(f(x_1, K(x_2))) - K_V(f(K(x_1), x_2)) - \lambda f(x_1, x_2),$$
  which matches the linear term of the modified Rota–Baxter identity in Section 4 (Proposition 4.2) and reduces to the standard Rota–Baxter Leibniz chain map when $\lambda = 0$ (where all terms with $r \ge 2$ vanish). With this definition, `phiMap_comm_coboundary` (`Papers/arxiv_2211_09991/Cohomology.lean`) proves $\partial^n \circ \Phi^n = \Phi^{n+1} \circ \delta^n$ for all $n \ge 0$, and all subsequent results in Sections 3.2, 4, and 5 hold over any commutative ring $R$ (specializing to `[Field R]` for the Section 5 classification bijection).

### 2. Minor Notational Clarifications

- In Proposition 2.8, $\mathrm{id}_M$ stands for $\mathrm{id}_V$ on the representation space $V$; in Theorem 2.11, $N(x)$ and $N_V(v)$ in the final display stand for $K(x)$ and $K_V(v)$; and in Proposition 4.2 and Definition 4.3, the statement refers to a "1-cocycle" whereas the proof establishes that $(\mu_1, K_1)$ is a 2-cocycle in $C^\bullet_{\mathrm{MLeib}}(\mathfrak{g})$. The Lean formalization follows the intended mathematical objects in each case.

## Source & Attribution

- **Title**: *Cohomology and Deformation theory of Modified Rota-Baxter Leibniz algebras*
- **Author(s)**: Yizheng Li, Dingguo Wang
- **Copyright**: Copyright © 2022 Yizheng Li, Dingguo Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.09991v1 (`arXiv:2211.09991v1`); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
