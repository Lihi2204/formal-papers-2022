# Conjugate Connections and their Applications on Pure Metallic Metric Geometries

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Olgun Durmaz and Aydin Gezer, *Conjugate Connections and their Applications
on Pure Metallic Metric Geometries* (`arXiv:2206.00957`).

## Formalization Notes

The notes below record three statement discrepancies identified during the formalization of Olgun Durmaz
and Aydin Gezer, *Conjugate Connections and their Applications on Pure Metallic Metric Geometries*
(`arXiv:2206.00957v1`, compiled source `main.tex`). Each entry cites
the compiled location, provides a compiling counterexample on a smooth manifold satisfying all
standing hypotheses in `Papers/arxiv_2206_00957/Witnesses.lean`, and identifies the sharp repaired
theorem proved in the formalization.

---

### 1. Missing Factor of $J$ in Section 2, Lemma 1

- **Source location**: Section 2, Lemma 1 (`main.tex`, lines 379–390).
- **Published statement**: For a metallic structure $J$ and a linear connection $\nabla$ such that
  $(\nabla, J)$ is Codazzi-coupled, the preprint writes
  $$N_J(X, Y) = -J^2 T^\nabla(X, Y) + T^\nabla(X, J Y) + J T^\nabla(J X, Y) - T^\nabla(J X, J Y).$$
- **Note**: The second term omits the outer application of $J$. Without it, the right-hand
  side fails to be skew-symmetric in $(X, Y)$ whenever $J T^\nabla(X, J Y) \neq T^\nabla(X, J Y)$
  and disagrees with $N_J(X, Y)$.
- **Compiling counterexample**: `Papers.arxiv_2206_00957.counterexample_lemma1_unrepaired_rhs`
  in `Papers/arxiv_2206_00957/Witnesses.lean` constructs on $\mathbb{R}^2$
  (`EuclideanSpace ℝ (Fin 2)`) the non-trivial metallic structure $J(u_0, u_1) = (2 u_0, -u_1)$
  ($p = 1, q = 2$, satisfying $J^2 = J + 2 I$) and a smooth connection $\nabla$ with $\nabla J = 0$
  (hence $(\nabla, J)$ is Codazzi-coupled) and nonzero torsion $T^\nabla$, for which
  $N_J(e_0, e_1) = 0$ while the printed right-hand side is nonzero.
- **Formalized statement**: `Papers.arxiv_2206_00957.IsCodazziEndo.nijenhuisTensor_apply_eq` in
  `Papers/arxiv_2206_00957/Structures.lean` proves
  $$N_J(X, Y) = -J^2 T^\nabla(X, Y) + J T^\nabla(X, J Y) + J T^\nabla(J X, Y) - T^\nabla(J X, J Y).$$
  The subsequent integrability proposition (`IsCodazziEndo.isIntegrable_of_isTorsionFree`) holds as
  stated.

---

### 2. Converse of Section 2, Proposition 4

- **Source location**: Section 2, prose remark immediately following Proposition 4
  (`main.tex`, lines 373–377; see also the algebraic expansion in the proof of Proposition 4 at
  lines 361–369).
- **Published statement**: The remark states that for a metallic structure $J$, the converse of
  Section 2, Proposition 4 (that Codazzi coupling of $(\nabla^J, J)$ implies Codazzi
  coupling of $(\nabla, J)$) holds only for trivial metallic structures ($p = 0$).
- **Note**: Retaining the $-(\nabla_X J)Y + (\nabla_Y J)X$ terms in the expansion of
  $(\nabla^J_X J)Y - (\nabla^J_Y J)X$ yields the exact identity
  $$(\nabla^J_X J)Y - (\nabla^J_Y J)X = p J^{-1}\bigl((\nabla_X J)Y - (\nabla_Y J)X\bigr) - \bigl((\nabla_X J)Y - (\nabla_Y J)X\bigr)$$
  (`Papers.arxiv_2206_00957.hom_jConjugateConnection_sub_swap` in `Structures.lean`). Whenever
  $q \neq 0$, the endomorphism $p J^{-1} - I$ is injective because $p J^{-1} w = w$ implies
  $J w = p w$ and hence $p J w = J^2 w = p J w + q w$, forcing $q w = 0$ and $w = 0$. When $q = 0$,
  bijectivity of $J$ forces $J = p I$, so $\nabla J = 0$. Consequently, the converse holds for every
  metallic structure, including non-trivial ones with $p \neq 0$.
- **Compiling counterexample**:
  `Papers.arxiv_2206_00957.nontrivial_jConjugate_not_involutive_and_codazzi_iff` in
  `Papers/arxiv_2206_00957/Witnesses.lean` verifies for the non-trivial metallic structure
  $J(u_0, u_1) = (2 u_0, -u_1)$ ($p = 1 \neq 0, q = 2$) on $\mathbb{R}^2$ that $(\nabla^J, J)$ is
  Codazzi-coupled if and only if $(\nabla, J)$ is Codazzi-coupled for every connection $\nabla$,
  and exhibits a smooth connection $\nabla$ for which both conditions fail (confirming non-vacuity)
  and $(\nabla^J)^J \neq \nabla$.
- **Formalized statement**: `Papers.arxiv_2206_00957.isCodazziEndo_jConjugateConnection_iff` in
  `Papers/arxiv_2206_00957/Structures.lean` proves the unconditional equivalence
  `IsCodazziEndo (jConjugateConnection cov J) J ↔ IsCodazziEndo cov J` for every metallic
  structure $J$.

---

### 3. Conclusion of Section 3, Proposition 10 (Lines 572–603)

- **Source location**: Section 3, Proposition 10 (`main.tex`, lines 572–583 and its proof at
  lines 585–603).
- **Published statement**:
  1. If both $(\nabla, J)$ and $(\nabla^*, J)$ are Codazzi-coupled, then $\nabla = \nabla^*$.
  2. If both $(\nabla, J)$ and $(\nabla^\dag, J)$ are Codazzi-coupled, then $\nabla = \nabla^\dag$.
- **Note**: As the proof in `main.tex` itself concludes at line 602, the stated hypotheses
  imply only $\nabla^* J = \nabla J$ (respectively $\nabla^\dag J = \nabla J$), not
  $\nabla = \nabla^*$ (respectively $\nabla = \nabla^\dag$). In particular, whenever $\nabla$ is a
  non-metric-compatible $J$-connection ($\nabla J = 0$, $\nabla g \neq 0$), Section 3,
  Proposition 11 gives $\nabla^* J = 0$ and $\nabla^\dag J = 0$, so all three pairs
  $(\nabla, J)$, $(\nabla^*, J)$, and $(\nabla^\dag, J)$ are Codazzi-coupled while
  $\nabla \neq \nabla^*$ and $\nabla \neq \nabla^\dag$.
- **Compiling counterexample**:
  `Papers.arxiv_2206_00957.counterexample_codazzi_conjugateConnection_ne` in
  `Papers/arxiv_2206_00957/Witnesses.lean` constructs on $\mathbb{R}^2$ the indefinite metric
  $g(u, v) = u_0 v_0 - u_1 v_1$, the non-trivial $g$-self-adjoint metallic structure
  $J(u_0, u_1) = (2 u_0, -u_1)$ ($p = 1, q = 2$), its twin metric $G$, and the smooth torsion-free
  non-metric-compatible statistical $J$-connection `statisticalPlaneConnection`, proving that
  $(\nabla, J)$, $(\nabla^*, J)$, and $(\nabla^\dag, J)$ are all Codazzi-coupled while both
  connection differences $\nabla^* - \nabla$ and $\nabla^\dag - \nabla$ are nonzero.
- **Amended theorems**: `Papers.arxiv_2206_00957.hom_conjugateConnection_eq_of_isCodazziEndo`
  and `Papers.arxiv_2206_00957.hom_twinConjugateConnection_eq_of_isCodazziEndo` in
  `Papers/arxiv_2206_00957/TwinMetric.lean` prove $\nabla^* J = \nabla J$ and
  $\nabla^\dag J = \nabla J$ under the stated hypotheses.

## Source & Attribution

- **Title**: *Conjugate Connections and their Applications on Pure Metallic Metric Geometries*
- **Author(s)**: Olgun Durmaz, Aydin Gezer
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2206.00957 (`arXiv:2206.00957v1`); arXiv math.DG (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This formalization covers all definitions, propositions, lemmas, theorems, and corollaries in
Sections 1–5 of `main.tex` (`arXiv:2206.00957v1`). Every result is
proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no extra
axioms, megatheorems, or external conjecture hypotheses. All declarations reside inside
`namespace Papers.arxiv_2206_00957`.

The formalization is built on smooth real manifolds (`IsManifold I ∞ M`), smooth tangent-bundle
endomorphisms (`ContMDiffSection`), smooth symmetric nondegenerate metrics
(`TauCeti.Manifold.ContMDiffNondegenerateMetric`), covariant derivatives (`CovariantDerivative`),
Levi-Civita connections, smooth $1$-forms (`TauCeti.SmoothForm`), and conjugate connections
(`PaperLib.Geometry.AffineDifferentialGeometry.ConjugateConnection`). Three statement
discrepancies in the source preprint are documented with compiling smooth-manifold counterexamples
and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2206_00957.lean` | Umbrella module re-exporting all five submodules |
| `Papers/arxiv_2206_00957/Structures.lean` | Sections 1–2: metallic structures $J$ ($J^2 = p J + q I$), inverses $J^{-1}$, Nijenhuis tensor $N_J$ and integrability, $J$-connections, Codazzi coupling $(\nabla, J)$, $J$-conjugate connection $\nabla^J$ |
| `Papers/arxiv_2206_00957/TwinMetric.lean` | Section 1 (Definition 4, Proposition 1) and Section 3: $g$-self-adjoint metallic structures, twin metric $G(X, Y) = g(J X, Y)$, cubic tensors $C = \nabla g$ and $\Gamma = \nabla G$, Codazzi equivalences for $\nabla, \nabla^*, \nabla^\dag$, Tachibana operator $\Phi_J g$, locally metallic and quasi-metallic characterizations |
| `Papers/arxiv_2206_00957/GeneralizedConjugate.lean` | Section 4: generalized $(g, \tau)$-conjugate connections $\nabla^{*\prime}$ and $(G, \tau)$-conjugates $\nabla^{\dag\prime}$, involutivity, interaction with $J$-connections and $\nabla^J$, and dual-projectively equivalent connections $\nabla'$ |
| `Papers/arxiv_2206_00957/MetallicLike.lean` | Section 5: metallic-like pseudo-Riemannian manifolds $(M, J, g)$ with $g$-adjoint pair $(J, J^*)$, constructive metric adjoint, parallelness and Codazzi interchanges, cubic tensor formulas, and vanishing of $\Phi_{J^*} g + \Phi_J g$ |
| `Papers/arxiv_2206_00957/Witnesses.lean` | Intended-domain non-vacuity witnesses on explicit $2$-, $3$-, and $6$-dimensional smooth manifolds, plus compiling counterexamples for the three discrepancies in `## Formalization Notes` |

## Correspondence with the Source Preprint

All line numbers and compiled statement numbers refer to `main.tex`
(`arXiv:2206.00957v1`, which uses sequential counters for Definitions 1–7, Propositions 1–24,
Lemma 1, Theorems 1–2, Corollary 1, and Remark 1, and section-numbered equations).

### Section 1: Introduction

- **Definition 1 & triviality** (lines 137–154): `MetallicStructure`,
  `MetallicStructure.IsTrivial`, `MetallicStructure.inv`.
- **Definition 2 (Nijenhuis tensor & integrability)** (lines 158–168): `nijenhuisTensor`,
  `IsIntegrable`.
- **Definition 3 ($J$-connection)** (lines 170–173): `IsParallelEndo`.
- **Definition 4 (metallic & locally metallic pseudo-Riemannian manifolds)** (lines 181–190):
  `IsSelfAdjointEndo`, `IsLocallyMetallic`.
- **Proposition 1** (lines 197–208): `tachibanaOp`,
  `isLocallyMetallic_iff_tachibanaOp_eq_zero`,
  `isLocallyMetallic_iff_tachibanaOp_eq_zero_of_contMDiff`.
- **$g$-, $G$-, and $J$-conjugate connections** (Eqs. (1.1)–(1.2), lines 220–239):
  reused `ContMDiffNondegenerateMetric.conjugateConnection` on $g$ and `twinMetric g J hJ`, and
  `jConjugateConnection`.

### Section 2: Codazzi Coupling of $\nabla$ with $J$

- **Codazzi coupling & $J^{-1}$** (lines 244–259): `IsCodazziEndo`,
  `MetallicStructure.inv_apply_of_q_ne_zero` (with `q = 0` also handled in
  `MetallicStructure.inv_apply_of_q_eq_zero`).
- **Proposition 2** (lines 262–303; proof identities in Eqs. (2.1) and (2.2)):
  `tfae_isCodazziEndo_jConjugateConnection`, `hom_sub_swap_eq_apply_torsion_sub`,
  `hom_jConjugateConnection_inv_sub_swap`.
- **Proposition 3** (lines 310–332):
  `jConjugateConnection_jConjugateConnection_apply`,
  `jConjugateConnection_jConjugateConnection_eq_of_isTrivial`,
  `difference_jConjugateConnection_jConjugateConnection_eq_zero_of_isTrivial`.
- **Remark 1 (non-involutivity)** (lines 334–346): witnessed in
  `nontrivial_jConjugate_not_involutive_and_codazzi_iff`.
- **Proposition 4 & converse remark** (lines 348–377):
  `hom_jConjugateConnection_sub_swap`, `IsCodazziEndo.jConjugateConnection`,
  `isCodazziEndo_jConjugateConnection_iff` (see `## Formalization Notes` §2).
- **Lemma 1** (lines 379–390): `IsCodazziEndo.nijenhuisTensor_apply_eq` (with the
  corrected $+J(T^\nabla(X, JY))$ term; see `## Formalization Notes` §1).
- **Proposition 5 (integrability)** (lines 395–399): `IsCodazziEndo.isIntegrable_of_torsion_eq_zero`,
  `IsCodazziEndo.isIntegrable_of_isTorsionFree`.

### Section 3: Codazzi Coupling of $\nabla$ with $g$ and $G$

- **Twin metric & Proposition 6** (lines 403–431): `twinMetric`, `twinMetric_comm`,
  `isSelfAdjointEndo_twinMetric`, `IsSelfAdjointEndo.inv`, `isSelfAdjointEndo_twinMetric_inv`.
- **Cubic tensors $C$ and $\Gamma$** (Eqs. (3.1)–(3.5), lines 433–475):
  `derivBilinearTensor_eq_apply_conjugateConnection_sub`, `derivBilinearTensor_twinMetric`,
  `IsParallelEndo.derivBilinearTensor_twinMetric`.
- **Proposition 7 (five-way Codazzi equivalence for $(\nabla, G)$)** (lines 480–500):
  `tfae_isCodazziPair_twinMetric`, `isCodazziPair_iff_torsion_conjugateConnection`.
- **Proposition 8 (coupling of $(\nabla, J)$ and $(\nabla, G)$)** (lines 502–538):
  `hom_twinConjugateConnection_sub_swap`.
- **Proposition 9 (coupling of $(\nabla, g)$ and $(\nabla, G)$)** (lines 540–570):
  `isCodazziEndo_conjugateConnection_of_isCodazziPair`.
- **Proposition 10 (coupling of $(\nabla, J)$ with $(\nabla^*, J)$ or $(\nabla^\dag, J)$)**
  (lines 572–603): `hom_conjugateConnection_eq_of_isCodazziEndo`,
  `hom_twinConjugateConnection_eq_of_isCodazziEndo` (adjusted formulation; see `## Formalization Notes` §3).
- **Proposition 11** (lines 605–626):
  `IsParallelEndo.conjugateConnection`, `IsParallelEndo.twinConjugateConnection`.
- **Proposition 12** (Eq. (3.6), lines 628–674):
  `derivBilinearTensor_eq_of_isParallelEndo`.
- **Proposition 13 (six-way Codazzi equivalence for $J$-connections)** (lines 679–689):
  `tfae_isCodazziPair_of_isParallelEndo`.
- **Proposition 14** (lines 691–728):
  `derivBilinearTensor_swap_structure_of_isParallelEndo`.
- **Proposition 15** (lines 741–774): `tachibanaOp_eq_of_isTorsionFree`.
- **Theorem 1 (locally metallic characterization)** (lines 787–809):
  `tachibanaOp_eq_zero_of_isParallelEndo_of_isCodazziPair`,
  `isLocallyMetallic_of_isParallelEndo_of_isCodazziPair`.
- **Quasi-metallic definition, Proposition 16 & Corollary 1** (lines 829–888): `IsQuasiMetallic`,
  `tachibanaOp_cyclic_eq`, `isQuasiMetallic_iff`, `isQuasiMetallic_iff_of_contMDiff`.

### Section 4: Generalized Conjugate Connections and their Applications

- **Definition 5 & involutivity** (lines 896–909): `AreGenConjugateConnections`,
  `genConjugateConnection`, `areGenConjugateConnections_genConjugateConnection`,
  `genConjugateConnection_genConjugateConnection`.
- **Proposition 17 ($J$-connection preservation)** (lines 911–942):
  `AreGenConjugateConnections.isParallelEndo_iff`, `isParallelEndo_genConjugateConnection_iff`.
- **Proposition 18 (coincidence of $\nabla^{*\prime}$ and $\nabla^{\dag\prime}$)** (lines 944–978):
  `AreGenConjugateConnections.apply_hom_add_apply_sub_eq_zero`,
  `AreGenConjugateConnections.apply_eq_twin`,
  `AreGenConjugateConnections.difference_eq_zero_twin`,
  `genConjugateConnection_twinMetric_eq_of_isParallelEndo`.
- **Proposition 19 (generalized conjugation of $\nabla^J$ with respect to $G$)** (lines 980–997):
  `AreGenConjugateConnections.twinMetric_jConjugateConnection`,
  `genConjugateConnection_twinMetric_jConjugateConnection_apply`,
  `difference_genConjugateConnection_twinMetric_jConjugateConnection_eq_zero`.
- **Definition 6 & Proposition 20 (dual-projective equivalence & Codazzi preservation)**
  (lines 1002–1039): `dualProjEquivConnection`, `AreDualProjEquivalent`,
  `IsCodazziEndo.of_areDualProjEquivalent`, `isCodazziEndo_of_areDualProjEquivalent`,
  `isCodazziEndo_dualProjEquivConnection`.

### Section 5: Metallic-Like Pseudo-Riemannian Manifolds

- **Definition 7** (lines 1046–1055): `IsAdjointEndoPair`, `metricAdjoint`,
  `toMetallicStructureOfIsAdjointEndoPair`, `adjointMetallicStructure`.
- **Proposition 21** (lines 1059–1078): `isAdjointEndoPair_sq_eq`,
  `isAdjointEndoPair_inv_eq_of_q_ne_zero` (with `J.q ≠ 0` explicitly stated, plus the `J.q = 0`
  case `isAdjointEndoPair_inv_eq_of_q_eq_zero`), `isAdjointEndoPair_inv`,
  `apply_eq_add_of_isAdjointEndoPair`, `apply_hom_adjoint_eq`,
  `apply_hom_conjugateConnection_adjoint_eq`.
- **Proposition 22** (lines 1080–1112):
  `isParallelEndo_adjoint_iff_conjugateConnection`,
  `isParallelEndo_iff_conjugateConnection_adjoint`.
- **Proposition 23 (Codazzi interchange)** (lines 1114–1141): `hom_adjoint_eq_of_isCodazziEndo`,
  `hom_conjugateConnection_adjoint_eq_of_isCodazziEndo`.
- **Proposition 24 & parallel remark** (lines 1143–1183):
  `derivBilinearTensor_adjoint_left`, `derivBilinearTensor_conjugateConnection_adjoint_left`,
  `derivBilinearTensor_eq_of_isAdjointEndoPair_of_isParallelEndo`.
- **Theorem 2 (Tachibana sum vanishing)** (lines 1185–1223):
  `tachibanaOp_adjoint_eq_of_isParallelEndo`,
  `tachibanaOp_eq_of_isAdjointEndoPair_of_isParallelEndo`,
  `tachibanaOp_adjoint_add_tachibanaOp_eq_zero`.

## Verification

Build the full formalization with:

```bash
lake build
```
