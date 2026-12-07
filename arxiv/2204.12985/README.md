# Quantum Linear Optics via String Diagrams (`arXiv:2204.12985v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Giovanni de Felice and Bob Coecke, *Quantum Linear Optics via String
Diagrams* (QPL 2022, `arXiv:2204.12985v1`, DOI `10.4204/EPTCS.394.6`). All definitions, theorems,
propositions, examples, and the Section 5 $\mathbf{ZX} \to \mathbf{QPath}$ translation from
`main.tex` are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2204_12985`, with every minor discrepancy in the
source prose documented and witnessed in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Quantum Linear Optics via String Diagrams*
- **Author(s)**: Giovanni de Felice, Bob Coecke
- **Copyright**: Copyright © 2022 Giovanni de Felice, Bob Coecke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.12985 (`arXiv:2204.12985v1`); DOI: https://doi.org/10.4204/EPTCS.394.6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All modules live under [`Papers/arxiv_2204_12985/`](Papers/arxiv_2204_12985/) (no umbrella `.lean` file).

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `MatPlus.lean` | §2 | Symmetric monoidal category `MatPlus` ($\mathbf{Mat}_\oplus$), block-diagonal sums, doubly stochastic matrices |
| `LinearOptics.lean` | §2 | Free monoidal category `LO`, `classicalInterp` ($\mathcal{U}$), MZIs, Prop. 2.1 (`lo_universal`), Ex. 2.1 |
| `PathCalculus.lean` | §2 | `Path` calculus generators & quotient axioms, Prop. 2.2 (`pathInterp` $\mathcal{C}$) |
| `PathCompleteness.lean` | §2 | Symmetric monoidal structure on `Path`, Prop. 2.3 (`loToPath`, `loToPath_comp_pathInterp`) |
| `PathNormalForm.lean` | §2 | Bipartite `matrixDiag` normal-form construction and composition laws |
| `PathEquivalence.lean` | §2 | Prop. 2.4 (`pathEquivMatPlus : Path ≌ MatPlus`), normal form, parallel-edge example |
| `FreeFock.lean` | §3 | Free Fock functor `freeFockFunctor`, Prop. 3.1 lax monoidal repair & strong-monoidality disproofs, `Occupation` |
| `FockPermanent.lean` | §3 | Bosonic Fock functor `bosonicFockFunctor` (Prop. 3.2), Thm. 3.1 (`bosonicFock_amplitude_eq_permanent`), Ex. 3.1 (HOM) |
| `FockHilbert.lean` | §§3–4 | Genuine $\ell^2$ Hilbert spaces `FreeFockL2`/`BosonicFockL2`, dense isometric embeddings, unitary extension `bosonicFockUnitaryL2`, unboundedness witness for $\lvert r \rvert > 1$ |
| `QPath.lean` | §4 | `QPath` generators, classical collapse to `MatPlus`, $\mathbb{C}$-linear enrichment `QPathLin`, quotient `QPath` |
| `QPathSemantics.lean` | §4 | Bosonic Fock interpretation `qpathBosonicInterp` ($\mathcal{B}$), axiom soundness |
| `QPathHilbert.lean` | §4 | $\ell^2$ Hilbert-space bridge: formal adjointness $\mathcal{B}(\mu) = \mathcal{B}(\delta)^\dagger$ (`bosonicFock_delta_mu_adjoint`), unboundedness disproofs for $\mathcal{B}(\delta)$, $\mathcal{B}(\mu)$, $\mathcal{B}(r)$, contraction bound `qpath_scalar_contraction` |
| `QPathExamples.lean` | §4 | Ex. 4.1 (`creationOp`, `annihilationOp`, CCR), Ex. 4.2 (diagrammatic HOM `qpath_hom_zero`) |
| `WeightedBipartite.lean` | §4 | `WeightedBipartiteGraph`, `PerfectMatching`, bijection with `Equiv.Perm`, permanent identity |
| `QPathNormalForm.lean` | §4 | Prop. 4.1 (`qpath_closed_normal_form`): closed diagrams reduce to `(G_d, N_d)` |
| `QPathCompleteness.lean` | §4 | Thm. 4.1 (`qpath_closed_complete`, `qpath_closed_perfect_matching_formula`), Ex. 4.3 (three-photon permanent) |
| `ZXDualRail.lean` | §5 | `ZX` calculus, `zxQubitInterp`, dual-rail encoding, states/effects, $Z$-phases, $\mathsf{BS}_H/\mathsf{BS}_X/\mathsf{BS}_Y$ |
| `ZXProtocols.lean` | §5 | Single-qubit LO universality, Ex. 5.1 (HOM), fusion, 4-photon Bell states, PBS, Zhang (2008) protocol |
| `ZXTranslation.lean` | §5 | $Z$-copy spider, 5-ancilla GHZ state (with syntactic photon counting `dualRailGHZ3_ancilla_count`), arbitrary $Z$/$X$-spiders, complete functor `zxToQPath` & `zxToQPath_sound` |

## Upstream Reuse

The formalization directly builds on canonical carriers and theorems from `Mathlib`, `TauCeti`,
and `PaperLib`:

- **`TauCeti`**: `TauCeti.TensorSignature`, `TauCeti.TensorSignature.FreeMonoidal` (free monoidal
  categories `LO`, `PathRaw`, `QPathRaw`, `ZX` and strong monoidal `lift`), `TauCeti.MorphismIdeal`
  (congruence quotients `Path`, `QPathNorm`, `QPath`), and `TauCeti.LinearAlgebra.Matrix.Permanent`
  (`Matrix.permanent_succ_column` for Laplace expansion of permanents in `QPathCompleteness.lean`).
- **`PaperLib`**: `PaperLib.LinearAlgebra.Matrix.PermanentInequality` (`PaperLib.Matrix.permanent_fin_three`
  for the explicit 6-term $3 \times 3$ permanent in Example 4.3, `QPathCompleteness.lean`).
- **`Mathlib`**: `CategoryTheory.MonoidalCategory`, `ModuleCat.{0} ℂ`, `Finsupp`, `lp` /
  `InnerProductSpace` ($\ell^2$ Hilbert spaces in `FockHilbert.lean` and `QPathHilbert.lean`),
  `Matrix.permanent`, `Matrix.unitaryGroup`, `SimpleGraph`, `Equiv.Perm`.

## Formalization Notes

Six localized discrepancies in the compiled LaTeX source `main.tex` (`arXiv:2204.12985v1`) were
identified during formalization; each is accompanied by a compiling disproof or witness under
standard Lean axioms and, where applicable, the sharp mathematical repair:

1. **Doubly stochastic vs. invertible stochastic intensity matrix (`main.tex:254`)**: Section 2
   states that $\Vert \mathcal{U}(c) \Vert^2$ is an *invertible* stochastic matrix whenever
   $\mathcal{U}(c)$ is unitary. Every unitary matrix $U$ induces a *doubly stochastic* matrix
   `entryNormSq U` (`Papers.arxiv_2204_12985.entryNormSq_isDoublyStochastic`), which need not be
   invertible: for the 50:50 beam splitter `bsMatrix`, all entries of `entryNormSq bsMatrix` equal
   $1/2$, so its determinant is $0$ (`Papers.arxiv_2204_12985.entryNormSq_bs_det_zero`).
2. **Transmission coefficient typo in Example 2.1 (`main.tex:268`)**: Example 2.1 displays the MZI
   intensity matrix $\begin{pmatrix} \sin^2\alpha & \cos^2\alpha \\ \cos^2\alpha & \sin^2\alpha \end{pmatrix}$
   and states $R + T = 1$, but writes $T = \sin^2\alpha$ instead of $T = \cos^2\alpha$ (which
   violates $R + T = 1$ at $\alpha = 0$, witnessed by
   `Papers.arxiv_2204_12985.classicalLight_transmission_typo_witness`). The formalization verifies
   the exact output $(\sin^2\alpha, \cos^2\alpha)$ in `classicalLight_mzi_left_input`.
3. **Generator label typo in Proposition 2.2 proof (`main.tex:311`)**: The prose following the
   displayed generator matrices writes $\mathcal{C}(\mu) = () : 1 \to 0$ and
   $C(\eta) = () : 1 \to 0$, intending $\mathcal{C}(\epsilon) = () : 1 \to 0$ and
   $\mathcal{C}(\eta) = () : 0 \to 1$, which match the displayed definitions at `main.tex:306-308`
   and `pathInterp_epsilon`, `pathInterp_eta`.
4. **Free Fock monoidality in Proposition 3.1 (`main.tex:383`)**: Proposition 3.1 asserts
   $\mathcal{F}(A \oplus B) = \mathcal{F}(A) \otimes \mathcal{F}(B)$ for the free (distinguishable-particle)
   Fock functor $\mathcal{F}$. For $A = \mathbb{C}$, $B = \mathbb{C}$, the 2-particle sector of
   $\mathcal{F}(A \oplus B)$ has dimension $2^2 = 4$ (words $00, 01, 10, 11$), whereas the
   degree-2 slice of $\mathcal{F}(A) \otimes \mathcal{F}(B)$ has dimension $3$ (only pairs $(0^p, 1^q)$
   with $p + q = 2$, missing the interleaved word $10$); hence the natural concatenation comparison
   `freeFockConcat` is not surjective (`Papers.arxiv_2204_12985.freeFock_laxMonoidal_μ_not_surjective`),
   and in fact no strong monoidal structure `Functor.Monoidal freeFockFunctor` exists at all
   (`Papers.arxiv_2204_12985.not_nonempty_freeFock_monoidal`). The sharp repair is that
   `freeFockFunctor` is a **lax monoidal** functor (`instLaxMonoidalFreeFockFunctor`), while the
   bosonic (symmetric) Fock functor `bosonicFockFunctor` is genuinely strong monoidal
   (`instMonoidalBosonicFockFunctor`, Proposition 3.2).
5. **Normalization factors, dagger order, and $\mathbf{Vect}_\otimes$ vs. $\mathbf{Hilb}_\otimes$ in Sections 3–4 (`main.tex:406, 412, 422, 443, 520-530, 605`)**:
   At `main.tex:406`, the displayed formula $\alpha(X) = \sqrt{n! / \prod_j a(X)_j}\,\ket{a(X)}$
   both omits the factorial on $a(X)_j$ and inverts the fraction (the adjoint of $\alpha^\dagger$
   has coefficient $\sqrt{N_{a(X)} / n!}$, as also noted in `FockPermanent.lean:100`). Similarly,
   `main.tex:443` writes $N_S = \prod_j S_j$ (missing factorials) and `main.tex:412` writes
   $N_I = \prod_j \sqrt{I_j!}$ (extra square root inside $\sqrt{N_I / n!}$), whereas the proof of
   Theorem 3.1 (`main.tex:465`) uses the standard factorial product $N_I = \prod_j I_j!$
   (`occFactorial`) so that $\lvert a^{-1}(I) \rvert = n! / N_I$. Likewise, `main.tex:422` writes
   $\alpha^\dagger \circ \alpha = \mathrm{id}$, whereas the isometry identity on the symmetric
   quotient is $\alpha \circ \alpha^\dagger = \mathrm{id}$
   (`Papers.arxiv_2204_12985.alphaMap_comp_alphaDagger`); the reversed composition
   $\alpha^\dagger \circ \alpha$ is the non-identity symmetrizing projector on
   $\mathcal{F}_2(\mathbb{C}^2)$, disproved in
   `Papers.arxiv_2204_12985.not_alphaDagger_comp_alphaMap_eq_id`. Finally, Section 4
   (`main.tex:520-530, 605`) writes $\mathcal{B} : \mathbf{QPath} \to \mathbf{Hilb}_\otimes$ and
   $\mathcal{B} : \mathbf{Mat}_\oplus \to \mathbf{Hilb}_\otimes$ over $l^2(\mathbb{N})$, while
   defining $\mathcal{B}(\delta)\ket{n} = \sum_{k=0}^n \binom{n}{k}^{1/2}\ket{k}\ket{n-k}$
   ($\ell^2$-norm $2^{n/2}$), $\mathcal{B}(\mu) = \mathcal{B}(\delta)^\dagger$, and
   $\mathcal{B}(r)\ket{n} = r^n\ket{n}$ for arbitrary $r \in \mathbb{C}$. Those generators are
   unbounded on $l^2(\mathbb{N})$ (formally disproved in `not_exists_bounded_qpath_delta`,
   `not_exists_bounded_qpath_mu`, `not_exists_bounded_qpath_scalar`, and
   `not_exists_bounded_bosonicFockMap_scalar`), so the full functors cannot target bounded linear
   maps in $\mathbf{Hilb}_\otimes$. The formalization repairs the functor target to the algebraic
   Fock spaces in `ModuleCat.{0} ℂ` ($\mathbf{Vect}_\otimes$, matching Section 3 at
   `main.tex:365, 380, 416`), embeds them densely and isometrically into Mathlib's genuine
   Hilbert spaces `FreeFockL2 m` = $\ell^2([m]^*)$ and `BosonicFockL2 m` = $\ell^2(\mathbb{N}^m)$
   (`freeFockToL2`, `bosonicFockToL2`), proves formal adjointness
   $\langle \mathcal{B}(\delta)v, w \rangle = \langle v, \mathcal{B}(\mu)w \rangle$ on the dense
   pre-Hilbert domain (`bosonicFock_delta_mu_adjoint`), and constructs the unique unitary extension
   `bosonicFockUnitaryL2 : BosonicFockL2 m ≃ₗᵢ[ℂ] BosonicFockL2 m` for every $U \in U(m)$ and
   contraction bound `qpath_scalar_contraction` for $\lvert r \rvert \le 1$.
6. **Basis-label swap in Section 5 fusion prose (`main.tex:718-719`)**: Using the paper's dual-rail
   encoding $\ket{H} = \ket{0,1}$ and $\ket{V} = \ket{1,0}$ (`main.tex:682`), $\ket{H,H} = \ket{0101}$
   and $\ket{V,V} = \ket{1010}$; `main.tex:718-719` swaps the order of $\ket{1010}$ and $\ket{0101}$
   when identifying them with $\ket{H,H}$ and $\ket{V,V}$. The formalization follows the canonical
   definition (`main.tex:682`) consistently throughout `ZXDualRail.lean`, `ZXProtocols.lean`, and
   `ZXTranslation.lean` (`dualRailFusion_sound`).

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Def. 2.1 (`main.tex:198-208`) | `MatPlus`, `LO`, `classicalInterp`, `instClassicalInterpMonoidal`, `classicalInterp_map_bsGate`, `classicalInterp_map_phaseGate` | Both define the free monoidal category $\mathbf{LO}$ generated by $\mathsf{BS}$ and $S(\alpha)$ ($\alpha \in [0, 2\pi]$) with classical monoidal functor $\mathcal{U} : \mathbf{LO} \to \mathbf{Mat}_\oplus$; all typeclasses synthesize cleanly | Matches $\mathcal{U}(a) = 1$, $\mathcal{U}(S(\alpha)) = (e^{i\alpha})$, and $\mathcal{U}(\mathsf{BS}) = \frac{1}{\sqrt{2}}\begin{pmatrix} i & 1 \\ 1 & i \end{pmatrix}$ | `TauCeti.TensorSignature.FreeMonoidal`, `MatPlus` over `Matrix (Fin m) (Fin n) ℂ` | Non-vacuous on `bsGate`, `phaseGate`; exact unitary matrix entries checked without totalization leaks | `FAITHFUL` |
| MZI formula (`main.tex:210-216`) | `mziCircuit`, `mziMatrix`, `classicalInterp_mziCircuit` | Arbitrary phases $\alpha, \beta : \mathbb{R}$ matching source parameters | Exact equality $\mathcal{U}(\mathsf{MZI}(\alpha, \beta)) = i e^{i\alpha}\begin{pmatrix} -e^{i\beta}\sin\alpha & \cos\alpha \\ e^{i\beta}\cos\alpha & \sin\alpha \end{pmatrix}$ | `LO`, `classicalInterp`, `Matrix (Fin 2) (Fin 2) ℂ` | Verified for all $\alpha, \beta \in \mathbb{R}$ including $\alpha = 0, \pi/2$ | `FAITHFUL` |
| Prop. 2.1 (`main.tex:235-238`) | `lo_universal` | Arbitrary mode count $m : \mathbb{N}$ and unitary $U \in U(m)$ (`Matrix.unitaryGroup (Fin m) ℂ`) matching source | Existence of $c : \mathsf{loModes}\; m \longrightarrow \mathsf{loModes}\; m$ in `LO` with `loMatrix c = U` | `LO`, `loModes`, `loMatrix`, `Matrix.unitaryGroup` | Proved unconditionally by Reck-style 2-mode Givens decomposition with no external axioms or dimension restrictions | `FAITHFUL` |
| Intensity matrix remark (`main.tex:252-255`) | `entryNormSq_isDoublyStochastic`, `entryNormSq_bs_det_zero` | Any $U \in U(m)$ for `entryNormSq_isDoublyStochastic`; concrete `bsMatrix` for determinant disproof | Proves `entryNormSq U` is doubly stochastic and disproves invertibility on `bsMatrix` (`det = 0`) | `entryNormSq`, `IsDoublyStochastic`, `bsMatrix` | Concrete non-degenerate 2-mode unitary witness `bsMatrix`; logged in `## Formalization Notes` | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Ex. 2.1 (`main.tex:257-271`) | `classicalLight_bs_entryNormSq`, `classicalLight_bs_output`, `classicalLight_mzi_entryNormSq`, `classicalLight_mzi_left_input`, `classicalLight_transmission_typo_witness` | Normalized input $I : \mathrm{Fin}\; 2 \to \mathbb{R}$ with $I_0 + I_1 = 1$, arbitrary $\alpha, \beta : \mathbb{R}$ | Exact BS output $(1/2, 1/2)$ and MZI output $(\sin^2\alpha, \cos^2\alpha)$, plus witness that $R = T = \sin^2\alpha$ fails $R + T = 1$ at $\alpha = 0$ | `entryNormSq`, `bsMatrix`, `mziMatrix` | Exact matrix-vector multiplication on $\mathbb{R}^2$; prose typo logged in `## Formalization Notes` | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Prop. 2.2 (`main.tex:299-315`) | `Path`, `pathInterp`, `instMonoidalPathInterp`, `instBraidedPathInterp` | Free monoidal signature `pathSig` quotiented by `PathAxiom` (Fig. 1 bialgebra, symmetry, semiring rules); zero extra hypotheses | Strong symmetric monoidal functor $\mathcal{C} : \mathbf{Path} \to \mathbf{Mat}_\oplus$ matching all six generator matrices | `TauCeti.TensorSignature.FreeMonoidal`, `TauCeti.MorphismIdeal`, `MatPlus` | Generator matrices verified on `delta`, `epsilon`, `mu`, `eta`, `sigma`, `scalar`; `main.tex:311` prose typo noted | `FAITHFUL` |
| Prop. 2.3 (`main.tex:317-326`) | `loToPath`, `instMonoidalLoToPath`, `loToPath_comp_pathInterp` | No extra hypotheses; compares functors $\mathbf{LO} \to \mathbf{Mat}_\oplus$ | Strict functor equality `loToPath ⋙ pathInterp = classicalInterp` matching $\mathcal{U} = F \mathbin{;} \mathcal{C}$ | `LO`, `Path`, `MatPlus`, `loToPath`, `pathInterp`, `classicalInterp` | Verified on both generating gates `bsGate` and `phaseGate` and monoidal coherence | `FAITHFUL` |
| Normal form & example (`main.tex:328-344`) | `matrixDiag`, `path_normal_form`, `path_normal_form_parallel_example` | Any `Path` morphism $f : X \to Y$ (`path_normal_form`) and concrete 2-wire parallel-edge diagram | Every `Path` morphism equals `pathObjIso` conjugated with `matrixDiag (pathInterp.map f)`; parallel edges sum to scalar $2$ | `Path`, `matrixDiag`, `pathInterp` | Verified on non-trivial parallel-edge diagram (`main.tex:340`) | `FAITHFUL` |
| Prop. 2.4 (`main.tex:346-349`) | `pathEquivMatPlus`, `matPlusToPath`, `instMonoidalMatPlusToPath`, `pathInterp_full`, `pathInterp_faithful`, `pathInterp_essSurj` | No extra hypotheses; full category `Path` over $\mathbb{C}$ | Monoidal equivalence `Path ≌ MatPlus` (`pathEquivMatPlus`) whose forward functor is `pathInterp` | `Path`, `MatPlus`, `CategoryTheory.Equivalence` | Fullness, faithfulness, essential surjectivity, and monoidal inverse `matPlusToPath` proved directly from `path_normal_form` | `FAITHFUL` |
| Prop. 3.1 (`main.tex:379-387`) | `freeFockFunctor`, `instLaxMonoidalFreeFockFunctor`, `freeFock_laxMonoidal_μ_not_surjective`, `not_nonempty_freeFock_monoidal`, `freeFockToL2` | Full category `MatPlus` into `ModuleCat.{0} ℂ`; zero domain narrowing | Constructs `freeFockFunctor` with $A^{\otimes n}$ on sector $n$, lax monoidal `instLaxMonoidalFreeFockFunctor`, dense isometric embedding `freeFockToL2` into $\ell^2([m]^*)$, and disproves strong monoidality (`not_nonempty_freeFock_monoidal`) | `FreeFock`, `FreeFockL2`, `FreeFockSector`, `ModuleCat.{0} ℂ`, `CategoryTheory.Functor.LaxMonoidal` | Concrete $1 \oplus 1$ degree-2 counterexample ($4 \neq 3$); repaired as lax monoidal in `## Formalization Notes` | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Prop. 3.2 (`main.tex:415-424`) | `bosonicFockFunctor`, `bosonicTensorEquiv`, `instMonoidalBosonicFockFunctor`, `alphaMap_comp_alphaDagger`, `not_alphaDagger_comp_alphaMap_eq_id`, `bosonicFockToL2`, `bosonicFockUnitaryL2` | Full category `MatPlus` into `ModuleCat.{0} ℂ` with `Occupation` basis $\Phi_{m,n}$ | Strong monoidal functor $\mathcal{B} : \mathbf{Mat}_\oplus \to \mathbf{Vect}_\otimes$ with $\mathcal{B}_n(A) = \alpha A^{\otimes n} \alpha^\dagger$, $\mathcal{B}(A \oplus B) \cong \mathcal{B}(A) \otimes \mathcal{B}(B)$, $\alpha \circ \alpha^\dagger = \mathrm{id}$, disproof of $\alpha^\dagger \circ \alpha = \mathrm{id}$, dense embedding `bosonicFockToL2`, and unitary Hilbert extension `bosonicFockUnitaryL2` for $U \in U(m)$ | `BosonicFock`, `BosonicFockL2`, `BosonicFockSector`, `Occupation`, `alphaMap`, `alphaDagger`, `ModuleCat.{0} ℂ` | Cardinality $\lvert \Phi_{m,n} \rvert = \binom{m+n-1}{n}$ (`card_occupation`), exact `occFactorial`, disproof at $m=n=2$ in `## Formalization Notes` | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Def. 3.1 & Def. 3.2 (`main.tex:428-449`) | `functorialProb`, `sum_functorialProb_eq_one`, `submatrixOcc`, `permanentProb` | Any $m, n : \mathbb{N}$, $m \times m$ matrix $U$ (unitary for probability normalization), and $I, J \in \Phi_{m,n}$ | Matches $P_c^{\mathcal{B}}(J \mid I) = \lvert \bra{J}\mathcal{B}(U)\ket{I} \rvert^2$ and $P_c(J \mid I) = \frac{1}{N_I N_J}\lvert \mathrm{Perm}(U_{I,J}) \rvert^2$ with $N_S = \prod_j S_j!$ | `BosonicFock`, `Occupation`, `Matrix.permanent`, `occFactorial` | Exact factorial normalization verified; probability sum equals $1$ for unitary $U$ (`sum_functorialProb_eq_one`) | `FAITHFUL` |
| Thm. 3.1 (`main.tex:453-472`) | `bosonicFock_amplitude_eq_permanent`, `functorialModel_eq_permanentModel` | Holds for *all* $m \times m$ complex matrices $U$ (generalizing unitary $U$ in the source statement) and all $I, J \in \Phi_{m,n}$ | $\bra{J}\mathcal{B}(U)\ket{I} = \mathrm{Perm}(U_{I,J}) / \sqrt{N_I N_J}$ and `functorialProb U I J = permanentProb U I J` | `bosonicAmplitude`, `submatrixOcc`, `Matrix.permanent`, `occFactorial` | Strictly generalizes from unitary $U$ to arbitrary complex $U$; non-degenerate witness in Ex. 3.1 (`hom_bs_amplitudes`) | `GENERALIZES` |
| Ex. 3.1 (`main.tex:474-487`) | `occ20`, `occ11`, `occ02`, `hom_unscaled_permanents`, `hom_bs_amplitudes`, `hom_bs_probs` | Concrete beam splitter `bsMatrix` and input $I = (1,1)$ | Unscaled permanents $2i, 0, 2i$, exact amplitudes $i/\sqrt{2}, 0, i/\sqrt{2}$, and probabilities $1/2, 0, 1/2$ | `bsMatrix`, `bosonicAmplitude`, `functorialProb`, `Matrix.permanent` | Exact evaluation with zero approximations | `FAITHFUL` |
| $\mathbf{QPath}$ & classical collapse (`main.tex:506-518`) | `QPath`, `pathToQPath`, `classical_collapse_ket`, `classical_collapse_bra`, `qpathMatPlusCouponEquiv` | Free monoidal category with $\ket{n}, \bra{n}$ generators enriched over $\mathbb{C}$ and quotiented by `QPathRel` | Exact bijection between monoidal functors `QPathRaw → MatPlus` and `PathRaw → MatPlus` since $0$ is zero object in `MatPlus` | `TauCeti.TensorSignature.FreeMonoidal`, `TauCeti.MorphismIdeal`, `Finsupp`, `MatPlus` | Genuine $\mathbb{C}$-linear monoidal quotient category; no proxy tuples | `FAITHFUL` |
| Bosonic semantics of $\mathbf{QPath}$ (`main.tex:520-549`) | `qpathBosonicInterp`, `qpathIdeal_le_ker_bosonic`, `bosonicFock_delta_apply`, `bosonicFock_mu_apply`, `bosonicFock_scalar_apply`, `bosonicFock_delta_mu_adjoint`, `not_exists_bounded_qpath_delta`, `not_exists_bounded_qpath_mu`, `not_exists_bounded_qpath_scalar`, `qpath_scalar_contraction`, `pathToQPathBosonicNatIso` | All `QPath` generators and Figure 2 axioms (`QPathRel`) | Sound strong monoidal $\mathbb{C}$-linear functor $\mathcal{B} : \mathbf{QPath} \to \mathbf{Vect}_\mathbb{C}$ extending `pathInterp ⋙ bosonicFockFunctor` with exact formulas for $\delta, \mu, r, \ket{n}, \bra{n}$, formal adjointness $\mathcal{B}(\mu) = \mathcal{B}(\delta)^\dagger$, and unboundedness disproofs showing why bounded operators on $l^2(\mathbb{N})$ cannot serve as target | `QPath`, `bosonicFockFunctor`, `BosonicFockL2`, `ModuleCat.{0} ℂ`, `Finsupp`, `lp` | Soundness of every classical and quantum rewrite rule proved directly in `QPathSemantics.lean`; `Hilb_tensor` unboundedness witnessed in Lean and logged in `## Formalization Notes` | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Ex. 4.1 (`main.tex:551-557`) | `creationOp`, `annihilationOp`, `qpathBosonicInterp_creationOp`, `qpathBosonicInterp_annihilationOp_zero`, `qpathBosonicInterp_annihilationOp_succ`, `qpath_creation_annihilation_comm` | Single-mode `QPath` diagrams $a^\dagger$ and $a$ | Exact actions $a^\dagger \ket{n} = \sqrt{n+1}\ket{n+1}$, $a\ket{0}=0$, $a\ket{n+1}=\sqrt{n+1}\ket{n}$, and diagrammatic CCR $a^\dagger \mathbin{;} a - a \mathbin{;} a^\dagger = \mathrm{id}$ (i.e. $[a, a^\dagger] = 1$) in `QPath` | `QPath`, `qpathBosonicInterp`, `bosonicKet1` | Proved purely diagrammatically inside `QPath` using the branching rule | `FAITHFUL` |
| Ex. 4.2 (`main.tex:559-564`) | `twoModeBipartite`, `qpath_two_mode_matrix_eval`, `pathToQPath_pathBS`, `qpath_hom_zero` | Concrete 50:50 beam splitter `pathBS` on input/output $(1,1)$ | Pure diagrammatic equality $\bra{1,1} \mathsf{BS} \ket{1,1} = 0$ inside `QPath` | `QPath`, `pathToQPath`, `pathBS` | Proved purely by `QPath` rewriting without passing through `qpathBosonicInterp` | `FAITHFUL` |
| Prop. 4.1 (`main.tex:583-591`) | `WeightedBipartiteGraph`, `bipartiteClosedDiagramNorm`, `qpath_closed_normal_form` | Any closed raw diagram `d : 𝟙_ QPathRaw ⟶ 𝟙_ QPathRaw` (reduced in `QPathNorm` using only `Path` axioms, symmetric PROP naturality, and normalization) | Existence of a single pair `(G, N)` (weighted bipartite graph `G` and normalization scalar `N : ℂ`) representing `d` as `N • bipartiteClosedDiagramNorm p q G.weight` in `QPathNorm` (with arbitrary linear combinations handled in `qpath_closed_eq_scalar`) | `QPathRaw`, `QPathNorm`, `WeightedBipartiteGraph`, `bipartiteClosedDiagramNorm` | Non-vacuous on `qKet 1 ≫ qBra 1` and multi-photon diagrams; proved by structural induction over `QPathRaw` | `FAITHFUL` |
| Thm. 4.1 (`main.tex:603-630`) | `PerfectMatching`, `perfectMatchingWeightSum_eq_permanent`, `qpath_bipartiteClosed_eq_perfectMatchingWeightSum`, `qpath_closed_perfect_matching_formula`, `qpath_closed_eq_scalar`, `qpath_closed_complete` | Any closed diagram $d : I \to I$ (or pair $d_1, d_2$) in `QPath` | Every bipartite closed diagram reduces diagrammatically to `perfectMatchingWeightSum G • id`; every closed diagram satisfies $\mathcal{B}(d) = \sum N_i \sum_M \prod_{e \in M} w_e$; $\mathcal{B}(d_1) = \mathcal{B}(d_2) \iff d_1 = d_2$ | `QPath`, `WeightedBipartiteGraph`, `PerfectMatching`, `Matrix.permanent`, `TauCeti.LinearAlgebra.Matrix.Permanent` | Uses `Matrix.permanent_succ_column` from `TauCeti`; completeness proved bi-directionally | `FAITHFUL` |
| Ex. 4.3 (`main.tex:632-643`) | `qpath_three_photon_example`, `qpath_three_photon_example_scalar`, `qpath_three_photon_witness` | Arbitrary $3 \times 3$ weight matrix $w : \mathrm{Fin}\; 3 \to \mathrm{Fin}\; 3 \to \mathbb{C}$ | Closed 3-photon `QPath` diagram reduces to the 6-term permanent sum (`PaperLib.Matrix.permanent_fin_three`) with concrete non-zero numeric witness `qpath_three_photon_witness` | `QPath`, `bipartiteClosedDiagram`, `PaperLib.LinearAlgebra.Matrix.PermanentInequality` | Direct reuse of `PaperLib.Matrix.permanent_fin_three`; non-degenerate numeric witness evaluated | `FAITHFUL` |
| Dual-rail single-qubit primitives & universality (`main.tex:659-698`) | `ZX`, `zxQubitInterp`, `dualRailEmbed`, `dualRailProj`, `dualRailEmbed_comp_proj`, `dualRailKetH`, `dualRailKetV`, `dualRailKetPlus`, `dualRailBraH`, `dualRailBraV`, `dualRailBraPlus`, `dualRailZPhase`, `loBSH`, `loBSX`, `loBSY`, `dualRailBSH`, `pathToQPath_loBSH`, `dualRailBSH_sound`, `dualRail_singleQubit_universal_lo`, `loBS_eq_phases_loBSH` | Arbitrary single-qubit phase $\alpha : \mathbb{R}$ and arbitrary $2 \times 2$ unitary $U \in U(2)$ | Exact dual-rail soundness of $\ket{H}, \ket{V}, \ket{+}, \bra{H}, \bra{V}, \bra{+}, Z(\alpha), \mathsf{BS}_H$; every $U \in U(2)$ realized in `LO` acting on `dualRailEmbedFock` | `ZX`, `QubitMod`, `BosonicFock 2`, `QPath`, `LO`, `lo_universal` | Split monic embedding verified (`dualRailEmbed_comp_proj`); pure diagrammatic `pathToQPath_loBSH` | `FAITHFUL` |
| Ex. 5.1 (`main.tex:700-704`) | `dualRail_hom_bs`, `dualRail_hom_bsH` | Concrete beam splitters `pathBS` and `dualRailBSH` on $\ket{1,1} \to \bra{1,1}$ | Both HOM diagrams vanish identically in `QPath` | `QPath`, `pathBS`, `dualRailBSH` | Pure diagrammatic proofs in `QPath` | `FAITHFUL` |
| Fusion measurements (`main.tex:706-719`) | `dualRailFusion`, `dualRailFusion_sound` | No extra hypotheses; acts on `dualRailQubit ⊗ dualRailQubit` | Intertwines `qubitFusion` ($\ket{H,H} \mapsto \ket{H}$, $\ket{V,V} \mapsto \ket{V}$, $\ket{H,V}, \ket{V,H} \mapsto 0$) with `dualRailEmbed` | `QPath`, `qubitFusion`, `dualRailEmbed`, `qpathBosonicInterp` | Consistent with `main.tex:682` encoding; prose swap at `main.tex:718-719` logged in `## Formalization Notes` | `FAITHFUL` |
| Bell states (`main.tex:721-733`) | `qBellCircuit`, `qpathBosonicInterp_qBellCircuit`, `dualRailBellPlus`, `dualRailBellMinus`, `dualRailBellPlusBS`, `dualRailBellPlus_eval`, `dualRailBellMinus_eval`, `dualRailBellPlus_bs_eval` | Parametric interferometer weights $a,b,c,d \in \mathbb{C}$ satisfying HOM condition $ad + bc = 0$; instantiated on concrete unitary matrices | Evaluates `dualRailBellPlus` to $\ket{H,H} + \ket{V,V}$, `dualRailBellMinus` to $\ket{H,H} - \ket{V,V}$, and `dualRailBellPlusBS` to $i(\ket{H,H} + \ket{V,V})$ via branching + HOM cancellation | `QPath`, `qTwoModeHOM`, `qpathBosonicInterp` | All four $\ket{1,1}$ ancilla branches cancel algebraically via `hHOM` | `FAITHFUL` |
| PBS & Zhang (2008) protocol (`main.tex:735-748`) | `loSwap`, `loSwap_matrix`, `loPBS`, `qPBS`, `qPBS_fusion_sound`, `qPBS_transpose_sound`, `zhang2008BellProtocol`, `zhang2008BellProtocol_eval` | No extra hypotheses; 4-mode PBS in `LO` and `QPath` | Exact 2-mode swap in `LO`, PBS post-selected fusion and transpose soundness, and exact equality of `zhang2008BellProtocol` with `dualRailBellPlus` ($\ket{H,H} + \ket{V,V}$) | `LO`, `QPath`, `qpathBosonicInterp`, `dualRailEmbed`, `dualRailProj` | All 16 input branches of Zhang (2008) explicitly evaluated and verified | `FAITHFUL` |
| Spiders, GHZ & $\mathbf{ZX} \to \mathbf{QPath}$ (`main.tex:650-651, 750-760`) | `dualRailZCopy`, `dualRailZCopy_sound`, `dualRailGHZ3`, `dualRailGHZ3Raw`, `dualRailGHZ3_eval`, `dualRailGHZ3_ancilla_count`, `dualRailSwap`, `dualRailSwap_sound`, `dualRailZSpider`, `dualRailXSpider`, `zxToQPath`, `dualRailEmbedObj`, `dualRailProjObj`, `dualRailEmbedObj_comp_proj`, `zxToQPath_sound`, `dualRailEmbedNatTrans`, `zxQubitInterp_eq_dualRail` | Arbitrary $\mathbf{ZX}$ diagram $d : X \to Y$ across all objects and $Z$/$X$-spiders $Z_m^n(\alpha), X_m^n(\alpha)$ | Exact 5-ancilla GHZ state $\ket{H,H,H} + \ket{V,V,V}$ (with syntactic photon counts 8 input creations, 5 detectors, $8 - 3 = 5$ ancillas on `dualRailGHZ3Raw`), natural split-monic dual-rail embedding `dualRailEmbedNatTrans : zxQubitInterp ⟶ zxToQPath ⋙ qpathBosonicInterp`, and exact recovery `zxQubitInterp_eq_dualRail` | `ZX`, `QPath`, `QPathRaw`, `zxQubitInterp`, `qpathBosonicInterp`, `TauCeti.TensorSignature.FreeMonoidal` | Structural induction over all 11 free-monoidal morphism constructors; split-monicity proved for every object $X : \mathbf{ZX}$; syntactic photon count verified on `dualRailGHZ3Raw` | `FAITHFUL` |
