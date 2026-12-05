# Formalization of *On the Pre- and Promonoidal Structure of Spacetime* (`arxiv-2206.09678`)

## Source & Attribution

- **Title**: *On the Pre- and Promonoidal Structure of Spacetime*
- **Author(s)**: James Hefford, Aleks Kissinger
- **Copyright**: Copyright © 2022 James Hefford, Aleks Kissinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.09678 (`arXiv:2206.09678v1`); DOI: https://doi.org/10.4204/EPTCS.380.17; EPTCS 380, 2023, pp. 284-306
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes the mathematical definitions, constructions, lemmas, propositions, and
theorems of Hefford and Kissinger (*On the Pre- and Promonoidal Structure of Spacetime*,
`arXiv:2206.09678v1`, EPTCS 380, 2023, pp. 284–306) in Lean 4 under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatic
assumptions.

Two source discrepancies in the compiled preprint are documented in full under
[Formalization Notes](#formalization-notes), each accompanied by formalized 1+1D Minkowski
counterexamples under standard Lean axioms and sharp repairs proved for arbitrary time-oriented
Lorentzian manifolds:

1. **Section 3.2 Proposition (`main.tex:345-353`)**: `Slice` and `Space` do not admit categorical
   equalisers or coequalisers in general, and the formula $\mathcal{C}[A, B] \setminus (f \mathbin{\triangle} g)$
   omits curves in $\mathcal{C}[A, A] \setminus \mathcal{C}[A, B]$. Taking the complement inside
   $\mathcal{C}[A, A]$ (respectively $\mathcal{C}[B, B]$) defines canonical **weak equalisers**
   and **weak coequalisers** in both `Slice` and `Space`.
2. **Section 5 Proposition, Lemmas `prop:or2` and `prop:oor_functor`, and Theorem `thm:kernel`
   (`main.tex:514-528`, `546-568`, `628-633`, `901-939`)**: Under the directed causal-curve
   hom-sets $\mathcal{P}(\mathcal{C}[A, B])$, the union whiskering, disjunction natural
   transformation, and kernel cowedge formulas can fail to land in the target hom-sets/presheaves
   (and the diagonal inverse $S \mapsto (S, S)$ in `main.tex:935` is ill-typed). Lemma `prop:or1`
   and the representability characterization of $(X \varovee Y)(-)$ hold on directed `Slice`, while
   every result of Section 5 holds unconditionally on the undirected causal-curve categories
   `UndirSpace` and `UndirSlice` ($\mathrm{Hom}(A, B) = \mathcal{P}(\mathcal{C}[A] \cap \mathcal{C}[B])$)
   with the corrected multiplication inverse $S \mapsto (S, S \cap \mathcal{C}[X] \cap \mathcal{C}[Y])$.

## Refuted Key Results

1. **Section 3.2 Proposition (`main.tex:345-353`, `arXiv:2206.09678v1`)** — Disproved under
   standard Lean axioms in [`SliceCategory.lean`](Papers/arxiv_2206_09678/SliceCategory.lean) by
   `Papers.arxiv_2206_09678.paperEqualizerFormula_not_weakEqualizer`,
   `Papers.arxiv_2206_09678.not_hasEqualizer_slice_minkowski`,
   `Papers.arxiv_2206_09678.not_hasCoequalizer_slice_minkowski`,
   `Papers.arxiv_2206_09678.not_hasEqualizer_space_minkowski`, and
   `Papers.arxiv_2206_09678.not_hasCoequalizer_space_minkowski` (with sharp general
   weak-equaliser and weak-coequaliser repairs; see [Formalization Notes](#formalization-notes)).
   Downstream results not formalized (depend on refuted Section 3.2 Proposition): None — all
   remaining sections of the paper are independent and formalized in full.
2. **Section 5 Proposition, Lemmas `prop:or2` and `prop:oor_functor`, and Theorem `thm:kernel`
   under directed hom-sets (`main.tex:514-528`, `546-568`, `628-633`, `901-939`,
   `arXiv:2206.09678v1`)** — Directed set-theoretic formulas disproved under standard Lean axioms
   in [`UnionStructure.lean`](Papers/arxiv_2206_09678/UnionStructure.lean) by
   `Papers.arxiv_2206_09678.not_directedSpace_whiskerLeft_subset_minkowski`,
   `Papers.arxiv_2206_09678.not_directedSpace_whiskerRight_subset_minkowski`,
   `Papers.arxiv_2206_09678.not_directedDisj_mapLeft_subset_minkowski`,
   `Papers.arxiv_2206_09678.not_directedDisj_mapRight_subset_minkowski`,
   `Papers.arxiv_2206_09678.not_directedKernel_cowedge_subset_minkowski`, and
   `Papers.arxiv_2206_09678.not_kernel_diag_inverse_subset_minkowski`.
   Downstream results not formalized (depend on refuted directed Section 5 claims): None — Lemma
   `prop:or1` and representability hold directly on directed `Slice`, and all remaining Section 5
   claims are faithfully proved on the repaired undirected causal-curve categories `UndirSpace` and
   `UndirSlice` (see [`UnionStructure.lean`](Papers/arxiv_2206_09678/UnionStructure.lean),
   [`UndirSliceKernel.lean`](Papers/arxiv_2206_09678/UndirSliceKernel.lean), and [Formalization Notes](#formalization-notes)).

## Module Map

### Paper Modules (`namespace Papers.arxiv_2206_09678`)

| Module | Paper Section | Contents |
|---|---|---|
| [`Papers/arxiv-2206.09678.lean`](Papers/arxiv_2206_09678/) | Umbrella | Exports all seven paper modules |
| [`Spacetime.lean`](Papers/arxiv_2206_09678/Spacetime.lean) | §3.1, §4 (`lem:tinycurves`) | Smooth future-directed causal paths/curves up to reparameterization, causal precedence, slices, jointly spacelike slices, $\mathcal{C}[A, B]$, Lemma `lem:tinycurves` (`exists_causalCurve_mem_not_mem`), and 1+1D Minkowski spacetime witnesses |
| [`SliceCategory.lean`](Papers/arxiv_2206_09678/SliceCategory.lean) | §3.2 | `SliceObj`, `SpaceObj`, categories, weak equalisers/coequalisers + 2D Minkowski disproofs of strict equalisers/coequalisers, binary products/coproducts of disjoint jointly spacelike slices (`prop:sliceprocopro`), and general spacetime (plus 2D Minkowski) non-monoidality theorems under union and intersection |
| [`PromonoidalSlice.lean`](Papers/arxiv_2206_09678/PromonoidalSlice.lean) | §4 | Conjunction presheaf `conjPresheaf`, `prop:oand_nat`, `prop:oand_functor`, symmetric promonoidal structure on `SliceObj` (`prop:sliceispro`), representability iff jointly spacelike (`thm:timelike_intersection`), and non-representability of the unit presheaf |
| [`UnionStructure.lean`](Papers/arxiv_2206_09678/UnionStructure.lean) | §5 | Directed disjunction presheaf (`prop:or1`, representability iff jointly spacelike), 2D Minkowski counterexamples to directed union/disjunction/kernel formulas, undirected `UndirSpaceObj`/`UndirSliceObj`, and strict premonoidal structure on `UndirSpaceObj` under union |
| [`UndirSliceKernel.lean`](Papers/arxiv_2206_09678/UndirSliceKernel.lean) | §5 | Symmetric promonoidal structure on `UndirSliceObj`, disjunction funny-tensor functor `undirDisjFunnyFunctor` (`prop:or2`, `prop:oor_functor`), representability iff jointly spacelike, and multiplicative kernel theorem (`thm:kernel`, `undirDisjMultiplicativeKernel`) |
| [`SpacetimeLogic.lean`](Papers/arxiv_2206_09678/SpacetimeLogic.lean) | §6 | Logical interpretation of $\varowedge$ and $\varovee$ in 1+1D Minkowski spacetime for same-time and time-separated half-line slices, with explicit curve specifications and probe witnesses |
| [`PartiallyMonoidal.lean`](Papers/arxiv_2206_09678/PartiallyMonoidal.lean) | §2.1, App. A | Day's monoidal–promonoidal theorem (`prop:monoidal_promonoidal`), cosieve partially monoidal vs. representable-or-empty promonoidal categories (`prop:partpro`), Bénabou's 1–1 correspondence, Bénabou–Loregian equivalence (`Profunctor ≌ TwoSidedDiscreteFibration`), and maximal partial tensor span 2-cell into `Sec(⊗)` instantiated on `SliceObj` |

### Reusable Library Modules Used (`PaperLib`)

- `PaperLib.Geometry.Lorentzian.Basic`: time-oriented Lorentzian manifolds, future causal
  vectors/curves, and 1+1D Minkowski spacetime (`minkowskiTimeOrientation2`).
- `PaperLib.CategoryTheory.Monoidal.Premonoidal`: binoidal, premonoidal, and strict
  premonoidal categories, central morphisms, and the funny tensor product `FunnyTensor`.
- `PaperLib.CategoryTheory.Monoidal.Promonoidal`: promonoidal and symmetric promonoidal
  categories via profunctor coends, and multiplicative kernels (`MultiplicativeKernel`).
- `PaperLib.CategoryTheory.Monoidal.PromonoidalMonoidal`: Day's correspondence between monoidal
  (respectively symmetric monoidal) categories and representable promonoidal (respectively
  symmetric promonoidal) categories.
- `PaperLib.CategoryTheory.FiberedCategory.DiscreteBifibration`: two-sided discrete fibrations,
  category of sections `Profunctor.Sections`, and the Bénabou–Loregian equivalence
  `TwoSidedDiscreteFibration.equivProfunctor`.
- `PaperLib.CategoryTheory.Monoidal.PartiallyMonoidal`: opisofibrations, Gogioso–Genovese
  partial functors, cosieves, Bénabou's correspondence, partially monoidal categories, and the
  maximal representable partial tensor span functor `representableToSections`.
- `PaperLib.CategoryTheory.Monoidal.PartiallyPromonoidal`: coend compatibility for cosieve
  partial functors and the canonical promonoidal structure `PartiallyMonoidalCategory.toPromonoidalCategory`
  with representable unit and representable-or-empty tensor fibers.

## Formalization Notes

All counterexamples below are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on 1+1-dimensional Minkowski spacetime
(`PaperLib.Geometry.Lorentzian.Basic.minkowskiTimeOrientation2`), and every repaired statement
is proved for arbitrary time-oriented Lorentzian manifolds.

### 1. Equalisers and Coequalisers in `Slice` and `Space` (Section 3.2, `main.tex:345-353`)

- **Compiled claim (`main.tex:345-353`, `arXiv:2206.09678v1`)**: The Proposition in Section 3.2
  states that $\mathsf{Slice}$ and $\mathsf{Space}$ have equalisers and coequalisers, given for
  parallel arrows $f, g \colon A \to B$ by the complement of the symmetric difference
  $(f \mathbin{\triangle} g)^c = \mathcal{C}[A, B] \setminus (f \mathbin{\triangle} g)$ viewed as
  an endomorphism $A \to A$ (respectively $B \to B$).
- **Discrepancy**: Two issues arise:
  1. Taking the complement inside $\mathcal{C}[A, B]$ omits curves in
     $\mathcal{C}[A, A] \setminus \mathcal{C}[A, B]$, which satisfy $f \circ h = g \circ h$
     vacuously (they lie in neither $f$ nor $g$). Consequently,
     $\mathcal{C}[A, B] \setminus (f \mathbin{\triangle} g)$ does not factor all equalising forks,
     and fails to be even a weak equaliser.
  2. Even after replacing the ambient set with $e = \mathcal{C}[A, A] \setminus (f \mathbin{\triangle} g)$
     (respectively $\mathcal{C}[B, B] \setminus (f \mathbin{\triangle} g)$), the universal
     factorisation is not unique: curves in $\mathcal{C}[A, A] \setminus \mathcal{C}[A, B]$ lie
     *inside* $e$ (so toggling them changes $e \circ u = e \cap u$), whereas curves in
     $f \mathbin{\triangle} g$ lie *outside* $e$ and can be freely added to or removed from a
     mediating morphism $u \colon C \to A$ inside $\mathcal{C}[C, A] \cap (f \mathbin{\triangle} g)$
     without changing $e \cap u$ (for example, when $C = A$ and $f \mathbin{\triangle} g \neq \varnothing$,
     both $h$ and $h \cup (f \mathbin{\triangle} g)$ satisfy $e \circ u = h$). More strongly, no
     categorical equaliser $\iota \colon E \to A$ (respectively coequaliser $\pi \colon B \to Q$)
     exists at all in general: every monomorphism $\iota \colon E \to A$ in $\mathsf{Slice}$ or
     $\mathsf{Space}$ equals $\mathcal{C}[E]$ (and every epimorphism $\pi \colon B \to Q$ equals
     $\mathcal{C}[Q]$), which forces any candidate equaliser of $f = \{\gamma_{[0,1]}\}$ and
     $g = \varnothing$ on $A = \{(0, 0)\}$, $B = \{(0, 1)\}$ to contain
     $\gamma_{[0, 1/2]} \in \mathcal{C}[A, A] \setminus \mathcal{C}[A, B]$ in $\mathcal{C}[E]$ and
     hence also $\gamma_{[0,1]} \in \mathcal{C}[E]$, contradicting $f \circ \iota = g \circ \iota$
     (and dually for coequalisers via $\gamma_{[1/2, 1]}$).
- **Formalized counterexamples (1+1D Minkowski spacetime, `SliceCategory.lean`)**:
  Taking $A = \{(0, 0)\}$, $B = \{(0, 1)\}$, $f = \{\gamma_{[0,1]}\}$, and $g = \varnothing$:
  - `Papers.arxiv_2206_09678.paperEqualizerFormula_not_weakEqualizer`
  - `Papers.arxiv_2206_09678.not_hasEqualizer_slice_minkowski`
  - `Papers.arxiv_2206_09678.not_hasCoequalizer_slice_minkowski`
  - `Papers.arxiv_2206_09678.not_hasEqualizer_space_minkowski`
  - `Papers.arxiv_2206_09678.not_hasCoequalizer_space_minkowski`
- **Sharp repair (`SliceCategory.lean`)**: Defining the complement inside $\mathcal{C}[A, A]$
  (respectively $\mathcal{C}[B, B]$) yields a canonical **weak equaliser** (respectively **weak
  coequaliser**) for every parallel pair $f, g \colon A \to B$ in both $\mathsf{Slice}$ and
  $\mathsf{Space}$:
  - `Papers.arxiv_2206_09678.weakEqualizerHom`, `weakEqualizerHom_condition`,
    `weakEqualizerHom_fac`
  - `Papers.arxiv_2206_09678.weakCoequalizerHom`, `weakCoequalizerHom_condition`,
    `weakCoequalizerHom_fac`
  - `Papers.arxiv_2206_09678.spaceWeakEqualizerHom`, `spaceWeakEqualizerHom_condition`,
    `spaceWeakEqualizerHom_fac`
  - `Papers.arxiv_2206_09678.spaceWeakCoequalizerHom`, `spaceWeakCoequalizerHom_condition`,
    `spaceWeakCoequalizerHom_fac`.

### 2. Directed Causal Ordering in Section 5: Union Whiskering, Disjunction Functoriality, and Multiplicative Kernel (`main.tex:514-528`, `546-568`, `628-633`, `901-939`)

- **Compiled claims (`arXiv:2206.09678v1`)**:
  1. Section 5 Proposition (`main.tex:514-528`): $\mathsf{Space}$ is strict premonoidal under union
     with whiskerings $T \mapsto \mathcal{C}[X] \cup T \colon X \cup Y \to X \cup Y'$ and
     $S \mapsto S \cup \mathcal{C}[Y] \colon X \cup Y \to X' \cup Y$.
  2. Section 5 Lemmas `prop:or2` and `prop:oor_functor` (`main.tex:546-568`, `901-909`):
     $(S \varovee Y)_Z(C) = C \cap (S \cup \mathcal{C}[Y])$ and
     $(X \varovee T)_Z(C) = C \cap (\mathcal{C}[X] \cup T)$ define natural transformations and a
     functor $\mathsf{Slice} \mathrel{\square} \mathsf{Slice} \to [\mathsf{Slice}^{\mathrm{op}},
     \mathsf{Set}]$.
  3. Section 5 Theorem `thm:kernel` (`main.tex:628-633`, `911-939`): For every slice $A$,
     $(A \varovee -)(-)$ is a multiplicative kernel for $(\mathsf{Slice}, \varowedge)$, using the
     cowedge $(S, T) \mapsto S \cap (T \cup \mathcal{C}[A])$ and inverse $S \mapsto (S, S)$
     (`main.tex:935`).
- **Discrepancy**: With the directed hom-sets $\mathrm{Hom}(A, B) = \mathcal{P}(\mathcal{C}[A, B])$
  of Section 3.2 (where curves must pass first through $A$ and then through $B$), the set-theoretic
  formulas above fail to land in the required target hom-sets / presheaves whenever $Y'$ or $A$
  lies in the causal past of $X$ or $Z$, because a curve in $\mathcal{C}[X]$ or $\mathcal{C}[A]$
  need not meet the target region *after* meeting the source region. Additionally, in the proof of
  Theorem `thm:kernel` (`main.tex:935`), the diagonal map $S \mapsto (S, S)$ is ill-typed whenever
  $S$ contains a curve passing through $A$ that does not pass through $X$ and $Y$.
- **Formalized counterexamples (1+1D Minkowski spacetime, `UnionStructure.lean`)**:
  - `Papers.arxiv_2206_09678.not_directedSpace_whiskerLeft_subset_minkowski`
  - `Papers.arxiv_2206_09678.not_directedSpace_whiskerRight_subset_minkowski`
  - `Papers.arxiv_2206_09678.not_directedDisj_mapLeft_subset_minkowski`
  - `Papers.arxiv_2206_09678.not_directedDisj_mapRight_subset_minkowski`
  - `Papers.arxiv_2206_09678.not_directedKernel_cowedge_subset_minkowski`
  - `Papers.arxiv_2206_09678.not_kernel_diag_inverse_subset_minkowski`
- **Sharp repair (`UnionStructure.lean`, `UndirSliceKernel.lean`)**:
  - Note first that Lemma `prop:or1` and the representability characterization of $(X \varovee Y)(-)$
    (representable if and only if $X$ and $Y$ are jointly spacelike) hold unchanged on directed
    `SliceObj` (`disjPresheaf`, `disjPresheaf_isRepresentable_iff_isJointlySpacelike`).
  - Replacing directed $\mathcal{C}[A, B]$ by the undirected causal-curve hom-set
    $\mathrm{Hom}(A, B) = \mathcal{P}(\mathcal{C}[A] \cap \mathcal{C}[B])$ defines categories
    `UndirSpaceObj` and `UndirSliceObj` on which every result of Section 5 holds unconditionally:
    - `UndirSpaceObj` is a strict premonoidal category under union
      (`instBinoidalCategoryUndirSpaceObj`, `instStrictPremonoidalCategoryUndirSpaceObj`), with
      explicit non-interchange and non-centrality witnesses
      (`exists_undirSpace_interchange_failure_minkowski`, `exists_not_isCentral_undirSpace_minkowski`);
    - `UndirSliceObj` is a symmetric promonoidal category under conjunction
      (`instPromonoidalCategoryUndirSliceObj`, `instSymmetricPromonoidalCategoryUndirSliceObj`);
    - `undirDisjPresheaf`, `undirDisjLeftFunctor`, `undirDisjRightFunctor`, and
      `undirDisjFunnyFunctor` satisfy Lemmas `prop:or1`, `prop:or2`, and `prop:oor_functor` as well
      as representability iff jointly spacelike
      (`undirDisjPresheaf_isRepresentable_iff_isJointlySpacelike`);
    - `undirDisjMultiplicativeKernel` proves Theorem `thm:kernel` for every slice $A$ in
      `UndirSliceObj`, using the corrected well-typed multiplication inverse
      $S \mapsto (S, S \cap \mathcal{C}[X] \cap \mathcal{C}[Y])$.
