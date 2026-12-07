# Formalization of `arXiv:2208.05765v2` (*On Complex Intuitionistic Fuzzy Lie Sub-superalgebras*)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Ameer Jaber, *On Complex Intuitionistic Fuzzy Lie
Sub-superalgebras* (`arXiv:2208.05765v2`, `main.tex`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

## Formalization Notes

The notes below record statement discrepancies and formalization conventions encountered while
formalizing Ameer Jaber, *On Complex Intuitionistic Fuzzy Lie Sub-superalgebras*
(`arXiv:2208.05765v2`, `main.tex`), together with the repaired Lean 4 formulations and
compiling counterexamples.

### Statement Clarifications and Repairs

#### 1. Omitted Linearity Hypothesis in Lemmas 2.9 and 2.10 (`main.tex:160, 162`)

- **Source statement (`arXiv:2208.05765v2`, `main.tex:160, 162`, cited as Lemmas 2.3 and 2.4 in
  `main.tex:529, 600`)**: Lemmas 2.9 and 2.10 state *"Let `A` and `B` be two complex intuitionistic
  fuzzy vector subspaces of `V` and `V'`, respectively, and let `f : V → V'` be any map. Then
  `f⁻¹(B)` is a complex intuitionistic fuzzy vector subspace of `V`"* and *"Then `f(A)` is a
  complex intuitionistic fuzzy vector subspace of `V'`."*
- **Issue**: Without `K`-linearity of `f`, neither `f⁻¹(B)` nor `f(A)` is closed under vector
  addition or scalar multiplication (or even attains maximum membership at `0`).
- **Counterexample (`Papers.arxiv_2208_05765.CIFSet.not_forall_isCIFVectorSubspace_comap_and_map` in
  [`ComplexFuzzySets.lean`](Papers/arxiv_2208_05765/ComplexFuzzySets.lean))**: On the `ℝ`-vector space `V = ℝ`, take the
  crisp zero CIF vector subspace `A` (`λ_A(0) = (1, 1)`, `ρ_A(0) = (0, 0)`, and `λ_A(x) = (0, 0)`,
  `ρ_A(x) = (1, 1)` for `x ≠ 0`) and the affine translation `f(x) = x + 1`. Then
  `λ_{f⁻¹(A)}(0) = λ_A(1) = (0, 0) < (1, 1)` and `λ_{f(A)}(0) = sup_{x: x + 1 = 0} λ_A(x) =
  λ_A(-1) = (0, 0) < (1, 1)`, violating the zero-vector maximality condition
  `λ(x) ≤ λ(0)` of a CIF vector subspace.
- **Formalized statement**: `IsCIFVectorSubspace.comap` and `IsCIFVectorSubspace.map` in
  [`ComplexFuzzySets.lean`](Papers/arxiv_2208_05765/ComplexFuzzySets.lean) assume `f : V →ₗ[K] V'` (`K`-linearity),
  matching the intended hypotheses used in Section 4 (`main.tex:529, 600`).

#### 2. Omitted Cross-Bracket Closure Hypothesis in Theorem 3.11(2) (`main.tex:362, 424–436`)

- **Source statement (`arXiv:2208.05765v2`, `main.tex:362`)**: Theorem 3.11(2) asserts without
  additional hypotheses that if `A` and `B` are complex intuitionistic fuzzy Lie sub-superalgebras
  of a Lie superalgebra `L`, then `A + B` is a complex intuitionistic fuzzy Lie sub-superalgebra
  of `L`.
- **Issue**: While `A + B` is always a `ℤ₂`-graded CIF vector subspace
  (`IsZ2GradedCIFVectorSubspace.add`), the sum of two crisp Lie subalgebras (or sub-superalgebras)
  is not closed under the Lie bracket unless cross-brackets `[a, b]` with `a ∈ A` and `b ∈ B`
  remain controlled by `A + B`. In the proof (`main.tex:431`), the bound on `r_{A + B}([a', d'])`
  for `a' ∈ A` and `d' ∈ B` replaces `r_B(d')` by `r_A(d')` to invoke the subalgebra inequality
  for `A`.
- **Counterexample (`Papers.arxiv_2208_05765.not_forall_isCIFLieSubsuperalgebra_add` in
  [`OperationsAndExample.lean`](Papers/arxiv_2208_05765/OperationsAndExample.lean))**: Let `L = ℝ³` be the 3-dimensional
  purely even Heisenberg Lie algebra with `[e₀, e₁] = e₂` and all other basis brackets zero. Let
  `A` be the crisp CIF Lie subalgebra supported on the 1-dimensional abelian subalgebra `ℝ e₀`, and
  let `B` be the crisp CIF Lie subalgebra supported on `ℝ e₁`. Then `A + B` is supported on
  `ℝ e₀ ⊕ ℝ e₁`, so `λ_{A + B}(e₀) = (1, 1)` and `λ_{A + B}(e₁) = (1, 1)`, whereas
  `[e₀, e₁] = e₂ ∉ ℝ e₀ ⊕ ℝ e₁` has `λ_{A + B}(e₂) = (0, 0) < (1, 1)`.
- **Formalized statement**: `IsCIFLieSubsuperalgebra.add` in
  [`OperationsAndExample.lean`](Papers/arxiv_2208_05765/OperationsAndExample.lean) assumes the natural cross-bracket
  bounds `∀ a d : V, A.mem a ⊓ B.mem d ≤ (A + B).mem [a, d]` and
  `∀ a d : V, (A + B).nonMem [a, d] ≤ A.nonMem a ⊔ B.nonMem d` (which hold automatically when
  either `A` or `B` is a CIF ideal, as in Theorem 3.11(1) `IsCIFIdeal.add`).

### Conventions and Lattice Formulations

- **Complex fuzzy phase representation (`main.tex:43–46`)**: Section 2 represents complex fuzzy
  grades in polar form `r(x) e^{i 2π ω(x)}` with normalized amplitude and phase
  `(r(x), ω(x)) ∈ [0, 1] × [0, 1]` starting at `main.tex:43`. All definitions and theorems work
  directly on the normalized polar lattice `ComplexFuzzyGrade` (`[0, 1] × [0, 1]`) with
  `toComplex g = g.radius * exp(2π i g.phase)`.
- **Standing zero-vector normalization (`main.tex:69`, Theorem 3.10)**: Following the paper's
  standing convention at `main.tex:69` (*"In this paper, we always assume that `λ_A(0) = 1` and
  `ρ_A(0) = 0`"*), `IsCIFVectorSubspace` incorporates `A.mem 0 = ⊤ ∧ A.nonMem 0 = ⊥`, and the
  level-cut reconstruction theorems `isCIFLieSubsuperalgebra_of_levelCuts` and
  `isCIFIdeal_of_levelCuts` (Theorem 3.10) state this normalization explicitly as a hypothesis
  (ruling out constant non-extremal CIF sets).
- **Unconditional coordinatewise lattice bounds (`main.tex:82, 164, 361, 450, 671`)**: In
  Lemmas 2.5 and 2.11 and Theorems 3.11(1), 3.12, and 4.5, the source assumes pairwise homogeneity
  of `A` and `B` in the narrative and proofs (`main.tex:681, 694`). Because `ComplexFuzzyGrade` is
  a product lattice on `[0, 1] × [0, 1]`, the formalized statements prove closure under sum and
  intersection, the identity `(A + B).map φ = A.map φ + B.map φ` (`CIFSet.map_add`), and closure
  of anti-CIF ideals unconditionally without extra homogeneity or inclusion assumptions.

## Source & Attribution

- **Title**: *On Complex Intuitionistic Fuzzy Lie Sub-superalgebras*
- **Author(s)**: Ameer Jaber
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2208.05765 (`arXiv:2208.05765v2`); arXiv math.GM (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

All declarations live inside `namespace Papers.arxiv_2208_05765` across the modules in
[`Papers/arxiv_2208_05765/`](Papers/arxiv_2208_05765/):

- [`ComplexFuzzySets.lean`](Papers/arxiv_2208_05765/ComplexFuzzySets.lean) (Section 2):
  - `ComplexFuzzyGrade`: polar complex fuzzy truth grades `(r, ω) ∈ [0, 1] × [0, 1]` representing
    `r · exp(2π i ω)` (`toComplex`), complete lattice order (`r₁ ≤ r₂` and `ω₁ ≤ ω₂`), polar
    complement `polarCompl (r, ω) = (1 - r, 1 - ω)`, and complete-lattice distributivity bounds
    `sSup_inf_sSup_le` and `le_sInf_sup_sInf`.
  - `CIFSet`: complex intuitionistic fuzzy (CIF) sets `(mem, nonMem)` on a carrier `V` subject to
    the radial intuitionistic bound `mem(x).radius + nonMem(x).radius ≤ 1` (`norm_toComplex_add_le_one`),
    lattice structure (`⊓`, `⊔`, `⊥`, `⊤`), complements `memCompl` (`A^c`) and `nonMemCompl` (`A^L`),
    and homogeneous CIF sets (`IsHomogeneousCIF`, `IsHomogeneousWith`, `isHomogeneousWith_self_iff`).
  - `IsCIFVectorSubspace`, `CIFSet.add`, `IsCIFDirectSum`, `CIFSet.smul`, `CIFSet.comap`,
    `CIFSet.map`: CIF vector subspaces, complex intuitionistic sum and direct sum
    (`(A ⊓ B)(0) = (1, 0)` and `(A ⊓ B)(x) = (0, 1)` for `x ≠ 0`), closure under sum
    (`IsCIFVectorSubspace.add`), scalar multiplication (`IsCIFVectorSubspace.smul`, Lemma 2.8),
    linear preimage (`IsCIFVectorSubspace.comap`, Lemma 2.9), linear image
    (`IsCIFVectorSubspace.map`, Lemma 2.10), and intersection (`IsCIFVectorSubspace.inf`), together
    with the counterexample `not_forall_isCIFVectorSubspace_comap_and_map` for nonlinear maps.
- [`GradedCIFSubalgebras.lean`](Papers/arxiv_2208_05765/GradedCIFSubalgebras.lean) (Section 3.1):
  - `cifExtendEven`, `cifExtendOdd`, `isCIFVectorSubspace_cifExtendEven`,
    `isCIFVectorSubspace_cifExtendOdd`, `isCIFDirectSum_cifExtend`, `cifExtend_add_mem_apply`,
    `cifExtend_add_nonMem_apply`: canonical extension of CIF vector subspaces from the even and odd
    homogeneous components `ℒ 0`, `ℒ 1` of a `ℤ₂`-graded vector space `V = ℒ 0 ⊕ ℒ 1` (`Remark 3.2(1)`).
  - `IsZ2GradedCIFVectorSubspace`, `isZ2GradedCIFVectorSubspace_iff`, `IsCIFLieSubsuperalgebra`,
    `IsCIFIdeal`, `IsCIFIdeal.isCIFLieSubsuperalgebra`: `ℤ₂`-graded CIF vector subspaces, CIF Lie
    sub-superalgebras, and CIF ideals of a Lie superalgebra `(V, ℒ)`.
  - `upperLevelCut`, `lowerLevelCut`, `IsCIFLieSubsuperalgebra.upperLevelCut_isLieSubsuperalgebra`,
    `IsCIFLieSubsuperalgebra.lowerLevelCut_isLieSubsuperalgebra`,
    `IsCIFIdeal.upperLevelCut_isLieSuperideal`, `IsCIFIdeal.lowerLevelCut_isLieSuperideal`
    (Theorem 3.6): characterization via crisp Lie sub-superalgebra and Lie superideal level cuts.
  - `IsCIFLieSubsuperalgebra.memCompl`, `IsCIFLieSubsuperalgebra.nonMemCompl`,
    `IsCIFIdeal.memCompl`, `IsCIFIdeal.nonMemCompl` (Theorem 3.8),
    `isCIFLieSubsuperalgebra_iff_memCompl_and_nonMemCompl`, `isCIFIdeal_iff_memCompl_and_nonMemCompl`
    (Theorem 3.9), and level-cut reconstruction `isCIFLieSubsuperalgebra_of_levelCuts`,
    `isCIFIdeal_of_levelCuts` (Theorem 3.10).
- [`OperationsAndExample.lean`](Papers/arxiv_2208_05765/OperationsAndExample.lean) (Section 3.2):
  - `IsZ2GradedCIFVectorSubspace.add`, `IsCIFLieSubsuperalgebra.add` (Theorem 3.11(2), with the
    cross-bracket closure hypothesis), `IsCIFIdeal.add` (Theorem 3.11(1)),
    `IsZ2GradedCIFVectorSubspace.inf`, `IsCIFLieSubsuperalgebra.inf`, `IsCIFIdeal.inf`
    (Theorem 3.12).
  - `HeisenbergSpace`, `heisenbergGrading`, `heisenbergLieSuperalgebra`, `heisenbergExampleCIF`,
    `heisenbergExampleCIF_isZ2Graded`, `heisenbergExampleCIF_isCIFIdeal`: the `(2n + 1)`-dimensional
    Heisenberg Lie superalgebra `N = N₀ ⊕ N₁` (`dim N₀ = 1`, `dim N₁ = 2n`, odd non-degenerate
    skew-symmetric bracket into `N₀`) and its explicit CIF ideal from Example 3.4.
  - `not_forall_isCIFLieSubsuperalgebra_add`: 3-dimensional Heisenberg Lie algebra counterexample
    showing that the sum of two CIF Lie sub-superalgebras need not be a CIF Lie sub-superalgebra
    without cross-bracket closure.
- [`AntiHomomorphisms.lean`](Papers/arxiv_2208_05765/AntiHomomorphisms.lean) (Section 4):
  - `IsLieSuperalgebraAntiHom`, `isLieSuperalgebraAntiHom_iff` (Definition 4.1),
    `IsGradedAlgebraAntiHom`, `isLieSuperalgebraAntiHom_of_gradedAntiHom` (Remark 4.1).
  - `IsAntiCIFLieSubsuperalgebra`, `IsAntiCIFIdeal`, `IsAntiCIFIdeal.isAntiCIFLieSubsuperalgebra`,
    `isAntiCIFLieSubsuperalgebra_iff_isCIFLieSubsuperalgebra`, `isAntiCIFIdeal_iff_isCIFIdeal`
    (Definition 4.2).
  - `IsZ2GradedCIFVectorSubspace.comap`, `IsZ2GradedCIFVectorSubspace.map`,
    `IsAntiCIFLieSubsuperalgebra.comap`, `IsAntiCIFIdeal.comap` (Proposition 4.3),
    `IsAntiCIFLieSubsuperalgebra.map`, `IsAntiCIFIdeal.map` (Proposition 4.4), and
    `IsAntiCIFIdeal.map_add` (Theorem 4.5).

## Scope

Every compiled definition, remark, lemma, proposition, theorem, and example in
`main.tex` is formalized. Two minor statement discrepancies in
`arXiv:2208.05765v2` (omitted linearity on `f` in Lemmas 2.9–2.10 and omitted cross-bracket closure
for `A + B` in Theorem 3.11(2)) are documented in `## Formalization Notes` alongside compiling
counterexamples.
