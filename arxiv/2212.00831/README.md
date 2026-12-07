# Quantum computing with anyons: an $F$-matrix and braid calculator (`arXiv:2212.00831v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Willie Aboumrad, *Quantum computing with anyons: an $F$-matrix and braid calculator* (`arXiv:2212.00831v1`, dated 2022-12-01, CC BY 4.0). All declarations reside in `namespace Papers.arxiv_2212_00831` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quantum computing with anyons: an $F$-matrix and braid calculator*
- **Author(s)**: Willie Aboumrad
- **Copyright**: Copyright © 2022 Willie Aboumrad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.00831 (`arXiv:2212.00831v1`); arXiv math.QA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

This formalization covers all definitions, algebraic and categorical constructions, lemmas, propositions, theorems, diagrammatic appendix proofs, and exact numerical/matrix claims in the compiled source of `arXiv:2212.00831v1` (`anyonic_computing_via_fmatrices.tex` and its `\input` children), all verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (`source/anyon_systems.tex`)**: Multiplicity-free fusion rings, Frobenius reciprocity, the order-$2$ conjugation permutation matrix, Verlinde algebras (`FusionRingElem`), fusion-ring isomorphisms, invertible $6j$-systems (`SixJSystem`) with closed-form inversion from vacuum diagonal entries (`SixJSystem.ofVacuumDiagNeZero`), full anyon systems (`AnyonSystem`), gauge equivalence (`GaugeTransform`, `IsGaugeEquiv`, `IsEquivSixJ`), the semisimple $\mathbb{C}$-linear braided spherical ribbon category `AnyonCat A` (`MonoidalCategory`, `BraidedCategory`, `RigidCategory`, `TauCeti.PivotalCategory`, `TauCeti.BalancedCategory`, `TauCeti.SphericalCategory`, `TauCeti.RibbonCategory`), $F$-move basis changes, and the induced braid representations `anyonBraidRep` / `braidHomRep` together with the semisimple endomorphism decomposition `endDecompEquiv`.
- **Section 3 & Appendix (`source/braid_repns.tex`, `source/braid_pf.tex`)**: The paired computational fusion-tree basis `CompTree` (`compBasis`), odd-generator diagonality (`braidHomRep_sigma_two_mul`), base $\sigma_2 \in B_3, B_4$ formulas (`sig2B3Entry`, `sig2B4Entry`), and the general even-generator formulas (`braidHomRep_sigma_odd_tail`, `braidHomRep_sigma_one_of_four_le`, `braidHomRep_sigma_two_mul_sub_one`) proved from the diagrammatic $F$- and $R$-moves of Appendix Figures 9--13.
- **Section 4 (`source/numerical_ex.tex`)**: Explicit `AnyonSystem` and `RibbonCategory` / `SphericalCategory` instantiations for semion (`ZMod 2`), Fibonacci (`Bool`), and pointed `Vec(G)` anyons; the $SU(2)_4$ fusion identity `X_e^2 = 1 + Y`, three-dimensional computational basis `{(Y, Y), (1, Y), (Y, 1)}`, normalized braid matrices `su24Sig1`, `su24Sig2`, `su24Sig3` (`ζ₄₈⁸ - 1` identities, braid relations, and unitarity), the Cui--Wang qutrit Hadamard braid word `su24Hadamard` (`su24Hadamard_eq`), and exact order `648` of the normalized $SU(2)_4$ braid image (`su24BraidImage_card`); plus the explicit Fibonacci $\rho^\tau_3$ braid matrices `fibSig1Mat` and `fibSig2Mat`, unitarity, and Artin braid relation. *(Note: the SageMath/Python scripts in `source/numerical_ex.tex` lines 77--93 for `SO(2r+1)_2` and lines 102--111 calling an external brute-force `weave_searcher` are software demonstrations without closed-form theorem outputs in the paper, while the general algebraic framework and `ρ^τ_3` representation setup are formalized in full.)*
- **Section 5 (`source/fmatrix_solver.tex`)**: Both `termEquationsGraph` and `cooccurEquationsGraph` (`\label[defn]{eqn graph}`), their inclusion and separation, connected-component decoupling (`exists_eval_eq_zero_iff_forall_connectedComponent`), soundness of triangular linear elimination (`eval_system_iff_after_linear_elim`, `exists_eval_system_iff_after_linear_elim`), soundness of known-square reduction (`eval_reduceKnownSquarePow_eq`, `eval_eq_zero_of_known_square`), base-$2^{63}$/base-$2^{64}$ limb evaluation, and the sparse monomial example (`\eqref{polynomial example}`, `\eqref{internal poly repn}`).

## Formalization Notes

Eleven local typographical and categorical discrepancies and index/software conventions in the compiled source (`arXiv:2212.00831v1`) were identified during formalization (with explicit counterexample or separation theorems proved under standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound` for items 1, 2, 4, 5, 7, 8, 9, 11, and the equations-graph formulation in item 10), and all downstream theorems are proved in full under the corresponding sharp repairs:

1. **Three-Condition vs. Four-Condition Sextuple Admissibility (`source/anyon_systems.tex:14`, `\label[defn]{anyon system}` (i), `arXiv:2212.00831v1`)**:
   - The text defines a sextuple $(a, b, c, d, e, f)$ to be admissible if $e \in \{a \times b\}$, $d \in \{e \times c\}$, and $f \in \{b \times c\}$, omitting the fourth vertex condition $d \in \{a \times f\}$.
   - `Papers.arxiv_2212_00831.admissible_three_cond_ne_four_cond` (`GaugeEquivalence.lean`) separates the three-condition predicate from four-vertex admissibility on `fibCounterexampleFusionRing` (the Fibonacci fusion ring on `Bool`) at `(true, true, true, false, true, false)`.
   - `Papers.arxiv_2212_00831.AdmissibleSextuple` (`AnyonSystem.lean`) includes all four fusion-tree vertex conditions so that $F^{abc}_d$ maps between equinumerous left and right fusion channels (`Papers.arxiv_2212_00831.card_leftChannel_eq_card_rightChannel`). Furthermore, `Papers.arxiv_2212_00831.SixJSystem.zero_of_not_admissible_fourth` proves that the pentagon and right-triangle axioms alone already force $F^{abc}_{d; ef} = 0$ whenever $d \notin \{a \times f\}$.

2. **Pentagon Equation Subscript Misprint (`source/anyon_systems.tex:31`, `\eqref{pent eqn}`, `arXiv:2212.00831v1`)**:
   - Equation `\eqref{pent eqn}` prints $[F^{fcd}_e]_{g\ell} [F^{ab\ell}_d]_{fk} = \sum_h [F^{abc}_g]_{fh} [F^{ahd}_e]_{gk} [F^{bcd}_k]_{h\ell}$, with lower label $d$ instead of $e$ on the second factor of the left-hand side (contradicting Figure 3 at `source/anyon_systems.tex:225`, which prints $[F^{ab\ell}_e]_{fk}$).
   - `Papers.arxiv_2212_00831.pentagon_source_typo_refuted` (`GaugeEquivalence.lean`) refutes the printed subscript $d$ on `pointedTrivialSixJ (ZMod 2)` at `(1, 0, 0, 0, 1, 1, 1, 0, 0)` (LHS $= 0$, RHS $= 1$).
   - `Papers.arxiv_2212_00831.SixJSystem.pentagon` uses `[F^{ab\ell}_e]_{fk}` in agreement with Figure 3.

3. **Triangle Axiom Channel Indexing (`source/anyon_systems.tex:35`, `\label[defn]{anyon system}` (iv)(c), `arXiv:2212.00831v1`)**:
   - The condition $F^{abc}_d = I$ for $\mathbf{1} \in \{a, b, c\}$ denotes the $1 \times 1$ identity on the unique admissible left and right channels (`SixJSystem.triangle_left`, `SixJSystem.triangle_mid`, `SixJSystem.triangle_right`) rather than $\delta_{ef}$ across all label pairs.

4. **Gauge-Covariant Indexing in the Negative-Exponent Hexagon Equation (`source/anyon_systems.tex:46`, `\eqref{hex eqn}`, `arXiv:2212.00831v1`)**:
   - The $-1$ exponent branch prints $(R^{ac}_e)^{-1} [F^{acb}_d]_{eg} (R^{bc}_g)^{-1} = \sum_f [F^{cab}_d]_{ef} (R^{fc}_d)^{-1} [F^{abc}_d]_{fg}$. Under the paper's gauge-transformation convention (`\label[defn]{anyon gauge transform}`, `source/anyon_systems.tex:495-504`) and the categorical inverse hexagon diagram (Figure 6, `source/anyon_systems.tex:443-448`), the inverse $R$-symbols carry swapped upper indices $(R^{ca}_e)^{-1}$, $(R^{cb}_g)^{-1}$, and $(R^{cf}_d)^{-1}$.
   - `Papers.arxiv_2212_00831.hexagon_neg_unswapped_refuted` (`ZMod 3`) and `Papers.arxiv_2212_00831.hexagon_neg_unswapped_anyonSystem_refuted` (`ZMod 4`, constructing a complete `AnyonSystem` with pivotal compatibility) in `GaugeEquivalence.lean` refute the unswapped $-1$ equation under asymmetric gauge transformations.
   - `Papers.arxiv_2212_00831.AnyonSystem.hexagon_neg` uses the gauge-covariant indices `(rSym c a e)⁻¹`, `(rSym c b g)⁻¹`, `(rSym c f d)⁻¹`; `Papers.arxiv_2212_00831.AnyonSystem.hexagon_neg_of_symm` shows both forms agree whenever $R^{xy}_z = R^{yx}_z$.

5. **Pivotal Compatibility Channel Subscripts (`source/anyon_systems.tex:54-56`, `\label[defn]{anyon system}` (vi), `arXiv:2212.00831v1`)**:
   - The display prints $t_a t_b t_c = [F^{a, b, c^*}_{\mathbf{1}}]_{a^*, c} [F^{b, c^*, a}_{\mathbf{1}}]_{a^*, a} [F^{c^*, a, b}_{\mathbf{1}}]_{b^*, b}$.
   - `Papers.arxiv_2212_00831.pivotal_source_subscripts_refuted` (`GaugeEquivalence.lean`) refutes those subscripts on `pointedTrivialAnyonSystem (ZMod 2)` at `(1, 1, 0)` (LHS $= 1$, RHS $= 0$, since `(1, 1, 0, 0, 1, 0)` is inadmissible).
   - `Papers.arxiv_2212_00831.AnyonSystem.pivotal_compat` uses the unique admissible channel subscripts $(c, a^*)$, $(a^*, b^*)$, and $(b^*, c)$.

6. **Even-Arity Spine Tuple Bound in the Proof of `\label[prop]{comp basis}` (`source/braid_repns.tex:60, 71`, `arXiv:2212.00831v1`)**:
   - Inside the proof display for even $m = 2r$, the spine tuple is printed as $(\ell_1, \ell_2, \ldots, \ell_{r-1})$, whereas lines 46--47, 64--65, 74--75, Figure 8 (`m = 8`, line 21: $\ket{t_1 t_2 t_3 t_4 \ell_1 \ell_2}$), and the total parameter count $m - 2$ (line 17) have $r - 2$ internal spine labels $\ell_1, \ldots, \ell_{r-2}$ (for $r \ge 2$).
   - `Papers.arxiv_2212_00831.spineLen` (`ComputationalBasis.lean`) sets `spineLen (2 * r) = r - 2` (`spineLen_two_mul`) and proves `m / 2 + spineLen m = m - 2` for all `3 ≤ m` (`pair_add_spineLen`).

7. **Swapped Dummy/Target Indices in $\sigma_2 \in B_3$ (`source/braid_repns.tex:88`, `\label[lem]{sig2 in b3 and b4}`, `arXiv:2212.00831v1`)**:
   - The lemma prints $(\sigma_2)_{\ket{x}, \ket{y}} = \sum_{z \in \ccat} [F^{aaa}_{b; zy}]^{-1} R^{aa}_y F^{aaa}_{b; yx}$, swapping the summation variable $c$ with the row index $y$ (and leaving $z$ uncoupled) relative to the diagrammatic derivation in Figure 10 (`source/braid_pf.tex:64`: $\sum_c F^{aaa}_{b; yc} R^{aa}_c [F^{aaa}_{b; cx}]^{-1}$).
   - `Papers.arxiv_2212_00831.sig2_b3_source_formula_refuted` (`BraidRepresentationExamples.lean`) refutes the printed formula on Fibonacci anyons (`a = τ`, `b = τ`, `x = τ`, `y = 1`).
   - `Papers.arxiv_2212_00831.sig2B3Entry` and `Papers.arxiv_2212_00831.braidHomRep_sigma_one_b3` match Figure 10 and the Fibonacci matrix `fibSig2Mat` (`fibSig2Mat_eq_braidHomRep`).

8. **Swapped Spine Indices and Unbound Subscript in Odd-Tail $\sigma_{2r} \in B_{2r+1}$ (`source/braid_repns.tex:116, 119-121`, , and Figure 13 `source/braid_pf.tex:349-352`, `arXiv:2212.00831v1`)**:
   - In the formula for $\sigma_{2r} \in B_{2r+1}$, line 116 prints $\sigma_{2j}$ on the left-hand side, lines 119--121 (and Figure 13, `source/braid_pf.tex:349-352`) swap $\ell_{r-1}$ and $\ell_{r-2}$ in $F^{\ell_{r-1} t_r a}_{b; \ell_{r-2} c}$, and line 121 writes an unbound trailing subscript $f$ in $[F^{\ell_{r-1} t'_r a}_{b; cf}]^{-1}$ (while Figure 13 line 294 omits $\ell_{r-1}$).
   - `Papers.arxiv_2212_00831.general_odd_source_typo_refuted` (`BraidRepresentationExamples.lean`) refutes the swapped formula on Fibonacci anyons at `m = 5` (`r = 2`, `b = τ`) under both interpretations of `f`.
   - `Papers.arxiv_2212_00831.braidHomRep_sigma_odd_tail` places the prefix root $\ell_{r-2}$ in the first upper slot (`spineVal (r - 2)`) and the spine labels $\ell_{r-1}, \ell'_{r-1}$ (`spine (r - 2)`) in the matrix channel slots, matching the geometry of Figure 13.

9. **Unprimed Pair Labels and Off-by-One $b^*$ Case Split in Even $\sigma_{2j}$ (`source/braid_repns.tex:130, 132`, , and Figure 12 `source/braid_pf.tex:265`, `arXiv:2212.00831v1`)**:
   - Line 130 (and `source/braid_pf.tex:265`) omits primes on $t'_j, t'_{j+1}$ in $[F^{\ell^* t_j t_{j+1}}_{b^*; cf}]^{-1}$ (writing $f$ for $\ell'_{j-1}$), and line 132 sets $b^* = \ell_j$ if $j < r - 2$ and $b^* = b$ if $j = r - 2$, which is off by one for even $m = 2r$ (where the threshold is $j < r - 1$ vs. $j = r - 1$, matching $\ell_{r-2} \times t_r \to b$ in `\label[prop]{comp basis}`).
   - `Papers.arxiv_2212_00831.general_even_source_typo_refuted` (`BraidRepresentationExamples.lean`) refutes both discrepancies on Fibonacci anyons: at `m = 6, j = 2` for unprimed $t_j, t_{j+1}$, and at `m = 8, r = 4, j = 2` for $b^* = b$.
   - `Papers.arxiv_2212_00831.braidHomRep_sigma_one_of_four_le` (`j = 1`) and `Papers.arxiv_2212_00831.braidHomRep_sigma_two_mul_sub_one` (`j ≥ 2`, `2 * (j + 1) ≤ m`) use primed `T.t ⟨j - 1, _⟩`, `T.t ⟨j, _⟩` on the right factor and `T₀.spineVal j` (`= \ell_j` for `j < r - 1`, `= b` at `j = r - 1` when `m = 2r`, and `= \ell_{r-1}` at `j = r - 1` when `m = 2r + 1`).

10. **Two Inequivalent Formulations of the Equations Graph (`source/fmatrix_solver.tex:5-7`, `\label[defn]{eqn graph}`, `arXiv:2212.00831v1`) & SageMath Root-of-Unity Convention (`source/numerical_ex.tex:34-35, 58`)**:
    - Sentence 1 of `\label[defn]{eqn graph}` creates an edge $x_i \to x_j$ iff some $p \in P$ has a nonzero term divisible by $x_i x_j$, whereas sentence 2 restates this as $x_i$ and $x_j$ appearing together in an element of $P$. Both `termEquationsGraph` and `cooccurEquationsGraph` are formalized; `termEquationsGraph_ne_cooccurEquationsGraph_linear` separates them on `P = {X 0 + X 1}`, `termEquationsGraph_le_cooccurEquationsGraph` proves inclusion, `termEquationsGraph_eq_cooccurEquationsGraph_of_support_card_le_one` proves equality on monomial systems, and `exists_eval_eq_zero_iff_forall_connectedComponent` proves connected-component decoupling using `cooccurEquationsGraph`.
    - In `source/numerical_ex.tex:34-35, 58`, SageMath's `su24.root_of_unity(q)` returns $e^{i\pi q}$ (`γ = e^{iπ/12} = ζ₄₈²`, `ω = e^{2πi/3} = ζ₄₈⁸ - 1`, `su24.root_of_unity(1/2) = i`).

11. **Multiplicity-Free Anyon Systems Need Not Be Spherical or Ribbon Without Dual Vacuum-Diagonal Symmetry (`source/anyon_systems.tex`, Definition 2.1, lines 5--59, and lines 489--492, `arXiv:2212.00831v1`)**:
    - `source/anyon_systems.tex` asserts that every multiplicity-free anyon system defines a ribbon fusion category, which requires dual vacuum-diagonal symmetry $F^{a\bar{a}a}_{a;1,1} = F^{\bar{a}a\bar{a}}_{\bar{a};1,1}$ for sphericality and twist duality $\theta_{\bar{a}} = \theta_a$ for the ribbon condition.
    - While `Papers.arxiv_2212_00831.vacuum_diag_ne_zero` (`AnyonRigid.lean`) proves unconditionally via Perron--Frobenius strictly positive dimensions and fusion-space rank bounds that $F^{\bar{a}a\bar{a}}_{\bar{a};1,1} \neq 0$ holds for every multiplicity-free anyon system, dual vacuum-diagonal symmetry and twist duality are **false** in general for multiplicity-free anyon systems.
    - `Papers.arxiv_2212_00831.spherical_and_twist_dual_refuted` (`AnyonRibbon.lean`) proves unconditionally under standard Lean axioms that gauging the trivial pointed system on $\mathbb{Z}/3\mathbb{Z}$ (`pivotal _ := 1`) by the cap gauge transformation $g(1, 2, 0) = \omega = -\frac{1}{2} + i\frac{\sqrt{3}}{2}$ ($\omega^3 = 1$) and $1$ elsewhere satisfies all axioms of `AnyonSystem` (including `pivotal_compat`), while $A.F\ 1\ 2\ 1\ 1\ 0\ 0 = \omega^{-1} \neq \omega = A.F\ 2\ 1\ 2\ 2\ 0\ 0$ and `twistScalar A 1 = ω ≠ ω⁻¹ = twistScalar A 2`.
    - Accordingly, `anyonBalancedCategory` (`AnyonRibbon.lean`) takes no additional symmetry hypothesis, `anyonSphericalCategory` takes `(hsymm_diag : ∀ a : I, A.F a (A.dual a) a a A.one A.one = A.F (A.dual a) a (A.dual a) (A.dual a) A.one A.one)`, and `anyonRibbonCategory` takes `(htwist_dual : ∀ a : I, twistScalar A (A.dual a) = twistScalar A a)` (with `anyonSphericalCategory_of_twist_dual` proving the implication `(∀ a, twistScalar A (A.dual a) = twistScalar A a) → TauCeti.SphericalCategory (AnyonCat A)`), while the formalized categorical examples (`semionAnyonSystem`, `fibonacciAnyonSystem`, and `pointedTrivialAnyonSystem G`) satisfy these conditions unconditionally.

## Module Map

| Module | Summary |
| :--- | :--- |
| [`Papers/arxiv_2212_00831.lean`](Papers/arxiv_2212_00831/) | Root umbrella exporting all 13 modules |
| [`EquationsGraph.lean`](Papers/arxiv_2212_00831/EquationsGraph.lean) | Equations graphs, decoupling, linear/quadratic elimination, limb & sparse monomial representations (Section 5) |
| [`FusionRing.lean`](Papers/arxiv_2212_00831/FusionRing.lean) | Multiplicity-free fusion rings, Frobenius reciprocity, conjugation matrix, Verlinde ring, fusion-ring isomorphisms (Section 2) |
| [`AnyonSystem.lean`](Papers/arxiv_2212_00831/AnyonSystem.lean) | Admissible sextuples, invertible $6j$-systems, closed-form channel inversion, `AnyonSystem` (Section 2) |
| [`GaugeEquivalence.lean`](Papers/arxiv_2212_00831/GaugeEquivalence.lean) | Gauge transformations, `IsGaugeEquiv`, `IsEquivSixJ`, pointed `Vec(G)` systems, and Section 2 counterexamples (Section 2.1) |
| [`AnyonCategory.lean`](Papers/arxiv_2212_00831/AnyonCategory.lean) | Semisimple $\mathbb{C}$-linear monoidal category `AnyonCat A`, Schur's lemma, and Mac Lane coherence (Section 2.1) |
| [`AnyonRigid.lean`](Papers/arxiv_2212_00831/AnyonRigid.lean) | Exact pairings, right rigidity, and full rigidity on `AnyonCat A` (Section 2.1) |
| [`AnyonPivotal.lean`](Papers/arxiv_2212_00831/AnyonPivotal.lean) | Monoidal pivotal isomorphism `anyonPivotalNatIso` and explicit traces/dimensions (Section 2.1) |
| [`AnyonBraided.lean`](Papers/arxiv_2212_00831/AnyonBraided.lean) | Braided structure on `AnyonCat A`, standard fusion basis, $F$-moves, `anyonBraidRep`, `braidHomRep`, endomorphism decomposition (Sections 2.1--2.2) |
| [`AnyonRibbon.lean`](Papers/arxiv_2212_00831/AnyonRibbon.lean) | Balanced, spherical, and ribbon category structures with semion, Fibonacci, and `Vec(G)` instantiations (Section 2.1) |
| [`ComputationalBasis.lean`](Papers/arxiv_2212_00831/ComputationalBasis.lean) | Paired parenthesization `pairedPow`, `CompTree`, recursive tree equivalences, and `compBasis` (Section 3.1) |
| [`BraidRepresentations.lean`](Papers/arxiv_2212_00831/BraidRepresentations.lean) | Inductive peeling, odd-generator diagonality, and base $\sigma_2 \in B_3, B_4$ formulas (Section 3.2, Figures 9--11) |
| [`BraidRepresentationExamples.lean`](Papers/arxiv_2212_00831/BraidRepresentationExamples.lean) | General even-generator formulas, Fibonacci $\rho^\tau_3$ representation, and Section 3.2 counterexamples (Sections 3.2, 4, Figures 12--13) |
| [`ExamplesData.lean`](Papers/arxiv_2212_00831/ExamplesData.lean) | Semion and Fibonacci `AnyonSystem`s, $SU(2)_4$ braid matrices, Cui--Wang Hadamard gate, and order-$648$ image proof (Section 4) |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2212_00831'`
