# Power Graphs of Finite Groups (`arXiv:2208.13042v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nicolas Pinzauti and Daniela Bubboloni, *Power Graphs of Finite Groups*
(`arXiv:2208.13042v1`, `Thesis_Nicolas_Pinzauti.tex`, dated `2022-08-27`).

All formalizable definitions, propositions, lemmas, theorems, corollaries, and concrete worked
group/graph examples across the compiled chapters (Chapters 1–6) are formalized under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Explicitly posed
open research questions (the open question in Chapter 2 at line 1147, Section 3.4 on open
problems, and Chapter 6 lines 4701–4705) are left unproved as open problems rather than asserted,
and schematic TikZ vertex-coloring conventions in figures are not formalized separately from the
underlying equivalence-class partitions. Several source statements and proof steps whose unrefined
formulations admit finite counterexamples (recorded with counterexample witnesses in `Errata.lean`
and detailed in `## Formalization Notes`) are formalized in their sharp amended forms alongside
explicit counterexample proofs.

## Formalization Notes

All citations refer to the compiled source `Thesis_Nicolas_Pinzauti.tex`
(`arXiv:2208.13042v1`, dated `2022-08-27`).
Each item below records a discrepancy under the paper's standing assumptions (finite groups or
finite graphs, with loopless simple graphs/digraphs and cycles of length `≥ 3`), supplies a
verified Lean counterexample in `Errata.lean`, and points to the amended statement formalized in
Lean.

1. **Strict transitivity of the directed power graph (Remark 25, lines 1109–1114)**
   - **Statement in source**: Remark 25 states that `directedPowerGraph G`
     is transitive (`(x, y) ∈ A` and `(y, z) ∈ A` imply `(x, z) ∈ A`).
   - **Note**: Definition 24 (lines 1064–1066) defines `directedPowerGraph G`
     to be loopless (`x ≠ y`). Whenever `G` has an element `x` of order `≥ 3`, `(x, x⁻¹)` and
     `(x⁻¹, x)` are arcs, whereas `(x, x)` is not an arc (`directedPowerGraph_not_transitive` on
     `Multiplicative (ZMod 3)` in `Errata.lean`).
   - **Amended formalization**: `directedPowerGraph_adj_trans_of_ne` in `Basic.lean`, adding the
     assumption `x ≠ z`.

2. **Directed arc list for `D_4` (Chapter 2.1, line 1068)**
   - **Statement in source**: In the enumeration of `A_{\vec{P}(D_4)}` for `D_4` (`a = r 1`),
     line 1068 lists the arc `(a^2, a)`.
   - **Note**: Since `o(a^2) = 2 < 4 = o(a)`, `a ∉ ⟨a^2⟩`, so `(a^2, a)` is not an arc;
     the missing arc of `A_{\vec{P}(D_4)}` is `(a^3, a^2)` (`dihedralFour_directed_arc_correction`
     in `Errata.lean`).
   - **Amended formalization**: `directedPowerGraph_dihedralFour_adj_iff` in `Basic.lean`.

3. **Closure equality in `C_{12}` (Chapter 3.2, line 2661)**
   - **Statement in source**: For `C_{12}` (`y = ofAdd 2` of order `6` and `y' = ofAdd 4` of order
     `3`), line 2661 writes `\hat{C}' = \hat{C}` after noting `N[C'] ≠ N[C]`.
   - **Note**: Because `ofAdd 4` is non-adjacent to the involution `ofAdd 6 ∈ N[C]`,
     `ofAdd 4 ∉ \hat{C}` whereas `ofAdd 4 ∈ \hat{C}'`, so `\hat{C} ≠ \hat{C}'`
     (`c12_closure_counterexample` in `Errata.lean`).
   - **Amended formalization**: `c12_closure_example` in `CriticalClasses.lean`.

4. **Second-type claim for `D_{p^k}` at `k = 1` (Chapter 3.2, line 2743)**
   - **Statement in source**: Line 2743 states that for `D_n` with `n = p ^ k`, `p` prime, and
     `k ∈ ℕ` (`k ≥ 1`, line 213), `[a]_N = ⟨a⟩ \ {1}` is of the second type because it contains
     elements of different orders.
   - **Note**: When `k = 1` (for example `DihedralGroup (3 ^ 1)`, `a = DihedralGroup.r 1`),
     every element of `[a]_N = {r 1, r 2}` has prime order `3`, so `[a]_N = [a]_◇` is of the first
     type and not of the second type (`dihedralThree_not_secondType_counterexample` in
     `Errata.lean`).
   - **Amended formalization**: `dihedralGroup_primePow_secondType_critical` in
     `CriticalClasses.lean`, requiring `2 ≤ k` (matching line 2908).

5. **First-type critical-class recognition and no-proper-multiple criterion (Chapter 3.2 remarks and example, lines 2922–2956)**
   - **Statement in source**: The first-type recognition remark and its companion remarks (lines
     2922–2939, 2951–2956) state that if `o(y) = m` is not a prime power, `φ(m) = p ^ r - 1`
     (`r ≥ 2`), and `\hat{[y]}_N ⊆ ⟨y⟩` (or `N[y] = ⟨y⟩`, or `C_G(y) = ⟨y⟩`), then `[y]_N` is a
     critical class of the first type; the example at lines 2941–2949 further states that if no
     element of `G` has order properly divisible by `m`, then `\hat{C} = ⟨y⟩` (for `C = [y]_N`) and
     `C` is a critical class of the first type.
   - **Note**: (a) The non-star condition `[y]_N ≠ S` (`⟨y⟩ ≠ G`) is omitted throughout: in
     `C_{15} = Multiplicative (ZMod 15)`, a generator `y` satisfies all stated hypotheses (including
     having no proper multiple of `15` among element orders) while `[y]_N = S = G`, so `[y]_N` is
     neither of the first type nor critical (`zmod_fifteen_generator_not_firstType` in
     `CriticalClasses.lean`, `firstTypeMethod_counterexample` in `Errata.lean`). (b) At line 2942,
     the proof (lines 2946–2947) establishes `N[y] = ⟨y⟩`, whereas `\hat{C} = ⟨y⟩` fails whenever
     `⟨y⟩ ≠ G`: in `DihedralGroup 15` with `y = DihedralGroup.r 1`, no element order is properly
     divisible by `15`, yet `|\hat{C}| = 9 ≠ 15 = |⟨y⟩|`
     (`firstTypeNoProperDvd_closure_counterexample` in `Errata.lean`).
   - **Amended formalization**: `closedNeighborSet_eq_zpowers_of_no_proper_dvd_orderOf` (proving
     `N[y] = ⟨y⟩`), together with `critical_firstType_of_closureN_subset`,
     `critical_firstType_of_closedNeighborSet_eq_zpowers`,
     `critical_firstType_of_no_proper_dvd_orderOf`, and
     `critical_firstType_of_centralizer_eq_zpowers` in `CriticalClasses.lean`, assuming
     `nClass y ≠ (Group.powerGraph G).universalVerts` (or `Subgroup.zpowers y ≠ ⊤`).

6. **Closure cardinalities in `D_{15}` (Chapter 3.3, line 3331)**
   - **Statement in source**: After writing `\hat{[x]}_N = [x]_N ∪ [y]_N ∪ {1}` and
     `\hat{[z]}_N = [z]_N ∪ [y]_N ∪ {1}` (line 3330) for `o(x) = 5`, `o(z) = 3`, `o(y) = 15` in
     `D_{15}`, line 3331 reports `|[x]_N| = 4`, `|\hat{[x]}_N| = 12`, `|[z]_N| = 2`, and
     `|\hat{[z]}_N| = 10`.
   - **Note**: Including `{1}` alongside `[y]_N` (size `8`) gives `4 + 8 + 1 = 13` and
     `2 + 8 + 1 = 11` (`dihedralGroup_fifteen_reconstruction_example` in `Reconstruction.lean`,
     `dihedral15_closure_cardinalities_correction` in `Errata.lean`).
   - **Amended formalization**: `dihedralGroup_fifteen_reconstruction_example` proves the exact
     cardinalities `13` and `11`.

7. **Characterization of open twins (Proposition 71, lines 3838–3852)**
   - **Statement in source**: Proposition 71 states that `x, y ∈ G`
     are open twins in `P(G)` iff `x` and `y` are involutions and `N(x) = N(y) = {1}`.
   - **Note**: Because the text defines `x O y` via `N(x) = N(y)` and explicitly notes that
     open twins are reflexive (`x O x`, line 3811), every `x ∈ G` is an open twin with itself,
     including `x = 1` and elements of order `≠ 2` (`openTwinRel_refl_counterexample` on
     `Multiplicative (ZMod 3)` in `Errata.lean`).
   - **Amended formalization**: `openTwinRel_iff_repaired` in `Quotients.lean`, imposing `x ≠ y`.

8. **Single-step `T`-quotient of `P(S_4)` (Chapter 5.1, line 3856)**
   - **Statement in source**: After observing that the six transpositions of `S_4` collapse in
     `P(S_4) / O`, line 3856 states that applying the `T`-quotient yields a graph with a single
     vertex.
   - **Note**: In one step, `P(S_4) / T` has `9` vertices (`K_{1,8}`); reaching a single
     vertex requires `3` iterated twin reductions (`9 → 2 → 1`)
     (`s4_singleStep_twin_quotient_ne_one` in `Errata.lean`).
   - **Amended formalization**: `s4_quotients_example` in `Quotients.lean`.

9. **Connected-component inequality for quotient graphs (Proposition 76(i), lines 4115–4124)**
   - **Statement in source**: Proposition 76(i) writes
     `c(Γ) ≤ c(Γ / ~)`.
   - **Note**: The quotient collapses connected components, so the inequality is reversed.
     For the empty 2-vertex graph `Γ = ⊥ : SimpleGraph (Fin 2)` and total relation `⊤`,
     `c(Γ) = 2 > 1 = c(Γ / ⊤)` (`tame_quotient_ineq_counterexample` in `Errata.lean`).
   - **Amended formalization**: `numComponents_quotientGraph_le` in `Quotients.lean`, proving
     `numComponents (Γ.quotientGraph s) ≤ numComponents Γ`.

10. **Element-order lower bound on maximum cycle length (Proposition 87, lines 4385–4393)**
    - **Statement in source**: Proposition 87 states that for any group `G`
      with `|G| ≥ 3`, a maximum-length cycle `C` of `P(G)` satisfies `ℓ(C) ≥ M_{o(G)}`.
    - **Note**: Cycles have length `≥ 3` (Definition 8, lines 474–480). Any finite
      elementary abelian `2`-group of order `≥ 4` (e.g. `DihedralGroup 2 ≅ C_2 × C_2`, `|G| = 4`,
      `Monoid.maxOrder = 2`) has a star power graph with no cycles (`maxCycleLength = 0 < 2`;
      `dihedralTwo_no_cycle` in `CycleWeightBounds.lean`, `orderBound_counterexample` in
      `Errata.lean`).
    - **Amended formalization**: `maxCycleLength_ge_maxOrder_repaired` in `CycleWeightBounds.lean`,
      requiring `∃ x : G, 3 ≤ orderOf x`.

11. **Weight lower bound on maximum cycle length (Proposition 90, lines 4459–4468)**
    - **Statement in source**: Proposition 90 states that for any group `G`,
      a maximum-length cycle `C` satisfies `ℓ(C) ≥ w_G + 1`.
    - **Note**: When every element of `G` has order `≤ 2` (for instance `DihedralGroup 2`),
      `w_G = 1` yet `P(G)` is acyclic (`maxCycleLength = 0 < 2`; `weightLength_counterexample` in
      `Errata.lean`).
    - **Amended formalization**: `maxCycleLength_ge_maxWeight_add_one_repaired` (and
      `maxCycleLength_ge_maxWeight_add_one_of_two_le` under `2 ≤ maxPathWeight G`) in
      `CycleWeightBounds.lean`.

12. **Proof-step clarifications (Proposition 85, lines 4348–4349; Remark `M_{o(G)} ≤ w_G + 1`, line 4516)**
    - **Hamiltonicity of `P(C_n)` (Proposition 85, lines 4348–4349)**: The stated theorem (`3 ≤ n`
      implies `P(C_n)` is Hamiltonian) is true, but the proof invokes Hamiltonicity of `P(C_n) / ◇`,
      which fails for prime `n = p` because `|P(C_p) / ◇| = 2 < 3` (`c3_diamondQuotient_card_two` in
      `Errata.lean`). `MaximalCycles.lean` proves `cyclic_powerGraph_isHamiltonian` directly via
      a divisor-chain snake (`exists_divisors_snake`).
    - **Remark `M_{o(G)} ≤ w_G + 1` (line 4516)**: The inequality holds universally
      (`maxOrder_le_maxWeight_add_one` in `CycleWeightBounds.lean`), but the proof step
      `P*(⟨x⟩) / ◇ = P*(⟨x⟩) / N` fails when `o(x) = p ^ k` with `k ≥ 2`, where
      `|P*(C_{p^k}) / N| = 1` while `|P*(C_{p^k}) / ◇| = k ≥ 2`
      (`zmod4_proper_nQuotient_ne_diamondQuotient` in `Errata.lean`).
      `CycleWeightBounds.lean` separates the prime-power case from the non-prime-power case in
      `orderOf_le_maxPathWeight_add_one`.

## Source & Attribution

- **Title**: *Power Graphs of Finite Groups*
- **Author(s)**: Nicolas Pinzauti, Daniela Bubboloni
- **Copyright**: Copyright © 2022 Nicolas Pinzauti, Daniela Bubboloni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.13042 (`arXiv:2208.13042v1`, dated `2022-08-27`); arXiv math.GR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Paper Section | Module | Main Formalized Content |
|---|---|---|
| Ch. 1 & 2.1 | `Basic.lean` | Universal (star) vertices (`SimpleGraph.universalVerts`, Remark 14), totient divisibility (Lemma 16), `properPowerGraph`, completeness & universal-vertex classification (Corollary 20, Proposition 21, Proposition 23), `directedPowerGraph` (Definition 24, Remark 25, isomorphism invariance, and edge–arc correspondence), and concrete examples `C_8`, `C_6`, `Q_8`, `D_4` |
| Ch. 2.2 | `Equivalence.lean` | Relations `◇`, `N`, `∘`; `diamondClass` cardinality & uniform arcs (Lemma 30, Corollary 31, Lemma 32); `nClass` invariance & closed-neighborhood (`SimpleGraph.closedNeighborSet`) centralizer containment (Lemma 34); same-order equivalences (Lemma 38, Corollary 39, Lemma 40) |
| Ch. 3.1 helpers | `AbelianStructure.lean` | Finite abelian `p`-group invariants, Sylow-complement decomposition, and order-count reconstruction |
| Ch. 3.1 | `AbelianReconstruction.lean` | `N`-relation in finite abelian groups (Proposition 42, Corollaries 43–44), prime-power & order-`3` recognition (Claims 1–3 of Theorem 41), abelian reconstruction theorem (Theorem 41) |
| Ch. 3.2 (part 1) | `CriticalClasses.lean` | Exponent-`3` non-reconstruction (`C_3^3` vs `TauCeti.HeisenbergGroup (ZMod 3)`), `N`-class trichotomy (Proposition 45), closure operator `closureN` (Lemma 49), `C_{12}` closure example, characterizations & critical classes (Lemmas 50–51, critical numbers, and first-type recognition criteria) |
| Ch. 3.2 (examples) | `Examples.lean` | First-type critical class witnesses for cycle type `[3, 5]` in `Equiv.Perm (Fin 8)` and the Singer cycle in `Matrix.GeneralLinearGroup (Fin 2) (ZMod 5)` |
| Ch. 3.2 (part 2) & 3.3 | `Reconstruction.lean` | Adjacency & cardinality between `N`-classes (Lemma 57, Proposition 58), critical-class recognition (Lemma 59), Cameron's directed power-graph reconstruction (Theorem 60), and worked reconstruction examples in `D_{15}` and `D_8` |
| Ch. 4 | `OrderSpectrum.lean` | Partial order on `◇`-classes, minimal prime-order classes, element-order spectrum invariance (Proposition 64, Corollary 65), and worked poset examples `C_6 × C_2` and `S_4` |
| Ch. 5 | `Quotients.lean` | `LoopedGraph`, twin relations (Proposition 71), homomorphism classes, `N`-quotient properties (Lemma 75), component bounds (Proposition 76), proper power-graph quotients (Lemmas 77–79, Corollary 80), and `S_4` quotient reductions |
| Ch. 6 (part 1) | `MaximalCycles.lean` | Simple paths/cycles and bridges to `SimpleGraph.Walk` / `Digraph`, Rédei's theorem (Theorem 83, Corollary 84), Hamiltonicity of `P(C_n)` (Proposition 85), maximal directed cycles (Proposition 86) |
| Ch. 6 (part 2) | `CycleWeightBounds.lean` | `Monoid.maxOrder` bound (Proposition 87), cycle extension by `N`-classes (Lemma 88), `N`-weight `maxPathWeight` and lower bound (Proposition 90), cyclic and dihedral computations, and `DihedralGroup 2` sharpness witness |
| Ch. 6 (part 3) | `WeightExamples.lean` | Per-class `w_N` formulas for `C_n` and `D_n` (lines 4429–4454), worked example `C_2 × C_4` (`Monoid.maxOrder = 4 < w_G + 1 = 6 = maxCycleLength`), and worked example `C_2 × C_{10}` (`Monoid.maxOrder = 10 < w_G + 1 = 15`, equality obstruction at `⟦(0, 2)⟧`, and explicit Hamiltonian `20`-cycle) |
| Formalization Notes | `Errata.lean` | Self-contained counterexamples on genuine groups and simple graphs for source statements and proof steps documented in `## Formalization Notes` |
