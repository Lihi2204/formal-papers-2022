# Common Pairs of Graphs (`arXiv:2208.02045`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Natalie Behague, Natasha Morrison, and Jonathan A. Noel,
*Common Pairs of Graphs* (`arXiv:2208.02045`), covering all definitions, lemmas, theorems,
corollaries, flag-algebra verifications, and open problems from the compiled source
`common1.tex`.

## Formalization Notes

All line numbers and labels below refer to the compiled LaTeX source
`common1.tex` (`arXiv:2208.02045`).

### 1. Printed `(1/3, 2/3)` Flag Algebra Certificate Matrices Fail Positive Semidefiniteness (Repaired)

- **Source location**: `common1.tex:1286-1324` (Section 5, proof of Theorem 1.8, ),
  displaying four `8 × 8` integer matrices `S'₁, S'₂, S'₃, S'₄` scaled by `1 / 53084160`.
- **Note**: For the constant-`1/3` graphon `W ≡ 1/3` (which attains equality in Definition
   for `(C₄, C₅)` at `(p₁, p₂) = (1/3, 2/3)`), the 3-vertex-rooted flag
  vector on the 8 flags `F_{i,1}, …, F_{i,8}` is proportional to `v₁₃ = (8, 4, 4, 4, 2, 2, 2, 1)`.
  Complementary slackness for a positive semidefinite certificate requires `v₁₃ᵀ M'ᵢ v₁₃ = 0`
  and hence `M'ᵢ v₁₃ = 0`. While each printed matrix `M'ᵢ = (1 / 53084160) S'ᵢ` satisfies
  `v₁₃ᵀ M'ᵢ v₁₃ = 0` (`thirdConstantFlagVec_quadForm_printedThirdMatrix`), none annihilates `v₁₃`:
  the `0`-th entries of `S'ᵢ v₁₃` are `-66, -252, 648, -12`
  (`printedThirdMatrix_mulVec_thirdConstantFlagVec_ne_zero`). Consequently, none of the four
  printed matrices is positive semidefinite: evaluating `zᵢᵀ S'ᵢ zᵢ` at explicit integer vectors
  `z₀ = (2560377, 1280188, 1280188, 1280188, 640094, 640094, 640094, 320047)`,
  `z₁ = (1176690, 588345, 588345, 588344, 294172, 294173, 294173, 147086)`,
  `z₂ = (434817, 217409, 217409, 217409, 108705, 108705, 108704, 54352)`, and
  `z₃ = (1773045, 886523, 886523, 886523, 443261, 443261, 443261, 221631)` yields `-60`, `-696`,
  `-3456`, and `-120`, respectively.
- **Formalized counterexamples**: Proved under standard Lean axioms in
  `Papers/arxiv_2208_02045/ErrataCounterexamples.lean` via `printedThirdMatrix_not_posSemidef`
  and `errataWitnessVec_quadForm_printedThirdMatrix_neg`.
- **Formalization**: Theorem  itself holds as stated. In
  `Papers/arxiv_2208_02045/FlagThirdCert.lean`, we construct four exact symmetric integer matrices
  `thirdScaledMatrix 0 .. 3` scaled by `1 / 3840` (`thirdMatrix 0 .. 3`) that preserve the full
  automorphism symmetry of each 3-vertex type `Fᵢ`, satisfy exact complementary slackness
  `Nᵢ v₁₃ = 0` (`thirdScaledMatrix_mulVec_constFlag`), admit explicit unscaled integer rank-1
  sum-of-squares decompositions (`thirdMatrix_posSemidef`), and attain exact equality `13 / 60` in
  all `34` 5-vertex isomorphism-class inequalities (`flagQuadSum_thirdScaledMatrix_eq`), proving
  `isCommonPair_cycleGraph_four_five_third`.

### 2. Minor Typographical Slips in Source Statements and Proofs

1. **Disjoint-union index upper bound (`common1.tex:873, 878`, )**: The
   statement writes `Let t ≥ 1, let F₁, …, Fₛ and H be non-empty graphs` and `1 ≤ i ≤ t`, where
   `s` is the number of graphs `F₁, …, Fₛ`. Formalized with `s ≥ 1` in `isCommonPair_sigmaGraph`
   (`Papers/arxiv_2208_02045/SidorenkoUnions.lean`).
2. **Multicolour rescaling proof typo (`common1.tex:1355`, proof of )**: The
   proof prints `W_{k+1}' = q_k` in place of `W_{k+1}' = q_{k+1}` (while the subsequent display
   uses `q_{k+1}`). Formalized with `W' (Fin.last k) = qLast` in
   `not_isCommonTuple_succ_of_not_isCommonTuple` (`Papers/arxiv_2208_02045/Multicolor.lean`).
3. **Multicolour 3-colour perturbation typo (`common1.tex:1375`, proof of )**:
   The proof prints `W₂ = W₃ = p₂ + U₂` instead of `Wᵢ = pᵢ + Uᵢ` for `i ∈ {2, 3}` (note that
   `U₂ = U₃ = -p · B^δ`, whereas `p₂` and `p₃` need not be equal). Formalized with
   `W₁ = p₁ + U₁`, `W₂ = p₂ + U₂`, `W₃ = p₃ + U₃` in
   `not_isCommonTuple_three_of_odd_min_girth` (`Papers/arxiv_2208_02045/Multicolor.lean`).
4. **Glued-flag typo in `J = K₃ ⊔ K₂` illustration (`common1.tex:1280`, proof of )**:
   In the verification example for `J = K₃ ⊔ K₂`, the prose writes
   `c(F_{i,a}, F_{i,b}, K₅) = 0` in place of `c(F_{i,a}, F_{i,b}, J) = 0`. Formalized accurately
   for `J = K₃ ⊔ K₂` in `flagCoeff_k3DisjointK2` (`Papers/arxiv_2208_02045/FlagHalfCert.lean`).

## Source & Attribution

- **Title**: *Common pairs of graphs*
- **Author(s)**: Natalie Behague, Natasha Morrison, Jonathan A. Noel
- **Copyright**: Copyright © 2025 Natalie Behague, Natasha Morrison, Jonathan A. Noel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.02045 (`arXiv:2208.02045v3`); DOI: https://doi.org/10.1017/s0963548325000094; Combinatorics, Probability and Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All definitions, intermediate lemmas, main theorems, corollaries, verification examples, and
counterexamples are formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s, zero extra axioms, and zero `native_decide`
uses. All 32 flag diagrams `\ZeroZero`..`\ThreeZeroSeven` (`common1.tex:163-755`) are formalized
via the inline TikZ graph definitions (`baseFlagAdj`, `flagLeafAdj` in
`Papers/arxiv_2208_02045/FlagAlgebras.lean`), and the external flag-algebra certificate checks
referenced in Section 5 (`common1.tex:1274, 1324`) are verified inside the Lean kernel across
all `1024` labelled `5`-vertex graphs and `34` isomorphism classes. The open conjectures,
questions, and problems from Sections 1 and 7 (`IntervalConjecture`, `SidorenkoCommonAllQuestion`,
`SidorenkoCommonSomeQuestion`, `CFourCFiveProblem`, `KFourBarrierConjecture`,
`KFourExceptionalSubgraphConjecture`, `KFourExceptionalInducedConjecture`, `KFourBlowUpConjecture`)
are formalized as standalone definitions in `Papers/arxiv_2208_02045/Defs.lean` and are not assumed
by any theorem.

In Section 5 (`common1.tex:1286-1324`), the four printed `8 × 8` matrices for the `(1/3, 2/3)` case
of Theorem 1.8 (`th:Flag`) fail positive-semidefinite complementary slackness on the constant-`1/3`
flag vector and fail positive semidefiniteness; `Papers/arxiv_2208_02045/ErrataCounterexamples.lean`
proves negative quadratic-form witnesses for all four printed matrices, and
`Papers/arxiv_2208_02045/FlagThirdCert.lean` supplies a repaired exact rational PSD certificate
establishing Theorem 1.8 (`th:Flag`) as stated. See `## Formalization Notes`.

## Architecture & Module Map

### Paper Modules (`Papers/arxiv_2208_02045/`)

- `Papers/arxiv_2208_02045.lean`: root re-export module and combined `isCommonPair_cycleGraph_four_five_half_and_third` (`th:Flag`).
- `Papers/arxiv_2208_02045/Defs.lean`: `IsCommonPair` (`defn:commonPair`), `commonSet` (`π(H₁, H₂)`), `sigmaGraph`, `replicateGraph`, `expansionExpr` (`eq:expansionBound`), `IsCommonTuple` (`defn:commonMulticol`), `blowup`, and all open problems (`conj:Interval`, `ques:Sid`, `prob:CFourCFive`, `conj:K4Barrier`, `conj:K4exceptional`, `conj:K4BlowUp`).
- `Papers/arxiv_2208_02045/SidorenkoUnions.lean`: Bernoulli's inequality (`lem:Bernoulli`), commonality of Sidorenko pairs (`th:Sid`, `π(H₁, H₂) = (0, 1)`), and disjoint unions (`th:unions`, `cor:unions`).
- `Papers/arxiv_2208_02045/OddGirth.lean`: kernel perturbation expansion (`lem:expansion`, `lem:expansionLem`), scaling law (`lem:scaleDown`), degree-1 vertex deletion in `d`-regular kernels (`lem:dregular`), and odd-girth obstructions (`th:Girth`, `cor:Girth`, `cor:specificP`).
- `Papers/arxiv_2208_02045/KFourObstruction.lean`: tensor products (`lem:tensorLem`), Walsh kernel (`defn:kernel`, `lem:blackBox`), local obstruction (`rem:local`), and `K₄`-freeness of common pairs (`th:KFour`).
- `Papers/arxiv_2208_02045/FlagAlgebras.lean`: two-block graphon bound for `(C₄, C₅)` (`th:CFourCFiveNot`), 5-vertex induced densities and orbit-stabilizer identity (`obs:sumToOne`, `eq:sumToOne`), injective density expansion (`lem:tinj`), 3-vertex-rooted flag PSD lemma (`lem:PSD`), double counting (`eq:doubleCount`), and flag certificate reduction (`lem:flagLem`).
- `Papers/arxiv_2208_02045/ErrataCounterexamples.lean`: explicit counterexample proofs refuting positive semidefiniteness of the four printed `(1/3, 2/3)` matrices (`common1.tex:1286-1324`).
- `Papers/arxiv_2208_02045/FlagClasses.lean`: full 1024-graph classification into `34` isomorphism classes, automorphism counts, `C₄`/`C₅ᶜ` injective counts, glued-flag coefficients, and integer SOS PSD reduction.
- `Papers/arxiv_2208_02045/FlagHalfCert.lean`: `(1/2, 1/2)` PSD certificate (`M₁..M₄`) and explicit verification examples for `K₅` and `K₃ ⊔ K₂`.
- `Papers/arxiv_2208_02045/FlagThirdCert.lean`: repaired `(1/3, 2/3)` PSD certificate (`N₁..N₄` scaled by `1 / 3840`) proving `(C₄, C₅)` is `(1/3, 2/3)`-common (`th:Flag`).
- `Papers/arxiv_2208_02045/Multicolor.lean`: multicolour commonality monotonicity (`lem:kCol`), Sidorenko tuple commonality, local obstruction (`rem:localKCol`), and odd minimal girth obstruction (`th:GirthKCol`, `k ≥ 3` corollary).

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Combinatorics/DenseGraphLimits/CycleCommonality.lean`: alternating `±1` kernel and commonality of all cycles `SimpleGraph.isCommon_cycleGraph`.
- `PaperLib/Combinatorics/DenseGraphLimits/KernelOperations.lean`: symmetric kernel arithmetic, tensor products, scaling (`SymmKernel.scaleDown`), `d`-regularity (`SymmKernel.IsRegularOf`), degree-1 vertex reduction, and vanishing on acyclic graphs for `0`-regular kernels.
- `PaperLib/Combinatorics/DenseGraphLimits/WalshKernel.lean`: measure-preserving dyadic pair coding `unitIntervalPairCoding` and the 4-block Walsh kernel with full standard-axiom proofs of the Jagger–Šťovíček–Thomason bounds (`t(K₄, K) = -1/2`, `|t(F, K)| ≤ 1/2`, `|t(F, K)| ≤ 1/4`).
- `PaperLib/Combinatorics/GirthRamseyTheory/MinimalCycleRigidity.lean`: acyclicity of subgraphs with fewer than `egirth` edges and bijection between minimal non-acyclic edge subsets and `egirth`-cycles.
