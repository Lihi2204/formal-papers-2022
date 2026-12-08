# Lower Bounds for Subset Sum in Resolution with Modular Counting

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standalone Lean 4 (`v4.36.0`) formalization of Fedor Part, *Lower Bounds for Subset Sum in
Resolution with Modular Counting* (`arXiv:2202.08214v1`; compiled TeX title *Resolution with
Counting: Lower Bounds for Proofs of Membership in the Complement of a Linear Map Image of the
Boolean Cube*).

## Source & Attribution

- **Title**: *Lower Bounds for Subset Sum in Resolution with Modular Counting*
- **Author(s)**: Fedor Part
- **Copyright**: Copyright © 2022 Fedor Part (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.08214v1 (`arXiv:2202.08214v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every compiled definition, proposition, lemma, claim, theorem, and corollary in
`gacr.tex` is formalized in `namespace Papers.arxiv_2202_08214`
and proved `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero megatheorems. All main lower bounds for `LinTrees^(p)` and tree-like
`Res(lin_{𝔽_p})` (Theorem 5.5 and Corollaries 5.8, 5.9),
as well as the `BinRegDags^(p)` lower bound in terms of `(s, r)`-robustness (Theorem
5.10), are proved unconditionally; the superpolynomial `BinRegDags^(p)` consequence
(`binRegDag_superpolynomial_of_robustnessConjecture`) and the implication between the two
robustness conjectures (`simplerRobustnessConjecture_imp_robustnessConjecture`) are proved
conditionally with explicit `Prop` hypothesis binders (`RobustnessConjecture`,
`SimplerRobustnessConjecture`), matching the paper.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2202_08214.RobustnessConjecture` (Conjecture 4.2, `gacr.tex:642-644`): explicit `Prop` hypothesis for `binRegDag_superpolynomial_of_robustnessConjecture`.
  - `Papers.arxiv_2202_08214.SimplerRobustnessConjecture` (Conjecture 4.3, `gacr.tex:667-671`): explicit `Prop` hypothesis for `simplerRobustnessConjecture_imp_robustnessConjecture`.

## Formalization Notes

During formalization of `gacr.tex` (`arXiv:2202.08214v1`), four
intermediate statements (Lemma 5.1, Claim 5.2, Claim 5.7, and Claim 5.12) required slight
hypothesis tightenings to hold verbatim; in each case, we include a public counterexample theorem
(under standard Lean axioms) witnessing the literal statement together with the sharp repair used
to complete every downstream theorem in full:

1. **Lemma 5.1 (`gacr.tex:683-685`, `361-363`)**:
   As stated literally for arbitrary bases `A_i ⊆ 𝔽_p^m` without assuming `0 ∈ A_i`, the Minkowski
   sum `A_1 + ⋯ + A_t` need not cover `𝔽_p^m` (for instance, it can collapse to a proper coset even
   for arbitrarily large `t`), as witnessed by
   `Papers.arxiv_2202_08214.addComb_literal_counterexample`. Replacing each summand by `A_i ∪ {0}`
   (equivalently assuming `0 ∈ A_i`, which matches the paper's actual application to column pairs
   `{0, a_i}` in Theorem 5.3) yields `Papers.arxiv_2202_08214.sum_bases_insert_zero_eq_univ` with
   the paper's constant `C_E p * m ^ 2`, completing the proof of Theorem 5.3 (`eccSat`) and all
   downstream results.

2. **Claim 5.2 (`gacr.tex:688-691`)**:
   For the same reason as Lemma 5.1, the literal statement for bases `A_i ⊆ 𝔽_p^m` omitting `0`
   need not contain a full line in a direction outside `⟨S⟩`, as witnessed by
   `Papers.arxiv_2202_08214.blockClaim_literal_counterexample`. Replacing each summand by
   `A_i ∪ {0}` yields `Papers.arxiv_2202_08214.exists_line_outside_span_of_bases_insert_zero` with
   the paper's constant `C_E p * m`, which directly powers `sum_bases_insert_zero_eq_univ` and
   Theorem 5.3 (`eccSat`).

3. **Claim 5.7 (`gacr.tex:831-834`)**:
   The stated weight threshold `ω(P) > d_R · τ_0` is one multiple of `τ_0` short in the boundary
   case where `d_R + 1` linearly independent equations in `P ⊔ R` of weight `≤ τ_0` combine to a
   nonzero element of `P` of weight `(d_R + 1) · τ_0`, as witnessed by
   `Papers.arxiv_2202_08214.shortDimClaim_literal_counterexample`. Strengthening the hypothesis by
   one `τ_0` to `(Module.finrank (ZMod p) R + 1) * τ₀ < d_P` (`finrank_shortSubspace_le`) yields a
   sharp theorem that is already satisfied by the asymptotic parameters of Theorem
   5.5 (`(s + 1) * τ < d`), completing Theorem 5.5 and Corollaries
   5.8 and 5.9 unchanged.

4. **Claim 5.12 (`gacr.tex:1062-1065`)**:
   The statement allows arbitrary subsets `X ⊆ 𝔽_p^n` of size `≥ 2 ^ ((1 - ε) * n)`, whereas the
   proof counts `2 ^ (n - r)` suffix vectors `b_v`, which holds for Boolean inputs `X ⊆ {0, 1}^n`
   but fails for general `X ⊆ 𝔽_p^n` when `p ≥ 5` (for example, `M = [1, 0]` over `𝔽_5` and
   `X = {0} × 𝔽_5` has `|X| = 5 ≥ 2 ^ ((1 - ε) * 2)` yet `|M(X)| = 1 < 2 ^ (1 - 2 ε)`), as
   witnessed by `Papers.arxiv_2202_08214.imgLB_literal_counterexample`. Restricting to Boolean
   subsets `X ⊆ {0, 1}^n` (`card_image_matrix_bool_ge`) matches both the proof in `gacr.tex` and
   its application to `B_0 ⊆ {0, 1}^s` in Theorem 5.10 (`binRegDag_size_lower_bound`).

In addition, one remark concerns a later revision of the paper, outside the formalized v1:

5. **Prime-power form of Theorem 5.3 in `arXiv:2202.08214v3` (`gacr_v2.tex:1161-1169`, Theorem
   `thm:isemptyECC`, part "Emptyness")**:
   The revision states, for every prime power `q`, that if `d ≥ (q ln q) k^3` then every system
   `A x = b` over `𝔽_q` whose row code has minimum distance `≥ d` is 0-1 satisfiable. When `q` is
   not a prime this fails for every threshold. Some `β ∈ 𝔽_q` lies outside the prime subfield,
   while every 0-1 combination of the columns of a 0-1 matrix lies inside it; the `k × kD` block
   matrix whose `i`-th row is the indicator of the `i`-th block of `D` columns has minimum distance
   `≥ D`, and `(β, …, β)` has no 0-1 solution (for instance `k = 1`, the all-ones row of length `D`
   over `𝔽_25`). This is
   `Papers.arxiv_2202_08214.FieldThreshold.exists_unsolvable`, with
   `Papers.arxiv_2202_08214.FieldThreshold.not_zeroOneThreshold_galoisField` (`q = p^e`, `e ≥ 2`)
   and `Papers.arxiv_2202_08214.FieldThreshold.not_eccSat_primePower` (any constant `c` in
   `c · k^3 ≤ d`). The prime case formalized here is unaffected: over `ZMod p` the general
   definitions agree with the package's own, and Theorem 5.3 gives a threshold
   (`Papers.arxiv_2202_08214.FieldThreshold.zeroOneThreshold_zmod`). The counterexample was found
   and formalized with AI assistance (Claude) and is not part of the paper.

## Module Structure

- `Papers/arxiv_2202_08214/Defs.lean`: linear equations `LinEq`, partial Boolean assignments
  `PartialAssign`, restrictions `LinEq.restrictLin`, semantic entailment `BoolEntails`, minimum
  weight `HasMinWeight`, `ECCInstance`, `(s, r)`-robustness `IsRobust`, `IsOptimalCodeRate`,
  `RobustnessConjecture`, and `SimplerRobustnessConjecture`.
- `Papers/arxiv_2202_08214/AdditiveComb.lean`: Cauchy–Davenport lower bounds on `{0, 1}` linear
  forms, literal counterexamples and sharp repairs of Claim 5.2, Lemma
  5.1, and Claim 5.12, and Theorem 5.3.
- `Papers/arxiv_2202_08214/SemanticEntailment.lean`: sharpness of Theorem 5.3 in
  dimension 2 (`eccSat_dim_two_sharp`) and Corollary 5.4 (`implClaim_submodule`,
  `implClaim`).
- `Papers/arxiv_2202_08214/HardInstances.lean`: `LinSys^(p)` `coNP`-completeness (`p ≥ 5`, with
  `LinSysSat` `NP`-complete for `p ≥ 4`) via polynomial-time reduction from
  `PositiveOneInExactThreeSAT` (`Cslib.Complexity.coNPComplete`), Gilbert–Varshamov construction
  of `ECC^0_n` instances via `TauCeti.LinearCode` and `PaperLib.InformationTheory.Coding`,
  optimal-code-rate existence, and `SimplerRobustnessConjecture → RobustnessConjecture`.
- `Papers/arxiv_2202_08214/ProofSystems.lean`: `Res(lin_{𝔽_p})`, `Res(lin^≠_{𝔽_p})`, tree-like
  fragments, soundness, and constructive `p`-simulation (`resLin_simulates_resLinNeq`).
- `Papers/arxiv_2202_08214/SplittingSystems.lean`: `LinDags^(p)`, `BinDags^(p)`, `BinRegDags^(p)`
  with the `2 ^ (n + 1) - 1` upper bound (`exists_binRegDag_size_le`), `LinTrees^(p)`, and
  Proposition 3.3 (`linTree_of_treeResLinNeq`, `treeResLinNeq_of_linTree`).
- `Papers/arxiv_2202_08214/SplittingDagsEquiv.lean`: Proposition 3.2
  (`linDag_of_resLinNeq`, `resLinNeq_of_linDag`).
- `Papers/arxiv_2202_08214/ProverDelayer.lean`: Prover–Delayer games for `LinTrees^(p)` and
  tree-like `Res(lin_{𝔽_p})`, exponential size lower bounds, and Theorem 3.4
  (`treeResLinDelayer_of_linTreeDelayer`).
- `Papers/arxiv_2202_08214/LinTreesLowerBound.lean`: Claim 5.7 (counterexample +
  repair), Claim 5.6, Theorem 5.5, and Corollaries 5.8
  and 5.9.
- `Papers/arxiv_2202_08214/BinRegDagsLowerBound.lean`: Claim 5.11 (`gacr.tex:995-1035`), Theorem
  5.10 (`binRegDag_size_lower_bound`), conditional superpolynomial corollary
  (`binRegDag_superpolynomial_of_robustnessConjecture`), and non-degenerate intended-domain joint
  non-vacuity witnesses (`eccInstance_witness_seven`, `binRegDag_witness_joint_nonvacuous`).
- `Papers/arxiv_2202_08214/NonPrimeFieldThreshold.lean`: the prime-power form of Theorem 5.3
  stated in `arXiv:2202.08214v3` fails over every non-prime finite field (Formalization Notes,
  item 5); agreement with the package's definitions over `ZMod p`.
- `Papers/arxiv_2202_08214.lean`: root umbrella module re-exporting all submodules.

## Statement Correspondence

| Source item (`gacr.tex`) | Lean declaration (`Papers.arxiv_2202_08214.*`) | Notes |
| :--- | :--- | :--- |
| Upper bound (`gacr.tex:188-191`) | `exists_binRegDag_size_le` | `BinRegDags^(p)` refutation of size `≤ 2^(n+1) - 1` |
| Proposition 3.1 (`gacr.tex:471-473`) | `resLin_simulates_resLinNeq` | Constructive `p`-simulation of `Res(lin^≠)` by `Res(lin)` |
| Defs (`gacr.tex:492-535`) | `LinDag`, `LinDag.IsBinDag`, `BinRegDag`, `LinTree` | Splitting DAG/tree refutation systems |
| Proposition 3.2 (`gacr.tex:537-539`) | `linDag_of_resLinNeq`, `resLinNeq_of_linDag` | Bidirectional polynomial equivalence |
| Proposition 3.3 (`gacr.tex:541-543`) | `linTree_of_treeResLinNeq`, `treeResLinNeq_of_linTree` | Bidirectional tree polynomial equivalence |
| Prover–Delayer games (`gacr.tex:554-577`) | `LinTreeDelayer`, `TreeResLinDelayer`, `two_pow_le_linTree_size_of_delayer`, `two_pow_le_treeResLin_size_of_delayer` | Exponential leaf/size lower bounds `2 ^ h` |
| Theorem 3.4 (`gacr.tex:580-605`) | `treeResLinDelayer_of_linTreeDelayer` | Lifting `LinTrees^(p)` Delayer to tree-like `Res(lin)` |
| Definition (`gacr.tex:609-611`) | `LinSys`, `LinSysSat` | Complement of linear image of `{0, 1}^n` |
| Proposition 4.1 (`gacr.tex:613-623`) | `linSysSat_npComplete`, `linSys_coNPComplete` | `coNP`-completeness for prime `p ≥ 5` (`LinSysSat` `NP`-complete for `p ≥ 4`) |
| `ECC_{n,k,d}` & `ECC^0_n` (`gacr.tex:625-640`) | `ECCInstance`, `eccZeroDim`, `exists_eccZero_family` | Gilbert–Varshamov family with `d = Ω(n / log_2 n)` |
| Definition (`gacr.tex:628-640`) | `IsRobust` | `(s, r)`-robustness |
| Conjecture 4.2 (`gacr.tex:642-644`) | `RobustnessConjecture` | Explicit `Prop` conjecture predicate |
| Optimal code rate (`gacr.tex:647-666`) | `IsOptimalCodeRate`, `exists_optimalCodeRate_eccInstance`, `simplerRobustnessConjecture_imp_robustnessConjecture` | Existence & reduction from Conjecture 4.3 |
| Conjecture 4.3 (`gacr.tex:667-671`) | `SimplerRobustnessConjecture` | Explicit `Prop` conjecture predicate |
| Lemma 5.1 (`gacr.tex:683-685`) | `sum_bases_insert_zero_eq_univ`, `addComb_literal_counterexample` | Repaired with `A_i ∪ {0}` (see Formalization Notes) |
| Claim 5.2 (`gacr.tex:688-691`) | `exists_line_outside_span_of_bases_insert_zero`, `blockClaim_literal_counterexample` | Repaired with `A_i ∪ {0}` (see Formalization Notes) |
| Theorem 5.3 (`gacr.tex:709-719`) | `eccSat` | Boolean satisfiability for `d_A ≥ C_E(p) · k^3` |
| Corollary 5.4 (`gacr.tex:721-743`) | `implClaim_submodule`, `implClaim` | Semantic entailment for prime `p ≥ 5` |
| Theorem 5.5 (`gacr.tex:747-899`) | `exists_linTree_delayer_omega_d_pow_fifth` | `Ω(d^(1/5))` `LinTrees^(p)` Delayer for `p ≥ 5` |
| Claim 5.6 (`gacr.tex:785-830`) | `exists_partialAssign_minWeight_ge` | Restricting `P ⊔ R` to minimum weight `≥ τ₀` |
| Claim 5.7 (`gacr.tex:831-834`) | `finrank_shortSubspace_le`, `shortDimClaim_literal_counterexample` | Repaired threshold `(d_R + 1) · τ_0 < d_P` |
| Corollary 5.8 (`gacr.tex:901-904`) | `linTree_size_lower_bound`, `linTree_size_lower_bound_eccZero` | `2 ^ Ω(d^(1/5))` and `2 ^ Ω((n / log_2 n)^(1/5))` |
| Corollary 5.9 (`gacr.tex:906-912`) | `treeResLin_size_lower_bound`, `treeResLin_size_lower_bound_eccZero` | Tree-like `Res(lin_{𝔽_p})` lower bounds |
| Theorem 5.10 (`gacr.tex:952-1083`) | `binRegDag_size_lower_bound` | `2 ^ (r / 2)` lower bound for `BinRegDags^(p)` |
| Claim 5.11 (`gacr.tex:995-1035`) | `binRegDag_node_determines_subspace_and_supp` | Node `v_ρ` uniquely determines `(F_ρ, supp(ρ̂))` |
| Claim 5.12 (`gacr.tex:1062-1065`) | `card_image_matrix_bool_ge`, `imgLB_literal_counterexample` | Repaired to `X ⊆ {0, 1}^n` (see Formalization Notes) |
| Superpolynomial corollary (`gacr.tex:1085`) | `binRegDag_superpolynomial_of_robustnessConjecture` | Conditional on `RobustnessConjecture p` |
