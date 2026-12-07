# A Few New Orders for D-Optimal Matrices (`arXiv:2210.03931v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### Statement Discrepancies and Formalization Notes (`arXiv:2210.03931v1`)

All citations refer to `main.tex` (`arXiv:2210.03931v1`).

### 1. Omission of `v = 189` from the list of open odd orders below `200` (`main.tex:135`)

- **Statement in source (`main.tex:132-136`)**: The introduction states that among all odd integers `v < 200` for which `2v - 1` is a sum of two squares, no D-optimal matrices of order `2v` were known only in the following 17 cases: `99, 115, 123, 135, 141, 147, 153, 159, 163, 167, 169, 175, 177, 185, 187, 195, 199`.
- **Discrepancy**: `v = 189` is also an odd integer below `200` for which `2v - 1 = 377 = 4^2 + 19^2 = 11^2 + 16^2` is a sum of two squares, and Table 1 (`main.tex:188-189`) marks both normalized parameter sets `(189; 87, 83; 76)` and `(189; 92, 81; 79)` with `?` (no known D-optimal matrix of order `378`).
- **Formalization**: `Papers.arxiv_2210_03931.oddOrdersNoKnownBelow200_valid_and_189_omitted` (`ParameterSets.lean`, proved under standard Lean axioms) certifies the property for all 17 listed values together with `v = 189` (`189 ∉ oddOrdersNoKnownBelow200`), and `Papers.arxiv_2210_03931.mem_table1Params_iff` includes both `v = 189` parameter sets in Table 1.

### 2. Typographical error `46 → 40` in the `v = 145` orbit representatives (`main.tex:452`)

- **Statement in source (`main.tex:451-456`)**: For `x = 8` (`v = 145`) and the order-`7` subgroup `H = {1, 16, 36, 81, 111, 136, 141} ⊆ (ZMod 145)ˣ`, the paper defines `X = H · R` with `R = {1, 3, 4, 7, 8, 10, 12, 26, 29, 46}` and states that `(X, 11X)` and `(X, 14X)` are cyclic `(145; 64, 64; 56)` D-optimal difference families.
- **Discrepancy**: Because `H · 46` has size `7` and is disjoint from the other orbits in `R`, the printed set gives `#X = 64`, yet neither `(X, 11X)` nor `(X, 14X)` is a `(145; 64, 64; 56)` difference family: at difference `d = 1 ∈ ZMod 145`, the combined difference count is `54 ≠ 56` for `(X, 11X)` and `57 ≠ 56` for `(X, 14X)`.
- **Counterexample and repair**:
  - `Papers.arxiv_2210_03931.x145_printed_not_df` (`BorderlineCases.lean`, proved under standard Lean axioms) certifies `#X₁₄₅_printed = 64` while refuting `Finset.IsTwoBlockDifferenceFamily 145 64 64 56` for both `μ = 11` and `μ = 14`.
  - Replacing `46` by `40` in `R₁₄₅_repaired = {1, 3, 4, 7, 8, 10, 12, 26, 29, 40}` restores every claim (`40` lies in the `H`-orbit `{40, 50, 60, 75, 90, 130, 135}`, distinct from all other orbits): `Papers.arxiv_2210_03931.x145_repaired_orbits` verifies that `29` is fixed and the other nine orbits have size `7` (`#X₁₄₅_repaired = 64`), `x145_repaired_df_11` and `x145_repaired_df_14` prove the `(145; 64, 64; 56)` difference-family property, and `x145_repaired_dOptimal_order_290` constructs D-optimal matrices of order `290`.

### 3. Equivalence relation for the `v = 145` families `(X, 11X)` and `(X, 14X)` (`main.tex:454-456`)

- **Statement in source (`main.tex:454-456`)**: The paper states that `(X, 11X)` and `(X, 14X)` are nonequivalent D-optimal difference families and notes that `|X ∩ 11X| = 15` while `|X ∩ 14X| = 21`.
- **Formalization note**: In `ZMod 145`, the repaired set `X₁₄₅_repaired` satisfies `11 * X + 87 = 14 * X`. Consequently:
  - Under simultaneous affine equivalence (`Finset.AreSimultaneousAffineEquivDF`), where the same automorphism and same translation `(α(·) + c)` apply to both blocks, `#(X ∩ Y)` is an invariant; `15 ≠ 21` therefore certifies nonequivalence (`Papers.arxiv_2210_03931.x145_repaired_not_simultaneous_affine_equiv`).
  - Under the coarser equivalence permitting independent block translations `(α(X) + a, α(Y) + b)` and block swapping (`Finset.AreEquivalentTwoBlockDF`), `(X, 11X)` and `(X, 14X)` are equivalent via `(id, 0, 87)` (`Papers.arxiv_2210_03931.x145_repaired_areEquivalentTwoBlockDF`).

### 4. Series domain boundary notes for Table 2 (`x = 1`) and Table 3 (`x = 2`)

- **Table 2, `x = 1` (`main.tex:356`)**: `(3; 1, 0; 0)` is tagged `KKS`, although `main.tex:200` specifies prime powers `q` (`¬ IsPrimePow 1`). The underlying planar conic-sum construction still applies at `q = 1` and produces the valid cyclic family `({1}, ∅)` in `ZMod 3` (`Papers.arxiv_2210_03931.table2_kks_coverage`, `Papers.arxiv_2210_03931.table2_x1_zmod3`).
- **Table 3, `x = 1, 2` (`main.tex:413-414`)**: `(13; 4, 4; 2)` is tagged `W`, although Brouwer's series (`main.tex:202, 206`) is stated for odd prime powers `q`. At `q = 2, h = 2`, the projective plane `PG(2, 3)` is a `(13, 4, 1)` symmetric BIBD giving an order-`26` Whiteman D-optimal matrix unconditionally under standard Lean axioms (`Papers.arxiv_2210_03931.table3_whiteman_two`). Similarly, at `x = 1` (`¬ IsPrimePow 1`), `(5; 1, 1; 0)` is realized unconditionally under standard Lean axioms by `S₅ = 2I₅ - J₅` (`Papers.arxiv_2210_03931.table3_whiteman_one`) and by the cyclic family `({1}, {3})` (`Papers.arxiv_2210_03931.table3_x1_df_order_10`).

## Source & Attribution

- **Title**: *A few new orders for D-optimal matrices*
- **Author(s)**: Dragomir Ž. Djoković
- **Copyright**: Copyright © 2022 Dragomir Ž. Djoković (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.03931 (`arXiv:2210.03931v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory formalizes Dragomir Ž. Djoković's note *"A few new orders for D-optimal matrices"* (`arXiv:2210.03931v1`), constructing the first D-optimal $\{\pm 1\}$-matrices of orders `222`, `234`, `258`, and `278` from cyclic two-block supplementary difference families together with the paper's determinant bounds, parameter-set classification, the KKS and Whiteman infinite series, and borderline examples.

### Formalized Results and Conditional Scope

- **Main results formalized**:
  - Hadamard characterization at orders `1` and `2`, the Ehlich–Wojtas bound (`maxPmOneDet (2 * v) ≤ ehlichBound v`), and the Ehlich–Cohn strict inequality when `2v - 1` is not a sum of two squares.
  - The two-block array commuting Gram criterion and difference-family determinant bridge.
  - The `(x, y)` normalization bijection (`x ≥ y ≥ 0`), the complete characterization of all `40` normalized D-optimal parameter sets with `100 < v < 200` (Table 1), and the Table 2 (`λ = s`) and Table 3 (`r = s`) enumerations for `1 ≤ x ≤ 15`.
  - The KKS infinite series (`exists_isDOptimalMatrix_kks_series`, proved from Singer difference sets via planar conic sums), Brouwer's symmetric design series (`exists_brouwer_sbibd`), small Whiteman designs at `x = 1` (`v = 5`, `S = 2I₅ - J₅`) and `x = 2` (`v = 13`, from `PG(2, 3)`), Whiteman's general SBIBD-to-D-optimal matrix implication (`isDOptimalMatrix_whitemanArray_of_sbibd`), and the general Whiteman infinite series (`exists_isDOptimalMatrix_whiteman_series`, `table3_whiteman_coverage` for odd prime powers `q`).
  - All `21` newly constructed cyclic D-optimal difference families in Section 3 (`10` for `v = 111`, `8` for `v = 117`, `1` for `v = 129`, `2` for `v = 139`), their pairwise nonequivalence via the cross-difference cube-sum invariant, and D-optimal matrices attaining `ehlichBound v` at orders `222`, `234`, `258`, and `278`.
  - Borderline constructions and nonequivalence results in Sections 4–5 for `v ∈ {3, 5, 13, 85, 113, 145}`, together with the `v = 145` printed-set counterexample and `46 → 40` repair.
- **Open conjectures and conditional results**:
  - `Papers.arxiv_2210_03931.isDOptimal_hadamard_four_dvd` takes `Matrix.HadamardConjectureAt (m / 4)` as an explicit hypothesis.
  - `Papers.arxiv_2210_03931.Conjecture1`, `Papers.arxiv_2210_03931.KswxConjecture`, and `Papers.arxiv_2210_03931.BorderlineEqualBlockDSQuestion` are defined as `Prop` predicates matching the paper's open conjectures and difference-set question.
- **Statement discrepancies**: Minor source discrepancies (`v = 189` omitted from `main.tex:135`, the `46 → 40` typo at `main.tex:452`, and the simultaneous-affine vs. independent-translation equivalence distinction at `main.tex:454-456`) are documented and verified in [Formalization Notes](#formalization-notes).

## Module Map

| File | Paper section(s) | Main contents |
| :--- | :--- | :--- |
| [`../arxiv-2210.03931.lean`](Papers/arxiv_2210_03931/) | All | Top-level module re-exporting all four paper modules |
| [`ParameterSets.lean`](Papers/arxiv_2210_03931/ParameterSets.lean) | §§1–2 (`main.tex:58-219`) | D-optimality, Ehlich bounds, normalization bijection, Conjecture 1, Table 1 (`40` parameter sets), KKS & Whiteman series |
| [`Order111.lean`](Papers/arxiv_2210_03931/Order111.lean) | §3 (`main.tex:240-276`) | Five `(111; 51, 46; 42)` and five `(111; 55, 45; 45)` cyclic DFs, pairwise nonequivalence, order-`222` D-optimal matrices |
| [`Orders117To139.lean`](Papers/arxiv_2210_03931/Orders117To139.lean) | §3 (`main.tex:279-330`) | Eight `(117; 56, 48; 46)` DFs, one `(129; 57, 56; 49)` DF, two `(139; 67, 58; 56)` DFs, nonequivalence, orders `234`, `258`, `278` |
| [`BorderlineCases.lean`](Papers/arxiv_2210_03931/BorderlineCases.lean) | §§4–5 (`main.tex:332-457`) | `λ = s` (Table 2) and `r = s` (Table 3) formulas, multipliers, open questions, `v ∈ {3, 5, 13, 85, 113, 145}` DFs, `v = 145` counterexample & repair |

### Supporting `PaperLib` Modules

- `PaperLib.LinearAlgebra.Matrix.DOptimal`: `Matrix.IsPmOneMatrix`, `Matrix.IsDOptimalMatrix`, `Matrix.maxPmOneDet`, `Matrix.twoBlockArray`, `Matrix.whitemanArray`, determinant identities.
- `PaperLib.LinearAlgebra.Matrix.EhlichBound`: `Matrix.ehlichBound`, `Matrix.PosDef.det_le_ehlich`, `Matrix.maxPmOneDet_two_mul_le_ehlichBound`, `Matrix.maxPmOneDet_two_mul_lt_ehlichBound_of_not_sum_two_sq`, D-optimality criteria.
- `PaperLib.Combinatorics.DifferenceSet.Supplementary`: `Finset.IsTwoBlockDifferenceFamily`, equivalence and invariant `Finset.crossDiffCubeSum`, parameter normalization, multipliers, Cayley/circulant Gram matrices, canonical open-conjecture predicates.
- `PaperLib.Combinatorics.DifferenceSet.KoukouvinosSeries`: planar conic-sum difference-family construction from Singer difference sets.
- `PaperLib.Combinatorics.BlockDesign.BrouwerDesign`: symmetric BIBD `±1`-incidence Gram matrix, unconditional small Brouwer designs (`(3, 1)`, `(5, 1)`, `(2, 2)`) and sharpness lemmas, plus `Finset.exists_isSymmetricBIBD_brouwer`.

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2210_03931'
```
