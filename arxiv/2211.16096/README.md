# Lean 4 Formalization of `arXiv:2211.16096v1`

This directory contains a Lean 4 formalization of the mathematical definitions, sound theorems,
adjusted formulations, and formal refutations of Siddhartha Siddhiprada Bhoi, Paramapalli Udaya, and Abhay
Kumar Singh, *"Construction of Multiple Constrained DNA Codes"* (`arXiv:2211.16096v1`), proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) strictly inside
`namespace Papers.arxiv_2211_16096`.

Because several key claims involving the homopolymer deletion map `f` (Lemma 6, Theorem 2, Theorem
3, Lemma 8, Lemma 9, and the Section 5 concatenation remark) do not hold as stated,
this formalization proves every sound result, repairs locally repairable bounds (Lemma 2/Theorem 1
stem length `≤ 2`, Theorem 5 cardinality and distance), and provides standard-Lean-axiom disproofs
for every refuted claim across all natural interpretations `IsHomopolymerDeletionVariant` of `f`.

## Formalization Notes

This section documents mathematical and textual discrepancies identified during the Lean 4
formalization of *Construction of Multiple Constrained DNA Codes* (`arXiv:2211.16096v1`, compiled
main file `DNA_Constraint_code.tex`), together with the
corresponding standard-Lean-axiom (`propext`, `Classical.choice`, `Quot.sound`) counterexamples
and repairs in `Papers/arxiv_2211_16096/`.

Note on section numbering: `DNA_Constraint_code.tex` skips `Lemma 7` between `Lemma 6` (line 196)
and `Lemma 8` (line 225).

### 1. Repairable Discrepancies (Counterexample and Adjusted Formulation Formalized)

1. **Lemma 2 (Part 2) and Theorem 1 — Stem-length bound is `≤ 2`, not `≤ 1`**
   (`DNA_Constraint_code.tex:168-169`, `186-187`)
   - **Note**: Lemma 2 (lines 168–169) asserts that `S^n` is free from secondary structures
     of stem length more than `1`, inferring from `U_6` being free of length-`2` disjoint
     secondary-complement subsequences (which by Lemma 1 only forbids stem length `> 2`, not `> 1`).
     Theorem 1 (lines 186–187) repeats the stem-length `≤ 1` conclusion for `φ(C)`.
   - **Counterexamples**:
     - `Papers.arxiv_2211_16096.lemma2_stem_le_one_literal_refuted` and
       `Papers.arxiv_2211_16096.not_SCode_stem_le_one`: `φ(![10, 10, 10, 10]) = TCATCATCATCA`
       belongs to `S^4` and has stem length `2` via pairs `(2, 9)` and `(3, 8)` (`0`-indexed).
     - `Papers.arxiv_2211_16096.exists_SCode_stem_two_of_le`: every `S^n` with `n ≥ 3` contains
       a codeword `(TCA)^n` with stem length `2`.
     - `Papers.arxiv_2211_16096.theorem1_stem_le_one_refuted`: `n = 4`,
       `C = {![10, 10, 10, 10], ![10, 10, 10, 0]}` satisfies `1 ≤ n`, `C.Nontrivial`, and
       `phiMinDist C = 2 ≤ 4`, yet `φ(C)` contains a codeword of stem length `2`.
   - **Formalization**: `Papers.arxiv_2211_16096.SCode_no_disjointSecComp_three` and
     `Papers.arxiv_2211_16096.SCode_no_stem_gt_two` prove every word in `S^n` avoids disjoint
     secondary-complement subsequences of length `3`, hence avoids stems of length `> 2`.
     `Papers.arxiv_2211_16096.phi_code_parameters` gives the amended Theorem 1.

2. **Theorem 5 — Cardinality `11^(11 - δ)` vs `11 - δ`, and `δ = 9` minimum `φ`-distance**
   (`DNA_Constraint_code.tex:231-233`)
   - **Note**: Theorem 5 states parameters `(30, 11 - δ, δ)` for `φ(RS)` over `ZMod 11`
     (`2 ≤ δ ≤ 10`), conflating dimension `k = 11 - δ` with code size `11^(11 - δ)`, and asserting
     exact DNA Hamming distance `d_H(φ(RS)) = δ` for every `δ` in `2..10`. While `d_H(φ(RS)) ≥ δ`
     always holds, for `δ = 9` we have `d_H(φ(RS)) ≥ 10 ≠ 9` for every primitive element
     `α ∈ (ZMod 11)ˣ` and every offset `a` (for `α = 2, a = 0`, `d_H = 10`).
   - **Counterexamples**: `Papers.arxiv_2211_16096.theorem5_card_refuted` (`|φ(RS)| = 11^(11 - δ) ≠ 11 - δ`) and `Papers.arxiv_2211_16096.theorem5_dist_nine_refuted` (`10 ≤ d_H(φ(RS(α, a, 9)))` for all primitive `α` and `a`).
   - **Formalization**: `Papers.arxiv_2211_16096.theorem5_repaired` proves `(30, 11^(11 - δ), d_H ≥ δ)` with reverse-complement constraint and stem length `≤ 2`; exact equality `d_H = δ` is proved for `δ ∈ {2, 3, 4, 5, 6, 10}` at `α = 2, a = 0` (`hammingMinDist_phi_rsCode11_two`, ..., `hammingMinDist_phi_rsCode11_ten`).

3. **Griesmer Bound on Family 1 `C_k`** (`DNA_Constraint_code.tex:217`)
   - **Note**: Line 217 states that `C_k` (`[4^(k - 1), k, 3 * 4^(k - 2)]_{11}` for
     `2 ≤ k ≤ 5`) meets the Griesmer bound `n = ∑_{i=0}^{k-1} ⌈d / 11^i⌉`. Equality holds at
     `k = 2` (`4 = 4`), whereas at `k = 3` the Griesmer bound is `12 + 2 + 1 = 15 ≠ 16 = 4^2` (and
     strictly less than `4^(k - 1)` for `k = 3, 4, 5`).
   - **Formalization**: `Papers.arxiv_2211_16096.familyCode_meets_griesmer_k2` and
     `Papers.arxiv_2211_16096.familyCode_not_meets_griesmer_k3`.

4. **Notation and Printed Example Discrepancies**
   - **Reverse minimum distance (`DNA_Constraint_code.tex:128`)**: The text writes `x ≠ y^r` and
     `x, y^r ∈ C_DNA` instead of `x, y ∈ C_DNA`; `Papers.arxiv_2211_16096.revMinDist` models
     the intended `x, y ∈ C_DNA, x ≠ y^r`.
   - **Figure 1 vs inline example (`DNA_Constraint_code.tex:148, 152` vs `Capture.jpg`)**:
     Figure 1 (`Capture.jpg`) depicts the 26-character sequence `ATTCAAAATGGACCTCCGTAATGGAT`
     (with a `CC` loop between `ATGGA` and `TCCGT`), which has a stem of length `5` and no disjoint
     secondary complement of length `6` (`fig1Seq_hasStem_five`, `fig1Seq_no_disjointSecComp_six`).
     Lines 148 and 152 omit that `CC` pair, printing the 24-character string
     `ATTCAAAATGGATCCGTAATGGAT` (and indexing `(x_j, x_{5+j})` instead of `(x_j, x_{25-j})`),
     which does contain a disjoint secondary-complement pair of length `6` at `[11..16]` (`ATCCGT`)
     and `[18..23]` (`ATGGAT`) (`lemma1TextSeq_has_disjointSecComp_six`).
   - **Homopolymer deletion example (`DNA_Constraint_code.tex:195`)**: Line 195 mixes prose "length
     more than four" and "doubly even positions of `y`" with symbolic `l ≥ 4` and `j mod 4 = 0`,
     and prints a 19-character output `ACCACCCTCCCTAAATAAA` for the 18-character input
     `ACCACCCCCCCAAAAAAA`; the actual 18-character image under `homopolymerDelete` is
     `ACCACCCTCCCTAAATAA` (`section3_2_example_homopolymerDelete`). All refuted claims for `f`
     are proved across all four interpretations in `IsHomopolymerDeletionVariant`.

### 2. Key Results That Do Not Hold as Stated (Formally Refuted Under Standard Lean Axioms)

Each item below is refuted under all standing and local hypotheses of the source paper across
every interpretation `IsHomopolymerDeletionVariant` (both `l ≥ 4` and `l ≥ 5` run-length
thresholds, and both global and run-relative doubly-even indexing).

1. **Lemma 6 (`DNA_Constraint_code.tex:196-198`) — Stem length `≤ 2` under `f`**
   - **Claim**: For every `x ∈ S^n`, `f(x)` cannot have a secondary structure of stem length `> 2`.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2211_16096.lemma6_literal_refuted` and
     `Papers.arxiv_2211_16096.lemma6_refuted_all_variants` exhibit
     `x = φ(![7, 7, 7, 10]) = AAAAAAAAATCA ∈ S^4`, whose image under every variant `f` is
     `AAATAAATATCA`, containing the length-`3` nested stem `(2, 9), (3, 8), (4, 7)` (created by
     newly inserted `T`s pairing with surrounding `A`s). Moreover,
     `Papers.arxiv_2211_16096.lemma6_refuted_stem_four` exhibits `x ∈ S^{13}` whose
     `homopolymerDelete` image has stem length `4`.

2. **Theorem 2 (`DNA_Constraint_code.tex:199-201`) — Code parameters and constraints of `f(φ(C))`**
   - **Claim**: For any `(n, M, d)` code `C ⊆ ZMod 11^n`, `f(φ(C))` is a reverse-complement DNA code
     of length `3n`, size `M`, stem length `≤ 2`, and minimum distance
     `⌈3d/4⌉ ≤ d_H ≤ ⌈(3n + 3d)/4⌉`.
   - **Non-vacuity**: `Papers.arxiv_2211_16096.theorem2_standing_hypotheses_inhabited` shows the
     standing hypotheses (`2 ≤ n`, `C.Nontrivial`, `2 ≤ phiMinDist C ≤ n`) are jointly inhabited.
   - **Disproofs across all `IsHomopolymerDeletionVariant`**:
     - *Size collapse*: `Papers.arxiv_2211_16096.theorem2_refuted_card_collapse` (`n = 6`,
       `C = {0, ![0, 8, 9, 0, 0, 8]}`, `phiMinDist C = 3 ≤ 6`, `|C| = 2`, `|f(φ(C))| = 1 < 2`).
     - *Lower distance bound*: `Papers.arxiv_2211_16096.theorem2_refuted_lower_bound` (`n = 2`,
       `C = {0, ![8, 8]}`, `phiMinDist C = 2 ≤ 2`, `|f(φ(C))| = 2`, `d_H = 1 < 2 = ⌈3·2/4⌉`).
     - *Upper distance bound*: `Papers.arxiv_2211_16096.theorem2_refuted_upper_bound` (`n = 4`,
       `C = {0, ![2, 1, 4, 2]}`, `phiMinDist C = 4 ≤ 4`, `|f(φ(C))| = 2`, `d_H = 7 > 6 = ⌈24/4⌉`).
     - *Reverse-complement constraint*: `Papers.arxiv_2211_16096.theorem2_refuted_revComp` (`n = 4`,
       `C = {![7, 7, 7, 7], ![6, 5, 6, 3]}`, `phiMinDist C = 4 ≤ 4`, `d_H(f(φ(C))) = 7`, while
       `x = f(φ(![7,7,7,7])) = AAATAAATAAAT` satisfies `x ≠ x^{rc}` and `d_H(x, x^{rc}) = 6 < 7`).
     - *Stem length `≤ 2`*: fails on `x = φ(![7, 7, 7, 10])` as in Lemma 6.

3. **Theorem 3 (`DNA_Constraint_code.tex:219-220`) — Parameters of `f(φ(C_k))`**
   - **Claim**: `f(φ(C_k))` is a `(2^(2k - 1), 5^k, 3 · 4^(k - 2))` DNA code with `d_H^r = 2^(2k - 3)`.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2211_16096.theorem3_refuted` refutes every numeric parameter at
     `k = 2`: block length is `3 · 4^1 = 12 ≠ 8 = 2^3`, cardinality is `11^2 = 121 ≠ 25 = 5^2` and
     `revMinDist = 1 ≠ 2 = 2^1` across all four `IsHomopolymerDeletionVariant`, and under
     `homopolymerDelete`, `d_H = 2 ≠ 3` (witnessed by `0` and `![4, 1, 9, 0]`).

4. **Lemma 8 (`DNA_Constraint_code.tex:225-226`) — `r = 2` Hamming code `f(φ(H_2))`**
   - **Claim**: `f(φ(H_2))` has minimum Hamming distance `d_H^* = 3`.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2211_16096.lemma8_literal_refuted` and
     `Papers.arxiv_2211_16096.lemma8_refuted` prove
     `Set.hammingMinDist (f '' (φ '' H_2)) < 3` (in fact `≤ 2`) across all four
     `IsHomopolymerDeletionVariant` using the `H_2` codewords `0` and
     `![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 9, 1]`.

5. **Lemma 9 (`DNA_Constraint_code.tex:234-235`) and Section 5 RS Witness (`line 238`)**
   - **Claim**: For the `[10, 8, 3]_{11}` Reed–Solomon family, there is a `(30, 8, 3)` code (and in
     Section 5 / Table 1, rate `0.461258 = log_4(11^8) / 30` for `f(φ((10, 8, 3) RS))`), using
     `0020010001` as a codeword (and `0010060006` at line 238).
   - **Lean 4 counterexample and formalization**:
     - `Papers.arxiv_2211_16096.lemma9_witness_not_in_rsCode11` and
       `Papers.arxiv_2211_16096.discussion_witness_not_in_rsCode11` prove that neither
       `![0, 0, 2, 0, 0, 1, 0, 0, 0, 1]` nor `![0, 0, 1, 0, 0, 6, 0, 0, 0, 6]` belongs to
       `rsCode11 α a 3` for any primitive element `α` and offset `a` (their only nonzero root in
       `ZMod 11` is `10`).
     - `Papers.arxiv_2211_16096.lemma9_refuted_full_code` proves that for every primitive
       element `α : ZMod 11`, every offset `a : ℕ`, and all four `IsHomopolymerDeletionVariant`,
       the full mapped code `f(φ(rsCode11 α a 3))` has `Nat.card ≠ 8` (`≥ 11`, since the first
       three nucleotides never flip under `f` and scalar multiples of the first RS basis codeword
       yield `11` distinct initial triples; `φ(rsCode11 α a 3)` has size `11^8` prior to applying
       `f`, while `f` is non-injective on `φ(rsCode11 2 0 3)`) and `Set.hammingMinDist < 3`
       (specifically `≤ 2`, witnessed across all `40` cases of `(α, a mod 10)` by explicit codewords at distance `1` or
       `2` from `f(φ(0))`, e.g., `![0, 8, 0, 0, 5, 8, 0, 0, 0, 0]` for `α = 2, a = 0`). (As a
       literal curiosity, `Papers.arxiv_2211_16096.lemma9_exists_eight_word_subcode` proves that
       an `8`-word `(30, 8, ≥ 3)` subcode inside `homopolymerDelete '' (φ '' rsCode11 2 0 3)` does
       exist, from multiples `0..7` of `1_{10}`.)

6. **Section 5 Concatenation Remark (`DNA_Constraint_code.tex:239`)**
   - **Claim**: DNA sequences generated by `f` preserve the property of having homopolymer run
     length at most `4` under concatenation.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2211_16096.remark_concat_homopolymer_refuted` proves across all
     four `IsHomopolymerDeletionVariant` that `x = φ(0 : Fin 10 → ZMod 11) ∈ S^{10}` satisfies
     `¬ HasHomopolymerRun (f x) 5`, whereas `f x ++ f x` ends with `CC` and begins with `CCC`,
     forming the length-`5` run `CCCCC`.

## Source & Attribution

- **Title**: *Construction of Multiple Constrained DNA Codes*
- **Author(s)**: Siddhartha Siddhiprada Bhoi, Paramapalli Udaya, Abhay Kumar Singh
- **Copyright**: Copyright © 2022 Siddhartha Siddhiprada Bhoi, Paramapalli Udaya, Abhay Kumar Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.16096 (`arXiv:2211.16096v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

The following compiled results from `DNA_Constraint_code.tex` (`arXiv:2211.16096v1`) do not hold as stated under all standing assumptions and are formally refuted under standard Lean axioms (see [Formalization Notes](#formalization-notes) for counterexamples and local repairs):

- **Lemma 6** (`DNA_Constraint_code.tex:196-198`, `arXiv:2211.16096v1`): `f(x)` can acquire stems of length `3` and `4` — refuted by `Papers.arxiv_2211_16096.lemma6_literal_refuted`, `Papers.arxiv_2211_16096.lemma6_refuted_all_variants`, `Papers.arxiv_2211_16096.lemma6_refuted_homopolymerDelete`, and `Papers.arxiv_2211_16096.lemma6_refuted_stem_four`.
- **Theorem 2** (`DNA_Constraint_code.tex:199-201`, `arXiv:2211.16096v1`): cardinality preservation, lower/upper Hamming distance bounds, stem length `≤ 2`, and reverse-complement constraint all fail across all `IsHomopolymerDeletionVariant` — refuted by `Papers.arxiv_2211_16096.theorem2_refuted_card_collapse`, `Papers.arxiv_2211_16096.theorem2_refuted_lower_bound`, `Papers.arxiv_2211_16096.theorem2_refuted_upper_bound`, and `Papers.arxiv_2211_16096.theorem2_refuted_revComp`, with standing-hypothesis non-vacuity `Papers.arxiv_2211_16096.theorem2_standing_hypotheses_inhabited`.
- **Theorem 3** (`DNA_Constraint_code.tex:219-220`, `arXiv:2211.16096v1`): `f(φ(C_2))` has block length `12 ≠ 8`, cardinality `121 ≠ 25`, `revMinDist = 1 ≠ 2`, and under `homopolymerDelete` distance `2 ≠ 3` — refuted by `Papers.arxiv_2211_16096.theorem3_refuted`.
- **Lemma 8** (`DNA_Constraint_code.tex:225-226`, `arXiv:2211.16096v1`): for `r = 2`, `f(φ(H_2))` has minimum distance `≤ 2 < 3` across all `f` variants — refuted by `Papers.arxiv_2211_16096.lemma8_literal_refuted` and `Papers.arxiv_2211_16096.lemma8_refuted`.
- **Lemma 9** (`DNA_Constraint_code.tex:234-235`, `arXiv:2211.16096v1`): printed witness `0020010001 ∉ rsCode11 α a 3` (`Papers.arxiv_2211_16096.lemma9_witness_not_in_rsCode11`) and for every primitive `α : ZMod 11` and offset `a : ℕ`, the full mapped code `f(φ(rsCode11 α a 3))` has cardinality `≠ 8` (`≥ 11`) and distance `< 3` across all `f` variants — refuted by `Papers.arxiv_2211_16096.lemma9_refuted_full_code` (see `Papers.arxiv_2211_16096.lemma9_exists_eight_word_subcode` for an explicit `8`-word `(30, 8, ≥ 3)` subcode at `α = 2, a = 0`).
- **Section 5 Concatenation Remark** (`DNA_Constraint_code.tex:239`, `arXiv:2211.16096v1`): self-concatenation of `f(φ(0_{10}))` creates a homopolymer run of length `5` (`CCCCC`) — refuted across all `f` variants by `Papers.arxiv_2211_16096.remark_concat_homopolymer_refuted`.
- **Lemma 2 (Part 2) and Theorem 1 stem-length `≤ 1` bound** (`DNA_Constraint_code.tex:168-169`, `186-187`, `arXiv:2211.16096v1`): literal `≤ 1` stem bound fails — refuted by `Papers.arxiv_2211_16096.lemma2_stem_le_one_literal_refuted`, `Papers.arxiv_2211_16096.not_SCode_stem_le_one`, and `Papers.arxiv_2211_16096.theorem1_stem_le_one_refuted`, and amended to `≤ 2` (`Papers.arxiv_2211_16096.SCode_no_stem_gt_two`, `Papers.arxiv_2211_16096.phi_code_parameters`).
- **Theorem 5 literal `(30, 11 - δ, δ)` parameters** (`DNA_Constraint_code.tex:231-233`, `arXiv:2211.16096v1`): cardinality `11 - δ` and exact `δ = 9` distance fail — refuted by `Papers.arxiv_2211_16096.theorem5_card_refuted` and `Papers.arxiv_2211_16096.theorem5_dist_nine_refuted`, and amended (`Papers.arxiv_2211_16096.theorem5_repaired`, exact for `δ ∈ {2..6, 10}`).

Downstream results not formalized (depend on refuted Lemma 6, Theorem 2, Theorem 3, Lemma 8, and Lemma 9): the comparative `P₁`/`P₂`/`P₃` property summary rows in Table 1 (`DNA_Constraint_code.tex:247-308`) for `f(φ(H_5))`, `f(φ(H_2))`, `f(φ(H_2)) ∪ (f(φ(H_2)))^c`, `f(φ(C_2))`, and `f(φ((10, 8, 3) RS))` (alongside external literature comparison rows cited in Table 1).

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2211_16096.lean` | Root umbrella re-exporting all paper modules |
| `Papers/arxiv_2211_16096/Defs.lean` | Nucleotide alphabet, complements, NJ free energy, `S`, `φ`, `phiDist`, `homopolymerDelete`, `IsHomopolymerDeletionVariant` |
| `Papers/arxiv_2211_16096/SecondaryStructure.lean` | Lemma 1 (+ Fig. 1 `Capture.jpg`), Proposition 1 (+ sharpness), Lemma 2, Proposition 2, Theorem 1 (repaired), Lemmas 3–5 |
| `Papers/arxiv_2211_16096/HomopolymerMap.lean` | `f` run bound (`≤ 4`), Lemma 6, Theorem 2, and Concatenation Remark disproofs |
| `Papers/arxiv_2211_16096/FamilyAndHamming.lean` | Family 1 `C_k`, Griesmer check, Theorem 3 disproof, Hamming codes `H_r`, faithful Theorem 4, Lemma 8 disproof |
| `Papers/arxiv_2211_16096/ReedSolomonCodes.lean` | Cyclic `11`-ary RS codes (`bchCode` & `grsCode`), Theorem 5 disproofs/repair, Lemma 9 disproof & subcode, code-rate bounds |
| `README.md` | Overview and [Formalization Notes](#formalization-notes) (source discrepancies and formally disproved statements) |

## Verification Scope

All modules compile without `sorry` and pass `lake exe runLinter --no-build`, `lake exe module-system`,
`lake exe axioms --module` (`propext`, `Classical.choice`, `Quot.sound` only), and static hygiene
checks under Lean `v4.36.0` (Formal Papers).
