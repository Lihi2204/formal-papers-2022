# CNF Encodings of Parity (`lipics-mfcs-2022-47`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.MFCS.2022.47`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *CNF Encodings of Parity* by Gregory Emdin, Alexander S.
Kulikov, Ivan Mihajlin, and Nikita Slezkin (MFCS 2022, LIPIcs vol. 241, Article 47).

## Source & Attribution

- **Title**: *CNF Encodings of Parity*
- **Author(s)**: Gregory Emdin, Alexander S. Kulikov, Ivan Mihajlin, and Nikita Slezkin
- **Copyright**: Copyright © Gregory Emdin, Alexander S. Kulikov, Ivan Mihajlin, and Nikita Slezkin (retained under CC BY 4.0).
- **Source**: `lipics-mfcs-2022-47`; DOI: https://doi.org/10.4230/LIPIcs.MFCS.2022.47; LIPIcs MFCS 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source publication. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live in `namespace Papers.lipics_mfcs_2022_47` and are exported through
`Papers/lipics_mfcs_2022_47/Umbrella.lean`.

| Paper Result | Lean Declaration | Module |
|---|---|---|
| Section 2.3, Eq. (5) — CNF encoding | `Papers.lipics_mfcs_2022_47.IsCNFEncoding` | `Defs.lean` |
| Section 2.5 — `Σ₃`-formula & `Σ₃`-circuit | `Papers.lipics_mfcs_2022_47.SigmaThreeFormula`, `Papers.lipics_mfcs_2022_47.SigmaThreeCircuit` | `Defs.lean` |
| Lemma 2 — minimum CNF size of `PARₙ` (`2 ^ (n - 1)`) | `Papers.lipics_mfcs_2022_47.lemma2_parity_cnf_min_size` | `Defs.lean` |
| Section 2.3, Eq. (6) — 10-clause encoding of `PAR₄` | `Papers.lipics_mfcs_2022_47.par4Encoding`, `isCNFEncoding_par4Encoding` | `Defs.lean` |
| Section 1.1, Eq. (1) — block-partition CNF encoding of `PARₙ` | `Papers.lipics_mfcs_2022_47.parityBlockEncoding`, `isCNFEncoding_parityBlockEncoding` | `UpperBounds.lean` |
| Section 1.1 — size upper bound `m ≤ 4(s + 1) 2 ^ (n / (s + 1))` | `Papers.lipics_mfcs_2022_47.length_parityBlockEncoding_le` | `UpperBounds.lean` |
| Section 1.1 — width upper bound `k ≤ 3 + n / (s + 1)` | `Papers.lipics_mfcs_2022_47.width_parityBlockEncoding_le` | `UpperBounds.lean` |
| Section 1.1 — linear `3`-CNF encoding (`m ≤ 4n`, `s = n - 1`) | `Papers.lipics_mfcs_2022_47.exists_cnfEncoding_parity_linear` | `UpperBounds.lean` |
| Lemma 3 — CNF encoding to `Σ₃(2 ^ s, m · 2 ^ s)`-formula / `Σ₃(2 ^ s, m)`-circuit | `Papers.lipics_mfcs_2022_47.lemma3_formula`, `lemma3_circuit` | `DepthThree.lean` |
| Lemma 4 — `Σ₃(t, r)`-formula / circuit to CNF encoding (`⌈log₂ t⌉` aux vars) | `Papers.lipics_mfcs_2022_47.lemma4_formula`, `lemma4_circuit` | `DepthThree.lean` |
| Lemma 5 — weighted satisfiability coding lemma | `Papers.lipics_mfcs_2022_47.lemma5_coding_weight` | `LimitedNondeterminism.lean` |
| Lemma 6 — width satisfiability coding lemma | `Papers.lipics_mfcs_2022_47.lemma6_coding_width` | `LimitedNondeterminism.lean` |
| Theorem 1 (1) — size lower bound (limited non-determinism `s + 1 + 1 / n ≤ n ln 2`) | `Papers.lipics_mfcs_2022_47.theorem1_part1_limited` | `LimitedNondeterminism.lean` |
| Theorem 1 (1) — unconditional size lower bound `Ω(2 ^ (n / (s + 1)) / n)` | `Papers.lipics_mfcs_2022_47.theorem1_part1_unconditional` | `LimitedNondeterminism.lean` |
| Theorem 1 (1) — sharp `(s + 1)` bound for `s ≤ n` and `s + 1 ≤ n ^ 2` | `Papers.lipics_mfcs_2022_47.theorem1_part1_le_n`, `theorem1_part1_le_sq` | `LimitedNondeterminism.lean`, `LinearLowerBound.lean` |
| Theorem 1 (2) — width lower bound `k ≥ n / (s + 1)` | `Papers.lipics_mfcs_2022_47.theorem1_part2`, `theorem1_part2_nat` | `LimitedNondeterminism.lean` |
| Section 2.5 — depth-3 formula (`Ω(2 ^ √n / n)`) and circuit (`Ω(2 ^ √(n / 2) / n)`) bounds | `Papers.lipics_mfcs_2022_47.sigmaThreeFormula_parity_lower_bound`, `sigmaThreeCircuit_parity_lower_bound` | `LimitedNondeterminism.lean` |
| Theorem 1 (3) — unlimited non-determinism linear bound `m ≥ 3n - 9` | `Papers.lipics_mfcs_2022_47.theorem1_part3`, `theorem1_part3_int` | `LinearLowerBound.lean` |
| Theorem 1 — unified statement and joint non-vacuity witness | `Papers.lipics_mfcs_2022_47.theorem1`, `theorem1_nonvacuity` | `Umbrella.lean` |

## Upstream Reuse

The formalization directly leverages upstream `CslibFrontier` foundations:
- `Cslib.parity`, `Cslib.parityOn`, and parity-counting lemmas from `CslibFrontier.Foundations.Data.BitString.Parity`.
- `Cslib.Logic.PL.{Literal, Clause, CNF}`, `CNF.parityOnEq`, and `CNF.two_pow_le_length_of_eval_eq_parity` from `CslibFrontier.Logics.Propositional.{CNF, CNF.Parity, Parity}`.
- `CNF.card_filter_le_sum_inv_critWidth_mul_two_rpow_le` (Lemma 5), `CNF.card_isolatedInputs_mul_two_rpow_le` (Lemma 6), `CNF.card_filter_critical_prod_le`, `CNF.mul_two_rpow_div_le_two_pow_mul_sum_critWidth`, and `CNF.two_rpow_le_length_of_any_eval_eq_parity` from `CslibFrontier.Logics.Propositional.{CNF.Coding, Parity.DepthThree}`.
- `Cslib.Logic.PL.ClauseSet` and `CNF.toClauseSet` from `CslibFrontier.Logics.Propositional.ClauseSet.Basic`.

## Formalization Notes

During formalization, we observed and resolved two minor discrepancies in the printed text of the
source paper, together with one proof-step repair in Section 3.3:

1. **Theorem 1 (1) / Eq. (2) for unbounded `s`**: Theorem 1 (1) in Section 1.2 states
   `m ≥ Ω(((s + 1) / n) · 2 ^ (n / (s + 1)))` without an upper bound on `s`, whereas the Abstract
   and Section 2.5 state `m ≥ Ω(2 ^ (n / (s + 1)) / n)` (omitting the `(s + 1)` numerator factor),
   and the Section 3.1 proof notes the `s > n ln 2 - 1 - ε` case only yields
   `Ω(2 ^ (n / (s + 1)) / n)`. If `s` is allowed to grow arbitrarily large relative to `n`, one can
   extend `parityBlockEncoding n (n - 1)` by `t` extra auxiliary variables and four satisfiable
   non-tautological clauses in which every auxiliary variable appears both positively and
   negatively, keeping `m ≤ 4n + 4` while `((s + 1) / n) · 2 ^ (n / (s + 1)) → ∞`. We formalize
   this compiling counterexample in
   `Papers.lipics_mfcs_2022_47.theorem1_part1_unbounded_s_counterexample`, alongside:
   - the unconditional bound `(1 / (16 * n)) * 2 ^ (n / (s + 1)) ≤ m` for all `n ≥ 1` and all
     `s : ℕ` (`theorem1_part1_unconditional`),
   - the sharp `(s + 1)`-factor bound `((s + 1) / (16 * n)) * 2 ^ (n / (s + 1)) ≤ m` in the
     limited non-determinism regime `s + 1 + 1 / n ≤ n * ln 2` (`theorem1_part1_limited`) and for
     all `s ≤ n` (`theorem1_part1_le_n`), and
   - the sharp `(s + 1)`-factor bound `((s + 1) / (32 * n)) * 2 ^ (n / (s + 1)) ≤ m` for all
     `s + 1 ≤ n ^ 2` (`theorem1_part1_le_sq`), derived by combining Section 3.1 with Theorem 1 (3).
2. **Sign of the final two clauses in Section 2.3, Eq. (6)**: The illustrative 10-clause formula
   printed in Eq. (6) ends with `(¬x₄ ∨ y₂) ∧ (x₄ ∨ ¬y₂)`, which forces `y₂ = x₄` and therefore
   encodes `¬PAR₄` rather than `PAR₄` (witnessed on `x = (0, 0, 0, 0), y = (0, 0)`). We formalize
   the negative witness `Papers.lipics_mfcs_2022_47.not_isCNFEncoding_par4EncodingLiteralEq6` and
   the repaired encoding `Papers.lipics_mfcs_2022_47.par4Encoding` (with final two clauses
   `(x₄ ∨ y₂) ∧ (¬x₄ ∨ ¬y₂)`), proving `isCNFEncoding_par4Encoding`, `length_par4Encoding` (`10`),
   and `width_par4Encoding` (`≤ 3`).
3. **Section 3.3, Case 3(b)(i) subcase (`{lᵢ, lⱼ, ¬y₁, ¬y₂} ⊆ C₁`)**: The printed prose in Case
   3(b)(i) contains typographical slips (`¬lᵢ ∈ C₁` for `¬lᵢ ∈ C₃`, and `0` for `1` when
   `lᵢ = 1, lⱼ = 0`) and briefly applies the `y₁ ← 0, y₂ ← 0` restriction without checking the
   `lⱼ = 0` branch. In `LinearLowerBound.lean` we give a direct, case-complete proof splitting on
   whether `¬lᵢ ∈ C₃`: when `¬lᵢ ∈ C₃`, `lⱼ = 1` forces `y₁ = ¬lᵢ` (criticality of `C₁` on
   `lᵢ = 0`), and when `¬lᵢ ∉ C₃`, `C₃ = {lⱼ, y₁, y₂}` forces `y₁ = 1 ∨ y₂ = 1` whenever `lⱼ = 0`,
   which in turn forces `C₁` to be critical for `i` and hence `y₁ = ¬lⱼ` whenever `lᵢ = 1`. Both
   branches eliminate at least 3 clauses while removing 1 deterministic variable, completing the
   `3n - 9` induction unconditionally.
