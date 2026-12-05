module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Emdin, Alexander S. Kulikov,
   Ivan Mihajlin, and Nikita Slezkin, "CNF Encodings of Parity", lipics-mfcs-2022-47, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.47. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_47.Defs
public import Papers.lipics_mfcs_2022_47.UpperBounds
public import Papers.lipics_mfcs_2022_47.DepthThree
public import Papers.lipics_mfcs_2022_47.LimitedNondeterminism
public import Papers.lipics_mfcs_2022_47.LinearLowerBound

/-!
# CNF Encodings of Parity (`lipics-mfcs-2022-47`)

Complete Lean 4 formalization of *CNF Encodings of Parity* (LIPIcs MFCS 2022,
`doi:10.4230/LIPIcs.MFCS.2022.47`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Module layout

* `Papers.lipics_mfcs_2022_47.Defs`: CNF encodings with non-deterministic variables,
  auxiliary-variable projection and restriction, depth-3 `Σ₃`-formulas and `Σ₃`-circuits,
  Lemma 2 (`lemma2_parity_cnf_min_size`), and the 10-clause `PAR₄` example (`par4Encoding`).
* `Papers.lipics_mfcs_2022_47.UpperBounds`: Section 1.1 Equation (1) block-partition CNF
  encodings (`parityBlockEncoding`), establishing size `≤ 4(s + 1) 2 ^ (n / (s + 1))` and width
  `≤ 3 + n / (s + 1)` (including the linear-size `3`-CNF encoding of size `≤ 4n` with `s = n - 1`).
* `Papers.lipics_mfcs_2022_47.DepthThree`: Section 2.5 Lemmas 3 and 4 converting between CNF
  encodings and `Σ₃`-formulas / `Σ₃`-circuits.
* `Papers.lipics_mfcs_2022_47.LimitedNondeterminism`: Lemmas 5 and 6 (satisfiability coding
  lemmas), Theorem 1 (1) (size lower bound with limited non-determinism, unconditional
  `Ω(2 ^ (n / (s + 1)) / n)` bound, sharp `s ≤ n` bound, and Formalization Note counterexample for
  unbounded `s`), Theorem 1 (2) (`k ≥ n / (s + 1)`), and Section 2.5 depth-3 `Σ₃`-formula and
  `Σ₃`-circuit lower bounds for `PARₙ`.
* `Papers.lipics_mfcs_2022_47.LinearLowerBound`: Section 3.3 Theorem 1 (3) (`3n - 9 ≤ m` for
  unlimited non-determinism) and the `s + 1 ≤ n ^ 2` variant of Theorem 1 (1).

## Main results

* `Papers.lipics_mfcs_2022_47.theorem1`: Unified statement of Theorem 1 (parts 1, 2, and 3).
* `Papers.lipics_mfcs_2022_47.theorem1_nonvacuity`: Joint non-vacuity witness showing that
  every regime of Theorem 1 is inhabited by genuine CNF encodings (`par4Encoding` and
  `parityBlockEncoding`).
-/

public section

namespace Papers.lipics_mfcs_2022_47

open Cslib Cslib.Logic.PL

/-- **Theorem 1** (Section 1.2, unified statement): For any `n ≥ 1`, any `s : ℕ`, any `k : ℕ`,
and any `k`-CNF encoding `F` of `PARₙ` with `s` non-deterministic variables and `m = F.length`
clauses:
1. **(Size with limited non-determinism)**: unconditionally,
   `(1 / (16 * n)) * 2 ^ (n / (s + 1)) ≤ m`; moreover, whenever `s + 1 ≤ n ^ 2`,
   `((s + 1) / (32 * n)) * 2 ^ (n / (s + 1)) ≤ m` (and with constant `1 / 16` for `s ≤ n`).
2. **(Width)**: `n / (s + 1) ≤ k` (equivalently `n ≤ k * (s + 1)`).
3. **(Size with unlimited non-determinism)**: `3 * n - 9 ≤ m` (equivalently `3 * n ≤ m + 9`). -/
theorem theorem1 {n s k : ℕ} (hn : 1 ≤ n) {F : CNF (Fin n ⊕ Fin s)}
    (hF : IsCNFEncoding (parity n) F) (hk : ∀ c ∈ F, c.length ≤ k) :
    ((1 / (16 * (n : ℝ))) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤ (F.length : ℝ)) ∧
    (s + 1 ≤ n ^ 2 →
      (((s + 1 : ℕ) : ℝ) / (32 * (n : ℝ))) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤
        (F.length : ℝ)) ∧
    ((n : ℝ) / ((s + 1 : ℕ) : ℝ) ≤ (k : ℝ)) ∧
    (3 * n ≤ F.length + 9) :=
  ⟨theorem1_part1_unconditional hn hF,
    fun hs_sq ↦ theorem1_part1_le_sq hn hs_sq hF,
    theorem1_part2 hF hk,
    theorem1_part3 hF⟩

/-- Joint non-vacuity witness for the main theorems: the explicit 10-clause encoding `par4Encoding`
of `PAR₄` (`n = 4, s = 2, k = 3`) satisfies all hypotheses of `theorem1`, and `parityBlockEncoding`
inhabits every `(n, s)` with `n ≥ 1`. -/
theorem theorem1_nonvacuity :
    (IsCNFEncoding (parity 4) par4Encoding ∧
      par4Encoding.length = 10 ∧
      (∀ c ∈ par4Encoding, c.length ≤ 3) ∧
      3 * 4 ≤ par4Encoding.length + 9) ∧
    (∀ n s : ℕ, 1 ≤ n →
      IsCNFEncoding (parity n) (parityBlockEncoding n s) ∧
      3 * n ≤ (parityBlockEncoding n s).length + 9) := by
  refine ⟨⟨isCNFEncoding_par4Encoding, length_par4Encoding, width_par4Encoding,
      theorem1_part3 isCNFEncoding_par4Encoding⟩,
    fun n s _ ↦ ⟨isCNFEncoding_parityBlockEncoding n s,
      theorem1_part3 (isCNFEncoding_parityBlockEncoding n s)⟩⟩

end Papers.lipics_mfcs_2022_47

end
