module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Emdin, Alexander S. Kulikov, Ivan
   Mihajlin, Nikita Slezkin, "CNF Encodings of Parity", arXiv:2203.01082,
   https://arxiv.org/abs/2203.01082. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01082.Defs
public import Papers.arxiv_2203_01082.DepthThree
public import Papers.arxiv_2203_01082.CodingBounds
public import Papers.arxiv_2203_01082.LinearLowerBound
import Mathlib.Tactic.Linarith

/-!
# Main Theorem and Non-Vacuity Witnesses (`thm:main`)

Assembles Theorem 1 (`thm:main`, `parity_cnf_encodings.tex:142-158`) of `arXiv:2203.01082`
(*CNF Encodings of Parity*) from the three lower-bound components:

1. Equation (1) (`eq:sm`): size--non-determinism trade-off (`CodingBounds.lean`), provided in both
   its sharp repaired form for `s ≤ n` (`(1 / 8) * ((s + 1) / n) * 2 ^ (n / (s + 1)) ≤ m`) and
   its unconditional form valid for all `s : ℕ` (`(1 / 8) * (1 / n) * 2 ^ (n / (s + 1)) ≤ m`,
   matching the abstract and proof line 595).
2. Equation (2) (`eq:sw`): width lower bound `n / (s + 1) ≤ k` (`CodingBounds.lean`).
3. Equation (3) (`eq:m`): linear clause lower bound `3 * n - 9 ≤ m` (`LinearLowerBound.lean`).

Also supplies concrete non-degenerate joint non-vacuity witnesses for the main theorem and the
depth-3 circuit/formula transformations.

## Main results

* `Papers.arxiv_2203_01082.thm_main`: combined Theorem 1 (`thm:main`) for limited
  non-determinism `s ≤ n` with explicit constant `1 / 8`.
* `Papers.arxiv_2203_01082.thm_main_unconditional`: combined Theorem 1 valid for arbitrary
  `s : ℕ` using the unconditional `(1 / n) * 2 ^ (n / (s + 1))` trade-off.
* `Papers.arxiv_2203_01082.thm_main_asymptotic`: existential `Ω`-form of `thm:main`.
* `Papers.arxiv_2203_01082.thm_main_nonvacuity`: joint non-vacuity witness on `PAR_4` and for
  every `n ≥ 4`, `s ≤ n`.
-/

public section

namespace Papers.arxiv_2203_01082

open Cslib Cslib.Logic.PL

/-- **Theorem 1 (`thm:main`, `parity_cnf_encodings.tex:142-158`, sharp limited-nondeterminism
form)**: let `φ` be a CNF encoding of `PAR_n` (`n ≥ 1`) with `s ≤ n` auxiliary variables and
maximum clause width `k`. Then:
1. `(1 / 8) * ((s + 1) / n) * 2 ^ (n / (s + 1)) ≤ φ.length` (`eq:sm`, repaired for `s ≤ n`);
2. `n / (s + 1) ≤ k` (`eq:sw`);
3. `3 * n - 9 ≤ φ.length` (`eq:m`). -/
theorem thm_main {n s k : ℕ} (hn : 1 ≤ n) (hs : s ≤ n)
    {φ : CNF (Fin n ⊕ Fin s)} (hEnc : Encodes φ (parity n))
    (hk : ∀ c ∈ φ, c.length ≤ k) :
    (1 / 8 : ℝ) * (((s + 1 : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ))) ≤
        (φ.length : ℝ) ∧
      (n : ℝ) / (s + 1 : ℝ) ≤ (k : ℝ) ∧
      (3 : ℤ) * (n : ℤ) - 9 ≤ (φ.length : ℤ) :=
  ⟨parity_encoding_size_lower_of_le hn hs hEnc,
    parity_encoding_width_ge hEnc hk,
    parity_encoding_size_linear_lower_int hEnc⟩

/-- **Theorem 1 (`thm:main`, unconditional form for arbitrary `s : ℕ`)**: for any `n ≥ 1`, any
`s : ℕ`, and any `k`-CNF encoding `φ` of `PAR_n` with `s` auxiliary variables:
1. `(1 / 8) * (1 / n) * 2 ^ (n / (s + 1)) ≤ φ.length` (matching Abstract line 73 and line 595);
2. `n / (s + 1) ≤ k` (`eq:sw`);
3. `3 * n - 9 ≤ φ.length` (`eq:m`). -/
theorem thm_main_unconditional {n s k : ℕ} (hn : 1 ≤ n)
    {φ : CNF (Fin n ⊕ Fin s)} (hEnc : Encodes φ (parity n))
    (hk : ∀ c ∈ φ, c.length ≤ k) :
    (1 / 8 : ℝ) * ((1 / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ))) ≤ (φ.length : ℝ) ∧
      (n : ℝ) / (s + 1 : ℝ) ≤ (k : ℝ) ∧
      (3 : ℤ) * (n : ℤ) - 9 ≤ (φ.length : ℤ) :=
  ⟨parity_encoding_size_lower_unconditional hn hEnc,
    parity_encoding_width_ge hEnc hk,
    parity_encoding_size_linear_lower_int hEnc⟩

/-- Existential `Ω`-notation formulation of Theorem 1 (`thm:main`,
`parity_cnf_encodings.tex:142-158`): there is a universal constant `c > 0` (namely `c = 1 / 8`)
giving both the `s ≤ n` bound with `(s + 1) / n` and the unconditional bound with `1 / n`,
together with `k ≥ n / (s + 1)` and `m ≥ 3 n - 9`. -/
theorem thm_main_asymptotic :
    ∃ c : ℝ, 0 < c ∧
      (∀ {n s k : ℕ}, 1 ≤ n → s ≤ n → ∀ {φ : CNF (Fin n ⊕ Fin s)},
        Encodes φ (parity n) → (∀ cl ∈ φ, cl.length ≤ k) →
        c * (((s + 1 : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ))) ≤ (φ.length : ℝ) ∧
          (n : ℝ) / (s + 1 : ℝ) ≤ (k : ℝ) ∧
          (3 : ℤ) * (n : ℤ) - 9 ≤ (φ.length : ℤ)) ∧
      (∀ {n s : ℕ}, 1 ≤ n → ∀ {φ : CNF (Fin n ⊕ Fin s)},
        Encodes φ (parity n) →
        c * ((1 / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ))) ≤ (φ.length : ℝ)) := by
  refine ⟨1 / 8, by norm_num, ?_, ?_⟩
  · intro _ _ _ hn hs _ hEnc hk
    exact thm_main hn hs hEnc hk
  · intro _ _ hn _ hEnc
    exact parity_encoding_size_lower_unconditional hn hEnc

/-- Concrete non-degenerate joint non-vacuity witness for `thm_main` on `PAR_4` (`n = 4, s = 2,
k = 3`, `m = 10` via `toyEncodingPar4`) and for arbitrary `n ≥ 4`, `s ≤ n` via the block-partition
encoding (`eq:blocks`). -/
theorem thm_main_nonvacuity :
    (∃ φ : CNF (Fin 4 ⊕ Fin 2),
      Encodes φ (parity 4) ∧ (∀ c ∈ φ, c.length ≤ 3) ∧ φ.length = 10) ∧
    (∀ (n s : ℕ), 4 ≤ n → s ≤ n →
      ∃ (k : ℕ) (φ : CNF (Fin n ⊕ Fin s)),
        Encodes φ (parity n) ∧ (∀ c ∈ φ, c.length ≤ k) ∧ 3 ≤ φ.length) := by
  refine ⟨⟨toyEncodingPar4, toyEncodingPar4_encodes, toyEncodingPar4_width,
    toyEncodingPar4_length⟩, fun n s hn4 _ => ?_⟩
  obtain ⟨φ, hEnc, -, -, hwidth, -⟩ := exists_parity_cnf_encoding_blocks (by omega : 1 ≤ n) s
  have hlin := parity_encoding_size_linear_lower hEnc
  exact ⟨2 + (n + s) / (s + 1), φ, hEnc, hwidth, by omega⟩

end Papers.arxiv_2203_01082
