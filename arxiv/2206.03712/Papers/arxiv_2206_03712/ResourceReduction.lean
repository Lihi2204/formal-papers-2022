module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shin Nishio, Nicolò Lo Piparo, Michael
   Hanks, William John Munro, Kae Nemoto, "Resource Reduction in Multiplexed High-Dimensional
   Quantum Reed-Solomon Codes", arXiv:2206.03712 (v1), https://arxiv.org/abs/2206.03712, DOI:
   https://doi.org/10.1103/PhysRevA.107.032620. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03712.QuantumReedSolomonCode
public import Papers.arxiv_2206_03712.ModuloAdderCounts
public import Papers.arxiv_2206_03712.QuantumMultiplexing

/-!
# Sections 2–4: Circuit-Linked CX Gate-Count Reduction, Octave Crossings, and Ralph Comparison

Formalizes the circuit-linked CX gate-count formulas (Section 2 & Table I), the strict single-`SUM`
and full-encoder CX gate-reduction theorems across all odd primes `d ≥ 3` (Section 4 & Figure 5),
the `d = 139` numerical discrepancy witness, the power-of-two octave-crossing non-monotonicity
theorems, and both comparison models against Ralph et al. — the check-if-only substitution model
(`nSumRalph`, `nTotRalph`) and the full Figure 5 two-qubit gate-count model (`rcaRalphCount`,
`nSumRalphFull`, `nTotRalphFull`) together with its small-dimension reversal (`2 ≤ d ≤ 8`, primes
`d ∈ {2, 3, 5, 7}`) and strict multiplexing dominance for all `d ≥ 9` (`k ≥ 4`, primes `d ≥ 11`) —
from Nishio, Lo Piparo, Hanks, Munro, and Nemoto, *Resource Reduction in Multiplexed
High-Dimensional Quantum Reed-Solomon Codes* (`arXiv:2206.03712v1`, Phys. Rev. A 107, 032620).

## Main declarations

* Circuit-linked gate counts (`Papers.arxiv_2206_03712`): `rcaCXCount`,
  `rcaCXCount_eq_decomposedCX`, `rcaCXCount_eq_modRCACircuit`, `ck1XCount`,
  `ck1XCount_eq_modCheckIfCircuit`, `ckXCountCircuit`, `ckXCountCircuit_eq_modCheckIfCircuit`,
  `ckXCountTable`, `conversionCXCountCircuit`, `conversionCXCountCircuit_eq_modConversionCircuit`,
  `conversionCXCountTable`, `conversionCXCountTable_eq`, `generalMcxCX`, `checkIfCXGeneral`,
  `checkIfCXGeneral_eq_modCheckIfCircuit`, `checkIfCXGeneralTable`, `checkIfCXMultiplexed`,
  `checkIfCXMultiplexed_eq_circuits`, `checkIfCXMultiplexedTable`, `nSumGeneral`,
  `nSumGeneral_eq_circuits`, `nSumMultiplexed`, `nSumMultiplexed_eq_circuits`, `nSumGeneralTable`,
  `nSumMultiplexedTable`, `qrsEncoderSumCount_pos`, `nTotGeneral`, `nTotMultiplexed`,
  `checkIfRalph`, `checkIfRalphTable`, `nSumRalph`, `nTotRalph`, `rcaRalphCount`,
  `rcaRalphCount_eq_modRCACircuit`, `nSumRalphFull`, `nSumRalphFull_eq_circuits`, `nTotRalphFull`.
* Gate reduction across all `d ≥ 3` (`Papers.arxiv_2206_03712`):
  `nSumGeneral_eq_nSumMultiplexed_of_le`, `nSumGeneral_eq_nSumMultiplexed_of_gt`,
  `nSumGeneral_sub_nSumMultiplexed`, `checkIfCXMultiplexed_lt_checkIfCXGeneral`,
  `nSumMultiplexed_lt_nSumGeneral`, `nTotMultiplexed_lt_nTotGeneral`,
  `nSumMultiplexedTable_lt_nSumGeneralTable`, `checkIfCXMultiplexed_eq_of_le`,
  `checkIfCXMultiplexed_eq_of_gt`, `checkIfCXMultiplexed_eq`.
* Octave crossings, `d = 139` erratum, & comparison with Ralph et al. (`Papers.arxiv_2206_03712`):
  `ck1XCount_31_gt_37`, `checkIfCXMultiplexed_67_lt_61`, `nSumMultiplexed_67_lt_61`,
  `checkIfCXMultiplexed_131_lt_127`, `nSumMultiplexed_131_lt_127`,
  `checkIfCXMultiplexed_crossing_drop`, `checkIfCXMultiplexed_prime_crossing_drop`,
  `nSumRatio_crossing_jumps`, `erratum_sec4_crossing_131_137`, `erratum_sec4_d139_counts`,
  `checkIfCXMultiplexed_lt_checkIfRalph_of_three_le_or_eq_three`,
  `checkIfCXMultiplexed_lt_checkIfRalph`, `nSumMultiplexed_lt_nSumRalph`,
  `nTotMultiplexed_lt_nTotRalph`, `nSumMultiplexed_lt_nSumRalph_primes`,
  `erratum_sec4_ralph_small_primes`, `nSumRalphFull_lt_nSumMultiplexed_of_le_eight`,
  `nSumMultiplexed_lt_nSumRalphFull_of_four_le`, `nSumMultiplexed_lt_nSumRalphFull`,
  `nTotMultiplexed_lt_nTotRalphFull`, `nSumMultiplexed_lt_nSumRalphFull_iff`,
  `nSumMultiplexed_lt_nSumRalphFull_prime_iff`, `nSumMultiplexed_lt_nSumRalphFull_primes`.

## Source correspondence

* Section 2 & Table I: `rcaCXCount`, `ck1XCount`, `ckXCountCircuit`,
  `ckXCountTable`, `conversionCXCountCircuit`, `conversionCXCountTable`, `generalMcxCX`,
  `checkIfCXGeneral`, `checkIfCXMultiplexed`, and their circuit-bridge theorems.
* Section 4 & Figure 5: `nSumGeneral`, `nSumMultiplexed`, `nTotGeneral`,
  `nTotMultiplexed`, `checkIfRalph`, `nSumRalph`, `nTotRalph`, `rcaRalphCount`, `nSumRalphFull`,
  `nTotRalphFull`, `nSumMultiplexed_lt_nSumGeneral`, `nTotMultiplexed_lt_nTotGeneral`,
  `nSumMultiplexed_67_lt_61`, `nSumMultiplexed_131_lt_127`, `checkIfCXMultiplexed_crossing_drop`,
  `nSumRatio_crossing_jumps`, `nSumMultiplexed_lt_nSumRalph`, `nTotMultiplexed_lt_nTotRalph`,
  `erratum_sec4_ralph_small_primes`, `nSumMultiplexed_lt_nSumRalphFull`,
  `nTotMultiplexed_lt_nTotRalphFull`, `nSumMultiplexed_lt_nSumRalphFull_prime_iff`.

## Formalization Notes

1. **Power-of-two crossing primes (`d = 131` vs `d = 137`, Section 4, line 191)**: Both `131` and
   `137` lie in `k = 8` (`2 ^ 7 < d ≤ 2 ^ 8`), so `nSumMultiplexed 131 8 < nSumMultiplexed 137 8`;
   the crossing drop across `2 ^ 7 = 128` occurs between `d = 127` (`k = 7`) and `d = 131` (`k = 8`)
   (`erratum_sec4_crossing_131_137`, `nSumMultiplexed_131_lt_127`).
2. **Numerical `N_SUM` values at `d = 139` (`k = 8`, Section 4, line 191)**: Section 4 reports
   `21182` `CX` gates (general decomposition) and `1049` `CX` gates (multiplexed) at `d = 139`,
   whereas exact evaluation gives `nSumGeneral 139 8 = 21206` and `nSumMultiplexed 139 8 = 1073`
   under the circuit construction (`nSumGeneralTable 139 8 = 21227` and
   `nSumMultiplexedTable 139 8 = 1094` under Table I), differing by `24`
   (`erratum_sec4_d139_counts`).
3. **Small-dimension Ralph et al. crossover (`d ≤ 7`, Section 4, line 193 & Figure 5)**: Applying
   Ralph et al.'s `2m - 1` rule only to the check-if `C_k X` / `C_{k+1} X` gates (`nSumRalph`,
   retaining `rcaCXCount k = 20 * k - 13` in Stage 1) gives `nSumMultiplexed d k < nSumRalph d k`
   for all odd primes `d ≥ 3`. However, Figures 5(a)–(c) apply `2m - 1` to all multi-controlled `X`
   gates including the `3k - 2` Stage 1 Toffoli (`C_2 X`) gates (`rcaRalphCount k = 11 * k - 7`,
   `nSumRalphFull`), under which `nSumRalphFull d k < nSumMultiplexed d k` holds for all
   `2 ≤ d ≤ 8` — in particular at `d = 2` (`4 < 7`), `d = 3` (`21 < 31`), `d = 5` (`50 < 59`), and
   `d = 7` (`77 < 89`), with `nTotRalphFull d k < nTotMultiplexed d k` as well
   (`erratum_sec4_ralph_small_primes`, `nSumRalphFull_lt_nSumMultiplexed_of_le_eight`) — before
   quantum multiplexing strictly dominates for all `d ≥ 9` (`k ≥ 4`), covering every prime `d ≥ 11`
   (`nSumMultiplexed_lt_nSumRalphFull`, `nTotMultiplexed_lt_nTotRalphFull`,
   `nSumMultiplexed_lt_nSumRalphFull_prime_iff`).
-/

namespace Papers.arxiv_2206_03712

open scoped BigOperators

/-! ### Section 1: Circuit-Linked Single-SUM and Full-Encoder CX Gate-Count Formulas -/

public section GateCountDefs

/-- Decomposed `CX` gate count `20 * k - 13` of the `k`-bit ripple-carry adder (`k ≥ 1`). -/
def rcaCXCount (k : ℕ) : ℕ := 20 * k - 13
/-- Defining equation for `rcaCXCount`. -/
theorem rcaCXCount_def (k : ℕ) : rcaCXCount k = 20 * k - 13 := by rfl

/-- `rcaCXCount k` equals `6 * #CCX + #CX` of `QuantumInformation.rcaCircuit k` (`k ≥ 1`). -/
theorem rcaCXCount_eq_decomposedCX (k : ℕ) (hk : 1 ≤ k) : rcaCXCount k =
    6 * QuantumInformation.countToffoli (QuantumInformation.rcaCircuit k) +
      QuantumInformation.countCX (QuantumInformation.rcaCircuit k) := by
  rw [rcaCXCount_def, QuantumInformation.rcaCircuit_decomposedCX k hk]

/-- Circuit bridge: `rcaCXCount k` equals `6 * #CCX + #CX` of Stage 1 (`modRCACircuit d k`). -/
theorem rcaCXCount_eq_modRCACircuit (d k : ℕ) (hk : 1 ≤ k) : rcaCXCount k =
    6 * QuantumInformation.countToffoli (modRCACircuit d k) +
      QuantumInformation.countCX (modRCACircuit d k) := by
  rw [rcaCXCount_def, modRCACircuit_countToffoli d k hk, modRCACircuit_countCX d k hk]; omega

/-- Number of `C_{k+1}X` gates in the modulo check-if block. -/
def ck1XCount (d k : ℕ) : ℕ := if 2 * (d - 1) ≤ 2 ^ k then 0 else 2 * d - 2 ^ k - 1
/-- Defining equation for `ck1XCount`. -/
theorem ck1XCount_def (d k : ℕ) :
    ck1XCount d k = if 2 * (d - 1) ≤ 2 ^ k then 0 else 2 * d - 2 ^ k - 1 := by rfl

/-- Circuit bridge: `ck1XCount d k` equals `countControlledX (k + 1) (modCheckIfCircuit d k)`. -/
theorem ck1XCount_eq_modCheckIfCircuit (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d)
    (hd2 : d ≤ 2 ^ k) : ck1XCount d k = countControlledX (k + 1) (modCheckIfCircuit d k) :=
  (modCheckIfCircuit_ck1xCount d k hk hd1 hd2).symm

/-- Number of `C_k X` gates in the circuit check-if block. -/
def ckXCountCircuit (d k : ℕ) : ℕ := if 2 * (d - 1) ≤ 2 ^ k then d - 2 else 2 ^ k - d
/-- Defining equation for `ckXCountCircuit`. -/
theorem ckXCountCircuit_def (d k : ℕ) :
    ckXCountCircuit d k = if 2 * (d - 1) ≤ 2 ^ k then d - 2 else 2 ^ k - d := by rfl

/-- Circuit bridge: `ckXCountCircuit d k` equals `countControlledX k (modCheckIfCircuit d k)`. -/
theorem ckXCountCircuit_eq_modCheckIfCircuit (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d)
    (hd2 : d ≤ 2 ^ k) : ckXCountCircuit d k = countControlledX k (modCheckIfCircuit d k) :=
  (modCheckIfCircuit_ckxCount d k hk hd1 hd2).symm

/-- Number of `C_k X` gates in Table I. -/
def ckXCountTable (d k : ℕ) : ℕ := if 2 * (d - 1) ≤ 2 ^ k then d - 1 else 2 ^ k - d
/-- Defining equation for `ckXCountTable`. -/
theorem ckXCountTable_def (d k : ℕ) :
    ckXCountTable d k = if 2 * (d - 1) ≤ 2 ^ k then d - 1 else 2 ^ k - d := by rfl

/-- Total number of check-if gates (`C_{k+1}X` plus `C_k X`) in the circuit (`d ≤ 2 ^ k`). -/
theorem ck1XCount_add_ckXCountCircuit {d k : ℕ} (hd : d ≤ 2 ^ k) :
    ck1XCount d k + ckXCountCircuit d k = checkIfQubitCount d k := by
  rw [ck1XCount_def, ckXCountCircuit_def, checkIfQubitCount_def]; split_ifs with h
  · omega
  · have : 1 ≤ d := by by_contra h0; exfalso; apply h; omega
    omega

/-- Total number of check-if gates in Table I equals `d - 1` whenever `1 ≤ d ≤ 2 ^ k`. -/
theorem ck1XCount_add_ckXCountTable {d k : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ k) :
    ck1XCount d k + ckXCountTable d k = d - 1 := by
  rw [ck1XCount_def, ckXCountTable_def]; split_ifs <;> omega

/-- Number of `CX` gates in the modular conversion step of the `k`-qubit circuit. -/
def conversionCXCountCircuit (d k : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc d (2 * (d - 1)), InformationTheory.bitHammingDist k (i % 2 ^ k) (i % d)
/-- Defining equation for `conversionCXCountCircuit`. -/
theorem conversionCXCountCircuit_def (d k : ℕ) : conversionCXCountCircuit d k =
    ∑ i ∈ Finset.Icc d (2 * (d - 1)), InformationTheory.bitHammingDist k (i % 2 ^ k) (i % d) :=
  by rfl

/-- Circuit bridge: `conversionCXCountCircuit d k` equals `#CX` of `modConversionCircuit d k`. -/
theorem conversionCXCountCircuit_eq_modConversionCircuit (d k : ℕ) (hk : 1 ≤ k)
    (hd1 : 2 ^ (k - 1) < d) :
    conversionCXCountCircuit d k = QuantumInformation.countCX (modConversionCircuit d k) :=
  (modConversionCircuit_countCX d k hk hd1).symm

/-- Number of `CX` gates in the modular conversion step as written in Table I. -/
def conversionCXCountTable (d : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc d (2 * (d - 1)), Nat.bitHammingDist i (i % d)
/-- Defining equation for `conversionCXCountTable`. -/
theorem conversionCXCountTable_def (d : ℕ) : conversionCXCountTable d =
    ∑ i ∈ Finset.Icc d (2 * (d - 1)), Nat.bitHammingDist i (i % d) := by rfl

/-- Exact bridge between Table I's conversion `CX` sum and `conversionCXCountCircuit`. -/
theorem conversionCXCountTable_eq {d k : ℕ} (hd1 : 2 ^ (k - 1) < d) (hd2 : d ≤ 2 ^ k) :
    conversionCXCountTable d = conversionCXCountCircuit d k + (2 * d - 2 ^ k - 1) := by
  rw [conversionCXCountTable_def, conversionCXCountCircuit_def]
  exact sum_bitHammingDist_Icc_eq hd1 hd2

/-- Decomposed `CX` cost of an `m`-controlled `X` gate (`C_m X`) under the standard Barenco et al.
decomposition: `0` at `m = 0`, `1` (`CX`) at `m = 1`, `6` (one Toffoli `C_2 X` gate) at `m = 2`,
and `4 * (m - 2) * 6 = 24 * (m - 2)` `CX` gates for `m ≥ 3` (`main.tex`, Section 2, line 138). -/
def generalMcxCX (m : ℕ) : ℕ :=
  if m = 0 then 0 else if m = 1 then 1 else if m = 2 then 6 else 24 * (m - 2)

/-- Defining equation for `generalMcxCX`. -/
theorem generalMcxCX_def (m : ℕ) : generalMcxCX m =
    if m = 0 then 0 else if m = 1 then 1 else if m = 2 then 6 else 24 * (m - 2) := by rfl

/-- At `m = 2`, a `C_2 X` (Toffoli) gate decomposes into `6` `CX` gates. -/
@[simp] theorem generalMcxCX_two : generalMcxCX 2 = 6 := by rfl

/-- For `m ≥ 3`, Barenco et al. decompose `C_m X` into `4 * (m - 2)` Toffolis = `24 * (m - 2)` `CX`
gates. -/
theorem generalMcxCX_of_three_le {m : ℕ} (hm : 3 ≤ m) : generalMcxCX m = 24 * (m - 2) := by
  rw [generalMcxCX_def]
  simp [show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega]

/-- Decomposed `CX` count of the check-if block under the Barenco general decomposition. -/
def checkIfCXGeneral (d k : ℕ) : ℕ :=
  generalMcxCX (k + 1) * ck1XCount d k + generalMcxCX k * ckXCountCircuit d k
/-- Defining equation for `checkIfCXGeneral`. -/
theorem checkIfCXGeneral_def (d k : ℕ) : checkIfCXGeneral d k =
    generalMcxCX (k + 1) * ck1XCount d k + generalMcxCX k * ckXCountCircuit d k := by rfl

/-- For `k ≥ 3`, `checkIfCXGeneral d k = 24 * (k - 1) * ck1XCount d k +
24 * (k - 2) * ckXCountCircuit d k`. -/
theorem checkIfCXGeneral_of_three_le {d k : ℕ} (hk : 3 ≤ k) : checkIfCXGeneral d k =
    24 * (k - 1) * ck1XCount d k + 24 * (k - 2) * ckXCountCircuit d k := by
  rw [checkIfCXGeneral_def, generalMcxCX_of_three_le (by omega), generalMcxCX_of_three_le hk,
    show k + 1 - 2 = k - 1 by omega]

/-- Circuit bridge: `checkIfCXGeneral d k` equals the Barenco-weighted check-if gate count of
`modCheckIfCircuit d k`. -/
theorem checkIfCXGeneral_eq_modCheckIfCircuit (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d)
    (hd2 : d ≤ 2 ^ k) : checkIfCXGeneral d k =
    generalMcxCX (k + 1) * countControlledX (k + 1) (modCheckIfCircuit d k) +
      generalMcxCX k * countControlledX k (modCheckIfCircuit d k) := by
  rw [checkIfCXGeneral_def, ck1XCount_eq_modCheckIfCircuit d k hk hd1 hd2,
    ckXCountCircuit_eq_modCheckIfCircuit d k hk hd1 hd2]

/-- Table I counterpart of `checkIfCXGeneral`. -/
def checkIfCXGeneralTable (d k : ℕ) : ℕ :=
  generalMcxCX (k + 1) * ck1XCount d k + generalMcxCX k * ckXCountTable d k
/-- Defining equation for `checkIfCXGeneralTable`. -/
theorem checkIfCXGeneralTable_def (d k : ℕ) : checkIfCXGeneralTable d k =
    generalMcxCX (k + 1) * ck1XCount d k + generalMcxCX k * ckXCountTable d k := by rfl

/-- Decomposed `CX` count of the check-if block under quantum multiplexing. -/
def checkIfCXMultiplexed (d k : ℕ) : ℕ := 6 * ck1XCount d k + ckXCountCircuit d k
/-- Defining equation for `checkIfCXMultiplexed`. -/
theorem checkIfCXMultiplexed_def (d k : ℕ) :
    checkIfCXMultiplexed d k = 6 * ck1XCount d k + ckXCountCircuit d k := by rfl

/-- Circuit bridge: for `k ≥ 1`, `2 ^ (k - 1) < d ≤ 2 ^ k`, and any control pattern `pat`,
`checkIfCXMultiplexed d k` equals the check-if gate counts of `modCheckIfCircuit d k` weighted by
the decomposed `CX` costs of `multiplexedCk1XCircuit k pat` and
`multiplexedPatternCkXCircuit k pat`. -/
theorem checkIfCXMultiplexed_eq_circuits (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d)
    (hd2 : d ≤ 2 ^ k) (pat : Fin k → Bool) :
    checkIfCXMultiplexed d k =
      muxTotalDecomposedCX (multiplexedCk1XCircuit k pat) *
          countControlledX (k + 1) (modCheckIfCircuit d k) +
        muxTotalDecomposedCX (multiplexedPatternCkXCircuit k pat) *
          countControlledX k (modCheckIfCircuit d k) := by
  obtain ⟨hCX, hTof, _⟩ := multiplexedPatternCkXCircuit_counts k hk pat
  have hpat : muxTotalDecomposedCX (multiplexedPatternCkXCircuit k pat) = 1 := by
    change 6 * muxCountToffoli (multiplexedPatternCkXCircuit k pat) +
      muxCountCX (multiplexedPatternCkXCircuit k pat) = 1; rw [hTof, hCX]
  rw [checkIfCXMultiplexed_def, (multiplexedCk1X_counts k hk pat).2.2.2, hpat, one_mul,
    ck1XCount_eq_modCheckIfCircuit d k hk hd1 hd2,
    ckXCountCircuit_eq_modCheckIfCircuit d k hk hd1 hd2]

/-- Table I counterpart of `checkIfCXMultiplexed`. -/
def checkIfCXMultiplexedTable (d k : ℕ) : ℕ := 6 * ck1XCount d k + ckXCountTable d k
/-- Defining equation for `checkIfCXMultiplexedTable`. -/
theorem checkIfCXMultiplexedTable_def (d k : ℕ) :
    checkIfCXMultiplexedTable d k = 6 * ck1XCount d k + ckXCountTable d k := by rfl

/-- Single-SUM `CX` gate count `N_SUM` under the general decomposition. -/
def nSumGeneral (d k : ℕ) : ℕ := rcaCXCount k + checkIfCXGeneral d k + conversionCXCountCircuit d k
/-- Defining equation for `nSumGeneral`. -/
theorem nSumGeneral_def (d k : ℕ) :
    nSumGeneral d k = rcaCXCount k + checkIfCXGeneral d k + conversionCXCountCircuit d k := by rfl

/-- Circuit bridge equating `nSumGeneral d k` to the sum of Stage 1, Stage 2 (Barenco-weighted),
and Stage 3 decomposed `CX` counts of `modRCACircuit`, `modCheckIfCircuit`, and
`modConversionCircuit`. -/
theorem nSumGeneral_eq_circuits (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d) (hd2 : d ≤ 2 ^ k) :
    nSumGeneral d k =
      (6 * QuantumInformation.countToffoli (modRCACircuit d k) +
        QuantumInformation.countCX (modRCACircuit d k)) +
      (generalMcxCX (k + 1) * countControlledX (k + 1) (modCheckIfCircuit d k) +
        generalMcxCX k * countControlledX k (modCheckIfCircuit d k)) +
      QuantumInformation.countCX (modConversionCircuit d k) := by
  rw [nSumGeneral_def, rcaCXCount_eq_modRCACircuit d k hk,
    checkIfCXGeneral_eq_modCheckIfCircuit d k hk hd1 hd2,
    conversionCXCountCircuit_eq_modConversionCircuit d k hk hd1]

/-- Single-SUM `CX` gate count `N_SUM` under quantum multiplexing. -/
def nSumMultiplexed (d k : ℕ) : ℕ :=
  rcaCXCount k + checkIfCXMultiplexed d k + conversionCXCountCircuit d k
/-- Defining equation for `nSumMultiplexed`. -/
theorem nSumMultiplexed_def (d k : ℕ) : nSumMultiplexed d k =
    rcaCXCount k + checkIfCXMultiplexed d k + conversionCXCountCircuit d k := by rfl

/-- Circuit bridge equating `nSumMultiplexed d k` to the sum of Stage 1, Stage 2
(multiplexing-weighted via `multiplexedCk1XCircuit` and `multiplexedPatternCkXCircuit`), and
Stage 3 decomposed `CX` counts of `modRCACircuit`, `modCheckIfCircuit`, and
`modConversionCircuit`. -/
theorem nSumMultiplexed_eq_circuits (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d)
    (hd2 : d ≤ 2 ^ k) (pat : Fin k → Bool) :
    nSumMultiplexed d k =
      (6 * QuantumInformation.countToffoli (modRCACircuit d k) +
        QuantumInformation.countCX (modRCACircuit d k)) +
      (muxTotalDecomposedCX (multiplexedCk1XCircuit k pat) *
          countControlledX (k + 1) (modCheckIfCircuit d k) +
        muxTotalDecomposedCX (multiplexedPatternCkXCircuit k pat) *
          countControlledX k (modCheckIfCircuit d k)) +
      QuantumInformation.countCX (modConversionCircuit d k) := by
  rw [nSumMultiplexed_def, rcaCXCount_eq_modRCACircuit d k hk,
    checkIfCXMultiplexed_eq_circuits d k hk hd1 hd2 pat,
    conversionCXCountCircuit_eq_modConversionCircuit d k hk hd1]

/-- Table I counterpart of `nSumGeneral`. -/
def nSumGeneralTable (d k : ℕ) : ℕ :=
  rcaCXCount k + checkIfCXGeneralTable d k + conversionCXCountTable d
/-- Defining equation for `nSumGeneralTable`. -/
theorem nSumGeneralTable_def (d k : ℕ) : nSumGeneralTable d k =
    rcaCXCount k + checkIfCXGeneralTable d k + conversionCXCountTable d := by rfl

/-- Table I counterpart of `nSumMultiplexed`. -/
def nSumMultiplexedTable (d k : ℕ) : ℕ :=
  rcaCXCount k + checkIfCXMultiplexedTable d k + conversionCXCountTable d
/-- Defining equation for `nSumMultiplexedTable`. -/
theorem nSumMultiplexedTable_def (d k : ℕ) : nSumMultiplexedTable d k =
    rcaCXCount k + checkIfCXMultiplexedTable d k + conversionCXCountTable d := by rfl

/-- For every `d ≥ 2`, the unit-rate QRS encoder uses strictly positively many `SUM` gates
(`qrsEncoderSumCount d = (d ^ 2 + d - 4) / 2`). -/
theorem qrsEncoderSumCount_pos {d : ℕ} (hd : 2 ≤ d) : 0 < qrsEncoderSumCount d := by
  rw [qrsEncoderSumCount_def]; have : 4 ≤ d ^ 2 := by nlinarith
  omega

/-- Full-encoder `CX` gate count `N_tot` under the general decomposition. -/
def nTotGeneral (d k : ℕ) : ℕ := qrsEncoderSumCount d * nSumGeneral d k
/-- Defining equation for `nTotGeneral`. -/
theorem nTotGeneral_def (d k : ℕ) :
    nTotGeneral d k = qrsEncoderSumCount d * nSumGeneral d k := by rfl

/-- Full-encoder `CX` gate count `N_tot` under quantum multiplexing. -/
def nTotMultiplexed (d k : ℕ) : ℕ := qrsEncoderSumCount d * nSumMultiplexed d k
/-- Defining equation for `nTotMultiplexed`. -/
theorem nTotMultiplexed_def (d k : ℕ) :
    nTotMultiplexed d k = qrsEncoderSumCount d * nSumMultiplexed d k := by rfl

/-- Two-qubit gate count of the check-if block under Ralph et al.'s `2 * m - 1` decomposition of
`C_m X` (`2 * k + 1` per `C_{k+1}X` gate and `2 * k - 1` per `C_k X` gate). -/
def checkIfRalph (d k : ℕ) : ℕ :=
  (2 * k + 1) * ck1XCount d k + (2 * k - 1) * ckXCountCircuit d k
/-- Defining equation for `checkIfRalph`. -/
theorem checkIfRalph_def (d k : ℕ) :
    checkIfRalph d k = (2 * k + 1) * ck1XCount d k + (2 * k - 1) * ckXCountCircuit d k := by rfl

/-- Closed-form table counterpart of `checkIfRalph` applying Ralph et al.'s `2 * m - 1` rule to
`ck1XCount` and `ckXCountTable`. -/
def checkIfRalphTable (d k : ℕ) : ℕ :=
  (2 * k + 1) * ck1XCount d k + (2 * k - 1) * ckXCountTable d k
/-- Defining equation for `checkIfRalphTable`. -/
theorem checkIfRalphTable_def (d k : ℕ) :
    checkIfRalphTable d k = (2 * k + 1) * ck1XCount d k + (2 * k - 1) * ckXCountTable d k := by rfl

/-- Single-SUM two-qubit gate count `N_SUM` applying Ralph et al.'s `2 * m - 1` rule to the
check-if `C_k X` and `C_{k+1}X` gates while retaining the `6`-`CX` qubit Toffoli decomposition
(`rcaCXCount k = 20 * k - 13`) in the ripple-carry adder stage. -/
def nSumRalph (d k : ℕ) : ℕ := rcaCXCount k + checkIfRalph d k + conversionCXCountCircuit d k
/-- Defining equation for `nSumRalph`. -/
theorem nSumRalph_def (d k : ℕ) :
    nSumRalph d k = rcaCXCount k + checkIfRalph d k + conversionCXCountCircuit d k := by rfl

/-- Full-encoder two-qubit gate count `N_tot` applying Ralph et al.'s `2 * m - 1` rule to the
check-if `C_k X` and `C_{k+1}X` gates while retaining the `6`-`CX` qubit Toffoli decomposition
(`rcaCXCount k = 20 * k - 13`) in the ripple-carry adder stage. -/
def nTotRalph (d k : ℕ) : ℕ := qrsEncoderSumCount d * nSumRalph d k
/-- Defining equation for `nTotRalph`. -/
theorem nTotRalph_def (d k : ℕ) : nTotRalph d k = qrsEncoderSumCount d * nSumRalph d k := by rfl

/-- Two-qubit gate count `11 * k - 7` (`k ≥ 1`) of the `k`-bit ripple-carry adder when each of the
`3 * k - 2` Toffoli (`C_2 X`) gates is decomposed into `2 * 2 - 1 = 3` two-qubit gates under Ralph
et al.'s `2 * m - 1` rule (`3 * (3 * k - 2) + (2 * k - 1) = 11 * k - 7`). -/
def rcaRalphCount (k : ℕ) : ℕ := 11 * k - 7
/-- Defining equation for `rcaRalphCount`. -/
theorem rcaRalphCount_def (k : ℕ) : rcaRalphCount k = 11 * k - 7 := by rfl

/-- Circuit bridge: `rcaRalphCount k` equals `3 * #CCX + #CX` of `modRCACircuit d k` (`k ≥ 1`). -/
theorem rcaRalphCount_eq_modRCACircuit (d k : ℕ) (hk : 1 ≤ k) : rcaRalphCount k =
    3 * QuantumInformation.countToffoli (modRCACircuit d k) +
      QuantumInformation.countCX (modRCACircuit d k) := by
  rw [rcaRalphCount_def, modRCACircuit_countToffoli d k hk, modRCACircuit_countCX d k hk]
  omega

/-- Single-SUM two-qubit gate count `N_SUM` applying Ralph et al.'s `2 * m - 1` rule across all
multi-controlled `X` gates, including the `3 * k - 2` Toffoli (`C_2 X`) gates in the ripple-carry
adder (`rcaRalphCount k = 11 * k - 7`) as well as the check-if `C_k X` and `C_{k+1}X` gates. -/
def nSumRalphFull (d k : ℕ) : ℕ :=
  rcaRalphCount k + checkIfRalph d k + conversionCXCountCircuit d k
/-- Defining equation for `nSumRalphFull`. -/
theorem nSumRalphFull_def (d k : ℕ) :
    nSumRalphFull d k = rcaRalphCount k + checkIfRalph d k + conversionCXCountCircuit d k := by rfl

/-- Circuit bridge equating `nSumRalphFull d k` to the sum of ripple-carry (`3 * #CCX + #CX`),
check-if (`(2 * k + 1) * #C_{k+1}X + (2 * k - 1) * #C_k X`), and modular-conversion (`#CX`)
two-qubit gate counts of `modRCACircuit`, `modCheckIfCircuit`, and `modConversionCircuit`. -/
theorem nSumRalphFull_eq_circuits (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d)
    (hd2 : d ≤ 2 ^ k) :
    nSumRalphFull d k =
      (3 * QuantumInformation.countToffoli (modRCACircuit d k) +
        QuantumInformation.countCX (modRCACircuit d k)) +
      ((2 * k + 1) * countControlledX (k + 1) (modCheckIfCircuit d k) +
        (2 * k - 1) * countControlledX k (modCheckIfCircuit d k)) +
      QuantumInformation.countCX (modConversionCircuit d k) := by
  rw [nSumRalphFull_def, rcaRalphCount_eq_modRCACircuit d k hk, checkIfRalph_def,
    ck1XCount_eq_modCheckIfCircuit d k hk hd1 hd2,
    ckXCountCircuit_eq_modCheckIfCircuit d k hk hd1 hd2,
    conversionCXCountCircuit_eq_modConversionCircuit d k hk hd1]

/-- Full-encoder two-qubit gate count `N_tot` applying Ralph et al.'s `2 * m - 1` rule across all
multi-controlled `X` gates (`rcaRalphCount k` plus `checkIfRalph d k`). -/
def nTotRalphFull (d k : ℕ) : ℕ := qrsEncoderSumCount d * nSumRalphFull d k
/-- Defining equation for `nTotRalphFull`. -/
theorem nTotRalphFull_def (d k : ℕ) :
    nTotRalphFull d k = qrsEncoderSumCount d * nSumRalphFull d k := by rfl

end GateCountDefs

/-! ### Section 2: Exact CX Savings, Strict Gate Reduction (`d ≥ 3`), and Closed-Form Check-If -/

public section GateReductionTheorems

private lemma checkIfCX_diff_of_le {k m : ℕ} (hk : 3 ≤ k) :
    24 * (k - 2) * m = m + (24 * k - 49) * m := by
  rw [show 24 * (k - 2) = 1 + (24 * k - 49) by omega, add_mul, one_mul]

private lemma checkIfCX_diff_of_gt {k a b : ℕ} (hk : 3 ≤ k) : 24 * (k - 1) * a + 24 * (k - 2) * b =
    (6 * a + b) + (24 * k - 30) * a + (24 * k - 49) * b := by
  rw [show 24 * (k - 1) = 6 + (24 * k - 30) by omega,
    show 24 * (k - 2) = 1 + (24 * k - 49) by omega, add_mul, add_mul, one_mul]; ring

private lemma pow_two_sub_one_ge_four {k : ℕ} (hk : 3 ≤ k) : 4 ≤ 2 ^ (k - 1) :=
  le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))

/-- Exact single-SUM `CX` savings when `2 * (d - 1) ≤ 2 ^ k` (`k ≥ 3`). -/
theorem nSumGeneral_eq_nSumMultiplexed_of_le {d k : ℕ} (hk : 3 ≤ k) (hle : 2 * (d - 1) ≤ 2 ^ k) :
    nSumGeneral d k = nSumMultiplexed d k + (24 * k - 49) * (d - 2) := by
  rw [nSumGeneral_def, nSumMultiplexed_def, checkIfCXGeneral_of_three_le hk,
    checkIfCXMultiplexed_def, ck1XCount_def, ckXCountCircuit_def]; split_ifs
  rw [mul_zero, mul_zero, zero_add, zero_add, checkIfCX_diff_of_le hk]; ring

/-- Exact single-SUM `CX` savings for Table I's formula when `2 * (d - 1) ≤ 2 ^ k` (`k ≥ 3`). -/
theorem nSumGeneralTable_eq_nSumMultiplexedTable_of_le {d k : ℕ} (hk : 3 ≤ k)
    (hle : 2 * (d - 1) ≤ 2 ^ k) :
    nSumGeneralTable d k = nSumMultiplexedTable d k + (24 * k - 49) * (d - 1) := by
  rw [nSumGeneralTable_def, nSumMultiplexedTable_def, checkIfCXGeneralTable_def,
    generalMcxCX_of_three_le (by omega), generalMcxCX_of_three_le hk,
    show k + 1 - 2 = k - 1 by omega, checkIfCXMultiplexedTable_def, ck1XCount_def,
    ckXCountTable_def]; split_ifs
  rw [mul_zero, mul_zero, zero_add, zero_add, checkIfCX_diff_of_le hk]; ring

/-- Exact single-SUM `CX` savings when `2 ^ k < 2 * (d - 1)` (`k ≥ 3`). -/
theorem nSumGeneral_eq_nSumMultiplexed_of_gt {d k : ℕ} (hk : 3 ≤ k) (hgt : 2 ^ k < 2 * (d - 1)) :
    nSumGeneral d k = nSumMultiplexed d k + (24 * k - 30) * (2 * d - 2 ^ k - 1) +
      (24 * k - 49) * (2 ^ k - d) := by
  have : ¬ (2 * (d - 1) ≤ 2 ^ k) := Nat.not_le_of_gt hgt
  rw [nSumGeneral_def, nSumMultiplexed_def, checkIfCXGeneral_of_three_le hk,
    checkIfCXMultiplexed_def, ck1XCount_def, ckXCountCircuit_def]; split_ifs
  rw [checkIfCX_diff_of_gt hk]; ring

/-- Exact single-SUM `CX` savings for Table I's formula when `2 ^ k < 2 * (d - 1)` (`k ≥ 3`). -/
theorem nSumGeneralTable_eq_nSumMultiplexedTable_of_gt {d k : ℕ} (hk : 3 ≤ k)
    (hgt : 2 ^ k < 2 * (d - 1)) : nSumGeneralTable d k = nSumMultiplexedTable d k +
      (24 * k - 30) * (2 * d - 2 ^ k - 1) + (24 * k - 49) * (2 ^ k - d) := by
  have : ¬ (2 * (d - 1) ≤ 2 ^ k) := Nat.not_le_of_gt hgt
  rw [nSumGeneralTable_def, nSumMultiplexedTable_def, checkIfCXGeneralTable_def,
    generalMcxCX_of_three_le (by omega), generalMcxCX_of_three_le hk,
    show k + 1 - 2 = k - 1 by omega, checkIfCXMultiplexedTable_def, ck1XCount_def,
    ckXCountTable_def]; split_ifs
  rw [checkIfCX_diff_of_gt hk]; ring

/-- Exact single-SUM `CX` difference `nSumGeneral d k - nSumMultiplexed d k` (`k ≥ 3`). -/
theorem nSumGeneral_sub_nSumMultiplexed (d k : ℕ) (hk : 3 ≤ k) :
    nSumGeneral d k - nSumMultiplexed d k =
      if 2 * (d - 1) ≤ 2 ^ k then (24 * k - 49) * (d - 2)
      else (24 * k - 30) * (2 * d - 2 ^ k - 1) + (24 * k - 49) * (2 ^ k - d) := by
  by_cases hle : 2 * (d - 1) ≤ 2 ^ k
  · simp [hle, nSumGeneral_eq_nSumMultiplexed_of_le hk hle]
  · simp [hle, nSumGeneral_eq_nSumMultiplexed_of_gt hk (Nat.lt_of_not_ge hle), add_assoc]

private lemma two_le_width_of_three_le {d k : ℕ} (hd3 : 3 ≤ d) (hd2 : d ≤ 2 ^ k) : 2 ≤ k := by
  by_contra hk
  have : 2 ^ k ≤ 2 := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (by decide : 2 ^ 1 ≤ 2)
  omega

/-- **Strict Check-If Gate Reduction Theorem**: for every `d ≥ 3` with `2 ^ (k - 1) < d ≤ 2 ^ k`
(including `d = 3, k = 2` where `1 < 6`, `d = 4, k = 2` where `18 < 72`, and all `d ≥ 5, k ≥ 3`),
`checkIfCXMultiplexed d k < checkIfCXGeneral d k`. -/
theorem checkIfCXMultiplexed_lt_checkIfCXGeneral {d k : ℕ} (hd3 : 3 ≤ d)
    (hd1 : 2 ^ (k - 1) < d) (hd2 : d ≤ 2 ^ k) :
    checkIfCXMultiplexed d k < checkIfCXGeneral d k := by
  have hk2 : 2 ≤ k := two_le_width_of_three_le hd3 hd2
  by_cases hk3 : 3 ≤ k
  · have := pow_two_sub_one_ge_four hk3
    rw [checkIfCXGeneral_of_three_le hk3, checkIfCXMultiplexed_def, ck1XCount_def,
      ckXCountCircuit_def]
    by_cases hle : 2 * (d - 1) ≤ 2 ^ k
    · simp only [hle, ↓reduceIte, mul_zero, zero_add]
      rw [checkIfCX_diff_of_le hk3]
      exact lt_add_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    · simp only [hle, ↓reduceIte]; rw [checkIfCX_diff_of_gt hk3]
      have : 0 < (24 * k - 30) * (2 * d - 2 ^ k - 1) := Nat.mul_pos (by omega) (by omega); omega
  · obtain rfl : k = 2 := by omega
    rcases (by norm_num at hd1 hd2; omega : d = 3 ∨ d = 4) with rfl | rfl <;> decide

/-- **Strict Single-SUM Gate Reduction Theorem**: for every `d ≥ 3` with `2 ^ (k - 1) < d ≤ 2 ^ k`
(covering every odd prime `d ≥ 3`, including `d = 3, k = 2` where `31 < 36`),
`nSumMultiplexed d k < nSumGeneral d k`. -/
theorem nSumMultiplexed_lt_nSumGeneral {d k : ℕ} (hd3 : 3 ≤ d) (hd1 : 2 ^ (k - 1) < d)
    (hd2 : d ≤ 2 ^ k) : nSumMultiplexed d k < nSumGeneral d k := by
  rw [nSumMultiplexed_def, nSumGeneral_def]
  have := checkIfCXMultiplexed_lt_checkIfCXGeneral hd3 hd1 hd2; omega

/-- **Strict Full-Encoder Gate Reduction Theorem**: for every `d ≥ 3` with `2 ^ (k - 1) < d ≤ 2 ^ k`
(covering every odd prime `d ≥ 3`), `nTotMultiplexed d k < nTotGeneral d k`. -/
theorem nTotMultiplexed_lt_nTotGeneral {d k : ℕ} (hd3 : 3 ≤ d) (hd1 : 2 ^ (k - 1) < d)
    (hd2 : d ≤ 2 ^ k) : nTotMultiplexed d k < nTotGeneral d k := by
  rw [nTotMultiplexed_def, nTotGeneral_def]
  exact Nat.mul_lt_mul_of_pos_left (nSumMultiplexed_lt_nSumGeneral hd3 hd1 hd2)
    (qrsEncoderSumCount_pos (by omega))

/-- Strict single-SUM `CX` reduction for Table I across all `d ≥ 3` (`2 ^ (k - 1) < d ≤ 2 ^ k`). -/
theorem nSumMultiplexedTable_lt_nSumGeneralTable {d k : ℕ} (hd3 : 3 ≤ d) (hd1 : 2 ^ (k - 1) < d)
    (hd2 : d ≤ 2 ^ k) : nSumMultiplexedTable d k < nSumGeneralTable d k := by
  have hk2 : 2 ≤ k := two_le_width_of_three_le hd3 hd2
  by_cases hk3 : 3 ≤ k
  · have := pow_two_sub_one_ge_four hk3
    by_cases hle : 2 * (d - 1) ≤ 2 ^ k
    · rw [nSumGeneralTable_eq_nSumMultiplexedTable_of_le hk3 hle]
      exact lt_add_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    · rw [nSumGeneralTable_eq_nSumMultiplexedTable_of_gt hk3 (Nat.lt_of_not_ge hle)]
      have : 0 < (24 * k - 30) * (2 * d - 2 ^ k - 1) := Nat.mul_pos (by omega) (by omega); omega
  · obtain rfl : k = 2 := by omega
    rcases (by norm_num at hd1 hd2; omega : d = 3 ∨ d = 4) with rfl | rfl
    · rw [nSumMultiplexedTable_def, nSumGeneralTable_def]
      have : checkIfCXMultiplexedTable 3 2 < checkIfCXGeneralTable 3 2 := by decide
      omega
    · rw [nSumMultiplexedTable_def, nSumGeneralTable_def]
      have : checkIfCXMultiplexedTable 4 2 < checkIfCXGeneralTable 4 2 := by decide
      omega

/-- Closed-form multiplexed check-if `CX` count when `2 * (d - 1) ≤ 2 ^ k`. -/
theorem checkIfCXMultiplexed_eq_of_le {d k : ℕ} (hle : 2 * (d - 1) ≤ 2 ^ k) :
    checkIfCXMultiplexed d k = d - 2 ∧ checkIfCXMultiplexedTable d k = d - 1 := by
  rw [checkIfCXMultiplexed_def, checkIfCXMultiplexedTable_def, ck1XCount_def, ckXCountCircuit_def,
    ckXCountTable_def]; split_ifs; simp

/-- Closed-form multiplexed check-if `CX` count when `d ≤ 2 ^ k` and `2 ^ k < 2 * (d - 1)`. -/
theorem checkIfCXMultiplexed_eq_of_gt {d k : ℕ} (hd2 : d ≤ 2 ^ k) (hgt : 2 ^ k < 2 * (d - 1)) :
    checkIfCXMultiplexed d k = 11 * d - 5 * 2 ^ k - 6 ∧
      checkIfCXMultiplexedTable d k = 11 * d - 5 * 2 ^ k - 6 := by
  have hnle : ¬ (2 * (d - 1) ≤ 2 ^ k) := Nat.not_le_of_gt hgt
  rw [checkIfCXMultiplexed_def, checkIfCXMultiplexedTable_def, ck1XCount_def, ckXCountCircuit_def,
    ckXCountTable_def]; split_ifs
  have : 1 ≤ d := by by_contra h0; exfalso; apply hnle; omega
  constructor <;> omega

/-- Unified closed-form multiplexed check-if `CX` count for `d ≤ 2 ^ k`. -/
theorem checkIfCXMultiplexed_eq {d k : ℕ} (hd2 : d ≤ 2 ^ k) : checkIfCXMultiplexed d k =
    if 2 * (d - 1) ≤ 2 ^ k then d - 2 else 11 * d - 5 * 2 ^ k - 6 := by
  by_cases hle : 2 * (d - 1) ≤ 2 ^ k
  · simp [hle, (checkIfCXMultiplexed_eq_of_le hle).1]
  · simp [hle, (checkIfCXMultiplexed_eq_of_gt hd2 (Nat.lt_of_not_ge hle)).1]

end GateReductionTheorems

/-! ### Section 3: Octave Crossings, `d = 139` Erratum, and Comparison with Ralph et al. -/

public section NonMonotonicityAndRalph

/-- At `d = 31` (`k = 5`), `29` gates of type `C_6 X` exceed `9` gates of type `C_7 X` at `d = 37`.
-/
theorem ck1XCount_31_gt_37 : ck1XCount 31 5 > ck1XCount 37 6 := by decide
/-- Check-if `CX` non-monotonicity across `2 ^ 6 = 64`: `91 < 345`. -/
theorem checkIfCXMultiplexed_67_lt_61 :
    checkIfCXMultiplexed 67 7 < checkIfCXMultiplexed 61 6 := by decide
/-- Check-if `CX` non-monotonicity across `2 ^ 7 = 128`: `155 < 751`. -/
theorem checkIfCXMultiplexed_131_lt_127 :
    checkIfCXMultiplexed 131 8 < checkIfCXMultiplexed 127 7 := by decide

private def fastBitHamming8 (a b : ℕ) : ℕ :=
  (if a.testBit 0 ≠ b.testBit 0 then 1 else 0) + (if a.testBit 1 ≠ b.testBit 1 then 1 else 0) +
  (if a.testBit 2 ≠ b.testBit 2 then 1 else 0) + (if a.testBit 3 ≠ b.testBit 3 then 1 else 0) +
  (if a.testBit 4 ≠ b.testBit 4 then 1 else 0) + (if a.testBit 5 ≠ b.testBit 5 then 1 else 0) +
  (if a.testBit 6 ≠ b.testBit 6 then 1 else 0) + (if a.testBit 7 ≠ b.testBit 7 then 1 else 0)

private lemma fastBitHamming8_eq {k : ℕ} (hk : k ≤ 8) (a b : ℕ)
    (hhi : ∀ m, k ≤ m → m < 8 → a.testBit m = b.testBit m) :
    InformationTheory.bitHammingDist k a b = fastBitHamming8 a b := by
  rw [InformationTheory.bitHammingDist_eq_sum,
    Fin.sum_univ_eq_sum_range (fun m ↦ if a.testBit m ≠ b.testBit m then 1 else 0)]
  have h8 : fastBitHamming8 a b =
      ∑ m ∈ Finset.range 8, (if a.testBit m ≠ b.testBit m then 1 else 0) := by
    simp [fastBitHamming8, Finset.sum_range_succ]
  symm; rw [h8, ← Finset.sum_range_add_sum_Ico _ hk, add_eq_left, Finset.sum_eq_zero]
  intro m hm; rw [Finset.mem_Ico] at hm; simp [hhi m hm.1 hm.2]

private def fastConvChunk8 (d pow2k lo : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc =>
    fastConvChunk8 d pow2k (lo + 1) n (acc + fastBitHamming8 ((d + lo) % pow2k) ((d + lo) % d))

private lemma fastConvChunk8_eq (d pow2k lo n acc : ℕ) : fastConvChunk8 d pow2k lo n acc =
    acc + ∑ j ∈ Finset.range n, fastBitHamming8 ((d + (lo + j)) % pow2k) ((d + (lo + j)) % d) := by
  induction n generalizing lo acc with
  | zero => simp [fastConvChunk8]
  | succ n ih =>
    rw [fastConvChunk8, ih, Finset.sum_range_succ']
    simp only [Nat.add_zero, show ∀ j, lo + 1 + j = lo + (j + 1) by intro j; omega]; omega

private lemma fastConvChunk8_add (d pow2k lo m n acc : ℕ) : fastConvChunk8 d pow2k lo (m + n) acc =
    fastConvChunk8 d pow2k (lo + m) n (fastConvChunk8 d pow2k lo m acc) := by
  rw [fastConvChunk8_eq, fastConvChunk8_eq, fastConvChunk8_eq, add_assoc]
  have hcongr : (∑ j ∈ Finset.range n,
      fastBitHamming8 ((d + (lo + (m + j))) % pow2k) ((d + (lo + (m + j))) % d)) =
      ∑ j ∈ Finset.range n,
        fastBitHamming8 ((d + (lo + m + j)) % pow2k) ((d + (lo + m + j)) % d) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [add_assoc lo m j]
  rw [← hcongr, ← Finset.sum_range_add]

private lemma fastConvChunk8_shift (d pow2k lo n acc : ℕ) :
    fastConvChunk8 d pow2k lo n acc = acc + fastConvChunk8 d pow2k lo n 0 := by
  rw [fastConvChunk8_eq, fastConvChunk8_eq, zero_add]

private lemma conversionCXCountCircuit_eq_fastConvChunk8 {d k : ℕ} (hd : 1 ≤ d) (hk : k ≤ 8)
    (hhi : ∀ j < d - 1, ∀ m, k ≤ m → m < 8 →
      ((d + j) % 2 ^ k).testBit m = ((d + j) % d).testBit m) :
    conversionCXCountCircuit d k = fastConvChunk8 d (2 ^ k) 0 (d - 1) 0 := by
  rw [conversionCXCountCircuit_def, fastConvChunk8_eq, zero_add]
  have hico : Finset.Icc d (2 * (d - 1)) = Finset.Ico d (d + (d - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hico, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  simpa using fastBitHamming8_eq hk ((d + j) % 2 ^ k) ((d + j) % d) (hhi j hj)

private lemma mod_testBit_eq_of_ge {x d k m : ℕ} (hk2 : 2 ^ k ≤ 2 ^ m)
    (hd2 : d ≤ 2 ^ m) (hd0 : 0 < d) : (x % 2 ^ k).testBit m = (x % d).testBit m := by
  rw [Nat.testBit_lt_two_pow ((Nat.mod_lt x (by positivity)).trans_le hk2),
    Nat.testBit_lt_two_pow ((Nat.mod_lt x hd0).trans_le hd2)]

/-- Single-SUM `CX` non-monotonicity across `2 ^ 6 = 64`: `nSumMultiplexed 67 7 <
nSumMultiplexed 61 6`. -/
theorem nSumMultiplexed_67_lt_61 : nSumMultiplexed 67 7 < nSumMultiplexed 61 6 := by
  have h61 : conversionCXCountCircuit 61 6 =
      fastConvChunk8 61 64 30 30 (fastConvChunk8 61 64 0 30 0) := by
    have h := conversionCXCountCircuit_eq_fastConvChunk8 (d := 61) (k := 6) (by decide) (by decide)
      (fun _ _ _ hm1 _ ↦ mod_testBit_eq_of_ge (Nat.pow_le_pow_right (by decide) hm1)
        (le_trans (by decide) (Nat.pow_le_pow_right (by decide) hm1)) (by decide))
    rw [show (61 : ℕ) - 1 = 30 + 30 from rfl, fastConvChunk8_add] at h; exact h
  have h67 : conversionCXCountCircuit 67 7 =
      fastConvChunk8 67 128 33 33 (fastConvChunk8 67 128 0 33 0) := by
    have h := conversionCXCountCircuit_eq_fastConvChunk8 (d := 67) (k := 7) (by decide) (by decide)
      (fun _ _ _ hm1 _ ↦ mod_testBit_eq_of_ge (Nat.pow_le_pow_right (by decide) hm1)
        (le_trans (by decide) (Nat.pow_le_pow_right (by decide) hm1)) (by decide))
    rw [show (67 : ℕ) - 1 = 33 + 33 from rfl, fastConvChunk8_add] at h; exact h
  rw [nSumMultiplexed_def, nSumMultiplexed_def, h61, h67]; decide

private lemma convCX_131_8_le : conversionCXCountCircuit 131 8 ≤ 560 := by
  have h131 : conversionCXCountCircuit 131 8 =
      fastConvChunk8 131 256 0 32 0 + fastConvChunk8 131 256 32 32 0 +
        (fastConvChunk8 131 256 64 33 0 + fastConvChunk8 131 256 97 33 0) := by
    have h := conversionCXCountCircuit_eq_fastConvChunk8 (d := 131) (k := 8) (by decide) (by decide)
      (fun _ _ m hm1 hm2 ↦ by omega)
    rw [show (131 : ℕ) - 1 = (32 + 32) + (33 + 33) from rfl, fastConvChunk8_add,
      fastConvChunk8_add, fastConvChunk8_add, fastConvChunk8_shift, fastConvChunk8_shift,
      fastConvChunk8_shift, show (2 : ℕ) ^ 8 = 256 from rfl, show (0 : ℕ) + 32 = 32 from rfl,
      show (0 : ℕ) + (32 + 32) = 64 from rfl,
      show (0 : ℕ) + (32 + 32) + 33 = 97 from rfl] at h; exact h
  have h1 : fastConvChunk8 131 256 0 32 0 ≤ 140 := by decide
  have h2 : fastConvChunk8 131 256 32 32 0 ≤ 140 := by decide
  have h3 : fastConvChunk8 131 256 64 33 0 ≤ 140 := by decide
  have h4 : fastConvChunk8 131 256 97 33 0 ≤ 140 := by decide
  omega

/-- Single-SUM `CX` non-monotonicity across `2 ^ 7 = 128`: `nSumMultiplexed 131 8 <
nSumMultiplexed 127 7`. -/
theorem nSumMultiplexed_131_lt_127 : nSumMultiplexed 131 8 < nSumMultiplexed 127 7 := by
  have hconv := convCX_131_8_le
  have h131_chk : checkIfCXMultiplexed 131 8 = 155 := by
    rw [(checkIfCXMultiplexed_eq_of_gt (by omega) (by omega)).1]; norm_num
  have h127_chk : checkIfCXMultiplexed 127 7 = 751 := by
    rw [(checkIfCXMultiplexed_eq_of_gt (by omega) (by omega)).1]; norm_num
  have h131_rca : rcaCXCount 8 = 147 := by decide
  have h127_rca : rcaCXCount 7 = 127 := by decide
  rw [nSumMultiplexed_def, nSumMultiplexed_def, h131_chk, h127_chk, h131_rca, h127_rca]; omega

private lemma pow_two_ge_sixteen {k : ℕ} (hk : 4 ≤ k) : 16 ≤ 2 ^ k :=
  le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hk)

/-- Uniform octave-crossing check-if drop theorem (`k ≥ 4`). -/
theorem checkIfCXMultiplexed_crossing_drop {k : ℕ} (hk : 4 ≤ k) :
    checkIfCXMultiplexed (2 ^ k + 3) (k + 1) < checkIfCXMultiplexed (2 ^ k - 1) k := by
  have := pow_two_ge_sixteen hk; have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
  rw [(checkIfCXMultiplexed_eq_of_gt (Nat.sub_le _ _) (by omega)).1,
    (checkIfCXMultiplexed_eq_of_gt (by omega) (by omega)).1, hpow]; omega

/-- Prime-crossing variant of the octave-crossing check-if drop theorem (`k ≥ 4`). -/
theorem checkIfCXMultiplexed_prime_crossing_drop {k : ℕ} (hk : 4 ≤ k) :
    checkIfCXMultiplexed (2 ^ k + 3) (k + 1) < checkIfCXMultiplexed (2 ^ k - 3) k := by
  have := pow_two_ge_sixteen hk; have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
  rw [(checkIfCXMultiplexed_eq_of_gt (Nat.sub_le _ _) (by omega)).1,
    (checkIfCXMultiplexed_eq_of_gt (by omega) (by omega)).1, hpow]; omega

/-- Counterexample to Section 4 (`arXiv:2206.03712v1`, line 191) stating that at $d = 137$ the
multiplexed $\mathrm{CX}$ count is slightly less than at $d = 131$: both $131$ and $137$ lie in
the same octave $(2^7, 2^8] = (128, 256]$ ($k = 8$), so `checkIfCXMultiplexed 131 8 <
checkIfCXMultiplexed 137 8`, `nSumMultiplexed 131 8 < nSumMultiplexed 137 8`, and
`nTotMultiplexed 131 8 < nTotMultiplexed 137 8` (the crossing drop occurs between $d = 127$
with $k = 7$ and $d = 131$ with $k = 8$). -/
theorem erratum_sec4_crossing_131_137 :
    Nat.Prime 131 ∧ Nat.Prime 137 ∧ 2 ^ 7 < 131 ∧ 137 ≤ 2 ^ 8 ∧
      checkIfCXMultiplexed 131 8 < checkIfCXMultiplexed 137 8 ∧
      nSumMultiplexed 131 8 < nSumMultiplexed 137 8 ∧
      nTotMultiplexed 131 8 < nTotMultiplexed 137 8 := by
  have hp131 : Nat.Prime 131 := by decide
  have hp137 : Nat.Prime 137 := by decide
  have h131_chk : checkIfCXMultiplexed 131 8 = 155 := by
    rw [(checkIfCXMultiplexed_eq_of_gt (by decide) (by decide)).1]; norm_num
  have h137_chk : checkIfCXMultiplexed 137 8 = 221 := by
    rw [(checkIfCXMultiplexed_eq_of_gt (by decide) (by decide)).1]; norm_num
  have hconv131 := convCX_131_8_le
  have hconv137 : 500 ≤ conversionCXCountCircuit 137 8 := by
    have h137 : conversionCXCountCircuit 137 8 =
        fastConvChunk8 137 256 0 34 0 + fastConvChunk8 137 256 34 34 0 +
          (fastConvChunk8 137 256 68 34 0 + fastConvChunk8 137 256 102 34 0) := by
      have h := conversionCXCountCircuit_eq_fastConvChunk8 (d := 137) (k := 8) (by decide)
        (by decide) (fun _ _ m hm1 hm2 ↦ by omega)
      rw [show (137 : ℕ) - 1 = (34 + 34) + (34 + 34) from rfl, fastConvChunk8_add,
        fastConvChunk8_add, fastConvChunk8_add, fastConvChunk8_shift, fastConvChunk8_shift,
        fastConvChunk8_shift, show (2 : ℕ) ^ 8 = 256 from rfl, show (0 : ℕ) + 34 = 34 from rfl,
        show (0 : ℕ) + (34 + 34) = 68 from rfl,
        show (0 : ℕ) + (34 + 34) + 34 = 102 from rfl] at h; exact h
    have h1 : 125 ≤ fastConvChunk8 137 256 0 34 0 := by decide
    have h2 : 125 ≤ fastConvChunk8 137 256 34 34 0 := by decide
    have h3 : 125 ≤ fastConvChunk8 137 256 68 34 0 := by decide
    have h4 : 125 ≤ fastConvChunk8 137 256 102 34 0 := by decide
    omega
  have hsum : nSumMultiplexed 131 8 < nSumMultiplexed 137 8 := by
    rw [nSumMultiplexed_def, nSumMultiplexed_def, h131_chk, h137_chk]; omega
  have htot : nTotMultiplexed 131 8 < nTotMultiplexed 137 8 := by
    rw [nTotMultiplexed_def, nTotMultiplexed_def]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide))
      (Nat.mul_lt_mul_of_pos_left hsum (by decide))
  refine ⟨hp131, hp137, by decide, by decide, ?_, hsum, htot⟩
  rw [h131_chk, h137_chk]; omega

/-- Exact single-`SUM` `CX` gate counts at prime `d = 139, k = 8` (`2 ^ 7 < 139 ≤ 2 ^ 8`),
documenting the numerical discrepancy with Section 4 (`arXiv:2206.03712v1`, line 191, which reports
`21182` and `1049`): exact evaluation gives `nSumGeneral 139 8 = 21206 ≠ 21182` and
`nSumMultiplexed 139 8 = 1073 ≠ 1049` (`nSumGeneralTable 139 8 = 21227 ≠ 21182` and
`nSumMultiplexedTable 139 8 = 1094 ≠ 1049`), while preserving the exact `20133`-gate reduction
`21206 - 1073 = 21182 - 1049 = 20133`. -/
theorem erratum_sec4_d139_counts :
    Nat.Prime 139 ∧ 2 ^ (8 - 1) < 139 ∧ 139 ≤ 2 ^ 8 ∧
      conversionCXCountCircuit 139 8 = 683 ∧
      nSumGeneral 139 8 = 21206 ∧ nSumGeneral 139 8 ≠ 21182 ∧
      nSumMultiplexed 139 8 = 1073 ∧ nSumMultiplexed 139 8 ≠ 1049 ∧
      nSumGeneralTable 139 8 = 21227 ∧ nSumGeneralTable 139 8 ≠ 21182 ∧
      nSumMultiplexedTable 139 8 = 1094 ∧ nSumMultiplexedTable 139 8 ≠ 1049 ∧
      nSumGeneral 139 8 - nSumMultiplexed 139 8 = 20133 := by
  have hp139 : Nat.Prime 139 := by decide
  have hconv : conversionCXCountCircuit 139 8 = 683 := by
    have h := conversionCXCountCircuit_eq_fastConvChunk8 (d := 139) (k := 8) (by decide)
      (by decide) (fun _ _ m hm1 hm2 ↦ by omega)
    rw [show (139 : ℕ) - 1 = (34 + 34) + (35 + 35) from rfl, fastConvChunk8_add,
      fastConvChunk8_add, fastConvChunk8_add, fastConvChunk8_shift, fastConvChunk8_shift,
      fastConvChunk8_shift, show (2 : ℕ) ^ 8 = 256 from rfl, show (0 : ℕ) + 34 = 34 from rfl,
      show (0 : ℕ) + (34 + 34) = 68 from rfl,
      show (0 : ℕ) + (34 + 34) + 35 = 103 from rfl] at h
    have h1 : fastConvChunk8 139 256 0 34 0 = 165 := by decide
    have h2 : fastConvChunk8 139 256 34 34 0 = 177 := by decide
    have h3 : fastConvChunk8 139 256 68 35 0 = 170 := by decide
    have h4 : fastConvChunk8 139 256 103 35 0 = 171 := by decide
    omega
  have hconv_tab : conversionCXCountTable 139 = 704 := by
    rw [conversionCXCountTable_eq (k := 8) (by decide) (by decide), hconv]; norm_num
  have hgen : nSumGeneral 139 8 = 21206 := by rw [nSumGeneral_def, hconv]; decide
  have hmux : nSumMultiplexed 139 8 = 1073 := by rw [nSumMultiplexed_def, hconv]; decide
  have hgen_tab : nSumGeneralTable 139 8 = 21227 := by rw [nSumGeneralTable_def, hconv_tab]; decide
  have hmux_tab : nSumMultiplexedTable 139 8 = 1094 := by
    rw [nSumMultiplexedTable_def, hconv_tab]; decide
  refine ⟨hp139, by decide, by decide, hconv, hgen, ?_, hmux, ?_, hgen_tab, ?_, hmux_tab, ?_, ?_⟩
  · rw [hgen]; decide
  · rw [hmux]; decide
  · rw [hgen_tab]; decide
  · rw [hmux_tab]; decide
  · rw [hgen, hmux]

/-- **Comparison with Ralph et al. (parametric check-if bound)**: for every `3 ≤ d`,
`2 ^ (k - 1) < d ≤ 2 ^ k` satisfying `3 ≤ k ∨ d = 3` (which holds for every odd integer `d ≥ 3`
and every `d ≥ 5`), `checkIfCXMultiplexed d k < checkIfRalph d k`. -/
theorem checkIfCXMultiplexed_lt_checkIfRalph_of_three_le_or_eq_three {d k : ℕ} (hd3 : 3 ≤ d)
    (hd1 : 2 ^ (k - 1) < d) (hd2 : d ≤ 2 ^ k) (hcase : 3 ≤ k ∨ d = 3) :
    checkIfCXMultiplexed d k < checkIfRalph d k := by
  rcases hcase with hk3 | rfl
  · have := pow_two_sub_one_ge_four hk3
    rw [checkIfCXMultiplexed_def, checkIfRalph_def, ck1XCount_def, ckXCountCircuit_def]
    by_cases hle : 2 * (d - 1) ≤ 2 ^ k
    · simp only [hle, ↓reduceIte, mul_zero, zero_add]
      have h5 : 5 ≤ 2 * k - 1 := by omega
      have : 1 * (d - 2) < (2 * k - 1) * (d - 2) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
    · simp only [hle, ↓reduceIte]
      have h7 : 7 ≤ 2 * k + 1 := by omega
      have h5 : 5 ≤ 2 * k - 1 := by omega
      have ha : 6 * (2 * d - 2 ^ k - 1) < (2 * k + 1) * (2 * d - 2 ^ k - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      have hb : 2 ^ k - d ≤ (2 * k - 1) * (2 ^ k - d) :=
        le_trans (one_mul _).symm.le (Nat.mul_le_mul_right _ (by omega))
      omega
  · have hk2 : k = 2 := by
      have hk_ge : 2 ≤ k := two_le_width_of_three_le (by decide) hd2
      by_contra hk_ne
      have : 4 ≤ 2 ^ (k - 1) :=
        le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    subst hk2; decide

private lemma nSumMultiplexed_lt_nSumRalph_of_three_le_or_eq_three {d k : ℕ} (hd3 : 3 ≤ d)
    (hd1 : 2 ^ (k - 1) < d) (hd2 : d ≤ 2 ^ k) (hcase : 3 ≤ k ∨ d = 3) :
    nSumMultiplexed d k < nSumRalph d k := by
  rw [nSumMultiplexed_def, nSumRalph_def]
  have := checkIfCXMultiplexed_lt_checkIfRalph_of_three_le_or_eq_three hd3 hd1 hd2 hcase; omega

private lemma three_le_or_eq_three_of_odd_prime {d k : ℕ} [Fact (Nat.Prime d)] (hd2_ne : d ≠ 2)
    (hd2 : d ≤ 2 ^ k) : 3 ≤ d ∧ (3 ≤ k ∨ d = 3) := by
  have hp : Nat.Prime d := Fact.out
  have hd3 : 3 ≤ d := by have := hp.two_le; omega
  refine ⟨hd3, ?_⟩
  by_cases hd_eq3 : d = 3
  · exact Or.inr hd_eq3
  · left
    have hd5 : 5 ≤ d := by
      have : d ≠ 4 := fun h ↦ by rw [h] at hp; exact absurd hp (by decide)
      omega
    by_contra hk
    have : 2 ^ k ≤ 4 :=
      le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (by decide : 2 ^ 2 ≤ 4)
    omega

/-- **Check-If Comparison with Ralph et al.**: for every odd prime `d` with
`2 ^ (k - 1) < d ≤ 2 ^ k` (including `d = 3, 5, 7, 11, 13, ...`),
`checkIfCXMultiplexed d k < checkIfRalph d k`. -/
theorem checkIfCXMultiplexed_lt_checkIfRalph {d k : ℕ} [Fact (Nat.Prime d)] (hd2_ne : d ≠ 2)
    (hd1 : 2 ^ (k - 1) < d) (hd2 : d ≤ 2 ^ k) :
    checkIfCXMultiplexed d k < checkIfRalph d k := by
  obtain ⟨hd3, hcase⟩ := three_le_or_eq_three_of_odd_prime hd2_ne hd2
  exact checkIfCXMultiplexed_lt_checkIfRalph_of_three_le_or_eq_three hd3 hd1 hd2 hcase

/-- **Check-If-Only Comparison with Ralph et al. (single-SUM gate count)**: when Ralph et al.'s
`2 * m - 1` rule is applied to the check-if `C_k X` and `C_{k+1}X` gates while retaining the
`6`-`CX` qubit Toffoli decomposition (`rcaCXCount k = 20 * k - 13`) in the ripple-carry adder,
every odd prime `d` with `2 ^ (k - 1) < d ≤ 2 ^ k` satisfies `nSumMultiplexed d k < nSumRalph d k`.
-/
theorem nSumMultiplexed_lt_nSumRalph {d k : ℕ} [Fact (Nat.Prime d)] (hd2_ne : d ≠ 2)
    (hd1 : 2 ^ (k - 1) < d) (hd2 : d ≤ 2 ^ k) :
    nSumMultiplexed d k < nSumRalph d k := by
  rw [nSumMultiplexed_def, nSumRalph_def]
  have := checkIfCXMultiplexed_lt_checkIfRalph hd2_ne hd1 hd2
  omega

/-- **Check-If-Only Comparison with Ralph et al. (full QRS encoder)**: when Ralph et al.'s
`2 * m - 1` rule is applied to the check-if `C_k X` and `C_{k+1}X` gates while retaining the
`6`-`CX` qubit Toffoli decomposition (`rcaCXCount k = 20 * k - 13`) in the ripple-carry adder,
every odd prime `d` with `2 ^ (k - 1) < d ≤ 2 ^ k` satisfies `nTotMultiplexed d k < nTotRalph d k`.
-/
theorem nTotMultiplexed_lt_nTotRalph {d k : ℕ} [Fact (Nat.Prime d)] (hd2_ne : d ≠ 2)
    (hd1 : 2 ^ (k - 1) < d) (hd2 : d ≤ 2 ^ k) :
    nTotMultiplexed d k < nTotRalph d k := by
  obtain ⟨hd3, _⟩ := three_le_or_eq_three_of_odd_prime hd2_ne hd2
  rw [nTotMultiplexed_def, nTotRalph_def]
  exact Nat.mul_lt_mul_of_pos_left (nSumMultiplexed_lt_nSumRalph hd2_ne hd1 hd2)
    (qrsEncoderSumCount_pos (by omega))

/-- Concrete odd-prime check-if-only comparison witnesses (`nSumMultiplexed d k < nSumRalph d k`,
retaining `rcaCXCount k = 20 * k - 13` in the ripple-carry adder) across `d = 3, 5, 7, 11, 13, 17,
19, 23, 29, 31` (`k = 2, 3, 4, 5`). -/
theorem nSumMultiplexed_lt_nSumRalph_primes :
    nSumMultiplexed 3 2 < nSumRalph 3 2 ∧ nSumMultiplexed 5 3 < nSumRalph 5 3 ∧
      nSumMultiplexed 7 3 < nSumRalph 7 3 ∧ nSumMultiplexed 11 4 < nSumRalph 11 4 ∧
      nSumMultiplexed 13 4 < nSumRalph 13 4 ∧ nSumMultiplexed 17 5 < nSumRalph 17 5 ∧
      nSumMultiplexed 19 5 < nSumRalph 19 5 ∧ nSumMultiplexed 23 5 < nSumRalph 23 5 ∧
      nSumMultiplexed 29 5 < nSumRalph 29 5 ∧ nSumMultiplexed 31 5 < nSumRalph 31 5 := by
  iterate 9
    refine ⟨nSumMultiplexed_lt_nSumRalph_of_three_le_or_eq_three
      (by decide) (by decide) (by decide) (by decide), ?_⟩
  exact nSumMultiplexed_lt_nSumRalph_of_three_le_or_eq_three
    (by decide) (by decide) (by decide) (by decide)

private lemma convCX_eq_fast8 {d k : ℕ} (hd : 1 ≤ d) (hk : k ≤ 8) (hd2 : d ≤ 2 ^ k) :
    conversionCXCountCircuit d k = fastConvChunk8 d (2 ^ k) 0 (d - 1) 0 :=
  conversionCXCountCircuit_eq_fastConvChunk8 hd hk fun _ _ _ hm1 _ ↦
    mod_testBit_eq_of_ge (Nat.pow_le_pow_right (by decide) hm1)
      (le_trans hd2 (Nat.pow_le_pow_right (by decide) hm1)) (by omega)

/-- Small-prime reversal when Ralph et al.'s `2 * m - 1` rule is applied to all multi-controlled
`X` gates including the ripple-carry adder Toffoli gates (`rcaRalphCount k = 11 * k - 7`): at
primes `d = 2` (`k = 1`), `d = 3` (`k = 2`), `d = 5` (`k = 3`), and `d = 7` (`k = 3`),
`nSumRalphFull d k < nSumMultiplexed d k` (`4 < 7`, `21 < 31`, `50 < 59`, `77 < 89`), and for
`d = 3, 5, 7`, `nTotRalphFull d k < nTotMultiplexed d k` as well. -/
theorem erratum_sec4_ralph_small_primes :
    (Nat.Prime 2 ∧ nSumRalphFull 2 1 = 4 ∧ nSumMultiplexed 2 1 = 7 ∧
      nSumRalphFull 2 1 < nSumMultiplexed 2 1) ∧
    (Nat.Prime 3 ∧ nSumRalphFull 3 2 = 21 ∧ nSumMultiplexed 3 2 = 31 ∧
      nSumRalphFull 3 2 < nSumMultiplexed 3 2 ∧ nTotRalphFull 3 2 < nTotMultiplexed 3 2) ∧
    (Nat.Prime 5 ∧ nSumRalphFull 5 3 = 50 ∧ nSumMultiplexed 5 3 = 59 ∧
      nSumRalphFull 5 3 < nSumMultiplexed 5 3 ∧ nTotRalphFull 5 3 < nTotMultiplexed 5 3) ∧
    (Nat.Prime 7 ∧ nSumRalphFull 7 3 = 77 ∧ nSumMultiplexed 7 3 = 89 ∧
      nSumRalphFull 7 3 < nSumMultiplexed 7 3 ∧ nTotRalphFull 7 3 < nTotMultiplexed 7 3) := by
  have hc2 : conversionCXCountCircuit 2 1 = 0 := by
    rw [convCX_eq_fast8 (by decide) (by decide) (by decide)]; decide
  have hc3 : conversionCXCountCircuit 3 2 = 3 := by
    rw [convCX_eq_fast8 (by decide) (by decide) (by decide)]; decide
  have hc5 : conversionCXCountCircuit 5 3 = 9 := by
    rw [convCX_eq_fast8 (by decide) (by decide) (by decide)]; decide
  have hc7 : conversionCXCountCircuit 7 3 = 11 := by
    rw [convCX_eq_fast8 (by decide) (by decide) (by decide)]; decide
  simp only [nTotRalphFull_def, nTotMultiplexed_def, nSumRalphFull_def, nSumMultiplexed_def,
    hc2, hc3, hc5, hc7]; decide

/-- For every dimension `2 ≤ d ≤ 8` with `2 ^ (k - 1) < d ≤ 2 ^ k` (`k ∈ {1, 2, 3}`), the full
Ralph et al. model strictly beats quantum multiplexing: `nSumRalphFull d k < nSumMultiplexed d k`.
-/
theorem nSumRalphFull_lt_nSumMultiplexed_of_le_eight {d k : ℕ} (hd : 2 ≤ d) (hd8 : d ≤ 8)
    (hd1 : 2 ^ (k - 1) < d) (hd2 : d ≤ 2 ^ k) :
    nSumRalphFull d k < nSumMultiplexed d k := by
  have hk1 : 1 ≤ k := by
    by_contra hk0; have : k = 0 := by omega
    subst this; norm_num at hd2; omega
  have hk3 : k ≤ 3 := by
    by_contra hk4
    have : 8 ≤ 2 ^ (k - 1) :=
      le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  rw [nSumRalphFull_def, nSumMultiplexed_def]
  suffices rcaRalphCount k + checkIfRalph d k < rcaCXCount k + checkIfCXMultiplexed d k by omega
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
  · obtain rfl : d = 2 := by norm_num at hd1 hd2; omega
    decide
  · rcases (by norm_num at hd1 hd2; omega : d = 3 ∨ d = 4) with rfl | rfl <;> decide
  · rcases (by norm_num at hd1 hd2; omega : d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8) with
      rfl | rfl | rfl | rfl <;> decide

/-- **Full Ralph et al. Crossover Theorem (`k ≥ 4`)**: for every `k ≥ 4` and every `d` with
`2 ^ (k - 1) < d ≤ 2 ^ k`, quantum multiplexing strictly reduces the single-`SUM` gate count
below the full Ralph et al. model (`nSumMultiplexed d k < nSumRalphFull d k`), overcoming the
`9 * k - 6` ripple-carry Toffoli penalty via check-if gate savings. -/
theorem nSumMultiplexed_lt_nSumRalphFull_of_four_le {d k : ℕ} (hk : 4 ≤ k)
    (hd1 : 2 ^ (k - 1) < d) (hd2 : d ≤ 2 ^ k) :
    nSumMultiplexed d k < nSumRalphFull d k := by
  have hpow8 : 8 ≤ 2 ^ (k - 1) :=
    le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [nSumMultiplexed_def, nSumRalphFull_def, rcaCXCount_def, rcaRalphCount_def,
    checkIfCXMultiplexed_def, checkIfRalph_def, ck1XCount_def, ckXCountCircuit_def]
  by_cases hle : 2 * (d - 1) ≤ 2 ^ k
  · simp only [hle, ↓reduceIte, mul_zero, zero_add]
    have hsplit : (2 * k - 1) * (d - 2) = (d - 2) + (2 * k - 2) * (d - 2) := by
      rw [show 2 * k - 1 = 1 + (2 * k - 2) by omega, add_mul, one_mul]
    have hmul : (2 * k - 2) * 7 ≤ (2 * k - 2) * (d - 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  · simp only [hle, ↓reduceIte]
    by_cases hk5 : 5 ≤ k
    · have hpow16 : 16 ≤ 2 ^ (k - 1) :=
        le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega))
      set a := 2 * d - 2 ^ k - 1; set b := 2 ^ k - d
      have hsplit : (2 * k + 1) * a + (2 * k - 1) * b =
          (6 * a + b) + ((2 * k - 5) * a + (2 * k - 2) * b) := by
        rw [show 2 * k + 1 = 6 + (2 * k - 5) by omega,
          show 2 * k - 1 = 1 + (2 * k - 2) by omega, add_mul, add_mul, one_mul]; ring
      have hb_ge : (2 * k - 5) * b ≤ (2 * k - 2) * b := Nat.mul_le_mul_right b (by omega)
      have hsum_ge : (2 * k - 5) * 16 ≤ (2 * k - 5) * (a + b) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [mul_add] at hsum_ge; omega
    · obtain rfl : k = 4 := by omega
      norm_num at hd1 hd2 hle ⊢; omega

private lemma four_le_width_of_nine_le {d k : ℕ} (hd9 : 9 ≤ d) (hd2 : d ≤ 2 ^ k) : 4 ≤ k := by
  by_contra hk
  have : 2 ^ k ≤ 8 := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (by decide : 2 ^ 3 ≤ 8)
  omega

/-- **Universal Dominance over Full Ralph et al. (single-SUM, `d ≥ 9`)**: for every `d ≥ 9` with
`2 ^ (k - 1) < d ≤ 2 ^ k` (covering every prime `d ≥ 11`),
`nSumMultiplexed d k < nSumRalphFull d k`. -/
theorem nSumMultiplexed_lt_nSumRalphFull {d k : ℕ} (hd9 : 9 ≤ d) (hd1 : 2 ^ (k - 1) < d)
    (hd2 : d ≤ 2 ^ k) : nSumMultiplexed d k < nSumRalphFull d k :=
  nSumMultiplexed_lt_nSumRalphFull_of_four_le (four_le_width_of_nine_le hd9 hd2) hd1 hd2

/-- **Universal Dominance over Full Ralph et al. (full QRS encoder, `d ≥ 9`)**: for every `d ≥ 9`
with `2 ^ (k - 1) < d ≤ 2 ^ k` (covering every prime `d ≥ 11`),
`nTotMultiplexed d k < nTotRalphFull d k`. -/
theorem nTotMultiplexed_lt_nTotRalphFull {d k : ℕ} (hd9 : 9 ≤ d) (hd1 : 2 ^ (k - 1) < d)
    (hd2 : d ≤ 2 ^ k) : nTotMultiplexed d k < nTotRalphFull d k := by
  rw [nTotMultiplexed_def, nTotRalphFull_def]
  exact Nat.mul_lt_mul_of_pos_left (nSumMultiplexed_lt_nSumRalphFull hd9 hd1 hd2)
    (qrsEncoderSumCount_pos (by omega))

/-- **Exact Crossover Characterization (`d ≥ 2`)**: for every `d ≥ 2` with
`2 ^ (k - 1) < d ≤ 2 ^ k`, `nSumMultiplexed d k < nSumRalphFull d k ↔ 9 ≤ d`. -/
theorem nSumMultiplexed_lt_nSumRalphFull_iff {d k : ℕ} (hd : 2 ≤ d) (hd1 : 2 ^ (k - 1) < d)
    (hd2 : d ≤ 2 ^ k) : nSumMultiplexed d k < nSumRalphFull d k ↔ 9 ≤ d := by
  refine ⟨fun hlt ↦ ?_, fun hd9 ↦ nSumMultiplexed_lt_nSumRalphFull hd9 hd1 hd2⟩
  by_contra h9
  have := nSumRalphFull_lt_nSumMultiplexed_of_le_eight hd (by omega) hd1 hd2; omega

/-- **Exact Prime Crossover Characterization**: for every prime `d` with
`2 ^ (k - 1) < d ≤ 2 ^ k`, `nSumMultiplexed d k < nSumRalphFull d k ↔ 11 ≤ d`. -/
theorem nSumMultiplexed_lt_nSumRalphFull_prime_iff {d k : ℕ} (hp : Nat.Prime d)
    (hd1 : 2 ^ (k - 1) < d) (hd2 : d ≤ 2 ^ k) :
    nSumMultiplexed d k < nSumRalphFull d k ↔ 11 ≤ d := by
  rw [nSumMultiplexed_lt_nSumRalphFull_iff hp.two_le hd1 hd2]
  refine ⟨fun h9 ↦ ?_, fun h11 ↦ by omega⟩
  by_contra h11
  rcases (by omega : d = 9 ∨ d = 10) with rfl | rfl <;> exact absurd hp (by decide)

/-- Concrete prime evaluations immediately above the crossover (`d = 11` and `d = 13`, `k = 4`):
`nSumMultiplexed 11 4 = 131 < 146 = nSumRalphFull 11 4` and
`nSumMultiplexed 13 4 = 157 < 172 = nSumRalphFull 13 4`, together with
`nTotMultiplexed d 4 < nTotRalphFull d 4`. -/
theorem nSumMultiplexed_lt_nSumRalphFull_primes :
    (Nat.Prime 11 ∧ nSumMultiplexed 11 4 = 131 ∧ nSumRalphFull 11 4 = 146 ∧
      nSumMultiplexed 11 4 < nSumRalphFull 11 4 ∧ nTotMultiplexed 11 4 < nTotRalphFull 11 4) ∧
    (Nat.Prime 13 ∧ nSumMultiplexed 13 4 = 157 ∧ nSumRalphFull 13 4 = 172 ∧
      nSumMultiplexed 13 4 < nSumRalphFull 13 4 ∧ nTotMultiplexed 13 4 < nTotRalphFull 13 4) := by
  have hc11 : conversionCXCountCircuit 11 4 = 29 := by
    rw [convCX_eq_fast8 (by decide) (by decide) (by decide)]; decide
  have hc13 : conversionCXCountCircuit 13 4 = 33 := by
    rw [convCX_eq_fast8 (by decide) (by decide) (by decide)]; decide
  simp only [nTotRalphFull_def, nTotMultiplexed_def, nSumRalphFull_def, nSumMultiplexed_def,
    hc11, hc13]; decide

private lemma convCX_two_chunks {d k n1 n2 c1 c2 : ℕ} (hd : 1 ≤ d) (hk : k ≤ 8) (hd2 : d ≤ 2 ^ k)
    (hn : d - 1 = n1 + n2) (hc1 : fastConvChunk8 d (2 ^ k) 0 n1 0 = c1)
    (hc2 : fastConvChunk8 d (2 ^ k) n1 n2 0 = c2) :
    conversionCXCountCircuit d k = c1 + c2 := by
  have h := convCX_eq_fast8 hd hk hd2
  rw [hn, fastConvChunk8_add, fastConvChunk8_shift, zero_add, hc1, hc2] at h
  exact h

private lemma convCX_four_chunks {d k n1 n2 n3 n4 c1 c2 c3 c4 : ℕ} (hd : 1 ≤ d) (hk : k ≤ 8)
    (hd2 : d ≤ 2 ^ k) (hn : d - 1 = (n1 + n2) + (n3 + n4))
    (hc1 : fastConvChunk8 d (2 ^ k) 0 n1 0 = c1)
    (hc2 : fastConvChunk8 d (2 ^ k) n1 n2 0 = c2)
    (hc3 : fastConvChunk8 d (2 ^ k) (n1 + n2) n3 0 = c3)
    (hc4 : fastConvChunk8 d (2 ^ k) (n1 + n2 + n3) n4 0 = c4) :
    conversionCXCountCircuit d k = c1 + c2 + (c3 + c4) := by
  have h := convCX_eq_fast8 hd hk hd2
  rw [hn, fastConvChunk8_add, fastConvChunk8_add, fastConvChunk8_add, fastConvChunk8_shift,
    fastConvChunk8_shift, fastConvChunk8_shift] at h
  simp only [zero_add] at h
  rw [hc1, hc2, hc3, hc4, add_assoc] at h
  exact h

/-- **Figure 5(c) / Section 4 Ratio Jump Across Power-of-Two Thresholds**: across all six
power-of-two octave thresholds `2 ^ k` (`k = 2, 3, 4, 5, 6, 7`), the single-`SUM` reduction ratio
`nSumGeneral d k / nSumMultiplexed d k` jumps strictly upward across consecutive primes:
`(3, 2) → (5, 3)` (`36/31 < 128/59`), `(7, 3) → (11, 4)` (`322/89 < 696/131`),
`(13, 4) → (17, 5)` (`892/157 < 1212/147`), `(31, 5) → (37, 6)` (`3002/321 < 3922/331`),
`(61, 6) → (67, 7)` (`7412/629 < 8420/471`), and `(127, 7) → (131, 8)`
(`18498/1129 < 19496/811`), expressed as exact cross-multiplied strict inequalities in `ℕ`. -/
theorem nSumRatio_crossing_jumps :
    nSumGeneral 3 2 * nSumMultiplexed 5 3 < nSumGeneral 5 3 * nSumMultiplexed 3 2 ∧
    nSumGeneral 7 3 * nSumMultiplexed 11 4 < nSumGeneral 11 4 * nSumMultiplexed 7 3 ∧
    nSumGeneral 13 4 * nSumMultiplexed 17 5 < nSumGeneral 17 5 * nSumMultiplexed 13 4 ∧
    nSumGeneral 31 5 * nSumMultiplexed 37 6 < nSumGeneral 37 6 * nSumMultiplexed 31 5 ∧
    nSumGeneral 61 6 * nSumMultiplexed 67 7 < nSumGeneral 67 7 * nSumMultiplexed 61 6 ∧
    nSumGeneral 127 7 * nSumMultiplexed 131 8 < nSumGeneral 131 8 * nSumMultiplexed 127 7 := by
  have hc3 : conversionCXCountCircuit 3 2 = 3 := by
    rw [convCX_eq_fast8 (by decide) (by decide) (by decide)]; decide
  have hc5 : conversionCXCountCircuit 5 3 = 9 := by
    rw [convCX_eq_fast8 (by decide) (by decide) (by decide)]; decide
  have hc7 : conversionCXCountCircuit 7 3 = 11 := by
    rw [convCX_eq_fast8 (by decide) (by decide) (by decide)]; decide
  have hc11 : conversionCXCountCircuit 11 4 = 29 := by
    rw [convCX_eq_fast8 (by decide) (by decide) (by decide)]; decide
  have hc13 : conversionCXCountCircuit 13 4 = 33 := by
    rw [convCX_eq_fast8 (by decide) (by decide) (by decide)]; decide
  have hc17 : conversionCXCountCircuit 17 5 = 45 := by
    rw [convCX_eq_fast8 (by decide) (by decide) (by decide)]; decide
  have hc31 : conversionCXCountCircuit 31 5 = 30 + 29 :=
    convCX_two_chunks (n1 := 15) (n2 := 15) (by decide) (by decide) (by decide) rfl
      (by decide) (by decide)
  have hc37 : conversionCXCountCircuit 37 6 = 74 + 69 :=
    convCX_two_chunks (n1 := 18) (n2 := 18) (by decide) (by decide) (by decide) rfl
      (by decide) (by decide)
  have hc61 : conversionCXCountCircuit 61 6 = 89 + 88 :=
    convCX_two_chunks (n1 := 30) (n2 := 30) (by decide) (by decide) (by decide) rfl
      (by decide) (by decide)
  have hc67 : conversionCXCountCircuit 67 7 = 128 + 125 :=
    convCX_two_chunks (n1 := 33) (n2 := 33) (by decide) (by decide) (by decide) rfl
      (by decide) (by decide)
  have hc127 : conversionCXCountCircuit 127 7 = 63 + 61 + (64 + 63) :=
    convCX_four_chunks (n1 := 31) (n2 := 31) (n3 := 32) (n4 := 32) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  have hc131 : conversionCXCountCircuit 131 8 = 125 + 128 + (128 + 128) :=
    convCX_four_chunks (n1 := 32) (n2 := 32) (n3 := 33) (n4 := 33) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  simp only [nSumGeneral_def, nSumMultiplexed_def, hc3, hc5, hc7, hc11, hc13, hc17, hc31, hc37,
    hc61, hc67, hc127, hc131]
  decide

end NonMonotonicityAndRalph

end Papers.arxiv_2206_03712
