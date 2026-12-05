module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Bao Liu, Ya-Qian Zheng, Xin-Bei Peng,
   "The statistical analysis for Sombor indices in a random polygonal chain networks",
   arXiv:2210.12726 (v1), https://arxiv.org/abs/2210.12726. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12726.RandomChain

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Applications to Specific Random Polygonal Chains (`Section 5`)

This module formalizes Section 5 (`Theorems 5.1–5.4`, Figures 3–6) of `arXiv:2210.12726v1`,
specializing the general polygonal chain results to:
1. Random generalized polyomino chains `GPC_n` (`l = 4`, `k = 2`, `Theorem 5.1`).
2. Random pentachains `P_n` (`l = 5`, `k = 2`, `Theorem 5.2`).
3. Random polyphenyl chains `PPC_n` (`l = 6`, `k = 3`, `Theorem 5.3`).
4. Random cyclooctane chains `COC_n` (`l = 8`, `k = 4`, `Theorem 5.4`).

## Main declarations

* `Papers.arxiv_2210_12726.generalSomborIndex_polyominoChain`,
  `Papers.arxiv_2210_12726.integral_and_variance_generalSomborIndex_polyominoChain`
  (`Theorem 5.1`).
* `Papers.arxiv_2210_12726.generalSomborIndex_pentachain`,
  `Papers.arxiv_2210_12726.integral_and_variance_generalSomborIndex_pentachain` (`Theorem 5.2`).
* `Papers.arxiv_2210_12726.generalSomborIndex_polyphenylChain`,
  `Papers.arxiv_2210_12726.integral_and_variance_generalSomborIndex_polyphenylChain`
  (`Theorem 5.3`).
* `Papers.arxiv_2210_12726.generalSomborIndex_cyclooctaneChain`,
  `Papers.arxiv_2210_12726.integral_and_variance_generalSomborIndex_cyclooctaneChain`
  (`Theorem 5.4`).

## Source correspondence

`test.tex` (`arXiv:2210.12726v1`), Section 5:
* Lines 546–577: `generalSomborIndex_polyominoChain` and
  `integral_and_variance_generalSomborIndex_polyominoChain` (`Theorem 5.1`).
* Lines 582–611: `generalSomborIndex_pentachain` and
  `integral_and_variance_generalSomborIndex_pentachain` (`Theorem 5.2`).
* Lines 613–635: `generalSomborIndex_polyphenylChain` and
  `integral_and_variance_generalSomborIndex_polyphenylChain` (`Theorem 5.3`).
* Lines 646–668: `generalSomborIndex_cyclooctaneChain` and
  `integral_and_variance_generalSomborIndex_cyclooctaneChain` (`Theorem 5.4`).

## Formalization Notes

In `arXiv:2210.12726v1`, the display formulas in Section 5 contain several algebraic typos
(e.g. omitting `√2 |3 - a|` from `A(a)` in `GPC_n`, `PPC_n`, and `COC_n`; misprinting `C(a)` and
`B(5, a)` in `P_n`; and misprinting the constant/variance terms in Theorems 5.1–5.4); all theorems
here establish the exact corrected identities.
-/

@[expose] public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2210_12726

/-! ### 1. Generalized Polyomino Chain `GPC_n` (`l = 4`, `Theorem 5.1`) -/

/-- Exact general Sombor index of a deterministic polyomino chain `GPC_n` (`l = 4`, `n ≥ 2`). -/
theorem generalSomborIndex_polyominoChain (n : ℕ) (hn : 2 ≤ n)
    (ω : Fin (n - 2) → Fin 2) (a : ℝ) :
    (polygonalChainGraph 4 n (by omega) ω).shiftedSomborIndex a =
      slopeCoeffA a * (typeOneCount ω : ℝ) +
        (somborWeight33 a + 4 * somborWeight23 a) * (n : ℝ) +
        constCoeffC a := by
  rw [shiftedSomborIndex_polygonalChainGraph 4 n (by omega) hn ω a, linearCoeffB_def,
    typeOneCount_def]
  norm_num only [Nat.reduceSub, Nat.cast_zero, Fin.zero_eta]
  ring

/-- **Theorem 5.1**: exact expectation and variance of `SO_a(GPC_n)` for a random generalized
polyomino chain (`l = 4`, `n ≥ 2`, `p : StdSimplex NNReal (Fin 2)`). -/
theorem integral_and_variance_generalSomborIndex_polyominoChain (n : ℕ) (hn : 2 ≤ n)
    (p : StdSimplex NNReal (Fin 2)) (a : ℝ) :
    (∫ ω, (polygonalChainGraph 4 n (by omega) ω).shiftedSomborIndex a ∂randomChainMeasure n p =
      (Real.sqrt 2 * (p.weights 0 : ℝ) * |2 - a| +
        Real.sqrt 2 * (1 + (p.weights 0 : ℝ)) * |3 - a| +
        (4 - 2 * (p.weights 0 : ℝ)) * somborWeight23 a) * (n : ℝ) +
      ((4 - 2 * (p.weights 0 : ℝ)) * Real.sqrt 2 * |2 - a| -
        (1 + 2 * (p.weights 0 : ℝ)) * Real.sqrt 2 * |3 - a| +
        (4 * (p.weights 0 : ℝ) - 4) * somborWeight23 a)) ∧
    (Var[fun ω ↦ (polygonalChainGraph 4 n (by omega) ω).shiftedSomborIndex a;
        randomChainMeasure n p] =
      (slopeCoeffA a) ^ 2 * ((n - 2 : ℕ) : ℝ) *
        (p.weights 0 : ℝ) * (1 - (p.weights 0 : ℝ))) := by
  rw [integral_generalSomborIndex_randomChain_eq 4 n (by omega) hn p a,
    variance_generalSomborIndex_randomChain_eq 4 n (by omega) hn p a,
    slopeCoeffA_def, linearCoeffB_def, constCoeffC_def, somborWeight22_def, somborWeight33_def]
  norm_num only [Nat.reduceSub, Nat.cast_zero, Fin.zero_eta]
  exact ⟨by ring, trivial⟩

/-! ### 2. Random Pentachain `P_n` (`l = 5`, `Theorem 5.2`) -/

/-- Exact general Sombor index of a deterministic pentachain `P_n` (`l = 5`, `n ≥ 2`). -/
theorem generalSomborIndex_pentachain (n : ℕ) (hn : 2 ≤ n)
    (ω : Fin (n - 2) → Fin 2) (a : ℝ) :
    (polygonalChainGraph 5 n (by omega) ω).shiftedSomborIndex a =
      slopeCoeffA a * (typeOneCount ω : ℝ) +
        (somborWeight22 a + somborWeight33 a + 4 * somborWeight23 a) * (n : ℝ) +
        constCoeffC a := by
  rw [shiftedSomborIndex_polygonalChainGraph 5 n (by omega) hn ω a, linearCoeffB_def,
    typeOneCount_def]
  norm_num only [Nat.reduceSub, Nat.cast_one, Fin.zero_eta]
  ring

/-- **Theorem 5.2**: exact expectation and variance of `SO_a(P_n)` for a random pentachain
(`l = 5`, `n ≥ 2`, `p : StdSimplex NNReal (Fin 2)`). -/
theorem integral_and_variance_generalSomborIndex_pentachain (n : ℕ) (hn : 2 ≤ n)
    (p : StdSimplex NNReal (Fin 2)) (a : ℝ) :
    (∫ ω, (polygonalChainGraph 5 n (by omega) ω).shiftedSomborIndex a ∂randomChainMeasure n p =
      (Real.sqrt 2 * (1 + (p.weights 0 : ℝ)) * |2 - a| +
        Real.sqrt 2 * (1 + (p.weights 0 : ℝ)) * |3 - a| +
        (4 - 2 * (p.weights 0 : ℝ)) * somborWeight23 a) * (n : ℝ) +
      ((4 - 2 * (p.weights 0 : ℝ)) * Real.sqrt 2 * |2 - a| -
        (1 + 2 * (p.weights 0 : ℝ)) * Real.sqrt 2 * |3 - a| +
        (4 * (p.weights 0 : ℝ) - 4) * somborWeight23 a)) ∧
    (Var[fun ω ↦ (polygonalChainGraph 5 n (by omega) ω).shiftedSomborIndex a;
        randomChainMeasure n p] =
      (slopeCoeffA a) ^ 2 * ((n - 2 : ℕ) : ℝ) *
        (p.weights 0 : ℝ) * (1 - (p.weights 0 : ℝ))) := by
  rw [integral_generalSomborIndex_randomChain_eq 5 n (by omega) hn p a,
    variance_generalSomborIndex_randomChain_eq 5 n (by omega) hn p a,
    slopeCoeffA_def, linearCoeffB_def, constCoeffC_def, somborWeight22_def, somborWeight33_def]
  norm_num only [Nat.reduceSub, Nat.cast_one, Fin.zero_eta]
  exact ⟨by ring, trivial⟩

/-! ### 3. Random Polyphenyl Chain `PPC_n` (`l = 6`, `Theorem 5.3`) -/

/-- Exact general Sombor index of a deterministic polyphenyl chain `PPC_n` (`l = 6`, `n ≥ 2`). -/
theorem generalSomborIndex_polyphenylChain (n : ℕ) (hn : 2 ≤ n)
    (ω : Fin (n - 2) → Fin 3) (a : ℝ) :
    (polygonalChainGraph 6 n (by omega) ω).shiftedSomborIndex a =
      slopeCoeffA a * (typeOneCount ω : ℝ) +
        (2 * somborWeight22 a + somborWeight33 a + 4 * somborWeight23 a) * (n : ℝ) +
        constCoeffC a := by
  rw [shiftedSomborIndex_polygonalChainGraph 6 n (by omega) hn ω a, linearCoeffB_def,
    typeOneCount_def]
  norm_num only [Nat.reduceSub, Nat.cast_ofNat, Fin.zero_eta]
  ring

/-- **Theorem 5.3**: exact expectation and variance of `SO_a(PPC_n)` for a random polyphenyl chain
(`l = 6`, `n ≥ 2`, `p : StdSimplex NNReal (Fin 3)`). -/
theorem integral_and_variance_generalSomborIndex_polyphenylChain (n : ℕ) (hn : 2 ≤ n)
    (p : StdSimplex NNReal (Fin 3)) (a : ℝ) :
    (∫ ω, (polygonalChainGraph 6 n (by omega) ω).shiftedSomborIndex a ∂randomChainMeasure n p =
      (Real.sqrt 2 * (2 + (p.weights 0 : ℝ)) * |2 - a| +
        Real.sqrt 2 * (1 + (p.weights 0 : ℝ)) * |3 - a| +
        (4 - 2 * (p.weights 0 : ℝ)) * somborWeight23 a) * (n : ℝ) +
      ((4 - 2 * (p.weights 0 : ℝ)) * Real.sqrt 2 * |2 - a| -
        (1 + 2 * (p.weights 0 : ℝ)) * Real.sqrt 2 * |3 - a| +
        (4 * (p.weights 0 : ℝ) - 4) * somborWeight23 a)) ∧
    (Var[fun ω ↦ (polygonalChainGraph 6 n (by omega) ω).shiftedSomborIndex a;
        randomChainMeasure n p] =
      (slopeCoeffA a) ^ 2 * ((n - 2 : ℕ) : ℝ) *
        (p.weights 0 : ℝ) * (1 - (p.weights 0 : ℝ))) := by
  rw [integral_generalSomborIndex_randomChain_eq 6 n (by omega) hn p a,
    variance_generalSomborIndex_randomChain_eq 6 n (by omega) hn p a,
    slopeCoeffA_def, linearCoeffB_def, constCoeffC_def, somborWeight22_def, somborWeight33_def]
  norm_num only [Nat.reduceSub, Nat.cast_ofNat, Fin.zero_eta]
  exact ⟨by ring, trivial⟩

/-! ### 4. Random Cyclooctane Chain `COC_n` (`l = 8`, `Theorem 5.4`) -/

/-- Exact general Sombor index of a deterministic cyclooctane chain `COC_n` (`l = 8`, `n ≥ 2`). -/
theorem generalSomborIndex_cyclooctaneChain (n : ℕ) (hn : 2 ≤ n)
    (ω : Fin (n - 2) → Fin 4) (a : ℝ) :
    (polygonalChainGraph 8 n (by omega) ω).shiftedSomborIndex a =
      slopeCoeffA a * (typeOneCount ω : ℝ) +
        (4 * somborWeight22 a + somborWeight33 a + 4 * somborWeight23 a) * (n : ℝ) +
        constCoeffC a := by
  rw [shiftedSomborIndex_polygonalChainGraph 8 n (by omega) hn ω a, linearCoeffB_def,
    typeOneCount_def]
  norm_num only [Nat.reduceSub, Nat.cast_ofNat, Fin.zero_eta]
  ring

/-- **Theorem 5.4**: exact expectation and variance of `SO_a(COC_n)` for a random cyclooctane chain
(`l = 8`, `n ≥ 2`, `p : StdSimplex NNReal (Fin 4)`). -/
theorem integral_and_variance_generalSomborIndex_cyclooctaneChain (n : ℕ) (hn : 2 ≤ n)
    (p : StdSimplex NNReal (Fin 4)) (a : ℝ) :
    (∫ ω, (polygonalChainGraph 8 n (by omega) ω).shiftedSomborIndex a ∂randomChainMeasure n p =
      (Real.sqrt 2 * (4 + (p.weights 0 : ℝ)) * |2 - a| +
        Real.sqrt 2 * (1 + (p.weights 0 : ℝ)) * |3 - a| +
        (4 - 2 * (p.weights 0 : ℝ)) * somborWeight23 a) * (n : ℝ) +
      ((4 - 2 * (p.weights 0 : ℝ)) * Real.sqrt 2 * |2 - a| -
        (1 + 2 * (p.weights 0 : ℝ)) * Real.sqrt 2 * |3 - a| +
        (4 * (p.weights 0 : ℝ) - 4) * somborWeight23 a)) ∧
    (Var[fun ω ↦ (polygonalChainGraph 8 n (by omega) ω).shiftedSomborIndex a;
        randomChainMeasure n p] =
      (slopeCoeffA a) ^ 2 * ((n - 2 : ℕ) : ℝ) *
        (p.weights 0 : ℝ) * (1 - (p.weights 0 : ℝ))) := by
  rw [integral_generalSomborIndex_randomChain_eq 8 n (by omega) hn p a,
    variance_generalSomborIndex_randomChain_eq 8 n (by omega) hn p a,
    slopeCoeffA_def, linearCoeffB_def, constCoeffC_def, somborWeight22_def, somborWeight33_def]
  norm_num only [Nat.reduceSub, Nat.cast_ofNat, Fin.zero_eta]
  exact ⟨by ring, trivial⟩

end Papers.arxiv_2210_12726
