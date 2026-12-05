module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natasha Morrison, JD Nir, Sergey Norin, Paweł Rzążewski, and Alexandra Wesolek,
"Every graph is eventually Turán-good", arXiv:2208.08499, https://arxiv.org/abs/2208.08499
(J. Combin. Theory Ser. B, 2023-09-01, DOI https://doi.org/10.1016/j.jctb.2023.06.004).
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by or affiliation with the original authors or copyright holders is implied.
See README.md. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.TuranGood
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.NormNum

/-!
# Source Statement Discrepancies and Counterexamples (`arXiv:2208.08499`)

This module records formal counterexamples for two compiled statements in `turangood.tex`
(`arXiv:2208.08499`) whose hypotheses omit a side condition needed for the stated inequality or
asymptotic form:

1. **Theorem 1.1 (Erdős–Stone–Simonovits multiplicative form, lines 79–82)**: states
   `ex(n, K_2, H) = (1 + o(1)) e(T_{k-1}(n))` for all `k ≥ 2`, which fails at `k = 2` (for
   example, `H = C_4` has chromatic number `2`, `e(T_1(n)) = 0`, yet `K_{1, n-1}` is `C_4`-free
   with `n - 1` edges). The repaired multiplicative form `SimpleGraph.erdos_stone_simonovits`
   (`3 ≤ k`, matching the preceding prose) and the quadratic error form
   `SimpleGraph.erdos_stone_simonovits_isLittleO_sq` (`2 ≤ k`) are proved in
   `PaperLib.Combinatorics.ExtremalGraphTheory.TuranGood`.
2. **Claim `\label{clm:xyp}` (lines 211–214)**: states `(1 - x)(1 - y)^p ≥ 1 - x - p y` for
   all `x, y ≥ 0` and integer `p ≥ 0`, which fails when `y > 1` (for example, `x = 0, y = 4,
   p = 3` gives `-27 < -11`). Adding `y ≤ 1` (satisfied in all applications in the paper, where
   `y = 2δ ≤ 1/2`) repairs the claim in `Papers.arxiv_2208_08499.one_sub_mul_one_sub_pow_ge`
   (`Papers.arxiv_2208_08499.Rebalance`).

## Main declarations

* `Papers.arxiv_2208_08499.erdos_stone_simonovits_counterexample_cycleGraph_four`:
  `χ(C_4) = 2` while `ex(n, K_2, C_4) - e(T_1(n))` is not `o(e(T_1(n)))`.
* `Papers.arxiv_2208_08499.claim_xyp_counterexample`: explicit counterexample
  `x = 0, y = 4, p = 3`.

## Source correspondence

Corresponds to `turangood.tex` (`arXiv:2208.08499`):
* Lines 79–82 (Theorem 1.1):
  `Papers.arxiv_2208_08499.erdos_stone_simonovits_counterexample_cycleGraph_four`
  (counterexample), `SimpleGraph.erdos_stone_simonovits` and
  `SimpleGraph.erdos_stone_simonovits_isLittleO_sq` (sharp repaired forms).
* Lines 211–214: `Papers.arxiv_2208_08499.claim_xyp_counterexample`
  (counterexample), `Papers.arxiv_2208_08499.one_sub_mul_one_sub_pow_ge`
  (sharp repaired form).

## Source notes

See `Papers/arxiv_2208_08499/README.md` (`## Formalization Notes`) for full mathematical discussion.
-/

public section

namespace Papers.arxiv_2208_08499

open Filter SimpleGraph
open scoped Asymptotics

/-! ### 1. Erdős–Stone–Simonovits at `k = 2` (`turangood.tex`, lines 79–82) -/

/-- **Counterexample to the `k = 2` case of the multiplicative Erdős–Stone–Simonovits statement.**
The `4`-cycle `cycleGraph 4` has chromatic number `2`, while `T_{n, 1}` is edgeless (`e = 0`) and
`K_{1, n - 1}` is `C_4`-free with `n - 1 ≥ 1` edges, so `ex(n, K_2, C_4) - e(T_1(n))` is not
`o(e(T_1(n)))`. -/
theorem erdos_stone_simonovits_counterexample_cycleGraph_four :
    (cycleGraph 4).chromaticNumber = (2 : ℕ) ∧
      ¬ ((fun n : ℕ ↦
            (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 2)) (cycleGraph 4) : ℝ) -
              ((turanGraph n (2 - 1)).edgeFinset.card : ℝ)) =o[atTop]
          (fun n : ℕ ↦ ((turanGraph n (2 - 1)).edgeFinset.card : ℝ))) := by
  refine ⟨by
    simpa only [Nat.cast_ofNat] using
      chromaticNumber_cycleGraph_of_even 4 (by decide) (by decide), ?_⟩
  intro ho
  classical
  rw [Asymptotics.isLittleO_iff] at ho
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ho (by norm_num : (0 : ℝ) < 1))
  let n : ℕ := max N 2
  have hnN : N ≤ n := le_max_left N 2
  have hn2 : 2 ≤ n := le_max_right N 2
  have hspec := hN n hnN
  have ht1 : (turanGraph n (2 - 1)).edgeFinset.card = 0 := by
    simp [turanGraph_one]
  let star := completeBipartiteGraph (Fin 1) (Fin (n - 1))
  have hfree : (cycleGraph 4).Free star := by
    simpa only [Nat.mul_two] using
      free_cycleGraph_two_mul_completeBipartiteGraph_fin (a := 1) (b := n - 1) (k := 2)
        (by decide)
  have hcardV : Fintype.card (Fin 1 ⊕ Fin (n - 1)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have hadj0 : star.Adj (.inl 0) (.inr ⟨0, by omega⟩) := by simp [star]
  have hcopy_pos : 1 ≤ star.copyCount (⊤ : SimpleGraph (Fin 2)) := by
    rw [copyCount_top_fin_two]
    exact Finset.card_pos.mpr ⟨s(.inl 0, .inr ⟨0, by omega⟩), mem_edgeFinset.mpr hadj0⟩
  have hex_ge : 1 ≤ generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 2)) (cycleGraph 4) :=
    hcopy_pos.trans (copyCount_le_generalizedExtremalNumber hcardV hfree)
  have hex_r :
      (1 : ℝ) ≤ (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 2)) (cycleGraph 4) : ℝ) := by
    exact_mod_cast hex_ge
  rw [ht1] at hspec
  simp only [Nat.cast_zero, sub_zero, norm_zero, mul_zero, norm_le_zero_iff] at hspec
  linarith

/-! ### 2. Multiplicative Bernoulli Inequality Without `y ≤ 1` (`turangood.tex`, lines 211–214) -/

/-- **Counterexample to the multiplicative Bernoulli inequality without `y ≤ 1`.** Taking
`x = 0`, `y = 4`, `p = 3` satisfies `0 ≤ x, 0 ≤ y` while
`(1 - x)(1 - y)^p = -27 < -11 = 1 - x - p y`. -/
theorem claim_xyp_counterexample :
    ∃ (x y : ℝ) (p : ℕ), 0 ≤ x ∧ 0 ≤ y ∧ (1 - x) * (1 - y) ^ p < 1 - x - (p : ℝ) * y :=
  ⟨0, 4, 3, by norm_num, by norm_num, by norm_num⟩

end Papers.arxiv_2208_08499
