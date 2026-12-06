module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunok Bae, Soojoon Lee, "Recursive QAOA
   outperforms the original QAOA for the MAX-CUT problem on complete graphs", arXiv:2211.15832,
   https://arxiv.org/abs/2211.15832, DOI: https://doi.org/10.1007/s11128-024-04286-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_15832.Defs
public import Papers.arxiv_2211_15832.QAOABound
public import Papers.arxiv_2211_15832.QuantumExpectation
public import Papers.arxiv_2211_15832.RQAOA

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem: RQAOA₁ Outperforms QAOA₁ on Complete Graphs `K_{2n}`

This module combines the exact quantum expectation formulas (`QuantumExpectation.lean`), the
level-1 RQAOA exactness proof (`RQAOA.lean`), and the analytic upper bound (`QAOABound.lean`)
to prove Theorem 1 of Eunok Bae and Soojoon Lee, "Recursive QAOA outperforms the original QAOA
for the MAX-CUT problem on complete graphs" (`arXiv:2211.15832`,
`main.tex:186-195`):

- `qaoa1ApproxRatio_complete_even_lt_sharp`: for every `n ≥ 2`, the approximation ratio of
  QAOA₁ on `K_{2n}` is strictly less than `1 - 1 / (2n(4n - 1)) < 1 - 1 / (8n^2) < 1`.
- `theorem_1_part2_qaoa1_lt_one` and `theorem_1_part2_qaoa1_bound`: Part 2 of Theorem 1
  (`main.tex:190-193`).
- `theorem_1_rqaoa1_outperforms_qaoa1`: the complete unified Theorem 1 (`main.tex:186-195`).
- Concrete non-vacuity witnesses on `K_4` and `K_8` (`witness_complete_four_and_eight`) and
  exact witnesses for the proof-text clarifications noted in `README.md`.
-/

public section

namespace Papers.arxiv_2211_15832

/-! ### Part 2: Level-1 QAOA Approximation Ratio Upper Bounds -/

/-- Sharp level-1 QAOA approximation ratio bound on `K_{2n}` for all `n ≥ 2` (`main.tex:415-420`):
`qaoa1ApproxRatio K_{2n} < 1 - 1 / (2n(4n - 1)) < 1 - 1 / (8n^2)`. -/
theorem qaoa1ApproxRatio_complete_even_lt_sharp (n : ℕ) (hn : 2 ≤ n) :
    qaoa1ApproxRatio (⊤ : SimpleGraph (Fin (2 * n))) <
      1 - 1 / (2 * (n : ℝ) * (4 * (n : ℝ) - 1)) ∧
    1 - 1 / (2 * (n : ℝ) * (4 * (n : ℝ) - 1)) < 1 - 1 / (8 * (n : ℝ) ^ 2) := by
  have hm1 : 1 ≤ n := by omega
  have hopt_ex : ∃ γ β : ℝ,
      IsQAOA1Optimal (IsingHamiltonian.maxCut (⊤ : SimpleGraph (Fin (2 * n)))) γ β := by
    rw [maxCut_top_eq_cliqueOn]
    exact exists_isQAOA1Optimal_cliqueOn_even Finset.univ _ hm1 (by simp [Fintype.card_fin])
  obtain ⟨γ, β, hopt⟩ := hopt_ex
  rw [qaoa1ApproxRatio_eq_div, qaoa1OptValue_eq_of_isQAOA1Optimal hopt,
    qaoa1Expect_maxCut_complete_even, maxCutOpt_complete_even]
  have hnpos : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hratio_eq : (n : ℝ) * (2 * (n : ℝ) - 1) * (1 / 2 + edgeSurplus n γ β) / (n : ℝ) ^ 2 =
      ((2 * (n : ℝ) - 1) / (n : ℝ)) * (1 / 2 + edgeSurplus n γ β) := by
    have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
    field_simp
  rw [hratio_eq]
  exact ratio_bound_of_edgeSurplus hn γ β

/-- **Theorem 1, Part 2 (first clause)** (`main.tex:190`): For every `n ≥ 2`, the approximation
ratio of QAOA₁ for MAX-CUT on `K_{2n}` is strictly less than `1`. -/
theorem theorem_1_part2_qaoa1_lt_one (n : ℕ) (hn : 2 ≤ n) :
    qaoa1ApproxRatio (⊤ : SimpleGraph (Fin (2 * n))) < 1 := by
  have h := qaoa1ApproxRatio_complete_even_lt_sharp n hn
  have hpos : (0 : ℝ) < 1 / (8 * (n : ℝ) ^ 2) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  linarith

/-- **Theorem 1, Part 2 (second clause)** (`main.tex:191-193`): For every `n ≥ 2` (and hence in
particular for `n ≥ 4`), the approximation ratio of QAOA₁ for MAX-CUT on `K_{2n}` is strictly
less than `1 - 1 / (8n^2)`. -/
theorem theorem_1_part2_qaoa1_bound (n : ℕ) (hn : 2 ≤ n) :
    qaoa1ApproxRatio (⊤ : SimpleGraph (Fin (2 * n))) < 1 - 1 / (8 * (n : ℝ) ^ 2) := by
  have h := qaoa1ApproxRatio_complete_even_lt_sharp n hn
  linarith

/-! ### Unified Theorem 1 -/

/-- **Theorem 1** (`main.tex:186-195`):
Let `K_{2n}` be the complete graph on `2n` vertices for `n ≥ 2`, with MAX-CUT problem Hamiltonian
`H_C = (1/2) ∑_{(i,j) ∈ E} (I - Z_i Z_j)`. Then:
1. For every stopping threshold `nc : ℕ`, a valid RQAOA₁ execution exists and every valid RQAOA₁
   execution achieves the exact approximation ratio `1`.
2. The approximation ratio of QAOA₁ is strictly less than `1`, and in particular it is strictly
   less than `1 - 1 / (8n^2)` for all `n ≥ 2` (hence for `n ≥ 4`). -/
theorem theorem_1_rqaoa1_outperforms_qaoa1 (n : ℕ) (hn : 2 ≤ n) :
    (∀ nc : ℕ,
      (∃ b : Fin (2 * n) → Bool,
        IsRQAOA1Output (IsingHamiltonian.maxCut (⊤ : SimpleGraph (Fin (2 * n)))) nc b) ∧
      (∀ b : Fin (2 * n) → Bool,
        IsRQAOA1Output (IsingHamiltonian.maxCut (⊤ : SimpleGraph (Fin (2 * n)))) nc b →
        maxCutCost (⊤ : SimpleGraph (Fin (2 * n))) b /
          maxCutOpt (⊤ : SimpleGraph (Fin (2 * n))) = 1)) ∧
    qaoa1ApproxRatio (⊤ : SimpleGraph (Fin (2 * n))) < 1 ∧
    qaoa1ApproxRatio (⊤ : SimpleGraph (Fin (2 * n))) < 1 - 1 / (8 * (n : ℝ) ^ 2) := by
  refine ⟨fun nc ↦ ⟨exists_isRQAOA1Output_complete_even n hn nc,
    fun b hb ↦ rqaoa1_approxRatio_eq_one n hn nc hb⟩,
    theorem_1_part2_qaoa1_lt_one n hn,
    theorem_1_part2_qaoa1_bound n hn⟩

/-! ### Non-Vacuity Witnesses and Proof-Text Clarifications -/

/-- Concrete intended-domain non-vacuity witness on `K_4` (`n = 2`) and `K_8` (`n = 4`) with
threshold `nc = 2`: exact classical optima, valid RQAOA₁ executions attaining ratio `1`, and
strict QAOA₁ suboptimality. -/
theorem witness_complete_four_and_eight :
    maxCutOpt (⊤ : SimpleGraph (Fin (2 * 2))) = 4 ∧
    maxCutOpt (⊤ : SimpleGraph (Fin (2 * 4))) = 16 ∧
    (∃ b : Fin (2 * 2) → Bool,
      IsRQAOA1Output (IsingHamiltonian.maxCut (⊤ : SimpleGraph (Fin (2 * 2)))) 2 b ∧
      maxCutCost (⊤ : SimpleGraph (Fin (2 * 2))) b /
        maxCutOpt (⊤ : SimpleGraph (Fin (2 * 2))) = 1) ∧
    (∃ b : Fin (2 * 4) → Bool,
      IsRQAOA1Output (IsingHamiltonian.maxCut (⊤ : SimpleGraph (Fin (2 * 4)))) 2 b ∧
      maxCutCost (⊤ : SimpleGraph (Fin (2 * 4))) b /
        maxCutOpt (⊤ : SimpleGraph (Fin (2 * 4))) = 1) ∧
    qaoa1ApproxRatio (⊤ : SimpleGraph (Fin (2 * 2))) < 1 ∧
    qaoa1ApproxRatio (⊤ : SimpleGraph (Fin (2 * 4))) < 1 - 1 / 128 := by
  obtain ⟨b4, hb4⟩ := exists_isRQAOA1Output_complete_even 2 (by omega) 2
  obtain ⟨b8, hb8⟩ := exists_isRQAOA1Output_complete_even 4 (by omega) 2
  refine ⟨by rw [maxCutOpt_complete_even]; norm_num,
    by rw [maxCutOpt_complete_even]; norm_num,
    ⟨b4, hb4, rqaoa1_approxRatio_eq_one 2 (by omega) 2 hb4⟩,
    ⟨b8, hb8, rqaoa1_approxRatio_eq_one 4 (by omega) 2 hb8⟩,
    theorem_1_part2_qaoa1_lt_one 2 (by omega), ?_⟩
  have h8 := theorem_1_part2_qaoa1_bound 4 (by omega)
  norm_num at h8
  linarith

/-- Witness for the proof-text clarification of `main.tex:212-215`: on `K_4` (`n = 2`) at
`γ = π / 4`, `β = π / 8`, the true correlation `M_{0,1} = ⟨ψ_1| Z_0 Z_1 |ψ_1⟩` is strictly
negative (`-(√2 - 1) / 4`), whereas the printed intermediate display in `main.tex:212` equals
`-M_{0,1} / 2 = (√2 - 1) / 8 > 0`. -/
theorem proof_note_edgeCorr_K4_witness :
    let H := IsingHamiltonian.maxCut (⊤ : SimpleGraph (Fin (2 * 2)))
    qaoa1EdgeCorr H (Real.pi / 4) (Real.pi / 8) 0 1 = -(Real.sqrt 2 / 4) + 1 / 4 ∧
    qaoa1EdgeCorr H (Real.pi / 4) (Real.pi / 8) 0 1 < 0 ∧
    (1 / 4 : ℝ) * (Real.sin (4 * (Real.pi / 8)) * Real.sin (Real.pi / 4) *
        (2 * Real.cos (Real.pi / 4) ^ (2 * 2 - 2)) -
      Real.sin (2 * (Real.pi / 8)) ^ 2 * (1 - Real.cos (2 * (Real.pi / 4)) ^ (2 * 2 - 2))) ≠
      qaoa1EdgeCorr H (Real.pi / 4) (Real.pi / 8) 0 1 := by
  intro H
  have hcorr : qaoa1EdgeCorr H (Real.pi / 4) (Real.pi / 8) 0 1 = -(Real.sqrt 2 / 4) + 1 / 4 := by
    dsimp only [H]
    rw [maxCut_top_eq_cliqueOn,
      qaoa1EdgeCorr_cliqueOn_mem Finset.univ _ (Real.pi / 4) (Real.pi / 8)
        (by decide : (0 : Fin (2 * 2)) ≠ 1) (Finset.mem_univ _) (Finset.mem_univ _)]
    have hcard : (Finset.univ : Finset (Fin (2 * 2))).card - 2 = 2 := by decide
    rw [hcard]
    have h4 : 4 * (Real.pi / 8) = Real.pi / 2 := by ring
    have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    have hg2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [h4, h2, hg2, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi_div_four,
      Real.cos_pi_div_four]
    have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsq]
    ring
  have hlt : -(Real.sqrt 2 / 4) + 1 / 4 < 0 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  refine ⟨hcorr, hcorr ▸ hlt, ?_⟩
  rw [hcorr]
  have h4 : 4 * (Real.pi / 8) = Real.pi / 2 := by ring
  have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  have hg2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [h4, h2, hg2, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi_div_four,
    Real.cos_pi_div_four]
  have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hexp : 2 * 2 - 2 = 2 := by decide
  rw [hexp, hsq]
  linarith

/-- Witness for the proof-text clarification of `main.tex:492`: `g(0) = g(1) = 4 / (4n - 1)^2`
rather than `1 / (4n - 1)^2` (illustrated at `n = 4`). -/
theorem proof_note_auxPolyG_zero_witness :
    auxPolyG 4 0 = 4 / 225 ∧ auxPolyG 4 0 ≠ 1 / 225 := by
  rw [auxPolyG_zero 4 (by omega)]
  norm_num

end Papers.arxiv_2211_15832
