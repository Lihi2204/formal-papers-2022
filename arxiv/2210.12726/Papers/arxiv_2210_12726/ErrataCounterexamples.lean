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

public import Papers.arxiv_2210_12726.Asymptotics

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Concrete Counterexamples to Formula Typos in `arXiv:2210.12726v1`

This module provides compiling Lean disproofs on genuine canonical carriers (`polygonalChainGraph`,
`randomChainMeasure`, `StdSimplex`, and `ProbabilityTheory.binomial`) for the algebraic and
display typos identified in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2210_12726.counterexample_corollary_3_2`: disproof of the printed `SO(PC_n)`
  coefficients in `Corollary 3.2` (`test.tex`, line 305) on `polygonalChainGraph 5 3`.
* `Papers.arxiv_2210_12726.counterexample_corollary_3_3`: disproof of the printed `SO(PC_n)`
  coefficients in `Corollary 3.3` (`test.tex`, line 356) on `polygonalChainGraph 4 3`.
* `Papers.arxiv_2210_12726.counterexample_theorem_4_1_variance`: disproof of the printed
  variance formula in `Theorem 4.1` (`test.tex`, line 404) omitting the factor `(n - 2)` on
  `randomChainMeasure 4`.
* `Papers.arxiv_2210_12726.counterexample_corollary_4_2_and_4_3_variance`: disproof of the
  printed variance constants `(16√26 + 84)` and `(84 - 16√26)` in `Corollaries 4.2–4.3` and
  `Table 1` (`test.tex`, lines 464, 520, 732, 738).
* `Papers.arxiv_2210_12726.counterexample_section_5_theorems`: disproof of the printed
  variance factors in `Theorems 5.1–5.4` (`test.tex`, lines 574, 606, 633, 665) for `GPC_n`,
  `P_n`, `PPC_n`, and `COC_n`.
* `Papers.arxiv_2210_12726.counterexample_theorem_6_1_denominator`: disproof of the printed
  `n p (1 - p)` denominator limit in `Theorem 6.1` (`test.tex`, line 679) on `Bin(n, 1/2)`.
-/

@[expose] public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2210_12726

/-- Uniform probability distribution on `Fin k` (`k ≥ 1`). -/
def uniformSimplex (k : ℕ) [NeZero k] : StdSimplex NNReal (Fin k) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ ((k : ℝ≥0))⁻¹
  nonneg := by intro i; simp
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Finsupp.equivFunOnFinite, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne k) : (k : ℝ≥0) ≠ 0)]

@[simp]
theorem uniformSimplex_weights_apply (k : ℕ) [NeZero k] (i : Fin k) :
    ((uniformSimplex k).weights i : ℝ) = (k : ℝ)⁻¹ := by
  simp [uniformSimplex]

private lemma sq_sub_pos_102_20_sqrt26 : 0 < 102 - 20 * Real.sqrt 26 := by
  have hsq : Real.sqrt 26 ^ 2 = 26 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 26 := Real.sqrt_nonneg 26
  nlinarith

private lemma five_lt_sqrt26 : 5 < Real.sqrt 26 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt2_lt_two : Real.sqrt 2 < 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Counterexample to `Corollary 3.2` (`test.tex`, line 305)**: for the pentachain (`k = 2`,
`l = 5`) of length `n = 3` with type-1 attachment (`ω = fun _ ↦ 0`, so `X_1 = 1`), the true
ordinary Sombor index is `25√2 + 6√13`, whereas the printed formula
`(6√2 + 2√13) X + (4√2 k - 3√2 + √13) n + 5√2 + 8√13` evaluates to `26√2 + 13√13`. -/
theorem counterexample_corollary_3_2 :
    let ω : Fin (3 - 2) → Fin (5 / 2) := fun _ ↦ ⟨0, by omega⟩
    (polygonalChainGraph 5 3 (by omega) ω).somborIndex ≠
      (6 * Real.sqrt 2 + 2 * Real.sqrt 13) * (typeOneCount ω : ℝ) +
        (4 * Real.sqrt 2 * 2 - 3 * Real.sqrt 2 + Real.sqrt 13) * 3 +
        (5 * Real.sqrt 2 + 8 * Real.sqrt 13) := by
  intro ω
  have htrue : (polygonalChainGraph 5 3 (by omega) ω).somborIndex =
      25 * Real.sqrt 2 + 6 * Real.sqrt 13 := by
    rw [← shiftedSomborIndex_zero,
      shiftedSomborIndex_polygonalChainGraph 5 3 (by omega) (by omega) ω 0]
    have hcnt : typeCount ω ⟨0, by omega⟩ = 1 := by rw [typeCount_apply]; simp [ω]
    rw [hcnt, slopeCoeffA_def, linearCoeffB_def, constCoeffC_def, somborWeight22_def,
      somborWeight23_def, somborWeight33_def]
    norm_num
    ring
  rw [htrue]
  have hcnt1 : (typeOneCount ω : ℝ) = 1 := by
    rw [typeOneCount_def, typeCount_apply]; simp [ω]
  rw [hcnt1]
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h13 : 0 < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- **Counterexample to `Corollary 3.3` (`test.tex`, line 356)**: for the polyomino chain (`k = 2`,
`l = 4`) of length `n = 3` with type-1 attachment (`ω = fun _ ↦ 0`, so `X_1 = 1`), the true
ordinary Sombor index is `19√2 + 6√13`, whereas the printed formula
`(2√2 - 2√13) X + (4√2 k + 4√13 - 3√2) n - √2 - 4√13` evaluates to `16√2 + 6√13`. -/
theorem counterexample_corollary_3_3 :
    let ω : Fin (3 - 2) → Fin (4 / 2) := fun _ ↦ ⟨0, by omega⟩
    (polygonalChainGraph 4 3 (by omega) ω).somborIndex ≠
      (2 * Real.sqrt 2 - 2 * Real.sqrt 13) * (typeOneCount ω : ℝ) +
        (4 * Real.sqrt 2 * 2 + 4 * Real.sqrt 13 - 3 * Real.sqrt 2) * 3 -
        Real.sqrt 2 - 4 * Real.sqrt 13 := by
  intro ω
  have htrue : (polygonalChainGraph 4 3 (by omega) ω).somborIndex =
      19 * Real.sqrt 2 + 6 * Real.sqrt 13 := by
    rw [← shiftedSomborIndex_zero,
      shiftedSomborIndex_polygonalChainGraph 4 3 (by omega) (by omega) ω 0]
    have hcnt : typeCount ω ⟨0, by omega⟩ = 1 := by rw [typeCount_apply]; simp [ω]
    rw [hcnt, slopeCoeffA_def, linearCoeffB_def, constCoeffC_def, somborWeight22_def,
      somborWeight23_def, somborWeight33_def]
    norm_num
    ring
  rw [htrue]
  have hcnt1 : (typeOneCount ω : ℝ) = 1 := by
    rw [typeOneCount_def, typeCount_apply]; simp [ω]
  rw [hcnt1]
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- **Counterexample to `Theorem 4.1` (`test.tex`, line 404)**: for `l = 4`, `n = 4` (`n - 2 = 2`),
`p = (1/2, 1/2)`, and `a = 0`, the true variance `Var(SO(PC_4))` is `(102 - 20√26) / 2`, whereas
the printed display `∑_{i=1}^k A_i^2 p_i - (∑_{i=1}^k A_i p_i)^2` (omitting `n - 2`) evaluates to
`(102 - 20√26) / 4`. -/
theorem counterexample_theorem_4_1_variance :
    let p : StdSimplex NNReal (Fin (4 / 2)) := uniformSimplex 2
    Var[fun ω ↦ (polygonalChainGraph 4 4 (by omega) ω).shiftedSomborIndex 0;
        randomChainMeasure 4 p] ≠
      (∑ i : Fin (4 / 2), (attachIncrement 4 0 i) ^ 2 * (p.weights i : ℝ) -
        (∑ i : Fin (4 / 2), attachIncrement 4 0 i * (p.weights i : ℝ)) ^ 2) := by
  intro p
  have hvar := variance_generalSomborIndex_randomChain 4 4 (by omega) (by omega) p 0
  rw [hvar]
  have hpos : 0 < ∑ i : Fin (4 / 2), (attachIncrement 4 0 i) ^ 2 * (p.weights i : ℝ) -
      (∑ i : Fin (4 / 2), attachIncrement 4 0 i * (p.weights i : ℝ)) ^ 2 := by
    have h1 : (∑ i : Fin (4 / 2), (attachIncrement 4 0 i) ^ 2 * (p.weights i : ℝ) -
        (∑ i : Fin (4 / 2), attachIncrement 4 0 i * (p.weights i : ℝ)) ^ 2) *
        ((4 - 2 : ℕ) : ℝ) =
        (102 - 20 * Real.sqrt 26) * ((4 - 2 : ℕ) : ℝ) *
          (p.weights ⟨0, by omega⟩ : ℝ) * (1 - (p.weights ⟨0, by omega⟩ : ℝ)) := by
      rw [← hvar, variance_generalSomborIndex_randomChain_eq 4 4 (by omega) (by omega) p 0]
      have hsq : (slopeCoeffA 0) ^ 2 = 102 - 20 * Real.sqrt 26 := by
        rw [slopeCoeffA_def, somborWeight22_def, somborWeight23_def, somborWeight33_def]
        have h26 : Real.sqrt 2 * Real.sqrt 13 = Real.sqrt 26 := by
          rw [← Real.sqrt_mul (by norm_num)]; norm_num
        norm_num
        calc (Real.sqrt 2 * 2 + Real.sqrt 2 * 3 - 2 * Real.sqrt 13) ^ 2
            = 25 * (Real.sqrt 2) ^ 2 + 4 * (Real.sqrt 13) ^ 2 -
                20 * (Real.sqrt 2 * Real.sqrt 13) := by ring
          _ = 25 * 2 + 4 * 13 - 20 * Real.sqrt 26 := by
                rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), h26]
          _ = 102 - 20 * Real.sqrt 26 := by ring
      rw [hsq]
    have hp : (p.weights ⟨0, by omega⟩ : ℝ) = 1 / 2 := by
      dsimp [p]; rw [uniformSimplex_weights_apply]; norm_num
    rw [hp] at h1
    norm_num at h1
    linarith [sq_sub_pos_102_20_sqrt26]
  norm_num
  linarith

/-- **Counterexample to `Corollaries 4.2–4.3` and `Table 1` (`test.tex`, lines 464, 520, 732,
738)**: at `n = 3`, `p = (1/2, 1/2)`, and `a = 0`, the true variance for both `l = 5` (`2k + 1` with
`k = 2`) and `l = 4` (`2k` with `k = 2`) is `(102 - 20√26) / 4`, which disagrees with both
`(16√26 + 84) / 4` and `(84 - 16√26) / 4`. -/
theorem counterexample_corollary_4_2_and_4_3_variance :
    let p2 : StdSimplex NNReal (Fin 2) := uniformSimplex 2
    (Var[fun ω ↦ (polygonalChainGraph 5 3 (by omega) ω).somborIndex; randomChainMeasure 3 p2] ≠
      (16 * Real.sqrt 26 + 84) * (p2.weights 0 : ℝ) * (1 - (p2.weights 0 : ℝ)) *
        ((3 - 2 : ℕ) : ℝ)) ∧
    (Var[fun ω ↦ (polygonalChainGraph 4 3 (by omega) ω).somborIndex; randomChainMeasure 3 p2] ≠
      (84 - 16 * Real.sqrt 26) * (p2.weights 0 : ℝ) * (1 - (p2.weights 0 : ℝ)) *
        ((3 - 2 : ℕ) : ℝ)) := by
  intro p2
  have hodd := (integral_and_variance_somborIndex_oddPolygonalChain 2 3 (by omega) (by omega) p2).2
  have heven :=
    (integral_and_variance_somborIndex_evenPolygonalChain 2 3 (by omega) (by omega) p2).2
  have hp : (p2.weights ⟨0, by omega⟩ : ℝ) = 1 / 2 := by
    dsimp [p2]; rw [uniformSimplex_weights_apply]; norm_num
  have hp' : (p2.weights 0 : ℝ) = 1 / 2 := hp
  have h5_lt := five_lt_sqrt26
  constructor
  · rw [hodd, hp, hp']; norm_num; linarith
  · rw [heven, hp, hp']; norm_num; linarith

/-- **Counterexample to `Section 5` (`Theorems 5.1–5.4`, `test.tex`, lines 574, 606, 633, 665)**:
at `n = 3`, uniform attachment probabilities, and `a = 0`, the printed variance factor
`16a^2 - 72a + 84 - 8√2 v_1 |2 - a| = 84 - 16√26` (for `GPC_n` and `PPC_n`) and
`3 v_1^2 + 2|2 - a||3 - a| - 2√2(|2 - a| + |3 - a|) = 51 - 10√2` (for `P_n` and `COC_n`, using
the `+` form inherited from Corollary 4.2 / Theorem 5.2; line 665 prints `*` in the final factor)
both disagree with the true variance `(102 - 20√26) / 4`. -/
theorem counterexample_section_5_theorems :
    let p2 : StdSimplex NNReal (Fin 2) := uniformSimplex 2
    let p3 : StdSimplex NNReal (Fin 3) := uniformSimplex 3
    let p4 : StdSimplex NNReal (Fin 4) := uniformSimplex 4
    let v1 : ℝ := Real.sqrt (2 * 0 ^ 2 - 10 * 0 + 13)
    (Var[fun ω ↦ (polygonalChainGraph 4 3 (by omega) ω).shiftedSomborIndex 0;
        randomChainMeasure 3 p2] ≠
      (16 * (0 : ℝ) ^ 2 - 72 * 0 + 84 - 8 * Real.sqrt 2 * v1 * |(2 : ℝ) - 0|) *
        ((3 - 2 : ℕ) : ℝ) * (p2.weights 0 : ℝ) * (1 - (p2.weights 0 : ℝ))) ∧
    (Var[fun ω ↦ (polygonalChainGraph 5 3 (by omega) ω).shiftedSomborIndex 0;
        randomChainMeasure 3 p2] ≠
      (3 * v1 ^ 2 + 2 * |(2 : ℝ) - 0| * |(3 : ℝ) - 0| -
        2 * Real.sqrt 2 * (|(2 : ℝ) - 0| + |(3 : ℝ) - 0|)) *
        ((3 - 2 : ℕ) : ℝ) * (p2.weights 0 : ℝ) * (1 - (p2.weights 0 : ℝ))) ∧
    (Var[fun ω ↦ (polygonalChainGraph 6 3 (by omega) ω).shiftedSomborIndex 0;
        randomChainMeasure 3 p3] ≠
      (16 * (0 : ℝ) ^ 2 - 72 * 0 + 84 - 8 * Real.sqrt 2 * v1 * |(2 : ℝ) - 0|) *
        ((3 - 2 : ℕ) : ℝ) * (p3.weights 0 : ℝ) * (1 - (p3.weights 0 : ℝ))) ∧
    (Var[fun ω ↦ (polygonalChainGraph 8 3 (by omega) ω).shiftedSomborIndex 0;
        randomChainMeasure 3 p4] ≠
      (3 * v1 ^ 2 + 2 * |(2 : ℝ) - 0| * |(3 : ℝ) - 0| -
        2 * Real.sqrt 2 * (|(2 : ℝ) - 0| + |(3 : ℝ) - 0|)) *
        ((3 - 2 : ℕ) : ℝ) * (p4.weights 0 : ℝ) * (1 - (p4.weights 0 : ℝ))) := by
  intro p2 p3 p4 v1
  have h1 := (integral_and_variance_generalSomborIndex_polyominoChain 3 (by omega) p2 0).2
  have h2 := (integral_and_variance_generalSomborIndex_pentachain 3 (by omega) p2 0).2
  have h3 := (integral_and_variance_generalSomborIndex_polyphenylChain 3 (by omega) p3 0).2
  have h4 := (integral_and_variance_generalSomborIndex_cyclooctaneChain 3 (by omega) p4 0).2
  have hA0 : (slopeCoeffA 0) ^ 2 = 102 - 20 * Real.sqrt 26 := by
    rw [slopeCoeffA_def, somborWeight22_def, somborWeight23_def, somborWeight33_def]
    have h26 : Real.sqrt 2 * Real.sqrt 13 = Real.sqrt 26 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    norm_num
    calc (Real.sqrt 2 * 2 + Real.sqrt 2 * 3 - 2 * Real.sqrt 13) ^ 2
        = 25 * (Real.sqrt 2) ^ 2 + 4 * (Real.sqrt 13) ^ 2 -
            20 * (Real.sqrt 2 * Real.sqrt 13) := by ring
      _ = 25 * 2 + 4 * 13 - 20 * Real.sqrt 26 := by
            rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), h26]
      _ = 102 - 20 * Real.sqrt 26 := by ring
  have hv1_sq : v1 ^ 2 = 13 := by
    dsimp [v1]; norm_num
  have h26_term : 8 * Real.sqrt 2 * v1 * |(2 : ℝ) - 0| = 16 * Real.sqrt 26 := by
    dsimp [v1]
    norm_num
    have h26_raw : Real.sqrt 2 * Real.sqrt 13 = Real.sqrt 26 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    calc 8 * Real.sqrt 2 * Real.sqrt 13 * 2
        = 16 * (Real.sqrt 2 * Real.sqrt 13) := by ring
      _ = 16 * Real.sqrt 26 := by rw [h26_raw]
  have hp2 : (p2.weights 0 : ℝ) = 1 / 2 := by
    dsimp [p2]; rw [uniformSimplex_weights_apply]; norm_num
  have hp3 : (p3.weights 0 : ℝ) = 1 / 3 := by
    dsimp [p3]; rw [uniformSimplex_weights_apply]; norm_num
  have hp4 : (p4.weights 0 : ℝ) = 1 / 4 := by
    dsimp [p4]; rw [uniformSimplex_weights_apply]; norm_num
  have h5_lt := five_lt_sqrt26
  have h2_lt := sqrt2_lt_two
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, hA0, hp2, h26_term]; norm_num; linarith
  · rw [h2, hA0, hp2, hv1_sq]; norm_num; linarith
  · rw [h3, hA0, hp3, h26_term]; norm_num; linarith
  · rw [h4, hA0, hp4, hv1_sq]; norm_num; linarith

/-- **Counterexample to `Theorem 6.1` (`test.tex`, line 679)**: when dividing `X_n - n p` by
`n p (1 - p)` (without the square root), for `X_n ~ Bin(n, 1/2)` and `a = 2`, every realization
`k ≤ n` satisfies `(k - n / 2) / (n / 4) ≤ 2`, so `ℙ((X_n - n p)/(n p (1 - p)) ≤ 2) = 1` for all
`n ≥ 1`, whereas `Φ(2) < 1`. Thus the supremum over `a ∈ ℝ` is bounded away from `0` for all
`n ≥ 1`. -/
theorem counterexample_theorem_6_1_denominator (n : ℕ) (hn : 1 ≤ n) :
    let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    1 - cdf (gaussianReal 0 1) 2 ≤
      |Bin(n, q).real {k : ℕ |
          ((k : ℝ) - (n : ℝ) * (q : ℝ)) / ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≤ 2} -
        cdf (gaussianReal 0 1) 2| ∧
    0 < 1 - cdf (gaussianReal 0 1) 2 := by
  intro q
  have hid_law : HasLaw id Bin(n, q) Bin(n, q) := ⟨aemeasurable_id, Measure.map_id⟩
  have hae : ∀ᵐ k : ℕ ∂Bin(n, q),
      ((k : ℝ) - (n : ℝ) * (q : ℝ)) / ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≤ 2 := by
    filter_upwards [ae_le_of_hasLaw_binomial hid_law] with k hk
    have hk' : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hq_val : (q : ℝ) = 1 / 2 := rfl
    rw [hq_val, div_le_iff₀ (by positivity)]
    linarith
  let s : Set ℕ := {k : ℕ |
    ((k : ℝ) - (n : ℝ) * (q : ℝ)) / ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≤ 2}
  have hprob : Bin(n, q).real s = 1 := by
    have huniv := probReal_univ (μ := Bin(n, q))
    have hcompl : Bin(n, q).real sᶜ = 0 := by
      rw [measureReal_eq_zero_iff]
      exact hae
    rw [← Set.union_compl_self s,
      measureReal_union disjoint_compl_right .of_discrete,
      hcompl, add_zero] at huniv
    exact huniv
  have hlt : cdf (gaussianReal 0 1) 2 < 1 := cdf_gaussianReal_lt_one 0 one_ne_zero 2
  rw [hprob, abs_of_nonneg (by linarith)]
  exact ⟨le_rfl, by linarith⟩

end Papers.arxiv_2210_12726
