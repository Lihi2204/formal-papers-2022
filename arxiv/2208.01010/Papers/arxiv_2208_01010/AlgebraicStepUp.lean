module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Jin, István Tomon, "Ramsey numbers
   of semi-algebraic and semi-linear hypergraphs", arXiv:2208.01010,
   https://arxiv.org/abs/2208.01010, DOI: https://doi.org/10.1016/j.jctb.2023.07.002. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01010.StepUpGraph
public import PaperLib.Combinatorics.Hypergraph.SemiAlgebraicRamsey

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Stepping-Up for Semi-Algebraic Graphs

This module formalizes Section 2.2 ("Stepping up algebraically") of Jin and Tomon, *Ramsey numbers
of semi-algebraic and semi-linear hypergraphs* (`arXiv:2208.01010`), under standard Lean axioms.

Given a point configuration `P : Fin N → Fin d → ℝ` witnessing a graph `G : SimpleGraph (Fin N)`
and a small parameter `ε > 0`, each vertex `α : Lex (Fin N → Fin 2)` of the step-up hypergraph
`stepUpGraph G` is embedded as the `(d + 1)`-dimensional point
`stepUpPoint P ε α = ∑ i, α(i) ε^(i + 1) (1, P i)`. For `0 < ε ≤ 1 / 4`, the first coordinate
matches the lexicographic order on `Lex (Fin N → Fin 2)`, the linear test
`2 y₀ - x₀ - z₀` detects whether `δ(α, β) < δ(β, γ)`, and the difference quotients
`(q_α(c + 1) - q_β(c + 1)) / (q_α(0) - q_β(0))` converge to `P (δ(α, β)) c` as `ε → 0⁺`. Clearing
denominators by multiplying by `(x₀ - y₀)^(2D) (y₀ - z₀)^(2D)` preserves polynomial signs on
distinct triples and yields bounded semi-algebraic complexity for `stepUpGraph G`.

## Main declarations

- `Papers.arxiv_2208_01010.stepUpPoint`, `stepUpPoint_def`, `stepUpPoint_zero`,
  `stepUpPoint_succ`, `stepUpPoint_zero_strictMono`, `stepUpPoint_linear_sign_iff`,
  `tendsto_stepUpPoint_ratio`
- `Papers.arxiv_2208_01010.clearStepUpPoly`, `clearStepUpPoly_def`,
  `totalDegree_clearStepUpPoly_le`, `eval_clearStepUpPoly`
- `Papers.arxiv_2208_01010.IsRobustSemiAlgOrder.stepUpGraph`,
  `Papers.arxiv_2208_01010.IsRobustSemiAlg.stepUpGraph`,
  `Papers.arxiv_2208_01010.exists_isSemiAlg_stepUpGraph_of_isRobustSemiAlg`
- `Papers.arxiv_2208_01010.IsSemiAlgOrder.stepUpGraph`,
  `Papers.arxiv_2208_01010.IsSemiAlg.stepUpGraph`,
  `Papers.arxiv_2208_01010.exists_isSemiAlg_stepUpGraph`
- `Papers.arxiv_2208_01010.exists_nontrivial_algebraicStepUp_witnesses`

## Source correspondence

- `main.tex` (lines 238–272, Section 2.2):
  - Point embedding `q_α` and limit relation (`\label{eq:limit-point}`, lines 248–259):
    `stepUpPoint`, `stepUpPoint_zero_strictMono`, `tendsto_stepUpPoint_ratio`.
  - Denominator clearing polynomial `h_i` (lines 260–261): `clearStepUpPoly`,
    `totalDegree_clearStepUpPoly_le`, `eval_clearStepUpPoly`.
  - Lemma 6 (`\label{lem:algebraic-stepping-up_robust}`, lines 242–264):
    `IsRobustSemiAlgOrder.stepUpGraph`, `IsRobustSemiAlg.stepUpGraph`,
    `exists_isSemiAlg_stepUpGraph_of_isRobustSemiAlg`.
    Note: the proof on line 263 writes `t' = (d + 1, 5D, m)`, omitting the linear polynomial
    `2 y₀ - x₀ - z₀` that tests `δ(α, β) < δ(β, γ)`; the ordered bound is cleanly
    `(d + 1, max (5 * D) 1, m + 1)`, and the existential statement of Lemma 6 holds as stated.
  - Lemma 7 (`\label{lem:algebraic-stepping-up}`, lines 266–271):
    `IsSemiAlgOrder.stepUpGraph`, `IsSemiAlg.stepUpGraph`, `exists_isSemiAlg_stepUpGraph`.

## Formalization Notes

None (the existential statements of Lemmas 6 and 7 are sound; the proof-body parameter tuple
`(d + 1, 5D, m)` on line 263 is tightened to `(d + 1, max (5 * D) 1, m + 1)` to include the
linear sign test for `δ(α, β) < δ(β, γ)` and cover `D = 0`).
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph Pi

namespace Papers.arxiv_2208_01010

section PointEmbedding

/-- The algebraic stepping-up point embedding assigning to `α : Lex (Fin N → Fin 2)` the point
`∑ i, α(i) ε^(i + 1) (1, P i) ∈ ℝ^(d + 1)`. -/
def stepUpPoint {N d : ℕ} (P : Fin N → Fin d → ℝ) (ε : ℝ)
    (α : Lex (Fin N → Fin 2)) : Fin (d + 1) → ℝ :=
  Fin.cases (∑ i : Fin N, ((ofLex α i).1 : ℝ) * ε ^ (i.1 + 1))
    (fun c ↦ ∑ i : Fin N, ((ofLex α i).1 : ℝ) * ε ^ (i.1 + 1) * P i c)

/-- Definitional unfolding of `stepUpPoint`. -/
lemma stepUpPoint_def {N d : ℕ} (P : Fin N → Fin d → ℝ) (ε : ℝ)
    (α : Lex (Fin N → Fin 2)) :
    stepUpPoint P ε α =
      Fin.cases (∑ i : Fin N, ((ofLex α i).1 : ℝ) * ε ^ (i.1 + 1))
        (fun c ↦ ∑ i : Fin N, ((ofLex α i).1 : ℝ) * ε ^ (i.1 + 1) * P i c) := by rfl

/-- The `0`-th coordinate of `stepUpPoint P ε α`. -/
@[simp, grind =] lemma stepUpPoint_zero {N d : ℕ} (P : Fin N → Fin d → ℝ) (ε : ℝ)
    (α : Lex (Fin N → Fin 2)) :
    stepUpPoint P ε α 0 = ∑ i : Fin N, ((ofLex α i).1 : ℝ) * ε ^ (i.1 + 1) := by rfl

/-- The `(c + 1)`-th coordinate of `stepUpPoint P ε α`. -/
@[simp, grind =] lemma stepUpPoint_succ {N d : ℕ} (P : Fin N → Fin d → ℝ) (ε : ℝ)
    (α : Lex (Fin N → Fin 2)) (c : Fin d) :
    stepUpPoint P ε α c.succ =
      ∑ i : Fin N, ((ofLex α i).1 : ℝ) * ε ^ (i.1 + 1) * P i c := by rfl

private lemma stepUpPoint_diff_gen {N : ℕ} (w : Fin N → ℝ) (ε : ℝ)
    {α β : Lex (Fin N → Fin 2)} (hab : α < β) :
    let i₀ := Pi.firstDiff hab.ne
    (∑ i : Fin N, ((ofLex β i).1 : ℝ) * ε ^ (i.1 + 1) * w i) -
      (∑ i : Fin N, ((ofLex α i).1 : ℝ) * ε ^ (i.1 + 1) * w i) =
      ε ^ (i₀.1 + 1) * (w i₀ + ∑ i ∈ univ.filter (fun i : Fin N ↦ i₀ < i),
        (((ofLex β i).1 : ℝ) - ((ofLex α i).1 : ℝ)) * w i * ε ^ (i.1 - i₀.1)) := by
  intro i₀
  have hlt : (ofLex α i₀).1 < (ofLex β i₀).1 := Pi.ofLex_lt_firstDiff_of_lt hab
  have hα0 : (ofLex α i₀).1 = 0 := by have := (ofLex β i₀).2; omega
  have hβ1 : (ofLex β i₀).1 = 1 := by have := (ofLex β i₀).2; omega
  rw [← Finset.sum_sub_distrib, mul_add, Finset.mul_sum, ← Finset.add_sum_erase _ _ (mem_univ i₀)]
  have hmain : ((ofLex β i₀).1 : ℝ) * ε ^ (i₀.1 + 1) * w i₀ -
      ((ofLex α i₀).1 : ℝ) * ε ^ (i₀.1 + 1) * w i₀ = ε ^ (i₀.1 + 1) * w i₀ := by
    rw [hα0, hβ1]; push_cast; ring
  rw [hmain]; congr 1
  rw [← Finset.sum_subset (s₁ := univ.filter (fun i : Fin N ↦ i₀ < i)) (s₂ := univ.erase i₀)
    (fun i hi ↦ mem_erase.mpr ⟨(mem_filter.mp hi).2.ne', mem_univ i⟩)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hgt : i₀.1 < i.1 := (mem_filter.mp hi).2
    have hpow : ε ^ (i₀.1 + 1) * ε ^ (i.1 - i₀.1) = ε ^ (i.1 + 1) := by
      rw [← pow_add, show i₀.1 + 1 + (i.1 - i₀.1) = i.1 + 1 by omega]
    calc ((ofLex β i).1 : ℝ) * ε ^ (i.1 + 1) * w i -
          ((ofLex α i).1 : ℝ) * ε ^ (i.1 + 1) * w i
        = (((ofLex β i).1 : ℝ) - ((ofLex α i).1 : ℝ)) * w i *
            (ε ^ (i₀.1 + 1) * ε ^ (i.1 - i₀.1)) := by rw [hpow]; ring
      _ = ε ^ (i₀.1 + 1) * ((((ofLex β i).1 : ℝ) - ((ofLex α i).1 : ℝ)) *
            w i * ε ^ (i.1 - i₀.1)) := by ring
  · intro i hi hnot
    have hlt' : i < i₀ := lt_of_le_of_ne
      (not_lt.mp fun h ↦ hnot (mem_filter.mpr ⟨mem_univ i, h⟩)) (mem_erase.mp hi).1
    rw [Pi.ofLex_eq_of_lt_firstDiff hab.ne hlt', sub_self]

private lemma abs_tail_sum_le {N : ℕ} {i₀ : Fin N} {α β : Lex (Fin N → Fin 2)} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    |∑ i ∈ univ.filter (fun i : Fin N ↦ i₀ < i),
      (((ofLex β i).1 : ℝ) - ((ofLex α i).1 : ℝ)) * ε ^ (i.1 - i₀.1)| ≤ 1 / 3 := by
  have h1 : ∀ i : Fin N, |(((ofLex β i).1 : ℝ) - ((ofLex α i).1 : ℝ))| ≤ 1 := fun i ↦ by
    rw [abs_le]
    have ha0 : (0 : ℝ) ≤ (ofLex α i).1 := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ (ofLex β i).1 := Nat.cast_nonneg _
    have ha1 : ((ofLex α i).1 : ℝ) ≤ 1 := by exact_mod_cast (by omega : (ofLex α i).1 ≤ 1)
    have hb1 : ((ofLex β i).1 : ℝ) ≤ 1 := by exact_mod_cast (by omega : (ofLex β i).1 ≤ 1)
    constructor <;> linarith
  have hsum_le : |∑ i ∈ univ.filter (fun i : Fin N ↦ i₀ < i),
      (((ofLex β i).1 : ℝ) - ((ofLex α i).1 : ℝ)) * ε ^ (i.1 - i₀.1)| ≤
      ∑ i ∈ univ.filter (fun i : Fin N ↦ i₀ < i), ε ^ (i.1 - i₀.1) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul, abs_of_pos (pow_pos hε0 _)]
      exact mul_le_of_le_one_left (pow_pos hε0 _).le (h1 i))
  have hinj : Set.InjOn (fun i : Fin N ↦ i.1 - i₀.1 - 1)
      (univ.filter (fun i : Fin N ↦ i₀ < i)) :=
    fun a ha b hb hab ↦ Fin.ext (by
      have ha' : i₀.1 < a.1 := (mem_filter.mp ha).2
      have hb' : i₀.1 < b.1 := (mem_filter.mp hb).2; dsimp only at hab; omega)
  have hmap : (univ.filter (fun i : Fin N ↦ i₀ < i)).image (fun i : Fin N ↦ i.1 - i₀.1 - 1) ⊆
      Finset.range N := fun t ht ↦ by
    rcases mem_image.mp ht with ⟨i, _, rfl⟩; exact mem_range.mpr (by omega)
  have hgeom : ∑ i ∈ univ.filter (fun i : Fin N ↦ i₀ < i), ε ^ (i.1 - i₀.1) ≤
      ∑ t ∈ Finset.range N, ε ^ (t + 1) :=
    (Finset.sum_congr rfl fun i hi ↦ by
      have hlt : i₀.1 < i.1 := (mem_filter.mp hi).2; congr 1; omega).trans_le
      ((Finset.sum_image (f := fun t ↦ ε ^ (t + 1)) hinj).symm.trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ ↦ (pow_pos hε0 _).le)))
  have hmul : (1 - ε) * ∑ t ∈ Finset.range N, ε ^ (t + 1) = ε * (1 - ε ^ N) := by
    have hg := geom_sum_mul_neg ε N
    have hpull : ∑ t ∈ Finset.range N, ε ^ (t + 1) = ε * ∑ t ∈ Finset.range N, ε ^ t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull]; calc (1 - ε) * (ε * ∑ t ∈ Finset.range N, ε ^ t)
        = ε * ((∑ t ∈ Finset.range N, ε ^ t) * (1 - ε)) := by ring
      _ = ε * (1 - ε ^ N) := by rw [hg]
  have hgeom_val : ∑ t ∈ Finset.range N, ε ^ (t + 1) ≤ 1 / 3 := by
    nlinarith [pow_nonneg hε0.le N]
  exact hsum_le.trans (hgeom.trans hgeom_val)

private lemma stepUpPoint_zero_diff_bounds {N d : ℕ} (P : Fin N → Fin d → ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) {α β : Lex (Fin N → Fin 2)} (hab : α < β) :
    (2 / 3 : ℝ) * ε ^ ((Pi.firstDiff hab.ne).1 + 1) ≤
      stepUpPoint P ε β 0 - stepUpPoint P ε α 0 ∧
    stepUpPoint P ε β 0 - stepUpPoint P ε α 0 ≤
      (4 / 3 : ℝ) * ε ^ ((Pi.firstDiff hab.ne).1 + 1) := by
  have hz := stepUpPoint_diff_gen (fun _ : Fin N ↦ (1 : ℝ)) ε hab
  simp only [mul_one] at hz
  rw [stepUpPoint_zero, stepUpPoint_zero, hz]
  have htail := abs_le.mp (abs_tail_sum_le (i₀ := Pi.firstDiff hab.ne) (α := α) (β := β) hε0 hε1)
  have hp : 0 < ε ^ ((Pi.firstDiff hab.ne).1 + 1) := pow_pos hε0 _
  constructor <;> nlinarith

/-- For `0 < ε ≤ 1 / 4`, the `0`-th coordinate of `stepUpPoint P ε` is strictly increasing with
respect to the lexicographic order on `Lex (Fin N → Fin 2)`. -/
theorem stepUpPoint_zero_strictMono {N d : ℕ} (P : Fin N → Fin d → ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    StrictMono (fun α : Lex (Fin N → Fin 2) ↦ stepUpPoint P ε α 0) := fun _ _ hab ↦ by
  have hlow := (stepUpPoint_zero_diff_bounds P hε0 hε1 hab).1
  linarith [pow_pos hε0 ((Pi.firstDiff hab.ne).1 + 1)]

/-- For `0 < ε ≤ 1 / 4` and an ordered triple `α < β < γ`, the linear form
`2 * q_β(0) - q_α(0) - q_γ(0)` is strictly positive iff `δ(α, β) < δ(β, γ)`, and strictly
negative iff `δ(β, γ) < δ(α, β)`. -/
theorem stepUpPoint_linear_sign_iff {N d : ℕ} (P : Fin N → Fin d → ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) {α β γ : Lex (Fin N → Fin 2)}
    (hab : α < β) (hbc : β < γ) :
    (0 < 2 * stepUpPoint P ε β 0 - stepUpPoint P ε α 0 - stepUpPoint P ε γ 0 ↔
      Pi.firstDiff hab.ne < Pi.firstDiff hbc.ne) ∧
    (2 * stepUpPoint P ε β 0 - stepUpPoint P ε α 0 - stepUpPoint P ε γ 0 < 0 ↔
      Pi.firstDiff hbc.ne < Pi.firstDiff hab.ne) := by
  have ⟨h1l, h1u⟩ := stepUpPoint_zero_diff_bounds P hε0 hε1 hab
  have ⟨h2l, h2u⟩ := stepUpPoint_zero_diff_bounds P hε0 hε1 hbc
  have hpos : Pi.firstDiff hab.ne < Pi.firstDiff hbc.ne →
      0 < 2 * stepUpPoint P ε β 0 - stepUpPoint P ε α 0 - stepUpPoint P ε γ 0 := fun hlt ↦ by
    have hle : (Pi.firstDiff hab.ne).1 + 2 ≤ (Pi.firstDiff hbc.ne).1 + 1 := by
      change (Pi.firstDiff hab.ne).1 < (Pi.firstDiff hbc.ne).1 at hlt; omega
    have hpow : ε ^ ((Pi.firstDiff hbc.ne).1 + 1) ≤ ε * ε ^ ((Pi.firstDiff hab.ne).1 + 1) :=
      (pow_le_pow_of_le_one hε0.le (by linarith) hle).trans_eq (by ring)
    nlinarith [pow_pos hε0 ((Pi.firstDiff hab.ne).1 + 1)]
  have hneg : Pi.firstDiff hbc.ne < Pi.firstDiff hab.ne →
      2 * stepUpPoint P ε β 0 - stepUpPoint P ε α 0 - stepUpPoint P ε γ 0 < 0 := fun hlt ↦ by
    have hle : (Pi.firstDiff hbc.ne).1 + 2 ≤ (Pi.firstDiff hab.ne).1 + 1 := by
      change (Pi.firstDiff hbc.ne).1 < (Pi.firstDiff hab.ne).1 at hlt; omega
    have hpow : ε ^ ((Pi.firstDiff hab.ne).1 + 1) ≤ ε * ε ^ ((Pi.firstDiff hbc.ne).1 + 1) :=
      (pow_le_pow_of_le_one hε0.le (by linarith) hle).trans_eq (by ring)
    nlinarith [pow_pos hε0 ((Pi.firstDiff hbc.ne).1 + 1)]
  rcases lt_or_gt_of_ne (Pi.firstDiff_ne_of_lt_of_lt hab hbc) with hlt | hgt
  · have hp := hpos hlt
    exact ⟨⟨fun _ ↦ hlt, fun _ ↦ hp⟩,
      ⟨fun h ↦ absurd h (not_lt_of_gt hp), fun h ↦ absurd (hlt.trans h) (lt_irrefl _)⟩⟩
  · have hn := hneg hgt
    exact ⟨⟨fun h ↦ absurd h (not_lt_of_gt hn), fun h ↦ absurd (hgt.trans h) (lt_irrefl _)⟩,
      ⟨fun _ ↦ hgt, fun _ ↦ hn⟩⟩

/-- Limiting difference quotient of `stepUpPoint`: as `ε → 0⁺`, the ratio
`(q_α(c + 1) - q_β(c + 1)) / (q_α(0) - q_β(0))` converges to `P (δ(α, β)) c`. -/
theorem tendsto_stepUpPoint_ratio {N d : ℕ} (P : Fin N → Fin d → ℝ)
    {α β : Lex (Fin N → Fin 2)} (hab : α < β) (c : Fin d) :
    Filter.Tendsto
      (fun ε : ℝ ↦ (stepUpPoint P ε α c.succ - stepUpPoint P ε β c.succ) /
        (stepUpPoint P ε α 0 - stepUpPoint P ε β 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (P (Pi.firstDiff hab.ne) c)) := by
  let i₀ := Pi.firstDiff hab.ne
  let tail : (Fin N → ℝ) → ℝ → ℝ := fun w ε ↦ ∑ i ∈ univ.filter (fun i : Fin N ↦ i₀ < i),
    (((ofLex β i).1 : ℝ) - ((ofLex α i).1 : ℝ)) * w i * ε ^ (i.1 - i₀.1)
  have htail0 : ∀ w : Fin N → ℝ,
      Filter.Tendsto (tail w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := fun w ↦ by
    rw [show (0 : ℝ) = ∑ _i ∈ univ.filter (fun i : Fin N ↦ i₀ < i), (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun i hi ↦ ?_
    have hpos : 0 < i.1 - i₀.1 := Nat.sub_pos_of_lt (mem_filter.mp hi).2
    have hc : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (i.1 - i₀.1)) (nhds (0 : ℝ))
        (nhds ((0 : ℝ) ^ (i.1 - i₀.1))) := (continuous_pow (i.1 - i₀.1)).continuousAt.tendsto
    rw [zero_pow hpos.ne'] at hc
    simpa using (hc.mono_left nhdsWithin_le_nhds).const_mul
      ((((ofLex β i).1 : ℝ) - ((ofLex α i).1 : ℝ)) * w i)
  have hnum : Filter.Tendsto (fun ε ↦ P i₀ c + tail (fun i ↦ P i c) ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (P i₀ c)) := by
    simpa using (htail0 (fun i ↦ P i c)).const_add (P i₀ c)
  have hden : Filter.Tendsto (fun ε ↦ (1 : ℝ) + tail (fun _ ↦ 1) ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using (htail0 (fun _ ↦ 1)).const_add (1 : ℝ)
  have hdiv : Filter.Tendsto (fun ε ↦ (P i₀ c + tail (fun i ↦ P i c) ε) /
      (1 + tail (fun _ ↦ 1) ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (P i₀ c)) := by
    have hd := Filter.Tendsto.div hnum hden one_ne_zero
    rw [div_one] at hd
    exact hd
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hs := stepUpPoint_diff_gen (fun i ↦ P i c) ε hab
  have hz := stepUpPoint_diff_gen (fun _ ↦ (1 : ℝ)) ε hab
  have h1 : stepUpPoint P ε α c.succ - stepUpPoint P ε β c.succ =
      -(ε ^ (i₀.1 + 1) * (P i₀ c + tail (fun i ↦ P i c) ε)) := by
    rw [stepUpPoint_succ, stepUpPoint_succ]; linarith
  have h2 : stepUpPoint P ε α 0 - stepUpPoint P ε β 0 =
      -(ε ^ (i₀.1 + 1) * (1 + tail (fun _ ↦ 1) ε)) := by
    rw [stepUpPoint_zero, stepUpPoint_zero]
    simp only [mul_one] at hz
    have ht : tail (fun _ ↦ 1) ε = ∑ i ∈ univ.filter (fun i : Fin N ↦ i₀ < i),
        (((ofLex β i).1 : ℝ) - ((ofLex α i).1 : ℝ)) * ε ^ (i.1 - i₀.1) := by simp [tail]
    rw [ht]; linarith
  rw [h1, h2, neg_div_neg_eq, mul_div_mul_left _ _ (pow_pos hε _).ne']

end PointEmbedding

section DenominatorClearing

/-- The polynomial obtained from `f : MvPolynomial (Fin 2 × Fin d) ℝ` by substituting
`(x(c + 1) - y(c + 1)) / (x(0) - y(0))` for the first `d` variables,
`(y(c + 1) - z(c + 1)) / (y(0) - z(0))` for the second `d` variables, and clearing denominators
by multiplying by `(x(0) - y(0))^(2D) * (y(0) - z(0))^(2D)`. -/
noncomputable def clearStepUpPoly {d : ℕ} (D : ℕ) (f : MvPolynomial (Fin 2 × Fin d) ℝ) :
    MvPolynomial (Fin 3 × Fin (d + 1)) ℝ :=
  ∑ e ∈ f.support, MvPolynomial.C (f.coeff e) *
    ((MvPolynomial.X ((0 : Fin 3), (0 : Fin (d + 1))) - MvPolynomial.X (1, 0)) ^
        (2 * D - ∑ c : Fin d, e (0, c)) *
      ∏ c : Fin d,
        (MvPolynomial.X ((0 : Fin 3), c.succ) - MvPolynomial.X (1, c.succ)) ^ e (0, c)) *
    ((MvPolynomial.X ((1 : Fin 3), (0 : Fin (d + 1))) - MvPolynomial.X (2, 0)) ^
        (2 * D - ∑ c : Fin d, e (1, c)) *
      ∏ c : Fin d,
        (MvPolynomial.X ((1 : Fin 3), c.succ) - MvPolynomial.X (2, c.succ)) ^ e (1, c))

/-- Definitional unfolding of `clearStepUpPoly`. -/
lemma clearStepUpPoly_def {d : ℕ} (D : ℕ) (f : MvPolynomial (Fin 2 × Fin d) ℝ) :
    clearStepUpPoly D f =
      ∑ e ∈ f.support, MvPolynomial.C (f.coeff e) *
        ((MvPolynomial.X ((0 : Fin 3), (0 : Fin (d + 1))) - MvPolynomial.X (1, 0)) ^
            (2 * D - ∑ c : Fin d, e (0, c)) *
          ∏ c : Fin d,
            (MvPolynomial.X ((0 : Fin 3), c.succ) - MvPolynomial.X (1, c.succ)) ^ e (0, c)) *
        ((MvPolynomial.X ((1 : Fin 3), (0 : Fin (d + 1))) - MvPolynomial.X (2, 0)) ^
            (2 * D - ∑ c : Fin d, e (1, c)) *
          ∏ c : Fin d,
            (MvPolynomial.X ((1 : Fin 3), c.succ) - MvPolynomial.X (2, c.succ)) ^ e (1, c)) := by
  rfl

private lemma totalDegree_X_sub_X_le {σ : Type*} (u v : σ) :
    (MvPolynomial.X u - MvPolynomial.X v : MvPolynomial σ ℝ).totalDegree ≤ 1 :=
  (totalDegree_sub_le _ _).trans (by simp [MvPolynomial.totalDegree_X])

private lemma totalDegree_clear_factor_le {d D : ℕ} (a b : Fin 3) (w : Fin d → ℕ)
    (hw : ∑ c : Fin d, w c ≤ D) :
    ((MvPolynomial.X (a, (0 : Fin (d + 1))) - MvPolynomial.X (b, 0) :
        MvPolynomial (Fin 3 × Fin (d + 1)) ℝ) ^ (2 * D - ∑ c : Fin d, w c) *
      ∏ c : Fin d, (MvPolynomial.X (a, c.succ) - MvPolynomial.X (b, c.succ)) ^ w c).totalDegree ≤
      2 * D := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 := (MvPolynomial.totalDegree_pow
    (MvPolynomial.X (a, (0 : Fin (d + 1))) - MvPolynomial.X (b, 0) :
      MvPolynomial (Fin 3 × Fin (d + 1)) ℝ) (2 * D - ∑ c : Fin d, w c)).trans
    (by simpa using Nat.mul_le_mul_left _ (totalDegree_X_sub_X_le _ _))
  have h2 : (∏ c : Fin d, (MvPolynomial.X (a, c.succ) - MvPolynomial.X (b, c.succ) :
      MvPolynomial (Fin 3 × Fin (d + 1)) ℝ) ^ w c).totalDegree ≤ ∑ c : Fin d, w c :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun c _ ↦
      (MvPolynomial.totalDegree_pow _ _).trans
        (by simpa using Nat.mul_le_mul_left _ (totalDegree_X_sub_X_le _ _)))
  omega

/-- If `f` has total degree at most `D`, then `clearStepUpPoly D f` has total degree at most
`5 * D` (in fact at most `4 * D`). -/
theorem totalDegree_clearStepUpPoly_le {d D : ℕ} {f : MvPolynomial (Fin 2 × Fin d) ℝ}
    (hf : f.totalDegree ≤ D) : (clearStepUpPoly D f).totalDegree ≤ 5 * D := by
  rw [clearStepUpPoly_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun e he ↦ ?_
  have he_sum : (∑ c : Fin d, e (0, c)) + (∑ c : Fin d, e (1, c)) ≤ D := by
    have h1 := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, Fin.sum_univ_two] at h1
    omega
  have he0 : ∑ c : Fin d, e (0, c) ≤ D := by omega
  have he1 : ∑ c : Fin d, e (1, c) ≤ D := by omega
  have h0 := totalDegree_clear_factor_le (D := D) (0 : Fin 3) 1 (fun c ↦ e (0, c)) he0
  have h1 := totalDegree_clear_factor_le (D := D) (1 : Fin 3) 2 (fun c ↦ e (1, c)) he1
  have hm1 := MvPolynomial.totalDegree_mul
    (MvPolynomial.C (f.coeff e) *
      ((MvPolynomial.X ((0 : Fin 3), (0 : Fin (d + 1))) - MvPolynomial.X (1, 0)) ^
          (2 * D - ∑ c : Fin d, e (0, c)) *
        ∏ c : Fin d, (MvPolynomial.X ((0 : Fin 3), c.succ) - MvPolynomial.X (1, c.succ)) ^
          e (0, c)))
    ((MvPolynomial.X ((1 : Fin 3), (0 : Fin (d + 1))) - MvPolynomial.X (2, 0)) ^
        (2 * D - ∑ c : Fin d, e (1, c)) *
      ∏ c : Fin d, (MvPolynomial.X ((1 : Fin 3), c.succ) - MvPolynomial.X (2, c.succ)) ^
        e (1, c))
  have hm2 := MvPolynomial.totalDegree_mul (MvPolynomial.C (f.coeff e))
    ((MvPolynomial.X ((0 : Fin 3), (0 : Fin (d + 1))) - MvPolynomial.X (1, 0)) ^
        (2 * D - ∑ c : Fin d, e (0, c)) *
      ∏ c : Fin d, (MvPolynomial.X ((0 : Fin 3), c.succ) - MvPolynomial.X (1, c.succ)) ^
        e (0, c))
  rw [MvPolynomial.totalDegree_C, zero_add] at hm2
  omega

/-- Evaluation identity for `clearStepUpPoly`: whenever `x 0 0 ≠ x 1 0` and `x 1 0 ≠ x 2 0`,
evaluating `clearStepUpPoly D f` at `x` equals
`(x 0 0 - x 1 0)^(2D) * (x 1 0 - x 2 0)^(2D)` times `f` evaluated at the corresponding difference
quotients. -/
theorem eval_clearStepUpPoly {d D : ℕ} {f : MvPolynomial (Fin 2 × Fin d) ℝ}
    (hf : f.totalDegree ≤ D) {x : Fin 3 → Fin (d + 1) → ℝ}
    (hx01 : x 0 0 - x 1 0 ≠ 0) (hx12 : x 1 0 - x 2 0 ≠ 0) :
    MvPolynomial.eval (fun p : Fin 3 × Fin (d + 1) ↦ x p.1 p.2) (clearStepUpPoly D f) =
      (x 0 0 - x 1 0) ^ (2 * D) * (x 1 0 - x 2 0) ^ (2 * D) *
      MvPolynomial.eval (fun p : Fin 2 × Fin d ↦
        (x p.1.castSucc p.2.succ - x p.1.succ p.2.succ) /
          (x p.1.castSucc 0 - x p.1.succ 0)) f := by
  let Δ0 : ℝ := x 0 0 - x 1 0
  let Δ1 : ℝ := x 1 0 - x 2 0
  let y : Fin 2 × Fin d → ℝ := fun p ↦
    (x p.1.castSucc p.2.succ - x p.1.succ p.2.succ) / (x p.1.castSucc 0 - x p.1.succ 0)
  rw [clearStepUpPoly_def, map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he_sum : (∑ c : Fin d, e (0, c)) + (∑ c : Fin d, e (1, c)) ≤ D := by
    have h1 := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, Fin.sum_univ_two] at h1
    omega
  simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, map_sub, MvPolynomial.eval_X]
  have hsplit0 : ∏ c : Fin d, (x 0 c.succ - x 1 c.succ) ^ e (0, c) =
      Δ0 ^ (∑ c : Fin d, e (0, c)) * ∏ c : Fin d, (y (0, c)) ^ e (0, c) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun c _ ↦ by
      rw [← mul_pow]; exact congrArg (· ^ e (0, c)) (mul_div_cancel₀ _ hx01).symm
  have hsplit1 : ∏ c : Fin d, (x 1 c.succ - x 2 c.succ) ^ e (1, c) =
      Δ1 ^ (∑ c : Fin d, e (1, c)) * ∏ c : Fin d, (y (1, c)) ^ e (1, c) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun c _ ↦ by
      rw [← mul_pow]; exact congrArg (· ^ e (1, c)) (mul_div_cancel₀ _ hx12).symm
  have hfac0 : Δ0 ^ (2 * D - ∑ c : Fin d, e (0, c)) *
      ∏ c : Fin d, (x 0 c.succ - x 1 c.succ) ^ e (0, c) =
      Δ0 ^ (2 * D) * ∏ c : Fin d, (y (0, c)) ^ e (0, c) := by
    rw [hsplit0, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hfac1 : Δ1 ^ (2 * D - ∑ c : Fin d, e (1, c)) *
      ∏ c : Fin d, (x 1 c.succ - x 2 c.succ) ^ e (1, c) =
      Δ1 ^ (2 * D) * ∏ c : Fin d, (y (1, c)) ^ e (1, c) := by
    rw [hsplit1, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hprod : ∏ p : Fin 2 × Fin d, (y p) ^ e p =
      (∏ c : Fin d, (y (0, c)) ^ e (0, c)) * (∏ c : Fin d, (y (1, c)) ^ e (1, c)) := by
    rw [Fintype.prod_prod_type, Fin.prod_univ_two]
  change f.coeff e * (Δ0 ^ (2 * D - ∑ c : Fin d, e (0, c)) *
      ∏ c : Fin d, (x 0 c.succ - x 1 c.succ) ^ e (0, c)) *
    (Δ1 ^ (2 * D - ∑ c : Fin d, e (1, c)) *
      ∏ c : Fin d, (x 1 c.succ - x 2 c.succ) ^ e (1, c)) =
    Δ0 ^ (2 * D) * Δ1 ^ (2 * D) * (f.coeff e * ∏ p : Fin 2 × Fin d, (y p) ^ e p)
  rw [hfac0, hfac1, hprod]; ring

end DenominatorClearing

section AlgebraicSteppingUp

private lemma exists_eps_stepUp {N d D m : ℕ} {P : Fin N → Fin d → ℝ}
    {f : Fin m → MvPolynomial (Fin 2 × Fin d) ℝ}
    (hdeg : ∀ j, (f j).totalDegree ≤ D) (hrob : IsRobustSemiAlgWitness P f) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 4 ∧
      ∀ (j : Fin m) (v : Fin 3 → Lex (Fin N → Fin 2)) (hv : StrictMono v),
        let d1 := Pi.firstDiff (hv (by decide : (0 : Fin 3) < 1)).ne
        let d2 := Pi.firstDiff (hv (by decide : (1 : Fin 3) < 2)).ne
        SignType.sign (semiAlgEval (stepUpPoint P ε) (clearStepUpPoly D (f j)) v) =
          SignType.sign (semiAlgEval P (f j) ![d1, d2]) := by
  classical
  have hlt4 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε < 1 / 4 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num))
  have hlim_sign : ∀ (j : Fin m)
      (v : {v : Fin 3 → Lex (Fin N → Fin 2) // StrictMono v}),
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        let d1 := Pi.firstDiff (v.2 (by decide : (0 : Fin 3) < 1)).ne
        let d2 := Pi.firstDiff (v.2 (by decide : (1 : Fin 3) < 2)).ne
        SignType.sign (semiAlgEval (stepUpPoint P ε) (clearStepUpPoly D (f j)) v.1) =
          SignType.sign (semiAlgEval P (f j) ![d1, d2]) := fun j v ↦ by
    let d1 := Pi.firstDiff (v.2 (by decide : (0 : Fin 3) < 1)).ne
    let d2 := Pi.firstDiff (v.2 (by decide : (1 : Fin 3) < 2)).ne
    let y : ℝ → Fin 2 × Fin d → ℝ := fun ε p ↦
      (stepUpPoint P ε (v.1 p.1.castSucc) p.2.succ - stepUpPoint P ε (v.1 p.1.succ) p.2.succ) /
        (stepUpPoint P ε (v.1 p.1.castSucc) 0 - stepUpPoint P ε (v.1 p.1.succ) 0)
    have hy_tend : ∀ p : Fin 2 × Fin d,
        Filter.Tendsto (fun ε ↦ y ε p) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (P (![d1, d2] p.1) p.2)) := fun ⟨a, c⟩ ↦ by
      fin_cases a
      · exact tendsto_stepUpPoint_ratio P (v.2 (by decide : (0 : Fin 3) < 1)) c
      · exact tendsto_stepUpPoint_ratio P (v.2 (by decide : (1 : Fin 3) < 2)) c
    have htend : Filter.Tendsto (fun ε ↦ MvPolynomial.eval (y ε) (f j))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (semiAlgEval P (f j) ![d1, d2])) := by
      rw [semiAlgEval_def]; simp_rw [MvPolynomial.eval_eq]
      exact tendsto_finsetSum _ fun e _ ↦
        (tendsto_finsetProd _ fun p _ ↦ (hy_tend p).pow (e p)).const_mul _
    have hsgn_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        SignType.sign (MvPolynomial.eval (y ε) (f j)) =
          SignType.sign (semiAlgEval P (f j) ![d1, d2]) := by
      rcases lt_or_gt_of_ne (hrob j d1 d2) with hlt | hgt
      · filter_upwards [htend.eventually (gt_mem_nhds hlt)] with ε hε
        rw [_root_.sign_neg hε, _root_.sign_neg hlt]
      · filter_upwards [htend.eventually (lt_mem_nhds hgt)] with ε hε
        rw [_root_.sign_pos hε, _root_.sign_pos hgt]
    filter_upwards [self_mem_nhdsWithin, hlt4, hsgn_ev] with ε (hε0 : 0 < ε) hε4 hsgn
    have hsm := stepUpPoint_zero_strictMono P hε0 hε4.le
    have hx01 : stepUpPoint P ε (v.1 0) 0 - stepUpPoint P ε (v.1 1) 0 ≠ 0 :=
      sub_ne_zero.mpr (hsm (v.2 (by decide : (0 : Fin 3) < 1))).ne
    have hx12 : stepUpPoint P ε (v.1 1) 0 - stepUpPoint P ε (v.1 2) 0 ≠ 0 :=
      sub_ne_zero.mpr (hsm (v.2 (by decide : (1 : Fin 3) < 2))).ne
    have heval := eval_clearStepUpPoly (hdeg j) (x := fun a ↦ stepUpPoint P ε (v.1 a)) hx01 hx12
    have hfac_pos : 0 < (stepUpPoint P ε (v.1 0) 0 - stepUpPoint P ε (v.1 1) 0) ^ (2 * D) *
        (stepUpPoint P ε (v.1 1) 0 - stepUpPoint P ε (v.1 2) 0) ^ (2 * D) := by
      refine mul_pos ?_ ?_
      · rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hx01) D
      · rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hx12) D
    dsimp only [semiAlgEval_def]
    rw [heval, _root_.sign_mul, _root_.sign_pos hfac_pos, one_mul]
    exact hsgn
  have hall : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < ε ∧ ε < 1 / 4 ∧
      ∀ (j : Fin m) (v : {v : Fin 3 → Lex (Fin N → Fin 2) // StrictMono v}),
        let d1 := Pi.firstDiff (v.2 (by decide : (0 : Fin 3) < 1)).ne
        let d2 := Pi.firstDiff (v.2 (by decide : (1 : Fin 3) < 2)).ne
        SignType.sign (semiAlgEval (stepUpPoint P ε) (clearStepUpPoly D (f j)) v.1) =
          SignType.sign (semiAlgEval P (f j) ![d1, d2]) := by
    have hfin := Filter.eventually_all.mpr fun j ↦
      Filter.eventually_all.mpr fun v ↦ hlim_sign j v
    filter_upwards [self_mem_nhdsWithin, hlt4, hfin] with ε hε0 hε4 hf using ⟨hε0, hε4, hf⟩
  obtain ⟨ε, hε0, hε4, hf⟩ := hall.exists
  exact ⟨ε, hε0, hε4, fun j v hv ↦ hf j ⟨v, hv⟩⟩

/-- **Order-preserving robust algebraic stepping-up**: if a graph `G : SimpleGraph (Fin N)` is
robustly semi-algebraic of complexity `(d, D, m)` in the standard order on `Fin N`, then
`stepUpGraph G` is semi-algebraic of complexity `(d + 1, max (5 * D) 1, m + 1)` in the
lexicographic order on `Lex (Fin N → Fin 2)`. -/
theorem IsRobustSemiAlgOrder.stepUpGraph {N d D m : ℕ} {G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] (h : G.toUniformHypergraph.IsRobustSemiAlgOrder d D m) :
    (stepUpGraph G).IsSemiAlgOrder (d + 1) (max (5 * D) 1) (m + 1) := by
  classical
  rcases h with ⟨P, f, Φ, hdeg, hrob, hEq⟩
  obtain ⟨ε, hε0, hε4, hε_sign⟩ := exists_eps_stepUp hdeg hrob
  let g : Fin (m + 1) → MvPolynomial (Fin 3 × Fin (d + 1)) ℝ := fun ℓ ↦
    if hℓ : ℓ.1 < m then clearStepUpPoly D (f ⟨ℓ.1, hℓ⟩)
    else MvPolynomial.C (2 : ℝ) * MvPolynomial.X (1, 0) -
      MvPolynomial.X (0, 0) - MvPolynomial.X (2, 0)
  let Φ' : (Fin (m + 1) → SignType) → Bool := fun s ↦
    if s ⟨m, by omega⟩ = 1 then Φ (fun j ↦ s ⟨j.1, by omega⟩) else false
  refine ⟨stepUpPoint P ε, g, Φ', fun ℓ ↦ ?_, ?_⟩
  · dsimp only [g]; split_ifs with hℓ
    · exact (totalDegree_clearStepUpPoly_le (hdeg _)).trans (le_max_left _ 1)
    · refine ((totalDegree_sub_le _ _).trans (max_le ((totalDegree_sub_le _ _).trans (max_le
        ((MvPolynomial.totalDegree_mul _ _).trans
          (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]))
        (by simp [MvPolynomial.totalDegree_X]))) (by simp [MvPolynomial.totalDegree_X]))).trans
        (le_max_right _ 1)
  · ext e; by_cases he : #e = 3
    · rw [mem_stepUpGraph_edges_of_card he, mem_semiAlgHypergraph_edges_of_card he]
      let emb := e.orderEmbOfFin he
      let hab := emb.strictMono (by decide : (0 : Fin 3) < 1)
      let hbc := emb.strictMono (by decide : (1 : Fin 3) < 2)
      let d1 := Pi.firstDiff hab.ne
      let d2 := Pi.firstDiff hbc.ne
      have hlin : semiAlgSignVec (stepUpPoint P ε) g emb ⟨m, by omega⟩ = 1 ↔ d1 < d2 := by
        have hgm : g ⟨m, by omega⟩ = MvPolynomial.C (2 : ℝ) * MvPolynomial.X (1, 0) -
            MvPolynomial.X (0, 0) - MvPolynomial.X (2, 0) := by
          simp [g]
        rw [semiAlgSignVec_apply, hgm, semiAlgEval_sub, semiAlgEval_sub, semiAlgEval_def,
          map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, semiAlgEval_X, semiAlgEval_X]
        have hsign := stepUpPoint_linear_sign_iff P hε0 hε4.le hab hbc
        rcases lt_or_gt_of_ne (Pi.firstDiff_ne_of_lt_of_lt hab hbc) with hlt | hgt
        · rw [_root_.sign_pos (hsign.1.mpr hlt)]
          exact ⟨fun _ ↦ hlt, fun _ ↦ rfl⟩
        · rw [_root_.sign_neg (hsign.2.mpr hgt)]
          exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (hgt.trans h) (lt_irrefl _)⟩
      have hvec : (fun j : Fin m ↦ semiAlgSignVec (stepUpPoint P ε) g emb ⟨j.1, by omega⟩) =
          semiAlgSignVec P f ![d1, d2] := funext fun j ↦ by
        rw [semiAlgSignVec_apply, semiAlgSignVec_apply,
          show g ⟨j.1, by omega⟩ = clearStepUpPoly D (f j) by simp [g, j.2]]
        exact hε_sign j emb emb.strictMono
      dsimp only [Φ']
      by_cases hlt : d1 < d2
      · split_ifs with hs
        · have hsm2 : StrictMono (![d1, d2] : Fin 2 → Fin N) := by
            intro a b hab2; fin_cases a <;> fin_cases b <;> simp_all
          have himg2 : univ.image (![d1, d2] : Fin 2 → Fin N) = {d1, d2} := by
            ext x; simp [Fin.exists_fin_two, eq_comm]
          rw [hvec]
          change (d1 < d2 ∧ G.Adj d1 d2) ↔ Φ (semiAlgSignVec P f ![d1, d2]) = true
          simp only [hlt, true_and]
          rw [← SimpleGraph.insert_mem_toUniformHypergraph_edges, ← himg2, hEq,
            image_mem_semiAlgHypergraph_edges_of_strictMono hsm2]
        · exact absurd (hlin.mpr hlt) hs
      · split_ifs with hs
        · exact absurd (hlin.mp hs) hlt
        · exact ⟨fun ⟨h, _⟩ ↦ hlt h, False.elim⟩
    · exact ⟨fun hm ↦ absurd (UniformHypergraph.edge_card _ e hm) he,
        fun hm ↦ absurd (mem_semiAlgHypergraph_edges_iff.mp hm).1 he⟩

/-- **Order-independent robust algebraic stepping-up**: if a graph `G : SimpleGraph (Fin N)` is
robustly semi-algebraic of complexity `(d, D, m)`, then `stepUpGraph G` is semi-algebraic of
complexity `(d + 2, 5 * max D 1, 4 * m + 3)`. -/
theorem IsRobustSemiAlg.stepUpGraph {N d D m : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (h : G.toUniformHypergraph.IsRobustSemiAlg d D m) :
    (stepUpGraph G).IsSemiAlg (d + 2) (5 * max D 1) (4 * m + 3) := by
  have hord := IsRobustSemiAlgOrder.stepUpGraph
    h.isSemiAlg.isSemiAlgOrder_two.isRobustSemiAlgOrder
  exact (hord.mono (by omega) (by omega) (by omega)).isSemiAlg

/-- **Algebraic stepping-up for robustly semi-algebraic graphs**: for every complexity `(d, D, m)`
there exists `(d', D', m')` such that stepping up any robustly semi-algebraic graph of complexity
`(d, D, m)` yields a semi-algebraic `3`-uniform hypergraph of complexity `(d', D', m')`. -/
theorem exists_isSemiAlg_stepUpGraph_of_isRobustSemiAlg (d D m : ℕ) :
    ∃ d' D' m' : ℕ, ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      G.toUniformHypergraph.IsRobustSemiAlg d D m → (stepUpGraph G).IsSemiAlg d' D' m' :=
  ⟨d + 2, 5 * max D 1, 4 * m + 3, fun _ _ _ h ↦ IsRobustSemiAlg.stepUpGraph h⟩

/-- **Order-preserving algebraic stepping-up**: if a graph `G : SimpleGraph (Fin N)` is
semi-algebraic of complexity `(d, D, m)` in the standard order on `Fin N`, then `stepUpGraph G`
is semi-algebraic of complexity `(d + 1, max (5 * D) 1, 2 * m + 1)` in the lexicographic order. -/
theorem IsSemiAlgOrder.stepUpGraph {N d D m : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (h : G.toUniformHypergraph.IsSemiAlgOrder d D m) :
    (stepUpGraph G).IsSemiAlgOrder (d + 1) (max (5 * D) 1) (2 * m + 1) :=
  IsRobustSemiAlgOrder.stepUpGraph h.isRobustSemiAlgOrder

/-- **Order-independent algebraic stepping-up**: if a graph `G : SimpleGraph (Fin N)` is
semi-algebraic of complexity `(d, D, m)`, then `stepUpGraph G` is semi-algebraic of complexity
`(d + 2, 5 * max D 1, 4 * m + 3)`. -/
theorem IsSemiAlg.stepUpGraph {N d D m : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (h : G.toUniformHypergraph.IsSemiAlg d D m) :
    (stepUpGraph G).IsSemiAlg (d + 2) (5 * max D 1) (4 * m + 3) := by
  have hord := IsSemiAlgOrder.stepUpGraph h.isSemiAlgOrder_two
  exact (hord.mono (by omega) (by omega) (by omega)).isSemiAlg

/-- **Algebraic stepping-up for semi-algebraic graphs**: for every complexity `(d, D, m)` there
exists `(d', D', m')` such that stepping up any semi-algebraic graph of complexity `(d, D, m)`
yields a semi-algebraic `3`-uniform hypergraph of complexity `(d', D', m')`. -/
theorem exists_isSemiAlg_stepUpGraph (d D m : ℕ) :
    ∃ d' D' m' : ℕ, ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      G.toUniformHypergraph.IsSemiAlg d D m → (stepUpGraph G).IsSemiAlg d' D' m' :=
  ⟨d + 2, 5 * max D 1, 4 * m + 3, fun _ _ _ h ↦ IsSemiAlg.stepUpGraph h⟩

end AlgebraicSteppingUp

section Witnesses

private def singleEdgeFin3Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨by intro u v h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨by intro u h; rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp_all⟩

private local instance instDecidableRelSingleEdgeFin3Graph :
    DecidableRel singleEdgeFin3Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)))

private lemma singleEdgeFin3Graph_toUniformHypergraph :
    singleEdgeFin3Graph.toUniformHypergraph = singlePairFin3 := by
  ext e
  rw [SimpleGraph.mem_toUniformHypergraph_edges, mem_singlePairFin3_edges_iff]
  constructor
  · rintro ⟨hcl, hcard⟩
    rcases fin3_pair_cases e hcard with rfl | rfl | rfl
    · rfl
    · have hadj : singleEdgeFin3Graph.Adj 0 2 := hcl (by simp) (by simp) (by decide)
      simp [singleEdgeFin3Graph] at hadj
    · have hadj : singleEdgeFin3Graph.Adj 1 2 := hcl (by simp) (by simp) (by decide)
      simp [singleEdgeFin3Graph] at hadj
  · rintro rfl
    refine ⟨?_, by decide⟩
    intro x hx y hy hne
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hne

private lemma topFin2_isRobustSemiAlgOrder :
    (⊤ : SimpleGraph (Fin 2)).toUniformHypergraph.IsRobustSemiAlgOrder 0 0 0 := by
  refine ⟨fun _ c ↦ Fin.elim0 c, Fin.elim0, fun _ ↦ true, fun j ↦ Fin.elim0 j,
    fun j ↦ Fin.elim0 j, ?_⟩
  ext e; by_cases he : #e = 2
  · rw [SimpleGraph.mem_toUniformHypergraph_edges, mem_semiAlgHypergraph_edges_of_card he]
    refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨fun x _ y _ hxy ↦ hxy, he⟩⟩
  · exact ⟨fun hm ↦ absurd ((⊤ : SimpleGraph (Fin 2)).toUniformHypergraph.edge_card e hm) he,
      fun hm ↦ absurd (mem_semiAlgHypergraph_edges_iff.mp hm).1 he⟩

/-- Concrete non-vacuity witnesses for algebraic stepping-up: both the complete graph `⊤` on
`Fin 2` (at degree `D = 0`) and the single-edge graph on `Fin 3` (non-empty and non-complete, at
complexity `(1, 1, 1)`) have semi-algebraic step-up hypergraphs via
`IsRobustSemiAlgOrder.stepUpGraph` and `IsSemiAlg.stepUpGraph`. -/
theorem exists_nontrivial_algebraicStepUp_witnesses :
    (stepUpGraph (⊤ : SimpleGraph (Fin 2))).IsSemiAlgOrder 1 1 1 ∧
    (stepUpGraph (⊤ : SimpleGraph (Fin 2))).IsSemiAlg 1 1 1 ∧
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj),
      G.toUniformHypergraph.IsRobustSemiAlgOrder 1 1 1 ∧
      (stepUpGraph G).IsSemiAlgOrder 2 5 2 ∧
      (stepUpGraph G).IsSemiAlg 2 5 2 := by
  have htop := IsRobustSemiAlgOrder.stepUpGraph topFin2_isRobustSemiAlgOrder
  have htop' : (stepUpGraph (⊤ : SimpleGraph (Fin 2))).IsSemiAlgOrder 1 1 1 := htop
  have h3_rob : singleEdgeFin3Graph.toUniformHypergraph.IsRobustSemiAlgOrder 1 1 1 := by
    rw [singleEdgeFin3Graph_toUniformHypergraph]
    exact singlePairFin3_isRobustSemiAlgOrder
  have h3_ord : (stepUpGraph singleEdgeFin3Graph).IsSemiAlgOrder 2 5 2 :=
    IsRobustSemiAlgOrder.stepUpGraph h3_rob
  exact ⟨htop', htop'.isSemiAlg, singleEdgeFin3Graph, instDecidableRelSingleEdgeFin3Graph,
    h3_rob, h3_ord, h3_ord.isSemiAlg⟩

end Witnesses

end Papers.arxiv_2208_01010
