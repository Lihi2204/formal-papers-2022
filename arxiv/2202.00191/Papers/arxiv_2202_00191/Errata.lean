module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Underapproximation by
   Egyptian fractions", arXiv:2202.00191, https://arxiv.org/abs/2202.00191, DOI:
   https://doi.org/10.1016/j.jnt.2022.07.005. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00191.TwoTerm
public import Papers.arxiv_2202_00191.Muirhead

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Counterexamples and Boundary Cases for Egyptian Underapproximation

Formal counterexamples and sharp statements for four boundary cases arising in the proofs of
Melvyn B. Nathanson, *Underapproximation by Egyptian fractions* (`arXiv:2202.00191`), verified
under standard Lean axioms:

1. **2-term candidate count (`twoTerm_x2_card`):** the number of integers `x₂` in
   `[2a₁ - 1, a₁ x₁ / (x₁ - a₁))` is `⌈a₁ x₁ / (x₁ - a₁)⌉ - 2a₁ + 1`, rather than `+ 2`
   (witnessed at `a₁ = 2`, `x₁ = 3`).
2. **Prefix-bounding attainment (`exists_bestUnderapproxSeq`):** the strict bound
   `x_{k+1} < (n - k) c_{k+1}^{(y)}` at `k = n - 1` can empty `U_n^{(n)}(θ)` (`n = 2`, `θ = 1`);
   relaxing `<` to `≤` (`< ... + 1`) yields attainment.
3. **Product-majorization transfer step (`sum_lt_sum_of_antitone_prefixProd_le`):** the
   intermediate strict inequality `∑ v_i < ∑ u'_i` fails when `u' = v` (`n = 2`, `u = (4, 1)`,
   `v = (2, 2)`), while `∑ v_i ≤ ∑ u'_i < ∑ u_i` and `∑ v_i < ∑ u_i` hold.
4. **Harmonic-interval right endpoint (`harmonicInterval_eq_add_inv`):** for `a₁ ≥ 2`,
   `1 / a₁ + 1 / (a₁ ^ 2 - a₁) = 1 / (a₁ - 1)`, which differs from `1 / a₁ + 1 / (a₁ - 1)`
   (witnessed at `a₁ = 2`).

## Main declarations

* `Papers.arxiv_2202_00191.erratum_lemma2_count_counterexample`
* `Papers.arxiv_2202_00191.erratum_lemma2_count_repaired_universal`
* `Papers.arxiv_2202_00191.erratum_thm3_strict_bound_counterexample`
* `Papers.arxiv_2202_00191.erratum_thm3_repaired_attainment`
* `Papers.arxiv_2202_00191.erratum_appendix_intermediate_strict_counterexample`
* `Papers.arxiv_2202_00191.erratum_sec6_interval_endpoint_counterexample`
* `Papers.arxiv_2202_00191.erratum_sec6_interval_endpoint_repaired`
-/

public section

namespace Papers.arxiv_2202_00191

/-! ### 1. Exact cardinality in the 2-term candidate count -/

/-- Counterexample showing an off-by-one discrepancy in the `2`-term candidate count: for `a₁ = 2`
and `x₁ = 3`, the exact integer range for `x₂` is `Finset.Ico 3 6 = {3, 4, 5}` of cardinality `3`,
whereas `⌈(2 * 3) / (3 - 2)⌉ - 2 * 2 + 2 = 4 ≠ 3`. -/
theorem erratum_lemma2_count_counterexample :
    let a₁ : ℕ := 2
    let x₁ : ℕ := 3
    2 ≤ a₁ ∧ a₁ + 1 ≤ x₁ ∧ x₁ ≤ 2 * a₁ - 1 ∧
      (∀ x₂ : ℕ,
        (2 * a₁ - 1 ≤ x₂ ∧ (x₂ : ℝ) < ((a₁ : ℝ) * x₁) / ((x₁ : ℝ) - a₁)) ↔
          x₂ ∈ Finset.Ico 3 6) ∧
      Finset.Ico 3 6 = ({3, 4, 5} : Finset ℕ) ∧ (Finset.Ico 3 6).card = 3 ∧
      Nat.ceil (((a₁ : ℝ) * x₁) / ((x₁ : ℝ) - a₁)) - 2 * a₁ + 2 = 4 ∧
      Nat.ceil (((a₁ : ℝ) * x₁) / ((x₁ : ℝ) - a₁)) - 2 * a₁ + 2 ≠ (Finset.Ico 3 6).card := by
  dsimp only
  have hval : (((2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) / (((3 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) = 6 := by
    norm_num
  have hceil : Nat.ceil (6 : ℝ) = 6 := by norm_num
  have hcard := twoTerm_x2_card (a₁ := 2) (x₁ := 3) (by decide) (by decide) (by decide)
  rw [hval, hceil] at hcard
  refine ⟨by decide, by decide, by decide, fun x₂ ↦ ?_, by decide, by decide, ?_, ?_⟩
  · rw [hval]; have h := hcard.2.2 x₂; rwa [show 2 * 2 - 1 = 3 by decide] at h
  · rw [hval, hceil]
  · rw [hval, hceil]; decide

/-- Universal repaired count for `a₁ ≥ 2` and `a₁ + 1 ≤ x₁ ≤ 2 * a₁ - 1`: the exact cardinality is
`⌈a₁ x₁ / (x₁ - a₁)⌉ - 2 * a₁ + 1` (via `twoTerm_x2_card`) and never equals `... - 2 * a₁ + 2`. -/
theorem erratum_lemma2_count_repaired_universal {a₁ x₁ : ℕ} (ha1 : 2 ≤ a₁)
    (hx1_lo : a₁ + 1 ≤ x₁) (hx1_hi : x₁ ≤ 2 * a₁ - 1) :
    let R : ℝ := ((a₁ : ℝ) * x₁) / ((x₁ : ℝ) - a₁)
    (∀ x₂ : ℕ,
      (2 * a₁ - 1 ≤ x₂ ∧ (x₂ : ℝ) < R) ↔ x₂ ∈ Finset.Ico (2 * a₁ - 1) (Nat.ceil R)) ∧
      (Finset.Ico (2 * a₁ - 1) (Nat.ceil R)).card = Nat.ceil R - 2 * a₁ + 1 ∧
      1 ≤ (Finset.Ico (2 * a₁ - 1) (Nat.ceil R)).card ∧
      (Finset.Ico (2 * a₁ - 1) (Nat.ceil R)).card ≠ Nat.ceil R - 2 * a₁ + 2 := by
  obtain ⟨hcard, hpos, hmem⟩ := twoTerm_x2_card ha1 hx1_lo hx1_hi
  exact ⟨hmem, hcard, by omega, by omega⟩

/-! ### 2. Strict vs. non-strict upper bound at the final induction step -/

/-- Counterexample showing that the strict upper bound `x_{k+1} < (n - k) c_{k+1}^{(y)}` at
`k = n - 1` can empty all branches and `{x ∈ underapproxSet n θ | ∀ i, x i < xStar i}`:
for `n = 2`, `θ = 1`, `c₁ = ![2, 3]`, `c₂ = ![2, 3]`, `c₃ = ![3, 3]`, every choice belongs to
`underapproxSet 2 1`, yet both strict `x₁^* = 4` branches and
`{x ∈ underapproxSet 2 1 | x 0 < 4 ∧ x 1 < 3}` are empty. -/
theorem erratum_thm3_strict_bound_counterexample :
    let θ : ℝ := 1
    let c₁ : Fin 2 → ℕ := ![2, 3]
    let c₂ : Fin 2 → ℕ := ![2, 3]
    let c₃ : Fin 2 → ℕ := ![3, 3]
    let x₁Star : ℕ := 2 * c₁ 0
    let x₂Star : ℕ := max ((2 - 1) * c₂ 1) ((2 - 1) * c₃ 1)
    θ ∈ Set.Ioc (0 : ℝ) 1 ∧ c₁ ∈ underapproxSet 2 θ ∧
      c₂ ∈ underapproxSet 2 θ ∧ c₂ 0 = 2 ∧ c₃ ∈ underapproxSet 2 θ ∧ c₃ 0 = 3 ∧
      x₁Star = 4 ∧ (∀ x ∈ underapproxSet 2 θ, x 0 < x₁Star → x 0 = 2 ∨ x 0 = 3) ∧
      {x ∈ underapproxSet 2 θ | x 0 = 2 ∧ x 1 < (2 - 1) * c₂ 1} = ∅ ∧
      {x ∈ underapproxSet 2 θ | x 0 = 3 ∧ x 1 < (2 - 1) * c₃ 1} = ∅ ∧ x₂Star = 3 ∧
      {x ∈ underapproxSet 2 θ | x 0 < x₁Star ∧ x 1 < x₂Star} = ∅ ∧
      sSup ((fun x : Fin 2 → ℕ ↦ ∑ i : Fin 2, (1 : ℝ) / (x i : ℝ)) ''
        {x ∈ underapproxSet 2 θ | x 0 = 2 ∧ x 1 < (2 - 1) * c₂ 1}) ≠
      sSup ((fun x : Fin 2 → ℕ ↦ ∑ i : Fin 2, (1 : ℝ) / (x i : ℝ)) ''
        {x ∈ underapproxSet 2 θ | x 0 = 2}) := by
  dsimp only
  have hc2 : ![2, 3] ∈ underapproxSet 2 (1 : ℝ) := by
    rw [mem_underapproxSet_iff, isUnderapproxSeq_fin_two_iff]
    exact ⟨by decide, by decide, by norm_num⟩
  have hc3 : ![3, 3] ∈ underapproxSet 2 (1 : ℝ) := by
    rw [mem_underapproxSet_iff, isUnderapproxSeq_fin_two_iff]
    exact ⟨by decide, by decide, by norm_num⟩
  have hbr2 : {x ∈ underapproxSet 2 (1 : ℝ) | x 0 = 2 ∧ x 1 < (2 - 1) * (![2, 3] : Fin 2 → ℕ) 1} =
      ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hx0 hx1
    rw [mem_underapproxSet_iff] at hx
    have hx_le : x 0 ≤ x 1 := hx.isEgyptianSeq.monotone (by decide : (0 : Fin 2) ≤ 1)
    have hx1_eq : x 1 = 2 := by change x 1 < (2 - 1) * 3 at hx1; omega
    have hsum := hx.sum_lt
    rw [Fin.sum_univ_two, hx0, hx1_eq] at hsum; norm_num at hsum
  have hbr3 : {x ∈ underapproxSet 2 (1 : ℝ) | x 0 = 3 ∧ x 1 < (2 - 1) * (![3, 3] : Fin 2 → ℕ) 1} =
      ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hx0 hx1
    have hx_le : x 0 ≤ x 1 :=
      (mem_underapproxSet_iff.mp hx).isEgyptianSeq.monotone (by decide : (0 : Fin 2) ≤ 1)
    change x 1 < (2 - 1) * 3 at hx1; omega
  have hfull : {x ∈ underapproxSet 2 (1 : ℝ) | x 0 < 2 * (![2, 3] : Fin 2 → ℕ) 0 ∧
      x 1 < max ((2 - 1) * (![2, 3] : Fin 2 → ℕ) 1) ((2 - 1) * (![3, 3] : Fin 2 → ℕ) 1)} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hx0 hx1
    have hx0_ge := (mem_underapproxSet_iff.mp hx).isEgyptianSeq.two_le 0
    change x 0 < 2 * 2 at hx0; change x 1 < max ((2 - 1) * 3) ((2 - 1) * 3) at hx1
    rcases (by omega : x 0 = 2 ∨ x 0 = 3) with h2 | h3
    · exact Set.eq_empty_iff_forall_notMem.mp hbr2 x ⟨hx, h2, by change x 1 < (2 - 1) * 3; omega⟩
    · exact Set.eq_empty_iff_forall_notMem.mp hbr3 x ⟨hx, h3, by change x 1 < (2 - 1) * 3; omega⟩
  have hsup_ne :
      sSup ((fun x : Fin 2 → ℕ ↦ ∑ i : Fin 2, (1 : ℝ) / (x i : ℝ)) ''
        {x ∈ underapproxSet 2 (1 : ℝ) | x 0 = 2 ∧ x 1 < (2 - 1) * (![2, 3] : Fin 2 → ℕ) 1}) ≠
      sSup ((fun x : Fin 2 → ℕ ↦ ∑ i : Fin 2, (1 : ℝ) / (x i : ℝ)) ''
        {x ∈ underapproxSet 2 (1 : ℝ) | x 0 = 2}) := by
    rw [hbr2, Set.image_empty, Real.sSup_empty]
    have hbdd : BddAbove ((fun x : Fin 2 → ℕ ↦ ∑ i : Fin 2, (1 : ℝ) / (x i : ℝ)) ''
        {x ∈ underapproxSet 2 (1 : ℝ) | x 0 = 2}) :=
      ⟨1, by rintro r ⟨x, hx, rfl⟩; exact (mem_underapproxSet_iff.mp hx.1).sum_lt.le⟩
    have hmem_s : (5 / 6 : ℝ) ∈ (fun x : Fin 2 → ℕ ↦ ∑ i : Fin 2, (1 : ℝ) / (x i : ℝ)) ''
        {x ∈ underapproxSet 2 (1 : ℝ) | x 0 = 2} :=
      ⟨![2, 3], ⟨hc2, rfl⟩, by dsimp only; rw [Fin.sum_univ_two]; norm_num⟩
    linarith [le_csSup hbdd hmem_s]
  refine ⟨by norm_num, hc2, hc2, rfl, hc3, rfl, by decide, ?_, hbr2, hbr3, by decide, hfull,
    hsup_ne⟩
  intro x hx hx0
  have hx0_ge := (mem_underapproxSet_iff.mp hx).isEgyptianSeq.two_le 0
  change x 0 < 2 * 2 at hx0; omega

/-- Repaired attainment for `n = 2`, `θ = 1`: relaxing `< x₂^*` to `≤ x₂^*` (`< x₂^* + 1`) keeps
both `![2, 3]` and `![3, 3]` in the bounded subset, and `exists_bestUnderapproxSeq` attains the
best `2`-term underapproximation. -/
theorem erratum_thm3_repaired_attainment :
    let θ : ℝ := 1
    let x₁Star : ℕ := 2 * (![2, 3] : Fin 2 → ℕ) 0
    let x₂Star : ℕ := max ((2 - 1) * (![2, 3] : Fin 2 → ℕ) 1) ((2 - 1) * (![3, 3] : Fin 2 → ℕ) 1)
    ![2, 3] ∈ {x ∈ underapproxSet 2 θ | x 0 < x₁Star ∧ x 1 < x₂Star + 1} ∧
      ![3, 3] ∈ {x ∈ underapproxSet 2 θ | x 0 < x₁Star ∧ x 1 < x₂Star + 1} ∧
      (∃ b ∈ underapproxSet 2 θ,
        bestUnderapprox 2 θ = ∑ i : Fin 2, (1 : ℝ) / (b i : ℝ) ∧
          ∑ i : Fin 2, (1 : ℝ) / (b i : ℝ) < θ) := by
  dsimp only
  have hc2 : ![2, 3] ∈ underapproxSet 2 (1 : ℝ) := by
    rw [mem_underapproxSet_iff, isUnderapproxSeq_fin_two_iff]
    exact ⟨by decide, by decide, by norm_num⟩
  have hc3 : ![3, 3] ∈ underapproxSet 2 (1 : ℝ) := by
    rw [mem_underapproxSet_iff, isUnderapproxSeq_fin_two_iff]
    exact ⟨by decide, by decide, by norm_num⟩
  exact ⟨⟨hc2, by decide, by decide⟩, ⟨hc3, by decide, by decide⟩,
    exists_bestUnderapproxSeq (n := 2) (by decide) (by norm_num : (1 : ℝ) ∈ Set.Ioc 0 1)⟩

/-! ### 3. Intermediate inequality in the product-majorization transfer step -/

/-- Counterexample showing that the intermediate strict inequality `∑ v_i < ∑ u'_i` in the
inductive transfer step for decreasing-sequence product majorization need not hold when `u' = v`:
for `u = ![4, 1]` and `v = ![2, 2]`, all product-majorization hypotheses hold, `t = 2`, and
`u' = v`, so `¬ (∑ i, v i < ∑ i, u' i)`, though `∑ i, v i ≤ ∑ i, u' i < ∑ i, u i` and
`∑ i, v i < ∑ i, u i` hold (by `sum_lt_sum_of_antitone_prefixProd_le`). -/
theorem erratum_appendix_intermediate_strict_counterexample :
    let u : Fin 2 → ℝ := ![4, 1]
    let v : Fin 2 → ℝ := ![2, 2]
    let t : ℝ := min (u 0 / v 0) (v 1 / u 1)
    let u' : Fin 2 → ℝ := ![u 0 / t, t * u 1]
    Antitone u ∧ Antitone v ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ u ≠ v ∧
      v 0 ≤ u 0 ∧ v 0 * v 1 ≤ u 0 * u 1 ∧
      (∀ k : ℕ, k ≤ 2 →
        (∏ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i.1 < k), v i) ≤
          ∏ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i.1 < k), u i) ∧
      t = 2 ∧ u' = v ∧ ¬ (∑ i : Fin 2, v i < ∑ i : Fin 2, u' i) ∧
      (∑ i : Fin 2, v i ≤ ∑ i : Fin 2, u' i ∧ ∑ i : Fin 2, u' i < ∑ i : Fin 2, u i) ∧
      ∑ i : Fin 2, v i < ∑ i : Fin 2, u i := by
  dsimp only
  have hu_anti : Antitone (![4, 1] : Fin 2 → ℝ) := fun i j _ ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hv_anti : Antitone (![2, 2] : Fin 2 → ℝ) := fun i j _ ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hu_pos : ∀ i : Fin 2, 0 < (![4, 1] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hv_pos : ∀ i : Fin 2, 0 < (![2, 2] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have huv : (![4, 1] : Fin 2 → ℝ) ≠ ![2, 2] := fun h ↦ by
    have h0 := congr_fun h 0; norm_num at h0
  have hprod : ∀ k : ℕ, k ≤ 2 →
      (∏ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i.1 < k), (![2, 2] : Fin 2 → ℝ) i) ≤
        ∏ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i.1 < k), (![4, 1] : Fin 2 → ℝ) i := by
    intro k hk; interval_cases k
    · simp
    · rw [show Finset.univ.filter (fun i : Fin 2 ↦ i.1 < 1) = {0} by decide,
        Finset.prod_singleton, Finset.prod_singleton]; norm_num
    · rw [show Finset.univ.filter (fun i : Fin 2 ↦ i.1 < 2) = Finset.univ by decide,
        Fin.prod_univ_two, Fin.prod_univ_two]; norm_num
  have hu'v :
      ![(![4, 1] : Fin 2 → ℝ) 0 / min ((![4, 1] : Fin 2 → ℝ) 0 / (![2, 2] : Fin 2 → ℝ) 0)
          ((![2, 2] : Fin 2 → ℝ) 1 / (![4, 1] : Fin 2 → ℝ) 1),
        min ((![4, 1] : Fin 2 → ℝ) 0 / (![2, 2] : Fin 2 → ℝ) 0)
          ((![2, 2] : Fin 2 → ℝ) 1 / (![4, 1] : Fin 2 → ℝ) 1) * (![4, 1] : Fin 2 → ℝ) 1] =
      (![2, 2] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> norm_num
  refine ⟨hu_anti, hv_anti, hu_pos, hv_pos, huv, by norm_num, by norm_num, hprod, by norm_num,
    hu'v, ?_, ⟨?_, ?_⟩,
    sum_lt_sum_of_antitone_prefixProd_le hu_anti hv_anti hu_pos hv_pos huv hprod⟩
  · rw [hu'v]; exact lt_irrefl _
  · rw [hu'v]
  · rw [hu'v, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num

/-! ### 4. Harmonic interval right-endpoint identity -/

/-- Counterexample at `a₁ = 2` for the right-endpoint typo `1 / a₁ + 1 / (a₁ - 1)` in place of
`1 / (a₁ - 1)`: `3 / 2` lies in `(1 / 2 + 1 / 3, 1 / 2 + 1 / (2 - 1)]` but not in
`(1 / 2 + 1 / 3, 1 / 2 + 1 / (2 ^ 2 - 2)]`. -/
theorem erratum_sec6_interval_endpoint_counterexample :
    (3 / 2 : ℝ) ∈ Set.Ioc ((1 : ℝ) / 2 + 1 / (2 ^ 2 - 2 + 1)) (1 / 2 + 1 / (2 - 1)) ∧
      (3 / 2 : ℝ) ∉ Set.Ioc ((1 : ℝ) / 2 + 1 / (2 ^ 2 - 2 + 1)) (1 / 2 + 1 / (2 ^ 2 - 2)) ∧
      Set.Ioc ((1 : ℝ) / 2 + 1 / (2 ^ 2 - 2 + 1)) (1 / 2 + 1 / (2 ^ 2 - 2)) ≠
        Set.Ioc ((1 : ℝ) / 2 + 1 / (2 ^ 2 - 2 + 1)) (1 / 2 + 1 / (2 - 1)) := by
  have hmem : (3 / 2 : ℝ) ∈ Set.Ioc ((1 : ℝ) / 2 + 1 / (2 ^ 2 - 2 + 1)) (1 / 2 + 1 / (2 - 1)) := by
    rw [Set.mem_Ioc]; norm_num
  have hnot : (3 / 2 : ℝ) ∉
      Set.Ioc ((1 : ℝ) / 2 + 1 / (2 ^ 2 - 2 + 1)) (1 / 2 + 1 / (2 ^ 2 - 2)) := by
    rw [Set.mem_Ioc]; norm_num
  exact ⟨hmem, hnot, fun heq ↦ hnot (heq ▸ hmem)⟩

/-- Repaired harmonic-interval endpoint identity for all `a₁ ≥ 2`, derived from
`harmonicInterval_eq_add_inv`: `1 / a₁ + 1 / (a₁ ^ 2 - a₁) = 1 / (a₁ - 1)`, and the two
half-open intervals with common left endpoint `1 / a₁ + 1 / (a₁ ^ 2 - a₁ + 1)` agree. -/
theorem erratum_sec6_interval_endpoint_repaired {a₁ : ℕ} (ha1 : 2 ≤ a₁) :
    (1 : ℝ) / a₁ + 1 / ((a₁ : ℝ) ^ 2 - a₁) = 1 / ((a₁ : ℝ) - 1) ∧
      Set.Ioc ((1 : ℝ) / a₁ + 1 / ((a₁ : ℝ) ^ 2 - a₁ + 1))
          ((1 : ℝ) / a₁ + 1 / ((a₁ : ℝ) ^ 2 - a₁)) =
        Set.Ioc ((1 : ℝ) / a₁ + 1 / ((a₁ : ℝ) ^ 2 - a₁ + 1)) (1 / ((a₁ : ℝ) - 1)) := by
  have hset : Set.Ioc ((1 : ℝ) / a₁) (1 / ((a₁ : ℝ) - 1)) =
      Set.Ioc ((1 : ℝ) / a₁) ((1 : ℝ) / a₁ + 1 / ((a₁ : ℝ) ^ 2 - a₁)) :=
    (harmonicInterval_def a₁).symm.trans (harmonicInterval_eq_add_inv ha1)
  have ha1_ge2 : (2 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha1
  have ha1_pos : (0 : ℝ) < (a₁ : ℝ) := by positivity
  have hlt1 : (1 : ℝ) / a₁ < 1 / ((a₁ : ℝ) - 1) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hlt2 : (1 : ℝ) / a₁ < (1 : ℝ) / a₁ + 1 / ((a₁ : ℝ) ^ 2 - a₁) :=
    lt_add_of_pos_right _ (one_div_pos.mpr (by nlinarith))
  have h1_mem : 1 / ((a₁ : ℝ) - 1) ∈
      Set.Ioc ((1 : ℝ) / a₁) ((1 : ℝ) / a₁ + 1 / ((a₁ : ℝ) ^ 2 - a₁)) := by
    rw [← hset, Set.mem_Ioc]; exact ⟨hlt1, le_rfl⟩
  have h2_mem : (1 : ℝ) / a₁ + 1 / ((a₁ : ℝ) ^ 2 - a₁) ∈
      Set.Ioc ((1 : ℝ) / a₁) (1 / ((a₁ : ℝ) - 1)) := by
    rw [hset, Set.mem_Ioc]; exact ⟨hlt2, le_rfl⟩
  have heq : (1 : ℝ) / a₁ + 1 / ((a₁ : ℝ) ^ 2 - a₁) = 1 / ((a₁ : ℝ) - 1) :=
    le_antisymm h2_mem.2 h1_mem.2
  exact ⟨heq, by rw [heq]⟩

end Papers.arxiv_2202_00191
