module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Biswas, "Prasatul Matrix: A Direct
   Comparison Approach for Analyzing Evolutionary Optimization Algorithms", arXiv:2212.00671
   (v1), https://arxiv.org/abs/2212.00671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00671.Measures

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Range Bounds and Endpoint Attainment for Direct Comparison Measures

Formalization of Theorem 1 (`bare_jrnl_main.tex:384-389`) in Anupam Biswas (`arXiv:2212.00671v1`),
establishing the general matrix-level and trial-level range bounds and exact endpoint attainment
witnesses for the five performance measures (`DO`, `DC`, `KO`, `KC`, `KT`):

1. **General range bounds**:
   - $DO \in (-1, 1.5)$ unconditionally,
   - $DC \in [0, 1.5) \subseteq (-1, 1.5)$ (with $DC \ge 0$ forced by $\mathcal{L}_{31} = 0$),
   - $KO, KC \in [-1, 1]$, and
   - $KT \in [0, 1]$.
2. **Endpoint attainment witnesses on finite search spaces**: concrete `Fin 2` search-space
   instances with monotone trial vectors achieving the closed endpoints `KO = ±1`, `KC = ±1`,
   `KT ∈ {0, 1}`, and `DC = 0`.

See `Papers/arxiv_2212_00671/Witnesses.lean` for the open-endpoint asymptotic tightness witnesses
for `DO` and `DC` and the mixed `Fin 3` three-level witness.

## Main declarations

- `Papers.arxiv_2212_00671.directOptimalityOfMatrix_mem_Ioo`,
  `Papers.arxiv_2212_00671.directComparabilityOfMatrix_mem_Ioo`,
  `Papers.arxiv_2212_00671.overallOptimalityOfMatrix_mem_Icc`,
  `Papers.arxiv_2212_00671.overallComparabilityOfMatrix_mem_Icc`,
  `Papers.arxiv_2212_00671.overallTogetherOfMatrix_mem_Icc`.
- `Papers.arxiv_2212_00671.directOptimality_mem_Ioo`,
  `Papers.arxiv_2212_00671.directComparability_mem_Ico`,
  `Papers.arxiv_2212_00671.directComparability_mem_Ioo`,
  `Papers.arxiv_2212_00671.overallOptimality_mem_Icc`,
  `Papers.arxiv_2212_00671.overallComparability_mem_Icc`,
  `Papers.arxiv_2212_00671.overallTogether_mem_Icc`,
  `Papers.arxiv_2212_00671.score_ranges_theorem`.
- `Papers.arxiv_2212_00671.not_exists_directComparability_lt_zero`,
  `Papers.arxiv_2212_00671.exists_score_attainment_max`,
  `Papers.arxiv_2212_00671.exists_score_attainment_min`.

## Source correspondence

From `bare_jrnl_main.tex` (`arXiv:2212.00671v1`):
- Section 2.4 Theorem (lines 384–389): `score_ranges_theorem`, component range bounds,
  `not_exists_directComparability_lt_zero`, and closed-endpoint attainment theorems.

## Formalization Notes

See `README.md#formalization-notes` for `arXiv:2212.00671v1` notes showing that $DC$ has
sharp range $[0, 1.5)$ rather than $(-1, 1.5)$ under the paper's definitions.
-/

public section

namespace Papers.arxiv_2212_00671

open scoped BigOperators

/-! ### Matrix-Level and Trial-Level Range Bounds (Theorem 1) -/

section RangeBounds

/-- Matrix-level range bound $-1 < DO < 3/2$. -/
theorem directOptimalityOfMatrix_mem_Ioo (L : Matrix (Fin 3) (Fin 3) ℕ) :
    -1 < directOptimalityOfMatrix L ∧ directOptimalityOfMatrix L < 3 / 2 := by
  rw [directOptimalityOfMatrix_apply]
  have h00 := dOptimalityLevel_nonneg L 0
  have h01 := dOptimalityLevel_lt_one L 0
  have h10 := dOptimalityLevel_nonneg L 1
  have h11 := dOptimalityLevel_lt_one L 1
  have h20 := dOptimalityLevel_nonneg L 2
  have h21 := dOptimalityLevel_lt_one L 2
  constructor <;> linarith

/-- Matrix-level range bound $-1 < DC < 3/2$. -/
theorem directComparabilityOfMatrix_mem_Ioo (L : Matrix (Fin 3) (Fin 3) ℕ) :
    -1 < directComparabilityOfMatrix L ∧ directComparabilityOfMatrix L < 3 / 2 := by
  rw [directComparabilityOfMatrix_apply]
  have h00 := dComparabilityLevel_nonneg L 0
  have h01 := dComparabilityLevel_lt_one L 0
  have h10 := dComparabilityLevel_nonneg L 1
  have h11 := dComparabilityLevel_lt_one L 1
  have h20 := dComparabilityLevel_nonneg L 2
  have h21 := dComparabilityLevel_lt_one L 2
  constructor <;> linarith

/-- Matrix-level range bound $-1 \le KO \le 1$. -/
theorem overallOptimalityOfMatrix_mem_Icc (L : Matrix (Fin 3) (Fin 3) ℕ) :
    -1 ≤ overallOptimalityOfMatrix L ∧ overallOptimalityOfMatrix L ≤ 1 := by
  rw [overallOptimalityOfMatrix_apply]
  by_cases hL : matrixTotal L = 0
  · have h0 : ∀ j, kOptimalityLevel L j = 0 := fun j ↦ by
      rw [kOptimalityLevel_apply, hL, Nat.cast_zero, div_zero]
    simp only [h0, mul_zero, add_zero, sub_zero]
    norm_num
  · have hpos : 0 < matrixTotal L := Nat.pos_of_ne_zero hL
    have hsum := sum_kOptimalityLevel hpos
    rw [Fin.sum_univ_three] at hsum
    have h0 := kOptimalityLevel_nonneg L 0
    have h1 := kOptimalityLevel_nonneg L 1
    have h2 := kOptimalityLevel_nonneg L 2
    constructor <;> linarith

/-- Matrix-level range bound $-1 \le KC \le 1$. -/
theorem overallComparabilityOfMatrix_mem_Icc (L : Matrix (Fin 3) (Fin 3) ℕ) :
    -1 ≤ overallComparabilityOfMatrix L ∧ overallComparabilityOfMatrix L ≤ 1 := by
  rw [overallComparabilityOfMatrix_apply]
  by_cases hL : matrixTotal L = 0
  · have h0 : ∀ i, kComparabilityLevel L i = 0 := fun i ↦ by
      rw [kComparabilityLevel_apply, hL, Nat.cast_zero, div_zero]
    simp only [h0, mul_zero, add_zero, sub_zero]
    norm_num
  · have hpos : 0 < matrixTotal L := Nat.pos_of_ne_zero hL
    have hsum := sum_kComparabilityLevel hpos
    rw [Fin.sum_univ_three] at hsum
    have h0 := kComparabilityLevel_nonneg L 0
    have h1 := kComparabilityLevel_nonneg L 1
    have h2 := kComparabilityLevel_nonneg L 2
    constructor <;> linarith

/-- Matrix-level range bound $0 \le KT \le 1$. -/
theorem overallTogetherOfMatrix_mem_Icc (L : Matrix (Fin 3) (Fin 3) ℕ) :
    0 ≤ overallTogetherOfMatrix L ∧ overallTogetherOfMatrix L ≤ 1 := by
  rw [overallTogetherOfMatrix_apply]
  constructor
  · positivity
  · by_cases hL : matrixTotal L = 0
    · rw [hL, Nat.cast_zero, div_zero]
      norm_num
    · have hpos : (0 : ℝ) < (matrixTotal L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
      rw [div_le_one hpos]
      have hle : L 0 0 + L 0 1 + L 1 0 + L 1 1 ≤ matrixTotal L := by
        rw [matrixTotal_apply, Fin.sum_univ_three]
        simp only [Fin.sum_univ_three]
        omega
      exact_mod_cast hle

/-- Trial-level range bound $-1 < DO < 3/2$. -/
theorem directOptimality_mem_Ioo {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    -1 < directOptimality O p q ∧ directOptimality O p q < 3 / 2 := by
  rw [directOptimality_apply]
  exact directOptimalityOfMatrix_mem_Ioo _

/-- Sharp trial-level range bound $0 \le DC < 3/2$ (strengthening $(-1, 3/2)$ because
$C_3 = 0$ identically). -/
theorem directComparability_mem_Ico {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    0 ≤ directComparability O p q ∧ directComparability O p q < 3 / 2 := by
  rw [directComparability_eq_add]
  have h00 := dComparabilityLevel_nonneg (prasatulMatrix O p q) 0
  have h01 := dComparabilityLevel_lt_one (prasatulMatrix O p q) 0
  have h10 := dComparabilityLevel_nonneg (prasatulMatrix O p q) 1
  have h11 := dComparabilityLevel_lt_one (prasatulMatrix O p q) 1
  constructor <;> linarith

/-- Trial-level containment $-1 < DC < 3/2$. -/
theorem directComparability_mem_Ioo {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    -1 < directComparability O p q ∧ directComparability O p q < 3 / 2 :=
  ⟨by linarith [(directComparability_mem_Ico O p q).1], (directComparability_mem_Ico O p q).2⟩

/-- No valid comparison instance yields a negative Direct Comparability score. -/
theorem not_exists_directComparability_lt_zero :
    ¬ ∃ (n : ℕ) (_ : NeZero n) (O : ℝ) (p q : Fin n → ℝ), directComparability O p q < 0 := by
  rintro ⟨n, hn, O, p, q, hlt⟩
  linarith [(directComparability_mem_Ico O p q).1]

/-- Trial-level range bound $-1 \le KO \le 1$. -/
theorem overallOptimality_mem_Icc {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    -1 ≤ overallOptimality O p q ∧ overallOptimality O p q ≤ 1 := by
  rw [overallOptimality_apply]
  exact overallOptimalityOfMatrix_mem_Icc _

/-- Trial-level range bound $-1 \le KC \le 1$. -/
theorem overallComparability_mem_Icc {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    -1 ≤ overallComparability O p q ∧ overallComparability O p q ≤ 1 := by
  rw [overallComparability_apply]
  exact overallComparabilityOfMatrix_mem_Icc _

/-- Trial-level range bound $0 \le KT \le 1$. -/
theorem overallTogether_mem_Icc {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    0 ≤ overallTogether O p q ∧ overallTogether O p q ≤ 1 := by
  rw [overallTogether_apply]
  exact overallTogetherOfMatrix_mem_Icc _

/-- Combined range theorem for the five direct comparison measures: for any positive number of
trials `n`, `DO ∈ (-1, 1.5)`, `DC ∈ [0, 1.5) ⊂ (-1, 1.5)`, `KO ∈ [-1, 1]`, `KC ∈ [-1, 1]`, and
`KT ∈ [0, 1]`. -/
theorem score_ranges_theorem {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    (-1 < directOptimality O p q ∧ directOptimality O p q < 3 / 2) ∧
      (0 ≤ directComparability O p q ∧ directComparability O p q < 3 / 2) ∧
      (-1 ≤ overallOptimality O p q ∧ overallOptimality O p q ≤ 1) ∧
      (-1 ≤ overallComparability O p q ∧ overallComparability O p q ≤ 1) ∧
      (0 ≤ overallTogether O p q ∧ overallTogether O p q ≤ 1) :=
  ⟨directOptimality_mem_Ioo O p q, directComparability_mem_Ico O p q,
    overallOptimality_mem_Icc O p q, overallComparability_mem_Icc O p q,
    overallTogether_mem_Icc O p q⟩

end RangeBounds

/-! ### Closed-Endpoint Attainment on Finite Search Spaces -/

section EndpointAttainment

/-- Helper membership characterization of `comparabilityLevel` by matching on `r : Fin 3`. -/
private lemma mem_comparabilityLevel_fin3 {n : ℕ} (p q : Fin n → ℝ) (i : Fin n) (r : Fin 3) :
    i ∈ comparabilityLevel p q r ↔
      (r = 0 ∧ p i < q i) ∨ (r = 1 ∧ p i = q i) ∨ (r = 2 ∧ q i < p i) := by
  fin_cases r <;> simp

/-- Helper membership characterization of `optimalityLevel` by matching on `s : Fin 3`. -/
private lemma mem_optimalityLevel_fin3 {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ)
    (i : Fin n) (s : Fin 3) :
    i ∈ optimalityLevel O p q s ↔
      (s = 0 ∧ O ≤ p i ∧ p i ≤ universeBest p q) ∨
        (s = 1 ∧ universeBest p q < p i ∧ p i ≤ universeMean p q) ∨
        (s = 2 ∧ universeMean p q < p i ∧ p i ≤ universeWorst p q) := by
  fin_cases s <;> simp

/-- Exact attainment of the upper endpoints `KO = 1`, `KC = 1`, and `KT = 1` on a finite
search space `Fin 2` with monotone trial solutions. -/
theorem exists_score_attainment_max :
    ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (f : S → ℝ) (xp xq : Fin 1 → S),
      Monotone (f ∘ xp) ∧ Monotone (f ∘ xq) ∧
        overallOptimality (optima f) (f ∘ xp) (f ∘ xq) = 1 ∧
        overallComparability (optima f) (f ∘ xp) (f ∘ xq) = 1 ∧
        overallTogether (optima f) (f ∘ xp) (f ∘ xq) = 1 := by
  let f : Fin 2 → ℝ := ![0, 1]
  let xp : Fin 1 → Fin 2 := fun _ ↦ 0
  let xq : Fin 1 → Fin 2 := fun _ ↦ 1
  refine ⟨Fin 2, inferInstance, inferInstance, f, xp, xq, monotone_const, monotone_const, ?_⟩
  have hopt : optima f = 0 := by
    apply le_antisymm (optima_le f 0)
    rw [le_optima_iff]
    intro x
    fin_cases x <;> norm_num [f]
  have hp : ∀ i : Fin 1, (f ∘ xp) i = 0 := fun _ ↦ rfl
  have hq : ∀ i : Fin 1, (f ∘ xq) i = 1 := fun _ ↦ rfl
  have hub : universeBest (f ∘ xp) (f ∘ xq) = 0 := by
    apply le_antisymm
    · linarith [universeBest_le_left (f ∘ xp) (f ∘ xq) 0, hp 0]
    · rw [le_universeBest_iff]
      exact ⟨fun i ↦ by rw [hp i], fun i ↦ by rw [hq i]; norm_num⟩
  have hum : universeMean (f ∘ xp) (f ∘ xq) = 1 / 2 := by
    rw [universeMean_eq_div, Fin.sum_univ_one, Fin.sum_univ_one, hp 0, hq 0]
    norm_num
  have huw : universeWorst (f ∘ xp) (f ∘ xq) = 1 := by
    apply le_antisymm
    · rw [universeWorst_le_iff]
      exact ⟨fun i ↦ by rw [hp i]; norm_num, fun i ↦ by rw [hq i]⟩
    · linarith [right_le_universeWorst (f ∘ xp) (f ∘ xq) 0, hq 0]
  have hmat : ∀ i j : Fin 3,
      prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) i j = if i = 0 ∧ j = 0 then 1 else 0 := by
    intro i j
    rw [prasatulMatrix_apply]
    have hset : comparabilityLevel (f ∘ xp) (f ∘ xq) i ∩
        optimalityLevel (optima f) (f ∘ xp) (f ∘ xq) j =
        Finset.univ.filter fun _ : Fin 1 ↦ (i = 0 ∧ j = 0) := by
      ext k
      rw [Finset.mem_inter, mem_comparabilityLevel_fin3, mem_optimalityLevel_fin3,
        hopt, hub, hum, huw, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      fin_cases k
      fin_cases i <;> fin_cases j <;> simp [f, xp, xq]
    rw [hset]
    fin_cases i <;> fin_cases j <;> decide
  simp only [overallOptimality_apply, overallOptimalityOfMatrix_apply,
    kOptimalityLevel_apply, overallComparability_apply, overallComparabilityOfMatrix_apply,
    kComparabilityLevel_apply, overallTogether_apply, overallTogetherOfMatrix_apply,
    matrixTotal_apply, hmat, Fin.sum_univ_three]
  norm_num

/-- Exact attainment of the lower endpoints `DC = 0`, `KO = -1`, `KC = -1`, and `KT = 0` on a
finite search space `Fin 2` with monotone trial solutions. -/
theorem exists_score_attainment_min :
    ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (f : S → ℝ) (xp xq : Fin 1 → S),
      Monotone (f ∘ xp) ∧ Monotone (f ∘ xq) ∧
        directComparability (optima f) (f ∘ xp) (f ∘ xq) = 0 ∧
        overallOptimality (optima f) (f ∘ xp) (f ∘ xq) = -1 ∧
        overallComparability (optima f) (f ∘ xp) (f ∘ xq) = -1 ∧
        overallTogether (optima f) (f ∘ xp) (f ∘ xq) = 0 := by
  let f : Fin 2 → ℝ := ![0, 1]
  let xp : Fin 1 → Fin 2 := fun _ ↦ 1
  let xq : Fin 1 → Fin 2 := fun _ ↦ 0
  refine ⟨Fin 2, inferInstance, inferInstance, f, xp, xq, monotone_const, monotone_const, ?_⟩
  have hopt : optima f = 0 := by
    apply le_antisymm (optima_le f 0)
    rw [le_optima_iff]
    intro x
    fin_cases x <;> norm_num [f]
  have hp : ∀ i : Fin 1, (f ∘ xp) i = 1 := fun _ ↦ rfl
  have hq : ∀ i : Fin 1, (f ∘ xq) i = 0 := fun _ ↦ rfl
  have hub : universeBest (f ∘ xp) (f ∘ xq) = 0 := by
    apply le_antisymm
    · linarith [universeBest_le_right (f ∘ xp) (f ∘ xq) 0, hq 0]
    · rw [le_universeBest_iff]
      exact ⟨fun i ↦ by rw [hp i]; norm_num, fun i ↦ by rw [hq i]⟩
  have hum : universeMean (f ∘ xp) (f ∘ xq) = 1 / 2 := by
    rw [universeMean_eq_div, Fin.sum_univ_one, Fin.sum_univ_one, hp 0, hq 0]
    norm_num
  have huw : universeWorst (f ∘ xp) (f ∘ xq) = 1 := by
    apply le_antisymm
    · rw [universeWorst_le_iff]
      exact ⟨fun i ↦ by rw [hp i], fun i ↦ by rw [hq i]; norm_num⟩
    · linarith [left_le_universeWorst (f ∘ xp) (f ∘ xq) 0, hp 0]
  have hmat : ∀ i j : Fin 3,
      prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) i j = if i = 2 ∧ j = 2 then 1 else 0 := by
    intro i j
    rw [prasatulMatrix_apply]
    have hset : comparabilityLevel (f ∘ xp) (f ∘ xq) i ∩
        optimalityLevel (optima f) (f ∘ xp) (f ∘ xq) j =
        Finset.univ.filter fun _ : Fin 1 ↦ (i = 2 ∧ j = 2) := by
      ext k
      rw [Finset.mem_inter, mem_comparabilityLevel_fin3, mem_optimalityLevel_fin3,
        hopt, hub, hum, huw, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      fin_cases k
      fin_cases i <;> fin_cases j <;> simp [f, xp, xq] <;> norm_num
    rw [hset]
    fin_cases i <;> fin_cases j <;> decide
  simp only [directComparability_apply, directComparabilityOfMatrix_apply,
    dComparabilityLevel_apply, overallOptimality_apply, overallOptimalityOfMatrix_apply,
    kOptimalityLevel_apply, overallComparability_apply, overallComparabilityOfMatrix_apply,
    kComparabilityLevel_apply, overallTogether_apply, overallTogetherOfMatrix_apply,
    matrixTotal_apply, hmat, Fin.sum_univ_three]
  norm_num

end EndpointAttainment

end Papers.arxiv_2212_00671
