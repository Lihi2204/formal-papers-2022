module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Lu, Yiwei Zhang,
   "t-Deletion-s-Insertion-Burst Correcting Codes", arXiv:2201.10259,
   https://arxiv.org/abs/2201.10259, DOI: https://doi.org/10.1109/tit.2023.3289055. Original
   paper copyright (c) 2022-2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10259.GeneralConstructionAux

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Construction of `(t, s)`-Burst Correcting Codes for `t ≥ 2s`

This module completes the formalization of Section 5 of Lu and Zhang under standard Lean axioms,
building on `GeneralConstructionAux` (which supplies `c21RllCode` and Theorem 4, `svt21BurstCode`
and Theorem 5, `arrayRows`, `arrayEquiv`, and the row-projection lemmas): the decoding trace of
Example 3, the literal `constr2sCode` together with a counterexample at `(n, t, s) = (32, 4, 2)`
and the sharp repair `constr2sRepairedCode` with `P = ⌊log₂(n / (t - s))⌋ + 5` (Theorem 6).

## Main declarations

* `example_three_decoding_trace`: explicit decoding trace for `(n, t, s) = (15, 4, 1)`
  (Example 3).
* `constr2sWithParams`, `constr2sCode`, `constr2sRepairedCode`,
  `constr2s_not_burstCorrecting_counterexample`: Construction 3 and `(32, 4, 2)` counterexample.
* `constr2sWithParams_isBurstCorrecting`, `constr2sRepaired_isBurstCorrecting`,
  `constr2sCode_isBurstCorrecting_of_s_eq_one`, `exists_constr2sWithParams_redundancy_lt`,
  `exists_constr2sRepaired_redundancy_lt`, `exists_constr2sRepaired_redundancy_asymptotic`:
  Theorem 6 correctness and finite-length / asymptotic redundancy bounds.

## Source correspondence (`arXiv:2201.10259`)

* Section 5.1–5.2: Example 3, Construction 3, and Theorem 6. Construction 1 (`c21RllCode`),
  Theorem 4, Construction 2 (`svt21BurstCode`), and Theorem 5 live in `GeneralConstructionAux`.
-/

public section

namespace Papers.arxiv_2201_10259

open InformationTheory.Coding

/-! ### Example 3: explicit decoding trace for `n = 15, t = 4, s = 1` -/

/-- Example 3: decoding `x' = 101010101110` from `x = 101011001101110` under a `(4, 1)`-burst
via the `3 × 5` array representation, RLL-constrained `(2, 1)`-burst decoding of row 1, and
`(2, 1)`-burst-SVT decoding (`P = 3`) of rows 2 and 3. -/
theorem example_three_decoding_trace :
    let x : Fin 15 → ZMod 2 := ![1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0]
    let x' : Fin 12 → ZMod 2 := ![1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0]
    let r0 : Fin 5 → ZMod 2 := ![1, 0, 0, 1, 1]
    let r1 : Fin 5 → ZMod 2 := ![0, 1, 0, 0, 1]
    let r2 : Fin 5 → ZMod 2 := ![1, 1, 1, 1, 0]
    burstEdit (t := 4) x 5 ![0] = x' ∧ x' ∈ burstBall x 4 1 ∧
      arrayRows x 3 (by omega) (by decide) 0 = r0 ∧
      arrayRows x 3 (by omega) (by decide) 1 = r1 ∧
      arrayRows x 3 (by omega) (by decide) 2 = r2 ∧
      arrayRows x' 3 (by omega) (by decide) 0 = ![1, 0, 1, 1] ∧
      arrayRows x' 3 (by omega) (by decide) 1 = ![0, 1, 0, 1] ∧
      arrayRows x' 3 (by omega) (by decide) 2 = ![1, 0, 1, 0] ∧
      r0 ∈ c21RllCode 5 1 3 5 ∧
      r1 ∈ svt21BurstCode 5 3 2 2 ∧
      r2 ∈ svt21BurstCode 5 3 0 0 ∧
      (∀ d : Fin 5, TauCeti.deleteAt r0 d = ![1, 0, 1, 1] → d.1 = 1 ∨ d.1 = 2) ∧
      (∀ u ∈ svt21BurstCode 5 3 2 2, ∀ i < 3, ∀ y : Fin 1 → ZMod 2,
        i + 2 ≤ 5 → burstEdit (t := 2) u i y = ![0, 1, 0, 1] → u = r1) ∧
      (∀ u ∈ svt21BurstCode 5 3 0 0, ∀ i < 3, ∀ y : Fin 1 → ZMod 2,
        i + 2 ≤ 5 → burstEdit (t := 2) u i y = ![1, 0, 1, 0] → u = r2) := by
  intro x x' r0 r1 r2
  have hburst : burstEdit (t := 4) x 5 ![0] = x' := by
    ext j; fin_cases j <;> rw [burstEdit_def] <;> decide
  refine ⟨hburst, hburst ▸ burstEdit_mem_burstBall x (by omega) ![0],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext j; simp only [arrayRows_apply]; fin_cases j <;> decide
  · ext j; simp only [arrayRows_apply]; fin_cases j <;> decide
  · ext j; simp only [arrayRows_apply]; fin_cases j <;> decide
  · ext j; simp only [arrayRows_apply]; fin_cases j <;> decide
  · ext j; simp only [arrayRows_apply]; fin_cases j <;> decide
  · ext j; simp only [arrayRows_apply]; fin_cases j <;> decide
  · rw [mem_c21RllCode_iff, mem_schoenyTwoOneBurstCode_iff, mem_rllCode_iff,
      TauCeti.vtSyndrome_one_eq, ← TauCeti.sum_val_eq_hammingNorm]; decide
  · rw [mem_svt21BurstCode_iff, TauCeti.vtSyndrome_one_eq, ← TauCeti.sum_val_eq_hammingNorm]
    decide
  · rw [mem_svt21BurstCode_iff, TauCeti.vtSyndrome_one_eq, ← TauCeti.sum_val_eq_hammingNorm]
    decide
  · intro d hd
    fin_cases d
    · exact absurd (congrFun hd 0) (by decide)
    · left; rfl
    · right; rfl
    · exact absurd (congrFun hd 2) (by decide)
    · exact absurd (congrFun hd 2) (by decide)
  · intro u hu i hi y hi2 hy
    refine svt21BurstCode_interval_unique (by omega : 2 ≤ 3) hu ?_ hi2 (by omega : 1 + 2 ≤ 5)
      (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega) (y₁ := y) (y₂ := ![1]) ?_
    · rw [mem_svt21BurstCode_iff, TauCeti.vtSyndrome_one_eq, ← TauCeti.sum_val_eq_hammingNorm]
      decide
    · rw [hy]; ext j; fin_cases j <;> rw [burstEdit_def] <;> decide
  · intro u hu i hi y hi2 hy
    refine svt21BurstCode_interval_unique (by omega : 2 ≤ 3) hu ?_ hi2 (by omega : 1 + 2 ≤ 5)
      (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega) (y₁ := y) (y₂ := ![0]) ?_
    · rw [mem_svt21BurstCode_iff, TauCeti.vtSyndrome_one_eq, ← TauCeti.sum_val_eq_hammingNorm]
      decide
    · rw [hy]; ext j; fin_cases j <;> rw [burstEdit_def] <;> decide

/-! ### Construction 3 (`constr2s`), `(32, 4, 2)` counterexample, and sharp repair -/

/-- Parameterized general construction `C_{t,s}` with explicit RLL run bound `R` and
interval-SVT width `P`. -/
def constr2sWithParams (n t s : ℕ) (hm : 0 < t - s) (hdiv : (t - s) ∣ n) (R P : ℕ)
    (a : ZMod (2 * (n / (t - s)) - 1)) (b : ZMod 4)
    (c : Fin (t - s - 1) → ZMod (2 * P - 1)) (d : Fin (t - s - 1) → ZMod 4) :
    Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun x ↦
    arrayRows x (t - s) hm hdiv ⟨0, hm⟩ ∈ c21RllCode (n / (t - s)) a b R ∧
      ∀ i : Fin (t - s - 1),
        arrayRows x (t - s) hm hdiv ⟨i.1 + 1, by omega⟩ ∈
          svt21BurstCode (n / (t - s)) P (c i) (d i)

theorem constr2sWithParams_def (n t s : ℕ) (hm : 0 < t - s) (hdiv : (t - s) ∣ n) (R P : ℕ)
    (a : ZMod (2 * (n / (t - s)) - 1)) (b : ZMod 4)
    (c : Fin (t - s - 1) → ZMod (2 * P - 1)) (d : Fin (t - s - 1) → ZMod 4) :
    constr2sWithParams n t s hm hdiv R P a b c d =
      Finset.univ.filter fun x ↦
        arrayRows x (t - s) hm hdiv ⟨0, hm⟩ ∈ c21RllCode (n / (t - s)) a b R ∧
          ∀ i : Fin (t - s - 1),
            arrayRows x (t - s) hm hdiv ⟨i.1 + 1, by omega⟩ ∈
              svt21BurstCode (n / (t - s)) P (c i) (d i) := by
  unfold constr2sWithParams; rfl

@[simp, grind =]
theorem mem_constr2sWithParams_iff {n t s : ℕ} {hm : 0 < t - s} {hdiv : (t - s) ∣ n} {R P : ℕ}
    {a : ZMod (2 * (n / (t - s)) - 1)} {b : ZMod 4}
    {c : Fin (t - s - 1) → ZMod (2 * P - 1)} {d : Fin (t - s - 1) → ZMod 4}
    {x : Fin n → ZMod 2} :
    x ∈ constr2sWithParams n t s hm hdiv R P a b c d ↔
      arrayRows x (t - s) hm hdiv ⟨0, hm⟩ ∈ c21RllCode (n / (t - s)) a b R ∧
        ∀ i : Fin (t - s - 1),
          arrayRows x (t - s) hm hdiv ⟨i.1 + 1, by omega⟩ ∈
            svt21BurstCode (n / (t - s)) P (c i) (d i) := by
  rw [constr2sWithParams_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

/-- Literal Construction 3 using `R = ⌊log₂(n / (t - s))⌋ + 3` and
`P = ⌊log₂(n / (t - s))⌋ + 4`. -/
noncomputable def constr2sCode (n t s : ℕ) (hm : 0 < t - s) (hdiv : (t - s) ∣ n)
    (a : ZMod (2 * (n / (t - s)) - 1)) (b : ZMod 4)
    (c : Fin (t - s - 1) → ZMod (2 * (Nat.floor (Real.logb 2 ((n / (t - s) : ℕ) : ℝ)) + 4) - 1))
    (d : Fin (t - s - 1) → ZMod 4) : Finset (Fin n → ZMod 2) :=
  constr2sWithParams n t s hm hdiv
    (Nat.floor (Real.logb 2 ((n / (t - s) : ℕ) : ℝ)) + 3)
    (Nat.floor (Real.logb 2 ((n / (t - s) : ℕ) : ℝ)) + 4) a b c d

theorem constr2sCode_def (n t s : ℕ) (hm : 0 < t - s) (hdiv : (t - s) ∣ n)
    (a : ZMod (2 * (n / (t - s)) - 1)) (b : ZMod 4)
    (c : Fin (t - s - 1) → ZMod (2 * (Nat.floor (Real.logb 2 ((n / (t - s) : ℕ) : ℝ)) + 4) - 1))
    (d : Fin (t - s - 1) → ZMod 4) :
    constr2sCode n t s hm hdiv a b c d =
      constr2sWithParams n t s hm hdiv
        (Nat.floor (Real.logb 2 ((n / (t - s) : ℕ) : ℝ)) + 3)
        (Nat.floor (Real.logb 2 ((n / (t - s) : ℕ) : ℝ)) + 4) a b c d := by
  unfold constr2sCode; rfl

@[simp, grind =]
theorem mem_constr2sCode_iff {n t s : ℕ} {hm : 0 < t - s} {hdiv : (t - s) ∣ n}
    {a : ZMod (2 * (n / (t - s)) - 1)} {b : ZMod 4}
    {c : Fin (t - s - 1) → ZMod (2 * (Nat.floor (Real.logb 2 ((n / (t - s) : ℕ) : ℝ)) + 4) - 1)}
    {d : Fin (t - s - 1) → ZMod 4} {x : Fin n → ZMod 2} :
    x ∈ constr2sCode n t s hm hdiv a b c d ↔
      x ∈ constr2sWithParams n t s hm hdiv
        (Nat.floor (Real.logb 2 ((n / (t - s) : ℕ) : ℝ)) + 3)
        (Nat.floor (Real.logb 2 ((n / (t - s) : ℕ) : ℝ)) + 4) a b c d := by
  rw [constr2sCode_def]

/-- Repaired Construction 3 with `R = ⌊log₂(n / (t - s))⌋ + 3` and
`P = ⌊log₂(n / (t - s))⌋ + 5`, which corrects every `(t, s)`-burst when `1 ≤ s` and
`2 * s ≤ t`. -/
noncomputable def constr2sRepairedCode (n t s : ℕ) (hm : 0 < t - s) (hdiv : (t - s) ∣ n)
    (a : ZMod (2 * (n / (t - s)) - 1)) (b : ZMod 4)
    (c : Fin (t - s - 1) → ZMod (2 * (Nat.floor (Real.logb 2 ((n / (t - s) : ℕ) : ℝ)) + 5) - 1))
    (d : Fin (t - s - 1) → ZMod 4) : Finset (Fin n → ZMod 2) :=
  constr2sWithParams n t s hm hdiv
    (Nat.floor (Real.logb 2 ((n / (t - s) : ℕ) : ℝ)) + 3)
    (Nat.floor (Real.logb 2 ((n / (t - s) : ℕ) : ℝ)) + 5) a b c d

theorem constr2sRepairedCode_def (n t s : ℕ) (hm : 0 < t - s) (hdiv : (t - s) ∣ n)
    (a : ZMod (2 * (n / (t - s)) - 1)) (b : ZMod 4)
    (c : Fin (t - s - 1) → ZMod (2 * (Nat.floor (Real.logb 2 ((n / (t - s) : ℕ) : ℝ)) + 5) - 1))
    (d : Fin (t - s - 1) → ZMod 4) :
    constr2sRepairedCode n t s hm hdiv a b c d =
      constr2sWithParams n t s hm hdiv
        (Nat.floor (Real.logb 2 ((n / (t - s) : ℕ) : ℝ)) + 3)
        (Nat.floor (Real.logb 2 ((n / (t - s) : ℕ) : ℝ)) + 5) a b c d := by
  unfold constr2sRepairedCode; rfl

@[simp, grind =]
theorem mem_constr2sRepairedCode_iff {n t s : ℕ} {hm : 0 < t - s} {hdiv : (t - s) ∣ n}
    {a : ZMod (2 * (n / (t - s)) - 1)} {b : ZMod 4}
    {c : Fin (t - s - 1) → ZMod (2 * (Nat.floor (Real.logb 2 ((n / (t - s) : ℕ) : ℝ)) + 5) - 1)}
    {d : Fin (t - s - 1) → ZMod 4} {x : Fin n → ZMod 2} :
    x ∈ constr2sRepairedCode n t s hm hdiv a b c d ↔
      x ∈ constr2sWithParams n t s hm hdiv
        (Nat.floor (Real.logb 2 ((n / (t - s) : ℕ) : ℝ)) + 3)
        (Nat.floor (Real.logb 2 ((n / (t - s) : ℕ) : ℝ)) + 5) a b c d := by
  rw [constr2sRepairedCode_def]

private def ceRow0 (j : Fin 16) : ZMod 2 :=
  if 3 ≤ j.1 ∧ j.1 ≤ 9 then 1 else 0

private def ceRow1x (j : Fin 16) : ZMod 2 :=
  if 1 ≤ j.1 ∧ j.1 ≤ 3 then 1 else 0

private def ceRow1y (j : Fin 16) : ZMod 2 :=
  if j.1 = 2 ∨ j.1 = 9 ∨ j.1 = 10 then 1 else 0

private lemma ceRow0_mem : ceRow0 ∈ c21RllCode 16 18 3 7 := by
  rw [mem_c21RllCode_iff, mem_schoenyTwoOneBurstCode_iff, mem_rllCode_iff,
    TauCeti.vtSyndrome_one_eq, ← TauCeti.sum_val_eq_hammingNorm]; decide

private lemma ceRow1x_vt : TauCeti.vtSyndrome 1 ceRow1x = 9 := by
  rw [TauCeti.vtSyndrome_one_eq]; decide

private lemma ceRow1y_vt : TauCeti.vtSyndrome 1 ceRow1y = 24 := by
  rw [TauCeti.vtSyndrome_one_eq]; decide

private lemma ceRow1x_wt : (hammingNorm ceRow1x : ZMod 4) = 3 := by
  rw [← TauCeti.sum_val_eq_hammingNorm]; decide

private lemma ceRow1y_wt : (hammingNorm ceRow1y : ZMod 4) = 3 := by
  rw [← TauCeti.sum_val_eq_hammingNorm]; decide

private lemma ceRow0_burst_eq :
    burstEdit (t := 2) ceRow0 2 ![0] = burstEdit (t := 2) ceRow0 9 ![0] := by
  rw [burstEdit_def, burstEdit_def]; decide

private lemma ceRow1_burst_eq :
    burstEdit (t := 2) ceRow1x 1 ![0] = burstEdit (t := 2) ceRow1y 9 ![0] := by
  rw [burstEdit_def, burstEdit_def]; decide

private lemma ce_log16 :
    Nat.floor (Real.logb 2 ((32 / (4 - 2) : ℕ) : ℝ)) = 4 := by
  have hlog : Real.logb 2 ((32 / (4 - 2) : ℕ) : ℝ) = 4 := by
    have h16 : ((32 / (4 - 2) : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.logb_pow]; norm_num
  rw [hlog]; exact Nat.floor_natCast 4

private lemma ce_vt24_eq_9 :
    ((24 : ℕ) : ZMod (2 * (Nat.floor (Real.logb 2 ((32 / (4 - 2) : ℕ) : ℝ)) + 4) - 1)) = 9 := by
  have hm15 : 2 * (Nat.floor (Real.logb 2 ((32 / (4 - 2) : ℕ) : ℝ)) + 4) - 1 = 15 := by
    rw [ce_log16]
  rw [show (9 : ZMod (2 * (Nat.floor (Real.logb 2 ((32 / (4 - 2) : ℕ) : ℝ)) + 4) - 1)) =
    ((9 : ℕ) : ZMod _) by norm_num, ZMod.natCast_eq_natCast_iff, hm15]
  decide

/-- Counterexample to `(t, s)`-burst correction for literal Construction 3 at
`(n, t, s) = (32, 4, 2)`: the two distinct codewords `x` and `y` share row 1
`0001111111000000` (max run length `7 = ⌊log₂ 16⌋ + 3`) and have row 2 equal to
`0111000000000000` and `0010000001100000` (with `c₂ = 9 : ZMod 15`, `d₂ = 3 : ZMod 4`),
yet share a common `(4, 2)`-burst output `burstEdit x 3 ![0, 0] = burstEdit y 18 ![0, 0]`. -/
theorem constr2s_not_burstCorrecting_counterexample
    (hm : 0 < 4 - 2) (hdiv : (4 - 2) ∣ 32) :
    let a : ZMod (2 * (32 / (4 - 2)) - 1) := 18
    let b : ZMod 4 := 3
    let c : Fin (4 - 2 - 1) →
        ZMod (2 * (Nat.floor (Real.logb 2 ((32 / (4 - 2) : ℕ) : ℝ)) + 4) - 1) :=
      fun _ ↦ 9
    let d : Fin (4 - 2 - 1) → ZMod 4 := fun _ ↦ 3
    let r0 : Fin 16 → ZMod 2 := ![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]
    let r1x : Fin 16 → ZMod 2 := ![0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    let r1y : Fin 16 → ZMod 2 := ![0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0]
    let x : Fin 32 → ZMod 2 := (arrayEquiv 32 (4 - 2) hm hdiv (ZMod 2)).symm ![r0, r1x]
    let y : Fin 32 → ZMod 2 := (arrayEquiv 32 (4 - 2) hm hdiv (ZMod 2)).symm ![r0, r1y]
    x ∈ constr2sCode 32 4 2 hm hdiv a b c d ∧
      y ∈ constr2sCode 32 4 2 hm hdiv a b c d ∧
      x ≠ y ∧
      ¬ Disjoint (burstBall x 4 2) (burstBall y 4 2) ∧
      ¬ IsBurstCorrecting (constr2sCode 32 4 2 hm hdiv a b c d : Set (Fin 32 → ZMod 2)) 4 2 := by
  intro a b c d r0 r1x r1y x y
  have hr0_eq : r0 = ceRow0 := by decide
  have hr1x_eq : r1x = ceRow1x := by decide
  have hr1y_eq : r1y = ceRow1y := by decide
  have hx_eq : x = (arrayEquiv 32 (4 - 2) hm hdiv (ZMod 2)).symm ![ceRow0, ceRow1x] := by
    dsimp only [x]; rw [hr0_eq, hr1x_eq]
  have hy_eq : y = (arrayEquiv 32 (4 - 2) hm hdiv (ZMod 2)).symm ![ceRow0, ceRow1y] := by
    dsimp only [y]; rw [hr0_eq, hr1y_eq]
  have hx0 : arrayRows x (4 - 2) hm hdiv ⟨0, hm⟩ = ceRow0 := by
    rw [hx_eq, arrayRows_arrayEquiv_symm]; rfl
  have hy0 : arrayRows y (4 - 2) hm hdiv ⟨0, hm⟩ = ceRow0 := by
    rw [hy_eq, arrayRows_arrayEquiv_symm]; rfl
  have hx1 : arrayRows x (4 - 2) hm hdiv ⟨1, by omega⟩ = ceRow1x := by
    rw [hx_eq, arrayRows_arrayEquiv_symm]; rfl
  have hy1 : arrayRows y (4 - 2) hm hdiv ⟨1, by omega⟩ = ceRow1y := by
    rw [hy_eq, arrayRows_arrayEquiv_symm]; rfl
  have hR : Nat.floor (Real.logb 2 ((32 / (4 - 2) : ℕ) : ℝ)) + 3 = 7 := by rw [ce_log16]
  have hne : x ≠ y := by
    intro h
    have h1 := congrFun (congrArg (fun u ↦ arrayRows u (4 - 2) hm hdiv ⟨1, by omega⟩) h) 1
    rw [hx1, hy1] at h1; revert h1; decide
  have hdiv' : 2 ∣ (32 - 4 + 2) := by decide
  have hburst : burstEdit (t := 4) x 3 ![0, 0] = burstEdit (t := 4) y 18 ![0, 0] := by
    apply arrayRows_injective (hm := hm) hdiv'; funext r
    have hpx := arrayRows_burstEdit_cases (n := 32) (t := 4) (s := 2) (by omega) (by omega)
      hdiv (x := x) (i := 3) (by omega) ![0, 0] r
    have hpy := arrayRows_burstEdit_cases (n := 32) (t := 4) (s := 2) (by omega) (by omega)
      hdiv (x := y) (i := 18) (by omega) ![0, 0] r
    fin_cases r
    · have hrx := hpx.2.1 (by decide)
      have hry := hpy.1 (by decide) (by decide)
      have heq := (hrx.2.trans (by rw [hx0, hy0]; exact ceRow0_burst_eq)).trans hry.symm
      exact funext fun j ↦ congrFun heq j
    · have hrx := hpx.1 (by decide) (by decide)
      have hry := hpy.1 (by decide) (by decide)
      have heq := (hrx.trans (by rw [hx1, hy1]; exact ceRow1_burst_eq)).trans hry.symm
      exact funext fun j ↦ congrFun heq j
  have hmx : burstEdit (t := 4) x 3 ![0, 0] ∈ burstBall x 4 2 :=
    burstEdit_mem_burstBall x (i := 3) (by omega) ![0, 0]
  have hmy : burstEdit (t := 4) x 3 ![0, 0] ∈ burstBall y 4 2 :=
    hburst ▸ burstEdit_mem_burstBall y (i := 18) (by omega) ![0, 0]
  have hndisj : ¬ Disjoint (burstBall x 4 2) (burstBall y 4 2) := fun hdisj ↦
    Finset.disjoint_left.mp hdisj hmx hmy
  constructor
  · rw [mem_constr2sCode_iff, mem_constr2sWithParams_iff, hR, hx0]
    refine ⟨ceRow0_mem, fun i ↦ ?_⟩
    fin_cases i; rw [mem_svt21BurstCode_iff, hx1, ceRow1x_vt, ceRow1x_wt]; exact ⟨rfl, rfl⟩
  constructor
  · rw [mem_constr2sCode_iff, mem_constr2sWithParams_iff, hR, hy0]
    refine ⟨ceRow0_mem, fun i ↦ ?_⟩
    fin_cases i; rw [mem_svt21BurstCode_iff, hy1, ceRow1y_vt, ceRow1y_wt]
    exact ⟨ce_vt24_eq_9, rfl⟩
  constructor
  · exact hne
  constructor
  · exact hndisj
  rw [isBurstCorrecting_iff_unique]; push Not
  refine ⟨x, ?_, y, ?_, burstEdit (t := 4) x 3 ![0, 0], hmx, hmy, hne⟩
  · rw [Finset.mem_coe, mem_constr2sCode_iff, mem_constr2sWithParams_iff, hR, hx0]
    refine ⟨ceRow0_mem, fun i ↦ ?_⟩
    fin_cases i; rw [mem_svt21BurstCode_iff, hx1, ceRow1x_vt, ceRow1x_wt]; exact ⟨rfl, rfl⟩
  · rw [Finset.mem_coe, mem_constr2sCode_iff, mem_constr2sWithParams_iff, hR, hy0]
    refine ⟨ceRow0_mem, fun i ↦ ?_⟩
    fin_cases i; rw [mem_svt21BurstCode_iff, hy1, ceRow1y_vt, ceRow1y_wt]
    exact ⟨ce_vt24_eq_9, rfl⟩

/-! ### Theorem 6: `(t, s)`-burst correction and redundancy bounds -/

/-- Generalized Theorem 6: `constr2sWithParams n t s hm hdiv R P a b c d`
is `(t, s)`-burst correcting whenever `1 ≤ s`, `2 * s ≤ t`, `2 ≤ P`, and either `R + 2 ≤ P`
or (`s = 1` and `R + 1 ≤ P`). -/
theorem constr2sWithParams_isBurstCorrecting {n t s R P : ℕ}
    (hs : 1 ≤ s) (hts : 2 * s ≤ t) (hm : 0 < t - s) (hdiv : (t - s) ∣ n)
    (hP2 : 2 ≤ P) (hPR : R + 2 ≤ P ∨ (s = 1 ∧ R + 1 ≤ P))
    (a : ZMod (2 * (n / (t - s)) - 1)) (b : ZMod 4)
    (c : Fin (t - s - 1) → ZMod (2 * P - 1)) (d : Fin (t - s - 1) → ZMod 4) :
    IsBurstCorrecting
      (constr2sWithParams n t s hm hdiv R P a b c d : Set (Fin n → ZMod 2)) t s := by
  by_cases htn : t ≤ n
  · rw [isBurstCorrecting_iff_unique]
    intro x hx y hy z hzx hzy
    rw [Finset.mem_coe, mem_constr2sWithParams_iff] at hx hy
    rw [mem_burstBall_iff] at hzx hzy
    rcases hzx with ⟨i₁, hi₁, w₁, rfl⟩
    rcases hzy with ⟨i₂, hi₂, w₂, heqz⟩
    have hdiv' : (t - s) ∣ (n - t + s) := dvd_sub_of_sub_eq (by omega) htn hdiv
    have hk : 2 ≤ n / (t - s) := array_k_ge_two hs hts htn hdiv
    have hklen : n / (t - s) - 1 = (n - t + s) / (t - s) :=
      array_k_sub_one_eq hs hts htn hdiv
    let x₀ := arrayRows x (t - s) hm hdiv ⟨0, hm⟩
    let y₀ := arrayRows y (t - s) hm hdiv ⟨0, hm⟩
    let z₀ : Fin (n / (t - s) - 1) → ZMod 2 :=
      arrayRows (burstEdit x i₁ w₁) (t - s) hm hdiv' ⟨0, hm⟩ ∘ finCongr hklen
    have hz₀_eq :
        arrayRows (burstEdit y i₂ w₂) (t - s) hm hdiv' ⟨0, hm⟩ ∘ finCongr hklen = z₀ := by
      rw [heqz]
    have hz₀_ball_x := row0_mem_burstBall hs hts hm hdiv hdiv' hk hklen x hi₁ w₁
    have hz₀_ball_y := row0_mem_burstBall hs hts hm hdiv hdiv' hk hklen y hi₂ w₂
    rw [hz₀_eq] at hz₀_ball_y
    have hrow0 : x₀ = y₀ :=
      (c21RllCode_isBurstCorrecting (n / (t - s)) a b R).eq_of_mem_burstBall
        (Finset.mem_coe.mpr hx.1) (Finset.mem_coe.mpr hy.1) hz₀_ball_x hz₀_ball_y
    let u₀ : Fin (n / (t - s)) → ZMod 2 := x₀
    have hy₀_eq : y₀ = u₀ := hrow0.symm
    have hrow0_rll : u₀ ∈ rllCode (n / (t - s)) R := by
      have hx0 := hx.1; rw [mem_c21RllCode_iff] at hx0; exact hx0.2
    have hrest : ∀ (i : Fin (t - s - 1)),
        arrayRows x (t - s) hm hdiv ⟨i.1 + 1, by omega⟩ =
          arrayRows y (t - s) hm hdiv ⟨i.1 + 1, by omega⟩ := by
      by_cases hdel : ∃ d₀ : Fin (n / (t - s)), TauCeti.deleteAt u₀ d₀ = z₀
      · obtain ⟨d₀, hd₀⟩ := hdel
        let D : Finset ℕ := (Finset.univ.filter fun d : Fin (n / (t - s)) ↦
          TauCeti.deleteAt u₀ d = z₀).image Fin.val
        have hD_ne : D.Nonempty := ⟨d₀.1, Finset.mem_image.mpr
          ⟨d₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₀⟩, rfl⟩⟩
        let c₁ := D.min' hD_ne
        let c₂ := D.max' hD_ne
        obtain ⟨d_min, hd_min_filt, hd_min_val⟩ := Finset.mem_image.mp (Finset.min'_mem D hD_ne)
        obtain ⟨d_max, hd_max_filt, hd_max_val⟩ := Finset.mem_image.mp (Finset.max'_mem D hD_ne)
        have hc_lt : c₂ < c₁ + R := by
          dsimp only [c₁, c₂]; rw [← hd_min_val, ← hd_max_val]
          exact deleteAt_eq_interval_of_mem_rllCode hrow0_rll
            (by rw [hd_min_val, hd_max_val]; exact Finset.min'_le D c₂ (Finset.max'_mem D hD_ne))
            ((Finset.mem_filter.mp hd_min_filt).2.trans
              (Finset.mem_filter.mp hd_max_filt).2.symm)
        have hc_mem : ∀ d : Fin (n / (t - s)),
            TauCeti.deleteAt u₀ d = z₀ → c₁ ≤ d.1 ∧ d.1 ≤ c₂ := fun d hd ↦
          have hmem : d.1 ∈ D :=
            Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩
          ⟨Finset.min'_le D d.1 hmem, Finset.le_max' D d.1 hmem⟩
        have hc₂_lt_hi : c₂ < (if s = 1 then c₁ - 1 else c₁ - 2) + P := by
          rcases hPR with hP2R | ⟨hs1, hP1R⟩
          · split_ifs <;> omega
          · simp only [hs1, ↓reduceIte]; omega
        have hx_row :=
          row_interval_of_del hs hts hm hdiv hdiv' hk hklen x hi₁ w₁ rfl rfl hd₀ hc_mem
        have hy_row :=
          row_interval_of_del hs hts hm hdiv hdiv' hk hklen y hi₂ w₂ hy₀_eq hz₀_eq hd₀ hc_mem
        intro i; let r : Fin (t - s) := ⟨i.1 + 1, by omega⟩
        obtain ⟨px, wx, hlo_x, hhi_x, hpx2, hbx⟩ := hx_row r
        obtain ⟨py, wy, hlo_y, hhi_y, hpy2, hby⟩ := hy_row r
        have hbeq : burstEdit (t := 2) (arrayRows x (t - s) hm hdiv r) px wx =
            burstEdit (t := 2) (arrayRows y (t - s) hm hdiv r) py wy := by
          rw [← hbx, ← hby, heqz]
        exact svt21BurstCode_interval_unique hP2 (hx.2 i) (hy.2 i) hpx2 hpy2 hlo_x
          (by omega) hlo_y (by omega) hbeq
      · obtain ⟨p₁, hp₁, b₁, hadj₁, hb₁, hx_row⟩ :=
          row_interval_of_adj hs hts hm hdiv hdiv' hk hklen x hi₁ w₁ rfl rfl hdel
        obtain ⟨p₂, hp₂, b₂, hadj₂, hb₂, hy_row⟩ :=
          row_interval_of_adj hs hts hm hdiv hdiv' hk hklen y hi₂ w₂ hy₀_eq hz₀_eq hdel
        have hp_eq : p₁ = p₂ :=
          burstEdit_two_one_adj_unique u₀ hp₁ hp₂ hadj₁ hadj₂ (hb₁.symm.trans hb₂)
        subst hp_eq
        intro i; let r : Fin (t - s) := ⟨i.1 + 1, by omega⟩
        obtain ⟨px, wx, hlo_x, hhi_x, hpx2, hbx⟩ := hx_row r
        obtain ⟨py, wy, hlo_y, hhi_y, hpy2, hby⟩ := hy_row r
        have hbeq : burstEdit (t := 2) (arrayRows x (t - s) hm hdiv r) px wx =
            burstEdit (t := 2) (arrayRows y (t - s) hm hdiv r) py wy := by
          rw [← hbx, ← hby, heqz]
        exact svt21BurstCode_interval_unique hP2 (hx.2 i) (hy.2 i) hpx2 hpy2
          hlo_x (by omega) hlo_y (by omega) hbeq
    apply arrayRows_injective hm hdiv; funext r
    rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
    · rw [show r = ⟨0, hm⟩ from Fin.ext hr0]; exact hrow0
    · let i : Fin (t - s - 1) := ⟨r.1 - 1, by omega⟩
      rw [show r = ⟨i.1 + 1, by omega⟩ from Fin.ext (by simp [i]; omega)]; exact hrest i
  · rw [isBurstCorrecting_iff_unique]; intro x _ y _ z hzx _
    rw [mem_burstBall_iff] at hzx; rcases hzx with ⟨i, hi, _⟩; omega

/-- Theorem 6 (correctness for the repaired Construction 3): for `1 ≤ s`,
`2 * s ≤ t`, and `(t - s) ∣ n`, `constr2sRepairedCode` with `P = ⌊log₂(n / (t - s))⌋ + 5`
is `(t, s)`-burst correcting. -/
theorem constr2sRepaired_isBurstCorrecting {n t s : ℕ}
    (hs : 1 ≤ s) (hts : 2 * s ≤ t) (hm : 0 < t - s) (hdiv : (t - s) ∣ n)
    (a : ZMod (2 * (n / (t - s)) - 1)) (b : ZMod 4)
    (c : Fin (t - s - 1) →
      ZMod (2 * (Nat.floor (Real.logb 2 ((n / (t - s) : ℕ) : ℝ)) + 5) - 1))
    (d : Fin (t - s - 1) → ZMod 4) :
    IsBurstCorrecting
      (constr2sRepairedCode n t s hm hdiv a b c d : Set (Fin n → ZMod 2)) t s := by
  rw [constr2sRepairedCode_def]
  exact constr2sWithParams_isBurstCorrecting hs hts hm hdiv (by omega)
    (Or.inl (by omega)) a b c d

/-- When `s = 1`, literal Construction 3 (`P = ⌊log₂(n / (t - 1))⌋ + 4`) is already
`(t, 1)`-burst correcting for `2 ≤ t`. -/
theorem constr2sCode_isBurstCorrecting_of_s_eq_one {n t : ℕ}
    (ht : 2 ≤ t) (hm : 0 < t - 1) (hdiv : (t - 1) ∣ n)
    (a : ZMod (2 * (n / (t - 1)) - 1)) (b : ZMod 4)
    (c : Fin (t - 1 - 1) →
      ZMod (2 * (Nat.floor (Real.logb 2 ((n / (t - 1) : ℕ) : ℝ)) + 4) - 1))
    (d : Fin (t - 1 - 1) → ZMod 4) :
    IsBurstCorrecting (constr2sCode n t 1 hm hdiv a b c d : Set (Fin n → ZMod 2)) t 1 := by
  rw [constr2sCode_def]
  exact constr2sWithParams_isBurstCorrecting (by omega) (by omega) hm hdiv (by omega)
    (Or.inr ⟨rfl, by omega⟩) a b c d

/-- Finite-length redundancy bound for `constr2sWithParams` when
`R = ⌊log₂(n / (t - s))⌋ + 3` and `1 ≤ P`. -/
theorem exists_constr2sWithParams_redundancy_lt {n t s P : ℕ}
    (hm : 0 < t - s) (hdiv : (t - s) ∣ n) (hk : 1 ≤ n / (t - s)) (hP : 1 ≤ P) :
    let k := n / (t - s)
    let R := Nat.floor (Real.logb 2 (k : ℝ)) + 3
    ∃ (a : ZMod (2 * k - 1)) (b : ZMod 4)
      (c : Fin (t - s - 1) → ZMod (2 * P - 1)) (d : Fin (t - s - 1) → ZMod 4),
      (constr2sWithParams n t s hm hdiv R P a b c d).Nonempty ∧
        redundancy (constr2sWithParams n t s hm hdiv R P a b c d) <
          Real.logb 2 (k : ℝ) + 4 + ((t - s - 1 : ℕ) : ℝ) * (Real.logb 2 (P : ℝ) + 3) := by
  intro k R
  have : NeZero (2 * k - 1) := ⟨by omega⟩
  have : NeZero (2 * P - 1) := ⟨by omega⟩
  let m := t - s
  let A : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter fun x ↦ arrayRows x m hm hdiv ⟨0, hm⟩ ∈ rllCode k R
  let embed : (Fin k → ZMod 2) × (Fin (m - 1) → Fin k → ZMod 2) → (Fin n → ZMod 2) :=
    fun p ↦ (arrayEquiv n m hm hdiv (ZMod 2)).symm fun r ↦
      if hr : r.1 = 0 then p.1 else p.2 ⟨r.1 - 1, by omega⟩
  have hembed_inj : Function.Injective embed := by
    intro p₁ p₂ h
    have h' := congrArg (fun x ↦ arrayRows x m hm hdiv) h
    simp only [embed, arrayRows_arrayEquiv_symm] at h'
    ext1
    · simpa using congrFun h' ⟨0, hm⟩
    · ext i j; simpa using congrFun (congrFun h' ⟨i.1 + 1, by omega⟩) j
  have hA_card : 2 ^ (n - 1) ≤ A.card := by
    let S := rllCode k R ×ˢ (Finset.univ : Finset (Fin (m - 1) → Fin k → ZMod 2))
    have hsub : S.image embed ⊆ A := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_product] at hp; rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h0 : arrayRows (embed p) m hm hdiv ⟨0, hm⟩ = p.1 := by
        simp [embed, arrayRows_arrayEquiv_symm]
      rw [h0]; exact hp.1
    have hS_card : S.card = (rllCode k R).card * (2 ^ k) ^ (m - 1) := by
      simp [S, Finset.card_product, Finset.card_univ, ZMod.card]
    have hexp : (k - 1) + k * (m - 1) = n - 1 := by
      have hk_le : k ≤ k * m := Nat.le_mul_of_pos_right k hm
      have hn_eq : k * m = n := by rw [Nat.mul_comm]; exact Nat.mul_div_cancel' hdiv
      rw [Nat.mul_sub_left_distrib, mul_one, hn_eq]; omega
    calc 2 ^ (n - 1) = 2 ^ (k - 1) * (2 ^ k) ^ (m - 1) := by rw [← pow_mul, ← pow_add, hexp]
      _ ≤ (rllCode k R).card * (2 ^ k) ^ (m - 1) :=
          Nat.mul_le_mul_right _ (two_pow_sub_one_le_card_rllCode k hk)
      _ = (S.image embed).card := by rw [← hS_card, Finset.card_image_of_injective S hembed_inj]
      _ ≤ A.card := Finset.card_le_card hsub
  let f : (Fin n → ZMod 2) →
      (ZMod (2 * k - 1) × ZMod 4) × (Fin (m - 1) → ZMod (2 * P - 1) × ZMod 4) := fun x ↦
    (((TauCeti.vtSyndrome 1 (arrayRows x m hm hdiv ⟨0, hm⟩) : ZMod (2 * k - 1)),
      (hammingNorm (arrayRows x m hm hdiv ⟨0, hm⟩) : ZMod 4)),
     fun i ↦
       ((TauCeti.vtSyndrome 1 (arrayRows x m hm hdiv ⟨i.1 + 1, by omega⟩) : ZMod (2 * P - 1)),
        (hammingNorm (arrayRows x m hm hdiv ⟨i.1 + 1, by omega⟩) : ZMod 4)))
  let T : Finset ((ZMod (2 * k - 1) × ZMod 4) ×
      (Fin (m - 1) → ZMod (2 * P - 1) × ZMod 4)) := Finset.univ
  let redBound : ℝ :=
    Real.logb 2 (k : ℝ) + 4 + ((m - 1 : ℕ) : ℝ) * (Real.logb 2 (P : ℝ) + 3)
  let bound : ℝ := (2 : ℝ) ^ ((n : ℝ) - redBound)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hbound_pos : 0 < bound := by positivity
  have hcard_T : (T.card : ℝ) =
      ((2 * k - 1 : ℕ) : ℝ) * 4 * (((2 * P - 1 : ℕ) : ℝ) * 4) ^ (m - 1) := by
    simp [T, Finset.card_univ, Fintype.card_prod, ZMod.card]
  have hk_lt : ((2 * k - 1 : ℕ) : ℝ) * 4 < 8 * (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; linarith
  have hP_lt : ((2 * P - 1 : ℕ) : ℝ) * 4 < 8 * (P : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; linarith
  have hT_lt : (T.card : ℝ) < (8 * (k : ℝ)) * (8 * (P : ℝ)) ^ (m - 1) := by
    have hP1_pos : (0 : ℝ) < ((2 * P - 1 : ℕ) : ℝ) * 4 := by
      have : 1 ≤ 2 * P - 1 := by omega
      positivity
    have hP_pow_le := pow_le_pow_left₀ (by positivity) hP_lt.le (m - 1)
    rw [hcard_T]
    calc ((2 * k - 1 : ℕ) : ℝ) * 4 * (((2 * P - 1 : ℕ) : ℝ) * 4) ^ (m - 1)
      _ < (8 * (k : ℝ)) * (((2 * P - 1 : ℕ) : ℝ) * 4) ^ (m - 1) :=
          mul_lt_mul_of_pos_right hk_lt (by positivity)
      _ ≤ (8 * (k : ℝ)) * (8 * (P : ℝ)) ^ (m - 1) :=
          mul_le_mul_of_nonneg_left hP_pow_le (by positivity)
  have hmul_lt : (T.card : ℝ) * bound < (A.card : ℝ) := by
    have h8k : (8 * (k : ℝ)) = (2 : ℝ) ^ (Real.logb 2 (k : ℝ) + 3) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hk_pos]
      norm_num; ring
    have h8P : (8 * (P : ℝ)) ^ (m - 1) =
        (2 : ℝ) ^ (((m - 1 : ℕ) : ℝ) * (Real.logb 2 (P : ℝ) + 3)) := by
      have h8P1 : 8 * (P : ℝ) = (2 : ℝ) ^ (Real.logb 2 (P : ℝ) + 3) := by
        rw [Real.rpow_add (by norm_num),
          Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hP_pos]
        norm_num; ring
      rw [h8P1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
    have hn_ge1 : 1 ≤ n := by rw [(Nat.mul_div_cancel' hdiv).symm]; exact Nat.mul_pos hm hk
    have hpow_eq : (8 * (k : ℝ)) * (8 * (P : ℝ)) ^ (m - 1) * bound = (2 : ℝ) ^ (n - 1 : ℕ) := by
      dsimp only [bound, redBound]
      rw [h8k, h8P, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      have hexp_eq :
          (Real.logb 2 (k : ℝ) + 3 + ((m - 1 : ℕ) : ℝ) * (Real.logb 2 (P : ℝ) + 3)) +
            ((n : ℝ) - (Real.logb 2 (k : ℝ) + 4 +
              ((m - 1 : ℕ) : ℝ) * (Real.logb 2 (P : ℝ) + 3))) = (n : ℝ) - 1 := by ring
      rw [hexp_eq, ← Real.rpow_natCast, Nat.cast_sub hn_ge1, Nat.cast_one]
    calc (T.card : ℝ) * bound < ((8 * (k : ℝ)) * (8 * (P : ℝ)) ^ (m - 1)) * bound :=
          mul_lt_mul_of_pos_right hT_lt hbound_pos
      _ = (2 : ℝ) ^ (n - 1 : ℕ) := hpow_eq
      _ ≤ (A.card : ℝ) := by exact_mod_cast hA_card
  have hlt_sum : T.card • bound < ∑ _ ∈ A, (1 : ℝ) := by simpa [nsmul_eq_mul] using hmul_lt
  obtain ⟨⟨⟨a, b⟩, cd⟩, _, hfib⟩ := Finset.exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum
    (fun _ _ ↦ Finset.mem_univ _) hlt_sum
  let c : Fin (m - 1) → ZMod (2 * P - 1) := fun i ↦ (cd i).1
  let d : Fin (m - 1) → ZMod 4 := fun i ↦ (cd i).2
  have hfilt : (A.filter fun x ↦ f x = ((a, b), cd)) =
      constr2sWithParams n t s hm hdiv R P a b c d := by
    ext x; rw [Finset.mem_filter, Finset.mem_filter, mem_constr2sWithParams_iff,
      mem_c21RllCode_iff, mem_schoenyTwoOneBurstCode_iff]
    simp only [Finset.mem_univ, true_and, f, Prod.ext_iff, funext_iff, c, d,
      mem_svt21BurstCode_iff]; tauto
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hfilt] at hfib
  have hpos_card : 0 < (constr2sWithParams n t s hm hdiv R P a b c d).card := by
    by_contra h0; have heq0 : (constr2sWithParams n t s hm hdiv R P a b c d).card = 0 := by omega
    rw [heq0, Nat.cast_zero] at hfib; linarith
  exact ⟨a, b, c, d, Finset.card_pos.mp hpos_card,
    (redundancy_lt_iff_lt_card hpos_card redBound).mpr hfib⟩

/-- Theorem 6 (finite-length redundancy bound for the repaired Construction 3): for `0 < t - s`,
`(t - s) ∣ n`, and `1 ≤ n / (t - s)`, there exist syndromes `a, b, c, d` making
`constr2sRepairedCode` nonempty with redundancy strictly less than
`log₂(n / (t - s)) + 4 + (t - s - 1) * (log₂(⌊log₂(n / (t - s))⌋ + 5) + 3)`. -/
theorem exists_constr2sRepaired_redundancy_lt {n t s : ℕ}
    (hm : 0 < t - s) (hdiv : (t - s) ∣ n) (hk : 1 ≤ n / (t - s)) :
    let k := n / (t - s)
    let P := Nat.floor (Real.logb 2 (k : ℝ)) + 5
    ∃ (a : ZMod (2 * k - 1)) (b : ZMod 4)
      (c : Fin (t - s - 1) → ZMod (2 * P - 1)) (d : Fin (t - s - 1) → ZMod 4),
      (constr2sRepairedCode n t s hm hdiv a b c d).Nonempty ∧
        redundancy (constr2sRepairedCode n t s hm hdiv a b c d) <
          Real.logb 2 (k : ℝ) + 4 + ((t - s - 1 : ℕ) : ℝ) * (Real.logb 2 (P : ℝ) + 3) := by
  intro k P
  obtain ⟨a, b, c, d, hne, hlt⟩ :=
    exists_constr2sWithParams_redundancy_lt (P := P) hm hdiv hk (by omega)
  exact ⟨a, b, c, d, by simpa [constr2sRepairedCode_def] using hne,
    by simpa [constr2sRepairedCode_def] using hlt⟩

/-- Theorem 6 (asymptotic redundancy bound): for fixed `t, s` with
`0 < t - s`, there exists a constant `C : ℝ` such that for all `n ≥ max 2 (t - s)` with
`(t - s) ∣ n`, there exist syndromes making `constr2sRepairedCode` nonempty with redundancy at
most `log₂ n + (t - s - 1) * log₂(log₂ n) + C`. -/
theorem exists_constr2sRepaired_redundancy_asymptotic {t s : ℕ} (hm : 0 < t - s) :
    ∃ C : ℝ, ∀ n : ℕ, max 2 (t - s) ≤ n → ∀ hdiv : (t - s) ∣ n,
      ∃ (a : ZMod (2 * (n / (t - s)) - 1)) (b : ZMod 4)
        (c : Fin (t - s - 1) →
          ZMod (2 * (Nat.floor (Real.logb 2 ((n / (t - s) : ℕ) : ℝ)) + 5) - 1))
        (d : Fin (t - s - 1) → ZMod 4),
        (constr2sRepairedCode n t s hm hdiv a b c d).Nonempty ∧
          redundancy (constr2sRepairedCode n t s hm hdiv a b c d) ≤
            Real.logb 2 (n : ℝ) +
              ((t - s - 1 : ℕ) : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) + C := by
  refine ⟨4 + ((t - s - 1 : ℕ) : ℝ) * (Real.logb 2 6 + 3), fun n hn hdiv ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left 2 (t - s)).trans hn
  have hk : 1 ≤ n / (t - s) := Nat.div_pos ((le_max_right 2 (t - s)).trans hn) hm
  obtain ⟨a, b, c, d, hne, hlt⟩ := exists_constr2sRepaired_redundancy_lt hm hdiv hk
  refine ⟨a, b, c, d, hne, le_trans hlt.le ?_⟩
  let k := n / (t - s); let P := Nat.floor (Real.logb 2 (k : ℝ)) + 5
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_k_le : Real.logb 2 (k : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos,
      Real.rpow_logb (by norm_num) (by norm_num) hk_pos]
    exact_mod_cast Nat.div_le_self n (t - s)
  have hlog_n_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos, Real.rpow_one]; exact_mod_cast hn2
  have hlog_k_nonneg : 0 ≤ Real.logb 2 (k : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hk)
  have hP_le : (P : ℝ) ≤ 6 * Real.logb 2 (n : ℝ) := by
    have hfl := Nat.floor_le hlog_k_nonneg
    dsimp only [P]; rw [Nat.cast_add, Nat.cast_ofNat]; linarith
  have hlog_P_le : Real.logb 2 (P : ℝ) ≤ Real.logb 2 6 + Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
    have hlog_n_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
    calc Real.logb 2 (P : ℝ) ≤ Real.logb 2 (6 * Real.logb 2 (n : ℝ)) := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),
            Real.rpow_logb (by norm_num) (by norm_num) hP_pos]; exact hP_le
      _ = Real.logb 2 6 + Real.logb 2 (Real.logb 2 (n : ℝ)) :=
          Real.logb_mul (by norm_num) hlog_n_pos.ne'
  have hm1_nonneg : (0 : ℝ) ≤ ((t - s - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

end Papers.arxiv_2201_10259
