module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Lu, Yiwei Zhang,
   "t-Deletion-s-Insertion-Burst Correcting Codes", arXiv:2201.10259,
   https://arxiv.org/abs/2201.10259, DOI: https://doi.org/10.1109/tit.2023.3289055. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10259.Defs

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary Constructions and Array Projections for Section 5

This module formalizes the building blocks of Section 5 of Lu and Zhang under standard Lean
axioms: Construction 1 (`c21RllCode`) and Theorem 4 (`exists_c21RllCode_redundancy_lt`),
Construction 2 (`svt21BurstCode`) and Theorem 5 (`svt21BurstCode_interval_unique`,
`svt21BurstCode_single_deletion_interval_unique`, `exists_svt21BurstCode_redundancy_lt`, and
`svt21BurstCode_one_not_unique`), the array representation (`arrayRows`, `arrayEquiv`), and the
row-projection lemmas for `(t, s)`-burst edits (`t ≥ 2s`) used in `GeneralConstruction`.

## Main declarations

* `c21RllCode`, `c21RllCode_isBurstCorrecting`, `c21RllCode_single_deletion_unique`,
  `exists_c21RllCode_redundancy_lt`: Construction 1 and Theorem 4.
* `svt21BurstCode`, `svt21BurstCode_interval_unique`,
  `svt21BurstCode_single_deletion_interval_unique`, `exists_svt21BurstCode_redundancy_lt`,
  `svt21BurstCode_one_not_unique`: Construction 2, Theorem 5, and `P = 1` non-uniqueness witness.
* `arrayRows`, `arrayEquiv`, `arrayRows_burstEdit_cases`, `row_interval_of_del`,
  `row_interval_of_adj`, `row0_mem_burstBall`: array representation and row burst projections.

## Source correspondence (`main.tex`, `arXiv:2201.10259`)

* Section 5.1–5.2 (, `main.tex:453-645`): array representation,
  Construction 1, Theorem 4 (, `main.tex:591-598`), Construction 2, and
  Theorem 5 (`main.tex:612-645`).

## Formalization Notes

* Theorem 5 (`main.tex:612-614`) omits the condition `2 ≤ P`; we state Theorem 5 for `2 ≤ P`
  (in particular `2 ≤ P ≤ n`) and exhibit `svt21BurstCode_one_not_unique` at `(P, n) = (1, 3)`.
-/

public section

namespace Papers.arxiv_2201_10259

open InformationTheory.Coding

/-! ### Construction 1 and Theorem 4: RLL-constrained `(2, 1)`-burst codes -/

/-- Construction 1: Schoeny et al.'s `(2, 1)`-burst correcting code intersected with the binary
RLL code of maximum run length `L`. -/
def c21RllCode (n : ℕ) (a : ZMod (2 * n - 1)) (b : ZMod 4) (L : ℕ) :
    Finset (Fin n → ZMod 2) :=
  (rllCode n L).filter fun x ↦
    (TauCeti.vtSyndrome 1 x : ZMod (2 * n - 1)) = a ∧ (hammingNorm x : ZMod 4) = b

theorem c21RllCode_def (n : ℕ) (a : ZMod (2 * n - 1)) (b : ZMod 4) (L : ℕ) :
    c21RllCode n a b L = (rllCode n L).filter fun x ↦
      (TauCeti.vtSyndrome 1 x : ZMod (2 * n - 1)) = a ∧ (hammingNorm x : ZMod 4) = b := by
  unfold c21RllCode; rfl

@[simp, grind =]
theorem mem_c21RllCode_iff {n : ℕ} {a : ZMod (2 * n - 1)} {b : ZMod 4} {L : ℕ}
    {x : Fin n → ZMod 2} :
    x ∈ c21RllCode n a b L ↔ x ∈ schoenyTwoOneBurstCode n a b ∧ x ∈ rllCode n L := by
  rw [c21RllCode_def, Finset.mem_filter, mem_schoenyTwoOneBurstCode_iff]; tauto

theorem c21RllCode_subset_schoenyTwoOneBurstCode (n : ℕ) (a : ZMod (2 * n - 1)) (b : ZMod 4)
    (L : ℕ) :
    (c21RllCode n a b L : Set (Fin n → ZMod 2)) ⊆ schoenyTwoOneBurstCode n a b := by
  intro x hx; rw [Finset.mem_coe, mem_c21RllCode_iff] at hx; exact hx.1

/-- Every `c21RllCode n a b L` corrects a `(2, 1)`-burst error. -/
theorem c21RllCode_isBurstCorrecting (n : ℕ) (a : ZMod (2 * n - 1)) (b : ZMod 4) (L : ℕ) :
    IsBurstCorrecting (c21RllCode n a b L : Set (Fin n → ZMod 2)) 2 1 :=
  (schoenyTwoOneBurstCode_isBurstCorrecting n a b).subset
    (c21RllCode_subset_schoenyTwoOneBurstCode n a b L)

/-- Every `c21RllCode n a b L` also uniquely corrects a single deletion. -/
theorem c21RllCode_single_deletion_unique {n : ℕ} {a : ZMod (2 * n - 1)} {b : ZMod 4} {L : ℕ}
    {x y : Fin n → ZMod 2} (hx : x ∈ c21RllCode n a b L) (hy : y ∈ c21RllCode n a b L)
    {d₁ d₂ : Fin n} (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt y d₂) : x = y := by
  rw [mem_c21RllCode_iff] at hx hy
  exact schoenyTwoOneBurstCode_single_deletion_unique hx.1 hy.1 hdel

/-- Theorem 4: for any `1 ≤ n` and `L = ⌊log₂ n⌋ + 3`, there exist
`a : ZMod (2 * n - 1)` and `b : ZMod 4` such that `c21RllCode n a b L` is nonempty with
redundancy strictly less than `log₂ n + 4`. -/
theorem exists_c21RllCode_redundancy_lt {n : ℕ} (hn : 1 ≤ n) :
    let L := Nat.floor (Real.logb 2 n) + 3
    ∃ (a : ZMod (2 * n - 1)) (b : ZMod 4),
      (c21RllCode n a b L).Nonempty ∧ redundancy (c21RllCode n a b L) < Real.logb 2 n + 4 := by
  intro L
  have : NeZero (2 * n - 1) := ⟨by omega⟩
  let f : (Fin n → ZMod 2) → ZMod (2 * n - 1) × ZMod 4 := fun x ↦
    ((TauCeti.vtSyndrome 1 x : ZMod (2 * n - 1)), (hammingNorm x : ZMod 4))
  let t : Finset (ZMod (2 * n - 1) × ZMod 4) := Finset.univ
  let bound : ℝ := (2 : ℝ) ^ ((n : ℝ) - (Real.logb 2 n + 4))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbound_pos : 0 < bound := by positivity
  have hcard_t : (t.card : ℝ) = ((2 * n - 1 : ℕ) : ℝ) * 4 := by
    simp [t, Finset.card_univ, Fintype.card_prod, ZMod.card]
  have hm_lt : ((2 * n - 1 : ℕ) : ℝ) * 4 < 8 * (n : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; linarith
  have hmul_lt : (t.card : ℝ) * bound < ((rllCode n L).card : ℝ) := by
    have hlog := Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hn_pos
    have h2_3 : (2 : ℝ) ^ (Real.logb 2 (n : ℝ) + 3) = 8 * (n : ℝ) := by
      rw [Real.rpow_add (by norm_num), hlog]; norm_num; ring
    have hpow_eq : (8 * (n : ℝ)) * bound = (2 : ℝ) ^ (n - 1 : ℕ) := by
      dsimp only [bound]
      rw [mul_comm (8 * (n : ℝ)), ← h2_3, ← Real.rpow_add (by norm_num),
        show (n : ℝ) - (Real.logb 2 (n : ℝ) + 4) + (Real.logb 2 (n : ℝ) + 3) = (n : ℝ) - 1 by
          ring, ← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
    calc (t.card : ℝ) * bound < (8 * (n : ℝ)) * bound := by
          rw [hcard_t]; exact mul_lt_mul_of_pos_right hm_lt hbound_pos
      _ = (2 : ℝ) ^ (n - 1 : ℕ) := hpow_eq
      _ ≤ ((rllCode n L).card : ℝ) := by
          dsimp only [L]; exact_mod_cast two_pow_sub_one_le_card_rllCode n hn
  have hlt_sum : t.card • bound < ∑ _ ∈ rllCode n L, (1 : ℝ) := by
    simpa [nsmul_eq_mul] using hmul_lt
  obtain ⟨⟨a, b⟩, _, hfib⟩ := Finset.exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum
    (fun _ _ ↦ Finset.mem_univ _) hlt_sum
  have hfilt : ((rllCode n L).filter fun x ↦ f x = (a, b)) = c21RllCode n a b L := by
    ext x; rw [Finset.mem_filter, c21RllCode_def, Finset.mem_filter]; simp [f, Prod.ext_iff]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hfilt] at hfib
  have hpos_card : 0 < (c21RllCode n a b L).card := by
    by_contra h0; have heq0 : (c21RllCode n a b L).card = 0 := by omega
    rw [heq0, Nat.cast_zero] at hfib; linarith
  exact ⟨a, b, Finset.card_pos.mp hpos_card,
    (redundancy_lt_iff_lt_card hpos_card (Real.logb 2 n + 4)).mpr hfib⟩

/-! ### Construction 2 and Theorem 5: `(2, 1)`-burst-SVT codes -/

/-- Construction 2: the `(2, 1)`-burst shifted Varshamov–Tenengolts code `SVT_{2,1}^{burst}` of
length `n` with interval width parameter `P` and syndromes `c : ZMod (2 * P - 1)`,
`d : ZMod 4`. -/
def svt21BurstCode (n P : ℕ) (c : ZMod (2 * P - 1)) (d : ZMod 4) :
    Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun x ↦
    (TauCeti.vtSyndrome 1 x : ZMod (2 * P - 1)) = c ∧ (hammingNorm x : ZMod 4) = d

theorem svt21BurstCode_def (n P : ℕ) (c : ZMod (2 * P - 1)) (d : ZMod 4) :
    svt21BurstCode n P c d = Finset.univ.filter fun x ↦
      (TauCeti.vtSyndrome 1 x : ZMod (2 * P - 1)) = c ∧ (hammingNorm x : ZMod 4) = d := by
  unfold svt21BurstCode; rfl

@[simp, grind =]
theorem mem_svt21BurstCode_iff {n P : ℕ} {c : ZMod (2 * P - 1)} {d : ZMod 4}
    {x : Fin n → ZMod 2} :
    x ∈ svt21BurstCode n P c d ↔
      (TauCeti.vtSyndrome 1 x : ZMod (2 * P - 1)) = c ∧ (hammingNorm x : ZMod 4) = d := by
  rw [svt21BurstCode_def, Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

/-- Theorem 5 (part 1a, `(2, 1)`-burst uniqueness): for `2 ≤ P` (in particular `2 ≤ P ≤ n`),
`svt21BurstCode n P c d` uniquely decodes any `(2, 1)`-burst whose starting index lies in an
interval `[lo, lo + P)` of length `P`. -/
theorem svt21BurstCode_interval_unique {n lo P : ℕ} {c : ZMod (2 * P - 1)} {d : ZMod 4}
    (hP : 2 ≤ P) {x y : Fin n → ZMod 2}
    (hx : x ∈ svt21BurstCode n P c d) (hy : y ∈ svt21BurstCode n P c d)
    {i₁ i₂ : ℕ} (hi₁ : i₁ + 2 ≤ n) (hi₂ : i₂ + 2 ≤ n)
    (hlo₁ : lo ≤ i₁) (hhi₁ : i₁ < lo + P) (hlo₂ : lo ≤ i₂) (hhi₂ : i₂ < lo + P)
    {y₁ y₂ : Fin 1 → ZMod 2}
    (hburst : burstEdit (t := 2) x i₁ y₁ = burstEdit (t := 2) y i₂ y₂) : x = y := by
  rw [mem_svt21BurstCode_iff] at hx hy
  exact eq_of_burstEdit_two_one_eq_of_mem_vtMod_interval (m := 2 * P - 1) hx hy hP le_rfl hi₁ hi₂
    hlo₁ hhi₁ hlo₂ hhi₂ hburst

/-- Theorem 5 (part 1b, single-deletion uniqueness): for `1 ≤ P`, `svt21BurstCode n P c d`
uniquely decodes any single deletion occurring in an interval `[lo, lo + P)`. -/
theorem svt21BurstCode_single_deletion_interval_unique {n lo P : ℕ} {c : ZMod (2 * P - 1)}
    {d : ZMod 4} (hP : 1 ≤ P) {x y : Fin n → ZMod 2}
    (hx : x ∈ svt21BurstCode n P c d) (hy : y ∈ svt21BurstCode n P c d)
    {d₁ d₂ : Fin n} (hlo₁ : lo ≤ d₁.val) (hhi₁ : d₁.val < lo + P)
    (hlo₂ : lo ≤ d₂.val) (hhi₂ : d₂.val < lo + P)
    (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt y d₂) : x = y := by
  rw [mem_svt21BurstCode_iff] at hx hy
  exact eq_of_deleteAt_eq_of_mem_vtMod_interval (m := 2 * P - 1) (P := P) hx hy (by omega)
    hlo₁ hhi₁ hlo₂ hhi₂ hdel

/-- Theorem 5 (part 2): for `1 ≤ P` (in particular `2 ≤ P ≤ n`), there exist syndromes
`c : ZMod (2 * P - 1)` and `d : ZMod 4` such that `svt21BurstCode n P c d` is nonempty and has
redundancy strictly less than `log₂ P + 3`. -/
theorem exists_svt21BurstCode_redundancy_lt (n : ℕ) {P : ℕ} (hP : 1 ≤ P) :
    ∃ (c : ZMod (2 * P - 1)) (d : ZMod 4),
      (svt21BurstCode n P c d).Nonempty ∧
        redundancy (svt21BurstCode n P c d) < Real.logb 2 P + 3 := by
  have : NeZero (2 * P - 1) := ⟨by omega⟩
  let f : (Fin n → ZMod 2) → ZMod (2 * P - 1) × ZMod 4 := fun x ↦
    ((TauCeti.vtSyndrome 1 x : ZMod (2 * P - 1)), (hammingNorm x : ZMod 4))
  let t : Finset (ZMod (2 * P - 1) × ZMod 4) := Finset.univ
  let bound : ℝ := (2 : ℝ) ^ ((n : ℝ) - (Real.logb 2 P + 3))
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hbound_pos : 0 < bound := by positivity
  have hcard_t : (t.card : ℝ) = ((2 * P - 1 : ℕ) : ℝ) * 4 := by
    simp [t, Finset.card_univ, Fintype.card_prod, ZMod.card]
  have hm_lt : ((2 * P - 1 : ℕ) : ℝ) * 4 < 8 * (P : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; linarith
  have hmul_lt : (t.card : ℝ) * bound < ((Finset.univ : Finset (Fin n → ZMod 2)).card : ℝ) := by
    have hlog := Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hP_pos
    have h2_3 : (2 : ℝ) ^ (Real.logb 2 (P : ℝ) + 3) = 8 * (P : ℝ) := by
      rw [Real.rpow_add (by norm_num), hlog]; norm_num; ring
    have hpow_eq : (8 * (P : ℝ)) * bound = (2 : ℝ) ^ (n : ℕ) := by
      dsimp only [bound]
      rw [mul_comm (8 * (P : ℝ)), ← h2_3, ← Real.rpow_add (by norm_num),
        show (n : ℝ) - (Real.logb 2 (P : ℝ) + 3) + (Real.logb 2 (P : ℝ) + 3) = (n : ℝ) by ring,
        Real.rpow_natCast]
    calc (t.card : ℝ) * bound < (8 * (P : ℝ)) * bound := by
          rw [hcard_t]; exact mul_lt_mul_of_pos_right hm_lt hbound_pos
      _ = (2 : ℝ) ^ (n : ℕ) := hpow_eq
      _ = ((Finset.univ : Finset (Fin n → ZMod 2)).card : ℝ) := by simp [ZMod.card]
  have hlt_sum :
      t.card • bound < ∑ _ ∈ (Finset.univ : Finset (Fin n → ZMod 2)), (1 : ℝ) := by
    simpa [nsmul_eq_mul] using hmul_lt
  obtain ⟨⟨c, d⟩, _, hfib⟩ := Finset.exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum
    (fun _ _ ↦ Finset.mem_univ _) hlt_sum
  have hfilt : (Finset.univ.filter fun x ↦ f x = (c, d)) = svt21BurstCode n P c d := by
    ext x; rw [Finset.mem_filter, svt21BurstCode_def, Finset.mem_filter]; simp [f, Prod.ext_iff]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hfilt] at hfib
  have hpos_card : 0 < (svt21BurstCode n P c d).card := by
    by_contra h0; have heq0 : (svt21BurstCode n P c d).card = 0 := by omega
    rw [heq0, Nat.cast_zero] at hfib; linarith
  exact ⟨c, d, Finset.card_pos.mp hpos_card,
    (redundancy_lt_iff_lt_card hpos_card (Real.logb 2 P + 3)).mpr hfib⟩

/-- Sharpness witness for Theorem 5: at `P = 1` and `n = 3`, `svt21BurstCode` fails to uniquely
decode `(2, 1)`-bursts even when both bursts occur at starting position `0 ∈ [0, 1)`. -/
theorem svt21BurstCode_one_not_unique :
    let x : Fin 3 → ZMod 2 := ![0, 1, 0]
    let y : Fin 3 → ZMod 2 := ![1, 0, 0]
    x ∈ svt21BurstCode 3 1 0 1 ∧ y ∈ svt21BurstCode 3 1 0 1 ∧ x ≠ y ∧
      burstEdit (t := 2) x 0 ![0] = burstEdit (t := 2) y 0 ![0] := by
  intro x y
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_svt21BurstCode_iff, TauCeti.vtSyndrome_one_eq, ← TauCeti.sum_val_eq_hammingNorm]
    decide
  · rw [mem_svt21BurstCode_iff, TauCeti.vtSyndrome_one_eq, ← TauCeti.sum_val_eq_hammingNorm]
    decide
  · intro h; have h0 := congrFun h 0; revert h0; decide
  · ext j; fin_cases j <;> rw [burstEdit_def, burstEdit_def] <;> decide

/-! ### Array representation and `(t, s)`-burst row projection -/

/-- Index bound for entries of `arrayRows x m hm hdiv r`. -/
theorem arrayRows_idx_lt {n m : ℕ} (hdiv : m ∣ n) (r : Fin m) (j : Fin (n / m)) :
    j.1 * m + r.1 < n := by
  calc j.1 * m + r.1 < j.1 * m + m := Nat.add_lt_add_left r.isLt _
    _ = (j.1 + 1) * m := (Nat.succ_mul j.1 m).symm
    _ ≤ (n / m) * m := Nat.mul_le_mul_right m j.isLt
    _ = n := Nat.div_mul_cancel hdiv

/-- The `r`-th row of the `m × (n / m)` array representation `A_m(x)` of `x : Fin n → α`
(when `m ∣ n` and `0 < m`). -/
def arrayRows {n : ℕ} {α : Type*} (x : Fin n → α) (m : ℕ) (_hm : 0 < m) (hdiv : m ∣ n)
    (r : Fin m) : Fin (n / m) → α :=
  fun j ↦ x ⟨j.1 * m + r.1, arrayRows_idx_lt hdiv r j⟩

theorem arrayRows_def {n : ℕ} {α : Type*} (x : Fin n → α) (m : ℕ) (hm : 0 < m) (hdiv : m ∣ n)
    (r : Fin m) :
    arrayRows x m hm hdiv r = fun j ↦ x ⟨j.1 * m + r.1, arrayRows_idx_lt hdiv r j⟩ := by
  unfold arrayRows; rfl

@[simp, grind =]
theorem arrayRows_apply {n : ℕ} {α : Type*} (x : Fin n → α) (m : ℕ) (hm : 0 < m) (hdiv : m ∣ n)
    (r : Fin m) (j : Fin (n / m)) :
    arrayRows x m hm hdiv r j = x ⟨j.1 * m + r.1, arrayRows_idx_lt hdiv r j⟩ := by
  rw [arrayRows_def]

/-- `List.ofFn (arrayRows x m hm hdiv r)` agrees with `InformationTheory.Coding.arrayRow`. -/
theorem ofFn_arrayRows_eq_arrayRow {n : ℕ} {α : Type*} (x : Fin n → α) (m : ℕ) (hm : 0 < m)
    (hdiv : m ∣ n) (r : Fin m) :
    List.ofFn (arrayRows x m hm hdiv r) = arrayRow x m r := by
  have hlen : n / m = (n - r.1 + m - 1) / m := by
    have hn : n = m * (n / m) := (Nat.mul_div_cancel' hdiv).symm
    rcases Nat.eq_zero_or_pos (n / m) with hq | hq
    · rw [hq, mul_zero] at hn; subst hn; simp only [Nat.zero_sub, Nat.zero_add]
      have hm1 : m - 1 < m := by omega
      rw [Nat.zero_div, Nat.div_eq_of_lt hm1]
    · have hm_le : m ≤ n := by
        calc m = m * 1 := (mul_one m).symm
          _ ≤ m * (n / m) := Nat.mul_le_mul_left m hq
          _ = n := hn.symm
      have hr : r.1 < m := r.isLt
      have heq : n - r.1 + m - 1 = m * (n / m) + (m - 1 - r.1) := by omega
      have hrem : (m - 1 - r.1) / m = 0 := Nat.div_eq_of_lt (by omega)
      rw [heq, Nat.mul_add_div hm, hrem, add_zero]
  rw [arrayRow_eq_ofFn]
  refine List.ext_getElem (by simp [hlen]) fun j hj₁ hj₂ ↦ ?_
  simp only [List.getElem_ofFn, arrayRows_apply]
  congr 1; ext; dsimp; omega

/-- Distinct words of length `n` have at least one distinct array row. -/
theorem arrayRows_injective {n m : ℕ} {α : Type*} (hm : 0 < m) (hdiv : m ∣ n) :
    Function.Injective (fun (x : Fin n → α) ↦ arrayRows x m hm hdiv) := by
  intro x y hxy; ext idx
  let r : Fin m := ⟨idx.1 % m, Nat.mod_lt idx.1 hm⟩
  let j : Fin (n / m) := ⟨idx.1 / m, Nat.div_lt_of_lt_mul
    (by rw [Nat.mul_div_cancel' hdiv]; exact idx.isLt)⟩
  have hjr : j.1 * m + r.1 = idx.1 := Nat.div_add_mod' idx.1 m
  have h := congrFun (congrFun hxy r) j
  simp only [arrayRows_apply] at h
  rwa [show (⟨j.1 * m + r.1, arrayRows_idx_lt hdiv r j⟩ : Fin n) = idx from Fin.ext hjr] at h

/-- Bijection between `Fin n → α` and `m × (n / m)` arrays when `0 < m` and `m ∣ n`. -/
def arrayEquiv (n m : ℕ) (hm : 0 < m) (hdiv : m ∣ n) (α : Type*) :
    (Fin n → α) ≃ (Fin m → Fin (n / m) → α) where
  toFun x := arrayRows x m hm hdiv
  invFun rows idx := rows ⟨idx.1 % m, Nat.mod_lt idx.1 hm⟩
    ⟨idx.1 / m, Nat.div_lt_of_lt_mul
      (by rw [Nat.mul_div_cancel' hdiv]; exact idx.isLt)⟩
  left_inv x := by
    ext idx; simp only [arrayRows_apply]
    congr 1; exact Fin.ext (Nat.div_add_mod' idx.1 m)
  right_inv rows := by
    ext r j; simp only [arrayRows_apply]
    have hmod : (j.1 * m + r.1) % m = r.1 := by
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt r.isLt]
    have hdiv_eq : (j.1 * m + r.1) / m = j.1 := by
      rw [Nat.mul_comm j.1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt r.isLt, add_zero]
    congr 1
    · exact Fin.ext hmod
    · exact Fin.ext hdiv_eq

@[simp]
theorem arrayEquiv_apply {n m : ℕ} (hm : 0 < m) (hdiv : m ∣ n) {α : Type*} (x : Fin n → α) :
    arrayEquiv n m hm hdiv α x = arrayRows x m hm hdiv := by
  unfold arrayEquiv; rfl

@[simp]
theorem arrayRows_arrayEquiv_symm {n m : ℕ} (hm : 0 < m) (hdiv : m ∣ n) {α : Type*}
    (rows : Fin m → Fin (n / m) → α) :
    arrayRows ((arrayEquiv n m hm hdiv α).symm rows) m hm hdiv = rows :=
  (arrayEquiv n m hm hdiv α).apply_symm_apply rows

/-- Divisibility of post-burst length `n - t + s` by `t - s`. -/
theorem dvd_sub_of_sub_eq {n t s : ℕ} (hs : s ≤ t) (ht : t ≤ n)
    (hdiv : (t - s) ∣ n) : (t - s) ∣ (n - t + s) := by
  have heq : n - t + s = n - (t - s) := by omega
  rw [heq]; exact Nat.dvd_sub hdiv dvd_rfl

/-- Lower bound `2 ≤ n / (t - s)` for arrays experiencing a `(t, s)`-burst with
`2 * s ≤ t ≤ n`. -/
theorem array_k_ge_two {n t s : ℕ} (hs : 1 ≤ s) (hts : 2 * s ≤ t) (htn : t ≤ n)
    (hdiv : (t - s) ∣ n) : 2 ≤ n / (t - s) := by
  have hm : 0 < t - s := by omega
  have h1 : 1 < n / (t - s) := by
    by_contra hle
    have hle1 : n / (t - s) ≤ 1 := by omega
    have hn_le : n ≤ t - s := by
      calc n = (n / (t - s)) * (t - s) := (Nat.div_mul_cancel hdiv).symm
        _ ≤ 1 * (t - s) := Nat.mul_le_mul_right (t - s) hle1
        _ = t - s := one_mul _
    omega
  omega

/-- Row length identity `n / (t - s) - 1 = (n - t + s) / (t - s)` after a `(t, s)`-burst. -/
theorem array_k_sub_one_eq {n t s : ℕ} (hs : 1 ≤ s) (hts : 2 * s ≤ t) (htn : t ≤ n)
    (hdiv : (t - s) ∣ n) : n / (t - s) - 1 = (n - t + s) / (t - s) := by
  have hm : 0 < t - s := by omega
  have hn : n = (n / (t - s)) * (t - s) := (Nat.div_mul_cancel hdiv).symm
  have heq : n - t + s = (n / (t - s) - 1) * (t - s) := by
    rw [Nat.sub_mul, one_mul, ← hn]; omega
  rw [heq, Nat.mul_div_cancel _ hm]

/-- Quotient column bound `i / (t - s) + 1 < n / (t - s)` for a `(t, s)`-burst. -/
theorem array_q_add_one_lt {n t s i : ℕ} (hs : 1 ≤ s) (hts : 2 * s ≤ t)
    (hdiv : (t - s) ∣ n) (hi : i + t ≤ n) : i / (t - s) + 1 < n / (t - s) := by
  have hm : 0 < t - s := by omega
  have hn : n = (n / (t - s)) * (t - s) := (Nat.div_mul_cancel hdiv).symm
  have hk : 2 ≤ n / (t - s) := array_k_ge_two hs hts (by omega) hdiv
  have his_le : i + s ≤ (n / (t - s) - 1) * (t - s) := by
    rw [Nat.sub_mul, one_mul, ← hn]; omega
  have hqm : (i / (t - s)) * (t - s) < (n / (t - s) - 1) * (t - s) := by
    calc (i / (t - s)) * (t - s) ≤ (i / (t - s)) * (t - s) + i % (t - s) := Nat.le_add_right _ _
      _ = i := Nat.div_add_mod' i (t - s)
      _ < i + s := by omega
      _ ≤ (n / (t - s) - 1) * (t - s) := his_le
  have hq1 : i / (t - s) < n / (t - s) - 1 := Nat.lt_of_mul_lt_mul_right hqm
  omega

/-- Row-wise effect of a global `(t, s)`-burst edit (`2 * s ≤ t`) on `arrayRows`. -/
theorem arrayRows_burstEdit_cases {n t s : ℕ} (hs : 1 ≤ s) (hts : 2 * s ≤ t)
    (hdiv : (t - s) ∣ n) {x : Fin n → ZMod 2} {i : ℕ} (hi : i + t ≤ n) (w : Fin s → ZMod 2)
    (r : Fin (t - s)) :
    let m := t - s
    have hm : 0 < m := by omega
    have hdiv' : m ∣ (n - t + s) := dvd_sub_of_sub_eq (by omega) (by omega) hdiv
    let k := n / m
    have hk : 2 ≤ k := array_k_ge_two hs hts (by omega) hdiv
    have hklen : k - 1 = (n - t + s) / m := array_k_sub_one_eq hs hts (by omega) hdiv
    let q := i / m
    let r₀ := i % m
    let x_r := arrayRows x m hm hdiv r
    let z_r : Fin (k - 1) → ZMod 2 :=
      arrayRows (burstEdit x i w) m hm hdiv' r ∘ finCongr hklen
    have hq_lt : q + 1 < k := array_q_add_one_lt hs hts hdiv hi
    (∀ (hr1 : r₀ ≤ r.1) (hr2 : r.1 < r₀ + s),
      (z_r ∘ finCongr (by omega : k - 2 + 1 = k - 1) =
        burstEdit (t := 2) x_r q ![w ⟨r.1 - r₀, Nat.sub_lt_left_of_lt_add hr1 hr2⟩])) ∧
    (∀ (hr : r.1 + m < r₀ + s),
      (q + 1) + 2 ≤ k ∧
      (z_r ∘ finCongr (by omega : k - 2 + 1 = k - 1) =
        burstEdit (t := 2) x_r (q + 1)
          ![w ⟨r.1 + m - r₀, Nat.sub_lt_left_of_lt_add
            (by dsimp only [m, r₀]; have := Nat.mod_lt i (by omega : 0 < t - s); omega) hr⟩])) ∧
    (r₀ + s ≤ r.1 → z_r = TauCeti.deleteAt x_r ⟨q, Nat.lt_of_succ_lt hq_lt⟩) ∧
    (r.1 < r₀ → r₀ + s ≤ r.1 + m → z_r = TauCeti.deleteAt x_r ⟨q + 1, hq_lt⟩) := by
  intro m hm hdiv' k hk hklen q r₀ x_r z_r hq_lt
  have hqr : q * m + r₀ = i := Nat.div_add_mod' i m
  have hr₀_lt : r₀ < m := Nat.mod_lt i hm
  have hsm : s ≤ m := by omega
  have hcast : ∀ (g : ℕ) (hg : g < n - t + s),
      burstEdit x i w ⟨g, hg⟩ =
        if h1 : g < i then x ⟨g, by omega⟩
        else if h2 : g < i + s then w ⟨g - i, by omega⟩
        else x ⟨g + t - s, by omega⟩ := fun g hg ↦ by
    rw [burstEdit_def]; simp only [hi, ↓reduceDIte]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hr1 hr2; ext j
    simp only [Function.comp_apply, finCongr_apply, z_r, arrayRows_apply]; rw [hcast]
    rcases lt_trichotomy j.1 q with hj | hj | hj
    · have hlt : (Fin.cast hklen
          (Fin.cast (by omega : k - 2 + 1 = k - 1) j)).1 * m + r.1 < i := by
        have := Nat.mul_le_mul_right m (show j.1 + 1 ≤ q from hj)
        rw [Nat.succ_mul] at this; have := r.isLt; change j.1 * m + r.1 < i; omega
      rw [burstEdit_apply_lt x_r q _ (by omega) (by omega)]
      simp only [hlt, ↓reduceDIte, x_r, arrayRows_apply]; rfl
    · have hge :
          i ≤ (Fin.cast hklen (Fin.cast (by omega : k - 2 + 1 = k - 1) j)).1 * m + r.1 := by
        change i ≤ j.1 * m + r.1; rw [hj, ← hqr]; omega
      have hlt : (Fin.cast hklen
          (Fin.cast (by omega : k - 2 + 1 = k - 1) j)).1 * m + r.1 < i + s := by
        change j.1 * m + r.1 < i + s; rw [hj, ← hqr]; omega
      rw [burstEdit_apply_mid x_r q _ (by omega) (by omega) (by omega)]
      simp only [not_lt_of_ge hge, ↓reduceDIte, hlt,
        Subsingleton.elim (⟨j.1 - q, _⟩ : Fin 1) 0]
      exact congrArg w (Fin.ext (by change j.1 * m + r.1 - i = r.1 - r₀; rw [hj, ← hqr]; omega))
    · have hge : i + s ≤
          (Fin.cast hklen (Fin.cast (by omega : k - 2 + 1 = k - 1) j)).1 * m + r.1 := by
        have := Nat.mul_le_mul_right m (show q + 1 ≤ j.1 from hj)
        rw [Nat.succ_mul] at this; change i + s ≤ j.1 * m + r.1; omega
      rw [burstEdit_apply_ge x_r q _ (by omega) (by omega)]
      simp only [not_lt_of_ge ((Nat.le_add_right i s).trans hge), ↓reduceDIte,
        not_lt_of_ge hge, x_r, arrayRows_apply]
      exact congrArg x (Fin.ext (by
        change j.1 * m + r.1 + t - s = (j.1 + 2 - 1) * m + r.1
        rw [show j.1 + 2 - 1 = j.1 + 1 by omega, Nat.succ_mul]; omega))
  · intro hr
    have hq2 : (q + 1) + 2 ≤ k := by
      have hn : n = k * m := (Nat.div_mul_cancel hdiv).symm
      have his_le : i + s ≤ (k - 1) * m := by rw [Nat.sub_mul, one_mul, ← hn]; omega
      have hqm : (q + 1) * m < (k - 1) * m := by rw [Nat.succ_mul]; omega
      have hq1 : q + 1 < k - 1 := Nat.lt_of_mul_lt_mul_right hqm
      omega
    refine ⟨hq2, ?_⟩; ext j
    simp only [Function.comp_apply, finCongr_apply, z_r, arrayRows_apply]; rw [hcast]
    rcases lt_trichotomy j.1 (q + 1) with hj | hj | hj
    · have hlt : (Fin.cast hklen
          (Fin.cast (by omega : k - 2 + 1 = k - 1) j)).1 * m + r.1 < i := by
        have := Nat.mul_le_mul_right m (show j.1 ≤ q by omega)
        change j.1 * m + r.1 < i; omega
      rw [burstEdit_apply_lt x_r (q + 1) _ hq2 (by omega)]
      simp only [hlt, ↓reduceDIte, x_r, arrayRows_apply]; rfl
    · have hge :
          i ≤ (Fin.cast hklen (Fin.cast (by omega : k - 2 + 1 = k - 1) j)).1 * m + r.1 := by
        change i ≤ j.1 * m + r.1; rw [hj, Nat.succ_mul, ← hqr]; omega
      have hlt : (Fin.cast hklen
          (Fin.cast (by omega : k - 2 + 1 = k - 1) j)).1 * m + r.1 < i + s := by
        change j.1 * m + r.1 < i + s; rw [hj, Nat.succ_mul, ← hqr]; omega
      rw [burstEdit_apply_mid x_r (q + 1) _ hq2 (by omega) (by omega)]
      simp only [not_lt_of_ge hge, ↓reduceDIte, hlt,
        Subsingleton.elim (⟨j.1 - (q + 1), _⟩ : Fin 1) 0]
      exact congrArg w (Fin.ext (by
        change j.1 * m + r.1 - i = r.1 + m - r₀; rw [hj, Nat.succ_mul, ← hqr]; omega))
    · have hge : i + s ≤
          (Fin.cast hklen (Fin.cast (by omega : k - 2 + 1 = k - 1) j)).1 * m + r.1 := by
        have := Nat.mul_le_mul_right m (show q + 2 ≤ j.1 from hj)
        change i + s ≤ j.1 * m + r.1; nlinarith
      rw [burstEdit_apply_ge x_r (q + 1) _ hq2 (by omega)]
      simp only [not_lt_of_ge ((Nat.le_add_right i s).trans hge), ↓reduceDIte,
        not_lt_of_ge hge, x_r, arrayRows_apply]
      exact congrArg x (Fin.ext (by
        change j.1 * m + r.1 + t - s = (j.1 + 2 - 1) * m + r.1
        rw [show j.1 + 2 - 1 = j.1 + 1 by omega, Nat.succ_mul]; omega))
  · intro hr; ext j
    simp only [Function.comp_apply, finCongr_apply, z_r, arrayRows_apply, TauCeti.deleteAt_apply]
    rw [hcast]
    rcases lt_or_ge j.1 q with hj | hj
    · have hlt : (Fin.cast hklen j).1 * m + r.1 < i := by
        have := Nat.mul_le_mul_right m (show j.1 + 1 ≤ q from hj)
        rw [Nat.succ_mul] at this; have := r.isLt; change j.1 * m + r.1 < i; omega
      simp only [hlt, ↓reduceDIte, x_r, arrayRows_apply]
      congr 1; ext; dsimp; rw [Fin.deleteIdx_of_lt hj]
    · have hge : i + s ≤ (Fin.cast hklen j).1 * m + r.1 := by
        have := Nat.mul_le_mul_right m hj; change i + s ≤ j.1 * m + r.1; omega
      simp only [not_lt_of_ge ((Nat.le_add_right i s).trans hge), ↓reduceDIte,
        not_lt_of_ge hge, x_r, arrayRows_apply]
      exact congrArg x (Fin.ext (by
        change j.1 * m + r.1 + t - s = (Fin.deleteIdx ⟨q, Nat.lt_of_succ_lt hq_lt⟩ j).1 * m + r.1
        rw [Fin.deleteIdx_of_ge hj, Nat.succ_mul]; omega))
  · intro hr1 hr2; ext j
    simp only [Function.comp_apply, finCongr_apply, z_r, arrayRows_apply, TauCeti.deleteAt_apply]
    rw [hcast]
    rcases lt_or_ge j.1 (q + 1) with hj | hj
    · have hlt : (Fin.cast hklen j).1 * m + r.1 < i := by
        have := Nat.mul_le_mul_right m (show j.1 ≤ q by omega)
        change j.1 * m + r.1 < i; omega
      simp only [hlt, ↓reduceDIte, x_r, arrayRows_apply]
      congr 1; ext; dsimp; rw [Fin.deleteIdx_of_lt hj]
    · have hge : i + s ≤ (Fin.cast hklen j).1 * m + r.1 := by
        have := Nat.mul_le_mul_right m hj; rw [Nat.succ_mul] at this
        change i + s ≤ j.1 * m + r.1; omega
      simp only [not_lt_of_ge ((Nat.le_add_right i s).trans hge), ↓reduceDIte,
        not_lt_of_ge hge, x_r, arrayRows_apply]
      exact congrArg x (Fin.ext (by
        change j.1 * m + r.1 + t - s = (Fin.deleteIdx ⟨q + 1, hq_lt⟩ j).1 * m + r.1
        rw [Fin.deleteIdx_of_ge hj, Nat.succ_mul]; omega))

/-! ### Row-interval localization for `(2, 1)`-bursts and single deletions -/

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by decide +revert

private lemma deleteAt_eq_burstEdit_self {k : ℕ} {α : Type*} (w : Fin k → α) {q : ℕ}
    (hq : q + 2 ≤ k) :
    TauCeti.deleteAt w ⟨q, by omega⟩ ∘ finCongr (by omega : k - 2 + 1 = k - 1) =
      burstEdit (t := 2) w q ![w ⟨q + 1, by omega⟩] := by
  ext j; simp only [Function.comp_apply, finCongr_apply, TauCeti.deleteAt_apply]
  rcases lt_trichotomy j.1 q with hj | hj | hj
  · rw [burstEdit_apply_lt w q _ hq hj]
    congr 1; ext; rw [Fin.deleteIdx_of_lt (by simpa using hj)]; rfl
  · rw [burstEdit_apply_mid w q _ hq (by omega) (by omega),
      Subsingleton.elim ⟨_, _⟩ (0 : Fin 1)]
    congr 1; ext; rw [Fin.deleteIdx_of_ge (by simpa using hj.symm.le)]; simp [hj]
  · rw [burstEdit_apply_ge w q _ hq (by omega)]
    congr 1; ext; rw [Fin.deleteIdx_of_ge (by simpa using hj.le)]; simp

private lemma deleteAt_succ_eq_burstEdit {k : ℕ} {α : Type*} (w : Fin k → α) {q : ℕ}
    (hq : q + 2 ≤ k) :
    TauCeti.deleteAt w ⟨q + 1, by omega⟩ ∘ finCongr (by omega : k - 2 + 1 = k - 1) =
      burstEdit (t := 2) w q ![w ⟨q, by omega⟩] := by
  ext j; simp only [Function.comp_apply, finCongr_apply, TauCeti.deleteAt_apply]
  rcases lt_trichotomy j.1 q with hj | hj | hj
  · have hj' : j.1 < q + 1 := by omega
    rw [burstEdit_apply_lt w q _ hq hj]
    congr 1; ext; rw [Fin.deleteIdx_of_lt (by simpa using hj')]; rfl
  · have hj' : j.1 < q + 1 := by omega
    rw [burstEdit_apply_mid w q _ hq (by omega) (by omega),
      Subsingleton.elim ⟨_, _⟩ (0 : Fin 1)]
    congr 1; ext; rw [Fin.deleteIdx_of_lt (by simpa using hj')]; simp [hj]
  · have hj' : q + 1 ≤ j.1 := by omega
    rw [burstEdit_apply_ge w q _ hq (by omega)]
    congr 1; ext; rw [Fin.deleteIdx_of_ge (by simpa using hj')]; simp

private lemma burstEdit_two_one_eq_deleteAt_or_adj {k : ℕ} (u : Fin k → ZMod 2) {p : ℕ}
    (hp : p + 2 ≤ k) (b : ZMod 2) :
    (∃ d : Fin k, p ≤ d.1 ∧ d.1 ≤ p + 1 ∧
      TauCeti.deleteAt u d ∘ finCongr (by omega : k - 2 + 1 = k - 1) =
        burstEdit (t := 2) u p ![b]) ∨
    (u ⟨p, by omega⟩ = u ⟨p + 1, by omega⟩ ∧ b ≠ u ⟨p, by omega⟩) := by
  by_cases hb1 : b = u ⟨p + 1, by omega⟩
  · left; refine ⟨⟨p, by omega⟩, le_rfl, Nat.le_succ p, ?_⟩
    rw [hb1]; exact deleteAt_eq_burstEdit_self u hp
  · by_cases hb0 : b = u ⟨p, by omega⟩
    · left; refine ⟨⟨p + 1, by omega⟩, Nat.le_succ p, le_rfl, ?_⟩
      rw [hb0]; exact deleteAt_succ_eq_burstEdit u hp
    · right
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one (u ⟨p, by omega⟩) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (u ⟨p + 1, by omega⟩) with h1 | h1 <;> simp_all

/-- Uniqueness of the starting position of a `00 -> 1` or `11 -> 0` burst on a fixed word. -/
theorem burstEdit_two_one_adj_unique {k : ℕ} (u : Fin k → ZMod 2)
    {p₁ p₂ : ℕ} (hp₁ : p₁ + 2 ≤ k) (hp₂ : p₂ + 2 ≤ k) {b₁ b₂ : ZMod 2}
    (h₁ : u ⟨p₁, by omega⟩ = u ⟨p₁ + 1, by omega⟩ ∧ b₁ ≠ u ⟨p₁, by omega⟩)
    (h₂ : u ⟨p₂, by omega⟩ = u ⟨p₂ + 1, by omega⟩ ∧ b₂ ≠ u ⟨p₂, by omega⟩)
    (heq : burstEdit (t := 2) u p₁ ![b₁] = burstEdit (t := 2) u p₂ ![b₂]) : p₁ = p₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hval := congrFun heq ⟨p₁, by omega⟩
    rw [burstEdit_apply_mid u p₁ ![b₁] hp₁ le_rfl (Nat.lt_succ_self p₁),
      burstEdit_apply_lt u p₂ ![b₂] hp₂ hlt] at hval
    exact h₁.2 (by simpa using hval)
  · have hval := congrFun heq ⟨p₂, by omega⟩
    rw [burstEdit_apply_lt u p₁ ![b₁] hp₁ hlt,
      burstEdit_apply_mid u p₂ ![b₂] hp₂ le_rfl (Nat.lt_succ_self p₂)] at hval
    exact h₂.2 (by simpa using hval.symm)

private lemma deleteAt_ne_burstEdit_adj {k : ℕ} (u : Fin k → ZMod 2) {d : Fin k}
    {p : ℕ} (hp : p + 2 ≤ k) {b : ZMod 2}
    (hadj : u ⟨p, by omega⟩ = u ⟨p + 1, by omega⟩ ∧ b ≠ u ⟨p, by omega⟩)
    (heq : TauCeti.deleteAt u d ∘ finCongr (by omega : k - 2 + 1 = k - 1) =
      burstEdit (t := 2) u p ![b]) : False := by
  have hsum_del : (∑ j : Fin (k - 2 + 1),
      (TauCeti.deleteAt u d (finCongr (by omega : k - 2 + 1 = k - 1) j)).val) +
      (u d).val = ∑ i : Fin k, (u i).val := by
    rw [Fintype.sum_equiv (finCongr (by omega : k - 2 + 1 = k - 1)) _
      (fun j ↦ (TauCeti.deleteAt u d j).val) (fun _ ↦ rfl)]
    simp only [TauCeti.deleteAt_apply]; exact Fin.sum_univ_deleteIdx (fun i ↦ (u i).val) d
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  let q : Fin (k' + 1) := ⟨p + 1, by omega⟩
  let pFin : Fin (k' + 1 - 2 + 1) := ⟨p, by omega⟩
  have hsum_burst : (∑ j : Fin (k' + 1 - 2 + 1), (burstEdit (t := 2) u p ![b] j).val) +
      (u ⟨p, by omega⟩).val + (u q).val = (∑ i : Fin (k' + 1), (u i).val) + b.val := by
    have hsplit_u : ∑ i : Fin (k' + 1), (u i).val = (u q).val + ∑ j : Fin (k' + 1 - 2 + 1),
        (u (q.succAbove (finCongr (by omega : k' + 1 - 2 + 1 = k') j))).val := by
      rw [Fintype.sum_equiv (finCongr (by omega : k' + 1 - 2 + 1 = k')) _
        (fun j ↦ (u (q.succAbove j)).val) (fun _ ↦ rfl)]
      exact Fin.sum_univ_succAbove (fun i ↦ (u i).val) q
    have hb_split := Finset.add_sum_erase Finset.univ
      (fun j : Fin (k' + 1 - 2 + 1) ↦ (burstEdit (t := 2) u p ![b] j).val) (Finset.mem_univ pFin)
    have hq_split := Finset.add_sum_erase Finset.univ (fun j : Fin (k' + 1 - 2 + 1) ↦
      (u (q.succAbove (finCongr (by omega : k' + 1 - 2 + 1 = k') j))).val) (Finset.mem_univ pFin)
    have hrest : ∑ j ∈ Finset.univ.erase pFin, (burstEdit (t := 2) u p ![b] j).val =
        ∑ j ∈ Finset.univ.erase pFin,
          (u (q.succAbove (finCongr (by omega : k' + 1 - 2 + 1 = k') j))).val := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j.1 ≠ p := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hltq : (finCongr (by omega : k' + 1 - 2 + 1 = k') j).castSucc < q := by
          rw [Fin.lt_def]; change j.1 < p + 1; omega
        rw [burstEdit_apply_lt u p ![b] hp hlt, Fin.succAbove_of_castSucc_lt _ _ hltq]; rfl
      · have hleq : q ≤ (finCongr (by omega : k' + 1 - 2 + 1 = k') j).castSucc := by
          rw [Fin.le_def]; change p + 1 ≤ j.1; omega
        rw [burstEdit_apply_ge u p ![b] hp (by omega), Fin.succAbove_of_le_castSucc _ _ hleq]
        exact congrArg (fun idx ↦ (u idx).val) (Fin.ext (by dsimp))
    have hmid_b : burstEdit (t := 2) u p ![b] pFin = b := by
      rw [burstEdit_apply_mid u p ![b] hp le_rfl (Nat.lt_succ_self p),
        Subsingleton.elim ⟨_, _⟩ (0 : Fin 1)]; rfl
    have hmid_u :
        q.succAbove (finCongr (by omega : k' + 1 - 2 + 1 = k') pFin) = ⟨p, by omega⟩ := by
      have hltp : (finCongr (by omega : k' + 1 - 2 + 1 = k') pFin).castSucc < q := by
        rw [Fin.lt_def]; change p < p + 1; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hltp]; rfl
    rw [hsplit_u, ← hb_split, ← hq_split, hrest, hmid_b, hmid_u]; omega
  have hsum_eq : ∑ j : Fin (k' + 1 - 2 + 1),
      (TauCeti.deleteAt u d (finCongr (by omega : k' + 1 - 2 + 1 = k') j)).val =
      ∑ j : Fin (k' + 1 - 2 + 1), (burstEdit (t := 2) u p ![b] j).val :=
    Finset.sum_congr rfl fun j _ ↦ congrArg ZMod.val (congrFun heq j)
  rw [hsum_eq] at hsum_del
  have hval : (u ⟨p, by omega⟩).val + (u q).val = (u d).val + b.val := by omega
  have h01 : (u ⟨p, by omega⟩).val = (u q).val := congrArg ZMod.val hadj.1
  have hud := ZMod.val_lt (u d)
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one (u ⟨p, by omega⟩) with hp0 | hp0
  · exact absurd hp0.symm hadj.2
  · simp only [hp0, ZMod.val_zero, ZMod.val_one] at hval h01; omega
  · simp only [hp0, ZMod.val_zero, ZMod.val_one] at hval h01; omega
  · exact absurd hp0.symm hadj.2

/-- Two single deletions yielding the same word in an `R`-RLL sequence lie within distance `R`. -/
theorem deleteAt_eq_interval_of_mem_rllCode {k R : ℕ} {u : Fin k → ZMod 2}
    (hu : u ∈ rllCode k R) {d₁ d₂ : Fin k} (_hd : d₁.1 ≤ d₂.1)
    (hdel : TauCeti.deleteAt u d₁ = TauCeti.deleteAt u d₂) : d₂.1 < d₁.1 + R := by
  rw [mem_rllCode_iff_no_const_run] at hu
  by_contra hge
  have hd₂_lt := d₂.isLt
  have hstep : ∀ (j : ℕ) (_hj1 : d₁.1 ≤ j) (hj2 : j < d₂.1),
      u ⟨j + 1, by omega⟩ = u ⟨j, by omega⟩ := by
    intro j hj1 hj2
    have hval := congrFun hdel ⟨j, by omega⟩
    simp only [TauCeti.deleteAt_apply] at hval
    have h1 : d₁.deleteIdx ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ :=
      Fin.ext (Fin.deleteIdx_of_ge hj1)
    have h2 : d₂.deleteIdx ⟨j, by omega⟩ = ⟨j, by omega⟩ :=
      Fin.ext (Fin.deleteIdx_of_lt hj2)
    rwa [h1, h2] at hval
  have hconst : ∀ (m : ℕ) (_hm : d₁.1 + m ≤ d₂.1),
      u ⟨d₁.1 + m, by omega⟩ = u ⟨d₁.1, by omega⟩ := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih => intro hm; exact (hstep (d₁.1 + m) (by omega) (by omega)).trans (ih (by omega))
  exact hu d₁.1 (by omega) fun r ↦ hconst r.1 (by omega)

private lemma arrayRows_burstEdit_uniform {n t s : ℕ} (hs : 1 ≤ s) (hts : 2 * s ≤ t)
    (hm : 0 < t - s) (hdiv : (t - s) ∣ n) (hdiv' : (t - s) ∣ (n - t + s))
    (hk : 2 ≤ n / (t - s)) (hklen : n / (t - s) - 1 = (n - t + s) / (t - s))
    (x : Fin n → ZMod 2) {i : ℕ} (hi : i + t ≤ n) (w : Fin s → ZMod 2)
    (hq_lt : i / (t - s) + 1 < n / (t - s)) :
    let x₀ := arrayRows x (t - s) hm hdiv ⟨0, hm⟩
    let z₀ : Fin (n / (t - s) - 1) → ZMod 2 :=
      arrayRows (burstEdit x i w) (t - s) hm hdiv' ⟨0, hm⟩ ∘ finCongr hklen
    (i % (t - s) = 0 ∧
      (∃ b : ZMod 2, z₀ ∘ finCongr (by omega : n / (t - s) - 2 + 1 = n / (t - s) - 1) =
        burstEdit (t := 2) x₀ (i / (t - s)) ![b]) ∧
      ∀ r : Fin (t - s), ∃ y_r : Fin 1 → ZMod 2,
        (arrayRows (burstEdit x i w) (t - s) hm hdiv' r ∘ finCongr hklen) ∘
          finCongr (by omega : n / (t - s) - 2 + 1 = n / (t - s) - 1) =
          burstEdit (t := 2) (arrayRows x (t - s) hm hdiv r) (i / (t - s)) y_r) ∨
    (2 ≤ s ∧ t - s < i % (t - s) + s ∧ (i / (t - s) + 1) + 2 ≤ n / (t - s) ∧
      (∃ b : ZMod 2, z₀ ∘ finCongr (by omega : n / (t - s) - 2 + 1 = n / (t - s) - 1) =
        burstEdit (t := 2) x₀ (i / (t - s) + 1) ![b]) ∧
      ∀ r : Fin (t - s), ∃ (p : ℕ) (y_r : Fin 1 → ZMod 2),
        (p = i / (t - s) ∨ p = i / (t - s) + 1) ∧ p + 2 ≤ n / (t - s) ∧
        (arrayRows (burstEdit x i w) (t - s) hm hdiv' r ∘ finCongr hklen) ∘
          finCongr (by omega : n / (t - s) - 2 + 1 = n / (t - s) - 1) =
          burstEdit (t := 2) (arrayRows x (t - s) hm hdiv r) p y_r) ∨
    (0 < i % (t - s) ∧ i % (t - s) + s ≤ t - s ∧
      z₀ = TauCeti.deleteAt x₀ ⟨i / (t - s) + 1, hq_lt⟩ ∧
      ∀ r : Fin (t - s), ∃ y_r : Fin 1 → ZMod 2,
        (arrayRows (burstEdit x i w) (t - s) hm hdiv' r ∘ finCongr hklen) ∘
          finCongr (by omega : n / (t - s) - 2 + 1 = n / (t - s) - 1) =
          burstEdit (t := 2) (arrayRows x (t - s) hm hdiv r) (i / (t - s)) y_r) := by
  intro x₀ z₀
  have hr₀_lt : i % (t - s) < t - s := Nat.mod_lt i hm
  have hsm : s ≤ t - s := by omega
  have hq2 : i / (t - s) + 2 ≤ n / (t - s) := hq_lt
  by_cases hr0 : i % (t - s) = 0
  · left
    have h0 := arrayRows_burstEdit_cases hs hts hdiv (x := x) hi w ⟨0, hm⟩
    refine ⟨hr0, ⟨_, h0.1 (by simp [hr0]) (by simp [hr0]; omega)⟩, fun r ↦ ?_⟩
    have hr := arrayRows_burstEdit_cases hs hts hdiv (x := x) hi w r
    by_cases hrs : r.1 < s
    · exact ⟨_, hr.1 (by omega) (by omega)⟩
    · refine ⟨![arrayRows x (t - s) hm hdiv r ⟨i / (t - s) + 1, hq_lt⟩], ?_⟩
      rw [hr.2.2.1 (by omega)]
      exact deleteAt_eq_burstEdit_self (arrayRows x (t - s) hm hdiv r) hq2
  · by_cases hwrap : t - s < i % (t - s) + s
    · right; left
      have hs2 : 2 ≤ s := by omega
      have h0 := arrayRows_burstEdit_cases hs hts hdiv (x := x) hi w ⟨0, hm⟩
      obtain ⟨hq12, hburst0⟩ := h0.2.1 (by simpa using hwrap)
      refine ⟨hs2, hwrap, hq12, ⟨_, hburst0⟩, fun r ↦ ?_⟩
      have hr := arrayRows_burstEdit_cases hs hts hdiv (x := x) hi w r
      rcases le_or_gt (i % (t - s)) r.1 with hle | hlt
      · exact ⟨i / (t - s), _, Or.inl rfl, hq2, hr.1 hle (by omega)⟩
      · by_cases hrwrap : r.1 + (t - s) < i % (t - s) + s
        · obtain ⟨hp2, hbr⟩ := hr.2.1 hrwrap
          exact ⟨i / (t - s) + 1, _, Or.inr rfl, hp2, hbr⟩
        · refine ⟨i / (t - s), ![arrayRows x (t - s) hm hdiv r ⟨i / (t - s), by omega⟩],
            Or.inl rfl, hq2, ?_⟩
          rw [hr.2.2.2 hlt (by omega)]
          exact deleteAt_succ_eq_burstEdit (arrayRows x (t - s) hm hdiv r) hq2
    · right; right
      have h0 := arrayRows_burstEdit_cases hs hts hdiv (x := x) hi w ⟨0, hm⟩
      refine ⟨Nat.pos_of_ne_zero hr0, by simpa using not_lt.mp hwrap,
        h0.2.2.2 (Nat.pos_of_ne_zero hr0) (by simpa using not_lt.mp hwrap), fun r ↦ ?_⟩
      have hr := arrayRows_burstEdit_cases hs hts hdiv (x := x) hi w r
      rcases lt_or_ge r.1 (i % (t - s)) with hlt | hle
      · refine ⟨![arrayRows x (t - s) hm hdiv r ⟨i / (t - s), by omega⟩], ?_⟩
        rw [hr.2.2.2 hlt (by omega)]
        exact deleteAt_succ_eq_burstEdit (arrayRows x (t - s) hm hdiv r) hq2
      · by_cases hrs : r.1 < i % (t - s) + s
        · exact ⟨_, hr.1 hle hrs⟩
        · refine ⟨![arrayRows x (t - s) hm hdiv r ⟨i / (t - s) + 1, hq_lt⟩], ?_⟩
          rw [hr.2.2.1 (by omega)]
          exact deleteAt_eq_burstEdit_self (arrayRows x (t - s) hm hdiv r) hq2

private lemma eq_of_comp_finCongr {m₁ m₂ : ℕ} (h : m₁ = m₂) {α : Type*}
    {f g : Fin m₂ → α} (heq : f ∘ finCongr h = g ∘ finCongr h) : f = g := by
  ext j; simpa using congrFun heq ((finCongr h).symm j)

/-- Row-interval localization when row 1 can be explained by a single deletion in `[c₁, c₂]`. -/
theorem row_interval_of_del {n t s : ℕ} (hs : 1 ≤ s) (hts : 2 * s ≤ t)
    (hm : 0 < t - s) (hdiv : (t - s) ∣ n) (hdiv' : (t - s) ∣ (n - t + s))
    (hk : 2 ≤ n / (t - s)) (hklen : n / (t - s) - 1 = (n - t + s) / (t - s))
    (x : Fin n → ZMod 2) {i : ℕ} (hi : i + t ≤ n) (w : Fin s → ZMod 2)
    {u₀ : Fin (n / (t - s)) → ZMod 2} {z₀ : Fin (n / (t - s) - 1) → ZMod 2}
    (hx₀ : arrayRows x (t - s) hm hdiv ⟨0, hm⟩ = u₀)
    (hz₀ : arrayRows (burstEdit x i w) (t - s) hm hdiv' ⟨0, hm⟩ ∘ finCongr hklen = z₀)
    {d₀ : Fin (n / (t - s))} (hd₀ : TauCeti.deleteAt u₀ d₀ = z₀)
    {c₁ c₂ : ℕ} (hc : ∀ d : Fin (n / (t - s)), TauCeti.deleteAt u₀ d = z₀ → c₁ ≤ d.1 ∧ d.1 ≤ c₂) :
    ∀ r : Fin (t - s), ∃ (p : ℕ) (y_r : Fin 1 → ZMod 2),
      (if s = 1 then c₁ - 1 else c₁ - 2) ≤ p ∧ p ≤ c₂ ∧ p + 2 ≤ n / (t - s) ∧
        (arrayRows (burstEdit x i w) (t - s) hm hdiv' r ∘ finCongr hklen) ∘
          finCongr (by omega : n / (t - s) - 2 + 1 = n / (t - s) - 1) =
          burstEdit (t := 2) (arrayRows x (t - s) hm hdiv r) p y_r := by
  have hq_lt : i / (t - s) + 1 < n / (t - s) := array_q_add_one_lt hs hts hdiv hi
  rcases arrayRows_burstEdit_uniform hs hts hm hdiv hdiv' hk hklen x hi w hq_lt with
    ⟨_, ⟨b, h0⟩, hrows⟩ | ⟨hs2, _, hq12, ⟨b, h0⟩, hrows⟩ | ⟨_, _, h0, hrows⟩
  · rw [hx₀, hz₀] at h0
    obtain ⟨d₁, hd1_lo, hd1_hi, hdel1⟩ | hadj :=
      burstEdit_two_one_eq_deleteAt_or_adj u₀ (p := i / (t - s)) hq_lt b
    · obtain ⟨hc₁, hc₂⟩ := hc d₁ (eq_of_comp_finCongr _ (hdel1.trans h0.symm))
      intro r; obtain ⟨y_r, hy_r⟩ := hrows r
      refine ⟨i / (t - s), y_r, ?_, hd1_lo.trans hc₂, hq_lt, hy_r⟩
      split_ifs
      · exact Nat.sub_le_of_le_add (hc₁.trans hd1_hi)
      · exact Nat.sub_le_of_le_add (hc₁.trans (hd1_hi.trans (Nat.le_add_right _ 1)))
    · exact absurd (deleteAt_ne_burstEdit_adj u₀ hq_lt hadj (by rw [← h0, hd₀])) id
  · rw [hx₀, hz₀] at h0
    have hsne1 : s ≠ 1 := by omega
    obtain ⟨d₁, hd1_lo, hd1_hi, hdel1⟩ | hadj :=
      burstEdit_two_one_eq_deleteAt_or_adj u₀ (p := i / (t - s) + 1) hq12 b
    · obtain ⟨hc₁, hc₂⟩ := hc d₁ (eq_of_comp_finCongr _ (hdel1.trans h0.symm))
      intro r; obtain ⟨p, y_r, hp_eq, hp2, hpr⟩ := hrows r
      refine ⟨p, y_r, ?_, ?_, hp2, hpr⟩
      · simp only [hsne1, ↓reduceIte]
        rcases hp_eq with rfl | rfl
        · exact Nat.sub_le_of_le_add (hc₁.trans hd1_hi)
        · exact Nat.sub_le_of_le_add (hc₁.trans (hd1_hi.trans (Nat.le_add_right _ 1)))
      · rcases hp_eq with rfl | rfl
        · exact (Nat.le_succ _).trans (hd1_lo.trans hc₂)
        · exact hd1_lo.trans hc₂
    · exact absurd (deleteAt_ne_burstEdit_adj u₀ hq12 hadj (by rw [← h0, hd₀])) id
  · rw [hx₀, hz₀] at h0
    obtain ⟨hc₁, hc₂⟩ := hc ⟨i / (t - s) + 1, hq_lt⟩ h0.symm
    change c₁ ≤ i / (t - s) + 1 at hc₁; change i / (t - s) + 1 ≤ c₂ at hc₂
    intro r; obtain ⟨y_r, hy_r⟩ := hrows r
    refine ⟨i / (t - s), y_r, ?_, (Nat.le_succ _).trans hc₂, hq_lt, hy_r⟩
    split_ifs
    · exact Nat.sub_le_of_le_add hc₁
    · exact Nat.sub_le_of_le_add (hc₁.trans (Nat.le_add_right _ 1))

/-- Row-interval localization when row 1 requires a `00 -> 1` or `11 -> 0` burst at `p₀`. -/
theorem row_interval_of_adj {n t s : ℕ} (hs : 1 ≤ s) (hts : 2 * s ≤ t)
    (hm : 0 < t - s) (hdiv : (t - s) ∣ n) (hdiv' : (t - s) ∣ (n - t + s))
    (hk : 2 ≤ n / (t - s)) (hklen : n / (t - s) - 1 = (n - t + s) / (t - s))
    (x : Fin n → ZMod 2) {i : ℕ} (hi : i + t ≤ n) (w : Fin s → ZMod 2)
    {u₀ : Fin (n / (t - s)) → ZMod 2} {z₀ : Fin (n / (t - s) - 1) → ZMod 2}
    (hx₀ : arrayRows x (t - s) hm hdiv ⟨0, hm⟩ = u₀)
    (hz₀ : arrayRows (burstEdit x i w) (t - s) hm hdiv' ⟨0, hm⟩ ∘ finCongr hklen = z₀)
    (hno_del : ¬ ∃ d₀ : Fin (n / (t - s)), TauCeti.deleteAt u₀ d₀ = z₀) :
    ∃ (p₀ : ℕ) (hp₀ : p₀ + 2 ≤ n / (t - s)) (b₀ : ZMod 2),
      (u₀ ⟨p₀, by omega⟩ = u₀ ⟨p₀ + 1, by omega⟩ ∧ b₀ ≠ u₀ ⟨p₀, by omega⟩) ∧
      z₀ ∘ finCongr (by omega : n / (t - s) - 2 + 1 = n / (t - s) - 1) =
        burstEdit (t := 2) u₀ p₀ ![b₀] ∧
      ∀ r : Fin (t - s), ∃ (p : ℕ) (y_r : Fin 1 → ZMod 2),
        p₀ - 1 ≤ p ∧ p ≤ p₀ ∧ p + 2 ≤ n / (t - s) ∧
          (arrayRows (burstEdit x i w) (t - s) hm hdiv' r ∘ finCongr hklen) ∘
            finCongr (by omega : n / (t - s) - 2 + 1 = n / (t - s) - 1) =
            burstEdit (t := 2) (arrayRows x (t - s) hm hdiv r) p y_r := by
  have hq_lt : i / (t - s) + 1 < n / (t - s) := array_q_add_one_lt hs hts hdiv hi
  rcases arrayRows_burstEdit_uniform hs hts hm hdiv hdiv' hk hklen x hi w hq_lt with
    ⟨_, ⟨b, h0⟩, hrows⟩ | ⟨_, _, hq12, ⟨b, h0⟩, hrows⟩ | ⟨_, _, h0, _⟩
  · rw [hx₀, hz₀] at h0
    obtain ⟨d₁, _, _, hdel1⟩ | hadj :=
      burstEdit_two_one_eq_deleteAt_or_adj u₀ (p := i / (t - s)) hq_lt b
    · exact absurd ⟨d₁, eq_of_comp_finCongr _ (hdel1.trans h0.symm)⟩ hno_del
    · refine ⟨i / (t - s), hq_lt, b, hadj, h0, fun r ↦ ?_⟩
      obtain ⟨y_r, hy_r⟩ := hrows r
      exact ⟨i / (t - s), y_r, Nat.sub_le _ 1, le_rfl, hq_lt, hy_r⟩
  · rw [hx₀, hz₀] at h0
    obtain ⟨d₁, _, _, hdel1⟩ | hadj :=
      burstEdit_two_one_eq_deleteAt_or_adj u₀ (p := i / (t - s) + 1) hq12 b
    · exact absurd ⟨d₁, eq_of_comp_finCongr _ (hdel1.trans h0.symm)⟩ hno_del
    · refine ⟨i / (t - s) + 1, hq12, b, hadj, h0, fun r ↦ ?_⟩
      obtain ⟨p, y_r, hp_eq, hp2, hpr⟩ := hrows r
      rcases hp_eq with rfl | rfl
      · exact ⟨i / (t - s), y_r, Nat.le_of_eq (Nat.add_sub_cancel _ 1), Nat.le_succ _, hp2, hpr⟩
      · exact ⟨i / (t - s) + 1, y_r, Nat.sub_le _ 1, le_rfl, hp2, hpr⟩
  · rw [hx₀, hz₀] at h0
    exact absurd ⟨⟨i / (t - s) + 1, hq_lt⟩, h0.symm⟩ hno_del

/-- Row 1 of a `(t, s)`-burst edit lies in the `(2, 1)`-burst ball of the original row 1. -/
theorem row0_mem_burstBall {n t s : ℕ} (hs : 1 ≤ s) (hts : 2 * s ≤ t)
    (hm : 0 < t - s) (hdiv : (t - s) ∣ n) (hdiv' : (t - s) ∣ (n - t + s))
    (hk : 2 ≤ n / (t - s)) (hklen : n / (t - s) - 1 = (n - t + s) / (t - s))
    (x : Fin n → ZMod 2) {i : ℕ} (hi : i + t ≤ n) (w : Fin s → ZMod 2) :
    ((arrayRows (burstEdit x i w) (t - s) hm hdiv' ⟨0, hm⟩ ∘ finCongr hklen) ∘
      finCongr (by omega : n / (t - s) - 2 + 1 = n / (t - s) - 1)) ∈
      burstBall (arrayRows x (t - s) hm hdiv ⟨0, hm⟩) 2 1 := by
  have hq_lt : i / (t - s) + 1 < n / (t - s) := array_q_add_one_lt hs hts hdiv hi
  rcases arrayRows_burstEdit_uniform hs hts hm hdiv hdiv' hk hklen x hi w hq_lt with
    ⟨_, ⟨b, h0⟩, _⟩ | ⟨_, _, hq12, ⟨b, h0⟩, _⟩ | ⟨_, _, h0, _⟩
  · rw [h0]; exact burstEdit_mem_burstBall _ hq_lt _
  · rw [h0]; exact burstEdit_mem_burstBall _ hq12 _
  · rw [h0]; exact deleteAt_mem_burstBall_two_one hk _ ⟨i / (t - s) + 1, hq_lt⟩

end Papers.arxiv_2201_10259
