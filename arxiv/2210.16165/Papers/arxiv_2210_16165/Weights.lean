module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manish K Gupta, "On Modular Gray Map", arXiv:2210.16165 (v1), https://arxiv.org/abs/2210.16165.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.InformationTheory.Coding.Weight.Euclidean

/-!
# Weights and Distances over Modular Rings

This module formalizes the Lee, Euclidean, Chinese Euclidean, and homogeneous weights and
distances over modular residue rings `ZMod m` and prime-power residue rings `ZMod (p ^ s)`,
establishing nonnegativity, zero characterizations, symmetry under negation, triangle
inequalities, specializations to Hamming and Lee weights, and two-block coordinate reindexing.

## Main declarations

* **Lee weight and distance**: `Papers.arxiv_2210_16165.leeWeightCoord`,
  `Papers.arxiv_2210_16165.leeWeightCoord_eq_valMinAbs_natAbs`,
  `Papers.arxiv_2210_16165.leeWeight`, `Papers.arxiv_2210_16165.leeWeight_add_le`,
  `Papers.arxiv_2210_16165.leeDist`, `Papers.arxiv_2210_16165.leeDist_comm`,
  `Papers.arxiv_2210_16165.leeDist_triangle`.
* **Euclidean distance**: `Papers.arxiv_2210_16165.euclideanWeight_eq_sum_min_sq`,
  `Papers.arxiv_2210_16165.euclideanDist`, `Papers.arxiv_2210_16165.euclideanDist_comm`.
* **Chinese Euclidean weight and distance**:
  `Papers.arxiv_2210_16165.chineseEuclideanWeightCoord`,
  `Papers.arxiv_2210_16165.chineseEuclideanWeightCoord_nonneg`,
  `Papers.arxiv_2210_16165.chineseEuclideanWeightCoord_eq_zero_iff`,
  `Papers.arxiv_2210_16165.chineseEuclideanWeight`,
  `Papers.arxiv_2210_16165.chineseEuclideanDist`,
  `Papers.arxiv_2210_16165.chineseEuclideanDist_comm`.
* **Homogeneous weight and distance**: `Papers.arxiv_2210_16165.homogeneousWeightCoord`,
  `Papers.arxiv_2210_16165.mem_ideal_pow_pred_iff_dvd`,
  `Papers.arxiv_2210_16165.homogeneousWeightCoord_one_exp`,
  `Papers.arxiv_2210_16165.homogeneousWeightCoord_two_two`,
  `Papers.arxiv_2210_16165.homogeneousWeightCoord_two_pow`,
  `Papers.arxiv_2210_16165.homogeneousWeight`,
  `Papers.arxiv_2210_16165.homogeneousWeight_add_le`,
  `Papers.arxiv_2210_16165.homogeneousDist`,
  `Papers.arxiv_2210_16165.homogeneousDist_triangle`.
* **Block-coordinate index equivalence**: `Papers.arxiv_2210_16165.splitDoubleFinEquiv`.

## Source correspondence

All references are to `mgray.tex` (`arXiv:2210.16165v1`):
* Section 2 (Preliminaries and Notations, lines 177–200): Hamming, Lee, Euclidean, Chinese
  Euclidean, and homogeneous weights and distances over `ZMod m` and `ZMod (p ^ s)`.
* Section 3 (Remarks 3 and 6, lines 350–353 and 449–470): two-block `[c₀ | c₁]` coordinate
  identification `Fin (2 * n) ≃ Fin n × Fin 2` for length-doubling Gray maps.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_16165

/-! ### Lee weight and distance -/

section Lee

/-- The Lee weight of a residue class `u : ZMod m`, defined as `min u.val (m - u.val)`. -/
@[nolint unusedArguments]
def leeWeightCoord {m : ℕ} [NeZero m] (u : ZMod m) : ℕ :=
  min u.val (m - u.val)

theorem leeWeightCoord_def {m : ℕ} [NeZero m] (u : ZMod m) :
    leeWeightCoord u = min u.val (m - u.val) := (rfl)

/-- For a nonzero modulus `m`, the Lee weight of `u : ZMod m` equals `u.valMinAbs.natAbs`. -/
theorem leeWeightCoord_eq_valMinAbs_natAbs {m : ℕ} [NeZero m] (u : ZMod m) :
    leeWeightCoord u = u.valMinAbs.natAbs :=
  (ZMod.valMinAbs_natAbs_eq_min u).symm

@[simp]
theorem leeWeightCoord_zero {m : ℕ} [NeZero m] : leeWeightCoord (0 : ZMod m) = 0 := by
  simp [leeWeightCoord_eq_valMinAbs_natAbs]

@[simp]
theorem leeWeightCoord_eq_zero {m : ℕ} [NeZero m] {u : ZMod m} :
    leeWeightCoord u = 0 ↔ u = 0 := by
  simp [leeWeightCoord_eq_valMinAbs_natAbs]

@[simp]
theorem leeWeightCoord_neg {m : ℕ} [NeZero m] (u : ZMod m) :
    leeWeightCoord (-u) = leeWeightCoord u := by
  simp [leeWeightCoord_eq_valMinAbs_natAbs]

/-- Coordinatewise triangle inequality for the Lee weight on `ZMod m`. -/
theorem leeWeightCoord_add_le {m : ℕ} [NeZero m] (u v : ZMod m) :
    leeWeightCoord (u + v) ≤ leeWeightCoord u + leeWeightCoord v := by
  simpa only [leeWeightCoord_eq_valMinAbs_natAbs] using
    (ZMod.natAbs_valMinAbs_add_le u v).trans (Int.natAbs_add_le u.valMinAbs v.valMinAbs)

section Vector

variable {ι : Type*} [Fintype ι] {m : ℕ} [NeZero m]

/-- The Lee weight of a vector `x : ι → ZMod m`. -/
def leeWeight (x : ι → ZMod m) : ℕ :=
  ∑ i, leeWeightCoord (x i)

theorem leeWeight_def (x : ι → ZMod m) :
    leeWeight x = ∑ i, leeWeightCoord (x i) := (rfl)

@[simp]
theorem leeWeight_zero : leeWeight (0 : ι → ZMod m) = 0 := by
  simp [leeWeight_def]

@[simp]
theorem leeWeight_eq_zero {x : ι → ZMod m} : leeWeight x = 0 ↔ x = 0 := by
  simp [leeWeight_def, Finset.sum_eq_zero_iff, funext_iff]

@[simp]
theorem leeWeight_neg (x : ι → ZMod m) : leeWeight (-x) = leeWeight x := by
  simp [leeWeight_def]

/-- Triangle inequality for the Lee weight on `ι → ZMod m`. -/
theorem leeWeight_add_le (x y : ι → ZMod m) :
    leeWeight (x + y) ≤ leeWeight x + leeWeight y := by
  simp only [leeWeight_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ leeWeightCoord_add_le (x i) (y i)

/-- The Lee distance between two vectors `x, y : ι → ZMod m`. -/
def leeDist (x y : ι → ZMod m) : ℕ :=
  leeWeight (x - y)

theorem leeDist_def (x y : ι → ZMod m) : leeDist x y = leeWeight (x - y) := (rfl)

@[simp]
theorem leeDist_self (x : ι → ZMod m) : leeDist x x = 0 := by
  simp [leeDist_def]

@[simp]
theorem leeDist_zero_right (x : ι → ZMod m) : leeDist x 0 = leeWeight x := by
  simp [leeDist_def]

@[simp]
theorem leeDist_zero_left (x : ι → ZMod m) : leeDist 0 x = leeWeight x := by
  simp [leeDist_def]

@[simp]
theorem leeDist_eq_zero {x y : ι → ZMod m} : leeDist x y = 0 ↔ x = y := by
  simp [leeDist_def, sub_eq_zero]

/-- Symmetry of the Lee distance. -/
theorem leeDist_comm (x y : ι → ZMod m) : leeDist x y = leeDist y x := by
  rw [leeDist_def, leeDist_def, ← leeWeight_neg (x - y), neg_sub]

/-- Triangle inequality for the Lee distance. -/
theorem leeDist_triangle (x y z : ι → ZMod m) :
    leeDist x z ≤ leeDist x y + leeDist y z := by
  rw [leeDist_def, leeDist_def, leeDist_def, show x - z = (x - y) + (y - z) by ring]
  exact leeWeight_add_le (x - y) (y - z)

end Vector

end Lee

/-! ### Euclidean distance -/

section Euclidean

variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- The Euclidean weight of a word `x : ι → ZMod m` equals
`∑ i, min ((x i).val ^ 2) ((m - (x i).val) ^ 2)` for nonzero `m`. -/
theorem euclideanWeight_eq_sum_min_sq [NeZero m] (x : ι → ZMod m) :
    TauCeti.euclideanWeight x = ∑ i, min ((x i).val ^ 2) ((m - (x i).val) ^ 2) := by
  rw [TauCeti.euclideanWeight_eq_sum_min]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Monotone.map_min fun _ _ h ↦ Nat.pow_le_pow_left h 2

/-- The Euclidean distance between two words `x, y : ι → ZMod m`. -/
def euclideanDist (x y : ι → ZMod m) : ℕ :=
  TauCeti.euclideanWeight (x - y)

theorem euclideanDist_def (x y : ι → ZMod m) :
    euclideanDist x y = TauCeti.euclideanWeight (x - y) := (rfl)

@[simp]
theorem euclideanDist_self (x : ι → ZMod m) : euclideanDist x x = 0 := by
  simp [euclideanDist_def]

@[simp]
theorem euclideanDist_zero_right (x : ι → ZMod m) :
    euclideanDist x 0 = TauCeti.euclideanWeight x := by
  simp [euclideanDist_def]

@[simp]
theorem euclideanDist_zero_left (x : ι → ZMod m) :
    euclideanDist 0 x = TauCeti.euclideanWeight x := by
  simp [euclideanDist_def]

/-- Symmetry of the Euclidean distance. -/
theorem euclideanDist_comm (x y : ι → ZMod m) : euclideanDist x y = euclideanDist y x := by
  rw [euclideanDist_def, euclideanDist_def, ← TauCeti.euclideanWeight_neg (x - y), neg_sub]

@[simp]
theorem euclideanDist_eq_zero {x y : ι → ZMod m} : euclideanDist x y = 0 ↔ x = y := by
  simp [euclideanDist_def, sub_eq_zero]

end Euclidean

/-! ### Chinese Euclidean weight and distance -/

section ChineseEuclidean

/-- The Chinese Euclidean weight of a residue `u : ZMod m` for nonzero `m`. -/
@[nolint unusedArguments]
noncomputable def chineseEuclideanWeightCoord {m : ℕ} [NeZero m] (u : ZMod m) : ℝ :=
  2 - 2 * Real.cos (2 * Real.pi * (u.val : ℝ) / (m : ℝ))

theorem chineseEuclideanWeightCoord_def {m : ℕ} [NeZero m] (u : ZMod m) :
    chineseEuclideanWeightCoord u =
      2 - 2 * Real.cos (2 * Real.pi * (u.val : ℝ) / (m : ℝ)) := (rfl)

/-- The coordinatewise Chinese Euclidean weight is nonnegative. -/
theorem chineseEuclideanWeightCoord_nonneg {m : ℕ} [NeZero m] (u : ZMod m) :
    0 ≤ chineseEuclideanWeightCoord u := by
  rw [chineseEuclideanWeightCoord_def]
  linarith [Real.cos_le_one (2 * Real.pi * (u.val : ℝ) / (m : ℝ))]

@[simp]
theorem chineseEuclideanWeightCoord_zero {m : ℕ} [NeZero m] :
    chineseEuclideanWeightCoord (0 : ZMod m) = 0 := by
  simp [chineseEuclideanWeightCoord_def]

@[simp]
theorem chineseEuclideanWeightCoord_neg {m : ℕ} [NeZero m] (u : ZMod m) :
    chineseEuclideanWeightCoord (-u) = chineseEuclideanWeightCoord u := by
  by_cases hu : u = 0
  · subst hu; simp
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hval : ((-u).val : ℝ) = (m : ℝ) - (u.val : ℝ) := by
    have : NeZero u := ⟨hu⟩
    rw [ZMod.val_neg_of_ne_zero, Nat.cast_sub u.val_le]
  rw [chineseEuclideanWeightCoord_def, chineseEuclideanWeightCoord_def, hval]
  have harg : 2 * Real.pi * ((m : ℝ) - (u.val : ℝ)) / (m : ℝ) =
      2 * Real.pi - 2 * Real.pi * (u.val : ℝ) / (m : ℝ) := by
    field_simp
  rw [harg, Real.cos_two_pi_sub]

@[simp]
theorem chineseEuclideanWeightCoord_eq_zero_iff {m : ℕ} [NeZero m] {u : ZMod m} :
    chineseEuclideanWeightCoord u = 0 ↔ u = 0 := by
  rw [chineseEuclideanWeightCoord_def]
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hu_lt : (u.val : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (ZMod.val_lt u)
  have hnonneg : 0 ≤ 2 * Real.pi * (u.val : ℝ) / (m : ℝ) := by positivity
  have hlt : 2 * Real.pi * (u.val : ℝ) / (m : ℝ) < 2 * Real.pi := by
    rw [div_lt_iff₀ hm]
    exact mul_lt_mul_of_pos_left hu_lt Real.two_pi_pos
  have hneg_lt : -(2 * Real.pi) < 2 * Real.pi * (u.val : ℝ) / (m : ℝ) :=
    (neg_lt_zero.mpr Real.two_pi_pos).trans_le hnonneg
  constructor
  · intro h
    have hcos : Real.cos (2 * Real.pi * (u.val : ℝ) / (m : ℝ)) = 1 := by linarith
    have harg : 2 * Real.pi * (u.val : ℝ) / (m : ℝ) = 0 :=
      (Real.cos_eq_one_iff_of_lt_of_lt hneg_lt hlt).mp hcos
    have hu0 : (u.val : ℝ) = 0 := by
      have hmul : 2 * Real.pi * (u.val : ℝ) = 0 := by
        simpa [hm.ne'] using congrArg (· * (m : ℝ)) harg
      exact (mul_eq_zero.mp hmul).resolve_left Real.two_pi_pos.ne'
    exact (ZMod.val_eq_zero u).mp (Nat.cast_eq_zero.mp hu0)
  · rintro rfl
    simp

section Vector

variable {ι : Type*} [Fintype ι] {m : ℕ} [NeZero m]

/-- The Chinese Euclidean weight of a vector `x : ι → ZMod m`. -/
noncomputable def chineseEuclideanWeight (x : ι → ZMod m) : ℝ :=
  ∑ i, chineseEuclideanWeightCoord (x i)

theorem chineseEuclideanWeight_def (x : ι → ZMod m) :
    chineseEuclideanWeight x = ∑ i, chineseEuclideanWeightCoord (x i) := (rfl)

/-- The Chinese Euclidean weight is nonnegative. -/
theorem chineseEuclideanWeight_nonneg (x : ι → ZMod m) : 0 ≤ chineseEuclideanWeight x :=
  Finset.sum_nonneg fun i _ ↦ chineseEuclideanWeightCoord_nonneg (x i)

@[simp]
theorem chineseEuclideanWeight_zero : chineseEuclideanWeight (0 : ι → ZMod m) = 0 := by
  simp [chineseEuclideanWeight_def]

@[simp]
theorem chineseEuclideanWeight_neg (x : ι → ZMod m) :
    chineseEuclideanWeight (-x) = chineseEuclideanWeight x := by
  simp [chineseEuclideanWeight_def]

@[simp]
theorem chineseEuclideanWeight_eq_zero_iff {x : ι → ZMod m} :
    chineseEuclideanWeight x = 0 ↔ x = 0 := by
  rw [chineseEuclideanWeight_def,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ chineseEuclideanWeightCoord_nonneg (x i)]
  simp [funext_iff]

/-- The Chinese Euclidean distance between two vectors `x, y : ι → ZMod m`. -/
noncomputable def chineseEuclideanDist (x y : ι → ZMod m) : ℝ :=
  chineseEuclideanWeight (x - y)

theorem chineseEuclideanDist_def (x y : ι → ZMod m) :
    chineseEuclideanDist x y = chineseEuclideanWeight (x - y) := (rfl)

/-- The Chinese Euclidean distance is nonnegative. -/
theorem chineseEuclideanDist_nonneg (x y : ι → ZMod m) : 0 ≤ chineseEuclideanDist x y :=
  chineseEuclideanWeight_nonneg (x - y)

@[simp]
theorem chineseEuclideanDist_self (x : ι → ZMod m) : chineseEuclideanDist x x = 0 := by
  simp [chineseEuclideanDist_def]

@[simp]
theorem chineseEuclideanDist_zero_right (x : ι → ZMod m) :
    chineseEuclideanDist x 0 = chineseEuclideanWeight x := by
  simp [chineseEuclideanDist_def]

@[simp]
theorem chineseEuclideanDist_zero_left (x : ι → ZMod m) :
    chineseEuclideanDist 0 x = chineseEuclideanWeight x := by
  simp [chineseEuclideanDist_def]

/-- Symmetry of the Chinese Euclidean distance. -/
theorem chineseEuclideanDist_comm (x y : ι → ZMod m) :
    chineseEuclideanDist x y = chineseEuclideanDist y x := by
  rw [chineseEuclideanDist_def, chineseEuclideanDist_def, ← chineseEuclideanWeight_neg (x - y),
    neg_sub]

@[simp]
theorem chineseEuclideanDist_eq_zero_iff {x y : ι → ZMod m} :
    chineseEuclideanDist x y = 0 ↔ x = y := by
  simp [chineseEuclideanDist_def, sub_eq_zero]

end Vector

end ChineseEuclidean

/-! ### Homogeneous weight and distance -/

section Homogeneous

/-- The homogeneous weight of a residue `u : ZMod (p ^ s)`. -/
def homogeneousWeightCoord (p s : ℕ) (u : ZMod (p ^ s)) : ℕ :=
  if u = 0 then 0
  else if p ^ (s - 1) ∣ u.val then p ^ (s - 1)
  else p ^ (s - 2) * (p - 1)

theorem homogeneousWeightCoord_def (p s : ℕ) (u : ZMod (p ^ s)) :
    homogeneousWeightCoord p s u =
      if u = 0 then 0
      else if p ^ (s - 1) ∣ u.val then p ^ (s - 1)
      else p ^ (s - 2) * (p - 1) := (rfl)

@[simp]
theorem homogeneousWeightCoord_zero (p s : ℕ) :
    homogeneousWeightCoord p s (0 : ZMod (p ^ s)) = 0 := by
  simp [homogeneousWeightCoord_def]

/-- An element `u : ZMod (p ^ s)` belongs to the ideal generated by `p ^ (s - 1)` if and only if
`p ^ (s - 1) ∣ u.val`. -/
theorem mem_ideal_pow_pred_iff_dvd (p s : ℕ) (u : ZMod (p ^ s)) :
    u ∈ Ideal.span {(p ^ (s - 1) : ZMod (p ^ s))} ↔ p ^ (s - 1) ∣ u.val := by
  by_cases hp0 : p = 0
  · subst hp0
    rcases s with _ | _ | s
    · simp [Ideal.span_singleton_one]
    · simp [Ideal.span_singleton_one]
    · simp only [Nat.add_sub_cancel, Nat.cast_zero, zero_pow (Nat.succ_ne_zero s),
        Ideal.span_singleton_zero, Ideal.mem_bot, zero_dvd_iff, ZMod.val_eq_zero]
  · have hnz : NeZero (p ^ s) := ⟨pow_ne_zero s hp0⟩
    have hdvd_pow : p ^ (s - 1) ∣ p ^ s := Nat.pow_dvd_pow p (Nat.sub_le s 1)
    rw [Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, rfl⟩
      have hcast : ((a.val * p ^ (s - 1) : ℕ) : ZMod (p ^ s)) =
          a * (p ^ (s - 1) : ZMod (p ^ s)) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [← hcast, ZMod.val_natCast, Nat.dvd_mod_iff hdvd_pow]
      exact dvd_mul_left _ _
    · rintro ⟨k, hk⟩
      refine ⟨(k : ZMod (p ^ s)), ?_⟩
      rw [← ZMod.natCast_zmod_val u, hk]
      push_cast
      ring

@[simp]
theorem homogeneousWeightCoord_eq_zero {p s : ℕ} [hp : Fact p.Prime] {u : ZMod (p ^ s)} :
    homogeneousWeightCoord p s u = 0 ↔ u = 0 := by
  rw [homogeneousWeightCoord_def]
  split_ifs with hu hdvd
  · simp [hu]
  · have hpos : 0 < p ^ (s - 1) := pow_pos hp.out.pos _
    exact ⟨fun h ↦ absurd h hpos.ne', fun h ↦ absurd h hu⟩
  · have hpos1 : 0 < p ^ (s - 2) := pow_pos hp.out.pos _
    have hpos2 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
    have hpos : 0 < p ^ (s - 2) * (p - 1) := Nat.mul_pos hpos1 hpos2
    exact ⟨fun h ↦ absurd h hpos.ne', fun h ↦ absurd h hu⟩

@[simp]
theorem homogeneousWeightCoord_neg (p s : ℕ) (u : ZMod (p ^ s)) :
    homogeneousWeightCoord p s (-u) = homogeneousWeightCoord p s u := by
  have hdvd : p ^ (s - 1) ∣ (-u).val ↔ p ^ (s - 1) ∣ u.val := by
    rw [← mem_ideal_pow_pred_iff_dvd, ← mem_ideal_pow_pred_iff_dvd, Ideal.neg_mem_iff]
  simp only [homogeneousWeightCoord_def, neg_eq_zero, hdvd]

/-- When `s = 1`, the homogeneous weight on `ZMod (p ^ 1)` coincides with the Hamming weight. -/
theorem homogeneousWeightCoord_one_exp (p : ℕ) (u : ZMod (p ^ 1)) :
    homogeneousWeightCoord p 1 u = if u = 0 then 0 else 1 := by
  simp [homogeneousWeightCoord_def]

/-- When `p = 2` and `s = 2`, the homogeneous weight on `ZMod (2 ^ 2)` coincides with the Lee
weight. -/
theorem homogeneousWeightCoord_two_two (u : ZMod (2 ^ 2)) :
    homogeneousWeightCoord 2 2 u = leeWeightCoord u := by
  fin_cases u <;> decide

/-- For `p = 2` and `2 ≤ s`, the homogeneous weight takes the value `0` at `0`, `2 ^ (s - 1)` at
`2 ^ (s - 1)`, and `2 ^ (s - 2)` elsewhere. -/
theorem homogeneousWeightCoord_two_pow {s : ℕ} (hs : 2 ≤ s) (u : ZMod (2 ^ s)) :
    homogeneousWeightCoord 2 s u =
      if u = 0 then 0
      else if u = (2 ^ (s - 1) : ZMod (2 ^ s)) then 2 ^ (s - 1)
      else 2 ^ (s - 2) := by
  rw [homogeneousWeightCoord_def]
  by_cases hu : u = 0
  · simp [hu]
  simp only [hu, ↓reduceIte]
  have hlt : u.val < 2 ^ s := ZMod.val_lt u
  have hpow_eq : 2 ^ s = 2 * 2 ^ (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
  have hpow_lt : 2 ^ (s - 1) < 2 ^ s :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have hdvd : 2 ^ (s - 1) ∣ u.val ↔ u = (2 ^ (s - 1) : ZMod (2 ^ s)) := by
    constructor
    · rintro ⟨k, hk⟩
      have hk0 : 0 < k := by
        rcases eq_zero_or_pos k with rfl | hkpos
        · simp only [mul_zero] at hk
          exact absurd ((ZMod.val_eq_zero u).mp hk) hu
        · exact hkpos
      have hk2 : k < 2 := by
        rw [hk, hpow_eq, mul_comm 2] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      have hk1 : k = 1 := by omega
      subst hk1
      rw [mul_one] at hk
      rw [← ZMod.natCast_zmod_val u, hk]
      simp
    · rintro rfl
      have hcast : (2 ^ (s - 1) : ZMod (2 ^ s)) = ((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)) := by
        norm_cast
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hpow_lt]
  simp [hdvd]

/-- Coordinatewise triangle inequality for the homogeneous weight on `ZMod (p ^ s)` when `p` is
prime. -/
theorem homogeneousWeightCoord_add_le {p s : ℕ} [hp : Fact p.Prime] (u v : ZMod (p ^ s)) :
    homogeneousWeightCoord p s (u + v) ≤
      homogeneousWeightCoord p s u + homogeneousWeightCoord p s v := by
  rcases Nat.lt_trichotomy s 1 with hs0 | rfl | hs2
  · have hs0' : s = 0 := by omega
    subst hs0'
    have hnz : NeZero (p ^ 0) := ⟨by simp⟩
    have hu_lt : u.val < 1 := by simpa [pow_zero] using ZMod.val_lt u
    have hv_lt : v.val < 1 := by simpa [pow_zero] using ZMod.val_lt v
    have hu : u = 0 := (ZMod.val_eq_zero u).mp (by omega)
    have hv : v = 0 := (ZMod.val_eq_zero v).mp (by omega)
    rw [hu, hv, add_zero]
    simp
  · simp only [homogeneousWeightCoord_one_exp]
    rcases eq_or_ne u 0 with rfl | hu <;> rcases eq_or_ne v 0 with rfl | hv <;> simp_all
    split_ifs <;> omega
  · by_cases huv : u + v = 0
    · simp [huv]
    by_cases hu : u = 0
    · simp [hu]
    by_cases hv : v = 0
    · simp [hv]
    have hle : p ^ (s - 2) * (p - 1) ≤ p ^ (s - 1) := by
      have hs1 : s - 1 = (s - 2) + 1 := by omega
      rw [hs1, pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.sub_le p 1)
    have h2p : p ≤ 2 * (p - 1) := by
      have := hp.out.two_le
      omega
    have hpow_le : p ^ (s - 1) ≤ 2 * (p ^ (s - 2) * (p - 1)) := by
      have hs1 : s - 1 = (s - 2) + 1 := by omega
      calc
        p ^ (s - 1) = p ^ (s - 2) * p := by rw [hs1, pow_succ]
        _ ≤ p ^ (s - 2) * (2 * (p - 1)) := Nat.mul_le_mul_left _ h2p
        _ = 2 * (p ^ (s - 2) * (p - 1)) := by ring
    let I : Ideal (ZMod (p ^ s)) := Ideal.span {(p ^ (s - 1) : ZMod (p ^ s))}
    rw [homogeneousWeightCoord_def, homogeneousWeightCoord_def, homogeneousWeightCoord_def]
    simp only [huv, hu, hv, ↓reduceIte]
    by_cases huv_dvd : p ^ (s - 1) ∣ (u + v).val
    · simp only [huv_dvd, ↓reduceIte]
      by_cases hu_dvd : p ^ (s - 1) ∣ u.val
      · have hv_dvd : p ^ (s - 1) ∣ v.val := by
          rw [← mem_ideal_pow_pred_iff_dvd] at huv_dvd hu_dvd ⊢
          simpa using I.sub_mem huv_dvd hu_dvd
        simp only [hu_dvd, hv_dvd, ↓reduceIte]
        omega
      · have hv_ndvd : ¬ p ^ (s - 1) ∣ v.val := by
          intro hv_dvd
          rw [← mem_ideal_pow_pred_iff_dvd] at huv_dvd hu_dvd hv_dvd
          exact hu_dvd (by simpa using I.sub_mem huv_dvd hv_dvd)
        simp only [hu_dvd, hv_ndvd, ↓reduceIte]
        omega
    · simp only [huv_dvd, ↓reduceIte]
      split_ifs <;> omega

section Vector

variable {ι : Type*} [Fintype ι]

/-- The homogeneous weight of a vector `x : ι → ZMod (p ^ s)`. -/
def homogeneousWeight (p s : ℕ) (x : ι → ZMod (p ^ s)) : ℕ :=
  ∑ i, homogeneousWeightCoord p s (x i)

theorem homogeneousWeight_def (p s : ℕ) (x : ι → ZMod (p ^ s)) :
    homogeneousWeight p s x = ∑ i, homogeneousWeightCoord p s (x i) := (rfl)

@[simp]
theorem homogeneousWeight_zero (p s : ℕ) :
    homogeneousWeight p s (0 : ι → ZMod (p ^ s)) = 0 := by
  simp [homogeneousWeight_def]

@[simp]
theorem homogeneousWeight_eq_zero {p s : ℕ} [Fact p.Prime] {x : ι → ZMod (p ^ s)} :
    homogeneousWeight p s x = 0 ↔ x = 0 := by
  simp [homogeneousWeight_def, Finset.sum_eq_zero_iff, funext_iff]

@[simp]
theorem homogeneousWeight_neg (p s : ℕ) (x : ι → ZMod (p ^ s)) :
    homogeneousWeight p s (-x) = homogeneousWeight p s x := by
  simp [homogeneousWeight_def]

/-- When `s = 1`, the homogeneous weight on `ι → ZMod (p ^ 1)` coincides with the Hamming norm. -/
theorem homogeneousWeight_one_exp (p : ℕ) (x : ι → ZMod (p ^ 1)) :
    homogeneousWeight p 1 x = hammingNorm x := by
  classical
  simp only [homogeneousWeight_def, homogeneousWeightCoord_one_exp, hammingNorm,
    Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : x i = 0 <;> simp [h]

/-- When `p = 2` and `s = 2`, the homogeneous weight on `ι → ZMod (2 ^ 2)` coincides with the Lee
weight. -/
theorem homogeneousWeight_two_two (x : ι → ZMod (2 ^ 2)) :
    homogeneousWeight 2 2 x = leeWeight x := by
  simp [homogeneousWeight_def, leeWeight_def, homogeneousWeightCoord_two_two]

/-- Triangle inequality for the homogeneous weight on `ι → ZMod (p ^ s)` when `p` is prime. -/
theorem homogeneousWeight_add_le {p s : ℕ} [Fact p.Prime] (x y : ι → ZMod (p ^ s)) :
    homogeneousWeight p s (x + y) ≤ homogeneousWeight p s x + homogeneousWeight p s y := by
  simp only [homogeneousWeight_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ homogeneousWeightCoord_add_le (x i) (y i)

/-- The homogeneous distance between two vectors `x, y : ι → ZMod (p ^ s)`. -/
def homogeneousDist (p s : ℕ) (x y : ι → ZMod (p ^ s)) : ℕ :=
  homogeneousWeight p s (x - y)

theorem homogeneousDist_def (p s : ℕ) (x y : ι → ZMod (p ^ s)) :
    homogeneousDist p s x y = homogeneousWeight p s (x - y) := (rfl)

@[simp]
theorem homogeneousDist_self (p s : ℕ) (x : ι → ZMod (p ^ s)) :
    homogeneousDist p s x x = 0 := by
  simp [homogeneousDist_def]

@[simp]
theorem homogeneousDist_zero_right (p s : ℕ) (x : ι → ZMod (p ^ s)) :
    homogeneousDist p s x 0 = homogeneousWeight p s x := by
  simp [homogeneousDist_def]

@[simp]
theorem homogeneousDist_zero_left (p s : ℕ) (x : ι → ZMod (p ^ s)) :
    homogeneousDist p s 0 x = homogeneousWeight p s x := by
  simp [homogeneousDist_def]

/-- Symmetry of the homogeneous distance. -/
theorem homogeneousDist_comm (p s : ℕ) (x y : ι → ZMod (p ^ s)) :
    homogeneousDist p s x y = homogeneousDist p s y x := by
  rw [homogeneousDist_def, homogeneousDist_def, ← homogeneousWeight_neg p s (x - y), neg_sub]

@[simp]
theorem homogeneousDist_eq_zero {p s : ℕ} [Fact p.Prime] {x y : ι → ZMod (p ^ s)} :
    homogeneousDist p s x y = 0 ↔ x = y := by
  simp [homogeneousDist_def, sub_eq_zero]

/-- Triangle inequality for the homogeneous distance when `p` is prime. -/
theorem homogeneousDist_triangle {p s : ℕ} [Fact p.Prime] (x y z : ι → ZMod (p ^ s)) :
    homogeneousDist p s x z ≤ homogeneousDist p s x y + homogeneousDist p s y z := by
  rw [homogeneousDist_def, homogeneousDist_def, homogeneousDist_def,
    show x - z = (x - y) + (y - z) by ring]
  exact homogeneousWeight_add_le (x - y) (y - z)

end Vector

end Homogeneous

/-! ### Block-coordinate index equivalence -/

section BlockIndex

/-- Equivalence identifying `Fin (2 * n)` with `Fin n × Fin 2` in two-block `[c₀ | c₁]` order. -/
def splitDoubleFinEquiv (n : ℕ) : Fin (2 * n) ≃ Fin n × Fin 2 where
  toFun k := if hk : k.val < n then (⟨k.val, hk⟩, 0) else (⟨k.val - n, by omega⟩, 1)
  invFun p := match p.2 with
    | 0 => ⟨p.1.val, by omega⟩
    | 1 => ⟨n + p.1.val, by omega⟩
  left_inv k := by
    by_cases hk : k.val < n
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      ext
      dsimp
      omega
  right_inv p := by
    rcases p with ⟨j, c⟩
    fin_cases c
    · simp [j.isLt]
    · have hn : ¬ n + j.val < n := by omega
      simp only [hn, ↓reduceDIte]
      ext <;> simp

@[simp]
theorem splitDoubleFinEquiv_symm_zero (n : ℕ) (j : Fin n) :
    (splitDoubleFinEquiv n).symm (j, 0) = ⟨j.val, by omega⟩ := by
  ext
  simp [splitDoubleFinEquiv]

@[simp]
theorem splitDoubleFinEquiv_symm_one (n : ℕ) (j : Fin n) :
    (splitDoubleFinEquiv n).symm (j, 1) = ⟨n + j.val, by omega⟩ := by
  ext
  simp [splitDoubleFinEquiv]

@[simp]
theorem splitDoubleFinEquiv_apply_of_lt {n : ℕ} {k : Fin (2 * n)} (hk : k.val < n) :
    splitDoubleFinEquiv n k = (⟨k.val, hk⟩, 0) := by
  simp [splitDoubleFinEquiv, hk]

@[simp]
theorem splitDoubleFinEquiv_apply_of_le {n : ℕ} {k : Fin (2 * n)} (hk : n ≤ k.val) :
    splitDoubleFinEquiv n k = (⟨k.val - n, by omega⟩, 1) := by
  have hnot : ¬ k.val < n := Nat.not_lt.mpr hk
  simp [splitDoubleFinEquiv, hnot]

end BlockIndex

end Papers.arxiv_2210_16165
