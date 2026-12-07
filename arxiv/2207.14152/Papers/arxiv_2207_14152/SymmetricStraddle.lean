module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Angelina Chavera, Ivan
   Djordjevic, Valerie Manzano, Sergio Soto Quintero, Mrinal Kanti Roychowdhury, Hilda Tejeda,
   "Quantization for the mixtures of overlap probability distributions", arXiv:2207.14152v2,
   https://arxiv.org/abs/2207.14152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_14152.SymmetricReduction

import Papers.arxiv_2207_14152.Basic

/-!
# Straddling Root Forward Reductions for `V1`/`V2` Symmetric Centroidal Codebooks

This module establishes the boundary exclusions for `straddleQuad p D c = 0`, the `(1, 1)` corner
reductions, the impossibility of `V2(1, m)` (`V2EvenSet_one_eq_empty`, `V2OddSet_one_eq_empty`),
and the forward reductions from `V1EvenSet`, `V2EvenSet`, `V1OddSet`, `V2OddSet` to roots of
`straddleQuad p D c = 0` achieving `2 * straddleHalfCost p D u v`.

## Main declarations

- `no_straddleQuad_root_zero_left`, `straddleQuad_q0_neg_of_le_half`: boundary exclusions for
  $p = 0, D \ge 2$ and $p \ge 1, D \le 1, c \le 1/2$.
- `one_one_V1Even_straddle`, `one_one_V1Odd_straddle`, `V2EvenSet_one_eq_empty`,
  `V2OddSet_one_eq_empty`: `(1, 1)` corner case and impossibility of `V2(1, m)`.
- `mem_V1EvenSet_to_straddle`, `mem_V2EvenSet_to_straddle`, `mem_V1OddSet_to_straddle`,
  `mem_V2OddSet_to_straddle`: forward reductions to `straddleQuad p D c = 0` and
  `2 * straddleHalfCost p D u v`.

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Section 4 (Propositions 4.1–4.3 and Definition 4.6, lines 720–872): straddling root
    reduction for `V1` and `V2`.

## Formalization Notes

- For $k = 1$ and $m \ge 1$, `V2EvenSet 1 m = ∅` and `V2OddSet 1 m = ∅` (`V2EvenSet_one_eq_empty`,
  `V2OddSet_one_eq_empty`), showing why Definition 4.6 must allow empty
  `V1`/`V2` branches when defining $F(k, m)$.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2207_14152

/-! ### Boundary Exclusions for `straddleQuad p D c` -/

/-- For $p = 0$ and $D \ge 2$, `straddleQuad 0 D c` has negative discriminant and no real roots. -/
theorem no_straddleQuad_root_zero_left {D : ℕ} (hD : 2 ≤ D) (c : ℝ) :
    straddleQuad 0 D c ≠ 0 := by
  intro hq
  let d : ℝ := (D : ℝ)
  have hd2 : (2 : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast hD
  have hd1 : d + 1 ≠ 0 := by linarith
  let x : ℝ := d ^ 2 + 2 * d
  have hx8 : 8 ≤ x := by dsimp only [x]; nlinarith
  have hid : 2 * (d + 1) ^ 2 * (16 * x) * straddleQuad 0 D c =
      (16 * x * c - 4 * (x - 2)) ^ 2 + 16 * (x - 4) * (x + 1) := by
    rw [straddleQuad_def]
    dsimp only [d, x]
    push_cast
    field_simp [hd1]
    ring
  rw [hq, mul_zero] at hid
  nlinarith [sq_nonneg (16 * x * c - 4 * (x - 2))]

/-- For $p \ge 1$ and $D \le 1$, any $c \le 1/2$ with $v \ge 1/2$ satisfies
`straddleQuad p D c < 0`. -/
theorem straddleQuad_q0_neg_of_le_half {p D : ℕ} (hp : 1 ≤ p) (hD : D ≤ 1) {c : ℝ}
    (hv : 1 / 2 ≤ ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)) (hc : c ≤ 1 / 2) :
    straddleQuad p D c < 0 := by
  let d : ℝ := 2 * (p : ℝ) + 1
  have hd3 : (3 : ℝ) ≤ d := by
    have : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
    dsimp only [d]; linarith
  have hd_pos : 0 < d := by linarith
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hD with rfl | rfl
  · have hid : d ^ 2 * straddleQuad p 0 c =
        1 - d ^ 2 / 2 - 4 * (d ^ 2 + 1) * (1 / 2 - c) - 4 * (d ^ 2 - 1) * (1 / 2 - c) ^ 2 := by
      rw [straddleQuad_def]
      dsimp only [d]
      push_cast
      field_simp [hd_pos.ne']
      ring
    have h1 : 1 - d ^ 2 / 2 ≤ -7 / 2 := by nlinarith
    have h2 : 0 ≤ 4 * (d ^ 2 + 1) * (1 / 2 - c) := by nlinarith
    have h3 : 0 ≤ 4 * (d ^ 2 - 1) * (1 / 2 - c) ^ 2 := by nlinarith [sq_nonneg (1 / 2 - c)]
    nlinarith [sq_pos_of_pos hd_pos]
  · have hc14 : 1 / 4 ≤ c := by
      simp only [Nat.cast_one] at hv
      linarith
    have hpoly : (22 / 9 : ℝ) * c ^ 2 - c - 1 / 8 =
        (22 / 9) * (c - 1 / 4) * (c - 1 / 2) - (1 / 72) * (4 * c - 1) -
          (2 / 9) * (2 - 4 * c) := by
      ring
    have hterm1 : (22 / 9 : ℝ) * (c - 1 / 4) * (c - 1 / 2) ≤ 0 := by nlinarith
    have hterm2 : 1 / 72 ≤ (1 / 72 : ℝ) * (4 * c - 1) + (2 / 9) * (2 - 4 * c) := by linarith
    have hub : (22 / 9 : ℝ) * c ^ 2 - c - 1 / 8 ≤ -1 / 72 := by linarith
    have hid : 9 * d ^ 2 * straddleQuad p 1 c =
        9 * d ^ 2 * ((22 / 9) * c ^ 2 - c - 1 / 8) - 4 * (d ^ 2 - 9) * c ^ 2 := by
      rw [straddleQuad_def]
      dsimp only [d]
      push_cast
      field_simp [hd_pos.ne']
      ring
    have hd9 : 0 ≤ d ^ 2 - 9 := by nlinarith
    have hrem : 0 ≤ 4 * (d ^ 2 - 9) * c ^ 2 := mul_nonneg (by linarith) (sq_nonneg c)
    have hneg : 9 * d ^ 2 * ((22 / 9 : ℝ) * c ^ 2 - c - 1 / 8) < 0 := by nlinarith
    nlinarith [sq_pos_of_pos hd_pos]

/-! ### Helper Lemmas on Symmetry, Boundary Algebra, and `(1, 1)` / `V2(1, m)` Corners -/

private lemma symmSplit_isSymmetricCodebook {α : Finset ℝ}
    (hsym : ∀ x, x ∈ α ↔ 3 / 2 - x ∈ α) : IsSymmetricCodebook α := by
  rw [isSymmetricCodebook_iff]
  ext y
  simp only [Finset.mem_image]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hsym x).mp hx, fun hy ↦ ⟨3 / 2 - y, (hsym _).mp hy, by ring⟩⟩

private lemma abs_le_mid_iff {u v x : ℝ} (huv : u < v) :
    |x - u| ≤ |x - v| ↔ x ≤ (u + v) / 2 := by
  rw [← sq_le_sq]; constructor <;> intro h <;> nlinarith

private lemma abs_mid_le_iff {u v x : ℝ} (huv : u < v) :
    |x - v| ≤ |x - u| ↔ (u + v) / 2 ≤ x := by
  rw [← sq_le_sq]; constructor <;> intro h <;> nlinarith

private lemma intervalIntegral_minSqDist_eq_cell_on {α : Finset ℝ} {c u v : ℝ} (hc : c ∈ α)
    (huv : u ≤ v) (hsub : Icc u v ⊆ Metric.voronoiCell (α : Set ℝ) c) :
    ∫ x in u..v, minSqDist α x = ∫ x in u..v, (x - c) ^ 2 := by
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv,
    setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
  rw [minSqDist_eq_of_mem_voronoiCell hc (hsub hx), Real.norm_eq_abs, sq_abs]

private lemma intervalIntegral_split_minSqDist' (α : Finset ℝ) (a b c : ℝ) :
    ∫ x in a..c, minSqDist α x =
      (∫ x in a..b, minSqDist α x) + ∫ x in b..c, minSqDist α x :=
  (intervalIntegral.integral_add_adjacent_intervals
    ((continuous_minSqDist α).intervalIntegrable _ _)
    ((continuous_minSqDist α).intervalIntegrable _ _)).symm

private lemma crit_left_to_u {p : ℕ} (hp : 1 ≤ p) {a c u : ℝ} (hu_def : u = (a + c) / 2)
    (ha : a = (2 * (p : ℝ) - 1) * (a + c) / (4 * (p : ℝ))) :
    u = 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1) ∧ a = 2 * u - c := by
  have ha2 : a = 2 * u - c := by rw [hu_def]; ring
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : 2 * (p : ℝ) + 1 ≠ 0 := by positivity
  rw [ha2] at ha
  have hu_eq : u = 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1) := by
    rw [eq_div_iff hden]
    field_simp [hp_ne] at ha
    linarith [show a + c = 2 * u by rw [hu_def]; ring]
  exact ⟨hu_eq, ha2⟩

private lemma crit_right_even_to_v {r : ℕ} (hr : 1 ≤ r) {c b v : ℝ} (hv_def : v = (c + b) / 2)
    (hb : b = v + (3 / 4 - v) / (2 * (r : ℝ))) :
    v = (((2 * r : ℕ) : ℝ) * c + 3 / 4) / (((2 * r : ℕ) : ℝ) + 1) ∧ b = 2 * v - c := by
  have hb2 : b = 2 * v - c := by rw [hv_def]; ring
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : ((2 * r : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  rw [hb2] at hb
  have hv_eq : v = (((2 * r : ℕ) : ℝ) * c + 3 / 4) / (((2 * r : ℕ) : ℝ) + 1) := by
    rw [eq_div_iff hden]; push_cast
    field_simp [hr_ne] at hb
    linarith
  exact ⟨hv_eq, hb2⟩

private lemma crit_right_odd_to_v {r : ℕ} (hr : 1 ≤ r) {c b v : ℝ} (hv_def : v = (c + b) / 2)
    (hb : b = v + (3 / 4 - b) / (2 * (r : ℝ))) :
    v = (((2 * r + 1 : ℕ) : ℝ) * c + 3 / 4) / (((2 * r + 1 : ℕ) : ℝ) + 1) ∧ b = 2 * v - c := by
  have hb2 : b = 2 * v - c := by rw [hv_def]; ring
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : ((2 * r + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  rw [hb2] at hb
  have hv_eq : v = (((2 * r + 1 : ℕ) : ℝ) * c + 3 / 4) / (((2 * r + 1 : ℕ) : ℝ) + 1) := by
    rw [eq_div_iff hden]; push_cast
    field_simp [hr_ne] at hb
    linarith
  exact ⟨hv_eq, hb2⟩

private lemma halfIntervalVariance_eq_sub_half {u v c : ℝ} (hu0 : 0 ≤ u) (hu12 : u ≤ 1 / 2)
    (hv12 : 1 / 2 ≤ v) (hv34 : v ≤ 3 / 4) (huv : u < v) (hc : c = halfIntervalCentroid u v) :
    halfIntervalVariance u v =
      (c - u) ^ 3 / 6 + (c - 1 / 2) ^ 3 / 6 + (v - c) ^ 3 / 3 := by
  rw [halfIntervalVariance_def, ite_eq_left_iff.mpr (fun h ↦ absurd huv h), ← hc,
    integral_sq_sub_mul_halfDensity hu0 hu12 hv12 hv34]
  ring

private lemma V1Even_one_eq_straddleCost {k : ℕ} (hk : 1 ≤ k) {aₖ b₁ u : ℝ}
    (hu0 : 0 ≤ u) (hu12 : u ≤ 1 / 2) (huv : u < 3 / 4)
    (hu : u = (aₖ + b₁) / 2) (hc : b₁ = halfIntervalCentroid u (3 / 4)) :
    V1Even k 1 aₖ b₁ (3 / 4) = 2 * straddleHalfCost k 0 u (3 / 4) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha : aₖ = 2 * u - b₁ := by linarith
  rw [V1Even_eq_poly, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
    straddleHalfCost_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    halfIntervalVariance_eq_sub_half hu0 hu12 (by norm_num) le_rfl huv hc, ha]
  simp only [↓reduceIte]
  field_simp [hk_ne]; ring

private lemma V1Even_ge_two_eq_straddleCost {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    {aₖ b₁ b₂ u v : ℝ} (hu0 : 0 ≤ u) (hu12 : u ≤ 1 / 2) (hv12 : 1 / 2 ≤ v) (hv34 : v ≤ 3 / 4)
    (huv : u < v) (hu : u = (aₖ + b₁) / 2) (hv : v = (b₁ + b₂) / 2)
    (hc : b₁ = halfIntervalCentroid u v) :
    V1Even k m aₖ b₁ b₂ = 2 * straddleHalfCost k (2 * (m - 1)) u v := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD_ne : ((2 * (m - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1' : ¬ m ≤ 1 := by omega
  have hm_sub : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hD_cast : ((2 * (m - 1) : ℕ) : ℝ) = 2 * ((m - 1 : ℕ) : ℝ) := by push_cast; ring
  have ha : aₖ = 2 * u - b₁ := by linarith
  have hb : b₂ = 2 * v - b₁ := by linarith
  rw [V1Even_eq_poly, ite_eq_right_iff.mpr (fun h ↦ absurd h hm1'),
    straddleHalfCost_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    halfIntervalVariance_eq_sub_half hu0 hu12 hv12 hv34 huv hc, ha, hb, hm_sub, hD_cast]
  field_simp [hk_ne, hm_ne]; ring

private lemma V2Even_eq_straddleCost {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {aPrev aₖ b₁ u v : ℝ} (hu0 : 0 ≤ u) (hu12 : u ≤ 1 / 2) (hv12 : 1 / 2 ≤ v) (hv34 : v ≤ 3 / 4)
    (huv : u < v) (hu : u = (aPrev + aₖ) / 2) (hv : v = (aₖ + b₁) / 2)
    (hc : aₖ = halfIntervalCentroid u v) :
    V2Even k m aPrev aₖ b₁ = 2 * straddleHalfCost (k - 1) (2 * m) u v := by
  have hp_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1' : ¬ k ≤ 1 := by omega
  have hk_sub : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hD_cast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  have ha : aPrev = 2 * u - aₖ := by linarith
  have hb : b₁ = 2 * v - aₖ := by linarith
  rw [V2Even_eq_poly, ite_eq_right_iff.mpr (fun h ↦ absurd h hk1'),
    straddleHalfCost_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    halfIntervalVariance_eq_sub_half hu0 hu12 hv12 hv34 huv hc, ha, hb, hk_sub, hD_cast]
  field_simp [hp_ne, hm_ne]; ring

private lemma V1Odd_one_eq_straddleCost {k : ℕ} (hk : 1 ≤ k) {aₖ b₁ u v : ℝ}
    (hu0 : 0 ≤ u) (hu12 : u ≤ 1 / 2) (hv12 : 1 / 2 ≤ v) (hv34 : v ≤ 3 / 4) (huv : u < v)
    (hu : u = (aₖ + b₁) / 2) (hv : v = (b₁ + 3 / 4) / 2)
    (hc : b₁ = halfIntervalCentroid u v) :
    V1Odd k 1 aₖ b₁ (3 / 4) = 2 * straddleHalfCost k 1 u v := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha : aₖ = 2 * u - b₁ := by linarith
  have hb : b₁ = 2 * v - 3 / 4 := by linarith
  rw [V1Odd_eq_poly, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
    straddleHalfCost_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
    halfIntervalVariance_eq_sub_half hu0 hu12 hv12 hv34 huv hc, ha]
  rw [hb]; simp only [Nat.cast_one]; field_simp [hk_ne]; ring

private lemma V1Odd_ge_two_eq_straddleCost {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    {aₖ b₁ b₂ u v : ℝ} (hu0 : 0 ≤ u) (hu12 : u ≤ 1 / 2) (hv12 : 1 / 2 ≤ v) (hv34 : v ≤ 3 / 4)
    (huv : u < v) (hu : u = (aₖ + b₁) / 2) (hv : v = (b₁ + b₂) / 2)
    (hv_c : v = (((2 * (m - 1) + 1 : ℕ) : ℝ) * b₁ + 3 / 4) /
      (((2 * (m - 1) + 1 : ℕ) : ℝ) + 1))
    (hc : b₁ = halfIntervalCentroid u v) :
    V1Odd k m aₖ b₁ b₂ = 2 * straddleHalfCost k (2 * (m - 1) + 1) u v := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let D : ℕ := 2 * (m - 1) + 1
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1' : ¬ m ≤ 1 := by omega
  have hm_sub : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hD_cast : (D : ℝ) = 2 * ((m - 1 : ℕ) : ℝ) + 1 := by dsimp only [D]; push_cast; ring
  have hD1 : (D : ℝ) + 1 ≠ 0 := by positivity
  have hv_c' : v = ((D : ℝ) * b₁ + 3 / 4) / ((D : ℝ) + 1) := hv_c
  have h34_v : 3 / 4 - v = (D : ℝ) * (v - b₁) := by
    rw [eq_div_iff hD1] at hv_c'; linarith
  have ha : aₖ = 2 * u - b₁ := by linarith
  have hb : b₂ = 2 * v - b₁ := by linarith
  have h3_b2 : 3 - 4 * b₂ = 4 * ((D : ℝ) - 1) * (v - b₁) := by rw [hb]; linarith
  rw [V1Odd_eq_poly, ite_eq_right_iff.mpr (fun h ↦ absurd h hm1'),
    straddleHalfCost_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    halfIntervalVariance_eq_sub_half hu0 hu12 hv12 hv34 huv hc, ha, h3_b2, hb, h34_v,
    hm_sub, show (2 * (m - 1) + 1 : ℕ) = D from rfl, hD_cast]
  field_simp [hk_ne, hm_ne]; ring

private lemma V2Odd_eq_straddleCost {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {aPrev aₖ b₁ u v : ℝ} (hu0 : 0 ≤ u) (hu12 : u ≤ 1 / 2) (hv12 : 1 / 2 ≤ v) (hv34 : v ≤ 3 / 4)
    (huv : u < v) (hu : u = (aPrev + aₖ) / 2) (hv : v = (aₖ + b₁) / 2)
    (hv_c : v = (((2 * m + 1 : ℕ) : ℝ) * aₖ + 3 / 4) / (((2 * m + 1 : ℕ) : ℝ) + 1))
    (hc : aₖ = halfIntervalCentroid u v) :
    V2Odd k m aPrev aₖ b₁ = 2 * straddleHalfCost (k - 1) (2 * m + 1) u v := by
  have hp_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let D : ℕ := 2 * m + 1
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1' : ¬ k ≤ 1 := by omega
  have hk_sub : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hD_cast : (D : ℝ) = 2 * (m : ℝ) + 1 := by dsimp only [D]; push_cast; ring
  have hD1 : (D : ℝ) + 1 ≠ 0 := by positivity
  have hv_c' : v = ((D : ℝ) * aₖ + 3 / 4) / ((D : ℝ) + 1) := hv_c
  have h34_v : 3 / 4 - v = (D : ℝ) * (v - aₖ) := by
    rw [eq_div_iff hD1] at hv_c'; linarith
  have ha : aPrev = 2 * u - aₖ := by linarith
  have hb : b₁ = 2 * v - aₖ := by linarith
  have h3_b1 : 3 - 4 * b₁ = 4 * ((D : ℝ) - 1) * (v - aₖ) := by rw [hb]; linarith
  rw [V2Odd_eq_poly, ite_eq_right_iff.mpr (fun h ↦ absurd h hk1'),
    straddleHalfCost_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    halfIntervalVariance_eq_sub_half hu0 hu12 hv12 hv34 huv hc, ha, h3_b1, hb, h34_v,
    hk_sub, show (2 * m + 1 : ℕ) = D from rfl, hD_cast]
  field_simp [hp_ne, hm_ne]; ring

private lemma straddleQuad_of_uv {p D : ℕ} {u v c : ℝ}
    (hu : u = 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1))
    (hv : v = ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1))
    (hstr : 4 * c * (4 * v - 2 * u - 1) = 8 * v ^ 2 - 4 * u ^ 2 - 1) :
    straddleQuad p D c = 0 := by
  rw [straddleQuad_def, ← hu, ← hv]; dsimp only; linarith

/-- Corner reduction for `V1EvenSet 1 1`: yields a root `c ∈ (1/2, 3/4)` of `straddleQuad 1 0 c = 0`
with exact distortion `2 * straddleHalfCost 1 0 u (3/4)`. -/
theorem one_one_V1Even_straddle {d : ℝ} (hd : d ∈ V1EvenSet 1 1) :
    ∃ c : ℝ, 1 / 2 < c ∧ c < 3 / 4 ∧
      let u := 2 * (1 : ℝ) * c / (2 * (1 : ℝ) + 1)
      let v := ((0 : ℝ) * c + 3 / 4) / ((0 : ℝ) + 1)
      0 ≤ u ∧ u ≤ 1 / 2 ∧ 1 / 2 ≤ v ∧ v ≤ 3 / 4 ∧ u < v ∧
      straddleQuad 1 0 c = 0 ∧ d = 2 * straddleHalfCost 1 0 u v := by
  obtain ⟨_, _, α, a, b, hsplit, hcent, hV1, rfl⟩ := (mem_V1EvenSet_iff 1 1 d).mp hd
  rcases hsplit with ⟨hsym, _, _, ha_r, ha_in, _, hb_r, hb_in, hleft⟩
  change (a 0 + b 0) / 2 ≤ 1 / 2 at hV1
  let u : ℝ := (a 0 + b 0) / 2
  have ha0 : 0 < a 0 := (ha_r 0).1
  have hb12 : 1 / 2 < b 0 := (hb_r 0).1
  have hb34 : b 0 < 3 / 4 := (hb_r 0).2
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hu_le : u ≤ 1 / 2 := hV1
  have hab : a 0 < b 0 := by linarith [(ha_r 0).2]
  have hcell_a : Metric.voronoiCell (α : Set ℝ) (a 0) = Iic u := by
    ext x; simp only [Metric.mem_voronoiCell_iff, Finset.mem_coe, Real.dist_eq, mem_Iic, u]
    refine ⟨fun h ↦ (abs_le_mid_iff hab).mp (h (b 0) (hb_in 0)), fun hx y hy ↦ ?_⟩
    by_cases hy34 : y ≤ 3 / 4
    · rcases hleft y hy hy34 with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [Fin.eq_zero i]
      · rw [Fin.eq_zero j]; exact (abs_le_mid_iff hab).mpr hx
    · rcases hleft (3 / 2 - y) ((hsym _).mp hy) (by linarith) with ⟨i, hi⟩ | ⟨j, hj⟩
      · rw [Fin.eq_zero i] at hi
        exact (abs_le_mid_iff (by linarith : a 0 < y)).mpr (by linarith)
      · rw [Fin.eq_zero j] at hj
        exact (abs_le_mid_iff (by linarith : a 0 < y)).mpr (by linarith)
  have ha_eq : a 0 = u / 2 := by
    have hca := hcent (a 0) (ha_in 0)
    rw [hcell_a, condExp_overlapHalf_Iic_eq_halfIntervalCentroid hu_pos (hu_le.trans (by norm_num)),
      halfIntervalCentroid_of_le_half le_rfl hu_pos hu_le] at hca
    linarith
  have hcell_b : Metric.voronoiCell (α : Set ℝ) (b 0) = Icc u (3 / 4) := by
    ext x; simp only [Metric.mem_voronoiCell_iff, Finset.mem_coe, Real.dist_eq, mem_Icc, u]
    refine ⟨fun h ↦ ⟨(abs_mid_le_iff hab).mp (h (a 0) (ha_in 0)), ?_⟩, fun ⟨hx1, hx2⟩ y hy ↦ ?_⟩
    · have hr := (abs_le_mid_iff (by linarith : b 0 < 3 / 2 - b 0)).mp
        (h (3 / 2 - b 0) ((hsym _).mp (hb_in 0)))
      linarith
    · by_cases hy34 : y ≤ 3 / 4
      · rcases hleft y hy hy34 with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · rw [Fin.eq_zero i]; exact (abs_mid_le_iff hab).mpr hx1
        · rw [Fin.eq_zero j]
      · rcases hleft (3 / 2 - y) ((hsym _).mp hy) (by linarith) with ⟨i, hi⟩ | ⟨j, hj⟩
        · rw [Fin.eq_zero i] at hi
          exact (abs_le_mid_iff (by linarith : b 0 < y)).mpr (by linarith [(ha_r 0).2])
        · rw [Fin.eq_zero j] at hj
          exact (abs_le_mid_iff (by linarith : b 0 < y)).mpr (by linarith)
  have hb_eq : b 0 = halfIntervalCentroid u (3 / 4) := by
    have hcb := hcent (b 0) (hb_in 0)
    rw [hcell_b, condExp_overlapHalf_Icc_eq_halfIntervalCentroid hu_pos.le
      (by linarith) le_rfl] at hcb
    exact hcb
  let c : ℝ := b 0
  have hu_c : u = 2 * (1 : ℝ) * c / (2 * (1 : ℝ) + 1) := by
    have h3 : 3 * u = 2 * c := by dsimp only [u, c] at *; linarith
    rw [eq_div_iff (by norm_num)]; linarith
  have hv_c : (3 / 4 : ℝ) = ((0 : ℝ) * c + 3 / 4) / ((0 : ℝ) + 1) := by norm_num
  have hstr := (halfIntervalVariance_straddle_eq hu_pos.le hu_le (by norm_num) le_rfl
    (by linarith)).1
  have hq : straddleQuad 1 0 c = 0 := by
    rw [straddleQuad_def]; dsimp only; norm_num
    have hu_n : 2 * c / 3 = u := by norm_num at hu_c; linarith
    rw [hu_n]; dsimp only [c] at hstr ⊢; rw [← hb_eq] at hstr; linarith
  have hdist : distortionError (overlapUniformMeasure (1 / 2)) α =
      2 * straddleHalfCost 1 0 u (3 / 4) := by
    rw [distortionError_overlapUniformHalf_eq_half_left α (symmSplit_isSymmetricCodebook hsym),
      intervalIntegral_split_minSqDist' α 0 u (1 / 2),
      intervalIntegral_minSqDist_eq_cell_on (ha_in 0) hu_pos.le (fun _ hx ↦ hcell_a.symm ▸ hx.2),
      intervalIntegral_minSqDist_eq_cell_on (hb_in 0) hu_le
        (fun _ hx ↦ hcell_b.symm ▸ ⟨hx.1, hx.2.trans (by norm_num)⟩),
      intervalIntegral_minSqDist_eq_cell_on (hb_in 0) (by norm_num)
        (fun _ hx ↦ hcell_b.symm ▸ ⟨hu_le.trans hx.1, hx.2⟩),
      straddleHalfCost_def]
    simp only [Nat.cast_one, one_ne_zero, ↓reduceIte]
    have hvar : halfIntervalVariance u (3 / 4) =
        ∫ x in u..(3 / 4 : ℝ), (x - c) ^ 2 * overlapUniformDensity (1 / 2) x := by
      rw [halfIntervalVariance_def, ite_eq_left_iff.mpr
        (fun hn ↦ absurd (by linarith : u < 3 / 4) hn)]
      dsimp only [c]; rw [← hb_eq]
    rw [hvar, integral_sq_sub_mul_halfDensity hu_pos.le hu_le (by norm_num) le_rfl,
      intervalIntegral_sub_sq_eq, intervalIntegral_sub_sq_eq, intervalIntegral_sub_sq_eq, ha_eq]
    dsimp only [c]
    ring
  refine ⟨c, hb12, hb34, ?_⟩
  dsimp only
  rw [← hu_c, ← hv_c]
  exact ⟨hu_pos.le, hu_le, by norm_num, le_rfl, by linarith, hq, hdist⟩

/-- Corner reduction for `V1OddSet 1 1`: yields a root `c ∈ (1/2, 3/4)` of `straddleQuad 1 1 c = 0`
with exact distortion `2 * straddleHalfCost 1 1 u v`. -/
theorem one_one_V1Odd_straddle {d : ℝ} (hd : d ∈ V1OddSet 1 1) :
    ∃ c : ℝ, 1 / 2 < c ∧ c < 3 / 4 ∧
      let u := 2 * (1 : ℝ) * c / (2 * (1 : ℝ) + 1)
      let v := ((1 : ℝ) * c + 3 / 4) / ((1 : ℝ) + 1)
      0 ≤ u ∧ u ≤ 1 / 2 ∧ 1 / 2 ≤ v ∧ v ≤ 3 / 4 ∧ u < v ∧
      straddleQuad 1 1 c = 0 ∧ d = 2 * straddleHalfCost 1 1 u v := by
  obtain ⟨_, _, α, a, b, hsplit, hcent, hV1, rfl⟩ := (mem_V1OddSet_iff 1 1 d).mp hd
  rcases hsplit with ⟨hsym, _, h34, _, ha_r, ha_in, _, hb_r, hb_in, hleft⟩
  change (a 0 + b 0) / 2 ≤ 1 / 2 at hV1
  let u : ℝ := (a 0 + b 0) / 2
  let v : ℝ := (b 0 + 3 / 4) / 2
  have ha0 : 0 < a 0 := (ha_r 0).1
  have hb12 : 1 / 2 < b 0 := (hb_r 0).1
  have hb34 : b 0 < 3 / 4 := (hb_r 0).2
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hu_le : u ≤ 1 / 2 := hV1
  have hv_gt : 1 / 2 < v := by dsimp only [v]; linarith
  have hv_lt : v < 3 / 4 := by dsimp only [v]; linarith
  have hab : a 0 < b 0 := by linarith [(ha_r 0).2]
  have hcell_a : Metric.voronoiCell (α : Set ℝ) (a 0) = Iic u := by
    ext x; simp only [Metric.mem_voronoiCell_iff, Finset.mem_coe, Real.dist_eq, mem_Iic, u]
    refine ⟨fun h ↦ (abs_le_mid_iff hab).mp (h (b 0) (hb_in 0)), fun hx y hy ↦ ?_⟩
    by_cases hy34 : y < 3 / 4
    · rcases hleft y hy hy34 with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [Fin.eq_zero i]
      · rw [Fin.eq_zero j]; exact (abs_le_mid_iff hab).mpr hx
    · exact (abs_le_mid_iff (by linarith [(ha_r 0).2] : a 0 < y)).mpr (by linarith)
  have ha_eq : a 0 = u / 2 := by
    have hca := hcent (a 0) (ha_in 0)
    rw [hcell_a, condExp_overlapHalf_Iic_eq_halfIntervalCentroid hu_pos (hu_le.trans (by norm_num)),
      halfIntervalCentroid_of_le_half le_rfl hu_pos hu_le] at hca
    linarith
  have hcell_b : Metric.voronoiCell (α : Set ℝ) (b 0) = Icc u v := by
    ext x; simp only [Metric.mem_voronoiCell_iff, Finset.mem_coe, Real.dist_eq, mem_Icc, u, v]
    refine ⟨fun h ↦ ⟨(abs_mid_le_iff hab).mp (h (a 0) (ha_in 0)),
        (abs_le_mid_iff hb34).mp (h (3 / 4) h34)⟩, fun ⟨hx1, hx2⟩ y hy ↦ ?_⟩
    by_cases hy34 : y < 3 / 4
    · rcases hleft y hy hy34 with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [Fin.eq_zero i]; exact (abs_mid_le_iff hab).mpr hx1
      · rw [Fin.eq_zero j]
    · exact (abs_le_mid_iff (by linarith : b 0 < y)).mpr (by linarith)
  have hcell_34 : Icc v (3 / 4) ⊆ Metric.voronoiCell (α : Set ℝ) (3 / 4) := fun x hx ↦ by
    rw [Metric.mem_voronoiCell_iff]; intro y hy; rw [Finset.mem_coe] at hy
    rw [Real.dist_eq, Real.dist_eq]
    by_cases hy34 : y < 3 / 4
    · rcases hleft y hy hy34 with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [Fin.eq_zero i]; exact (abs_mid_le_iff (by linarith [(ha_r 0).2] : a 0 < 3 / 4)).mpr
          (by dsimp only [v] at hx; linarith [hx.1, hab])
      · rw [Fin.eq_zero j]; exact (abs_mid_le_iff hb34).mpr hx.1
    · rcases eq_or_lt_of_le (not_lt.mp hy34) with rfl | hgt
      · exact le_rfl
      · exact (abs_le_mid_iff hgt).mpr (by linarith [hx.2])
  have hb_eq : b 0 = halfIntervalCentroid u v := by
    have hcb := hcent (b 0) (hb_in 0)
    rw [hcell_b, condExp_overlapHalf_Icc_eq_halfIntervalCentroid hu_pos.le (by linarith) hv_lt.le]
      at hcb
    exact hcb
  let c : ℝ := b 0
  have hu_c : u = 2 * (1 : ℝ) * c / (2 * (1 : ℝ) + 1) := by
    have h3 : 3 * u = 2 * c := by dsimp only [u, c] at *; linarith
    rw [eq_div_iff (by norm_num)]; linarith
  have hv_c : v = ((1 : ℝ) * c + 3 / 4) / ((1 : ℝ) + 1) := by dsimp only [c, v]; ring
  have hstr := (halfIntervalVariance_straddle_eq hu_pos.le hu_le hv_gt.le hv_lt.le
    (by linarith)).1
  have hq : straddleQuad 1 1 c = 0 := by
    rw [straddleQuad_def]; dsimp only; norm_num
    have hu_n : 2 * c / 3 = u := by norm_num at hu_c; linarith
    have hv_n : (c + 3 / 4) / 2 = v := by norm_num at hv_c; linarith
    rw [hu_n, hv_n]; dsimp only [c] at hstr ⊢; rw [← hb_eq] at hstr; linarith
  have hdist : distortionError (overlapUniformMeasure (1 / 2)) α =
      2 * straddleHalfCost 1 1 u v := by
    rw [distortionError_overlapUniformHalf_eq_half_left α (symmSplit_isSymmetricCodebook hsym),
      intervalIntegral_split_minSqDist' α 0 u (1 / 2),
      intervalIntegral_split_minSqDist' α (1 / 2) v (3 / 4),
      intervalIntegral_minSqDist_eq_cell_on (ha_in 0) hu_pos.le (fun _ hx ↦ hcell_a.symm ▸ hx.2),
      intervalIntegral_minSqDist_eq_cell_on (hb_in 0) hu_le
        (fun _ hx ↦ hcell_b.symm ▸ ⟨hx.1, hx.2.trans hv_gt.le⟩),
      intervalIntegral_minSqDist_eq_cell_on (hb_in 0) hv_gt.le
        (fun _ hx ↦ hcell_b.symm ▸ ⟨hu_le.trans hx.1, hx.2⟩),
      intervalIntegral_minSqDist_eq_cell_on h34 hv_lt.le hcell_34,
      straddleHalfCost_def]
    simp only [Nat.cast_one, one_ne_zero, ↓reduceIte]
    have hvar : halfIntervalVariance u v =
        ∫ x in u..v, (x - c) ^ 2 * overlapUniformDensity (1 / 2) x := by
      rw [halfIntervalVariance_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by linarith : u < v) hn)]
      dsimp only [c]; rw [← hb_eq]
    rw [hvar, integral_sq_sub_mul_halfDensity hu_pos.le hu_le hv_gt.le hv_lt.le,
      intervalIntegral_sub_sq_eq, intervalIntegral_sub_sq_eq, intervalIntegral_sub_sq_eq,
      intervalIntegral_sub_sq_eq, ha_eq]
    dsimp only [c, v]
    ring
  refine ⟨c, hb12, hb34, ?_⟩
  dsimp only
  rw [← hu_c, ← hv_c]
  exact ⟨hu_pos.le, hu_le, hv_gt.le, hv_lt.le, by linarith, hq, hdist⟩

/-- `V2EvenSet 1 m` is empty for every $m$: a single left site with $(a_1 + b_1)/2 \ge 1/2$
contradicts `no_straddleQuad_root_zero_left`. -/
theorem V2EvenSet_one_eq_empty (m : ℕ) : V2EvenSet 1 m = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro d hd
  obtain ⟨_, hm, α, a, b, hsplit, hcent, hV2, _⟩ := (mem_V2EvenSet_iff 1 m d).mp hd
  have hsplit' := hsplit
  rcases hsplit with ⟨hsym, _, _, ha_r, ha_in, hb_m, hb_r, hb_in, hleft⟩
  let a₁ : ℝ := a 0
  let b₁ : ℝ := b ⟨0, hm⟩
  let v : ℝ := (a₁ + b₁) / 2
  have ha0 : 0 < a₁ := (ha_r 0).1
  have ha12 : a₁ ≤ 1 / 2 := (ha_r 0).2
  have hb12 : 1 / 2 < b₁ := (hb_r ⟨0, hm⟩).1
  have hb34 : b₁ < 3 / 4 := (hb_r ⟨0, hm⟩).2
  have hv_ge : 1 / 2 ≤ v := by simpa [a₁, b₁, v] using hV2
  have hv_pos : 0 < v := by linarith
  have hv34 : v < 3 / 4 := by dsimp only [v]; linarith
  have hab : a₁ < b₁ := ha12.trans_lt hb12
  have hcell_a : Metric.voronoiCell (α : Set ℝ) a₁ = Iic v := by
    ext x; simp only [Metric.mem_voronoiCell_iff, Finset.mem_coe, Real.dist_eq, mem_Iic, v]
    refine ⟨fun h ↦ (abs_le_mid_iff hab).mp (h b₁ (hb_in ⟨0, hm⟩)), fun hx y hy ↦ ?_⟩
    by_cases hy34 : y ≤ 3 / 4
    · rcases hleft y hy hy34 with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [Fin.eq_zero i]
      · have hbj : b₁ ≤ b j := hb_m.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
        exact (abs_le_mid_iff (hab.trans_le hbj)).mpr (by linarith)
    · exact (abs_le_mid_iff (by linarith : a₁ < y)).mpr (by linarith)
  have ha_eq : a₁ = halfIntervalCentroid 0 v := by
    have hca := hcent a₁ (ha_in 0)
    rw [hcell_a, condExp_overlapHalf_Iic_eq_halfIntervalCentroid hv_pos hv34.le] at hca
    exact hca
  have hq : ∃ D : ℕ, 2 ≤ D ∧ v = ((D : ℝ) * a₁ + 3 / 4) / ((D : ℝ) + 1) := by
    by_cases hm1 : m = 1
    · subst hm1
      have hcell_b : Metric.voronoiCell (α : Set ℝ) b₁ = Icc v (3 / 4) := by
        ext x; simp only [Metric.mem_voronoiCell_iff, Finset.mem_coe, Real.dist_eq, mem_Icc, v]
        refine ⟨fun h ↦ ⟨(abs_mid_le_iff hab).mp (h a₁ (ha_in 0)), ?_⟩,
            fun ⟨hx1, hx2⟩ y hy ↦ ?_⟩
        · have hr := (abs_le_mid_iff (by linarith : b₁ < 3 / 2 - b₁)).mp
            (h (3 / 2 - b₁) ((hsym _).mp (hb_in 0)))
          linarith
        · by_cases hy34 : y ≤ 3 / 4
          · rcases hleft y hy hy34 with ⟨i, rfl⟩ | ⟨j, rfl⟩
            · rw [Fin.eq_zero i]; exact (abs_mid_le_iff hab).mpr hx1
            · rw [Fin.eq_zero j]; exact le_rfl
          · rcases hleft (3 / 2 - y) ((hsym _).mp hy) (by linarith) with ⟨i, hi⟩ | ⟨j, hj⟩
            · rw [Fin.eq_zero i] at hi
              exact (abs_le_mid_iff (by linarith : b₁ < y)).mpr (by linarith)
            · rw [Fin.eq_zero j] at hj
              have hb0 : b₁ = b 0 := rfl
              rw [hb0]
              exact (abs_le_mid_iff (by linarith : b 0 < y)).mpr (by linarith)
      have hb_eq : b₁ = (v + 3 / 4) / 2 := by
        have hcb := hcent b₁ (hb_in 0)
        rw [hcell_b, condExp_overlapHalf_Icc_eq_halfIntervalCentroid hv_pos.le hv34 le_rfl,
          halfIntervalCentroid_of_half_le hv_ge hv34 le_rfl] at hcb
        exact hcb
      exact ⟨2, le_rfl, by push_cast; linarith [show b₁ = 2 * v - a₁ by dsimp only [v]; ring]⟩
    · have hm2 : 2 ≤ m := by omega
      let aFun : Fin 1 → ℝ := fun _ ↦ a₁
      have haFun : a = aFun := funext fun i ↦ by rw [Fin.eq_zero i]
      rw [haFun] at hsplit'
      obtain ⟨_, _, _, hcrit, _⟩ := (prop72_even hm2 hsplit' hcent).2 hV2
      rw [critEqV2Even_def] at hcrit
      have hb_eq : b₁ = v + (3 / 4 - v) / (2 * (m : ℝ)) := by simpa [a₁, b₁, v] using hcrit.2
      exact ⟨2 * m, by omega, (crit_right_even_to_v hm rfl hb_eq).1⟩
  obtain ⟨D, hD2, hv_c⟩ := hq
  have hstr := (halfIntervalVariance_straddle_eq le_rfl (by norm_num) hv_ge hv34.le hv_pos).1
  rw [← ha_eq] at hstr
  have hquad : straddleQuad 0 D a₁ = 0 := by
    rw [straddleQuad_def]; dsimp only; rw [← hv_c]; norm_num; linarith
  exact no_straddleQuad_root_zero_left hD2 a₁ hquad

/-- `V2OddSet 1 m` is empty for every $m$: a single left site with $(a_1 + b_1)/2 \ge 1/2$
contradicts `no_straddleQuad_root_zero_left`. -/
theorem V2OddSet_one_eq_empty (m : ℕ) : V2OddSet 1 m = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro d hd
  obtain ⟨_, hm, α, a, b, hsplit, hcent, hV2, _⟩ := (mem_V2OddSet_iff 1 m d).mp hd
  have hsplit' := hsplit
  rcases hsplit with ⟨_, _, h34, _, ha_r, ha_in, hb_m, hb_r, hb_in, hleft⟩
  let a₁ : ℝ := a 0
  let b₁ : ℝ := b ⟨0, hm⟩
  let v : ℝ := (a₁ + b₁) / 2
  have ha0 : 0 < a₁ := (ha_r 0).1
  have ha12 : a₁ ≤ 1 / 2 := (ha_r 0).2
  have hb12 : 1 / 2 < b₁ := (hb_r ⟨0, hm⟩).1
  have hb34 : b₁ < 3 / 4 := (hb_r ⟨0, hm⟩).2
  have hv_ge : 1 / 2 ≤ v := by simpa [a₁, b₁, v] using hV2
  have hv_pos : 0 < v := by linarith
  have hv34 : v < 3 / 4 := by dsimp only [v]; linarith
  have hab : a₁ < b₁ := ha12.trans_lt hb12
  have hcell_a : Metric.voronoiCell (α : Set ℝ) a₁ = Iic v := by
    ext x; simp only [Metric.mem_voronoiCell_iff, Finset.mem_coe, Real.dist_eq, mem_Iic, v]
    refine ⟨fun h ↦ (abs_le_mid_iff hab).mp (h b₁ (hb_in ⟨0, hm⟩)), fun hx y hy ↦ ?_⟩
    by_cases hy34 : y < 3 / 4
    · rcases hleft y hy hy34 with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [Fin.eq_zero i]
      · have hbj : b₁ ≤ b j := hb_m.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
        exact (abs_le_mid_iff (hab.trans_le hbj)).mpr (by linarith)
    · exact (abs_le_mid_iff (by linarith : a₁ < y)).mpr (by linarith)
  have ha_eq : a₁ = halfIntervalCentroid 0 v := by
    have hca := hcent a₁ (ha_in 0)
    rw [hcell_a, condExp_overlapHalf_Iic_eq_halfIntervalCentroid hv_pos hv34.le] at hca
    exact hca
  have hq : ∃ D : ℕ, 2 ≤ D ∧ v = ((D : ℝ) * a₁ + 3 / 4) / ((D : ℝ) + 1) := by
    by_cases hm1 : m = 1
    · subst hm1
      have hcell_b : Metric.voronoiCell (α : Set ℝ) b₁ = Icc v ((b₁ + 3 / 4) / 2) := by
        ext x; simp only [Metric.mem_voronoiCell_iff, Finset.mem_coe, Real.dist_eq, mem_Icc, v]
        refine ⟨fun h ↦ ⟨(abs_mid_le_iff hab).mp (h a₁ (ha_in 0)),
            (abs_le_mid_iff hb34).mp (h (3 / 4) h34)⟩, fun ⟨hx1, hx2⟩ y hy ↦ ?_⟩
        by_cases hy34 : y < 3 / 4
        · rcases hleft y hy hy34 with ⟨i, rfl⟩ | ⟨j, rfl⟩
          · rw [Fin.eq_zero i]; exact (abs_mid_le_iff hab).mpr hx1
          · rw [Fin.eq_zero j]; exact le_rfl
        · exact (abs_le_mid_iff (by linarith : b₁ < y)).mpr (by linarith)
      have hv_lt_mid : v < (b₁ + 3 / 4) / 2 := by dsimp only [v]; linarith
      have hmid_le : (b₁ + 3 / 4) / 2 ≤ 3 / 4 := by linarith
      have hb_eq : b₁ = (v + (b₁ + 3 / 4) / 2) / 2 := by
        have hcb := hcent b₁ (hb_in 0)
        rw [hcell_b, condExp_overlapHalf_Icc_eq_halfIntervalCentroid hv_pos.le hv_lt_mid hmid_le,
          halfIntervalCentroid_of_half_le hv_ge hv_lt_mid hmid_le] at hcb
        exact hcb
      exact ⟨3, by omega, by push_cast; linarith [show b₁ = 2 * v - a₁ by dsimp only [v]; ring]⟩
    · have hm2 : 2 ≤ m := by omega
      let aFun : Fin 1 → ℝ := fun _ ↦ a₁
      have haFun : a = aFun := funext fun i ↦ by rw [Fin.eq_zero i]
      rw [haFun] at hsplit'
      obtain ⟨_, _, _, hcrit, _⟩ := (prop72_odd hm2 hsplit' hcent).2 hV2
      rw [critEqV2Odd_def] at hcrit
      have hb_eq : b₁ = v + (3 / 4 - b₁) / (2 * (m : ℝ)) := by simpa [a₁, b₁, v] using hcrit.2
      exact ⟨2 * m + 1, by omega, (crit_right_odd_to_v hm rfl hb_eq).1⟩
  obtain ⟨D, hD2, hv_c⟩ := hq
  have hstr := (halfIntervalVariance_straddle_eq le_rfl (by norm_num) hv_ge hv34.le hv_pos).1
  rw [← ha_eq] at hstr
  have hquad : straddleQuad 0 D a₁ = 0 := by
    rw [straddleQuad_def]; dsimp only; rw [← hv_c]; norm_num; linarith
  exact no_straddleQuad_root_zero_left hD2 a₁ hquad

/-! ### Forward Reductions from `V1`/`V2` to `straddleQuad p D c = 0` -/

/-- Forward reduction for `V1EvenSet k m`: yields `c ∈ (1/2, 3/4)` solving
`straddleQuad k (2*(m-1)) c = 0` with exact distortion `2 * straddleHalfCost k (2*(m-1)) u v`. -/
theorem mem_V1EvenSet_to_straddle {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {d : ℝ}
    (hd : d ∈ V1EvenSet k m) :
    ∃ c : ℝ, 1 / 2 < c ∧ c < 3 / 4 ∧
      let p := k
      let D := 2 * (m - 1)
      let u := 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1)
      let v := ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)
      0 ≤ u ∧ u ≤ 1 / 2 ∧ 1 / 2 ≤ v ∧ v ≤ 3 / 4 ∧ u < v ∧
      straddleQuad p D c = 0 ∧ d = 2 * straddleHalfCost p D u v := by
  by_cases hk1 : k = 1 <;> by_cases hm1 : m = 1
  · subst hk1; subst hm1
    simpa using one_one_V1Even_straddle hd
  · subst hk1
    have hm2 : 2 ≤ m := by omega
    obtain ⟨_, _, α, a, b, hsplit, hcent, hV1, rfl⟩ := (mem_V1EvenSet_iff 1 m d).mp hd
    let a₁ : ℝ := a 0
    have haFun : a = fun _ : Fin 1 ↦ a₁ := funext fun i ↦ by rw [Fin.eq_zero i]
    have hsplit' := hsplit; rw [haFun] at hsplit'
    have hV1' : (a₁ + b ⟨0, by omega⟩) / 2 ≤ 1 / 2 := by simpa [a₁] using hV1
    obtain ⟨_, hb_cent, _, hcrit, hdist⟩ := (prop72_even hm2 hsplit' hcent).1 hV1'
    let b₁ : ℝ := b ⟨0, by omega⟩; let b₂ : ℝ := b ⟨1, by omega⟩
    let u : ℝ := (a₁ + b₁) / 2; let v : ℝ := (b₁ + b₂) / 2; let D : ℕ := 2 * (m - 1)
    have ha0 : 0 < a₁ := (hsplit.2.2.2.1 0).1
    have hb12 : 1 / 2 < b₁ := (hsplit.2.2.2.2.2.2.1 ⟨0, by omega⟩).1
    have hb234 : b₂ < 3 / 4 := (hsplit.2.2.2.2.2.2.1 ⟨1, by omega⟩).2
    have hb12_lt : b₁ < b₂ := hsplit.2.2.2.2.2.1 (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    have hu_pos : 0 < u := by dsimp only [u]; linarith
    have hv_gt : 1 / 2 < v := by dsimp only [v]; linarith
    have hv_lt : v < 3 / 4 := by dsimp only [v]; linarith
    have huv : u < v := hV1'.trans_lt hv_gt
    rw [critEqV1Even_def] at hcrit
    have hm1' : ¬ m ≤ 1 := by omega
    simp only [hm1', ↓reduceIte] at hcrit
    obtain ⟨hu_c, _⟩ := crit_left_to_u le_rfl rfl (by simpa [u] using hcrit.1)
    have hm_sub : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    obtain ⟨hv_c, _⟩ := crit_right_even_to_v (r := m - 1) (by omega) rfl
      (by simpa [v, hm_sub] using hcrit.2.2)
    have hcent_uv : b₁ = halfIntervalCentroid u v := by
      rwa [condExp_overlapHalf_Icc_eq_halfIntervalCentroid hu_pos.le huv hv_lt.le] at hb_cent
    have hstr := (halfIntervalVariance_straddle_eq hu_pos.le hV1' hv_gt.le hv_lt.le huv).1
    rw [← hcent_uv] at hstr
    have hq : straddleQuad 1 D b₁ = 0 := straddleQuad_of_uv hu_c hv_c hstr
    have hdist' : distortionError (overlapUniformMeasure (1 / 2)) α =
        2 * straddleHalfCost 1 D u v := by
      rw [hdist]
      exact V1Even_ge_two_eq_straddleCost le_rfl hm2 hu_pos.le hV1' hv_gt.le hv_lt.le huv
        rfl rfl hcent_uv
    refine ⟨b₁, hb12, hb12_lt.trans hb234, ?_⟩
    dsimp only; rw [← hu_c, ← hv_c]
    exact ⟨hu_pos.le, hV1', hv_gt.le, hv_lt.le, huv, hq, hdist'⟩
  · subst hm1
    have hk2 : 2 ≤ k := by omega
    obtain ⟨_, _, α, a, b, hsplit, hcent, hV1, rfl⟩ := (mem_V1EvenSet_iff k 1 d).mp hd
    let b₁ : ℝ := b 0
    have hbFun : b = fun _ : Fin 1 ↦ b₁ := funext fun j ↦ by rw [Fin.eq_zero j]
    have hsplit' := hsplit; rw [hbFun] at hsplit'
    have hV1' : (a ⟨k - 1, by omega⟩ + b₁) / 2 ≤ 1 / 2 := by simpa [b₁] using hV1
    obtain ⟨_, _, hb_cent, hcrit, hdist⟩ := (prop71_even hk2 hsplit' hcent).1 hV1'
    let aₖ : ℝ := a ⟨k - 1, by omega⟩; let u : ℝ := (aₖ + b₁) / 2
    have ha0 : 0 < aₖ := (hsplit.2.2.2.1 ⟨k - 1, by omega⟩).1
    have hb12 : 1 / 2 < b₁ := (hsplit.2.2.2.2.2.2.1 0).1
    have hb34 : b₁ < 3 / 4 := (hsplit.2.2.2.2.2.2.1 0).2
    have hu_pos : 0 < u := by dsimp only [u]; linarith
    have huv : u < 3 / 4 := by dsimp only [u, aₖ]; linarith
    rw [critEqV1Even_def] at hcrit
    simp only [le_rfl, ↓reduceIte] at hcrit
    obtain ⟨hu_c, _⟩ := crit_left_to_u hk rfl hcrit.1
    have hv_c : (3 / 4 : ℝ) = (((0 : ℕ) : ℝ) * b₁ + 3 / 4) / (((0 : ℕ) : ℝ) + 1) := by norm_num
    have hcent_uv : b₁ = halfIntervalCentroid u (3 / 4) := by
      rwa [condExp_overlapHalf_Icc_eq_halfIntervalCentroid hu_pos.le huv le_rfl] at hb_cent
    have hstr := (halfIntervalVariance_straddle_eq hu_pos.le hV1' (by norm_num) le_rfl huv).1
    rw [← hcent_uv] at hstr
    have hq : straddleQuad k 0 b₁ = 0 := straddleQuad_of_uv hu_c hv_c hstr
    have hdist' : distortionError (overlapUniformMeasure (1 / 2)) α =
        2 * straddleHalfCost k 0 u (3 / 4) := by
      rw [hdist]
      exact V1Even_one_eq_straddleCost hk hu_pos.le hV1' huv rfl hcent_uv
    refine ⟨b₁, hb12, hb34, ?_⟩
    dsimp only; simp only [Nat.sub_self, mul_zero]; rw [← hu_c, ← hv_c]
    exact ⟨hu_pos.le, hV1', by norm_num, le_rfl, huv, hq, hdist'⟩
  · have hk2 : 2 ≤ k := by omega
    have hm2 : 2 ≤ m := by omega
    obtain ⟨_, _, α, a, b, hsplit, hcent, hV1, rfl⟩ := (mem_V1EvenSet_iff k m d).mp hd
    obtain ⟨_, _, hb_cent, _, hcrit, hdist⟩ := (prop73_even hk2 hm2 hsplit hcent).1 hV1
    let aₖ : ℝ := a ⟨k - 1, by omega⟩; let b₁ : ℝ := b ⟨0, by omega⟩; let b₂ : ℝ := b ⟨1, by omega⟩
    let u : ℝ := (aₖ + b₁) / 2; let v : ℝ := (b₁ + b₂) / 2; let D : ℕ := 2 * (m - 1)
    have ha0 : 0 < aₖ := (hsplit.2.2.2.1 ⟨k - 1, by omega⟩).1
    have hb12 : 1 / 2 < b₁ := (hsplit.2.2.2.2.2.2.1 ⟨0, by omega⟩).1
    have hb234 : b₂ < 3 / 4 := (hsplit.2.2.2.2.2.2.1 ⟨1, by omega⟩).2
    have hb12_lt : b₁ < b₂ := hsplit.2.2.2.2.2.1 (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    have hu_pos : 0 < u := by dsimp only [u]; linarith
    have hv_gt : 1 / 2 < v := by dsimp only [v]; linarith
    have hv_lt : v < 3 / 4 := by dsimp only [v]; linarith
    have huv : u < v := hV1.trans_lt hv_gt
    rw [critEqV1Even_def] at hcrit
    have hm1' : ¬ m ≤ 1 := by omega
    simp only [hm1', ↓reduceIte] at hcrit
    obtain ⟨hu_c, _⟩ := crit_left_to_u hk rfl hcrit.1
    have hm_sub : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    obtain ⟨hv_c, _⟩ := crit_right_even_to_v (r := m - 1) (by omega) rfl
      (by simpa [v, hm_sub] using hcrit.2.2)
    have hcent_uv : b₁ = halfIntervalCentroid u v := by
      rwa [condExp_overlapHalf_Icc_eq_halfIntervalCentroid hu_pos.le huv hv_lt.le] at hb_cent
    have hstr := (halfIntervalVariance_straddle_eq hu_pos.le hV1 hv_gt.le hv_lt.le huv).1
    rw [← hcent_uv] at hstr
    have hq : straddleQuad k D b₁ = 0 := straddleQuad_of_uv hu_c hv_c hstr
    have hdist' : distortionError (overlapUniformMeasure (1 / 2)) α =
        2 * straddleHalfCost k D u v := by
      rw [hdist]
      exact V1Even_ge_two_eq_straddleCost hk hm2 hu_pos.le hV1 hv_gt.le hv_lt.le huv
        rfl rfl hcent_uv
    refine ⟨b₁, hb12, hb12_lt.trans hb234, ?_⟩
    dsimp only; rw [← hu_c, ← hv_c]
    exact ⟨hu_pos.le, hV1, hv_gt.le, hv_lt.le, huv, hq, hdist'⟩

/-- Forward reduction for `V2EvenSet k m`: forces $2 \le k$ and yields `c ∈ (0, 1/2]` solving
`straddleQuad (k-1) (2*m) c = 0` with exact distortion `2 * straddleHalfCost (k-1) (2*m) u v`. -/
theorem mem_V2EvenSet_to_straddle {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {d : ℝ}
    (hd : d ∈ V2EvenSet k m) :
    2 ≤ k ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧
      let p := k - 1
      let D := 2 * m
      let u := 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1)
      let v := ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)
      0 ≤ u ∧ u ≤ 1 / 2 ∧ 1 / 2 ≤ v ∧ v ≤ 3 / 4 ∧ u < v ∧
      straddleQuad p D c = 0 ∧ d = 2 * straddleHalfCost p D u v := by
  by_cases hk1 : k = 1
  · subst hk1; rw [V2EvenSet_one_eq_empty] at hd; exact False.elim hd
  have hk2 : 2 ≤ k := by omega
  refine ⟨hk2, ?_⟩
  obtain ⟨_, _, α, a, b, hsplit, hcent, hV2, rfl⟩ := (mem_V2EvenSet_iff k m d).mp hd
  let p : ℕ := k - 1; let D : ℕ := 2 * m
  let aPrev : ℝ := a ⟨k - 2, by omega⟩; let aₖ : ℝ := a ⟨k - 1, by omega⟩
  let b₁ : ℝ := b ⟨0, by omega⟩; let u : ℝ := (aPrev + aₖ) / 2; let v : ℝ := (aₖ + b₁) / 2
  have haprev_pos : 0 < aPrev := (hsplit.2.2.2.1 ⟨k - 2, by omega⟩).1
  have hak_pos : 0 < aₖ := (hsplit.2.2.2.1 ⟨k - 1, by omega⟩).1
  have hak_le : aₖ ≤ 1 / 2 := (hsplit.2.2.2.1 ⟨k - 1, by omega⟩).2
  have ha_lt : aPrev < aₖ := hsplit.2.2.1 (Fin.mk_lt_mk.mpr (by omega))
  have hb12 : 1 / 2 < b₁ := (hsplit.2.2.2.2.2.2.1 ⟨0, by omega⟩).1
  have hb34 : b₁ < 3 / 4 := (hsplit.2.2.2.2.2.2.1 ⟨0, by omega⟩).2
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hu_le : u ≤ 1 / 2 := by dsimp only [u]; linarith
  have hv_ge : 1 / 2 ≤ v := hV2
  have hv_lt : v < 3 / 4 := by dsimp only [v]; linarith
  have huv : u < v := by dsimp only [u, v]; linarith [ha_lt.trans (hak_le.trans_lt hb12)]
  have hak_cent : aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc u v]) := by
    by_cases hm1 : m = 1
    · subst hm1
      have hbFun : b = fun _ : Fin 1 ↦ b₁ := funext fun j ↦ congrArg b (Fin.ext (by omega))
      have hsplit' := hsplit; rw [hbFun] at hsplit'
      exact (prop71_even hk2 hsplit' hcent).2 (by simpa [b₁] using hV2) |>.2.1
    · exact (prop73_even hk2 (by omega) hsplit hcent).2 hV2 |>.2.1
  have hcrit : critEqV2Even k m aPrev aₖ b₁ ∧
      distortionError (overlapUniformMeasure (1 / 2)) α = V2Even k m aPrev aₖ b₁ := by
    by_cases hm1 : m = 1
    · subst hm1
      have hbFun : b = fun _ : Fin 1 ↦ b₁ := funext fun j ↦ congrArg b (Fin.ext (by omega))
      have hsplit' := hsplit; rw [hbFun] at hsplit'
      have h := (prop71_even hk2 hsplit' hcent).2 (by simpa [b₁] using hV2)
      exact ⟨h.2.2.2.1, h.2.2.2.2⟩
    · have h := (prop73_even hk2 (by omega) hsplit hcent).2 hV2
      exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  rw [critEqV2Even_def] at hcrit
  have hk1' : ¬ k ≤ 1 := by omega
  simp only [hk1', ↓reduceIte] at hcrit
  have hk_sub : ((k : ℝ) - 1) = (p : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  obtain ⟨hu_c, _⟩ := crit_left_to_u (p := p) (by omega) rfl
    (by simpa [u, hk_sub] using hcrit.1.1.1)
  obtain ⟨hv_c, _⟩ := crit_right_even_to_v hm rfl hcrit.1.2
  have hcent_uv : aₖ = halfIntervalCentroid u v := by
    rwa [condExp_overlapHalf_Icc_eq_halfIntervalCentroid hu_pos.le huv hv_lt.le] at hak_cent
  have hstr := (halfIntervalVariance_straddle_eq hu_pos.le hu_le hv_ge hv_lt.le huv).1
  rw [← hcent_uv] at hstr
  have hq : straddleQuad p D aₖ = 0 := straddleQuad_of_uv hu_c hv_c hstr
  have hdist : distortionError (overlapUniformMeasure (1 / 2)) α =
      2 * straddleHalfCost p D u v := by
    rw [hcrit.2]
    exact V2Even_eq_straddleCost hk2 hm hu_pos.le hu_le hv_ge hv_lt.le huv rfl rfl hcent_uv
  refine ⟨aₖ, hak_pos, hak_le, ?_⟩
  dsimp only; rw [← hu_c, ← hv_c]
  exact ⟨hu_pos.le, hu_le, hv_ge, hv_lt.le, huv, hq, hdist⟩

/-- Forward reduction for `V1OddSet k m`: yields `c ∈ (1/2, 3/4)` solving
`straddleQuad k (2*(m-1)+1) c = 0` with distortion `2 * straddleHalfCost k (2*(m-1)+1) u v`. -/
theorem mem_V1OddSet_to_straddle {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {d : ℝ}
    (hd : d ∈ V1OddSet k m) :
    ∃ c : ℝ, 1 / 2 < c ∧ c < 3 / 4 ∧
      let p := k
      let D := 2 * (m - 1) + 1
      let u := 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1)
      let v := ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)
      0 ≤ u ∧ u ≤ 1 / 2 ∧ 1 / 2 ≤ v ∧ v ≤ 3 / 4 ∧ u < v ∧
      straddleQuad p D c = 0 ∧ d = 2 * straddleHalfCost p D u v := by
  by_cases hk1 : k = 1 <;> by_cases hm1 : m = 1
  · subst hk1; subst hm1; simpa using one_one_V1Odd_straddle hd
  · subst hk1
    have hm2 : 2 ≤ m := by omega
    obtain ⟨_, _, α, a, b, hsplit, hcent, hV1, rfl⟩ := (mem_V1OddSet_iff 1 m d).mp hd
    let a₁ : ℝ := a 0
    have haFun : a = fun _ : Fin 1 ↦ a₁ := funext fun i ↦ by rw [Fin.eq_zero i]
    have hsplit' := hsplit; rw [haFun] at hsplit'
    have hV1' : (a₁ + b ⟨0, by omega⟩) / 2 ≤ 1 / 2 := by simpa [a₁] using hV1
    obtain ⟨_, hb_cent, _, hcrit, hdist⟩ := (prop72_odd hm2 hsplit' hcent).1 hV1'
    let b₁ : ℝ := b ⟨0, by omega⟩; let b₂ : ℝ := b ⟨1, by omega⟩
    let u : ℝ := (a₁ + b₁) / 2; let v : ℝ := (b₁ + b₂) / 2; let D : ℕ := 2 * (m - 1) + 1
    have ha0 : 0 < a₁ := (hsplit.2.2.2.2.1 0).1
    have hb12 : 1 / 2 < b₁ := (hsplit.2.2.2.2.2.2.2.1 ⟨0, by omega⟩).1
    have hb234 : b₂ < 3 / 4 := (hsplit.2.2.2.2.2.2.2.1 ⟨1, by omega⟩).2
    have hb12_lt : b₁ < b₂ := hsplit.2.2.2.2.2.2.1 (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    have hu_pos : 0 < u := by dsimp only [u]; linarith
    have hv_gt : 1 / 2 < v := by dsimp only [v]; linarith
    have hv_lt : v < 3 / 4 := by dsimp only [v]; linarith
    have huv : u < v := hV1'.trans_lt hv_gt
    rw [critEqV1Odd_def] at hcrit
    have hm1' : ¬ m ≤ 1 := by omega
    simp only [hm1', ↓reduceIte] at hcrit
    obtain ⟨hu_c, _⟩ := crit_left_to_u le_rfl rfl (by simpa [u] using hcrit.1)
    have hm_sub : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    obtain ⟨hv_c, _⟩ := crit_right_odd_to_v (r := m - 1) (by omega) rfl
      (by simpa [v, hm_sub] using hcrit.2.2)
    have hcent_uv : b₁ = halfIntervalCentroid u v := by
      rwa [condExp_overlapHalf_Icc_eq_halfIntervalCentroid hu_pos.le huv hv_lt.le] at hb_cent
    have hstr := (halfIntervalVariance_straddle_eq hu_pos.le hV1' hv_gt.le hv_lt.le huv).1
    rw [← hcent_uv] at hstr
    have hq : straddleQuad 1 D b₁ = 0 := straddleQuad_of_uv hu_c hv_c hstr
    have hdist' : distortionError (overlapUniformMeasure (1 / 2)) α =
        2 * straddleHalfCost 1 D u v := by
      rw [hdist]
      exact V1Odd_ge_two_eq_straddleCost le_rfl hm2 hu_pos.le hV1' hv_gt.le hv_lt.le huv
        rfl rfl hv_c hcent_uv
    refine ⟨b₁, hb12, hb12_lt.trans hb234, ?_⟩
    dsimp only; rw [← hu_c, ← hv_c]
    exact ⟨hu_pos.le, hV1', hv_gt.le, hv_lt.le, huv, hq, hdist'⟩
  · subst hm1
    have hk2 : 2 ≤ k := by omega
    obtain ⟨_, _, α, a, b, hsplit, hcent, hV1, rfl⟩ := (mem_V1OddSet_iff k 1 d).mp hd
    let b₁ : ℝ := b 0
    have hbFun : b = fun _ : Fin 1 ↦ b₁ := funext fun j ↦ by rw [Fin.eq_zero j]
    have hsplit' := hsplit; rw [hbFun] at hsplit'
    have hV1' : (a ⟨k - 1, by omega⟩ + b₁) / 2 ≤ 1 / 2 := by simpa [b₁] using hV1
    obtain ⟨_, _, hb_cent, hcrit, hdist⟩ := (prop71_odd hk2 hsplit' hcent).1 hV1'
    let aₖ : ℝ := a ⟨k - 1, by omega⟩; let u : ℝ := (aₖ + b₁) / 2; let v : ℝ := (b₁ + 3 / 4) / 2
    have ha0 : 0 < aₖ := (hsplit.2.2.2.2.1 ⟨k - 1, by omega⟩).1
    have hb12 : 1 / 2 < b₁ := (hsplit.2.2.2.2.2.2.2.1 0).1
    have hb34 : b₁ < 3 / 4 := (hsplit.2.2.2.2.2.2.2.1 0).2
    have hu_pos : 0 < u := by dsimp only [u]; linarith
    have hv_gt : 1 / 2 < v := by dsimp only [v]; linarith
    have hv_lt : v < 3 / 4 := by dsimp only [v]; linarith
    have huv : u < v := hV1'.trans_lt hv_gt
    rw [critEqV1Odd_def] at hcrit
    simp only [le_rfl, ↓reduceIte] at hcrit
    obtain ⟨hu_c, _⟩ := crit_left_to_u hk rfl hcrit.1
    have hv_c : v = (((1 : ℕ) : ℝ) * b₁ + 3 / 4) / (((1 : ℕ) : ℝ) + 1) := by
      dsimp only [v]; norm_num
    have hcent_uv : b₁ = halfIntervalCentroid u v := by
      rwa [condExp_overlapHalf_Icc_eq_halfIntervalCentroid hu_pos.le huv hv_lt.le] at hb_cent
    have hstr := (halfIntervalVariance_straddle_eq hu_pos.le hV1' hv_gt.le hv_lt.le huv).1
    rw [← hcent_uv] at hstr
    have hq : straddleQuad k 1 b₁ = 0 := straddleQuad_of_uv hu_c hv_c hstr
    have hdist' : distortionError (overlapUniformMeasure (1 / 2)) α =
        2 * straddleHalfCost k 1 u v := by
      rw [hdist]
      exact V1Odd_one_eq_straddleCost hk hu_pos.le hV1' hv_gt.le hv_lt.le huv rfl rfl hcent_uv
    refine ⟨b₁, hb12, hb34, ?_⟩
    dsimp only; simp only [Nat.sub_self, mul_zero, zero_add]; rw [← hu_c, ← hv_c]
    exact ⟨hu_pos.le, hV1', hv_gt.le, hv_lt.le, huv, hq, hdist'⟩
  · have hk2 : 2 ≤ k := by omega
    have hm2 : 2 ≤ m := by omega
    obtain ⟨_, _, α, a, b, hsplit, hcent, hV1, rfl⟩ := (mem_V1OddSet_iff k m d).mp hd
    obtain ⟨_, _, hb_cent, _, hcrit, hdist⟩ := (prop73_odd hk2 hm2 hsplit hcent).1 hV1
    let aₖ : ℝ := a ⟨k - 1, by omega⟩; let b₁ : ℝ := b ⟨0, by omega⟩; let b₂ : ℝ := b ⟨1, by omega⟩
    let u : ℝ := (aₖ + b₁) / 2; let v : ℝ := (b₁ + b₂) / 2; let D : ℕ := 2 * (m - 1) + 1
    have ha0 : 0 < aₖ := (hsplit.2.2.2.2.1 ⟨k - 1, by omega⟩).1
    have hb12 : 1 / 2 < b₁ := (hsplit.2.2.2.2.2.2.2.1 ⟨0, by omega⟩).1
    have hb234 : b₂ < 3 / 4 := (hsplit.2.2.2.2.2.2.2.1 ⟨1, by omega⟩).2
    have hb12_lt : b₁ < b₂ := hsplit.2.2.2.2.2.2.1 (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    have hu_pos : 0 < u := by dsimp only [u]; linarith
    have hv_gt : 1 / 2 < v := by dsimp only [v]; linarith
    have hv_lt : v < 3 / 4 := by dsimp only [v]; linarith
    have huv : u < v := hV1.trans_lt hv_gt
    rw [critEqV1Odd_def] at hcrit
    have hm1' : ¬ m ≤ 1 := by omega
    simp only [hm1', ↓reduceIte] at hcrit
    obtain ⟨hu_c, _⟩ := crit_left_to_u hk rfl hcrit.1
    have hm_sub : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    obtain ⟨hv_c, _⟩ := crit_right_odd_to_v (r := m - 1) (by omega) rfl
      (by simpa [v, hm_sub] using hcrit.2.2)
    have hcent_uv : b₁ = halfIntervalCentroid u v := by
      rwa [condExp_overlapHalf_Icc_eq_halfIntervalCentroid hu_pos.le huv hv_lt.le] at hb_cent
    have hstr := (halfIntervalVariance_straddle_eq hu_pos.le hV1 hv_gt.le hv_lt.le huv).1
    rw [← hcent_uv] at hstr
    have hq : straddleQuad k D b₁ = 0 := straddleQuad_of_uv hu_c hv_c hstr
    have hdist' : distortionError (overlapUniformMeasure (1 / 2)) α =
        2 * straddleHalfCost k D u v := by
      rw [hdist]
      exact V1Odd_ge_two_eq_straddleCost hk hm2 hu_pos.le hV1 hv_gt.le hv_lt.le huv
        rfl rfl hv_c hcent_uv
    refine ⟨b₁, hb12, hb12_lt.trans hb234, ?_⟩
    dsimp only; rw [← hu_c, ← hv_c]
    exact ⟨hu_pos.le, hV1, hv_gt.le, hv_lt.le, huv, hq, hdist'⟩

/-- Forward reduction for `V2OddSet k m`: forces $2 \le k$ and yields `c ∈ (0, 1/2]` solving
`straddleQuad (k-1) (2*m+1) c = 0` with distortion `2 * straddleHalfCost (k-1) (2*m+1) u v`. -/
theorem mem_V2OddSet_to_straddle {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {d : ℝ}
    (hd : d ∈ V2OddSet k m) :
    2 ≤ k ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧
      let p := k - 1
      let D := 2 * m + 1
      let u := 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1)
      let v := ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)
      0 ≤ u ∧ u ≤ 1 / 2 ∧ 1 / 2 ≤ v ∧ v ≤ 3 / 4 ∧ u < v ∧
      straddleQuad p D c = 0 ∧ d = 2 * straddleHalfCost p D u v := by
  by_cases hk1 : k = 1
  · subst hk1; rw [V2OddSet_one_eq_empty] at hd; exact False.elim hd
  have hk2 : 2 ≤ k := by omega
  refine ⟨hk2, ?_⟩
  obtain ⟨_, _, α, a, b, hsplit, hcent, hV2, rfl⟩ := (mem_V2OddSet_iff k m d).mp hd
  let p : ℕ := k - 1; let D : ℕ := 2 * m + 1
  let aPrev : ℝ := a ⟨k - 2, by omega⟩; let aₖ : ℝ := a ⟨k - 1, by omega⟩
  let b₁ : ℝ := b ⟨0, by omega⟩; let u : ℝ := (aPrev + aₖ) / 2; let v : ℝ := (aₖ + b₁) / 2
  have haprev_pos : 0 < aPrev := (hsplit.2.2.2.2.1 ⟨k - 2, by omega⟩).1
  have hak_pos : 0 < aₖ := (hsplit.2.2.2.2.1 ⟨k - 1, by omega⟩).1
  have hak_le : aₖ ≤ 1 / 2 := (hsplit.2.2.2.2.1 ⟨k - 1, by omega⟩).2
  have ha_lt : aPrev < aₖ := hsplit.2.2.2.1 (Fin.mk_lt_mk.mpr (by omega))
  have hb12 : 1 / 2 < b₁ := (hsplit.2.2.2.2.2.2.2.1 ⟨0, by omega⟩).1
  have hb34 : b₁ < 3 / 4 := (hsplit.2.2.2.2.2.2.2.1 ⟨0, by omega⟩).2
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hu_le : u ≤ 1 / 2 := by dsimp only [u]; linarith
  have hv_ge : 1 / 2 ≤ v := hV2
  have hv_lt : v < 3 / 4 := by dsimp only [v]; linarith
  have huv : u < v := by dsimp only [u, v]; linarith [ha_lt.trans (hak_le.trans_lt hb12)]
  have hak_cent : aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc u v]) := by
    by_cases hm1 : m = 1
    · subst hm1
      have hbFun : b = fun _ : Fin 1 ↦ b₁ := funext fun j ↦ congrArg b (Fin.ext (by omega))
      have hsplit' := hsplit; rw [hbFun] at hsplit'
      exact (prop71_odd hk2 hsplit' hcent).2 (by simpa [b₁] using hV2) |>.2.1
    · exact (prop73_odd hk2 (by omega) hsplit hcent).2 hV2 |>.2.1
  have hcrit : critEqV2Odd k m aPrev aₖ b₁ ∧
      distortionError (overlapUniformMeasure (1 / 2)) α = V2Odd k m aPrev aₖ b₁ := by
    by_cases hm1 : m = 1
    · subst hm1
      have hbFun : b = fun _ : Fin 1 ↦ b₁ := funext fun j ↦ congrArg b (Fin.ext (by omega))
      have hsplit' := hsplit; rw [hbFun] at hsplit'
      have h := (prop71_odd hk2 hsplit' hcent).2 (by simpa [b₁] using hV2)
      exact ⟨h.2.2.2.1, h.2.2.2.2⟩
    · have h := (prop73_odd hk2 (by omega) hsplit hcent).2 hV2
      exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  rw [critEqV2Odd_def] at hcrit
  have hk1' : ¬ k ≤ 1 := by omega
  simp only [hk1', ↓reduceIte] at hcrit
  have hk_sub : ((k : ℝ) - 1) = (p : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  obtain ⟨hu_c, _⟩ := crit_left_to_u (p := p) (by omega) rfl
    (by simpa [u, hk_sub] using hcrit.1.1.1)
  obtain ⟨hv_c, _⟩ := crit_right_odd_to_v hm rfl hcrit.1.2
  have hcent_uv : aₖ = halfIntervalCentroid u v := by
    rwa [condExp_overlapHalf_Icc_eq_halfIntervalCentroid hu_pos.le huv hv_lt.le] at hak_cent
  have hstr := (halfIntervalVariance_straddle_eq hu_pos.le hu_le hv_ge hv_lt.le huv).1
  rw [← hcent_uv] at hstr
  have hq : straddleQuad p D aₖ = 0 := straddleQuad_of_uv hu_c hv_c hstr
  have hdist : distortionError (overlapUniformMeasure (1 / 2)) α =
      2 * straddleHalfCost p D u v := by
    rw [hcrit.2]
    exact V2Odd_eq_straddleCost hk2 hm hu_pos.le hu_le hv_ge hv_lt.le huv rfl rfl hv_c hcent_uv
  refine ⟨aₖ, hak_pos, hak_le, ?_⟩
  dsimp only; rw [← hu_c, ← hv_c]
  exact ⟨hu_pos.le, hu_le, hv_ge, hv_lt.le, huv, hq, hdist⟩

end Papers.arxiv_2207_14152
