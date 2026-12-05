module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shusen Ding, Dylan Helliwell, Gavin Pandya,
   Arya Yae, "Further Study on Domains and Quasihyperbolic Distances", arXiv:2207.08039v1,
   https://arxiv.org/abs/2207.08039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08039.EssentialTubesCore

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Example 2: The Planar Disk-and-Rooms Domain

Formalization of Section 3.3, Example 2 of Ding, Helliwell, Pandya, and Yae (*Further Study on
Domains and Quasihyperbolic Distances*, `arXiv:2207.08039v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_08039.diskAndRooms`,
  `Papers.arxiv_2207_08039.isOpen_diskAndRooms`,
  `Papers.arxiv_2207_08039.isBounded_diskAndRooms`,
  `Papers.arxiv_2207_08039.starConvex_diskAndRooms`,
  `Papers.arxiv_2207_08039.isConnected_diskAndRooms`,
  `Papers.arxiv_2207_08039.diskAndRooms_compl_nonempty`: definition and geometric properties of
  the bounded star-shaped planar disk-and-rooms domain.
* `Papers.arxiv_2207_08039.isPoincareDomain_diskAndRooms`: proof that `diskAndRooms` is a
  $p$-Poincaré domain for every $1 \le p < \infty$.
* `Papers.arxiv_2207_08039.not_isLsAveraging_diskAndRooms`: proof via
  `not_isLsAveraging_of_essentialTubes` that `diskAndRooms` is not $L^s$-averaging for any
  $1 \le s$.

## Source correspondence

* Section 3.3, Example 2 of `domains.tex`: `diskAndRooms`,
  `isPoincareDomain_diskAndRooms`, `not_isLsAveraging_diskAndRooms`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Module Set TauCeti Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2207_08039

section DiskAndRooms

private noncomputable def drTheta (j : ℕ) : ℝ :=
  (1 - (1 / 2 : ℝ) ^ (j - 1)) * Real.pi

private noncomputable def drMid (j : ℕ) : ℝ :=
  (drTheta j + drTheta (j + 1)) / 2

private noncomputable def drHalf (j : ℕ) : ℝ :=
  (drTheta (j + 1) - drTheta j) / 2

private lemma drHalf_eq {j : ℕ} (hj : 1 ≤ j) :
    drHalf j = Real.pi / (2 : ℝ) ^ (j + 1) := by
  cases j with
  | zero => omega
  | succ k =>
    dsimp [drHalf, drTheta]
    have h1 : ((1 / 2 : ℝ) ^ (k + 1)) = 1 / ((2 : ℝ) ^ (k + 1)) := by
      rw [one_div, inv_pow, inv_eq_one_div]
    have h2 : ((1 / 2 : ℝ) ^ k) = 1 / ((2 : ℝ) ^ k) := by
      rw [one_div, inv_pow, inv_eq_one_div]
    rw [h1, h2, pow_succ (2 : ℝ) (k + 1), pow_succ (2 : ℝ) k]
    field_simp
    ring

private lemma drHalf_pos {j : ℕ} (hj : 1 ≤ j) : 0 < drHalf j := by
  rw [drHalf_eq hj]
  exact div_pos Real.pi_pos (by positivity)

private lemma drHalf_le_pi_div_four {j : ℕ} (hj : 1 ≤ j) : drHalf j ≤ Real.pi / 4 := by
  rw [drHalf_eq hj]
  refine div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) ?_
  have h2 : (2 : ℕ) ^ 2 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast (by norm_num at h2; exact h2)

private lemma drHalf_lt_pi_div_two {j : ℕ} (hj : 1 ≤ j) : drHalf j < Real.pi / 2 :=
  (drHalf_le_pi_div_four hj).trans_lt (by linarith [Real.pi_pos])

private lemma drHalf_lt_pi {j : ℕ} (hj : 1 ≤ j) : drHalf j < Real.pi :=
  (drHalf_le_pi_div_four hj).trans_lt (by linarith [Real.pi_pos])

private lemma drTheta_nonneg (j : ℕ) : 0 ≤ drTheta j := by
  dsimp [drTheta]
  have hle : (1 / 2 : ℝ) ^ (j - 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  exact mul_nonneg (sub_nonneg.mpr hle) Real.pi_pos.le

private lemma drTheta_pos {j : ℕ} (hj : 2 ≤ j) : 0 < drTheta j := by
  dsimp [drTheta]
  have hlt : (1 / 2 : ℝ) ^ (j - 1) < 1 :=
    pow_lt_one₀ (by positivity) (by norm_num) (by omega)
  exact mul_pos (sub_pos.mpr hlt) Real.pi_pos

private lemma drTheta_lt_pi (j : ℕ) : drTheta j < Real.pi := by
  dsimp [drTheta]
  have hp : 0 < (1 / 2 : ℝ) ^ (j - 1) := by positivity
  nlinarith [Real.pi_pos]

private lemma drTheta_le_of_le {i j : ℕ} (hij : i ≤ j) : drTheta i ≤ drTheta j := by
  dsimp [drTheta]
  refine mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ 1) Real.pi_pos.le
  exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)

private lemma drMid_sub_theta (j : ℕ) : drMid j - drTheta j = drHalf j := by
  dsimp [drMid, drHalf]; ring

private lemma drMid_sub_succ (j : ℕ) : drMid j - drTheta (j + 1) = -drHalf j := by
  dsimp [drMid, drHalf]; ring

private lemma drSin_pos {j : ℕ} (hj : 1 ≤ j) : 0 < Real.sin (drHalf j) :=
  Real.sin_pos_of_pos_of_lt_pi (drHalf_pos hj) (drHalf_lt_pi hj)

private lemma drCos_pos {j : ℕ} (hj : 1 ≤ j) : 0 < Real.cos (drHalf j) :=
  Real.cos_pos_of_mem_Ioo
    ⟨(neg_lt_zero.mpr (div_pos Real.pi_pos zero_lt_two)).trans (drHalf_pos hj),
      drHalf_lt_pi_div_two hj⟩

private lemma drCos_lt_one {j : ℕ} (hj : 1 ≤ j) : Real.cos (drHalf j) < 1 := by
  have hsq : Real.cos (drHalf j) ^ 2 + Real.sin (drHalf j) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hs := drSin_pos hj
  have hc := drCos_pos hj
  nlinarith

private lemma drSin_sq_lt_four {j : ℕ} (hj : 1 ≤ j) : Real.sin (drHalf j) ^ 2 < 4 := by
  have h1 : Real.sin (drHalf j) ≤ 1 := Real.sin_le_one _
  have h0 : 0 < Real.sin (drHalf j) := drSin_pos hj
  nlinarith

private lemma drSin_sq_lt_nine {j : ℕ} (hj : 1 ≤ j) : Real.sin (drHalf j) ^ 2 < 9 :=
  (drSin_sq_lt_four hj).trans (by norm_num)

private noncomputable def rotLE (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun z ↦
      !₂[z 0 * Real.cos θ - z 1 * Real.sin θ, z 0 * Real.sin θ + z 1 * Real.cos θ]
    invFun := fun z ↦
      !₂[z 0 * Real.cos θ + z 1 * Real.sin θ, -z 0 * Real.sin θ + z 1 * Real.cos θ]
    left_inv := fun z ↦ by
      ext i; fin_cases i
      · simp; linear_combination z 0 * Real.cos_sq_add_sin_sq θ
      · simp; linear_combination z 1 * Real.cos_sq_add_sin_sq θ
    right_inv := fun z ↦ by
      ext i; fin_cases i
      · simp; linear_combination z 0 * Real.cos_sq_add_sin_sq θ
      · simp; linear_combination z 1 * Real.cos_sq_add_sin_sq θ
    map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma rotLE_apply_zero (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    rotLE θ z 0 = z 0 * Real.cos θ - z 1 * Real.sin θ := rfl

private lemma rotLE_apply_one (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    rotLE θ z 1 = z 0 * Real.sin θ + z 1 * Real.cos θ := rfl

private noncomputable def rotLIE (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toLinearEquiv := rotLE θ
    norm_map' := fun x ↦ by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change √(rotLE θ x 0 ^ 2 + rotLE θ x 1 ^ 2) = √(x 0 ^ 2 + x 1 ^ 2)
      rw [rotLE_apply_zero, rotLE_apply_one]
      congr 1
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ }

private lemma rotLIE_apply_zero (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    rotLIE θ z 0 = z 0 * Real.cos θ - z 1 * Real.sin θ := rfl

private lemma rotLIE_apply_one (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    rotLIE θ z 1 = z 0 * Real.sin θ + z 1 * Real.cos θ := rfl

private lemma mem_openBox_two_dr {a b c d : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ openBox ![a, b] ![c, d] ↔ (a < z 0 ∧ z 0 < c) ∧ (b < z 1 ∧ z 1 < d) := by
  rw [mem_openBox, Fin.forall_fin_two]
  simp

private noncomputable def drRoom (j : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  rotLIE (drMid j) ''
    openBox ![Real.cos (drHalf j), -Real.sin (drHalf j)]
      ![Real.sqrt (9 - Real.sin (drHalf j) ^ 2), Real.sin (drHalf j)]

/-- The planar **disk-and-rooms domain** `Ω = B(0, 1) ∪ ⋃_{j ≥ 1} R_j`, a bounded star-shaped
planar domain. -/
noncomputable def diskAndRooms : Set (EuclideanSpace ℝ (Fin 2)) :=
  ball 0 1 ∪ ⋃ j ≥ 1, drRoom j

/-- `diskAndRooms` is open. -/
theorem isOpen_diskAndRooms : IsOpen diskAndRooms := by
  refine isOpen_ball.union (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ ?_)
  exact (rotLIE (drMid j)).toHomeomorph.isOpenMap _ (isOpen_openBox _ _)

/-- `diskAndRooms` is bounded. -/
theorem isBounded_diskAndRooms : Bornology.IsBounded diskAndRooms := by
  refine isBounded_iff_forall_norm_le.2 ⟨3, fun z hz ↦ ?_⟩
  rcases hz with hzB | hzU
  · rw [mem_ball, dist_zero_right] at hzB
    linarith
  · simp only [mem_iUnion, exists_prop] at hzU
    obtain ⟨j, hj, w, hw, rfl⟩ := hzU
    rw [mem_openBox_two_dr] at hw
    rw [(rotLIE (drMid j)).norm_map, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have hc := drCos_pos hj
    have hw0_sq : w 0 ^ 2 < 9 - Real.sin (drHalf j) ^ 2 := by
      have hnonneg : 0 ≤ w 0 := hc.le.trans hw.1.1.le
      have hsq := pow_lt_pow_left₀ hw.1.2 hnonneg (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by linarith [drSin_sq_lt_nine hj])] at hsq
    have hw1_sq : w 1 ^ 2 < Real.sin (drHalf j) ^ 2 := by
      have hsq : |w 1| ^ 2 < Real.sin (drHalf j) ^ 2 :=
        pow_lt_pow_left₀ (abs_lt.mpr hw.2) (abs_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [sq_abs] at hsq
    calc √(w 0 ^ 2 + w 1 ^ 2) ≤ √(3 ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 3 := Real.sqrt_sq (by norm_num)

/-- The complement of `diskAndRooms` is nonempty. -/
theorem diskAndRooms_compl_nonempty : diskAndRoomsᶜ.Nonempty := by
  refine ⟨!₂[3, 0], fun h ↦ ?_⟩
  rcases h with hB | hU
  · rw [mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two] at hB
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] at hB
    linarith
  · simp only [mem_iUnion, exists_prop] at hU
    obtain ⟨j, hj, w, hw, hw_eq⟩ := hU
    rw [mem_openBox_two_dr] at hw
    have hnorm : ‖rotLIE (drMid j) w‖ < 3 := by
      rw [(rotLIE (drMid j)).norm_map, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have hw0_sq : w 0 ^ 2 < 9 - Real.sin (drHalf j) ^ 2 := by
        have hsq := pow_lt_pow_left₀ hw.1.2 ((drCos_pos hj).le.trans hw.1.1.le)
          (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt (by linarith [drSin_sq_lt_nine hj])] at hsq
      have hw1_sq : w 1 ^ 2 < Real.sin (drHalf j) ^ 2 := by
        have hsq := pow_lt_pow_left₀ (abs_lt.mpr hw.2) (abs_nonneg _) (by norm_num : 2 ≠ 0)
        rwa [sq_abs] at hsq
      calc √(w 0 ^ 2 + w 1 ^ 2) < √(3 ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
        _ = 3 := Real.sqrt_sq (by norm_num)
    rw [hw_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two] at hnorm
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] at hnorm
    linarith

/-- `diskAndRooms` is star-convex about the origin. -/
theorem starConvex_diskAndRooms : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin 2)) diskAndRooms := by
  intro z hz a b ha hb hab
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  simp only [smul_zero, zero_add]
  rcases hz with hzB | hzU
  · left
    rw [mem_ball, dist_zero_right] at hzB ⊢
    rw [norm_smul, Real.norm_of_nonneg hb]
    calc b * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < 1 := by linarith
  · simp only [mem_iUnion, exists_prop] at hzU
    obtain ⟨j, hj, w, hw, rfl⟩ := hzU
    rw [mem_openBox_two_dr] at hw
    by_cases hcut : b * w 0 ≤ Real.cos (drHalf j)
    · left
      rw [mem_ball, dist_zero_right, ← map_smul, (rotLIE (drMid j)).norm_map,
        EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      have h0_nn : 0 ≤ b * w 0 := mul_nonneg hb ((drCos_pos hj).le.trans hw.1.1.le)
      have h0_sq : (b * w 0) ^ 2 ≤ Real.cos (drHalf j) ^ 2 :=
        pow_le_pow_left₀ h0_nn hcut 2
      have h1_lt : |b * w 1| < Real.sin (drHalf j) := by
        rw [abs_mul, abs_of_nonneg hb]
        calc b * |w 1| ≤ 1 * |w 1| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ = |w 1| := one_mul _
          _ < Real.sin (drHalf j) := abs_lt.mpr hw.2
      have h1_sq : (b * w 1) ^ 2 < Real.sin (drHalf j) ^ 2 := by
        rw [← sq_abs (b * w 1)]
        exact pow_lt_pow_left₀ h1_lt (abs_nonneg _) (by norm_num : 2 ≠ 0)
      have hsum : (b * w 0) ^ 2 + (b * w 1) ^ 2 < 1 := by
        linarith [Real.cos_sq_add_sin_sq (drHalf j)]
      calc √((b * w 0) ^ 2 + (b * w 1) ^ 2) < √1 := Real.sqrt_lt_sqrt (by positivity) hsum
        _ = 1 := Real.sqrt_one
    · right
      have hb_pos : 0 < b := by
        by_contra! hb0
        have : b = 0 := le_antisymm hb0 hb
        subst this
        simp only [zero_mul] at hcut
        exact hcut (drCos_pos hj).le
      refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, b • w, ?_, map_smul (rotLIE (drMid j)) b w⟩⟩
      rw [mem_openBox_two_dr]
      simp only [PiLp.smul_apply, smul_eq_mul]
      refine ⟨⟨lt_of_not_ge hcut, ?_⟩, ?_⟩
      · calc b * w 0 ≤ 1 * w 0 :=
              mul_le_mul_of_nonneg_right (by linarith) ((drCos_pos hj).le.trans hw.1.1.le)
          _ < Real.sqrt (9 - Real.sin (drHalf j) ^ 2) := by simpa using hw.1.2
      · rw [← abs_lt, abs_mul, abs_of_pos hb_pos]
        calc b * |w 1| ≤ 1 * |w 1| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < Real.sin (drHalf j) := by simpa using abs_lt.mpr hw.2

/-- `diskAndRooms` is connected. -/
theorem isConnected_diskAndRooms : IsConnected diskAndRooms :=
  (starConvex_diskAndRooms.isPathConnected (Or.inl (mem_ball_self zero_lt_one))).isConnected

/-- **$p$-Poincaré property**: `diskAndRooms` is a $p$-Poincaré domain for every
$1 \le p < \infty$. -/
theorem isPoincareDomain_diskAndRooms {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    MeasureTheory.IsPoincareDomain volume ⟨diskAndRooms, isOpen_diskAndRooms⟩ p :=
  MeasureTheory.isPoincareDomain_of_starConvex isBounded_diskAndRooms
    (Or.inl (mem_ball_self zero_lt_one)) starConvex_diskAndRooms hp

private noncomputable def drRayNormal (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-Real.sin θ, Real.cos θ]

private lemma dr_inner_explicit (w : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    ⟪w, drRayNormal θ⟫_ℝ = -w 0 * Real.sin θ + w 1 * Real.cos θ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [drRayNormal, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

private lemma dr_inner_rot {α θ s y : ℝ} :
    ⟪rotLIE α !₂[s, y], drRayNormal θ⟫_ℝ = s * Real.sin (α - θ) + y * Real.cos (α - θ) := by
  rw [dr_inner_explicit, rotLIE_apply_zero, rotLIE_apply_one, Real.sin_sub, Real.cos_sub]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma dr_inner_sin_comb (w : EuclideanSpace ℝ (Fin 2)) (α β : ℝ) :
    Real.sin β * ⟪w, drRayNormal α⟫_ℝ - Real.sin α * ⟪w, drRayNormal β⟫_ℝ =
      w 1 * Real.sin (β - α) := by
  rw [dr_inner_explicit, dr_inner_explicit, Real.sin_sub]
  ring

private lemma dr_wedge_le_of_le_le {j : ℕ} (hj : 1 ≤ j) {s y : ℝ}
    (hs : Real.cos (drHalf j) ≤ s) (hy : |y| ≤ Real.sin (drHalf j)) :
    0 ≤ ⟪rotLIE (drMid j) !₂[s, y], drRayNormal (drTheta j)⟫_ℝ ∧
      ⟪rotLIE (drMid j) !₂[s, y], drRayNormal (drTheta (j + 1))⟫_ℝ ≤ 0 := by
  rw [dr_inner_rot, dr_inner_rot, drMid_sub_theta, drMid_sub_succ, Real.sin_neg, Real.cos_neg]
  rw [abs_le] at hy
  have hcos := drCos_pos hj
  have hsin := drSin_pos hj
  constructor <;> nlinarith

private lemma dr_wedge_strict_of_le_lt {j : ℕ} (hj : 1 ≤ j) {s y : ℝ}
    (hs : Real.cos (drHalf j) ≤ s) (hy : |y| < Real.sin (drHalf j)) :
    0 < ⟪rotLIE (drMid j) !₂[s, y], drRayNormal (drTheta j)⟫_ℝ ∧
      ⟪rotLIE (drMid j) !₂[s, y], drRayNormal (drTheta (j + 1))⟫_ℝ < 0 := by
  rw [dr_inner_rot, dr_inner_rot, drMid_sub_theta, drMid_sub_succ, Real.sin_neg, Real.cos_neg]
  rw [abs_lt] at hy
  have hcos := drCos_pos hj
  have hsin := drSin_pos hj
  constructor <;> nlinarith

private lemma dr_wedge_disjoint {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k)
    {w : EuclideanSpace ℝ (Fin 2)}
    (hwj_lo : 0 ≤ ⟪w, drRayNormal (drTheta j)⟫_ℝ)
    (hwj_hi : ⟪w, drRayNormal (drTheta (j + 1))⟫_ℝ ≤ 0)
    (hwk_lo : 0 < ⟪w, drRayNormal (drTheta k)⟫_ℝ)
    (hwk_hi : ⟪w, drRayNormal (drTheta (k + 1))⟫_ℝ < 0) : False := by
  have hw1_pos : 0 < w 1 := by
    have hcomb := dr_inner_sin_comb w (drTheta k) (drTheta (k + 1))
    have hsin_k : 0 ≤ Real.sin (drTheta k) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (drTheta_nonneg k) (drTheta_lt_pi k).le
    have hsin_k1 : 0 < Real.sin (drTheta (k + 1)) :=
      Real.sin_pos_of_pos_of_lt_pi (drTheta_pos (by omega)) (drTheta_lt_pi (k + 1))
    have hdiff : drTheta (k + 1) - drTheta k = 2 * drHalf k := by dsimp [drHalf]; ring
    have hsin_diff : 0 < Real.sin (drTheta (k + 1) - drTheta k) := by
      rw [hdiff]
      exact Real.sin_pos_of_pos_of_lt_pi (mul_pos zero_lt_two (drHalf_pos hk))
        (by linarith [drHalf_le_pi_div_four hk, Real.pi_pos])
    have hlhs : 0 < Real.sin (drTheta (k + 1)) * ⟪w, drRayNormal (drTheta k)⟫_ℝ -
        Real.sin (drTheta k) * ⟪w, drRayNormal (drTheta (k + 1))⟫_ℝ := by
      have h1 : 0 < Real.sin (drTheta (k + 1)) * ⟪w, drRayNormal (drTheta k)⟫_ℝ :=
        mul_pos hsin_k1 hwk_lo
      have h2 : Real.sin (drTheta k) * ⟪w, drRayNormal (drTheta (k + 1))⟫_ℝ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hsin_k hwk_hi.le
      linarith
    rw [hcomb] at hlhs
    exact pos_of_mul_pos_left hlhs hsin_diff.le
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hcomb := dr_inner_sin_comb w (drTheta (j + 1)) (drTheta k)
    have hsin_j1 : 0 < Real.sin (drTheta (j + 1)) :=
      Real.sin_pos_of_pos_of_lt_pi (drTheta_pos (by omega)) (drTheta_lt_pi (j + 1))
    have hsin_k : 0 < Real.sin (drTheta k) :=
      Real.sin_pos_of_pos_of_lt_pi (drTheta_pos (by omega)) (drTheta_lt_pi k)
    have hsin_diff : 0 ≤ Real.sin (drTheta k - drTheta (j + 1)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi
        (sub_nonneg.mpr (drTheta_le_of_le (by omega : j + 1 ≤ k)))
        (by linarith [drTheta_nonneg (j + 1), drTheta_lt_pi k])
    have hlhs : Real.sin (drTheta k) * ⟪w, drRayNormal (drTheta (j + 1))⟫_ℝ -
        Real.sin (drTheta (j + 1)) * ⟪w, drRayNormal (drTheta k)⟫_ℝ < 0 := by
      have h1 : Real.sin (drTheta k) * ⟪w, drRayNormal (drTheta (j + 1))⟫_ℝ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hsin_k.le hwj_hi
      have h2 : 0 < Real.sin (drTheta (j + 1)) * ⟪w, drRayNormal (drTheta k)⟫_ℝ :=
        mul_pos hsin_j1 hwk_lo
      linarith
    rw [hcomb] at hlhs
    linarith [mul_nonneg hw1_pos.le hsin_diff]
  · have hcomb := dr_inner_sin_comb w (drTheta (k + 1)) (drTheta j)
    have hsin_k1 : 0 < Real.sin (drTheta (k + 1)) :=
      Real.sin_pos_of_pos_of_lt_pi (drTheta_pos (by omega)) (drTheta_lt_pi (k + 1))
    have hsin_j : 0 < Real.sin (drTheta j) :=
      Real.sin_pos_of_pos_of_lt_pi (drTheta_pos (by omega)) (drTheta_lt_pi j)
    have hsin_diff : 0 ≤ Real.sin (drTheta j - drTheta (k + 1)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi
        (sub_nonneg.mpr (drTheta_le_of_le (by omega : k + 1 ≤ j)))
        (by linarith [drTheta_nonneg (k + 1), drTheta_lt_pi j])
    have hlhs : Real.sin (drTheta j) * ⟪w, drRayNormal (drTheta (k + 1))⟫_ℝ -
        Real.sin (drTheta (k + 1)) * ⟪w, drRayNormal (drTheta j)⟫_ℝ < 0 := by
      have h1 : Real.sin (drTheta j) * ⟪w, drRayNormal (drTheta (k + 1))⟫_ℝ < 0 :=
        mul_neg_of_pos_of_neg hsin_j hwk_hi
      have h2 : 0 ≤ Real.sin (drTheta (k + 1)) * ⟪w, drRayNormal (drTheta j)⟫_ℝ :=
        mul_nonneg hsin_k1.le hwj_lo
      linarith
    rw [hcomb] at hlhs
    linarith [mul_nonneg hw1_pos.le hsin_diff]

/-- **$L^s$-averaging failure**: `diskAndRooms` fails to be an $L^s$-averaging domain for every
$1 \le s$. -/
theorem not_isLsAveraging_diskAndRooms {s : ℝ} (hs : 1 ≤ s) :
    ¬ MeasureTheory.IsLsAveraging volume diskAndRooms s := by
  have hl_gt_one : ∀ i : ℕ,
      1 < Real.sqrt (4 - Real.sin (drHalf (i + 1)) ^ 2) - Real.cos (drHalf (i + 1)) := by
    intro i
    have hi : 1 ≤ i + 1 := by omega
    have hcos_lt : Real.cos (drHalf (i + 1)) < 1 := drCos_lt_one hi
    have hcos_pos : 0 < Real.cos (drHalf (i + 1)) := drCos_pos hi
    have hsq : (1 + Real.cos (drHalf (i + 1))) ^ 2 < 4 - Real.sin (drHalf (i + 1)) ^ 2 := by
      have hcs : Real.cos (drHalf (i + 1)) ^ 2 + Real.sin (drHalf (i + 1)) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq _
      nlinarith
    have hlt : 1 + Real.cos (drHalf (i + 1)) < Real.sqrt (4 - Real.sin (drHalf (i + 1)) ^ 2) :=
      Real.lt_sqrt_of_sq_lt hsq
    linarith
  let T : ℕ → Tube 1 := fun i ↦
    { l := Real.sqrt (4 - Real.sin (drHalf (i + 1)) ^ 2) - Real.cos (drHalf (i + 1))
      r := Real.sin (drHalf (i + 1))
      hl := zero_lt_one.trans (hl_gt_one i)
      hr := drSin_pos (by omega)
      origin := rotLIE (drMid (i + 1)) !₂[Real.cos (drHalf (i + 1)), 0]
      orient := rotLIE (drMid (i + 1)) }
  let ΩT : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦
    {z | Real.cos (drHalf (i + 1)) ≤ ((rotLIE (drMid (i + 1))).symm z) 0 ∧
      ((rotLIE (drMid (i + 1))).symm z) 0 ≤ Real.sqrt (4 - Real.sin (drHalf (i + 1)) ^ 2) ∧
      |((rotLIE (drMid (i + 1))).symm z) 1| < Real.sin (drHalf (i + 1))}
  have hlocal : ∀ (i : ℕ) (z : EuclideanSpace ℝ (Fin 2)),
      (T i).localCoord z =
        (((rotLIE (drMid (i + 1))).symm z) 0 - Real.cos (drHalf (i + 1)),
          WithLp.toLp 2 (fun _ : Fin 1 ↦ ((rotLIE (drMid (i + 1))).symm z) 1)) := by
    intro i z
    have horigin : (rotLIE (drMid (i + 1))).symm ((T i).origin) =
        !₂[Real.cos (drHalf (i + 1)), 0] := by
      dsimp [T]
      exact (rotLIE (drMid (i + 1))).symm_apply_apply _
    refine Prod.ext ?_ ?_
    · rw [Tube.localCoord_apply]
      dsimp only [T]
      rw [map_sub, horigin]
      simp
    · ext k
      fin_cases k
      rw [Tube.localCoord_apply]
      dsimp only [T]
      rw [map_sub, horigin]
      simp
  have hlocal_symm : ∀ (i : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      (T i).localCoord.symm (t, y) =
        rotLIE (drMid (i + 1)) !₂[Real.cos (drHalf (i + 1)) + t, y 0] := by
    intro i t y
    rw [Tube.localCoord_symm_apply]
    dsimp only [T]
    rw [← map_add (rotLIE (drMid (i + 1)))]
    congr 1
    ext k; fin_cases k <;> simp
  have hsqrt_lt : ∀ i : ℕ,
      Real.sqrt (4 - Real.sin (drHalf (i + 1)) ^ 2) <
        Real.sqrt (9 - Real.sin (drHalf (i + 1)) ^ 2) := fun i ↦
    Real.sqrt_lt_sqrt (by linarith [drSin_sq_lt_four (by omega : 1 ≤ i + 1)]) (by norm_num)
  have hEss : ∀ i : ℕ, IsEssentialTube diskAndRooms (T i) (ΩT i) 1 := by
    intro i
    have hi : 1 ≤ i + 1 := by omega
    have htoSet : ∀ z, z ∈ (T i).toSet ↔
        Real.cos (drHalf (i + 1)) ≤ ((rotLIE (drMid (i + 1))).symm z) 0 ∧
        ((rotLIE (drMid (i + 1))).symm z) 0 ≤ Real.sqrt (4 - Real.sin (drHalf (i + 1)) ^ 2) ∧
        |((rotLIE (drMid (i + 1))).symm z) 1| ≤ Real.sin (drHalf (i + 1)) := by
      intro z
      rw [Tube.mem_toSet, hlocal i z]
      simp only [mem_Icc, mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
        Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, T]
      constructor
      · rintro ⟨⟨ht1, ht2⟩, hy⟩
        exact ⟨by linarith, by linarith, hy⟩
      · rintro ⟨h0, h1, h2⟩
        exact ⟨⟨by linarith, by linarith⟩, h2⟩
    have hwall : ∀ z, z ∈ (T i).wall ↔
        Real.cos (drHalf (i + 1)) ≤ ((rotLIE (drMid (i + 1))).symm z) 0 ∧
        ((rotLIE (drMid (i + 1))).symm z) 0 ≤ Real.sqrt (4 - Real.sin (drHalf (i + 1)) ^ 2) ∧
        |((rotLIE (drMid (i + 1))).symm z) 1| = Real.sin (drHalf (i + 1)) := by
      intro z
      rw [Tube.mem_wall, hlocal i z]
      simp only [mem_Icc, mem_sphere, dist_zero_right, EuclideanSpace.norm_eq,
        Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, T]
      constructor
      · rintro ⟨⟨ht1, ht2⟩, hy⟩
        exact ⟨by linarith, by linarith, hy⟩
      · rintro ⟨h0, h1, h2⟩
        exact ⟨⟨by linarith, by linarith⟩, h2⟩
    have hinter_eq : (T i).toSet ∩ diskAndRooms = ΩT i := by
      refine Subset.antisymm (fun z ⟨hzT, hzΩ⟩ ↦ ?_) (fun z hz ↦ ⟨(htoSet z).mpr
        ⟨hz.1, hz.2.1, hz.2.2.le⟩, ?_⟩)
      · rw [htoSet] at hzT
        refine ⟨hzT.1, hzT.2.1, lt_of_le_of_ne hzT.2.2 ?_⟩
        intro heq
        let w := (rotLIE (drMid (i + 1))).symm z
        have hz_eq : z = rotLIE (drMid (i + 1)) w :=
          ((rotLIE (drMid (i + 1))).apply_symm_apply z).symm
        have hw_sq : w 0 ^ 2 + w 1 ^ 2 ≥ 1 := by
          have h0 : Real.cos (drHalf (i + 1)) ^ 2 ≤ w 0 ^ 2 :=
            pow_le_pow_left₀ (drCos_pos hi).le hzT.1 2
          have h1 : w 1 ^ 2 = Real.sin (drHalf (i + 1)) ^ 2 := by
            rw [← sq_abs (w 1)]; change |((rotLIE (drMid (i + 1))).symm z) 1| ^ 2 = _; rw [heq]
          linarith [Real.cos_sq_add_sin_sq (drHalf (i + 1))]
        rcases hzΩ with hzB | hzU
        · rw [mem_ball, dist_zero_right] at hzB
          have hnorm_sq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
          rw [hz_eq, (rotLIE (drMid (i + 1))).norm_map, EuclideanSpace.norm_eq,
            Fin.sum_univ_two] at hnorm_sq
          simp only [Real.norm_eq_abs, sq_abs] at hnorm_sq
          rw [Real.sq_sqrt (by positivity)] at hnorm_sq
          linarith
        · simp only [mem_iUnion, exists_prop] at hzU
          obtain ⟨k, hk, u, hu, huz⟩ := hzU
          rw [mem_openBox_two_dr] at hu
          by_cases hki : k = i + 1
          · subst hki
            have huw : u = w := (rotLIE (drMid (i + 1))).injective (huz.trans hz_eq)
            have hu1 : u 1 = ((rotLIE (drMid (i + 1))).symm z) 1 := congrArg (fun x ↦ x 1) huw
            rw [← hu1] at heq
            linarith [abs_lt.mpr hu.2]
          · have hw_vec : w = !₂[w 0, w 1] := by ext m; fin_cases m <;> rfl
            have hz_rot : z = rotLIE (drMid (i + 1)) !₂[w 0, w 1] := by rw [← hw_vec, ← hz_eq]
            have hz_wedge := dr_wedge_le_of_le_le hi hzT.1 hzT.2.2
            rw [← hz_rot] at hz_wedge
            have hu_vec : u = !₂[u 0, u 1] := by ext m; fin_cases m <;> rfl
            have hu_rot : z = rotLIE (drMid k) !₂[u 0, u 1] := by rw [← hu_vec, ← huz]
            have hu_wedge := dr_wedge_strict_of_le_lt hk hu.1.1.le (abs_lt.mpr hu.2)
            rw [← hu_rot] at hu_wedge
            exact dr_wedge_disjoint hi hk (Ne.symm hki) hz_wedge.1 hz_wedge.2
              hu_wedge.1 hu_wedge.2
      · let w := (rotLIE (drMid (i + 1))).symm z
        have hz_eq : z = rotLIE (drMid (i + 1)) w :=
          ((rotLIE (drMid (i + 1))).apply_symm_apply z).symm
        rcases eq_or_lt_of_le hz.1 with hceq | hclt
        · left
          rw [mem_ball, dist_zero_right, hz_eq, (rotLIE (drMid (i + 1))).norm_map,
            EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs]
          have hw0 : w 0 ^ 2 = Real.cos (drHalf (i + 1)) ^ 2 := by rw [← hceq]
          have hw1 : w 1 ^ 2 < Real.sin (drHalf (i + 1)) ^ 2 := by
            have := pow_lt_pow_left₀ hz.2.2 (abs_nonneg _) (by norm_num : 2 ≠ 0)
            rwa [sq_abs] at this
          have hsum : w 0 ^ 2 + w 1 ^ 2 < 1 := by
            linarith [Real.cos_sq_add_sin_sq (drHalf (i + 1))]
          calc √(w 0 ^ 2 + w 1 ^ 2) < √1 := Real.sqrt_lt_sqrt (by positivity) hsum
            _ = 1 := Real.sqrt_one
        · right
          refine mem_iUnion.mpr ⟨i + 1, mem_iUnion.mpr ⟨hi, w, ?_, hz_eq.symm⟩⟩
          rw [mem_openBox_two_dr]
          exact ⟨⟨hclt, hz.2.1.trans_lt (hsqrt_lt i)⟩, abs_lt.mp hz.2.2⟩
    refine ⟨hinter_eq.symm.subset, ?_, ?_, ?_, one_pos, fun t ht ↦ ?_⟩
    · have hconv : Convex ℝ (ΩT i) := by
        intro x hx y hy a b ha hb hab
        simp only [ΩT, mem_ofPred_eq, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] at hx hy ⊢
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp only [zero_add] at hab; subst hab; simpa using hy
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · simp only [add_zero] at hab; subst hab; simpa using hx
          · have hcos_eq : Real.cos (drHalf (i + 1)) =
                a * Real.cos (drHalf (i + 1)) + b * Real.cos (drHalf (i + 1)) := by
              linear_combination -(Real.cos (drHalf (i + 1))) * hab
            have hsq_eq : Real.sqrt (4 - Real.sin (drHalf (i + 1)) ^ 2) =
                a * Real.sqrt (4 - Real.sin (drHalf (i + 1)) ^ 2) +
                  b * Real.sqrt (4 - Real.sin (drHalf (i + 1)) ^ 2) := by
              linear_combination -(Real.sqrt (4 - Real.sin (drHalf (i + 1)) ^ 2)) * hab
            refine ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1], ?_⟩
            calc |a * ((rotLIE (drMid (i + 1))).symm x) 1 +
                    b * ((rotLIE (drMid (i + 1))).symm y) 1|
                ≤ |a * ((rotLIE (drMid (i + 1))).symm x) 1| +
                    |b * ((rotLIE (drMid (i + 1))).symm y) 1| := abs_add_le _ _
              _ = a * |((rotLIE (drMid (i + 1))).symm x) 1| +
                    b * |((rotLIE (drMid (i + 1))).symm y) 1| := by
                  rw [abs_mul, abs_mul, abs_of_pos ha_pos, abs_of_pos hb_pos]
              _ < a * Real.sin (drHalf (i + 1)) + b * Real.sin (drHalf (i + 1)) :=
                  add_lt_add (mul_lt_mul_of_pos_left hx.2.2 ha_pos)
                    (mul_lt_mul_of_pos_left hy.2.2 hb_pos)
              _ = Real.sin (drHalf (i + 1)) := by linear_combination Real.sin (drHalf (i + 1)) * hab
      let x₀ : EuclideanSpace ℝ (Fin 2) :=
        rotLIE (drMid (i + 1)) !₂[Real.cos (drHalf (i + 1)), 0]
      have hx₀ : x₀ ∈ ΩT i := by
        have hlt1 : 1 < Real.sqrt (4 - Real.sin (drHalf (i + 1)) ^ 2) := by
          linarith [hl_gt_one i, drCos_pos hi]
        have hcos_le : Real.cos (drHalf (i + 1)) ≤
            Real.sqrt (4 - Real.sin (drHalf (i + 1)) ^ 2) := by
          linarith [drCos_lt_one hi, hlt1]
        have hx₀_symm : (rotLIE (drMid (i + 1))).symm x₀ = !₂[Real.cos (drHalf (i + 1)), 0] :=
          (rotLIE (drMid (i + 1))).symm_apply_apply _
        simp only [ΩT, mem_ofPred_eq, hx₀_symm, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, abs_zero]
        exact ⟨le_rfl, hcos_le, drSin_pos hi⟩
      exact ⟨⟨x₀, hx₀⟩, hconv.isPreconnected⟩
    · intro C hC _ hsub
      exact Subset.antisymm (hC.trans hinter_eq.subset) hsub
    · rw [Set.disjoint_left]
      intro z hzΩ hzw
      rw [hwall] at hzw
      linarith [hzΩ.2.2, hzw.2.2]
    · have hslice_eq : (T i).slice (ΩT i) t = ball (0 : EuclideanSpace ℝ (Fin 1)) (T i).r := by
        ext y
        rw [Tube.mem_slice, hlocal_symm i t y]
        simp only [ΩT, mem_ofPred_eq, (rotLIE (drMid (i + 1))).symm_apply_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_ball,
          dist_zero_right, EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero,
          Fin.isValue, Finset.sum_singleton, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, T]
        have ht_icc : 0 ≤ t ∧ t ≤ Real.sqrt (4 - Real.sin (drHalf (i + 1)) ^ 2) -
            Real.cos (drHalf (i + 1)) := by simpa [T] using ht
        exact ⟨fun h ↦ h.2.2, fun hy ↦ ⟨by linarith, by linarith, hy⟩⟩
      rw [hslice_eq, Measure.addHaar_ball volume 0 (T i).hr.le]
      have hvol1 : (volume : Measure (EuclideanSpace ℝ (Fin 1))) (ball 0 1) =
          ENNReal.ofReal (unitBallVol 1) := by
        rw [unitBallVol_def, measureReal_def,
          ENNReal.ofReal_toReal (isBounded_ball.measure_lt_top).ne]
      rw [hvol1, finrank_euclideanSpace_fin, one_mul, mul_comm (unitBallVol 1),
        ENNReal.ofReal_mul (pow_nonneg (T i).hr.le _)]
  have hdisj : Pairwise fun i j ↦ Disjoint (ΩT i) (ΩT j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    let wi := (rotLIE (drMid (i + 1))).symm z
    let wj := (rotLIE (drMid (j + 1))).symm z
    have hwi_eq : wi = !₂[wi 0, wi 1] := by ext m; fin_cases m <;> rfl
    have hwj_eq : wj = !₂[wj 0, wj 1] := by ext m; fin_cases m <;> rfl
    have hzi_eq : z = rotLIE (drMid (i + 1)) !₂[wi 0, wi 1] := by
      rw [← hwi_eq]; exact ((rotLIE (drMid (i + 1))).apply_symm_apply z).symm
    have hzj_eq : z = rotLIE (drMid (j + 1)) !₂[wj 0, wj 1] := by
      rw [← hwj_eq]; exact ((rotLIE (drMid (j + 1))).apply_symm_apply z).symm
    have hwi := dr_wedge_strict_of_le_lt (by omega : 1 ≤ i + 1) hzi.1 hzi.2.2
    have hwj := dr_wedge_strict_of_le_lt (by omega : 1 ≤ j + 1) hzj.1 hzj.2.2
    rw [← hzi_eq] at hwi
    rw [← hzj_eq] at hwj
    exact dr_wedge_disjoint (by omega) (by omega) (by omega) hwi.1.le hwi.2.le hwj.1 hwj.2
  have hdiv : ¬ Summable fun i ↦ (1 : ℝ) * (T i).r ^ (1 + 1) * ((T i).l / (T i).r) ^ (s + 1) := by
    intro hsum
    have hlim := hsum.tendsto_atTop_zero
    have hlb : ∀ i : ℕ, (1 : ℝ) ≤
        (1 : ℝ) * (T i).r ^ (1 + 1) * ((T i).l / (T i).r) ^ (s + 1) := fun i ↦ by
      have hr : 0 < (T i).r := (T i).hr
      have hr_le : (T i).r ≤ 1 := Real.sin_le_one _
      have hl_ge : 1 ≤ (T i).l := (hl_gt_one i).le
      rw [one_mul, Real.div_rpow (zero_le_one.trans hl_ge) hr.le (s + 1)]
      have hpow_eq : (T i).r ^ (1 + 1) * ((T i).l ^ (s + 1) / (T i).r ^ (s + 1)) =
          (T i).l ^ (s + 1) * (T i).r ^ (1 - s) := by
        rw [Real.rpow_sub hr 1 s, Real.rpow_one, Real.rpow_add hr s 1, Real.rpow_one, pow_two]
        have hrs : (T i).r ^ s ≠ 0 := (Real.rpow_pos_of_pos hr s).ne'
        have hr0 : (T i).r ≠ 0 := hr.ne'
        field_simp
      rw [hpow_eq]
      have hl_pow : 1 ≤ (T i).l ^ (s + 1) := Real.one_le_rpow hl_ge (by linarith)
      have hr_pow : 1 ≤ (T i).r ^ (1 - s) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr_le (by linarith)
      exact one_le_mul_of_one_le_of_one_le hl_pow hr_pow
    have hc : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim (.of_forall hlb)
    linarith
  exact not_isLsAveraging_of_essentialTubes (by omega) isOpen_diskAndRooms
    isConnected_diskAndRooms isBounded_diskAndRooms diskAndRooms_compl_nonempty hs
    T ΩT (fun _ ↦ 1) hEss hdisj hdiv

end DiskAndRooms

end Papers.arxiv_2207_08039

end
