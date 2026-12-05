module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Thompson, Davin Hemmila, "Collapsing
   Maps and Quasi-Isometries", arXiv:2202.05915, https://arxiv.org/abs/2202.05915. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05915.Examples

import Mathlib.Tactic

/-!
# Chord-Subtraction Counterexamples for Examples 1.3 and 1.4 (`arXiv:2202.05915`)

This module formalizes the literal chord-subtraction formula
$\sigma(x, y) = \mathrm{dist}(x, y) - \mathrm{diam}([x, y] \cap \overline{B}(0, 1))$ stated in
Examples 1.3 and 1.4 of Thompson and Hemmila, *Collapsing Maps and Quasi-Isometries*
(`arXiv:2202.05915`), and establishes three constructive counterexamples in
`EuclideanSpace ℝ (Fin 2)`:

1. `not_chordSubDist_wellDefined`: points $x = (0, 0)$ and $x' = (0, 1)$ in the closed unit disk
   $\overline{B}(0, 1)$ map to the same equivalence class under `unitBallCollapsingSpace 2`, yet
   `chordSubDist 2 x y = 1 < chordSubDist 2 x' y` for $y = (2, 0)$, so $\sigma$ does not descend
   to the quotient $X / \sim$.
2. `not_chordSubDist_bMetric_two`: even on points $a = (1, -1/10)$, $b = (-101/100, 0)$, and
   $c = (1, 1/10)$ outside $\overline{B}(0, 1)$ (where equivalence classes are singletons),
   `2 * (chordSubDist 2 a b + chordSubDist 2 b c) < chordSubDist 2 a c`, refuting the $2$-metric
   claim of Example 1.3.
3. `not_chordSubDist_bcMetric_one_one`: on points $a = (1, -2)$, $b = (-101/100, 0)$, and
   $c = (1, 2)$ outside $\overline{B}(0, 1)$,
   `chordSubDist 2 a b + chordSubDist 2 b c + 1 < chordSubDist 2 a c`, refuting the $(1, 1)$-metric
   claim of Example 1.4.

## Main declarations

- `chordSubDist`, `chordSubDist_def`.
- `not_chordSubDist_wellDefined`, `not_chordSubDist_bMetric_two`,
  `not_chordSubDist_bcMetric_one_one`.
-/

public section

open Set

namespace Papers.arxiv_2202_05915

section ChordSubDistCounterexamples

/-- The literal chord-subtraction formula from Example 1.3 of `arXiv:2202.05915`:
$\sigma(x, y) = \mathrm{dist}(x, y) - \mathrm{diam}([x, y] \cap \overline{B}(0, 1))$. -/
noncomputable def chordSubDist (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dist x y - Metric.diam (segment ℝ x y ∩ Metric.closedBall 0 1)

/-- Definitional unfolding of `chordSubDist`. -/
lemma chordSubDist_def (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    chordSubDist n x y = dist x y - Metric.diam (segment ℝ x y ∩ Metric.closedBall 0 1) := by
  rfl

private lemma dist_toLp_two_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![x₂, y₂]) ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

private lemma dist_toLp_two_zero_sq (x y : ℝ) :
    dist (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp

private lemma not_mem_closedBall_two_of_sq_gt {x y : ℝ} (h : 1 < x ^ 2 + y ^ 2) :
    (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) ∉ Metric.closedBall 0 1 := by
  rw [Metric.mem_closedBall, not_le]
  have hsq : 1 ^ 2 < dist (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 := by
    rw [dist_toLp_two_zero_sq]
    linarith
  nlinarith [dist_nonneg (x := (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))) (y := 0)]

private lemma mem_closedBall_two_of_sq_le {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) :
    (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 1 := by
  rw [Metric.mem_closedBall]
  have hsq : dist (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 ≤ 1 ^ 2 := by
    rw [dist_toLp_two_zero_sq]
    linarith
  nlinarith [dist_nonneg (x := (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))) (y := 0)]

private lemma affine_toLp_two (t x₁ y₁ x₂ y₂ : ℝ) :
    (1 - t) • (WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2)) +
        t • (WithLp.toLp 2 ![x₂, y₂] : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![(1 - t) * x₁ + t * x₂, (1 - t) * y₁ + t * y₂] := by
  rw [WithLp.ext_iff]
  funext i
  fin_cases i <;> simp

private lemma diam_segment_vertical_one_closedBall (y₁ y₂ : ℝ) :
    Metric.diam
      (segment ℝ (WithLp.toLp 2 ![1, y₁] : EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![1, y₂]) ∩ Metric.closedBall 0 1) = 0 := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le le_rfl fun p hp q hq ↦ ?_)
    Metric.diam_nonneg
  have hpoint : ∀ z ∈ segment ℝ (WithLp.toLp 2 ![1, y₁] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![1, y₂]) ∩ Metric.closedBall 0 1,
      z = WithLp.toLp 2 ![1, 0] := by
    intro z ⟨hzSeg, hzBall⟩
    obtain ⟨u, v, _, _, huv, hz_eq⟩ := hzSeg
    have hz0 : z.ofLp 0 = 1 := by
      have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hz_eq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
      linarith
    have hnorm : dist z 0 ≤ 1 := Metric.mem_closedBall.mp hzBall
    have hsq : z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 ≤ 1 := by
      have h1 : dist z 0 ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ dist_nonneg hnorm 2
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at h1
      simpa [Real.dist_eq] using h1
    have hz1 : z.ofLp 1 = 0 := by nlinarith [sq_nonneg (z.ofLp 1)]
    rw [WithLp.ext_iff]
    funext i
    fin_cases i
    · exact hz0
    · exact hz1
  rw [hpoint p hp, hpoint q hq, dist_self]

private lemma mul_dist_le_diam_segment_inter_closedBall
    {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)} {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁ ∧ t₁ ≤ 1) (ht₂ : 0 ≤ t₂ ∧ t₂ ≤ 1)
    (hp₁ : (1 - t₁) • u + t₁ • v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hp₂ : (1 - t₂) • u + t₂ • v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    |t₁ - t₂| * dist u v ≤ Metric.diam (segment ℝ u v ∩ Metric.closedBall 0 1) := by
  let p₁ : EuclideanSpace ℝ (Fin n) := (1 - t₁) • u + t₁ • v
  let p₂ : EuclideanSpace ℝ (Fin n) := (1 - t₂) • u + t₂ • v
  have hs₁ : p₁ ∈ segment ℝ u v := ⟨1 - t₁, t₁, by linarith, ht₁.1, by ring, rfl⟩
  have hs₂ : p₂ ∈ segment ℝ u v := ⟨1 - t₂, t₂, by linarith, ht₂.1, by ring, rfl⟩
  have hbd :
      Bornology.IsBounded (segment ℝ u v ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.isBounded_closedBall.subset Set.inter_subset_right
  have hdist_le := Metric.dist_le_diam_of_mem hbd ⟨hs₁, hp₁⟩ ⟨hs₂, hp₂⟩
  have hdiff : p₁ - p₂ = (t₁ - t₂) • (v - u) := by
    dsimp only [p₁, p₂]
    module
  have hdist_eq : dist p₁ p₂ = |t₁ - t₂| * dist u v := by
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm v u]
  exact hdist_eq ▸ hdist_le

/-- **Ill-definedness of `chordSubDist` on $X / \sim$ (Example 1.3)**: in $\mathbb{R}^2$, both
$x = (0, 0)$ and $x' = (0, 1)$ lie in the closed unit disk $\overline{B}(0, 1)$ (so they map to
the same equivalence class under `unitBallCollapsingSpace 2`), yet for $y = (2, 0)$ we have
`chordSubDist 2 x y = 1 < chordSubDist 2 x' y`. -/
theorem not_chordSubDist_wellDefined :
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let x' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    (unitBallCollapsingSpace 2).toCollapsingSpace.collapsingMap x =
        (unitBallCollapsingSpace 2).toCollapsingSpace.collapsingMap x' ∧
      chordSubDist 2 x y = 1 ∧ 1 < chordSubDist 2 x' y := by
  intro x x' y
  have hx_mem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Metric.mem_closedBall_self zero_le_one
  have hx'_mem : x' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    mem_closedBall_two_of_sq_le (by norm_num)
  have hmap := collapsingMap_unitBall_eq_of_mem_closedBall hx_mem hx'_mem
  have hdist_xy : dist x y = 2 := by
    have hsq : dist x y ^ 2 = 2 ^ 2 := by
      rw [dist_comm]
      dsimp only [x, y]
      rw [dist_toLp_two_zero_sq]
      norm_num
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by norm_num)] at h1
  have hdiam_xy : Metric.diam (segment ℝ x y ∩ Metric.closedBall 0 1) = 1 := by
    have hbd :
        Bornology.IsBounded
          (segment ℝ x y ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      Metric.isBounded_closedBall.subset Set.inter_subset_right
    refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun p hp q hq ↦ ?_) ?_
    · obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, hp_eq⟩ := hp.1
      obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, hq_eq⟩ := hq.1
      have hp_norm : ‖p‖ ≤ 1 := mem_closedBall_zero_iff.mp hp.2
      have hq_norm : ‖q‖ ≤ 1 := mem_closedBall_zero_iff.mp hq.2
      have hp_val : p = b₁ • y := by rw [← hp_eq]; simp [x]
      have hq_val : q = b₂ • y := by rw [← hq_eq]; simp [x]
      have hnorm_y : ‖y‖ = 2 := by rw [← dist_zero_right y, dist_comm, hdist_xy]
      have hb₁_le : b₁ ≤ 1 / 2 := by
        have h : b₁ * 2 ≤ 1 := by
          calc
            b₁ * 2 = |b₁| * ‖y‖ := by rw [abs_of_nonneg hb₁, hnorm_y]
            _ = ‖b₁ • y‖ := (norm_smul b₁ y).symm
            _ = ‖p‖ := by rw [hp_val]
            _ ≤ 1 := hp_norm
        linarith
      have hb₂_le : b₂ ≤ 1 / 2 := by
        have h : b₂ * 2 ≤ 1 := by
          calc
            b₂ * 2 = |b₂| * ‖y‖ := by rw [abs_of_nonneg hb₂, hnorm_y]
            _ = ‖b₂ • y‖ := (norm_smul b₂ y).symm
            _ = ‖q‖ := by rw [hq_val]
            _ ≤ 1 := hq_norm
        linarith
      have hdiff : p - q = (b₁ - b₂) • y := by rw [hp_val, hq_val, sub_smul]
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, hnorm_y]
      have habs : |b₁ - b₂| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
      have hm_seg : m ∈ segment ℝ x y := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      have hm_ball : m ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hm_val : m = (1 / 2 : ℝ) • y := by simp [m, x]
        have hnorm_y : ‖y‖ = 2 := by rw [← dist_zero_right y, dist_comm, hdist_xy]
        rw [hm_val, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hnorm_y]
        norm_num
      have hx_seg : x ∈ segment ℝ x y := left_mem_segment ℝ x y
      have hdm : dist x m = 1 := by
        have hm_val : m = (1 / 2 : ℝ) • y := by simp [m, x]
        have hnorm_y : ‖y‖ = 2 := by rw [← dist_zero_right y, dist_comm, hdist_xy]
        rw [dist_eq_norm, zero_sub, norm_neg, hm_val, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num), hnorm_y]
        norm_num
      exact hdm.symm.trans_le
        (Metric.dist_le_diam_of_mem hbd ⟨hx_seg, hx_mem⟩ ⟨hm_seg, hm_ball⟩)
  have hchord_xy : chordSubDist 2 x y = 1 := by
    rw [chordSubDist_def, hdist_xy, hdiam_xy]
    norm_num
  have hdist_x'y_sq : dist x' y ^ 2 = 5 := by
    rw [dist_toLp_two_sq]
    norm_num
  have hdiam_x'y : Metric.diam (segment ℝ x' y ∩ Metric.closedBall 0 1) ≤ (2 / 5) * dist x' y := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun p hp q hq ↦ ?_
    obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, hp_eq⟩ := hp.1
    obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, hq_eq⟩ := hq.1
    have hp_bound : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        a • x' + b • y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → b ≤ 2 / 5 := by
      intro a b ha hb hab hball
      have hnorm : dist (a • x' + b • y) 0 ≤ 1 := Metric.mem_closedBall.mp hball
      have hsq : (b * 2) ^ 2 + (1 - b) ^ 2 ≤ 1 := by
        have h1 : dist (a • x' + b • y) 0 ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ dist_nonneg hnorm 2
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at h1
        have ha_eq : a = 1 - b := by linarith
        simpa [x', y, ha_eq, Real.dist_eq, sq_abs, abs_of_nonneg hb] using h1
      have hprod : b * (5 * b - 2) ≤ 0 := by linarith
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · norm_num
      · have hle0 : 5 * b - 2 ≤ 0 := nonpos_of_mul_nonpos_right hprod hb_pos
        linarith
    have hb₁_le := hp_bound a₁ b₁ ha₁ hb₁ hab₁ (hp_eq ▸ hp.2)
    have hb₂_le := hp_bound a₂ b₂ ha₂ hb₂ hab₂ (hq_eq ▸ hq.2)
    have hdiff : p - q = (b₁ - b₂) • (y - x') := by
      have ha_diff : a₁ - a₂ = -(b₁ - b₂) := by linarith
      rw [← hp_eq, ← hq_eq]
      calc
        (a₁ • x' + b₁ • y) - (a₂ • x' + b₂ • y) = (a₁ - a₂) • x' + (b₁ - b₂) • y := by module
        _ = (-(b₁ - b₂)) • x' + (b₁ - b₂) • y := by rw [ha_diff]
        _ = (b₁ - b₂) • (y - x') := by module
    have habs : |b₁ - b₂| ≤ 2 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm y x']
    exact mul_le_mul_of_nonneg_right habs dist_nonneg
  have hchord_x'y : 1 < chordSubDist 2 x' y := by
    rw [chordSubDist_def]
    have h1 :
        (3 / 5) * dist x' y ≤ dist x' y - Metric.diam (segment ℝ x' y ∩ Metric.closedBall 0 1) := by
      linarith
    have hsq : (1 : ℝ) ^ 2 < ((3 / 5) * dist x' y) ^ 2 := by nlinarith [hdist_x'y_sq]
    have hlt : 1 < (3 / 5) * dist x' y := by nlinarith [dist_nonneg (x := x') (y := y)]
    linarith
  exact ⟨hmap, hchord_xy, hchord_x'y⟩

/-- **Failure of the $2$-metric inequality for `chordSubDist` outside $D$ (Example 1.3)**: even
on three points $a = (1, -1/10)$, $b = (-101/100, 0)$, $c = (1, 1/10)$ outside $\overline{B}(0, 1)$,
`2 * (chordSubDist 2 a b + chordSubDist 2 b c) < chordSubDist 2 a c`. -/
theorem not_chordSubDist_bMetric_two :
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -(1 / 10)]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(101 / 100), 0]
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 10]
    a ∉ Metric.closedBall 0 1 ∧ b ∉ Metric.closedBall 0 1 ∧ c ∉ Metric.closedBall 0 1 ∧
      2 * (chordSubDist 2 a b + chordSubDist 2 b c) < chordSubDist 2 a c := by
  intro a b c
  have ha_out : a ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    not_mem_closedBall_two_of_sq_gt (by norm_num)
  have hb_out : b ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    not_mem_closedBall_two_of_sq_gt (by norm_num)
  have hc_out : c ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    not_mem_closedBall_two_of_sq_gt (by norm_num)
  have hab_dist : dist a b ≤ 21 / 10 := by
    have hsq : dist a b ^ 2 ≤ (21 / 10 : ℝ) ^ 2 := by rw [dist_toLp_two_sq]; norm_num
    nlinarith [dist_nonneg (x := a) (y := b)]
  have hbc_dist : dist b c ≤ 21 / 10 := by
    have hsq : dist b c ^ 2 ≤ (21 / 10 : ℝ) ^ 2 := by rw [dist_toLp_two_sq]; norm_num
    nlinarith [dist_nonneg (x := b) (y := c)]
  have hp_ball : ∀ {y₀ t : ℝ}, (y₀ = -(1 / 10) ∨ y₀ = 1 / 10) → (t = 1 / 100 ∨ t = 99 / 100) →
      (1 - t) • (WithLp.toLp 2 ![1, y₀] : EuclideanSpace ℝ (Fin 2)) + t • b ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro y₀ t hy ht
    rw [affine_toLp_two]
    apply mem_closedBall_two_of_sq_le
    rcases hy with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num
  have hab_chord : chordSubDist 2 a b ≤ 42 / 1000 := by
    rw [chordSubDist_def]
    have hdiam := mul_dist_le_diam_segment_inter_closedBall
      (t₁ := 1 / 100) (t₂ := 99 / 100) (by norm_num) (by norm_num)
      (hp_ball (Or.inl rfl) (Or.inl rfl)) (hp_ball (Or.inl rfl) (Or.inr rfl))
    have habs : |(1 / 100 : ℝ) - 99 / 100| = 98 / 100 := by norm_num
    rw [habs] at hdiam
    linarith
  have hbc_chord : chordSubDist 2 b c ≤ 42 / 1000 := by
    rw [chordSubDist_def, segment_symm]
    have hdiam := mul_dist_le_diam_segment_inter_closedBall
      (t₁ := 1 / 100) (t₂ := 99 / 100) (by norm_num) (by norm_num)
      (hp_ball (Or.inr rfl) (Or.inl rfl)) (hp_ball (Or.inr rfl) (Or.inr rfl))
    have habs : |(1 / 100 : ℝ) - 99 / 100| = 98 / 100 := by norm_num
    rw [habs, dist_comm c b] at hdiam
    linarith
  have hac_chord : chordSubDist 2 a c = 1 / 5 := by
    rw [chordSubDist_def, diam_segment_vertical_one_closedBall]
    have hac_dist : dist a c = 1 / 5 := by
      have hsq : dist a c ^ 2 = (1 / 5 : ℝ) ^ 2 := by rw [dist_toLp_two_sq]; norm_num
      have h1 := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by norm_num)] at h1
    rw [hac_dist, sub_zero]
  exact ⟨ha_out, hb_out, hc_out, by linarith⟩

/-- **Failure of the $(1, 1)$-metric inequality for `chordSubDist` outside $D$ (Example 1.4)**:
even on three points $a = (1, -2)$, $b = (-101/100, 0)$, $c = (1, 2)$ outside $\overline{B}(0, 1)$,
`chordSubDist 2 a b + chordSubDist 2 b c + 1 < chordSubDist 2 a c`. -/
theorem not_chordSubDist_bcMetric_one_one :
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(101 / 100), 0]
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    a ∉ Metric.closedBall 0 1 ∧ b ∉ Metric.closedBall 0 1 ∧ c ∉ Metric.closedBall 0 1 ∧
      chordSubDist 2 a b + chordSubDist 2 b c + 1 < chordSubDist 2 a c := by
  intro a b c
  have ha_out : a ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    not_mem_closedBall_two_of_sq_gt (by norm_num)
  have hb_out : b ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    not_mem_closedBall_two_of_sq_gt (by norm_num)
  have hc_out : c ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    not_mem_closedBall_two_of_sq_gt (by norm_num)
  have hab_dist : dist a b ≤ 284 / 100 := by
    have hsq : dist a b ^ 2 ≤ (284 / 100 : ℝ) ^ 2 := by rw [dist_toLp_two_sq]; norm_num
    nlinarith [dist_nonneg (x := a) (y := b)]
  have hbc_dist : dist b c ≤ 284 / 100 := by
    have hsq : dist b c ^ 2 ≤ (284 / 100 : ℝ) ^ 2 := by rw [dist_toLp_two_sq]; norm_num
    nlinarith [dist_nonneg (x := b) (y := c)]
  have hp_ball : ∀ {y₀ t : ℝ}, (y₀ = -2 ∨ y₀ = 2) → (t = 1 / 100 ∨ t = 49 / 100) →
      (1 - t) • b + t • (WithLp.toLp 2 ![1, y₀] : EuclideanSpace ℝ (Fin 2)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro y₀ t hy ht
    rw [affine_toLp_two]
    apply mem_closedBall_two_of_sq_le
    rcases hy with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num
  have hab_chord : chordSubDist 2 a b ≤ 14768 / 10000 := by
    rw [chordSubDist_def, segment_symm]
    have hdiam := mul_dist_le_diam_segment_inter_closedBall
      (t₁ := 1 / 100) (t₂ := 49 / 100) (by norm_num) (by norm_num)
      (hp_ball (Or.inl rfl) (Or.inl rfl)) (hp_ball (Or.inl rfl) (Or.inr rfl))
    have habs : |(1 / 100 : ℝ) - 49 / 100| = 48 / 100 := by norm_num
    rw [habs, dist_comm b a] at hdiam
    linarith
  have hbc_chord : chordSubDist 2 b c ≤ 14768 / 10000 := by
    rw [chordSubDist_def]
    have hdiam := mul_dist_le_diam_segment_inter_closedBall
      (t₁ := 1 / 100) (t₂ := 49 / 100) (by norm_num) (by norm_num)
      (hp_ball (Or.inr rfl) (Or.inl rfl)) (hp_ball (Or.inr rfl) (Or.inr rfl))
    have habs : |(1 / 100 : ℝ) - 49 / 100| = 48 / 100 := by norm_num
    rw [habs] at hdiam
    linarith
  have hac_chord : chordSubDist 2 a c = 4 := by
    rw [chordSubDist_def, diam_segment_vertical_one_closedBall]
    have hac_dist : dist a c = 4 := by
      have hsq : dist a c ^ 2 = 4 ^ 2 := by rw [dist_toLp_two_sq]; norm_num
      have h1 := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by norm_num)] at h1
    rw [hac_dist, sub_zero]
  exact ⟨ha_out, hb_out, hc_out, by linarith⟩

end ChordSubDistCounterexamples

end Papers.arxiv_2202_05915
